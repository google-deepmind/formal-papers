module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckSpaces

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability

/-!
# Linearized Parabolic Operator `L₀` and Uniform Right Inverse on `TensorX`/`TensorY`

Using the finite smooth atlas `DeTurckAtlas` and global parabolic tensor spaces `TensorX`/`TensorY`,
this module constructs:
1. The global linearized parabolic operator `L0 hT : A.TensorX hT →L[ℝ] A.TensorY hT`, built from
   the uniformly elliptic chart operators `chartOpL hT r` with principal coefficients `a0 r`.
2. The chartwise Cauchy parametrix `R hT : A.TensorY hT →L[ℝ] A.TensorX hT` with a `T`-uniform
   operator-norm bound for `0 < T ≤ 1`.
3. Principal-symbol cancellation on `K₀ m` via `G₀Inv_transform`, showing `L0 ∘ R - id` factors
   through lower-order (`C^α` value and first-derivative) terms of zero-initial-trace solutions.
4. Small-time absorption (`exists_small_time_lower_order_le`) and Neumann-series inversion
   (`Units.oneSub`), yielding a right inverse `S : A.TensorY hT →L[ℝ] A.TensorX hT` of `L0 hT`
   with `T`-uniform norm bound for `0 < T ≤ T₀`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section ParametrixSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

/-! ### 1. Polymorphic Helper Lemmas -/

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

private theorem opNorm_codRestrict_comp_le {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L₁ : Y →L[ℝ] Z) (L₂ : X →L[ℝ] Y) (S : Submodule ℝ Z)
    (hS : ∀ x, L₁ (L₂ x) ∈ S) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ‖L₁‖ ≤ C₁) (h₂ : ‖L₂‖ ≤ C₂) :
    ‖(L₁.comp L₂).codRestrict S hS‖ ≤ C₁ * C₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₁ hC₂) fun x ↦ ?_
  change ‖L₁ (L₂ x)‖ ≤ C₁ * C₂ * ‖x‖
  exact (L₁.le_of_opNorm_le h₁ (L₂ x)).trans <|
    (mul_le_mul_of_nonneg_left (L₂.le_of_opNorm_le h₂ x) hC₁).trans_eq (by ring)

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ α : Fin n, v α • EuclideanSpace.single α (1 : ℝ) := by
  ext β
  have hsum : (∑ α : Fin n, v α • EuclideanSpace.single α (1 : ℝ)) β =
      ∑ α : Fin n, (v α • EuclideanSpace.single α (1 : ℝ)) β := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum]
  simp [PiLp.single_apply]

private theorem norm_applyCLM_single_le {n : ℕ} (α : Fin n) :
    ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [one_mul, ContinuousLinearMap.apply_apply]
  have h1 : ‖EuclideanSpace.single α (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  exact (L.le_opNorm _).trans_eq (by rw [h1, mul_one])

private theorem ofCompactSupportSmooth_derivs {n : ℕ} {T : ℝ} (hT : 0 < T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T) :
    let wC2 := ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hT) dtAlpha_le_one hw hsupp
    ParabolicC2HolderSpace.timeDerivL wC2 p = 0 ∧
    ParabolicC2HolderSpace.spatialFDerivL wC2 p =
      fderiv ℝ w (p : ParabolicSpaceTime _).space ∧
    ParabolicC2HolderSpace.spatialSecondFDerivL wC2 p =
      fderiv ℝ (fderiv ℝ w) (p : ParabolicSpaceTime _).space := by
  intro wC2
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk]
  have htd : ParabolicC2HolderSpace.timeDerivL wC2 (slabMk z t) = 0 := by
    have hf : ParabolicC2HolderSpace.timeExtension hT.le wC2 z = fun _ ↦ w z := by
      funext τ; simp [ParabolicC2HolderSpace.timeExtension_def, wC2]
    have hd := wC2.hasTimeDerivWithinAt z t
    rw [hf] at hd
    exact (hd.derivWithin (uniqueDiffOn_Icc hT _ t.property)).symm.trans
      ((hasDerivWithinAt_const (t : ℝ) (Icc 0 T) (w z)).derivWithin
          (uniqueDiffOn_Icc hT _ t.property))
  have hfd_all : ∀ y, ParabolicC2HolderSpace.spatialFDerivL wC2 (slabMk y t) = fderiv ℝ w y := by
    intro y
    have hf : (fun x ↦ wC2 (slabMk x t)) = w := funext fun x ↦ by simp [wC2]
    have hd := wC2.hasSpatialFDerivAt t y
    rw [hf] at hd
    exact hd.fderiv.symm
  have hsd : ParabolicC2HolderSpace.spatialSecondFDerivL wC2 (slabMk z t) =
      fderiv ℝ (fderiv ℝ w) z := by
    have hf : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL wC2 (slabMk y t)) = fderiv ℝ w :=
      funext hfd_all
    have hd := wC2.hasSpatialSecondFDerivAt t z
    rw [hf] at hd
    exact hd.fderiv.symm
  exact ⟨htd, hfd_all z, hsd⟩

private theorem pullbackC2L_derivs {T : ℝ} (hT : 0 < T) (r m : Fin A.N)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    let uPb := A.pullbackC2L hT r m u
    let Φp := slabSpaceMap (A.ΦExt r m) p
    let z := (p : ParabolicSpaceTime _).space
    ParabolicC2HolderSpace.timeDerivL uPb p = ParabolicC2HolderSpace.timeDerivL u Φp ∧
    (∀ h, ParabolicC2HolderSpace.spatialFDerivL uPb p h =
      ParabolicC2HolderSpace.spatialFDerivL u Φp (fderiv ℝ (A.ΦExt r m) z h)) ∧
    (∀ h₁ h₂, ParabolicC2HolderSpace.spatialSecondFDerivL uPb p h₁ h₂ =
      ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
          (fderiv ℝ (A.ΦExt r m) z h₁) (fderiv ℝ (A.ΦExt r m) z h₂) +
        ParabolicC2HolderSpace.spatialFDerivL u Φp
          (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z h₁ h₂)) := by
  intro uPb Φp z
  obtain ⟨z0, t, rfl⟩ : ∃ z0 t, slabMk z0 t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hz : z = z0 := space_slabMk z0 t
  have hΦp : Φp = slabMk (A.ΦExt r m z0) t := slabSpaceMap_slabMk (A.ΦExt r m) z0 t
  rw [hz, hΦp]
  have htd : ParabolicC2HolderSpace.timeDerivL uPb (slabMk z0 t) =
      ParabolicC2HolderSpace.timeDerivL u (slabMk (A.ΦExt r m z0) t) := by
    have hte : ParabolicC2HolderSpace.timeExtension hT.le uPb z0 =
        ParabolicC2HolderSpace.timeExtension hT.le u (A.ΦExt r m z0) := by
      funext τ
      simp only [ParabolicC2HolderSpace.timeExtension_def, uPb, A.pullbackC2L_apply,
        slabSpaceMap_slabMk]
    rw [← uPb.derivWithin_eq, hte, u.derivWithin_eq]
  have hfd_all : ∀ y, ParabolicC2HolderSpace.spatialFDerivL uPb (slabMk y t) =
      (ParabolicC2HolderSpace.spatialFDerivL u (slabMk (A.ΦExt r m y) t)).comp
        (fderiv ℝ (A.ΦExt r m) y) := by
    intro y
    have hf : (fun x ↦ uPb (slabMk x t)) = fun x ↦ u (slabMk (A.ΦExt r m x) t) :=
      funext fun x ↦ by rw [A.pullbackC2L_apply, slabSpaceMap_slabMk]
    have hd : HasFDerivAt (fun x ↦ uPb (slabMk x t))
        ((ParabolicC2HolderSpace.spatialFDerivL u (slabMk (A.ΦExt r m y) t)).comp
          (fderiv ℝ (A.ΦExt r m) y)) y := by
      rw [hf]
      exact (u.hasSpatialFDerivAt t (A.ΦExt r m y)).comp y
        ((A.hΦ_cd r m).differentiable (by simp) y).hasFDerivAt
    exact (uPb.hasSpatialFDerivAt t y).unique hd
  have hsd : ∀ h₁ h₂, ParabolicC2HolderSpace.spatialSecondFDerivL uPb (slabMk z0 t) h₁ h₂ =
      ParabolicC2HolderSpace.spatialSecondFDerivL u (slabMk (A.ΦExt r m z0) t)
          (fderiv ℝ (A.ΦExt r m) z0 h₁) (fderiv ℝ (A.ΦExt r m) z0 h₂) +
        ParabolicC2HolderSpace.spatialFDerivL u (slabMk (A.ΦExt r m z0) t)
          (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z0 h₁ h₂) := by
    have hc := (u.hasSpatialSecondFDerivAt t (A.ΦExt r m z0)).comp z0
      ((A.hΦ_cd r m).differentiable (by simp) z0).hasFDerivAt
    have hd1 : ContDiff ℝ ∞ (fderiv ℝ (A.ΦExt r m)) :=
      (A.hΦ_cd r m).fderiv_right (by simp)
    have hd := (hd1.differentiable (by simp) z0).hasFDerivAt
    have hclm := hc.clm_comp hd
    have hfun : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL uPb (slabMk y t)) =
        fun y ↦ (ParabolicC2HolderSpace.spatialFDerivL u (slabMk (A.ΦExt r m y) t)).comp
          (fderiv ℝ (A.ΦExt r m) y) := funext hfd_all
    have heq := (uPb.hasSpatialSecondFDerivAt t z0).unique (by rwa [hfun])
    intro h₁ h₂
    rw [heq]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, Function.comp_apply]
    ring
  exact ⟨htd, fun h ↦ by rw [hfd_all z0]; rfl, hsd⟩

/-! ### 2. Global Linearized Operator `L0` and Chartwise Parametrix `R` -/

/-- Time-independent principal coefficient `a0 r p q` lifted to the parabolic slab `[0, T]`. -/
def a0Slab {T : ℝ} (_hT : 0 < T) (r : Fin A.N) (p q : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  HolderSpace.compSlabSpaceL (A.a0Holder r p q)

@[simp]
theorem a0Slab_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.a0Slab hT r p q pt = A.a0 r p q (pt : ParabolicSpaceTime _).space := by
  simp [a0Slab]

/-- Chart parabolic operator `∂ₜ - ∑ a0^{pq} ∂_p ∂_q` on chart `r`. -/
def chartOpL {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT →L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  ParabolicC2HolderSpace.euclideanParabolicOperatorL dtAlpha_le_one (A.a0Slab hT r) 0 0

theorem chartOpL_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.chartOpL hT r u pt = ParabolicC2HolderSpace.timeDerivL u pt -
      ∑ i : Fin A.n, ∑ l : Fin A.n,
        A.a0 r i l (pt : ParabolicSpaceTime _).space *
          ParabolicC2HolderSpace.spatialSecondFDerivL u pt
            (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
  simp [chartOpL]

/-- Componentwise chart parabolic operator on `AmbX`. -/
def chartOpAmbL {T : ℝ} (hT : 0 < T) : A.AmbX hT →L[ℝ] A.AmbY hT :=
  ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    (A.chartOpL hT r).comp (A.projAmbX hT r j k)

@[simp]
theorem chartOpAmbL_apply {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (r : Fin A.N) (j k : Fin A.n) :
    A.chartOpAmbL hT u r j k = A.chartOpL hT r (u r j k) := by
  simp [chartOpAmbL]

/-- Ambient linearized global operator `glueYRaw ∘ chartOpAmbL ∘ recX`. -/
def L0Amb {T : ℝ} (hT : 0 < T) : A.AmbX hT →L[ℝ] A.AmbY hT :=
  (A.glueYRaw hT).comp ((A.chartOpAmbL hT).comp (A.recX hT))

theorem recX_symm {T : ℝ} (hT : 0 < T) {u : A.AmbX hT}
    (hsym : ∀ r j k, u r j k = u r k j) (s : Fin A.N) (j k : Fin A.n) :
    A.recX hT u s j k = A.recX hT u s k j := by
  ext p
  rw [A.recX_apply, A.recX_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [A.weight_symm, hsym r c a]

theorem L0Amb_mem_tensorYSub {T : ℝ} (hT : 0 < T) (u : A.TensorX hT) :
    A.L0Amb hT u.val ∈ A.TensorYSub hT := by
  refine A.glueYRaw_mem_tensorYSub hT fun r j k ↦ ?_
  change A.chartOpAmbL hT (A.recX hT u.val) r j k = A.chartOpAmbL hT (A.recX hT u.val) r k j
  rw [A.chartOpAmbL_apply, A.chartOpAmbL_apply, A.recX_symm hT u.symm r j k]

/-- Global linearized parabolic operator `L0 : TensorX →L[ℝ] TensorY`. -/
def L0 {T : ℝ} (hT : 0 < T) : A.TensorX hT →L[ℝ] A.TensorY hT :=
  ((A.L0Amb hT).comp (A.TensorXSub hT).subtypeL).codRestrict (A.TensorYSub hT)
    (fun u ↦ A.L0Amb_mem_tensorYSub hT u)

theorem L0_apply_val {T : ℝ} (hT : 0 < T) (u : A.TensorX hT) :
    (A.L0 hT u).val = A.glueYRaw hT (A.chartOpAmbL hT (A.recX hT u.val)) := by rfl

/-- Uniform ellipticity constant of `a0` across all charts. -/
def a0EllipConst : ℝ := Classical.choose A.exists_a0_elliptic

theorem a0EllipConst_pos : 0 < A.a0EllipConst :=
  (Classical.choose_spec A.exists_a0_elliptic).1

theorem a0_elliptic (r : Fin A.N) (z ξ : EuclideanSpace ℝ (Fin A.n)) :
    A.a0EllipConst * ‖ξ‖ ^ 2 ≤ (Matrix.of fun p q ↦ A.a0 r p q z).toQuadraticForm' ξ :=
  (Classical.choose_spec A.exists_a0_elliptic).2 r z ξ

private theorem a0Slab_elliptic {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 (⟨T, hT.le⟩ : ℝ≥0))
    (ξ : EuclideanSpace ℝ (Fin A.n)) :
    A.a0EllipConst * ‖ξ‖ ^ 2 ≤
      (Matrix.of fun i j ↦ A.a0Slab hT r i j p).toQuadraticForm' ξ := by
  have h : (fun i j ↦ A.a0Slab hT r i j p) =
      fun i j ↦ A.a0 r i j (p : ParabolicSpaceTime _).space := by
    ext i j
    exact A.a0Slab_apply hT r i j p
  simpa only [h] using A.a0_elliptic r (p : ParabolicSpaceTime _).space ξ

/-- Global Cauchy isomorphism on chart `r` for `a0Slab hT r`. -/
def cauchyCLE {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT ≃L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ ×
        CkHolderSpace 2 dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  ParabolicC2HolderSpace.euclideanInitialDataCLE (T := (⟨T, hT.le⟩ : ℝ≥0)) dtAlpha_pos
    dtAlpha_lt_one hT (A.a0Slab hT r) 0 0
    ⟨A.a0EllipConst, A.a0EllipConst_pos, A.a0Slab_elliptic hT r⟩

/-- Zero-initial-trace chartwise Cauchy solver `f ↦ (chartOpL r, trace₀)⁻¹ (f, 0)`. -/
def solveChartL {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ →L[ℝ]
      ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  (A.cauchyCLE hT r).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

theorem chartOpL_solveChartL {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
    A.chartOpL hT r (A.solveChartL hT r f) = f := by
  exact ParabolicC2HolderSpace.euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply
    (T := (⟨T, hT.le⟩ : ℝ≥0)) (hα₀ := dtAlpha_pos) (hα₁ := dtAlpha_lt_one) (hT := hT)
    (a := A.a0Slab hT r) (b := 0) (c := 0)
    (ha := ⟨A.a0EllipConst, A.a0EllipConst_pos, A.a0Slab_elliptic hT r⟩) (f, 0)

theorem spatialTrace_solveChartL {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
    ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ (A.solveChartL hT r f) = 0 := by
  exact ParabolicC2HolderSpace.spatialTraceL_euclideanInitialDataCLE_symm_apply
    (T := (⟨T, hT.le⟩ : ℝ≥0)) (hα₀ := dtAlpha_pos) (hα₁ := dtAlpha_lt_one) (hT := hT)
    (a := A.a0Slab hT r) (b := 0) (c := 0)
    (ha := ⟨A.a0EllipConst, A.a0EllipConst_pos, A.a0Slab_elliptic hT r⟩) (f, 0)

theorem solveChartL_apply_zero {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.solveChartL hT r f (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0 := by
  have h := congrArg (fun g : CkHolderSpace 2 dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ ↦ g z)
    (A.spatialTrace_solveChartL hT r f)
  simpa [ParabolicC2HolderSpace.spatialTraceL_apply] using h

theorem exists_norm_solveChartL_le :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 → ∀ r : Fin A.N, ‖A.solveChartL hT r‖ ≤ C := by
  let Ma : ℝ≥0 := ∑ r : Fin A.N, ∑ p : Fin A.n, ∑ q : Fin A.n, ‖A.a0Holder r p q‖₊
  obtain ⟨Cpar, hCpar0, hCpar⟩ :=
    ParabolicC2HolderSpace.exists_norm_euclideanInitialDataCLE_symm_le
      (ι := Fin A.n) dtAlpha_pos dtAlpha_lt_one A.a0EllipConst_pos Ma 1
  refine ⟨Cpar + 1, by linarith, fun {T} hT hT1 r ↦ ?_⟩
  have ha_n : ∀ p q, ‖A.a0Slab hT r p q‖ ≤ (Ma : ℝ) := fun p q ↦ by
    have h1 : ‖A.a0Slab hT r p q‖ ≤ ‖A.a0Holder r p q‖ :=
      HolderSpace.norm_compSlabSpaceL_apply_le _
    have h2 : ‖A.a0Holder r p q‖₊ ≤ Ma :=
      (Finset.single_le_sum (f := fun q' ↦ ‖A.a0Holder r p q'‖₊)
        (fun _ _ ↦ zero_le) (Finset.mem_univ q)).trans <|
      (Finset.single_le_sum (f := fun p' ↦ ∑ q', ‖A.a0Holder r p' q'‖₊)
        (fun _ _ ↦ zero_le) (Finset.mem_univ p)).trans <|
      Finset.single_le_sum (f := fun r' ↦ ∑ p', ∑ q', ‖A.a0Holder r' p' q'‖₊)
        (fun _ _ ↦ zero_le) (Finset.mem_univ r)
    exact h1.trans (by exact_mod_cast h2)
  have hspec := hCpar ⟨T, hT.le⟩ hT (show (⟨T, hT.le⟩ : ℝ≥0) ≤ 1 from hT1) (A.a0Slab hT r) 0 0
    (A.a0Slab_elliptic hT r) ha_n (fun _ ↦ by simp) (by simp)
  have hinl : ‖ContinuousLinearMap.inl ℝ
      (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
      (CkHolderSpace 2 dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simp [Prod.norm_def]
  have hcomp : ‖A.solveChartL hT r‖ ≤ Cpar := by
    calc ‖A.solveChartL hT r‖
        = ‖(A.cauchyCLE hT r).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ _ _)‖ := rfl
      _ ≤ ‖(A.cauchyCLE hT r).symm.toContinuousLinearMap‖ *
            ‖ContinuousLinearMap.inl ℝ
              (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
              (CkHolderSpace 2 dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cpar * 1 := mul_le_mul hspec hinl (norm_nonneg _) hCpar0
      _ = Cpar := mul_one _
  exact hcomp.trans (le_add_of_nonneg_right zero_le_one)

theorem exists_norm_solveChartL_apply_le :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 → ∀ (r : Fin A.N)
      (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ),
      ‖A.solveChartL hT r f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hCpos, hC⟩ := A.exists_norm_solveChartL_le
  refine ⟨C, hCpos, fun hT hT1 r f ↦ ?_⟩
  convert (A.solveChartL hT r).le_of_opNorm_le (hC hT hT1 r) f

/-- Componentwise Cauchy solver `AmbY →L[ℝ] AmbX`. -/
def solveAmbL {T : ℝ} (hT : 0 < T) : A.AmbY hT →L[ℝ] A.AmbX hT :=
  ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    (A.solveChartL hT r).comp (A.projAmbY hT r j k)

@[simp]
theorem solveAmbL_apply {T : ℝ} (hT : 0 < T) (f : A.AmbY hT) (r : Fin A.N) (j k : Fin A.n) :
    A.solveAmbL hT f r j k = A.solveChartL hT r (f r j k) := by
  simp [solveAmbL]

theorem exists_norm_solveAmbL_le :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 → ‖A.solveAmbL hT‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := A.exists_norm_solveChartL_le
  refine ⟨C, hCpos, fun {T} hT hT1 ↦ opNorm_pi3_le
    (fun r j k ↦ (A.solveChartL hT r).comp (A.projAmbY hT r j k)) hCpos.le fun r j k ↦ ?_⟩
  have hproj : ‖A.projAmbY hT r j k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, A.projAmbY_apply]
    exact ((norm_le_pi_norm (f r j) k).trans (norm_le_pi_norm (f r) j)).trans (norm_le_pi_norm f r)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hC hT hT1 r) hproj (norm_nonneg _) hCpos.le).trans_eq (mul_one _))

/-- Global parametrix `R : TensorY →L[ℝ] TensorX` gluing chartwise Cauchy solutions. -/
def R {T : ℝ} (hT : 0 < T) : A.TensorY hT →L[ℝ] A.TensorX hT :=
  ((A.glueXRaw hT).comp ((A.solveAmbL hT).comp (A.TensorYSub hT).subtypeL)).codRestrict
    (A.TensorXSub hT) fun f ↦ A.glueXRaw_mem_tensorXSub hT
      (fun r j k ↦ by
        change A.solveAmbL hT f.val r j k = A.solveAmbL hT f.val r k j
        rw [A.solveAmbL_apply, A.solveAmbL_apply, DeTurckAtlas.TensorY.symm A f r j k])
      (fun r j k z ↦ by
        change A.solveAmbL hT f.val r j k (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0
        rw [A.solveAmbL_apply]
        exact A.solveChartL_apply_zero hT r _ z)

theorem R_apply_val {T : ℝ} (hT : 0 < T) (f : A.TensorY hT) :
    (A.R hT f).val = A.glueXRaw hT (A.solveAmbL hT f.val) := by rfl

theorem exists_norm_R_le :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 → ‖A.R hT‖ ≤ C := by
  obtain ⟨Cg, hCg0, hCg⟩ := A.exists_norm_glueXRaw_le
  obtain ⟨Cs, hCs_pos, hCs⟩ := A.exists_norm_solveAmbL_le
  refine ⟨(Cg + 1) * Cs, by positivity, fun {T} hT hT1 ↦ ?_⟩
  have hsub : ‖(A.TensorYSub hT).subtypeL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]; exact (Submodule.norm_coe f).le
  have hL2 : ‖(A.solveAmbL hT).comp (A.TensorYSub hT).subtypeL‖ ≤ Cs :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hCs hT hT1) hsub (norm_nonneg _) hCs_pos.le).trans_eq (mul_one _)
  exact opNorm_codRestrict_comp_le (A.glueXRaw hT)
    ((A.solveAmbL hT).comp (A.TensorYSub hT).subtypeL) (A.TensorXSub hT) _
    (by positivity) hCs_pos.le ((hCg hT).trans (le_add_of_nonneg_right zero_le_one)) hL2

/-! ### 3. Lower-Order Parametrix Error and Principal-Symbol Cancellation -/

/-- Zeroth-order spatial error coefficient function `∂_i ∂_l (weight)`. -/
def errC0Fn (m r : Fin A.N) (a c j k i l : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  fderiv ℝ (fderiv ℝ (A.weight m r a c j k)) z
    (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)

/-- First-order spatial error coefficient function collecting Leibniz and transition-Hessian
lower-order terms. -/
def errC1Fn (m r : Fin A.N) (a c j k i l α : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  A.weight m r a c j k z *
    (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) α +
  fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) *
    (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) α +
  fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) *
    (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α

theorem contDiff_errC0Fn (m r : Fin A.N) (a c j k i l : Fin A.n) :
    ContDiff ℝ ∞ (A.errC0Fn m r a c j k i l) := by
  have hd1 : ContDiff ℝ ∞ (fderiv ℝ (A.weight m r a c j k)) :=
    (A.contDiff_weight m r a c j k).fderiv_right (by simp)
  have hd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (A.weight m r a c j k))) :=
    hd1.fderiv_right (by simp)
  exact (hd2.clm_apply contDiff_const).clm_apply contDiff_const

theorem hasCompactSupport_errC0Fn (m r : Fin A.N) (a c j k i l : Fin A.n) :
    HasCompactSupport (A.errC0Fn m r a c j k i l) := by
  have h1 : HasCompactSupport (fderiv ℝ (fderiv ℝ (A.weight m r a c j k))) :=
    ((A.hasCompactSupport_weight m r a c j k).fderiv ℝ).fderiv ℝ
  have h2 : HasCompactSupport (fun z ↦ fderiv ℝ (fderiv ℝ (A.weight m r a c j k)) z
      (EuclideanSpace.single i 1)) :=
    h1.comp_left (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ]
      EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (by simp)
  exact h2.comp_left (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single l 1)) (by simp)

theorem contDiff_errC1Fn (m r : Fin A.N) (a c j k i l α : Fin A.n) :
    ContDiff ℝ ∞ (A.errC1Fn m r a c j k i l α) := by
  have hw := A.contDiff_weight m r a c j k
  have hdw : ContDiff ℝ ∞ (fderiv ℝ (A.weight m r a c j k)) := hw.fderiv_right (by simp)
  have hdΦ : ContDiff ℝ ∞ (fderiv ℝ (A.ΦExt r m)) := (A.hΦ_cd r m).fderiv_right (by simp)
  have hd2Φ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (A.ΦExt r m))) := hdΦ.fderiv_right (by simp)
  have hevα : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin A.n) ↦ v α) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun z ↦ A.weight m r a c j k z *
      (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) α) :=
    hw.mul (hevα.comp ((hd2Φ.clm_apply contDiff_const).clm_apply contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) *
      (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) α) :=
    (hdw.clm_apply contDiff_const).mul (hevα.comp (hdΦ.clm_apply contDiff_const))
  have h3 : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) *
      (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α) :=
    (hdw.clm_apply contDiff_const).mul (hevα.comp (hdΦ.clm_apply contDiff_const))
  exact (h1.add h2).add h3

theorem hasCompactSupport_errC1Fn (m r : Fin A.N) (a c j k i l α : Fin A.n) :
    HasCompactSupport (A.errC1Fn m r a c j k i l α) := by
  have hsw := A.hasCompactSupport_weight m r a c j k
  have hsdw : HasCompactSupport (fderiv ℝ (A.weight m r a c j k)) := hsw.fderiv ℝ
  have h1 : HasCompactSupport (fun z ↦ A.weight m r a c j k z *
      (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) α) := hsw.mul_right
  have h2 : HasCompactSupport (fun z ↦
      fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) *
        (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) α) :=
    (hsdw.comp_left (g := fun L ↦ L (EuclideanSpace.single i 1)) (by simp)).mul_right
  have h3 : HasCompactSupport (fun z ↦
      fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) *
        (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α) :=
    (hsdw.comp_left (g := fun L ↦ L (EuclideanSpace.single l 1)) (by simp)).mul_right
  exact (h1.add h2).add h3

/-- Time-independent `HolderSpace` zeroth-order error coefficient. -/
def errC0Holder (m r : Fin A.N) (a c j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  ∑ i : Fin A.n, ∑ l : Fin A.n,
    A.a0Holder m i l * HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_errC0Fn m r a c j k i l).of_le (by simp))
      (A.hasCompactSupport_errC0Fn m r a c j k i l)

/-- Time-independent `HolderSpace` first-order error coefficient. -/
def errC1Holder (m r : Fin A.N) (a c j k α : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  ∑ i : Fin A.n, ∑ l : Fin A.n,
    A.a0Holder m i l * HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_errC1Fn m r a c j k i l α).of_le (by simp))
      (A.hasCompactSupport_errC1Fn m r a c j k i l α)

theorem errC0Holder_apply (m r : Fin A.N) (a c j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.errC0Holder m r a c j k z =
      ∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z * A.errC0Fn m r a c j k i l z := by
  have hev {ι : Type} (s : Finset ι)
      (g : ι → HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ) :
      (∑ x ∈ s, g x) z = ∑ x ∈ s, g x z := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA z) g s
  unfold errC0Holder
  rw [hev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hev]
  refine Finset.sum_congr rfl fun l _ ↦ by simp [HolderSpace.mul_apply]

theorem errC1Holder_apply (m r : Fin A.N) (a c j k α : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.errC1Holder m r a c j k α z =
      ∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z * A.errC1Fn m r a c j k i l α z := by
  have hev {ι : Type} (s : Finset ι)
      (g : ι → HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ) :
      (∑ x ∈ s, g x) z = ∑ x ∈ s, g x z := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA z) g s
  unfold errC1Holder
  rw [hev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hev]
  refine Finset.sum_congr rfl fun l _ ↦ by simp [HolderSpace.mul_apply]

/-- Lower-order commutator error for a single summand of `chartOpL m ∘ recX`. -/
def errTermL {T : ℝ} (hT : 0 < T) (m r : Fin A.N) (a c j k : Fin A.n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT →L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  (ContinuousLinearMap.mul ℝ _ (HolderSpace.compSlabSpaceL (A.errC0Holder m r a c j k))).comp
    ((A.pullbackYL hT r m).comp (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one)) +
  ∑ α : Fin A.n,
    (ContinuousLinearMap.mul ℝ _ (HolderSpace.compSlabSpaceL (A.errC1Holder m r a c j k α))).comp
      ((A.pullbackYL hT r m).comp
        ((HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single α (1 : ℝ)))).comp
          (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one)))

theorem errTermL_apply {T : ℝ} (hT : 0 < T) (m r : Fin A.N) (a c j k : Fin A.n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.errTermL hT m r a c j k u p =
      A.errC0Holder m r a c j k (p : ParabolicSpaceTime _).space *
        u (slabSpaceMap (A.ΦExt r m) p) +
      ∑ α : Fin A.n, A.errC1Holder m r a c j k α (p : ParabolicSpaceTime _).space *
        ParabolicC2HolderSpace.spatialFDerivL u (slabSpaceMap (A.ΦExt r m) p)
          (EuclideanSpace.single α 1) := by
  have hev {ι : Type} (s : Finset ι)
      (g : ι → HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
      (∑ x ∈ s, g x) p = ∑ x ∈ s, g x p := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA p) g s
  unfold errTermL
  rw [add_apply, HolderSpace.add_apply, FunLike.coe_sum, Finset.sum_apply, hev]
  congr 1
  · simp [HolderSpace.mul_apply]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [HolderSpace.mul_apply]

/-- Ambient lower-order commutator error `errAmbL : AmbX →L[ℝ] AmbY`. -/
def errAmbL {T : ℝ} (hT : 0 < T) : A.AmbX hT →L[ℝ] A.AmbY hT :=
  ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      (A.errTermL hT m r a c j k).comp (A.projAmbX hT r a c)

theorem errAmbL_apply {T : ℝ} (hT : 0 < T) (v : A.AmbX hT) (m : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.errAmbL hT v m j k p = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      A.errTermL hT m r a c j k (v r a c) p := by
  have hev {ι : Type} (s : Finset ι)
      (g : ι → HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
      (∑ x ∈ s, g x) p = ∑ x ∈ s, g x p := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA p) g s
  have hcomp : A.errAmbL hT v m j k =
      ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, A.errTermL hT m r a c j k (v r a c) := by
    change (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (A.errTermL hT m r a c j k).comp (A.projAmbX hT r a c)) v = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hcomp, hev]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hev]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hev]

theorem exists_norm_errAmbL_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T) (v : A.AmbX hT),
      ‖A.errAmbL hT v‖ ≤ C * ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖) := by
  choose Cp hCp0 hCp using fun r m ↦ A.exists_norm_pullbackYL_le r m
  let M (m r : Fin A.N) (a c j k : Fin A.n) : ℝ :=
    (‖A.errC0Holder m r a c j k‖ + ∑ α : Fin A.n, ‖A.errC1Holder m r a c j k α‖) * Cp r m
  have hM0 : ∀ m r a c j k, 0 ≤ M m r a c j k := fun m r a c j k ↦
    mul_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (hCp0 r m)
  let C : ℝ := ∑ m : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, M m r a c j k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hM0 _ _ _ _ _ _
  have hM_le (m r : Fin A.N) (a c j k : Fin A.n) : M m r a c j k ≤ C := by
    have hnn1 : ∀ m' j' k' r' a', 0 ≤ ∑ c', M m' r' a' c' j' k' := fun _ _ _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hM0 _ _ _ _ _ _
    have hnn2 : ∀ m' j' k' r', 0 ≤ ∑ a', ∑ c', M m' r' a' c' j' k' := fun _ _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hnn1 _ _ _ _ _
    have hnn3 : ∀ m' j' k', 0 ≤ ∑ r', ∑ a', ∑ c', M m' r' a' c' j' k' := fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hnn2 _ _ _ _
    exact (Finset.single_le_sum (fun c' _ ↦ hM0 m r a c' j k) (Finset.mem_univ c)).trans <|
      (Finset.single_le_sum (fun a' _ ↦ hnn1 m j k r a') (Finset.mem_univ a)).trans <|
      (Finset.single_le_sum (fun r' _ ↦ hnn2 m j k r') (Finset.mem_univ r)).trans <|
      (Finset.single_le_sum (fun k' _ ↦ hnn3 m j k') (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn3 m j' k')
        (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ hnn3 m' j' k') (Finset.mem_univ m)
  refine ⟨C, hC0, fun {T} hT v ↦ ?_⟩
  let S : ℝ := ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
    (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
      ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)]; intro m
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)]; intro j
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)]; intro k
  have hcomp : A.errAmbL hT v m j k =
      ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, A.errTermL hT m r a c j k (v r a c) := by
    change (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (A.errTermL hT m r a c j k).comp (A.projAmbX hT r a c)) v = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hcomp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  have hterm : ‖A.errTermL hT m r a c j k (v r a c)‖ ≤ M m r a c j k *
      (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
        ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖) := by
    unfold errTermL
    rw [add_apply, FunLike.coe_sum, Finset.sum_apply]
    refine (norm_add_le _ _).trans ?_
    have h0 : ‖HolderSpace.compSlabSpaceL (A.errC0Holder m r a c j k) *
        A.pullbackYL hT r m (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c))‖ ≤
        ‖A.errC0Holder m r a c j k‖ * Cp r m *
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ := by
      calc _ ≤ ‖HolderSpace.compSlabSpaceL (A.errC0Holder m r a c j k)‖ *
              ‖A.pullbackYL hT r m
                (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c))‖ :=
            norm_mul_le _ _
        _ ≤ ‖A.errC0Holder m r a c j k‖ *
              (Cp r m * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖) :=
            mul_le_mul (HolderSpace.norm_compSlabSpaceL_apply_le _)
              ((A.pullbackYL hT r m).le_of_opNorm_le (hCp r m hT) _)
              (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have h1 : ‖∑ α : Fin A.n,
          HolderSpace.compSlabSpaceL (A.errC1Holder m r a c j k α) *
            A.pullbackYL hT r m (HolderSpace.compLeftL
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ)))
              (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)))‖ ≤
        (∑ α : Fin A.n, ‖A.errC1Holder m r a c j k α‖) * Cp r m *
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      have hcompL : ‖HolderSpace.compLeftL
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ)))
            (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c))‖ ≤
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖ := by
        have hle := (HolderSpace.compLeftL (α := dtAlpha)
          (X := slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T)
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ)))).le_of_opNorm_le
          ((HolderSpace.norm_compLeftL_le _).trans (norm_applyCLM_single_le α))
          (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c))
        simpa only [one_mul] using hle
      calc _ ≤ ‖HolderSpace.compSlabSpaceL (A.errC1Holder m r a c j k α)‖ *
              ‖A.pullbackYL hT r m (HolderSpace.compLeftL
                (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ)))
                (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)))‖ :=
            norm_mul_le _ _
        _ ≤ ‖A.errC1Holder m r a c j k α‖ *
              (Cp r m * ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖) :=
            mul_le_mul (HolderSpace.norm_compSlabSpaceL_apply_le _)
              (((A.pullbackYL hT r m).le_of_opNorm_le (hCp r m hT) _).trans
                (mul_le_mul_of_nonneg_left hcompL (hCp0 r m)))
              (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have h0' : ‖A.errC0Holder m r a c j k‖ * Cp r m *
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ ≤
        M m r a c j k * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (hCp0 r m)
    have h1' : (∑ α : Fin A.n, ‖A.errC1Holder m r a c j k α‖) * Cp r m *
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖ ≤
        M m r a c j k *
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (hCp0 r m)
    change ‖HolderSpace.compSlabSpaceL (A.errC0Holder m r a c j k) *
        A.pullbackYL hT r m (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c))‖ +
      ‖∑ α : Fin A.n, HolderSpace.compSlabSpaceL (A.errC1Holder m r a c j k α) *
        A.pullbackYL hT r m (HolderSpace.compLeftL
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ)))
          (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)))‖ ≤ _
    linarith
  exact hterm.trans (mul_le_mul_of_nonneg_right (hM_le m r a c j k)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem spatialFDerivL_pullback_coord {T : ℝ} (hT : 0 < T) (m r : Fin A.N)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) (h : EuclideanSpace ℝ (Fin A.n)) :
    ParabolicC2HolderSpace.spatialFDerivL (A.pullbackC2L hT r m u) (slabMk z t) h =
      ∑ α : Fin A.n, (fderiv ℝ (A.ΦExt r m) z h) α *
        ParabolicC2HolderSpace.spatialFDerivL u (slabSpaceMap (A.ΦExt r m) (slabMk z t))
          (EuclideanSpace.single α 1) := by
  have hU_der := A.pullbackC2L_derivs hT r m u (slabMk z t)
  rw [hU_der.2.1 h, space_slabMk]
  conv_lhs => rw [euclideanSpace_eq_sum_single (fderiv ℝ (A.ΦExt r m) z h)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by simp

private theorem spatialSecondFDerivL_pullback_coord {T : ℝ} (hT : 0 < T) (m r : Fin A.N)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) (i l : Fin A.n) :
    ParabolicC2HolderSpace.spatialSecondFDerivL (A.pullbackC2L hT r m u) (slabMk z t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      (∑ α : Fin A.n, ∑ β : Fin A.n,
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
            (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
            ParabolicC2HolderSpace.spatialSecondFDerivL u (slabSpaceMap (A.ΦExt r m) (slabMk z t))
              (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)) +
        ∑ α : Fin A.n,
          (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) α *
            ParabolicC2HolderSpace.spatialFDerivL u (slabSpaceMap (A.ΦExt r m) (slabMk z t))
              (EuclideanSpace.single α 1) := by
  have hU_der := A.pullbackC2L_derivs hT r m u (slabMk z t)
  rw [hU_der.2.2, space_slabMk]
  congr 1
  · conv_lhs =>
      rw [euclideanSpace_eq_sum_single (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1))]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul]
    conv_lhs =>
      arg 2
      rw [euclideanSpace_eq_sum_single (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1))]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by
      rw [map_smul, smul_eq_mul]; ring
  · conv_lhs =>
      rw [euclideanSpace_eq_sum_single (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by simp

private theorem spatialSecondFDerivL_mulSmooth_pullback {T : ℝ} (hT : 0 < T) (m r : Fin A.N)
    (a c j k : Fin A.n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) (i l : Fin A.n) :
    ParabolicC2HolderSpace.spatialSecondFDerivL
        (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
          (A.hasCompactSupport_weight m r a c j k) (A.pullbackC2L hT r m u)) (slabMk z t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      A.weight m r a c j k z * (∑ α : Fin A.n, ∑ β : Fin A.n,
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
            (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
            ParabolicC2HolderSpace.spatialSecondFDerivL u (slabSpaceMap (A.ΦExt r m) (slabMk z t))
              (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)) +
      (∑ α : Fin A.n, A.errC1Fn m r a c j k i l α z *
          ParabolicC2HolderSpace.spatialFDerivL u (slabSpaceMap (A.ΦExt r m) (slabMk z t))
            (EuclideanSpace.single α 1)) +
      A.errC0Fn m r a c j k i l z * u (slabSpaceMap (A.ΦExt r m) (slabMk z t)) := by
  let p := slabMk z t
  let Φp := slabSpaceMap (A.ΦExt r m) p
  let uPb := A.pullbackC2L hT r m u
  let W := ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hT) dtAlpha_le_one
    (A.contDiff_weight m r a c j k) (A.hasCompactSupport_weight m r a c j k)
  have hW_der := ofCompactSupportSmooth_derivs hT (A.contDiff_weight m r a c j k)
    (A.hasCompactSupport_weight m r a c j k) p
  have hleib : ParabolicC2HolderSpace.spatialSecondFDerivL
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
        (A.hasCompactSupport_weight m r a c j k) uPb) p
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      ParabolicC2HolderSpace.valueL W p *
          ParabolicC2HolderSpace.spatialSecondFDerivL uPb p
            (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) +
        ParabolicC2HolderSpace.spatialFDerivL W p (EuclideanSpace.single i 1) *
          ParabolicC2HolderSpace.spatialFDerivL uPb p (EuclideanSpace.single l 1) +
        (ParabolicC2HolderSpace.spatialFDerivL W p (EuclideanSpace.single l 1) *
          ParabolicC2HolderSpace.spatialFDerivL uPb p (EuclideanSpace.single i 1) +
        ParabolicC2HolderSpace.spatialSecondFDerivL W p (EuclideanSpace.single i 1)
            (EuclideanSpace.single l 1) *
          ParabolicC2HolderSpace.valueL uPb p) := by
    rw [mulSmoothC2L_eq]
    exact (ContinuousLinearMap.mul ℝ ℝ).spatialSecondFDerivL_compParabolicC2Holder₂
      (hα := dtAlpha_le_one) W uPb p (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
  have hW0 : ParabolicC2HolderSpace.valueL W p = A.weight m r a c j k z := by
    simpa only [W, p, space_slabMk, ParabolicC2HolderSpace.valueL_apply] using
      ParabolicC2HolderSpace.ofCompactSupportSmooth_apply
        (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
        (A.hasCompactSupport_weight m r a c j k) p
  have hW1i : ParabolicC2HolderSpace.spatialFDerivL W p (EuclideanSpace.single i 1) =
      fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) := by
    have h := congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hW_der.2.1
    simpa only [W, p, space_slabMk] using h
  have hW1l : ParabolicC2HolderSpace.spatialFDerivL W p (EuclideanSpace.single l 1) =
      fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) := by
    have h := congrArg (fun L ↦ L (EuclideanSpace.single l 1)) hW_der.2.1
    simpa only [W, p, space_slabMk] using h
  have hW2 : ParabolicC2HolderSpace.spatialSecondFDerivL W p (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1) = A.errC0Fn m r a c j k i l z := by
    have h := congrArg (fun L ↦ L (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))
      hW_der.2.2
    simpa only [W, p, space_slabMk, errC0Fn] using h
  have hU0 : ParabolicC2HolderSpace.valueL uPb p = u Φp := by
    simpa only [ParabolicC2HolderSpace.valueL_apply] using A.pullbackC2L_apply hT r m u p
  let A2 : ℝ := ∑ α : Fin A.n, ∑ β : Fin A.n,
    (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
      (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
      ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
        (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)
  let B0 : Fin A.n → ℝ := fun α ↦
    (fderiv ℝ (fderiv ℝ (A.ΦExt r m)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) α *
      ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1)
  let Bl : Fin A.n → ℝ := fun α ↦
    (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) α *
      ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1)
  let Bi : Fin A.n → ℝ := fun α ↦
    (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
      ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1)
  have hcomb : ParabolicC2HolderSpace.spatialSecondFDerivL
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
        (A.hasCompactSupport_weight m r a c j k) uPb) p
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      A.weight m r a c j k z * (A2 + ∑ α, B0 α) +
        fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) * (∑ α, Bl α) +
        (fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) * (∑ α, Bi α) +
          A.errC0Fn m r a c j k i l z * u Φp) := by
    calc _ = _ := hleib
      _ = _ := by
          congr 1
          · congr 1
            · exact congrArg₂ (· * ·) hW0 (A.spatialSecondFDerivL_pullback_coord hT m r u z t i l)
            · exact congrArg₂ (· * ·) hW1i
                (A.spatialFDerivL_pullback_coord hT m r u z t (EuclideanSpace.single l 1))
          · congr 1
            · exact congrArg₂ (· * ·) hW1l
                (A.spatialFDerivL_pullback_coord hT m r u z t (EuclideanSpace.single i 1))
            · exact congrArg₂ (· * ·) hW2 hU0
  have hsum3 :
      A.weight m r a c j k z * (∑ α, B0 α) +
        fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single i 1) * (∑ α, Bl α) +
        fderiv ℝ (A.weight m r a c j k) z (EuclideanSpace.single l 1) * (∑ α, Bi α) =
      ∑ α : Fin A.n, A.errC1Fn m r a c j k i l α z *
        ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by simp only [B0, Bl, Bi, errC1Fn]; ring
  rw [hcomb, mul_add]
  change _ = A.weight m r a c j k z * A2 + _ + _
  linarith

private theorem a0_mul_spatialSecondFDerivL_mulSmooth_pullback {T : ℝ} (hT : 0 < T)
    (m r : Fin A.N) (a c j k : Fin A.n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) :
    ∑ i : Fin A.n, ∑ l : Fin A.n,
      A.a0 m i l z *
        ParabolicC2HolderSpace.spatialSecondFDerivL
          (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
            (A.hasCompactSupport_weight m r a c j k) (A.pullbackC2L hT r m u)) (slabMk z t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
    A.weight m r a c j k z * (∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z *
      (∑ α : Fin A.n, ∑ β : Fin A.n,
        (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
          ParabolicC2HolderSpace.spatialSecondFDerivL u
            (slabSpaceMap (A.ΦExt r m) (slabMk z t))
            (EuclideanSpace.single α 1) (EuclideanSpace.single β 1))) +
    A.errTermL hT m r a c j k u (slabMk z t) := by
  let p := slabMk z t
  let Φp := slabSpaceMap (A.ΦExt r m) p
  let w := A.weight m r a c j k
  have hsd_prod (i l : Fin A.n) :=
    A.spatialSecondFDerivL_mulSmooth_pullback hT m r a c j k u z t i l
  simp_rw [hsd_prod, mul_add]
  simp_rw [Finset.sum_add_distrib]
  have hP : ∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z * (w z *
        ∑ α : Fin A.n, ∑ β : Fin A.n,
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
            (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
            ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
              (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)) =
      w z * ∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z *
        ∑ α : Fin A.n, ∑ β : Fin A.n,
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
            (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
            ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
              (EuclideanSpace.single α 1) (EuclideanSpace.single β 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hE1 : ∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z *
        (∑ α : Fin A.n, A.errC1Fn m r a c j k i l α z *
          ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1)) =
      ∑ α : Fin A.n, A.errC1Holder m r a c j k α z *
        ParabolicC2HolderSpace.spatialFDerivL u Φp (EuclideanSpace.single α 1) := by
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [A.errC1Holder_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hE0 : ∑ i : Fin A.n, ∑ l : Fin A.n,
        A.a0 m i l z * (A.errC0Fn m r a c j k i l z * u Φp) =
      A.errC0Holder m r a c j k z * u Φp := by
    rw [A.errC0Holder_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [A.errTermL_apply, space_slabMk]
  change _ + _ + _ = _
  rw [hP, hE1, hE0]
  ring

private theorem principal_symbol_pullback_eq_on_K₀ {T : ℝ} (hT : 0 < T) (m r : Fin A.N)
    (a c j k : Fin A.n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.K₀ m) (t : Icc 0 T) :
    let Φp := slabSpaceMap (A.ΦExt r m) (slabMk z t)
    A.weight m r a c j k z * (∑ i : Fin A.n, ∑ l : Fin A.n, A.a0 m i l z *
      (∑ α : Fin A.n, ∑ β : Fin A.n,
        (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single i 1)) α *
          (fderiv ℝ (A.ΦExt r m) z (EuclideanSpace.single l 1)) β *
          ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
            (EuclideanSpace.single α 1) (EuclideanSpace.single β 1))) =
    A.weight m r a c j k z * (∑ α : Fin A.n, ∑ β : Fin A.n,
      A.a0 r α β (A.ΦExt r m z) *
        ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
          (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)) := by
  intro Φp
  by_cases hKov : z ∈ A.Kov m r
  · congr 1
    have hzV : z ∈ A.V m := A.K₀_subset_V m hz
    have hζm : A.ζ m z = 1 := A.ζ_eq_one_of_mem_K₀ hz
    have hW : z ∈ A.W m r := A.Kov_subset_W m r hKov
    let y := A.φInv m z
    have hym : y ∈ A.U m := A.φInv_mem_U hzV
    have hyr : y ∈ A.U r := (A.mem_W_iff.mp hW).2
    have hφmy : A.φ m y = z := A.φ_φInv hzV
    have hev : A.ΦExt r m =ᶠ[𝓝 z] A.Φ r m := A.ΦExt_eventuallyEq_of_mem_Kov hKov
    have hΦeq : A.ΦExt r m z = A.φ r y := hev.eq_of_nhds.trans (A.Φ_def r m z)
    have hfd_eq : fderiv ℝ (A.ΦExt r m) z = fderiv ℝ (A.Φ r m) z := hev.fderiv_eq
    have hφry_K₀ : A.φ r y ∈ A.K₀ r := by
      rcases A.mem_Kov_iff.mp hKov with ⟨y', ⟨⟨z', hz'ζ, hy'z'⟩, hy'ρ⟩, hy'φ⟩
      have hz'V : z' ∈ A.V m := A.mem_V_of_mem_tsupport_ζ hz'ζ
      have hy'U : y' ∈ A.U m := hy'z' ▸ A.φInv_mem_U hz'V
      have hy_eq : y = y' := by
        change A.φInv m z = y'
        rw [← hy'φ, A.φInv_φ hy'U]
      exact hy_eq ▸ A.φ_mem_K₀_of_mem_tsupport_ρ hy'ρ
    have ha0m (i l : Fin A.n) : A.a0 m i l z = (A.G₀Mat m (A.φ m y))⁻¹ i l := by
      rw [hφmy, A.a0_eq_G₀Inv_of_ζ_eq_one hzV hζm]
    have ha0r (α β : Fin A.n) : A.a0 r α β (A.ΦExt r m z) = (A.G₀Mat r (A.φ r y))⁻¹ α β := by
      rw [hΦeq, A.a0_eq_G₀Inv_of_ζ_eq_one (A.K₀_subset_V r hφry_K₀)
        (A.ζ_eq_one_of_mem_K₀ hφry_K₀)]
    simp_rw [ha0m, ha0r, hfd_eq, ← A.J_def, ← hφmy]
    have hreord :
        ∑ i : Fin A.n, ∑ l : Fin A.n, (A.G₀Mat m (A.φ m y))⁻¹ i l *
          (∑ α : Fin A.n, ∑ β : Fin A.n,
            A.J r m (A.φ m y) α i * A.J r m (A.φ m y) β l *
              ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
                (EuclideanSpace.single α 1) (EuclideanSpace.single β 1)) =
        ∑ α : Fin A.n, ∑ β : Fin A.n,
          (∑ i : Fin A.n, ∑ l : Fin A.n,
            A.J r m (A.φ m y) α i * (A.G₀Mat m (A.φ m y))⁻¹ i l *
              A.J r m (A.φ m y) β l) *
            ParabolicC2HolderSpace.spatialSecondFDerivL u Φp
              (EuclideanSpace.single α 1) (EuclideanSpace.single β 1) := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hreord]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [A.G₀Inv_transform hym hyr α β]
  · have hw0 : A.weight m r a c j k z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hKov (A.tsupport_weight_subset_Kov m r a c j k h)
    rw [hw0, zero_mul, zero_mul]

/-- Principal-symbol cancellation for one term of `chartOpL m ∘ recX` on `K₀ m`. -/
theorem chartOpL_mulSmooth_pullback_on_K₀ {T : ℝ} (hT : 0 < T) (m r : Fin A.N)
    (a c j k : Fin A.n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.K₀ m) (t : Icc 0 T) :
    A.chartOpL hT m
        (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
          (A.hasCompactSupport_weight m r a c j k) (A.pullbackC2L hT r m u))
        (slabMk z t) =
      A.weight m r a c j k z * A.chartOpL hT r u (slabSpaceMap (A.ΦExt r m) (slabMk z t)) -
        A.errTermL hT m r a c j k u (slabMk z t) := by
  let p := slabMk z t
  let Φp := slabSpaceMap (A.ΦExt r m) p
  have hW_der := ofCompactSupportSmooth_derivs hT (A.contDiff_weight m r a c j k)
    (A.hasCompactSupport_weight m r a c j k) p
  have hU_der := A.pullbackC2L_derivs hT r m u p
  have htd : ParabolicC2HolderSpace.timeDerivL
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
        (A.hasCompactSupport_weight m r a c j k) (A.pullbackC2L hT r m u)) p =
      A.weight m r a c j k z * ParabolicC2HolderSpace.timeDerivL u Φp := by
    rw [mulSmoothC2L_eq, ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂, hW_der.1, hU_der.1]
    simp [p, Φp]
  have hsum_split := A.a0_mul_spatialSecondFDerivL_mulSmooth_pullback hT m r a c j k u z t
  have hprinc := A.principal_symbol_pullback_eq_on_K₀ hT m r a c j k u hz t
  rw [A.chartOpL_apply, space_slabMk]
  change ParabolicC2HolderSpace.timeDerivL _ p - _ = _
  rw [htd, hsum_split, hprinc, A.chartOpL_apply]
  have hΦs : (Φp : ParabolicSpaceTime _).space = A.ΦExt r m z := by simp [Φp, p]
  rw [hΦs]
  ring

theorem K₀_subset_interior_ζ_inter_V (m : Fin A.N) :
    A.K₀ m ⊆ interior (A.ζ m ⁻¹' {1}) ∩ A.V m := by
  intro z hz
  refine ⟨?_, A.K₀_subset_V m hz⟩
  have h1 : z ∈ interior (A.ψ m ⁻¹' {1}) := A.hψ_one m (by
    rcases A.mem_K₀_iff.mp hz with ⟨y, hy, rfl⟩
    exact ⟨y, hy, (A.φ_def m y).symm⟩)
  have h2 : z ∈ tsupport (A.ψ m) :=
    subset_tsupport (A.ψ m) (by
      have : A.ψ m z = 1 := interior_subset h1
      rw [Function.mem_support, this]; exact one_ne_zero)
  have h3 : z ∈ interior (A.χ m ⁻¹' {1}) := A.hχ_one m h2
  have h4 : z ∈ tsupport (A.χ m) :=
    subset_tsupport (A.χ m) (by
      have : A.χ m z = 1 := interior_subset h3
      rw [Function.mem_support, this]; exact one_ne_zero)
  exact A.hζ_one m h4

/-- Exact error representation `(L0 (R f) - f).1 = - glueYRaw (errAmbL (solveAmbL f.1))`. -/
theorem L0_R_sub_self_val {T : ℝ} (hT : 0 < T) (f : A.TensorY hT) :
    (A.L0 hT (A.R hT f) - f).val = - A.glueYRaw hT (A.errAmbL hT (A.solveAmbL hT f.val)) := by
  let v := A.solveAmbL hT f.val
  have hsub : (A.L0 hT (A.R hT f) - f).val =
      A.glueYRaw hT (A.chartOpAmbL hT (A.recX hT (A.glueXRaw hT v)) - A.recY hT f.val) := by
    rw [AddSubgroupClass.coe_sub, A.L0_apply_val hT, A.R_apply_val hT, map_sub,
      A.glueYRaw_recY_eq hT f]
  rw [hsub, ← map_neg]
  refine A.glueYRaw_congr_on_K₀ hT fun m j k z hz t ↦ ?_
  let S : Set (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :=
    {q | (q : ParabolicSpaceTime _).space ∈ interior (A.ζ m ⁻¹' {1}) ∩ A.V m}
  have hS_open : IsOpen S :=
    (isOpen_interior.inter (A.isOpen_V m)).preimage
      (ParabolicSpaceTime.continuous_space.comp continuous_subtypeVal)
  have hpS : slabMk z t ∈ S := by
    simpa [S, space_slabMk] using A.K₀_subset_interior_ζ_inter_V m hz
  have hEqOn : EqOn (A.recX hT (A.glueXRaw hT v) m j k) (A.recX hT v m j k) S := by
    intro q hq
    obtain ⟨zq, tq, rfl⟩ : ∃ zq tq, slabMk zq tq = q := ⟨_, _, slabMk_space_slabTime q⟩
    have hzq : zq ∈ interior (A.ζ m ⁻¹' {1}) ∩ A.V m := by simpa [S] using hq
    exact A.recX_glueXRaw_eq_of_ζ_eq_one hT v hzq.2 (interior_subset hzq.1) j k tq
  have hloc : A.chartOpL hT m (A.recX hT (A.glueXRaw hT v) m j k) (slabMk z t) =
      A.chartOpL hT m (A.recX hT v m j k) (slabMk z t) := by
    rw [A.chartOpL_apply, A.chartOpL_apply,
      ParabolicC2HolderSpace.eqOn_timeDerivL_of_eqOn hS_open hEqOn hpS]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ParabolicC2HolderSpace.eqOn_spatialSecondFDerivL_of_eqOn hS_open hEqOn hpS]
  have hev {ι : Type} (s : Finset ι)
      (g : ι → HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
      (∑ x ∈ s, g x) (slabMk z t) = ∑ x ∈ s, g x (slabMk z t) := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA (slabMk z t)) g s
  have hexp : A.chartOpL hT m (A.recX hT v m j k) (slabMk z t) =
      A.recY hT f.val m j k (slabMk z t) - A.errAmbL hT v m j k (slabMk z t) := by
    rw [A.recX_eq_sum, map_sum, hev]
    have hsum1 : ∑ r : Fin A.N, A.chartOpL hT m (∑ a : Fin A.n, ∑ c : Fin A.n,
          mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight m r a c j k)
            (A.hasCompactSupport_weight m r a c j k) (A.pullbackC2L hT r m (v r a c)))
          (slabMk z t) =
        ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          (A.weight m r a c j k z * f.val r a c (slabSpaceMap (A.ΦExt r m) (slabMk z t)) -
            A.errTermL hT m r a c j k (v r a c) (slabMk z t)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, hev]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, hev]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [A.chartOpL_mulSmooth_pullback_on_K₀ hT m r a c j k (v r a c) hz t]
      dsimp only [v]
      rw [A.solveAmbL_apply, A.chartOpL_solveChartL]
    rw [hsum1, A.recY_apply, A.errAmbL_apply, space_slabMk]
    simp_rw [Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, Pi.neg_apply, HolderSpace.sub_apply, HolderSpace.neg_apply,
    A.chartOpAmbL_apply, hloc, hexp]
  ring

/-! ### 4. Small-Time Contraction and Neumann-Series Right Inverse -/

/-- Parametrix defect `L0 ∘ R - id` on `TensorY hT`. -/
def paramError {T : ℝ} (hT : 0 < T) : A.TensorY hT →L[ℝ] A.TensorY hT :=
  (A.L0 hT).comp (A.R hT) - ContinuousLinearMap.id ℝ (A.TensorY hT)

theorem exists_norm_paramError_le_half :
    ∃ T₀ > 0, T₀ ≤ 1 ∧ ∀ {T : ℝ} (hT : 0 < T), T ≤ T₀ → ‖A.paramError hT‖ ≤ 1 / 2 := by
  obtain ⟨Cg, hCg0, hCg⟩ := A.exists_norm_glueYRaw_le
  obtain ⟨Ce, hCe0, hCe⟩ := A.exists_norm_errAmbL_le
  obtain ⟨Cs, hCs_pos, hCs⟩ := A.exists_norm_solveChartL_apply_le
  let K : ℝ := (Cg + 1) * (Ce + 1) * (A.N * A.n * A.n + 1) * Cs
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := ParabolicC2HolderSpace.exists_small_time_lower_order_le
    (E := EuclideanSpace ℝ (Fin A.n)) (F := ℝ) dtAlpha_lt_one (η := 1 / (2 * K)) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, min_le_left 1 δ, fun {T} hT hT0 ↦ ?_⟩
  have hT1 : T ≤ 1 := hT0.trans (min_le_left 1 δ)
  have hTδ : T - 0 ≤ δ := by linarith [hT0.trans (min_le_right 1 δ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  let v := A.solveAmbL hT f.val
  have hv_le (r : Fin A.N) (a c : Fin A.n) : ‖v r a c‖ ≤ Cs * ‖f‖ := by
    dsimp only [v]
    rw [A.solveAmbL_apply]
    have hf_le : ‖f.val r a c‖ ≤ ‖f‖ := by
      rw [← Submodule.norm_coe f]
      exact ((norm_le_pi_norm (f.val r a) c).trans (norm_le_pi_norm (f.val r) a)).trans
        (norm_le_pi_norm f.val r)
    exact (hCs hT hT1 r (f.val r a c)).trans (mul_le_mul_of_nonneg_left hf_le hCs_pos.le)
  have hlo (r : Fin A.N) (a c : Fin A.n) :
      ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
        ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖ ≤
      (1 / (2 * K)) * (Cs * ‖f‖) := by
    have htr : ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ (v r a c) = 0 := by
      dsimp only [v]
      rw [A.solveAmbL_apply]
      exact A.spatialTrace_solveChartL hT r (f.val r a c)
    exact (hδ hTδ (v r a c) htr).trans (mul_le_mul_of_nonneg_left (hv_le r a c) (by positivity))
  have hsum_lo : ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
        ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖) ≤
      (A.N * A.n * A.n : ℝ) * ((1 / (2 * K)) * (Cs * ‖f‖)) := by
    have h1 : ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (v r a c)‖ +
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (v r a c)‖) ≤
        ∑ _r : Fin A.N, ∑ _a : Fin A.n, ∑ _c : Fin A.n, (1 / (2 * K)) * (Cs * ‖f‖) :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun c _ ↦ hlo r a c
    refine h1.trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hnorm_eq : ‖A.paramError hT f‖ = ‖A.glueYRaw hT (A.errAmbL hT v)‖ := by
    rw [← Submodule.norm_coe (A.paramError hT f)]
    have hpe : (A.paramError hT f).val = (A.L0 hT (A.R hT f) - f).val := by
      simp [paramError]
    rw [hpe, A.L0_R_sub_self_val hT f, norm_neg]
  rw [hnorm_eq]
  have h1 : ‖A.glueYRaw hT (A.errAmbL hT v)‖ ≤ Cg * ‖A.errAmbL hT v‖ :=
    (A.glueYRaw hT).le_of_opNorm_le (hCg hT) _
  have h2 : ‖A.errAmbL hT v‖ ≤ Ce * ((A.N * A.n * A.n : ℝ) * ((1 / (2 * K)) * (Cs * ‖f‖))) :=
    (hCe hT v).trans (mul_le_mul_of_nonneg_left hsum_lo hCe0)
  have hprod : Cg * Ce * (A.N * A.n * A.n : ℝ) * Cs ≤ K := by
    have h1' : Cg ≤ Cg + 1 := le_add_of_nonneg_right zero_le_one
    have h2' : Ce ≤ Ce + 1 := le_add_of_nonneg_right zero_le_one
    have h3' : (A.N * A.n * A.n : ℝ) ≤ A.N * A.n * A.n + 1 := le_add_of_nonneg_right zero_le_one
    have h12 : Cg * Ce ≤ (Cg + 1) * (Ce + 1) := mul_le_mul h1' h2' hCe0 (by linarith)
    have h123 : Cg * Ce * (A.N * A.n * A.n : ℝ) ≤ (Cg + 1) * (Ce + 1) * (A.N * A.n * A.n + 1) :=
      mul_le_mul h12 h3' (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h123 hCs_pos.le
  calc ‖A.glueYRaw hT (A.errAmbL hT v)‖
      ≤ Cg * (Ce * ((A.N * A.n * A.n : ℝ) * ((1 / (2 * K)) * (Cs * ‖f‖)))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hCg0)
    _ = (Cg * Ce * (A.N * A.n * A.n : ℝ) * Cs) * (1 / (2 * K)) * ‖f‖ := by ring
    _ ≤ K * (1 / (2 * K)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity))
          (norm_nonneg f)
    _ = (1 / 2) * ‖f‖ := by field_simp [hK_pos.ne']

/-- **Uniform short-time right inverse for `L0`**: there exist `T₀ > 0` and `C_S > 0` such that
for every `0 < T ≤ T₀`, `L0 hT` admits a continuous right inverse `S` with `‖S‖ ≤ C_S`. -/
theorem exists_rightInverse_L0 :
    ∃ T₀ > 0, ∃ C_S > 0, ∀ {T : ℝ} (hT : 0 < T), T ≤ T₀ →
      ∃ S : A.TensorY hT →L[ℝ] A.TensorX hT,
        ‖S‖ ≤ C_S ∧ (A.L0 hT).comp S = ContinuousLinearMap.id ℝ (A.TensorY hT) := by
  obtain ⟨T₀, hT₀_pos, hT₀_le1, hE⟩ := A.exists_norm_paramError_le_half
  obtain ⟨CR, hCR_pos, hCR⟩ := A.exists_norm_R_le
  refine ⟨T₀, hT₀_pos, 2 * CR, by positivity, fun {T} hT hT0 ↦ ?_⟩
  have hE_half : ‖A.paramError hT‖ ≤ 1 / 2 := hE hT hT0
  have hlt1 : ‖-A.paramError hT‖ < 1 := by rw [norm_neg]; linarith
  let U : (A.TensorY hT →L[ℝ] A.TensorY hT)ˣ := Units.oneSub (-A.paramError hT) hlt1
  let V : A.TensorY hT →L[ℝ] A.TensorY hT := ↑(U⁻¹)
  have hU_eq : (U : A.TensorY hT →L[ℝ] A.TensorY hT) = (A.L0 hT).comp (A.R hT) := by
    rw [Units.val_oneSub, sub_neg_eq_add]
    ext y
    simp [paramError, ContinuousLinearMap.one_def]
  have hUV : ((A.L0 hT).comp (A.R hT)).comp V = ContinuousLinearMap.id ℝ (A.TensorY hT) := by
    rw [← hU_eq]
    exact U.mul_inv
  have hV_norm : ‖V‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    have hy : (A.L0 hT).comp (A.R hT) (V y) = y := by
      have := congrArg (fun L : A.TensorY hT →L[ℝ] A.TensorY hT ↦ L y) hUV
      simpa using this
    have hVy : V y = y - A.paramError hT (V y) := by
      have he : A.paramError hT (V y) = (A.L0 hT).comp (A.R hT) (V y) - V y := by
        simp [paramError]
      rw [he, hy]; abel
    have h1 : ‖V y‖ ≤ ‖y‖ + ‖A.paramError hT (V y)‖ :=
      (congrArg norm hVy).trans_le (norm_sub_le y (A.paramError hT (V y)))
    have h2 : ‖A.paramError hT (V y)‖ ≤ (1 / 2) * ‖V y‖ :=
      (A.paramError hT).le_of_opNorm_le hE_half (V y)
    linarith
  refine ⟨(A.R hT).comp V, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hCR hT (hT0.trans hT₀_le1)) hV_norm (norm_nonneg _) hCR_pos.le).trans_eq
        (by ring))
  · rw [← ContinuousLinearMap.comp_assoc, hUV]

end DeTurckAtlas

end ParametrixSection

end TauCeti.Manifold
