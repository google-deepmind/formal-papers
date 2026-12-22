module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Holder.Interpolation
public import TauCeti.Topology.MetricSpace.Holder

import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Hölder Calculus and Difference-Quotient Helpers

This module collects reusable `C^{k,α}` regularity, bilinear pairing, composition, difference
quotient, and compactly-supported integration helpers on Euclidean spaces `ℝ^{m+1}` used by the
divergence-form Schauder elliptic bootstrap.

## Main declarations
- `TauCeti.bilinDualCLM`: bounded bilinear map sending `(B, ξ)` to the Riesz dual of `η ↦ B η ξ`.
- `TauCeti.contDiffOn_succ_of_forall_partial`: upgrades `C^k` regularity of all coordinate partials
  to `C^{k+1}`.
- `TauCeti.exists_holderOnWith_fderiv_fderiv_of_forall_partial`: assembles a Hölder bound on
  `fderiv ℝ (fderiv ℝ w)` from Hölder bounds on the derivatives of all coordinate partials.
- `TauCeti.contDiffOn_one_holderOnWith_bilin_apply` and
  `TauCeti.contDiffOn_one_holderOnWith_comp_smooth`: `C^{1,α}` closure under continuous bilinear
  pairings and postcomposition with `C^∞` maps.
- `TauCeti.diffQuot_holder_and_bound` and `TauCeti.tendstoLocallyUniformlyOn_diffQuot`: uniform
  bounds and locally uniform convergence of difference quotients of `C^{1,α}` maps.
- `TauCeti.integral_fderiv_eq_zero_of_compact_contDiff` and
  `TauCeti.eq_zero_of_setIntegral_mul_eq_zero`: compact-support integration by parts and the
  du Bois-Reymond fundamental lemma on open balls.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

section BilinearDual

/-- Bounded bilinear map sending `(B, ξ)` to the unique vector `v` with `⟪v, η⟫ = B η ξ`. -/
noncomputable def bilinDualCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E :=
  LinearMap.mkContinuous₂
    { toFun := fun B ↦
        { toFun := fun ξ ↦ (InnerProductSpace.toDual ℝ E).symm (B.flip ξ)
          map_add' := fun ξ₁ ξ₂ ↦ by simp
          map_smul' := fun c ξ ↦ by simp }
      map_add' := fun B₁ B₂ ↦ by ext ξ; simp
      map_smul' := fun c B ↦ by ext ξ; simp }
    1
    (fun B ξ ↦ by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℝ E).symm (B.flip ξ)‖ ≤ ‖B‖ * ‖ξ‖
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ by
        have h := B.le_opNorm₂ η ξ
        simpa [ContinuousLinearMap.flip_apply, mul_right_comm] using h)

lemma inner_bilinDualCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (ξ η : E) :
    ⟪bilinDualCLM B ξ, η⟫ = B η ξ := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (B.flip ξ), η⟫ = B η ξ
  rw [← InnerProductSpace.toDual_apply_apply]
  simp [ContinuousLinearMap.flip_apply]

lemma norm_bilinDualCLM_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (ξ : E) :
    ‖bilinDualCLM B ξ‖ ≤ ‖B‖ * ‖ξ‖ := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (B.flip ξ)‖ ≤ ‖B‖ * ‖ξ‖
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ by
    have h := B.le_opNorm₂ η ξ
    simpa [ContinuousLinearMap.flip_apply, mul_right_comm] using h

end BilinearDual

section PartialAssembly

private lemma euclidean_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v = ∑ l : Fin (m + 1), v l • EuclideanSpace.single l (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_eq_sum_proj {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ w x = ∑ l : Fin (m + 1),
      fderiv ℝ w x (EuclideanSpace.single l 1) • EuclideanSpace.proj (𝕜 := ℝ) l := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [euclidean_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Assembling `ContDiffOn ℝ (k + 1) w U` from `C^k` regularity of all coordinate partials. -/
theorem contDiffOn_succ_of_forall_partial {m k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw : DifferentiableOn ℝ w U)
    (hpart : ∀ l : Fin (m + 1),
      ContDiffOn ℝ k (fun x ↦ fderiv ℝ w x (EuclideanSpace.single l 1)) U) :
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) w U := by
  have hk : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
    push_cast; rfl
  rw [hk, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hw, by simp, ?_⟩
  refine (ContDiffOn.sum fun l _ ↦ (hpart l).smul contDiffOn_const).congr fun x _ ↦
    fderiv_eq_sum_proj w x

/-- Assembling a Hölder bound on `fderiv ℝ (fderiv ℝ w)` from Hölder bounds on the derivatives of
all coordinate partials. -/
theorem exists_holderOnWith_fderiv_fderiv_of_forall_partial {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {α : ℝ≥0}
    (hpart : ∀ l : Fin (m + 1),
      DifferentiableOn ℝ (fun x ↦ fderiv ℝ w x (EuclideanSpace.single l 1)) U ∧
      ∃ K : ℝ≥0, HolderOnWith K α
        (fderiv ℝ (fun x ↦ fderiv ℝ w x (EuclideanSpace.single l 1))) U) :
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fderiv ℝ w)) U := by
  choose hdiff K hK using hpart
  have hfd_eq (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ U) :
      fderiv ℝ (fderiv ℝ w) x =
        ∑ l : Fin (m + 1),
          (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single l 1)) x).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) l) := by
    have hsum : EqOn (fderiv ℝ w)
        (fun y ↦ ∑ l : Fin (m + 1),
          fderiv ℝ w y (EuclideanSpace.single l 1) • EuclideanSpace.proj (𝕜 := ℝ) l) U :=
      fun y _ ↦ fderiv_eq_sum_proj w y
    rw [(hsum.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
    have hterm (l : Fin (m + 1)) :
        HasFDerivAt (fun y ↦ fderiv ℝ w y (EuclideanSpace.single l 1) •
          EuclideanSpace.proj (𝕜 := ℝ) l)
          ((fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single l 1)) x).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) l)) x :=
      ((hdiff l).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) l)
    exact (HasFDerivAt.fun_sum fun l _ ↦ hterm l).fderiv
  refine ⟨∑ l : Fin (m + 1), K l, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, hfd_eq x hx, hfd_eq y hy, ← Finset.sum_sub_distrib]
  calc ‖∑ l : Fin (m + 1),
        ((fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) x).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) l) -
         (fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) y).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) l))‖
      ≤ ∑ l : Fin (m + 1),
        ‖(fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) x -
          fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) y).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) l)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ le_of_eq (congrArg norm ?_))
        ext v w'
        simp [ContinuousLinearMap.smulRight_apply, sub_smul]
    _ ≤ ∑ l : Fin (m + 1), (K l : ℝ) * dist x y ^ (α : ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) l‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          rw [one_mul]
          exact PiLp.norm_apply_le v l
        have hop :
            ‖(fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) x -
              fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) y).smulRight
              (EuclideanSpace.proj (𝕜 := ℝ) l)‖ ≤
            ‖fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) x -
             fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single l 1)) y‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_of_le_one_right (norm_nonneg _) hproj
        exact hop.trans (by simpa [dist_eq_norm] using (hK l).dist_le hx hy)
    _ = ((∑ l : Fin (m + 1), K l : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [← Finset.sum_mul, NNReal.coe_sum]

/-- Symmetry of the Hessian identifies `fderiv ℝ (∇ w) x e` with `∇ (∂_e w) x`. -/
theorem fderiv_gradient_eq_gradient_fderiv {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw : ContDiffOn ℝ 2 w U)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (∇ w) x e = ∇ (fun y ↦ fderiv ℝ w y e) x := by
  apply ext_inner_right ℝ
  intro v
  have hfd_w : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.contDiffAt (hU.mem_nhds hx)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (∇ w)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ w) x)) x :=
    (InnerProductSpace.toDual ℝ _).symm.hasFDerivAt.comp x hfd_w.hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fderiv ℝ w) x e), v⟫ =
    ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ fderiv ℝ w y e) x), v⟫
  rw [← InnerProductSpace.toDual_apply_apply, ← InnerProductSpace.toDual_apply_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ w y e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hfd_w.hasFDerivAt
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hw.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) e v

end PartialAssembly

section HolderClosure

/-- A bounded continuous bilinear pairing of two bounded `α`-Hölder functions is `α`-Hölder. -/
theorem holderOnWith_bilin_apply {X Y₁ Y₂ Z : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set X} {α : ℝ≥0} {M₁ M₂ : ℝ} {K₁ K₂ : ℝ≥0}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (B : Y₁ →L[ℝ] Y₂ →L[ℝ] Z)
    {f : X → Y₁} {g : X → Y₂}
    (hf_bd : ∀ x ∈ S, ‖f x‖ ≤ M₁) (hg_bd : ∀ x ∈ S, ‖g x‖ ≤ M₂)
    (hf_h : HolderOnWith K₁ α f S) (hg_h : HolderOnWith K₂ α g S) :
    HolderOnWith (‖B‖ * ((K₁ : ℝ) * M₂ + M₁ * (K₂ : ℝ))).toNNReal α
      (fun x ↦ B (f x) (g x)) S := by
  have hnn : 0 ≤ ‖B‖ * ((K₁ : ℝ) * M₂ + M₁ * (K₂ : ℝ)) := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ hnn]
  have hsub : B (f x) (g x) - B (f y) (g y) =
      B (f x - f y) (g x) + B (f y) (g x - g y) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
  rw [hsub]
  have h1 : ‖B (f x - f y) (g x)‖ ≤ ‖B‖ * ((K₁ : ℝ) * dist x y ^ (α : ℝ)) * M₂ := by
    calc ‖B (f x - f y) (g x)‖ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ((K₁ : ℝ) * dist x y ^ (α : ℝ)) * M₂ := by
          gcongr
          · simpa [dist_eq_norm] using hf_h.dist_le hx hy
          · exact hg_bd x hx
  have h2 : ‖B (f y) (g x - g y)‖ ≤ ‖B‖ * M₁ * ((K₂ : ℝ) * dist x y ^ (α : ℝ)) := by
    calc ‖B (f y) (g x - g y)‖ ≤ ‖B‖ * ‖f y‖ * ‖g x - g y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M₁ * ((K₂ : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr
          · exact hf_bd y hy
          · simpa [dist_eq_norm] using hg_h.dist_le hx hy
  calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
      ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ((K₁ : ℝ) * dist x y ^ (α : ℝ)) * M₂ +
        ‖B‖ * M₁ * ((K₂ : ℝ) * dist x y ^ (α : ℝ)) := add_le_add h1 h2
    _ = ‖B‖ * ((K₁ : ℝ) * M₂ + M₁ * (K₂ : ℝ)) * dist x y ^ (α : ℝ) := by ring

/-- A `C¹` function on a larger ball is bounded, has bounded derivative, and is `α`-Hölder on any
strictly smaller ball. -/
theorem holderOnWith_of_contDiffOn_ball {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : ContDiffOn ℝ 1 f (ball 0 r₁)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, ‖f x‖ ≤ M) ∧
    (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
      ‖fderiv ℝ f x‖ ≤ M₁) ∧
    ∃ K : ℝ≥0, HolderOnWith K α f (ball 0 r₂) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ⊆ ball 0 r₁ :=
    closedBall_subset_ball hr₂₁
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    r₂).exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    r₂).exists_bound_of_continuousOn ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
      hsub)
  refine ⟨⟨max M0 0, le_max_right _ _, fun x hx ↦ (hM0 x (ball_subset_closedBall hx)).trans
    (le_max_left _ _)⟩,
    ⟨max M1 0, le_max_right _ _, fun x hx ↦ (hM1 x (ball_subset_closedBall hx)).trans
      (le_max_left _ _)⟩, ?_⟩
  let L : ℝ := max M1 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlip : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, dist (f x) (f y) ≤ L * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have hbd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
        ‖fderivWithin ℝ f (ball 0 r₂) z‖ ≤ L := by
      intro z hz
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      exact (hM1 z (ball_subset_closedBall hz)).trans (le_max_left _ _)
    exact (convex_ball 0 r₂).norm_image_sub_le_of_norm_fderivWithin_le
      (fun z hz ↦ (hf.differentiableOn one_ne_zero z (ball_subset_ball hr₂₁.le hz)).mono
        (ball_subset_ball hr₂₁.le)) hbd hy hx
  let D : ℝ := max (2 * r₂) 1
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  refine ⟨(L * D ^ (1 - (α : ℝ))).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
  · rw [← hd0]
    have hle := hlip x hx y hy
    rw [← hd0, mul_zero] at hle
    exact hle.trans (by positivity)
  · have hd_le : dist x y ≤ D := by
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ r₂ + r₂ := by rw [mem_ball_zero_iff] at hx hy; linarith
        _ = 2 * r₂ := by ring
        _ ≤ D := le_max_left _ _
    have hpow : dist x y ≤ D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      have h1 : dist x y ^ (1 - (α : ℝ)) ≤ D ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
      calc dist x y = dist x y ^ ((1 - (α : ℝ)) + (α : ℝ)) := by simp
        _ = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := Real.rpow_add hd_pos _ _
        _ ≤ D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd_pos.le _)
    calc dist (f x) (f y) ≤ L * dist x y := hlip x hx y hy
      _ ≤ L * (D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hL_nn
      _ = L * D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

/-- Bilinear pairing of two `C^{1,α}` maps on a larger ball is `C^{1,α}` on any smaller ball. -/
theorem contDiffOn_one_holderOnWith_bilin_apply {m : ℕ} {Y₁ Y₂ Z : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (B : Y₁ →L[ℝ] Y₂ →L[ℝ] Z)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y₁} {g : EuclideanSpace ℝ (Fin (m + 1)) → Y₂}
    {Kf Kg : ℝ≥0}
    (hf : ContDiffOn ℝ 1 f (ball 0 r₁)) (hg : ContDiffOn ℝ 1 g (ball 0 r₁))
    (hf_h : HolderOnWith Kf α (fderiv ℝ f) (ball 0 r₁))
    (hg_h : HolderOnWith Kg α (fderiv ℝ g) (ball 0 r₁)) :
    ContDiffOn ℝ 1 (fun x ↦ B (f x) (g x)) (ball 0 r₂) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (fun x ↦ B (f x) (g x))) (ball 0 r₂) := by
  have hcd : ContDiffOn ℝ 1 (fun x ↦ B (f x) (g x)) (ball 0 r₁) :=
    (B.isBoundedBilinearMap.contDiff).comp_contDiffOn (hf.prodMk hg)
  refine ⟨hcd.mono (ball_subset_ball hr₂₁.le), ?_⟩
  obtain ⟨⟨Mf, hMf_nn, hMf⟩, ⟨MDf, hMDf_nn, hMDf⟩, ⟨Kff, hKff⟩⟩ :=
    holderOnWith_of_contDiffOn_ball hr₂₁ hα1 hf
  obtain ⟨⟨Mg, hMg_nn, hMg⟩, ⟨MDg, hMDg_nn, hMDg⟩, ⟨Kgg, hKgg⟩⟩ :=
    holderOnWith_of_contDiffOn_ball hr₂₁ hα1 hg
  have hfd_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₂)
      (v : EuclideanSpace ℝ (Fin (m + 1))) :
      fderiv ℝ (fun y ↦ B (f y) (g y)) x v =
        B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v) := by
    have h1 := ((hf.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₂₁.le hx))).hasFDerivAt
    have h2 := ((hg.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₂₁.le hx))).hasFDerivAt
    have h3 : HasFDerivAt ((fun p : Y₁ × Y₂ ↦ B p.1 p.2) ∘ fun y ↦ (f y, g y))
        ((B.isBoundedBilinearMap.deriv (f x, g x)).comp ((fderiv ℝ f x).prod (fderiv ℝ g x))) x :=
      (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (h1.prodMk h2)
    change fderiv ℝ ((fun p : Y₁ × Y₂ ↦ B p.1 p.2) ∘ fun y ↦ (f y, g y)) x v = _
    rw [h3.fderiv]
    simp [IsBoundedBilinearMap.deriv, add_comm]
  let C : ℝ := ‖B‖ * ((Kf : ℝ) * Mg + MDf * (Kgg : ℝ) + (Kff : ℝ) * MDg + Mf * (Kg : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C.toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, Real.coe_toNNReal C hC_nn]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, hfd_apply x hx v, hfd_apply y hy v]
  have hsplit :
      (B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v)) -
      (B (fderiv ℝ f y v) (g y) + B (f y) (fderiv ℝ g y v)) =
        (B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x) +
         B (fderiv ℝ f y v) (g x - g y)) +
        (B (f x - f y) (fderiv ℝ g x v) +
         B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]; abel
  rw [hsplit]
  have hx1 := ball_subset_ball hr₂₁.le hx
  have hy1 := ball_subset_ball hr₂₁.le hy
  have h1 : ‖B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x)‖ ≤
      ‖B‖ * ((Kf : ℝ) * Mg) * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x)‖
        ≤ ‖B‖ * ‖(fderiv ℝ f x - fderiv ℝ f y) v‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖v‖) * Mg := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm _ v
          · exact hMg x hx
      _ ≤ ‖B‖ * (((Kf : ℝ) * dist x y ^ (α : ℝ)) * ‖v‖) * Mg := by
          gcongr; simpa [dist_eq_norm] using hf_h.dist_le hx1 hy1
      _ = ‖B‖ * ((Kf : ℝ) * Mg) * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  have h2 : ‖B (fderiv ℝ f y v) (g x - g y)‖ ≤
      ‖B‖ * (MDf * (Kgg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖B (fderiv ℝ f y v) (g x - g y)‖
        ≤ ‖B‖ * ‖fderiv ℝ f y v‖ * ‖g x - g y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (MDf * ‖v‖) * ((Kgg : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr
          · exact (ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right (hMDf y hy) (norm_nonneg v))
          · simpa [dist_eq_norm] using hKgg.dist_le hx hy
      _ = ‖B‖ * (MDf * (Kgg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  have h3 : ‖B (f x - f y) (fderiv ℝ g x v)‖ ≤
      ‖B‖ * ((Kff : ℝ) * MDg) * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖B (f x - f y) (fderiv ℝ g x v)‖
        ≤ ‖B‖ * ‖f x - f y‖ * ‖fderiv ℝ g x v‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ((Kff : ℝ) * dist x y ^ (α : ℝ)) * (MDg * ‖v‖) := by
          gcongr
          · simpa [dist_eq_norm] using hKff.dist_le hx hy
          · exact (ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right (hMDg x hx) (norm_nonneg v))
      _ = ‖B‖ * ((Kff : ℝ) * MDg) * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  have h4 : ‖B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ ≤
      ‖B‖ * (Mf * (Kg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖
        ≤ ‖B‖ * ‖f y‖ * ‖(fderiv ℝ g x - fderiv ℝ g y) v‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * Mf * (‖fderiv ℝ g x - fderiv ℝ g y‖ * ‖v‖) := by
          gcongr
          · exact hMf y hy
          · exact ContinuousLinearMap.le_opNorm _ v
      _ ≤ ‖B‖ * Mf * (((Kg : ℝ) * dist x y ^ (α : ℝ)) * ‖v‖) := by
          gcongr; simpa [dist_eq_norm] using hg_h.dist_le hx1 hy1
      _ = ‖B‖ * (Mf * (Kg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  have htri :
      ‖(B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x) + B (fderiv ℝ f y v) (g x - g y)) +
       (B (f x - f y) (fderiv ℝ g x v) + B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v))‖ ≤
        ‖B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x)‖ + ‖B (fderiv ℝ f y v) (g x - g y)‖ +
        ‖B (f x - f y) (fderiv ℝ g x v)‖ + ‖B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ := by
    calc _ ≤ ‖B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x) + B (fderiv ℝ f y v) (g x - g y)‖ +
            ‖B (f x - f y) (fderiv ℝ g x v) + B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ :=
          norm_add_le _ _
      _ ≤ (‖B ((fderiv ℝ f x - fderiv ℝ f y) v) (g x)‖ + ‖B (fderiv ℝ f y v) (g x - g y)‖) +
          (‖B (f x - f y) (fderiv ℝ g x v)‖ + ‖B (f y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = _ := by ring
  calc _ ≤ _ := htri
    _ ≤ ‖B‖ * ((Kf : ℝ) * Mg) * dist x y ^ (α : ℝ) * ‖v‖ +
        ‖B‖ * (MDf * (Kgg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ +
        ‖B‖ * ((Kff : ℝ) * MDg) * dist x y ^ (α : ℝ) * ‖v‖ +
        ‖B‖ * (Mf * (Kg : ℝ)) * dist x y ^ (α : ℝ) * ‖v‖ := by linarith
    _ = C * dist x y ^ (α : ℝ) * ‖v‖ := by dsimp only [C]; ring

/-- Composition of a global `C^∞` map with a `C^{1,α}` map on a larger ball is `C^{1,α}` on any
strictly smaller ball. -/
theorem contDiffOn_one_holderOnWith_comp_smooth {m : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {F : Y → Z} (hF : ContDiff ℝ ∞ F)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → Y} {Kg : ℝ≥0}
    (hg : ContDiffOn ℝ 1 g (ball 0 r₁))
    (hg_h : HolderOnWith Kg α (fderiv ℝ g) (ball 0 r₁)) :
    ContDiffOn ℝ 1 (F ∘ g) (ball 0 r₂) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (F ∘ g)) (ball 0 r₂) := by
  have hcd : ContDiffOn ℝ 1 (F ∘ g) (ball 0 r₁) :=
    (hF.of_le (by simp)).comp_contDiffOn hg
  refine ⟨hcd.mono (ball_subset_ball hr₂₁.le), ?_⟩
  obtain ⟨⟨Mg, hMg_nn, hMg⟩, ⟨MDg, hMDg_nn, hMDg⟩, ⟨Kgg, hKgg⟩⟩ :=
    holderOnWith_of_contDiffOn_ball hr₂₁ hα1 hg
  let R : ℝ := Mg + 1
  have hDF_cd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  obtain ⟨MDF0, hMDF0⟩ := (isCompact_closedBall (0 : Y) R).exists_bound_of_continuousOn
    hDF_cd.continuous.continuousOn
  obtain ⟨MDDF0, hMDDF0⟩ := (isCompact_closedBall (0 : Y) R).exists_bound_of_continuousOn
    (hDF_cd.continuous_fderiv (by simp)).continuousOn
  let MDF : ℝ := max MDF0 0
  let LDF : ℝ := max MDDF0 0
  have hMDF_nn : 0 ≤ MDF := le_max_right _ _
  have hLDF_nn : 0 ≤ LDF := le_max_right _ _
  have hDF_bd (p : Y) (hp : p ∈ closedBall (0 : Y) R) : ‖fderiv ℝ F p‖ ≤ MDF :=
    (hMDF0 p hp).trans (le_max_left _ _)
  have hDF_lip (p q : Y) (hp : p ∈ closedBall (0 : Y) R) (hq : q ∈ closedBall (0 : Y) R) :
      ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ LDF * ‖p - q‖ :=
    (convex_closedBall (0 : Y) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hDF_cd.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hMDDF0 z hz).trans (le_max_left _ _)) hq hp
  have hfd_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₂)
      (v : EuclideanSpace ℝ (Fin (m + 1))) :
      fderiv ℝ (F ∘ g) x v = fderiv ℝ F (g x) (fderiv ℝ g x v) := by
    have hg_d := ((hg.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₂₁.le hx))).hasFDerivAt
    have hF_d := (hF.differentiable (by simp) (g x)).hasFDerivAt
    rw [(hF_d.comp x hg_d).fderiv, ContinuousLinearMap.comp_apply]
  let C : ℝ := LDF * (Kgg : ℝ) * MDg + MDF * (Kg : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C.toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, Real.coe_toNNReal C hC_nn]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, hfd_apply x hx v, hfd_apply y hy v]
  have hsplit :
      fderiv ℝ F (g x) (fderiv ℝ g x v) - fderiv ℝ F (g y) (fderiv ℝ g y v) =
        (fderiv ℝ F (g x) - fderiv ℝ F (g y)) (fderiv ℝ g x v) +
        fderiv ℝ F (g y) ((fderiv ℝ g x - fderiv ℝ g y) v) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]; abel
  rw [hsplit]
  have hgx_mem : g x ∈ closedBall (0 : Y) R := by
    rw [mem_closedBall_zero_iff]; linarith [hMg x hx]
  have hgy_mem : g y ∈ closedBall (0 : Y) R := by
    rw [mem_closedBall_zero_iff]; linarith [hMg y hy]
  have h1 : ‖(fderiv ℝ F (g x) - fderiv ℝ F (g y)) (fderiv ℝ g x v)‖ ≤
      LDF * (Kgg : ℝ) * MDg * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖(fderiv ℝ F (g x) - fderiv ℝ F (g y)) (fderiv ℝ g x v)‖
        ≤ ‖fderiv ℝ F (g x) - fderiv ℝ F (g y)‖ * ‖fderiv ℝ g x v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (LDF * ‖g x - g y‖) * (MDg * ‖v‖) := by
          gcongr
          · exact hDF_lip (g x) (g y) hgx_mem hgy_mem
          · exact (ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right (hMDg x hx) (norm_nonneg v))
      _ ≤ (LDF * ((Kgg : ℝ) * dist x y ^ (α : ℝ))) * (MDg * ‖v‖) := by
          gcongr; simpa [dist_eq_norm] using hKgg.dist_le hx hy
      _ = LDF * (Kgg : ℝ) * MDg * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  have h2 : ‖fderiv ℝ F (g y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ ≤
      MDF * (Kg : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ := by
    calc ‖fderiv ℝ F (g y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖
        ≤ ‖fderiv ℝ F (g y)‖ * ‖(fderiv ℝ g x - fderiv ℝ g y) v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ MDF * (‖fderiv ℝ g x - fderiv ℝ g y‖ * ‖v‖) := by
          gcongr
          · exact hDF_bd (g y) hgy_mem
          · exact ContinuousLinearMap.le_opNorm _ v
      _ ≤ MDF * (((Kg : ℝ) * dist x y ^ (α : ℝ)) * ‖v‖) := by
          gcongr
          simpa [dist_eq_norm] using
            hg_h.dist_le (ball_subset_ball hr₂₁.le hx) (ball_subset_ball hr₂₁.le hy)
      _ = MDF * (Kg : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ := by ring
  calc ‖(fderiv ℝ F (g x) - fderiv ℝ F (g y)) (fderiv ℝ g x v) +
        fderiv ℝ F (g y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖
      ≤ ‖(fderiv ℝ F (g x) - fderiv ℝ F (g y)) (fderiv ℝ g x v)‖ +
        ‖fderiv ℝ F (g y) ((fderiv ℝ g x - fderiv ℝ g y) v)‖ := norm_add_le _ _
    _ ≤ LDF * (Kgg : ℝ) * MDg * dist x y ^ (α : ℝ) * ‖v‖ +
        MDF * (Kg : ℝ) * dist x y ^ (α : ℝ) * ‖v‖ := add_le_add h1 h2
    _ = C * dist x y ^ (α : ℝ) * ‖v‖ := by dsimp only [C]; ring

end HolderClosure

section DifferenceQuotients

/-- One-dimensional MVT difference-quotient bounds for any `C^{1,α}` map `F` on `ball 0 r₁`. -/
theorem diffQuot_holder_and_bound {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {r₁ r₂ : ℝ} (_hr₂₁ : r₂ < r₁)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → Y} {H M₁ : ℝ} {α : ℝ≥0}
    (hF : ContDiffOn ℝ 1 F (ball 0 r₁))
    (hH : HolderOnWith H.toNNReal α (fderiv ℝ F) (ball 0 r₁)) (hH_nn : 0 ≤ H)
    (hM₁ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₁, ‖fderiv ℝ F x‖ ≤ M₁)
    (e : EuclideanSpace ℝ (Fin (m + 1))) (he : ‖e‖ = 1)
    {h : ℝ} (hh0 : h ≠ 0) (hh : |h| < r₁ - r₂) :
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂,
      ‖h⁻¹ • (F (x + h • e) - F x)‖ ≤ M₁) ∧
    HolderOnWith H.toNNReal α
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ h⁻¹ • (F (x + h • e) - F x)) (ball 0 r₂) := by
  have hmem (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₂) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) : x + (s * h) • e ∈ ball 0 r₁ := by
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖x + (s * h) • e‖ ≤ ‖x‖ + ‖(s * h) • e‖ := norm_add_le _ _
      _ = ‖x‖ + |s * h| * 1 := by rw [norm_smul, Real.norm_eq_abs, he]
      _ ≤ ‖x‖ + |h| := by
          rw [mul_one, abs_mul, abs_of_nonneg hs.1]
          nlinarith [hs.2, abs_nonneg h]
      _ < r₁ := by linarith
  have hdiff (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 r₂) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ F (x + (t * h) • e))
        (h • fderiv ℝ F (x + (s * h) • e) e) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
      simpa using (hasDerivAt_id s).mul_const h
    have hline : HasDerivAt (fun t : ℝ ↦ x + (t * h) • e) (h • e) s := by
      simpa using (hasDerivAt_const s x).fun_add (h1.smul_const e)
    have hfd := ((hF.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hmem x hx s hs))).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ F (x + (t * h) • e))
        (fderiv ℝ F (x + (s * h) • e) (h • e)) s := hfd.comp_hasDerivAt s hline
    simpa [map_smul] using hc
  constructor
  · intro x hx
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖h • fderiv ℝ F (x + (s * h) • e) e‖ ≤ |h| * M₁ := by
      intro s hs
      rw [norm_smul, Real.norm_eq_abs]
      calc |h| * ‖fderiv ℝ F (x + (s * h) • e) e‖
          ≤ |h| * (‖fderiv ℝ F (x + (s * h) • e)‖ * ‖e‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
        _ ≤ |h| * (M₁ * 1) := by
            rw [he]; exact mul_le_mul_of_nonneg_left (by linarith [hM₁ _ (hmem x hx s hs)])
              (abs_nonneg _)
        _ = |h| * M₁ := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hdiff x hx s hs).hasDerivWithinAt) hbd (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, Real.norm_of_nonneg zero_le_one,
      mul_one] at hmvt
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖F (x + h • e) - F x‖ ≤ |h|⁻¹ * (|h| * M₁) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
      _ = M₁ := by field_simp [abs_ne_zero.mpr hh0]
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv]
    let g : ℝ → Y := fun s ↦ F (x + (s * h) • e) - F (y + (s * h) • e)
    have hdg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g (h • (fderiv ℝ F (x + (s * h) • e) e -
          fderiv ℝ F (y + (s * h) • e) e)) s := by
      have hsub := (hdiff x hx s hs).fun_sub (hdiff y hy s hs)
      simpa [g, smul_sub] using hsub
    have hbd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖h • (fderiv ℝ F (x + (s * h) • e) e - fderiv ℝ F (y + (s * h) • e) e)‖ ≤
          |h| * (H * dist x y ^ (α : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdist : dist (x + (s * h) • e) (y + (s * h) • e) = dist x y := by
        simp [dist_eq_norm]
      have h1 := hH.dist_le (hmem x hx s hs) (hmem y hy s hs)
      rw [hdist, dist_eq_norm, Real.coe_toNNReal H hH_nn] at h1
      have h2 : ‖fderiv ℝ F (x + (s * h) • e) e - fderiv ℝ F (y + (s * h) • e) e‖ ≤
          ‖fderiv ℝ F (x + (s * h) • e) - fderiv ℝ F (y + (s * h) • e)‖ * ‖e‖ := by
        simpa [FunLike.coe_sub, Pi.sub_apply] using
          ContinuousLinearMap.le_opNorm
            (fderiv ℝ F (x + (s * h) • e) - fderiv ℝ F (y + (s * h) • e)) e
      rw [he, mul_one] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans h1) (abs_nonneg _)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hdg s hs).hasDerivWithinAt) hbd (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simp only [g, one_mul, zero_mul, zero_smul, add_zero, sub_zero,
      Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    have hrearr : F (x + h • e) - F x - (F (y + h • e) - F y) =
        F (x + h • e) - F (y + h • e) - (F x - F y) := by abel
    rw [hrearr, Real.coe_toNNReal H hH_nn]
    calc |h|⁻¹ * ‖F (x + h • e) - F (y + h • e) - (F x - F y)‖
        ≤ |h|⁻¹ * (|h| * (H * dist x y ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
      _ = H * dist x y ^ (α : ℝ) := by field_simp [abs_ne_zero.mpr hh0]

/-- Locally uniform convergence of difference quotients of a `C^{1,α}` function on a ball. -/
theorem tendstoLocallyUniformlyOn_diffQuot {m : ℕ} {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {K α : ℝ≥0} (hα : 0 < α)
    (hw : ContDiffOn ℝ 1 w (ball 0 r₁))
    (hK : HolderOnWith K α (fderiv ℝ w) (ball 0 r₁))
    (e : EuclideanSpace ℝ (Fin (m + 1))) (he : ‖e‖ = 1) :
    TendstoLocallyUniformlyOn
      (fun (h : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) ↦ h⁻¹ * (w (x + h • e) - w x))
      (fun x ↦ fderiv ℝ w x e) (𝓝[≠] (0 : ℝ)) (ball 0 r₂) := by
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
  have hgauge : Tendsto (fun h : ℝ ↦ (K : ℝ) * |h| ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hαr.ne'] using
      (((continuous_abs.tendsto (0 : ℝ)).rpow_const (Or.inr hαr.le)).const_mul (K : ℝ))
  have h1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (K : ℝ) * |h| ^ (α : ℝ) < ε :=
    (hgauge.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)
  have h2 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < r₁ - r₂ :=
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by simpa using sub_pos.mpr hr₂₁))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with h hKε hhr (hh0 : h ≠ 0) x hx
  have hseg : segment ℝ x (x + h • e) ⊆ ball 0 r₁ := by
    refine (convex_ball 0 r₁).segment_subset (ball_subset_ball hr₂₁.le hx) ?_
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < r₁ := by linarith
  have hT := hK.norm_image_sub_sub_le_of_hasFDerivWithinAt
    (fun y hy ↦ ((hw.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt) hseg
  rw [norm_smul, he, mul_one] at hT
  simp only [Real.norm_eq_abs] at hT
  rw [Real.rpow_add (abs_pos.mpr hh0), Real.rpow_one] at hT
  rw [dist_comm, Real.dist_eq]
  have heq : h⁻¹ * (w (x + h • e) - w x) - fderiv ℝ w x e =
      h⁻¹ * (w (x + h • e) - w x - fderiv ℝ w x (h • e)) := by
    rw [map_smul, smul_eq_mul]; field_simp [hh0]
  rw [heq, abs_mul, abs_inv]
  calc |h|⁻¹ * |w (x + h • e) - w x - fderiv ℝ w x (h • e)|
      ≤ |h|⁻¹ * ((K : ℝ) * (|h| * |h| ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr (abs_nonneg _))
    _ = (K : ℝ) * |h| ^ (α : ℝ) := by field_simp [abs_ne_zero.mpr hh0]
    _ < ε := hKε

/-- Pointwise gradient of a difference quotient of a differentiable function. -/
theorem gradient_diffQuot_eq {m : ℕ} {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x e : EuclideanSpace ℝ (Fin (m + 1))} {h : ℝ}
    (hd0 : DifferentiableAt ℝ w x) (hd1 : DifferentiableAt ℝ w (x + h • e)) :
    ∇ (fun y ↦ h⁻¹ * (w (y + h • e) - w y)) x = h⁻¹ • (∇ w (x + h • e) - ∇ w x) := by
  have hadd : HasFDerivAt (fun y ↦ y + h • e)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) x :=
    (hasFDerivAt_id x).add_const _
  have hcomp : HasFDerivAt (fun y ↦ w (y + h • e)) (fderiv ℝ w (x + h • e)) x := by
    have h1 := hd1.hasFDerivAt.comp x hadd
    simpa [Function.comp_def] using h1
  have hdw : HasFDerivAt (fun y ↦ h⁻¹ * (w (y + h • e) - w y))
      (h⁻¹ • (fderiv ℝ w (x + h • e) - fderiv ℝ w x)) x :=
    (hcomp.fun_sub hd0.hasFDerivAt).const_smul h⁻¹
  change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ x) =
    h⁻¹ • ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w (x + h • e)) -
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x))
  rw [hdw.fderiv, map_smul, map_sub]

/-- Pointwise convergence of the difference quotient `h⁻¹ • (F (x + h • e) - F x)` to
`fderiv ℝ F x e` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_diffQuot_of_differentiableAt {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {x e : E} (hF : DifferentiableAt ℝ F x) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (F (x + h • e) - F x)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ F x e)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e (0 : ℝ) := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hF' : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e) := by simpa using hF.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • e)) (fderiv ℝ F x e) (0 : ℝ) := by
    have hc := hF'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using hc
  simpa [add_zero] using hasDerivAt_iff_tendsto_slope_zero.mp hd

end DifferenceQuotients

section IntegrationHelpers

/-- Restricting a set integral to a subset where the integrand is supported does not change it. -/
theorem setIntegral_eq_of_subset_compl_eq_zero {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : Set E} {f : E → F}
    (hst : s ⊆ t) (hf : ∀ x ∉ s, f x = 0) :
    ∫ x in t, f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hf x fun hs ↦ hx (hst hs)),
      setIntegral_eq_integral_of_forall_compl_eq_zero hf]

/-- A function continuous on an open set `U` and vanishing outside a compact subset `K ⊆ U` is
integrable on `U`. -/
theorem integrableOn_of_continuousOn_support_subset {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {U K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hfc : ContinuousOn f U) (hfs : ∀ x ∉ K, f x = 0) :
    IntegrableOn f U μ := by
  have h1 : IntegrableOn f K μ := (hfc.mono hKU).integrableOn_compact hK
  have hsuppK : Function.support f ⊆ K := fun x hx ↦ by
    by_contra hc; exact hx (hfs x hc)
  have hsuppU : Function.support f ⊆ U := hsuppK.trans hKU
  exact (integrableOn_iff_integrable_of_support_subset hsuppU).mpr
    ((integrableOn_iff_integrable_of_support_subset hsuppK).mp h1)

/-- Integral of any directional derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_fderiv_eq_zero_of_compact_contDiff {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_hc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ x : EuclideanSpace ℝ (Fin (m + 1)), fderiv ℝ g x v = 0 := by
  have hg_int : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hg_hc
  obtain ⟨R0, hR0⟩ := hg_hc.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R : ℝ := max R0 1
  have hR_sub : tsupport g ⊆ ball 0 R := hR0.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨M0, hM0⟩ := hg_hc.isCompact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖fderiv ℝ g x‖ ≤ M := by
    by_cases hx : x ∈ tsupport g
    · exact (hM0 x hx).trans (le_max_left _ _)
    · have h0 : fderiv ℝ g x = 0 := by
        have hev : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [((isClosed_tsupport g).isOpen_compl).mem_nhds hx] with y hy
          by_contra hne; exact hy (subset_tsupport g hne)
        simpa using hev.fderiv_eq
      rw [h0, norm_zero]; exact hM_nn
  let dq : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun h x ↦ h⁻¹ * (g (x + h • v) - g x)
  have hzero (h : ℝ) : ∫ x, dq h x = 0 := by
    have h1 : Integrable (fun x ↦ g (x + h • v)) volume := hg_int.comp_add_right (h • v)
    simp only [dq, integral_const_mul, integral_sub h1 hg_int,
      integral_add_right_eq_self g (h • v), sub_self, mul_zero]
  let B : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 (R + ‖v‖)
  let bound : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := B.indicator (fun _ ↦ M * ‖v‖)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (measure_ball_lt_top (x := 0) (r := R + ‖v‖)).ne).integrable_indicator
      measurableSet_ball
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ 1 :=
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      (Iic_mem_nhds (by norm_num))
  have htend : Tendsto (fun h ↦ ∫ x, dq h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x, fderiv ℝ g x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with h _
      exact (continuous_const.mul ((hg.continuous.comp
        (continuous_id.add continuous_const)).sub hg.continuous)).aestronglyMeasurable
    · filter_upwards [hsmall, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      filter_upwards with x
      by_cases hxB : x ∈ B
      · dsimp only [bound]; rw [indicator_of_mem hxB]
        have hmvt := convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
          (fun z _ ↦ (hg.differentiable one_ne_zero z).differentiableWithinAt)
          (fun z _ ↦ by rw [fderivWithin_univ]; exact hM_bd z) (mem_univ x)
          (mem_univ (x + h • v))
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmvt
        dsimp only [dq]
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        calc |h|⁻¹ * |g (x + h • v) - g x| ≤ |h|⁻¹ * (M * (|h| * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
          _ = M * ‖v‖ := by field_simp [abs_ne_zero.mpr hh0]
      · dsimp only [bound]; rw [indicator_of_notMem hxB]
        have hnx : R + ‖v‖ ≤ ‖x‖ := by
          simpa [B, mem_ball_zero_iff, not_lt] using hxB
        have hgx : g x = 0 := by
          by_contra hne
          have := mem_ball_zero_iff.mp (hR_sub (subset_tsupport g hne))
          linarith [norm_nonneg v]
        have hgxh : g (x + h • v) = 0 := by
          by_contra hne
          have h1 := mem_ball_zero_iff.mp (hR_sub (subset_tsupport g hne))
          have h2 : ‖x‖ ≤ ‖x + h • v‖ + ‖h • v‖ := by
            have := norm_sub_le (x + h • v) (h • v)
            simpa [add_sub_cancel_right] using this
          rw [norm_smul, Real.norm_eq_abs] at h2
          nlinarith [norm_nonneg v]
        simp [dq, hgx, hgxh]
    · filter_upwards with x
      simpa [dq, smul_eq_mul] using
        tendsto_diffQuot_of_differentiableAt (e := v) (hg.differentiable one_ne_zero x)
  have hconst : Tendsto (fun h ↦ ∫ x, dq h x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simp [hzero]
  exact tendsto_nhds_unique htend hconst

/-- Fundamental lemma of the calculus of variations on an open ball for continuous functions. -/
theorem eq_zero_of_setIntegral_mul_eq_zero {m : ℕ} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContinuousOn f (ball 0 r))
    (hzero : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, f x * φ x = 0) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  wlog hpos : 0 < f x₀ generalizing f
  · have hneg : 0 < (-f) x₀ := by
      have : f x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      simpa using neg_pos.mpr this
    exact this hf.neg (fun {φ} h1 h2 h3 ↦ by
      have h := hzero h1 h2 h3
      simpa [neg_mul, integral_neg] using congrArg Neg.neg h) (by simpa using hne) hneg
  have hnhds : ∀ᶠ x in 𝓝 x₀, f x₀ / 2 < f x :=
    (hf.continuousAt (isOpen_ball.mem_nhds hx₀)).eventually (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem hnhds (isOpen_ball.mem_nhds hx₀))
  obtain ⟨η, hη_sm, hη_rng, hη_one, hη_hc, hη_supp⟩ :=
    (isCompact_closedBall x₀ (δ / 4)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by linarith : δ / 4 < δ))
  have hη_ball : tsupport η ⊆ ball 0 r :=
    hη_supp.trans fun y hy ↦ (hδ_sub hy).2
  have hint_eq := hzero (hη_sm.of_le (by simp)) hη_hc hη_ball
  have hint_pos : 0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, f x * η x := by
    have hint_on : IntegrableOn (fun x ↦ f x * η x) (ball 0 r) volume :=
      integrableOn_of_continuousOn_support_subset hη_hc.isCompact hη_ball
        (hf.mul hη_sm.continuous.continuousOn) fun x hx ↦ by
          have h0 : η x = 0 := by by_contra hne0; exact hx (subset_tsupport η hne0)
          simp [h0]
    have hnn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, 0 ≤ f x * η x := by
      intro x _
      by_cases hx : x ∈ ball x₀ δ
      · have hfx : f x₀ / 2 < f x := (hδ_sub hx).1
        exact mul_nonneg (by linarith) (hη_rng ⟨x, rfl⟩).1
      · have h0 : η x = 0 := by
          by_contra hne0; exact hx (hη_supp (subset_tsupport η hne0))
        simp [h0]
    have hmono : ∫ x in ball x₀ (δ / 4), f x * η x ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, f x * η x :=
      setIntegral_mono_set hint_on (ae_restrict_of_forall_mem measurableSet_ball hnn)
        (Eventually.of_forall fun y hy ↦ (hδ_sub (ball_subset_ball (by linarith) hy)).2)
    have hlow : (f x₀ / 2) * volume.real (ball x₀ (δ / 4)) ≤
        ∫ x in ball x₀ (δ / 4), f x * η x := by
      have h1 : ∫ x in ball x₀ (δ / 4), (f x₀ / 2) ≤
          ∫ x in ball x₀ (δ / 4), f x * η x := by
        refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top).ne)
          (hint_on.mono_set fun y hy ↦ (hδ_sub (ball_subset_ball (by linarith) hy)).2)
          measurableSet_ball fun y hy ↦ ?_
        have hη1 : η y = 1 := interior_subset (hη_one (ball_subset_closedBall hy))
        rw [hη1, mul_one]
        have hfy : f x₀ / 2 < f y := (hδ_sub (ball_subset_ball (by linarith) hy)).1
        exact hfy.le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have hvol_pos : 0 < volume.real (ball x₀ (δ / 4)) :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
    linarith [mul_pos (half_pos hpos) hvol_pos]
  linarith

end IntegrationHelpers

end TauCeti
