module

public import PaperLib.Analysis.LocallyConvex.SaksCompleteness
public import PaperLib.Analysis.LocallyConvex.SubmixedTopology
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak\* Dual and Dual Mackey Saks Spaces

We construct and analyze two canonical dual classes of Saks spaces over `𝕜` (`[RCLike 𝕜]`),
establishing completeness, semi-reflexivity, submixed coincidence (`γ_s = γ`), mixed-topology
identifications, and C-sequentiality:

1. **Weak\* dual Saks spaces `(X', ‖·‖, σ^*)`**: Banach–Alaoglu compactness of the closed unit
   ball, completeness, semi-reflexivity, equality `γ_s = γ`, identification of `γ[‖·‖, σ^*]` with
   the topology `τ_c(X', X)` of uniform convergence on norm-compact subsets of `X`, and
   C-sequentiality for separable `X`.
2. **Dual Mackey Saks spaces `(X', ‖·‖, μ^*)`, Schur spaces, and SWCG spaces**: completeness and
   semi-reflexivity of `(X', γ[‖·‖, μ^*])`, Krein–Šmulian collapse `γ[‖·‖, μ^*] = μ^*` on Banach
   spaces, `μ^*`-compactness of `B_{X'}` for Schur spaces (including `ℓ¹`), and C-sequentiality
   for strongly weakly compactly generated (SWCG) Banach spaces via Krein's weak-compactness
   theorem for closed absolutely convex hulls.

We also provide shared pointwise-convergence seminorm systems used across dual, operator, and
Radon-measure Saks spaces.

All results are proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.sotFinsetSeminorms`, `LocallyConvex.sot_induced_eq_pi`,
  `LocallyConvex.isNormingSeminormSystem_sotFinsetSeminorms`.
* `LocallyConvex.weakStarSaks`, `LocallyConvex.isCompact_closedBall_weakStarSaks`,
  `LocallyConvex.completeSpace_weakStarSaks_mixed`,
  `LocallyConvex.isSemiReflexive_weakStarSaks_mixed`,
  `LocallyConvex.submixedTopology_eq_mixedTopology_weakStarSaks`,
  `LocallyConvex.compactConvergenceSeminorm`, `LocallyConvex.compactConvergenceTopology`,
  `LocallyConvex.mixedTopology_weakStarSaks_eq_compactConvergence`,
  `LocallyConvex.isCSequential_weakStarSaks_mixed`.
* `LocallyConvex.dualMackeySaks`, `LocallyConvex.completeSpace_dualMackeySaks_mixed`,
  `LocallyConvex.isSemiReflexive_dualMackeySaks_mixed`,
  `LocallyConvex.mixedTopology_dualMackeySaks_eq_coarse`,
  `LocallyConvex.IsSchurSpace`, `LocallyConvex.isSchurSpace_lp_one`,
  `LocallyConvex.isCompact_closedBall_dualMackeySaks_of_isSchurSpace`,
  `LocallyConvex.isCompact_closedBall_dualMackeySaks_lp_one`,
  `LocallyConvex.IsSWCGSpace`, `LocallyConvex.isSWCGSpace_of_isSemiReflexive`,
  `LocallyConvex.isCSequential_dualMackeySaks_mixed_of_isSWCGSpace`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity

namespace LocallyConvex

universe u v w

/-! ### Shared Pointwise Seminorm and Metrizability Helpers -/

section Helpers

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private def sotEvalSeminorm (x : X) : Seminorm 𝕜 (X →L[𝕜] Y) :=
  (normSeminorm 𝕜 Y).comp
    ({ toFun := fun T : X →L[𝕜] Y ↦ T x
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : (X →L[𝕜] Y) →ₗ[𝕜] Y)

@[simp]
private lemma sotEvalSeminorm_apply (x : X) (T : X →L[𝕜] Y) :
    sotEvalSeminorm 𝕜 X Y x T = ‖T x‖ := by rfl

/-- The family of finite-supremum strong-operator seminorms indexed by finite subsets of the
closed unit ball `Metric.closedBall (0 : X) 1`. -/
def sotFinsetSeminorms : Set (Seminorm 𝕜 (X →L[𝕜] Y)) :=
  Set.range fun s : Finset (Metric.closedBall (0 : X) 1) ↦
    s.sup fun x ↦ sotEvalSeminorm 𝕜 X Y x.val

/-- The strong operator topology on `X →L[𝕜] Y` induced by `PointwiseConvergenceCLM` agrees with
the topology induced by the coercion `(T : X →L[𝕜] Y) ↦ (T : X → Y)`. -/
theorem sot_induced_eq_pi :
    TopologicalSpace.induced
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y) inferInstance =
    TopologicalSpace.induced (fun T : X →L[𝕜] Y ↦ (T : X → Y)) inferInstance := by
  have h := (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id 𝕜) X Y).isInducing.eq_induced
  exact (congrArg (TopologicalSpace.induced
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y)) h).trans
    (induced_compose ..)

/-- `sotFinsetSeminorms 𝕜 X Y` is a norming seminorm system for the strong operator topology on
`X →L[𝕜] Y`. -/
theorem isNormingSeminormSystem_sotFinsetSeminorms :
    IsNormingSeminormSystem 𝕜
      (TopologicalSpace.induced
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y) inferInstance)
      (sotFinsetSeminorms 𝕜 X Y) := by
  classical
  let τ : TopologicalSpace (X →L[𝕜] Y) := TopologicalSpace.induced
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y) inferInstance
  have hws_pt : WithSeminorms (fun x : X ↦
      (sotEvalSeminorm 𝕜 X Y x).comp (toWithLinTop 𝕜 τ).symm.toLinearMap) := by
    let pPi : SeminormFamily 𝕜 (X → Y) (Σ _ : X, Unit) :=
      fun ⟨x, _⟩ ↦ (normSeminorm 𝕜 Y).comp (LinearMap.proj x)
    have hws_pi : WithSeminorms pPi :=
      withSeminorms_pi (p := fun _ : X ↦ fun _ : Unit ↦ normSeminorm 𝕜 Y)
        (fun _ ↦ norm_withSeminorms 𝕜 Y)
    let coeLin : WithLinTop τ →ₗ[𝕜] (X → Y) :=
      { toFun := fun T x ↦ (toWithLinTop 𝕜 τ).symm T x
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h1 := LinearMap.withSeminorms_induced hws_pi coeLin
    have htop : (inferInstance : TopologicalSpace (WithLinTop τ)) =
        TopologicalSpace.induced coeLin inferInstance := sot_induced_eq_pi 𝕜 X Y
    rw [← htop] at h1
    exact h1.congr
      (fun x ↦ ⟨{⟨x, ()⟩}, 1, fun T ↦ by
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
          LinearEquiv.coe_toLinearMap, SeminormFamily.comp_apply, pPi, LinearMap.proj_apply,
          coe_normSeminorm]
        rfl⟩)
      (fun ⟨x, _⟩ ↦ ⟨{x}, 1, fun T ↦ by
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
          LinearEquiv.coe_toLinearMap, SeminormFamily.comp_apply, pPi, LinearMap.proj_apply,
          coe_normSeminorm]
        rfl⟩)
  have hws_fin : WithSeminorms (fun p : sotFinsetSeminorms 𝕜 X Y ↦
      p.val.comp (toWithLinTop 𝕜 τ).symm.toLinearMap) := by
    refine hws_pt.congr (fun p ↦ ?_) (fun x ↦ ?_)
    · rcases p.property with ⟨s, hs⟩
      refine ⟨s.image Subtype.val, 1, fun T ↦ ?_⟩
      simp only [one_smul, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, ← hs]
      exact Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun y hy ↦
        Seminorm.le_finset_sup_apply (Finset.mem_image_of_mem Subtype.val hy)
    · by_cases hx : x = 0
      · exact ⟨∅, 0, fun T ↦ by simp [hx]⟩
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let y : Metric.closedBall (0 : X) 1 := ⟨(‖x‖ : 𝕜)⁻¹ • x, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
        refine ⟨{⟨({y} : Finset _).sup (fun z ↦ sotEvalSeminorm 𝕜 X Y z.val), ⟨{y}, rfl⟩⟩},
          ‖x‖₊, fun T ↦ ?_⟩
        simp only [Finset.sup_singleton, Seminorm.comp_apply, smul_apply, NNReal.smul_def,
          smul_eq_mul, coe_nnNorm, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          sotEvalSeminorm_apply]
        change ‖(toWithLinTop 𝕜 τ).symm T x‖ ≤
          ‖x‖ * ‖(toWithLinTop 𝕜 τ).symm T ((‖x‖ : 𝕜)⁻¹ • x)‖
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
          mul_inv_cancel_left₀ hx_pos.ne']
  have hsys : IsSeminormSystem 𝕜 τ (sotFinsetSeminorms 𝕜 X Y) :=
    isSeminormSystem_iff.mpr ⟨⟨⊥, ∅, by simp⟩, by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
      exact ⟨(s₁ ∪ s₂).sup fun x ↦ sotEvalSeminorm 𝕜 X Y x.val, ⟨s₁ ∪ s₂, rfl⟩,
        Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩,
      hws_fin⟩
  have hle : ∀ p ∈ sotFinsetSeminorms 𝕜 X Y, ∀ T : X →L[𝕜] Y, p T ≤ ‖T‖ := by
    rintro _ ⟨s, rfl⟩ T
    refine Seminorm.finset_sup_apply_le (norm_nonneg T) fun x _ ↦ ?_
    have hx : ‖x.val‖ ≤ 1 := by
      have h := x.property; rwa [Metric.mem_closedBall, dist_zero_right] at h
    exact (T.le_opNorm x.val).trans (mul_le_of_le_one_right (norm_nonneg T) hx)
  refine isNormingSeminormSystem_iff.mpr ⟨hsys, hle, fun T ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hle p hp T) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound T
    (Real.sSup_nonneg <| by rintro _ ⟨p, _, rfl⟩; exact apply_nonneg p T) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : Metric.closedBall (0 : X) 1 := ⟨(‖x‖ : 𝕜)⁻¹ • x, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    have hbd : ‖T y.val‖ ≤
        sSup ((fun p : Seminorm 𝕜 (X →L[𝕜] Y) ↦ p T) '' sotFinsetSeminorms 𝕜 X Y) :=
      le_csSup ⟨‖T‖, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp T⟩
        ⟨({y} : Finset _).sup fun z ↦ sotEvalSeminorm 𝕜 X Y z.val, ⟨{y}, rfl⟩, by simp⟩
    simp only [y, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos] at hbd
    exact ((inv_mul_le_iff₀ hx_pos).mp hbd).trans_eq (mul_comm _ _)

private lemma weakDual_induced_eq_sot :
    TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X)
      inferInstance =
    TopologicalSpace.induced
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X 𝕜) inferInstance := by
  have heq : (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) =
      (PointwiseConvergenceCLM.equivWeakDual (𝕜 := 𝕜) (E := X)) ∘
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X 𝕜 := rfl
  rw [heq, ← induced_compose]
  exact congrArg (TopologicalSpace.induced
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X 𝕜))
    ((PointwiseConvergenceCLM.equivWeakDual (𝕜 := 𝕜) (E := X)).toHomeomorph.isInducing.eq_induced
      ).symm

/-- For a separable normed space `X`, the weak\* closed unit ball of `WeakDual 𝕜 X` is
first-countable. -/
theorem firstCountable_weakDual_closedBall [TopologicalSpace.SeparableSpace X] :
    FirstCountableTopology
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 :
        Set (WeakDual 𝕜 X)) := by
  have := WeakDual.metrizable_of_isCompact 𝕜 X _
    (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1)
  infer_instance

/-- For any compact metric space `K`, the Banach space `C(K, ℝ)` is separable. -/
theorem separableSpace_continuousMap_of_compactMetric {K : Type*} [MetricSpace K]
    [CompactSpace K] : TopologicalSpace.SeparableSpace C(K, ℝ) :=
  inferInstance

end Helpers

/-! ### 1. Weak\* Saks Space `(X', ‖·‖, σ^*)` and Compact-Convergence Identification -/

section WeakStarSaks

section WeakStarCore

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isNormingSeminormSystem_weakStarFinsetSeminorms :
    IsNormingSeminormSystem 𝕜
      (TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X)
        inferInstance)
      (sotFinsetSeminorms 𝕜 X 𝕜) :=
  weakDual_induced_eq_sot 𝕜 X ▸ isNormingSeminormSystem_sotFinsetSeminorms 𝕜 X 𝕜

/-- The weak\* Saks space `(X', ‖·‖, σ^*)` on `StrongDual 𝕜 X`, with the operator norm and weak\*
topology `σ(X', X)`. -/
def weakStarSaks : SaksSpace 𝕜 (StrongDual 𝕜 X) :=
  ⟨TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) inferInstance,
    (isNormingSeminormSystem_weakStarFinsetSeminorms 𝕜 X).isHausdorffLCS,
    (isNormingSeminormSystem_weakStarFinsetSeminorms 𝕜 X).norm_le,
    ⟨sotFinsetSeminorms 𝕜 X 𝕜, isNormingSeminormSystem_weakStarFinsetSeminorms 𝕜 X⟩⟩

@[simp]
theorem weakStarSaks_coarseTopology :
    (weakStarSaks 𝕜 X).coarseTopology =
      TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X)
        inferInstance := by rfl

/-- Banach–Alaoglu compactness of the closed unit ball in `(weakStarSaks 𝕜 X).coarseTopology`. -/
theorem isCompact_closedBall_weakStarSaks :
    @IsCompact (StrongDual 𝕜 X) (weakStarSaks 𝕜 X).coarseTopology
      (Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
  rw [weakStarSaks_coarseTopology]
  let _ : TopologicalSpace (StrongDual 𝕜 X) :=
    TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) inferInstance
  rw [(Topology.IsInducing.mk (f := (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X))
    rfl).isCompact_iff]
  have himg : StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
    ext ψ; exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ hφ, fun hψ ↦ ⟨WeakDual.toStrongDual ψ, hψ, rfl⟩⟩
  rw [himg]; exact WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1

/-- The mixed space `(weakStarSaks 𝕜 X).Mixed` is complete. -/
theorem completeSpace_weakStarSaks_mixed : CompleteSpace (weakStarSaks 𝕜 X).Mixed :=
  (weakStarSaks 𝕜 X).completeSpace_mixed_of_isCompact_closedBall_coarse
    (isCompact_closedBall_weakStarSaks 𝕜 X)

/-- The mixed space `(weakStarSaks 𝕜 X).Mixed` is semi-reflexive. -/
theorem isSemiReflexive_weakStarSaks_mixed : IsSemiReflexive 𝕜 (weakStarSaks 𝕜 X).Mixed :=
  (weakStarSaks 𝕜 X).isSemiReflexive_mixed_of_isCompact_closedBall_coarse
    (isCompact_closedBall_weakStarSaks 𝕜 X)

/-- On `weakStarSaks 𝕜 X`, the canonical submixed topology equals the mixed topology. -/
theorem submixedTopology_eq_mixedTopology_weakStarSaks :
    (weakStarSaks 𝕜 X).submixedTopology = (weakStarSaks 𝕜 X).mixedTopology :=
  (weakStarSaks 𝕜 X).submixedTopology_eq_mixedTopology_of_isCompact_closedBall
    (isCompact_closedBall_weakStarSaks 𝕜 X)

end WeakStarCore

section CompactConvergence

variable (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The seminorm `φ ↦ sup_{x ∈ K ∪ {0}} ‖φ x‖` of uniform convergence on a compact set `K ⊆ X`. -/
def compactConvergenceSeminorm (K : Set X) (hK : IsCompact K) : Seminorm 𝕜 (StrongDual 𝕜 X) :=
  have hbdd (φ : StrongDual 𝕜 X) : BddAbove (insert (0 : ℝ) ((fun x : X ↦ ‖φ x‖) '' K)) :=
    (hK.image φ.continuous.norm).bddAbove.insert 0
  Seminorm.ofSMulLE (𝕜 := 𝕜) (fun φ ↦ sSup (insert (0 : ℝ) ((fun x : X ↦ ‖φ x‖) '' K)))
    (le_antisymm (csSup_le (Set.insert_nonempty _ _) <| by
      rintro _ (rfl | ⟨x, _, rfl⟩) <;> simp) (le_csSup (hbdd 0) (mem_insert _ _)))
    (fun φ ψ ↦ csSup_le (Set.insert_nonempty _ _) <| by
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact add_nonneg (le_csSup (hbdd φ) (mem_insert _ _)) (le_csSup (hbdd ψ) (mem_insert _ _))
      · exact (norm_add_le (φ x) (ψ x)).trans (add_le_add
          (le_csSup (hbdd φ) (mem_insert_of_mem _ (mem_image_of_mem _ hx)))
          (le_csSup (hbdd ψ) (mem_insert_of_mem _ (mem_image_of_mem _ hx)))))
    (fun c φ ↦ csSup_le (Set.insert_nonempty _ _) <| by
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact mul_nonneg (norm_nonneg c) (le_csSup (hbdd φ) (mem_insert _ _))
      · change ‖c • φ x‖ ≤ _; rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (hbdd φ) (mem_insert_of_mem _ (mem_image_of_mem _ hx))) (norm_nonneg c))

@[simp, grind =]
theorem compactConvergenceSeminorm_apply (K : Set X) (hK : IsCompact K) (φ : StrongDual 𝕜 X) :
    compactConvergenceSeminorm 𝕜 K hK φ = sSup (insert (0 : ℝ) ((fun x : X ↦ ‖φ x‖) '' K)) := by
  rfl

end CompactConvergence

section WeakStarIdentification

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The topology `τ_c(X', X)` of uniform convergence on norm-compact subsets of `X`. -/
@[instance_reducible]
def compactConvergenceTopology : TopologicalSpace (StrongDual 𝕜 X) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜)
    (fun K : {K : Set X // IsCompact K} ↦
      compactConvergenceSeminorm 𝕜 K.val K.property)).topology

theorem compactConvergenceTopology_def :
    compactConvergenceTopology 𝕜 X = (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜)
      (fun K : {K : Set X // IsCompact K} ↦
        compactConvergenceSeminorm 𝕜 K.val K.property)).topology := by
  rfl

private lemma withSeminorms_compactConvergence :
    WithSeminorms (fun K : {K : Set X // IsCompact K} ↦
      (compactConvergenceSeminorm 𝕜 K.val K.property).comp
        (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm.toLinearMap) :=
  WithSeminorms.mk rfl

private lemma compactConvergenceSeminorm_le_iff {K : Set X} (hK : IsCompact K)
    {φ : StrongDual 𝕜 X} {M : ℝ} (hM : 0 ≤ M) :
    compactConvergenceSeminorm 𝕜 K hK φ ≤ M ↔ ∀ x ∈ K, ‖φ x‖ ≤ M := by
  rw [compactConvergenceSeminorm_apply]
  exact ⟨fun h x hx ↦ (le_csSup ((hK.image φ.continuous.norm).bddAbove.insert 0)
    (mem_insert_of_mem _ (mem_image_of_mem _ hx))).trans h, fun h ↦
    csSup_le (Set.insert_nonempty _ _) <| by rintro _ (rfl | ⟨x, hx, rfl⟩); exacts [hM, h x hx]⟩

/-- **Banach–Dieudonné / Cooper Identification**: `(weakStarSaks 𝕜 X).mixedTopology` equals the
topology `τ_c(X', X)` of uniform convergence on norm-compact subsets of `X`. -/
theorem mixedTopology_weakStarSaks_eq_compactConvergence :
    (weakStarSaks 𝕜 X).mixedTopology = compactConvergenceTopology 𝕜 X := by
  classical
  have hws_cc := withSeminorms_compactConvergence 𝕜 X
  have hΓ : IsNormingSeminormSystem 𝕜 (weakStarSaks 𝕜 X).coarseTopology
      (sotFinsetSeminorms 𝕜 X 𝕜) := isNormingSeminormSystem_weakStarFinsetSeminorms 𝕜 X
  refine le_antisymm ?_ ?_
  · refine (weakStarSaks 𝕜 X).mixedTopology_le_of_eq_on_bounded hws_cc.isTopologicalAddGroup ?_
    intro B hB
    refine le_antisymm (induced_mono ?_) ?_
    · refine (@continuous_id_iff_le (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
        (weakStarSaks 𝕜 X).coarseTopology).mp <|
        hws_cc.continuous_of_isBounded hΓ.isSeminormSystem.withSeminorms
          ((toWithLinTop 𝕜 (weakStarSaks 𝕜 X).coarseTopology).toLinearMap.comp
            (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm.toLinearMap) fun p ↦ ?_
      rcases p.property with ⟨s, hs⟩
      let K : Set X := Subtype.val '' (s : Set (Metric.closedBall (0 : X) 1))
      have hK : IsCompact K := (s.finite_toSet.image Subtype.val).isCompact
      refine ⟨{⟨K, hK⟩}, 1, fun φ ↦ ?_⟩
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
        LinearEquiv.coe_toLinearMap, ← hs]
      exact Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun x hx ↦
        (compactConvergenceSeminorm_le_iff 𝕜 X hK (apply_nonneg _ _)).mp le_rfl x.val
          (mem_image_of_mem Subtype.val hx)
    · obtain ⟨R₀, hR₀⟩ := hB.exists_norm_le
      let R : ℝ := max R₀ 1; have hR_pos : 0 < R := by positivity
      have hBR : ∀ φ ∈ B, ‖φ‖ ≤ R := fun φ hφ ↦ (hR₀ φ hφ).trans (le_max_left R₀ 1)
      rw [← @continuous_id_iff_le B
          (TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology)
          (TopologicalSpace.induced Subtype.val (compactConvergenceTopology 𝕜 X)),
        @continuous_iff_continuousAt B B
          (TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology)
          (TopologicalSpace.induced Subtype.val (compactConvergenceTopology 𝕜 X))]
      intro φ₀
      change Tendsto id
        (@nhds B (TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology) φ₀)
        (@nhds B (TopologicalSpace.induced Subtype.val (compactConvergenceTopology 𝕜 X)) φ₀)
      rw [@nhds_induced (StrongDual 𝕜 X) B (compactConvergenceTopology 𝕜 X) Subtype.val φ₀,
        Filter.tendsto_comap_iff]
      intro U hU
      obtain ⟨s, ε, hε_pos, hsU⟩ := (hws_cc.mem_nhds_iff
        (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X) φ₀.val) U).mp hU
      let δ : ℝ := ε / (6 * R)
      obtain ⟨F, -, hcov⟩ := (s.isCompact_biUnion fun K' _ ↦ K'.property).elim_nhds_subcover
        (fun x ↦ Metric.ball x δ)
        (fun x _ ↦ Metric.ball_mem_nhds x (div_pos hε_pos (by positivity)))
      rw [Filter.mem_map,
        @nhds_induced (StrongDual 𝕜 X) B (weakStarSaks 𝕜 X).coarseTopology Subtype.val φ₀,
        Filter.mem_comap]
      let W : Set (StrongDual 𝕜 X) := ⋂ x : F, {φ | ‖(φ - φ₀.val) x.val‖ < ε / 2}
      have hW_open : @IsOpen (StrongDual 𝕜 X) (weakStarSaks 𝕜 X).coarseTopology W := by
        let _ : TopologicalSpace (StrongDual 𝕜 X) := (weakStarSaks 𝕜 X).coarseTopology
        refine isOpen_iInter_of_finite fun x ↦ ?_
        have hcont : Continuous fun φ : StrongDual 𝕜 X ↦ ‖(φ - φ₀.val) x.val‖ := by
          have heq : (fun φ : StrongDual 𝕜 X ↦ ‖(φ - φ₀.val) x.val‖) =
              fun φ ↦ ‖StrongDual.toWeakDual φ x.val - φ₀.val x.val‖ := funext fun φ ↦ by simp
          rw [heq]
          exact ((WeakDual.continuous_eval continuous_induced_dom x.val).sub
            continuous_const).norm
        exact hcont.isOpen_preimage _ isOpen_Iio
      refine ⟨W, @IsOpen.mem_nhds _ (weakStarSaks 𝕜 X).coarseTopology _ _ hW_open
        (by simp [W, half_pos hε_pos]), fun φ hφW ↦ hsU ?_⟩
      change toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X) φ.val ∈
        (s.sup fun K' ↦ (compactConvergenceSeminorm 𝕜 K'.val K'.property).comp
          (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm.toLinearMap).ball
          (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X) φ₀.val) ε
      rw [Seminorm.mem_ball]
      refine Seminorm.finset_sup_apply_lt hε_pos fun K' hK's ↦ ?_
      change compactConvergenceSeminorm 𝕜 K'.val K'.property (φ.val - φ₀.val) < ε
      have hle :
          compactConvergenceSeminorm 𝕜 K'.val K'.property (φ.val - φ₀.val) ≤ 5 / 6 * ε := by
        refine (compactConvergenceSeminorm_le_iff 𝕜 X K'.property (by positivity)).mpr
          fun y hy ↦ ?_
        obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hcov (mem_biUnion hK's hy))
        have hfx : ‖(φ.val - φ₀.val) x‖ < ε / 2 := mem_iInter.mp hφW ⟨x, hxF⟩
        have hdiff_norm : ‖φ.val - φ₀.val‖ ≤ 2 * R :=
          (norm_sub_le φ.val φ₀.val).trans
            (by linarith [hBR φ.val φ.property, hBR φ₀.val φ₀.property])
        have hyx' : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hyx
        have hterm : ‖(φ.val - φ₀.val) (y - x)‖ ≤ 2 * R * δ :=
          ((φ.val - φ₀.val).le_opNorm (y - x)).trans
            (mul_le_mul hdiff_norm hyx'.le (norm_nonneg _) (by positivity))
        have h2Rd : 2 * R * δ = ε / 3 := by dsimp [δ]; field_simp [hR_pos.ne']; ring
        have hsplit :
            ‖(φ.val - φ₀.val) y‖ ≤ ‖(φ.val - φ₀.val) x‖ + ‖(φ.val - φ₀.val) (y - x)‖ :=
          (show (φ.val - φ₀.val) y = (φ.val - φ₀.val) x + (φ.val - φ₀.val) (y - x) by
            rw [← map_add, add_sub_cancel]) ▸ norm_add_le _ _
        linarith
      linarith
  · rw [← (weakStarSaks 𝕜 X).submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall hΓ
      (isCompact_closedBall_weakStarSaks 𝕜 X), SaksSpace.submixedTopologyOf_def]
    have hΓ_le : ∀ p ∈ sotFinsetSeminorms 𝕜 X 𝕜, ∀ φ : StrongDual 𝕜 X, p φ ≤ ‖φ‖ :=
      fun _ hp ↦ hΓ.le_norm_of_mem hp
    have hws_sub := (isSeminormSystem_submixedSeminorms hΓ.isSeminormSystem.nonempty
      hΓ_le).withSeminorms
    refine (@continuous_id_iff_le (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
      (submixedTopology 𝕜 hΓ_le)).mp <|
      hws_cc.continuous_of_isBounded hws_sub
        ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).toLinearMap.comp
          (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm.toLinearMap) fun q ↦ ?_
    rcases (mem_submixedSeminorms_iff hΓ_le).mp q.property with ⟨idx, hq⟩
    let F : ℕ → Finset (Metric.closedBall (0 : X) 1) :=
      fun n ↦ Classical.choose (idx.seminormSeq n).property
    have hF (n : ℕ) :
        (idx.seminormSeq n).val = (F n).sup fun x ↦ sotEvalSeminorm 𝕜 X 𝕜 x.val :=
      (Classical.choose_spec (idx.seminormSeq n).property).symm
    let K : Set X := insert (0 : X) (⋃ n : ℕ, (fun x : Metric.closedBall (0 : X) 1 ↦
      (idx.weight n : 𝕜) • x.val) '' (F n : Set (Metric.closedBall (0 : X) 1)))
    have hK_cpt : IsCompact K := by
      refine isCompact_iff_finite_subcover.mpr fun U hU_open hK_cov ↦ ?_
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hK_cov (mem_insert 0 _))
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open i₀) 0 hi₀
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp idx.tendsto_weight δ hδ_pos
      have hKfin_cpt : IsCompact (⋃ n ∈ Finset.range N, (fun x : Metric.closedBall (0 : X) 1 ↦
          (idx.weight n : 𝕜) • x.val) '' (F n : Set (Metric.closedBall (0 : X) 1))) :=
        (Finset.finite_toSet _).isCompact_biUnion fun n _ ↦ ((F n).finite_toSet.image _).isCompact
      obtain ⟨t, ht_cov⟩ := hKfin_cpt.elim_finite_subcover U hU_open fun x hx ↦
        hK_cov (mem_insert_of_mem _ (by
          rcases mem_iUnion₂.mp hx with ⟨n, _, hxn⟩; exact mem_iUnion.mpr ⟨n, hxn⟩))
      refine ⟨insert i₀ t, fun x hx ↦ ?_⟩
      rcases hx with rfl | hxU
      · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
      · rcases mem_iUnion.mp hxU with ⟨n, ⟨y, hyF, rfl⟩⟩
        by_cases hn : n < N
        · obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht_cov
            (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, ⟨y, hyF, rfl⟩⟩))
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hxi⟩
        · push Not at hn
          have hwn : idx.weight n < δ := by
            simpa [Real.dist_eq, abs_of_nonneg (idx.weight_nonneg n)] using hN n hn
          have hy_norm : ‖y.val‖ ≤ 1 := by
            have h := y.property; rwa [Metric.mem_closedBall, dist_zero_right] at h
          refine mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hball ?_⟩
          rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (idx.weight_nonneg n)]
          exact (mul_le_of_le_one_right (idx.weight_nonneg n) hy_norm).trans_lt hwn
    refine ⟨{⟨K, hK_cpt⟩}, 1, fun φ ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
      ← hq, submixedSeminorm_apply]
    refine ciSup_le fun n ↦ ?_
    rw [hF n]
    by_cases hwn : idx.weight n = 0
    · rw [hwn, zero_mul]; exact apply_nonneg _ _
    · have hwn_pos : 0 < idx.weight n := lt_of_le_of_ne (idx.weight_nonneg n) (Ne.symm hwn)
      have hsup : ((F n).sup fun x ↦ sotEvalSeminorm 𝕜 X 𝕜 x.val)
          ((toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm φ) ≤
          (idx.weight n)⁻¹ * compactConvergenceSeminorm 𝕜 K hK_cpt
            ((toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm φ) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun x hx ↦ ?_
        have hbd := (compactConvergenceSeminorm_le_iff 𝕜 X hK_cpt
            (φ := (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm φ)
            (apply_nonneg _ _)).mp le_rfl
          ((idx.weight n : 𝕜) • x.val) (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, ⟨x, hx, rfl⟩⟩))
        rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hwn_pos] at hbd
        exact (le_inv_mul_iff₀ hwn_pos).mpr hbd
      exact (mul_le_mul_of_nonneg_left hsup hwn_pos.le).trans_eq
        (mul_inv_cancel_left₀ hwn_pos.ne' _)

/-- If `X` is separable, the mixed weak\* dual space `(weakStarSaks 𝕜 X).Mixed` is C-sequential. -/
theorem isCSequential_weakStarSaks_mixed [TopologicalSpace.SeparableSpace X] :
    IsCSequential (weakStarSaks 𝕜 X).Mixed := by
  refine (weakStarSaks 𝕜 X).isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  let B₁ : Set (StrongDual 𝕜 X) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let W₁ : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' B₁
  have hfc_W₁ : FirstCountableTopology W₁ := firstCountable_weakDual_closedBall 𝕜 X
  let e : B₁ → W₁ := fun φ ↦ ⟨StrongDual.toWeakDual φ.val, φ.property⟩
  let _ : TopologicalSpace B₁ :=
    TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology
  have hind : Topology.IsInducing e :=
    ⟨by
      change TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology =
        TopologicalSpace.induced e (TopologicalSpace.induced Subtype.val inferInstance)
      rw [weakStarSaks_coarseTopology, induced_compose, induced_compose]; rfl⟩
  rw [hind.nhds_eq_comap]
  have _ : (𝓝 (e ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).IsCountablyGenerated :=
    hfc_W₁.nhds_generated_countable _
  exact Filter.comap.isCountablyGenerated _ _

end WeakStarIdentification

end WeakStarSaks

/-! ### 2. Dual Mackey Saks Space `(X', ‖·‖, μ^*)`, Schur Spaces, and SWCG Spaces -/

section DualMackeySaks

section DualMackeyCore

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

private lemma isHausdorffLCS_dualMackey :
    IsHausdorffLCS 𝕜 (topDualPairing 𝕜 X).mackeyTopology :=
  ⟨MackeySpace.instIsTopologicalAddGroup (topDualPairing 𝕜 X),
    MackeySpace.instContinuousSMul (topDualPairing 𝕜 X),
    (MackeySpace.withSeminorms (topDualPairing 𝕜 X)).toPolynormableSpace,
    t2Space_antitone (topDualPairing 𝕜 X).mackeyTopology_le_weakBilin
      (inferInstance : T2Space (WeakDual 𝕜 X))⟩

omit [IsScalarTower ℝ 𝕜 X] in
private lemma norm_le_dualMackey :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (StrongDual 𝕜 X)) ≤
      (topDualPairing 𝕜 X).mackeyTopology := by
  let B := topDualPairing 𝕜 X
  refine (@continuous_id_iff_le (StrongDual 𝕜 X) UniformSpace.toTopologicalSpace
    B.mackeyTopology).mp <|
    (norm_withSeminorms 𝕜 (StrongDual 𝕜 X)).continuous_of_isBounded (MackeySpace.withSeminorms B)
      (toWithLinTop 𝕜 B.mackeyTopology).toLinearMap fun K ↦ ?_
  have hK_bdd : Bornology.IsBounded K.val := by
    have hpre : Bornology.IsBounded (toWeakSpace 𝕜 X ⁻¹' (toWeakSpace 𝕜 X '' K.val)) :=
      K.property.isCompact.isBounded_toWeakSpace_preimage
    rwa [Set.preimage_image_eq _ (toWeakSpace 𝕜 X).injective] at hpre
  obtain ⟨R, hR⟩ := hK_bdd.exists_norm_le
  refine ⟨{()}, (max R 0).toNNReal, fun φ ↦ ?_⟩
  simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul, coe_normSeminorm,
    Real.coe_toNNReal _ (le_max_right R 0)]
  change B.mackeySeminorm K.val K.property φ ≤ max R 0 * ‖φ‖
  rw [B.mackeySeminorm_le_iff K.property]
  exact fun x hx ↦ (φ.le_opNorm x).trans <|
    (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg φ)).trans_eq
      (mul_comm _ _)

/-- The dual Mackey Saks space `(X', ‖·‖, μ^*)` on `StrongDual 𝕜 X`, equipped with the operator
norm and the Mackey topology `μ(X', X)` of uniform convergence on `σ(X, X')`-compact disks. -/
def dualMackeySaks : SaksSpace 𝕜 (StrongDual 𝕜 X) where
  coarseTopology := (topDualPairing 𝕜 X).mackeyTopology
  isHausdorffLCS_coarse := isHausdorffLCS_dualMackey 𝕜 X
  norm_le_coarse := norm_le_dualMackey 𝕜 X
  exists_normingSystem := by
    let _ : IsHausdorffLCS 𝕜 (topDualPairing 𝕜 X).mackeyTopology := isHausdorffLCS_dualMackey 𝕜 X
    have hind_eq : TopologicalSpace.induced
        (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X) inferInstance =
        WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X) :=
      (show TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X → WeakDual 𝕜 X)
          inferInstance =
        TopologicalSpace.induced id (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X)) from
          rfl).trans induced_id
    have hcl : @IsClosed (StrongDual 𝕜 X)
        (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X))
        (Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
      have h := (weakStarSaks 𝕜 X).isClosed_closedBall_coarse 1
      rwa [weakStarSaks_coarseTopology, hind_eq] at h
    exact (exists_isNormingSeminormSystem_iff_isClosed_closedBall
      (norm_le_dualMackey 𝕜 X)).mpr <|
      (@isOpen_compl_iff (StrongDual 𝕜 X) _ (topDualPairing 𝕜 X).mackeyTopology).mp <|
        (topDualPairing 𝕜 X).mackeyTopology_le_weakBilin _ <|
          (@isOpen_compl_iff (StrongDual 𝕜 X) _
            (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X))).mpr hcl

@[simp]
theorem dualMackeySaks_coarseTopology :
    (dualMackeySaks 𝕜 X).coarseTopology = (topDualPairing 𝕜 X).mackeyTopology := by rfl

private lemma isComplete_closedBall_dualMackey :
    let _ : IsTopologicalAddGroup (WithLinTop (topDualPairing 𝕜 X).mackeyTopology) :=
      (isHausdorffLCS_dualMackey 𝕜 X).toIsTopologicalAddGroup
    @IsComplete (WithLinTop (topDualPairing 𝕜 X).mackeyTopology)
      (WithLinTop.instUniformSpace (topDualPairing 𝕜 X).mackeyTopology)
      (toWithLinTop 𝕜 (topDualPairing 𝕜 X).mackeyTopology ''
        Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
  let _ : IsTopologicalAddGroup (WithLinTop (topDualPairing 𝕜 X).mackeyTopology) :=
    (isHausdorffLCS_dualMackey 𝕜 X).toIsTopologicalAddGroup
  let B := topDualPairing 𝕜 X
  dsimp only
  intro ℱ hℱ_cauchy hℱ_le
  have _ : ℱ.NeBot := hℱ_cauchy.1
  let B₁ : Set (StrongDual 𝕜 X) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have hℱ_B₁ : toWithLinTop 𝕜 B.mackeyTopology '' B₁ ∈ ℱ := Filter.le_principal_iff.mp hℱ_le
  let _ : UniformSpace (WeakDual 𝕜 X) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 X)
  have _ : IsUniformAddGroup (WeakDual 𝕜 X) := isUniformAddGroup_of_addCommGroup
  let toW : WithLinTop B.mackeyTopology →+ WeakDual 𝕜 X :=
    ⟨⟨fun φ ↦ StrongDual.toWeakDual ((toWithLinTop 𝕜 B.mackeyTopology).symm φ), rfl⟩,
      fun _ _ ↦ rfl⟩
  have htoW_cont : Continuous toW :=
    (@continuous_id_iff_le (StrongDual 𝕜 X) B.mackeyTopology
      (WeakBilin.instTopologicalSpace B)).mpr B.mackeyTopology_le_weakBilin
  have htoW_uc : UniformContinuous toW :=
    AddMonoidHom.uniformContinuous_of_continuousAt_zero toW htoW_cont.continuousAt
  have hpush_le : Filter.map toW ℱ ≤ Filter.principal (WeakDual.toStrongDual ⁻¹' B₁) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_of_superset hℱ_B₁ <| by rintro _ ⟨φ, hφ, rfl⟩; exact hφ
  obtain ⟨ψ₀, hψ₀B₁, hψ₀_lim⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).isComplete
    (Filter.map toW ℱ) (hℱ_cauchy.map htoW_uc) hpush_le
  let φ₀ : StrongDual 𝕜 X := WeakDual.toStrongDual ψ₀
  have hws : WithSeminorms (fun K : {K : Set X // B.IsMackeyDisk K} ↦
      (B.mackeySeminorm K.val K.property).comp
        (toWithLinTop 𝕜 B.mackeyTopology).symm.toLinearMap) :=
    MackeySpace.withSeminorms B
  refine ⟨toWithLinTop 𝕜 B.mackeyTopology φ₀, ⟨φ₀, hψ₀B₁, rfl⟩, fun U hU ↦ ?_⟩
  obtain ⟨s, ε, hε_pos, hsU⟩ := (hws.mem_nhds_iff (toWithLinTop 𝕜 B.mackeyTopology φ₀) U).mp hU
  obtain ⟨K₀, hK₀_disk, hK₀_sub⟩ := B.exists_isMackeyDisk_superset_finset s
  have hW_mem : {p : WithLinTop B.mackeyTopology × WithLinTop B.mackeyTopology |
      B.mackeySeminorm K₀ hK₀_disk
        ((toWithLinTop 𝕜 B.mackeyTopology).symm (p.2 - p.1)) < ε / 2} ∈
      𝓤 (WithLinTop B.mackeyTopology) := by
    rw [uniformity_eq_comap_nhds_zero (WithLinTop B.mackeyTopology), Filter.mem_comap]
    refine ⟨{z : WithLinTop B.mackeyTopology |
        B.mackeySeminorm K₀ hK₀_disk ((toWithLinTop 𝕜 B.mackeyTopology).symm z) < ε / 2},
      (hws.mem_nhds_iff 0 _).mpr ⟨{⟨K₀, hK₀_disk⟩}, ε / 2, half_pos hε_pos, fun z hz ↦ by
        rw [Seminorm.mem_ball_zero, Finset.sup_singleton] at hz; exact hz⟩, fun _ h ↦ h⟩
  obtain ⟨A, hA_mem, hAA⟩ := _root_.cauchy_iff.mp hℱ_cauchy |>.2 _ hW_mem
  refine Filter.mem_of_superset hA_mem fun z hzA ↦ hsU ?_
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hε_pos fun K hKs ↦ ?_
  change B.mackeySeminorm K.val K.property ((toWithLinTop 𝕜 B.mackeyTopology).symm z - φ₀) < ε
  have hle_half :
      B.mackeySeminorm K.val K.property ((toWithLinTop 𝕜 B.mackeyTopology).symm z - φ₀) ≤
        ε / 2 := by
    rw [B.mackeySeminorm_le_iff K.property]; intro x hx
    have hlim_x : Tendsto (fun w : WithLinTop B.mackeyTopology ↦
        ‖((toWithLinTop 𝕜 B.mackeyTopology).symm z -
          (toWithLinTop 𝕜 B.mackeyTopology).symm w) x‖)
        ℱ (𝓝 ‖((toWithLinTop 𝕜 B.mackeyTopology).symm z - φ₀) x‖) :=
      (((continuous_const.sub
        (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) x)).norm.tendsto ψ₀).comp
        hψ₀_lim).congr fun _ ↦ rfl
    refine le_of_tendsto hlim_x (Filter.mem_of_superset hA_mem fun w hwA ↦ ?_)
    have hlt : B.mackeySeminorm K₀ hK₀_disk
        ((toWithLinTop 𝕜 B.mackeyTopology).symm (w - z)) < ε / 2 := hAA (Set.mk_mem_prod hzA hwA)
    have hneg : (toWithLinTop 𝕜 B.mackeyTopology).symm (w - z) =
        -((toWithLinTop 𝕜 B.mackeyTopology).symm z -
          (toWithLinTop 𝕜 B.mackeyTopology).symm w) := by
      change (toWithLinTop 𝕜 B.mackeyTopology).symm w -
        (toWithLinTop 𝕜 B.mackeyTopology).symm z = _; abel
    rw [hneg, map_neg_eq_map] at hlt
    exact (B.norm_apply_le_mackeySeminorm hK₀_disk _ (hK₀_sub K hKs hx)).trans hlt.le
  linarith

/-- The mixed space `(dualMackeySaks 𝕜 X).Mixed` is complete. -/
theorem completeSpace_dualMackeySaks_mixed : CompleteSpace (dualMackeySaks 𝕜 X).Mixed :=
  (dualMackeySaks 𝕜 X).completeSpace_mixed_iff_isComplete_closedBall.mpr
    (isComplete_closedBall_dualMackey 𝕜 X)

/-- The mixed space `(dualMackeySaks 𝕜 X).Mixed` is semi-reflexive. -/
theorem isSemiReflexive_dualMackeySaks_mixed : IsSemiReflexive 𝕜 (dualMackeySaks 𝕜 X).Mixed := by
  let B := topDualPairing 𝕜 X
  refine (dualMackeySaks 𝕜 X).isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall.mpr ?_
  let f : WeakDual 𝕜 X → WeakSpace 𝕜 (dualMackeySaks 𝕜 X).Coarse :=
    fun ψ ↦ toWeakSpace 𝕜 (dualMackeySaks 𝕜 X).Coarse
      (toWithLinTop 𝕜 B.mackeyTopology (WeakDual.toStrongDual ψ))
  have hf_cont : Continuous f := WeakBilin.continuous_of_continuous_eval _ fun Ψ ↦ by
    have hcont : @Continuous (StrongDual 𝕜 X) 𝕜 B.mackeyTopology _
        (Ψ.toLinearMap.comp (toWithLinTop 𝕜 B.mackeyTopology).toLinearMap) := Ψ.continuous
    obtain ⟨x, hx⟩ := (B.isCompatibleTopology_mackeyTopology.continuous_iff
      (Ψ.toLinearMap.comp (toWithLinTop 𝕜 B.mackeyTopology).toLinearMap)).mp hcont
    exact (show (fun ψ : WeakDual 𝕜 X ↦ (topDualPairing 𝕜 (dualMackeySaks 𝕜 X).Coarse).flip
      (f ψ) Ψ) = fun ψ ↦ ψ x from funext fun ψ ↦ hx (WeakDual.toStrongDual ψ)) ▸
        LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) x
  have himg : f '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) =
      toWeakSpace 𝕜 (dualMackeySaks 𝕜 X).Coarse ''
        (toWithLinTop 𝕜 (dualMackeySaks 𝕜 X).coarseTopology ''
          Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
    ext z; simp only [mem_image, mem_preimage, f]
    exact ⟨fun ⟨ψ, hψ, h⟩ ↦ ⟨_, ⟨WeakDual.toStrongDual ψ, hψ, rfl⟩, h⟩,
      fun ⟨_, ⟨φ, hφ, rfl⟩, h⟩ ↦ ⟨StrongDual.toWeakDual φ, hφ, h⟩⟩
  rw [← himg]; exact (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).image hf_cont

/-- **Krein–Šmulian Collapse for Dual Mackey Saks Spaces**: for every Banach space `X`,
`(dualMackeySaks 𝕜 X).mixedTopology = (dualMackeySaks 𝕜 X).coarseTopology`. -/
theorem mixedTopology_dualMackeySaks_eq_coarse [CompleteSpace X] :
    (dualMackeySaks 𝕜 X).mixedTopology = (dualMackeySaks 𝕜 X).coarseTopology := by
  let B := topDualPairing 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 (StrongDual 𝕜 X) := ⟨fun r c φ ↦ by ext x; simp [smul_assoc]⟩
  refine le_antisymm (dualMackeySaks 𝕜 X).mixed_le_coarse ?_
  rw [dualMackeySaks_coarseTopology]
  have hcompat_ws : B.IsCompatibleTopology
      (WeakBilin.instTopologicalSpace B : TopologicalSpace (StrongDual 𝕜 X)) :=
    (B.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin _).mpr
      ⟨WeakBilin.instIsTopologicalAddGroup B, WeakBilin.instContinuousSMul B,
        WeakBilin.locallyConvexSpace (B := B),
        B.mackeyTopology_le_weakBilin, le_rfl⟩
  have hadd : @IsTopologicalAddGroup (StrongDual 𝕜 X) (dualMackeySaks 𝕜 X).mixedTopology _ :=
    (dualMackeySaks 𝕜 X).isHausdorffLCS_mixed.toIsTopologicalAddGroup
  have hsmul : @ContinuousSMul 𝕜 (StrongDual 𝕜 X) _ _ (dualMackeySaks 𝕜 X).mixedTopology :=
    (dualMackeySaks 𝕜 X).isHausdorffLCS_mixed.toContinuousSMul
  have hlcs : @LocallyConvexSpace ℝ (StrongDual 𝕜 X) _ _ _ _ (dualMackeySaks 𝕜 X).mixedTopology :=
    (dualMackeySaks 𝕜 X).instLocallyConvexSpaceRealSaksMixed
  refine ((B.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin hadd hsmul hlcs).mp ?_).1
  intro Φ
  constructor
  · intro hΦ_cont
    let H : Submodule 𝕜 (StrongDual 𝕜 X) := LinearMap.ker Φ
    have hH_cl_mixed : @IsClosed (StrongDual 𝕜 X) (dualMackeySaks 𝕜 X).mixedTopology
        (H : Set (StrongDual 𝕜 X)) := by
      let _ : TopologicalSpace (StrongDual 𝕜 X) := (dualMackeySaks 𝕜 X).mixedTopology
      exact isClosed_singleton.preimage hΦ_cont
    let B₁ : Set (StrongDual 𝕜 X) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
    have hHB₁_sub : @IsClosed B₁ (TopologicalSpace.induced Subtype.val
        (dualMackeySaks 𝕜 X).coarseTopology) (Subtype.val ⁻¹' (H : Set (StrongDual 𝕜 X))) := by
      rw [← (dualMackeySaks 𝕜 X).induced_mixedTopology_eq_coarse_of_isBounded
        Metric.isBounded_closedBall]
      let _ : TopologicalSpace (StrongDual 𝕜 X) := (dualMackeySaks 𝕜 X).mixedTopology
      exact hH_cl_mixed.preimage continuous_induced_dom
    have hHB₁_cl_m : @IsClosed (StrongDual 𝕜 X) B.mackeyTopology
        ((H : Set (StrongDual 𝕜 X)) ∩ B₁) := by
      let _ : TopologicalSpace (StrongDual 𝕜 X) := B.mackeyTopology
      have hce := ((dualMackeySaks 𝕜 X).isClosed_closedBall_coarse 1).isClosedEmbedding_subtypeVal
      have himg : (Subtype.val : B₁ → StrongDual 𝕜 X) ''
          (Subtype.val ⁻¹' (H : Set (StrongDual 𝕜 X))) = (H : Set (StrongDual 𝕜 X)) ∩ B₁ := by
        rw [Subtype.image_preimage_coe]; exact Set.inter_comm _ _
      exact himg ▸ hce.isClosedMap _ hHB₁_sub
    have hHB₁_cl_ws : @IsClosed (StrongDual 𝕜 X)
        (WeakBilin.instTopologicalSpace B : TopologicalSpace (StrongDual 𝕜 X))
        ((H : Set (StrongDual 𝕜 X)) ∩ B₁) :=
      (B.isCompatibleTopology_mackeyTopology.isClosed_iff_of_convex hcompat_ws
        ((H.restrictScalars ℝ).convex.inter (convex_closedBall 0 1))).mp hHB₁_cl_m
    let G : Submodule 𝕜 (WeakDual 𝕜 X) := H.map
      ({ toFun := StrongDual.toWeakDual, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : StrongDual 𝕜 X →ₗ[𝕜] WeakDual 𝕜 X)
    have hG_eq : (G : Set (WeakDual 𝕜 X)) ∩
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 =
        WeakDual.toStrongDual ⁻¹' ((H : Set (StrongDual 𝕜 X)) ∩ B₁) := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_map, G, B₁]
      exact ⟨by rintro ⟨⟨φ, hφ, rfl⟩, hψ⟩; exact ⟨hφ, hψ⟩,
        by rintro ⟨hψH, hψB⟩; exact ⟨⟨WeakDual.toStrongDual ψ, hψH, rfl⟩, hψB⟩⟩
    have hG_cl : IsClosed ((G : Set (WeakDual 𝕜 X)) ∩
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
      rw [hG_eq]
      exact hHB₁_cl_ws.preimage
        (continuous_id : @Continuous (WeakDual 𝕜 X) (StrongDual 𝕜 X) _
          (WeakBilin.instTopologicalSpace B) WeakDual.toStrongDual)
    have hker_cl : @IsClosed (StrongDual 𝕜 X) (WeakBilin.instTopologicalSpace B)
        (LinearMap.ker Φ : Set (StrongDual 𝕜 X)) := by
      have h1 : @IsClosed (StrongDual 𝕜 X) (WeakBilin.instTopologicalSpace B)
          (StrongDual.toWeakDual ⁻¹' (G : Set (WeakDual 𝕜 X))) :=
        @IsClosed.preimage (StrongDual 𝕜 X) (WeakDual 𝕜 X) (WeakBilin.instTopologicalSpace B) _
          StrongDual.toWeakDual
          (@continuous_id (StrongDual 𝕜 X) (WeakBilin.instTopologicalSpace B) :
            @Continuous (StrongDual 𝕜 X) (WeakDual 𝕜 X)
              (WeakBilin.instTopologicalSpace B) _ StrongDual.toWeakDual)
          (G : Set (WeakDual 𝕜 X))
          ((Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one G).mpr hG_cl)
      have heq : (LinearMap.ker Φ : Set (StrongDual 𝕜 X)) =
          StrongDual.toWeakDual ⁻¹' (G : Set (WeakDual 𝕜 X)) := by
        ext φ
        simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, Submodule.mem_map, G, H]
        exact ⟨fun h ↦ ⟨φ, h, rfl⟩, fun ⟨ψ, hψ, hpeq⟩ ↦ by
          have hψφ : ψ = φ := ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hpeq x
          rwa [← hψφ]⟩
      exact heq ▸ h1
    exact (hcompat_ws.isClosed_ker_iff Φ).mp hker_cl
  · rintro ⟨x, hx⟩
    have hws_cont : @Continuous (StrongDual 𝕜 X) 𝕜
        (WeakBilin.instTopologicalSpace B : TopologicalSpace (StrongDual 𝕜 X)) _ Φ :=
      (show (Φ : StrongDual 𝕜 X → 𝕜) = fun φ ↦ B φ x from funext hx) ▸
        LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) x
    exact (@continuous_def (StrongDual 𝕜 X) 𝕜 (dualMackeySaks 𝕜 X).mixedTopology _ Φ).mpr
      fun U hU ↦ ((dualMackeySaks 𝕜 X).mixed_le_coarse.trans B.mackeyTopology_le_weakBilin) _
        (@Continuous.isOpen_preimage (StrongDual 𝕜 X) 𝕜 (WeakBilin.instTopologicalSpace B) _ Φ
          hws_cont U hU)

end DualMackeyCore

/-- A normed space `X` over `𝕜` is a **Schur space** if every weakly convergent sequence in `X`
converges in the norm topology. -/
class IsSchurSpace (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop where
  /-- Weak convergence of sequences implies norm convergence. -/
  tendsto_of_tendsto_toWeakSpace : ∀ (u : ℕ → X) (x : X),
    Tendsto (fun n ↦ toWeakSpace 𝕜 X (u n)) atTop (𝓝 (toWeakSpace 𝕜 X x)) →
      Tendsto u atTop (𝓝 x)

section SchurSaks

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem isSchurSpace_iff :
    IsSchurSpace 𝕜 X ↔ ∀ (u : ℕ → X) (x : X),
      Tendsto (fun n ↦ toWeakSpace 𝕜 X (u n)) atTop (𝓝 (toWeakSpace 𝕜 X x)) →
        Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.tendsto_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

/-- `ℓ¹(ℕ, 𝕜)` is a Schur space (Schur's theorem). -/
instance isSchurSpace_lp_one : IsSchurSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  ⟨fun _ _ hu ↦ lp.tendsto_of_tendsto_toWeakSpace_one hu⟩

/-- In a Schur space, every weakly compact subset is norm-compact (via Eberlein–Šmulian). -/
theorem isCompact_of_isCompact_toWeakSpace_of_isSchurSpace [IsSchurSpace 𝕜 X] {K : Set X}
    (hK : IsCompact (toWeakSpace 𝕜 X '' K)) : IsCompact K := by
  rw [isCompact_iff_isSeqCompact]; intro u hu
  obtain ⟨_, ⟨x, hxK, rfl⟩, σ, hσ, hlim⟩ :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hK)
      (fun n ↦ mem_image_of_mem (toWeakSpace 𝕜 X) (hu n))
  exact ⟨x, hxK, σ, hσ, IsSchurSpace.tendsto_of_tendsto_toWeakSpace (fun n ↦ u (σ n)) x hlim⟩

/-- If every `σ(X, X')`-compact disk in `X` is norm-compact, then the dual closed unit ball is
compact in `(dualMackeySaks 𝕜 X).coarseTopology`. -/
theorem isCompact_closedBall_dualMackeySaks_of_isCompact_weak_imp_norm
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (h : ∀ K : Set X, (topDualPairing 𝕜 X).IsMackeyDisk K → IsCompact K) :
    @IsCompact (StrongDual 𝕜 X) (dualMackeySaks 𝕜 X).coarseTopology
      (Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
  let B := topDualPairing 𝕜 X
  have hcc_le_m : compactConvergenceTopology 𝕜 X ≤ B.mackeyTopology := by
    refine (@continuous_id_iff_le (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
      B.mackeyTopology).mp <|
      (withSeminorms_compactConvergence 𝕜 X).continuous_of_isBounded (MackeySpace.withSeminorms B)
        ((toWithLinTop 𝕜 B.mackeyTopology).toLinearMap.comp
          (toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm.toLinearMap) fun K ↦ ?_
    refine ⟨{⟨K.val, h K.val K.property⟩}, 1, fun φ ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap]
    change B.mackeySeminorm K.val K.property
      ((toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm φ) ≤
      compactConvergenceSeminorm 𝕜 K.val (h K.val K.property)
        ((toWithLinTop 𝕜 (compactConvergenceTopology 𝕜 X)).symm φ)
    rw [B.mackeySeminorm_le_iff K.property]
    exact fun x hx ↦
      (compactConvergenceSeminorm_le_iff 𝕜 X (h K.val K.property) (apply_nonneg _ _)).mp
        le_rfl x hx
  have hB₁_cc : @IsCompact (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
      (Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
    rw [← mixedTopology_weakStarSaks_eq_compactConvergence 𝕜 X]
    have hind := (weakStarSaks 𝕜 X).induced_mixedTopology_eq_coarse_of_isBounded
      (Metric.isBounded_closedBall (x := (0 : StrongDual 𝕜 X)) (r := 1))
    have hc : @CompactSpace (Metric.closedBall (0 : StrongDual 𝕜 X) 1)
        (TopologicalSpace.induced Subtype.val (weakStarSaks 𝕜 X).coarseTopology) :=
      (@isCompact_iff_compactSpace (StrongDual 𝕜 X) (weakStarSaks 𝕜 X).coarseTopology _).mp
        (isCompact_closedBall_weakStarSaks 𝕜 X)
    rw [← hind] at hc
    exact (@isCompact_iff_compactSpace (StrongDual 𝕜 X) (weakStarSaks 𝕜 X).mixedTopology _).mpr hc
  have himg := @IsCompact.image (StrongDual 𝕜 X) (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
    B.mackeyTopology _ id hB₁_cc
    ((@continuous_id_iff_le (StrongDual 𝕜 X) (compactConvergenceTopology 𝕜 X)
      B.mackeyTopology).mpr hcc_le_m)
  rw [dualMackeySaks_coarseTopology]
  simpa only [Set.image_id] using himg

/-- For any Schur space `X`, the closed unit ball of `X'` is `μ^*`-compact. -/
theorem isCompact_closedBall_dualMackeySaks_of_isSchurSpace
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [IsSchurSpace 𝕜 X] :
    @IsCompact (StrongDual 𝕜 X) (dualMackeySaks 𝕜 X).coarseTopology
      (Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
  isCompact_closedBall_dualMackeySaks_of_isCompact_weak_imp_norm 𝕜 X
    fun _ hK ↦ isCompact_of_isCompact_toWeakSpace_of_isSchurSpace 𝕜 X hK.isCompact

/-- The dual closed unit ball of `ℓ¹(ℕ, 𝕜)` is `μ^*`-compact. -/
theorem isCompact_closedBall_dualMackeySaks_lp_one :
    @IsCompact (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
      (dualMackeySaks 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).coarseTopology
      (Metric.closedBall (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) 1) :=
  isCompact_closedBall_dualMackeySaks_of_isSchurSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)

/-- For `ℓ¹(ℕ, 𝕜)`, the submixed and mixed topologies of `dualMackeySaks` coincide. -/
theorem submixedTopology_eq_mixedTopology_dualMackeySaks_lp_one :
    (dualMackeySaks 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).submixedTopology =
      (dualMackeySaks 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).mixedTopology :=
  SaksSpace.submixedTopology_eq_mixedTopology_of_isCompact_closedBall _
    (isCompact_closedBall_dualMackeySaks_lp_one 𝕜)

end SchurSaks

private lemma krein_isCompact_toWeakSpace_closedConvexHull_real {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    IsCompact (toWeakSpace ℝ E '' closure (convexHull ℝ K)) := by
  classical
  have hK_bdd : Bornology.IsBounded K := by
    have hpre := hK.isBounded_toWeakSpace_preimage
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] at hpre
  obtain ⟨R₀, hR₀⟩ := hK_bdd.exists_norm_le
  let R : ℝ := max R₀ 0
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ (hR₀ x hx).trans (le_max_left R₀ 0)
  rw [← closedConvexHull_eq_closure_convexHull, toWeakSpace_closedConvexHull_eq (𝕜 := ℝ) (s := K),
    closedConvexHull_eq_closure_convexHull,
    show convexHull ℝ (toWeakSpace ℝ E '' K) = toWeakSpace ℝ E '' convexHull ℝ K from
      (LinearMap.image_convexHull (toWeakSpace ℝ E).toLinearMap K).symm,
    TauCeti.isCompact_closure_toWeakSpace_iff]
  intro u hu
  have hex (n : ℕ) : ∃ s : Finset E, ∃ w : E → ℝ,
      (↑s : Set E) ⊆ K ∧ (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = u n := by
    rcases (convexHull_eq (R := ℝ) K).subset (hu n) with ⟨ι, s, w, z, hw0, hw1, hz, hsum⟩
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hsum
    refine ⟨s.image z, fun y ↦ ∑ i ∈ s with z i = y, w i, fun y hy ↦ ?_,
      fun y _ ↦ Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1,
      by rw [← hw1, Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem z hi)], ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, his, rfl⟩; exact hz i his
    · rw [← hsum]
      calc ∑ y ∈ s.image z, (∑ i ∈ s with z i = y, w i) • y
          = ∑ y ∈ s.image z, ∑ i ∈ s with z i = y, w i • z i :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [Finset.sum_smul]
                exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = ∑ i ∈ s, w i • z i :=
              Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem z hi) _
  choose s w hsK hw0 hw1 hsum using hex
  let Y : Submodule ℝ E := (Submodule.span ℝ (⋃ n : ℕ, (s n : Set E))).topologicalClosure
  have hY_cl : IsClosed (Y : Set E) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace Y := hY_cl.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace Y :=
    (((Set.countable_iUnion fun n ↦ (s n).countable_toSet).isSeparable.span
      (R := ℝ)).closure).separableSpace
  let K₀ : Set E := K ∩ (Y : Set E)
  have hY_weak_cl : IsClosed (toWeakSpace ℝ E '' (Y : Set E)) := by
    rw [← hY_cl.closure_eq, Convex.toWeakSpace_closure ℝ Y.convex]
    exact isClosed_closure
  have hK₀_cpt : IsCompact (toWeakSpace ℝ E '' K₀) :=
    (Set.image_inter (toWeakSpace ℝ E).injective).symm ▸ hK.inter_right hY_weak_cl
  have hK₀_sep : TopologicalSpace.IsSeparable K₀ := by
    have _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
    have himg : (Subtype.val : Y → E) '' (Subtype.val ⁻¹' K₀ : Set Y) = K₀ := by
      ext x; simp [K₀]
    exact himg ▸ (TopologicalSpace.IsSeparable.of_subtype _).image continuous_subtypeVal
  let M : Type v := ↥(toWeakSpace ℝ E '' K₀)
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hK₀_cpt
  have _ : TopologicalSpace.MetrizableSpace M :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hK₀_sep hK₀_cpt
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace C(M, ℝ) := separableSpace_continuousMap_of_compactMetric
  have hsM (n : ℕ) (y : E) (hy : y ∈ s n) : toWeakSpace ℝ E y ∈ toWeakSpace ℝ E '' K₀ :=
    ⟨y, ⟨hsK n hy, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_iUnion.mpr ⟨n, hy⟩))⟩, rfl⟩
  let μ : ℕ → StrongDual ℝ C(M, ℝ) := fun n ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ∑ y ∈ (s n).attach, w n y.val * f ⟨toWeakSpace ℝ E y.val, hsM n y.val y.property⟩
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by simp [Finset.mul_sum, mul_left_comm] }
      1 fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
        calc |∑ y ∈ (s n).attach,
                w n y.val * f ⟨toWeakSpace ℝ E y.val, hsM n y.val y.property⟩|
            ≤ ∑ y ∈ (s n).attach,
                |w n y.val * f ⟨toWeakSpace ℝ E y.val, hsM n y.val y.property⟩| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y ∈ (s n).attach, w n y.val * ‖f‖ := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hw0 n y.val y.property)]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hw0 n y.val y.property)
          _ = ‖f‖ := by rw [← Finset.sum_mul, Finset.sum_attach (s n) (w n), hw1 n, one_mul]
  let W_C : Set (WeakDual ℝ C(M, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(M, ℝ)) 1
  have hWC_cpt : IsCompact W_C := WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(M, ℝ)) 1
  have _ : FirstCountableTopology W_C := firstCountable_weakDual_closedBall ℝ C(M, ℝ)
  have _ : CompactSpace W_C := isCompact_iff_compactSpace.mp hWC_cpt
  obtain ⟨⟨μ₀_w, _⟩, -, σ, hσ, hμ_sub⟩ := (isCompact_univ (X := W_C)).isSeqCompact
    (fun n ↦ mem_univ (⟨StrongDual.toWeakDual (μ n), by
      have hnorm : ‖μ n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      simpa [W_C, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hnorm⟩ : W_C))
  have hμ_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (μ (σ n))) atTop (𝓝 μ₀_w) :=
    (continuous_subtypeVal.tendsto _).comp hμ_sub
  let μ₀ : StrongDual ℝ C(M, ℝ) := WeakDual.toStrongDual μ₀_w
  let ν := MeasureTheory.signedRieszMarkovEquiv μ₀
  let ν_pos := ν.toSignedMeasure.toJordanDecomposition.posPart
  let ν_neg := ν.toSignedMeasure.toJordanDecomposition.negPart
  have hM_memY (z : M) : (toWeakSpace ℝ E).symm z.val ∈ Y := by
    rcases z.property with ⟨x, hx, hxz⟩
    exact (hxz ▸ (toWeakSpace ℝ E).symm_apply_apply x : (toWeakSpace ℝ E).symm z.val = x) ▸ hx.2
  have hM_norm (z : M) : ‖(toWeakSpace ℝ E).symm z.val‖ ≤ R := by
    rcases z.property with ⟨x, hx, hxz⟩
    exact (hxz ▸ (toWeakSpace ℝ E).symm_apply_apply x : (toWeakSpace ℝ E).symm z.val = x) ▸
      hKR x hx.1
  let liftCont (ψ : StrongDual ℝ Y) : C(M, ℝ) :=
    ⟨fun z ↦ ψ ⟨(toWeakSpace ℝ E).symm z.val, hM_memY z⟩, by
      obtain ⟨φ, hφ_eq, _⟩ := exists_extension_norm_eq Y ψ
      exact (show (fun z : M ↦ ψ ⟨(toWeakSpace ℝ E).symm z.val, hM_memY z⟩) =
        fun z : M ↦ φ ((toWeakSpace ℝ E).symm z.val) from funext fun z ↦ (hφ_eq _).symm) ▸
          (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ E).flip) φ).comp
            continuous_subtypeVal⟩
  let Φ : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ μ₀ (liftCont ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [show liftCont (ψ₁ + ψ₂) = liftCont ψ₁ + liftCont ψ₂ from rfl, map_add]
      map_smul' := fun c ψ ↦ by
        rw [show liftCont (c • ψ) = c • liftCont ψ from rfl, map_smul, smul_eq_mul]
        rfl }
  let G : Submodule ℝ (WeakDual ℝ Y) := LinearMap.ker (Φ.comp
    ({ toFun := WeakDual.toStrongDual, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : WeakDual ℝ Y →ₗ[ℝ] StrongDual ℝ Y))
  have hG_inter : IsClosed ((G : Set (WeakDual ℝ Y)) ∩
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1) := by
    let W_Y : Set (WeakDual ℝ Y) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) 1
    have hWY_cpt : IsCompact W_Y := WeakDual.isCompact_closedBall (0 : StrongDual ℝ Y) 1
    have _ : FirstCountableTopology W_Y := firstCountable_weakDual_closedBall ℝ Y
    have hseq_cl : IsSeqClosed (Subtype.val ⁻¹' (G : Set (WeakDual ℝ Y)) : Set W_Y) := by
      intro ψ_seq ψ_lim hmem hlim
      have hpt (z : M) : Tendsto (fun k ↦ liftCont (WeakDual.toStrongDual (ψ_seq k).val) z)
          atTop (𝓝 (liftCont (WeakDual.toStrongDual ψ_lim.val) z)) :=
        ((LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ Y))
          ⟨(toWeakSpace ℝ E).symm z.val, hM_memY z⟩).tendsto ψ_lim.val).comp
            ((continuous_subtypeVal.tendsto ψ_lim).comp hlim)
      have hdom (k : ℕ) (z : M) : ‖liftCont (WeakDual.toStrongDual (ψ_seq k).val) z‖ ≤ R := by
        have hk : ‖WeakDual.toStrongDual (ψ_seq k).val‖ ≤ 1 := by
          have h : WeakDual.toStrongDual (ψ_seq k).val ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 :=
            (ψ_seq k).property
          rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
        exact ((WeakDual.toStrongDual (ψ_seq k).val).le_opNorm _).trans
          ((mul_le_mul hk (hM_norm z) (norm_nonneg _) zero_le_one).trans_eq (one_mul R))
      have hInt (m : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasure m] :
          Tendsto (fun k ↦ ∫ z, liftCont (WeakDual.toStrongDual (ψ_seq k).val) z ∂m)
            atTop (𝓝 (∫ z, liftCont (WeakDual.toStrongDual ψ_lim.val) z ∂m)) :=
        MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ R)
          (fun k ↦
            (liftCont (WeakDual.toStrongDual (ψ_seq k).val)).continuous.aestronglyMeasurable)
          (MeasureTheory.integrable_const R) (fun k ↦ Eventually.of_forall (hdom k))
          (Eventually.of_forall hpt)
      have hΦ_lim : Tendsto (fun k ↦ Φ (WeakDual.toStrongDual (ψ_seq k).val))
          atTop (𝓝 (Φ (WeakDual.toStrongDual ψ_lim.val))) := by
        simp_rw [show ∀ ψ, Φ ψ = (∫ z, liftCont ψ z ∂ν_pos) - (∫ z, liftCont ψ z ∂ν_neg) from
          fun ψ ↦ MeasureTheory.signedRieszMarkovEquiv_apply_integral μ₀ (liftCont ψ)]
        exact (hInt ν_pos).sub (hInt ν_neg)
      have h0 : ∀ k, Φ (WeakDual.toStrongDual (ψ_seq k).val) = 0 := fun k ↦ hmem k
      exact tendsto_nhds_unique hΦ_lim (by simpa only [h0] using tendsto_const_nhds)
    have himg : (Subtype.val : W_Y → WeakDual ℝ Y) ''
        (Subtype.val ⁻¹' (G : Set (WeakDual ℝ Y))) = (G : Set (WeakDual ℝ Y)) ∩ W_Y := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_comm _ _
    exact himg ▸ hWY_cpt.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hseq_cl.isClosed
  let _ : IsScalarTower ℝ ℝ (StrongDual ℝ Y) :=
    ⟨fun r s x ↦ by rw [smul_eq_mul, mul_smul]⟩
  have hlcs_Y : @LocallyConvexSpace ℝ (StrongDual ℝ Y) _ _ _ _
      (WeakBilin.instTopologicalSpace (topDualPairing ℝ Y)) :=
    (WeakBilin.locallyConvexSpace (B := topDualPairing ℝ Y) :
      LocallyConvexSpace ℝ (WeakDual ℝ Y))
  have hcompat_Y : (topDualPairing ℝ Y).IsCompatibleTopology
      (WeakBilin.instTopologicalSpace (topDualPairing ℝ Y) : TopologicalSpace (StrongDual ℝ Y)) :=
    ((topDualPairing ℝ Y).isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin _).mpr
      ⟨WeakBilin.instIsTopologicalAddGroup _, WeakBilin.instContinuousSMul _, hlcs_Y,
        (topDualPairing ℝ Y).mackeyTopology_le_weakBilin, le_rfl⟩
  obtain ⟨y₀, hy₀⟩ := (hcompat_Y.isClosed_ker_iff Φ).mp
    ((Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one G).mpr hG_inter)
  refine ⟨y₀.val, σ, hσ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_⟩
  let ψ : StrongDual ℝ Y := φ.comp Y.subtypeL
  have hlim_f : Tendsto (fun n ↦ StrongDual.toWeakDual (μ (σ n)) (liftCont ψ)) atTop
      (𝓝 (μ₀_w (liftCont ψ))) :=
    ((LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ C(M, ℝ)))
      (liftCont ψ)).tendsto μ₀_w).comp hμ_lim
  have heq_n (n : ℕ) : StrongDual.toWeakDual (μ (σ n)) (liftCont ψ) = φ (u (σ n)) := by
    change ∑ y ∈ (s (σ n)).attach, w (σ n) y.val * φ y.val = φ (u (σ n))
    rw [← hsum (σ n), map_sum]; simp_rw [map_smul, smul_eq_mul]
    exact Finset.sum_attach (s (σ n)) (fun y ↦ w (σ n) y * φ y)
  simpa only [heq_n, show μ₀_w (liftCont ψ) = φ y₀.val from hy₀ ψ] using hlim_f

private lemma exists_isMackeyDisk_superset_of_isCompact_toWeakSpace
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {K : Set X}
    (hK : IsCompact (toWeakSpace 𝕜 X '' K)) :
    ∃ D : Set X, (topDualPairing 𝕜 X).IsMackeyDisk D ∧ K ⊆ D := by
  let K₁ : Set X := ⋃ c ∈ Metric.closedBall (0 : 𝕜) 1, c • insert (0 : X) K
  have hK₁_cpt : IsCompact (toWeakSpace 𝕜 X '' K₁) := by
    have himg : toWeakSpace 𝕜 X '' K₁ = (fun p : 𝕜 × WeakSpace 𝕜 X ↦ p.1 • p.2) ''
        (Metric.closedBall (0 : 𝕜) 1 ×ˢ (toWeakSpace 𝕜 X '' insert (0 : X) K)) := by
      ext z; simp only [mem_image, K₁, mem_iUnion, mem_smul_set, mem_prod, Prod.exists]
      exact ⟨fun ⟨_, ⟨c, hc, x, hx, rfl⟩, h⟩ ↦ ⟨c, toWeakSpace 𝕜 X x, ⟨hc, x, hx, rfl⟩,
        ((toWeakSpace 𝕜 X).map_smul c x).symm.trans h⟩,
        fun ⟨c, _, ⟨hc, x, hx, rfl⟩, h⟩ ↦ ⟨c • x, ⟨c, hc, x, hx, rfl⟩,
          ((toWeakSpace 𝕜 X).map_smul c x).trans h⟩⟩
    rw [himg, Set.image_insert_eq]
    exact ((isCompact_closedBall (0 : 𝕜) 1).prod (hK.insert _)).image continuous_smul
  have hK₁_bal : Balanced 𝕜 K₁ := by
    intro a ha; rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hy with ⟨c, hc, x, hx, rfl⟩
    refine mem_iUnion₂.mpr ⟨a * c, ?_, x, hx, by dsimp only; exact mul_smul a c x⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
    rw [norm_mul]; exact (mul_le_mul ha hc (norm_nonneg c) zero_le_one).trans_eq (one_mul 1)
  let toWReal : WeakSpace 𝕜 X → WeakSpace ℝ X := fun z ↦ toWeakSpace ℝ X ((toWeakSpace 𝕜 X).symm z)
  let fromWReal : WeakSpace ℝ X → WeakSpace 𝕜 X :=
    fun z ↦ toWeakSpace 𝕜 X ((toWeakSpace ℝ X).symm z)
  have htoWReal_cont : Continuous toWReal := WeakBilin.continuous_of_continuous_eval _ fun f ↦ by
    let f𝕜 : StrongDual 𝕜 X :=
      WeakDual.toStrongDual (WeakDual.extendRCLikeL (𝕜 := 𝕜) (StrongDual.toWeakDual f))
    have heq : (fun z : WeakSpace 𝕜 X ↦ (topDualPairing ℝ X).flip (toWReal z) f) =
        fun z ↦ RCLike.re (f𝕜 ((toWeakSpace 𝕜 X).symm z)) := by
      ext z
      exact (WeakDual.re_extendRCLikeL_apply_apply (StrongDual.toWeakDual f)
        ((toWeakSpace 𝕜 X).symm z)).symm
    exact heq ▸ RCLike.continuous_re.comp
      (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 X).flip) f𝕜)
  have hfromWReal_cont : Continuous fromWReal :=
    WeakBilin.continuous_of_continuous_eval _ fun g ↦ by
      let g_re : StrongDual ℝ X := RCLike.reCLM.comp (g.restrictScalars ℝ)
      let g_im : StrongDual ℝ X := RCLike.imCLM.comp (g.restrictScalars ℝ)
      have heq : (fun z : WeakSpace ℝ X ↦ (topDualPairing 𝕜 X).flip (fromWReal z) g) =
          fun z ↦ (g_re ((toWeakSpace ℝ X).symm z) : 𝕜) +
            (g_im ((toWeakSpace ℝ X).symm z) : 𝕜) * RCLike.I :=
        funext fun z ↦ (RCLike.re_add_im (g ((toWeakSpace ℝ X).symm z))).symm
      exact heq ▸ (RCLike.continuous_ofReal.comp
        (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ X).flip) g_re)).add
        ((RCLike.continuous_ofReal.comp
          (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ X).flip)
            g_im)).mul continuous_const)
  let D : Set X := closure (convexHull ℝ K₁)
  have hD_cpt_𝕜 : IsCompact (toWeakSpace 𝕜 X '' D) := by
    have h1 : IsCompact (toWeakSpace ℝ X '' K₁) :=
      (show toWeakSpace ℝ X '' K₁ = toWReal '' (toWeakSpace 𝕜 X '' K₁) by
        rw [Set.image_image]; rfl) ▸ hK₁_cpt.image htoWReal_cont
    exact (show toWeakSpace 𝕜 X '' D = fromWReal '' (toWeakSpace ℝ X '' D) by
      rw [Set.image_image]; rfl) ▸
        (krein_isCompact_toWeakSpace_closedConvexHull_real h1).image hfromWReal_cont
  have hconv_bal : Balanced 𝕜 (convexHull ℝ K₁) := fun c hc ↦ by
    let smulL : X →ₗ[ℝ] X :=
      { toFun := (c • ·), map_add' := smul_add c, map_smul' := fun r x ↦ smul_comm c r x }
    change smulL '' convexHull ℝ K₁ ⊆ convexHull ℝ K₁
    rw [LinearMap.image_convexHull]; exact convexHull_mono (hK₁_bal c hc)
  have h0K₁ : (0 : X) ∈ K₁ := mem_iUnion₂.mpr ⟨1, by simp, 0, mem_insert 0 K, one_smul 𝕜 0⟩
  have hK_sub_K₁ : K ⊆ K₁ := fun x hx ↦
    mem_iUnion₂.mpr ⟨1, by simp, x, mem_insert_of_mem 0 hx, one_smul 𝕜 x⟩
  refine ⟨D, (topDualPairing 𝕜 X).isMackeyDisk_iff.mpr
    ⟨subset_closure (subset_convexHull ℝ K₁ h0K₁), hconv_bal.closure,
      (convex_convexHull ℝ K₁).closure, hD_cpt_𝕜⟩,
    hK_sub_K₁.trans ((subset_convexHull ℝ K₁).trans subset_closure)⟩

/-- A normed space `X` over `𝕜` is **strongly weakly compactly generated (SWCG)** if there exists
a weakly compact subset `K ⊆ X` absorbing every weakly compact subset `L ⊆ X` up to arbitrarily
small norm balls. -/
class IsSWCGSpace (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] : Prop where
  /-- Existence of a strongly weakly compactly generating set `K`. -/
  exists_swcg_set : ∃ K : Set X, IsCompact (toWeakSpace 𝕜 X '' K) ∧
    ∀ L : Set X, IsCompact (toWeakSpace 𝕜 X '' L) → ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, L ⊆ (n : ℝ) • K + Metric.closedBall 0 ε

section SWCGSaks

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

theorem isSWCGSpace_iff :
    IsSWCGSpace 𝕜 X ↔ ∃ K : Set X, IsCompact (toWeakSpace 𝕜 X '' K) ∧
      ∀ L : Set X, IsCompact (toWeakSpace 𝕜 X '' L) → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, L ⊆ (n : ℝ) • K + Metric.closedBall 0 ε :=
  ⟨fun h ↦ h.exists_swcg_set, fun h ↦ ⟨h⟩⟩

/-- Every semi-reflexive normed space (in particular every reflexive Banach space) is SWCG,
generated by its closed unit ball. -/
theorem isSWCGSpace_of_isSemiReflexive [IsSemiReflexive 𝕜 X] : IsSWCGSpace 𝕜 X := by
  refine ⟨⟨Metric.closedBall (0 : X) 1, ?_, fun L hL ε hε ↦ ?_⟩⟩
  · have h1 := (isSemiReflexive_iff_weakCompact_bounded (𝕜 := 𝕜) (E := X)).mp inferInstance
      (Metric.closedBall (0 : X) 1)
      ((NormedSpace.isVonNBounded_iff 𝕜).mpr Metric.isBounded_closedBall)
    rwa [← Convex.toWeakSpace_closure 𝕜 (convex_closedBall (0 : X) 1),
      Metric.isClosed_closedBall.closure_eq] at h1
  · have hL_bdd : Bornology.IsBounded L := by
      have hpre := hL.isBounded_toWeakSpace_preimage
      rwa [Set.preimage_image_eq _ (toWeakSpace 𝕜 X).injective] at hpre
    obtain ⟨R, hR⟩ := hL_bdd.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
    have hn_pos : (0 : ℝ) < n :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right R 1)) hn.le
    refine ⟨n, fun x hx ↦
      ⟨x, ⟨(n : ℝ)⁻¹ • x, ?_, ?_⟩, 0, Metric.mem_closedBall_self hε.le, add_zero x⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn_pos), inv_mul_le_one₀ hn_pos]
      exact (hR x hx).trans ((le_max_left R 1).trans hn.le)
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]

/-- For every SWCG Banach space `X`, `(dualMackeySaks 𝕜 X).Mixed` is C-sequential. -/
theorem isCSequential_dualMackeySaks_mixed_of_isSWCGSpace [CompleteSpace X] [IsSWCGSpace 𝕜 X] :
    IsCSequential (dualMackeySaks 𝕜 X).Mixed := by
  let B := topDualPairing 𝕜 X
  refine (dualMackeySaks 𝕜 X).isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  obtain ⟨K, hK_cpt, hK_abs⟩ := (isSWCGSpace_iff 𝕜 X).mp inferInstance
  obtain ⟨D, hD_disk, hKD⟩ := exists_isMackeyDisk_superset_of_isCompact_toWeakSpace hK_cpt
  let B₁ : Set (StrongDual 𝕜 X) := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let U : ℕ → Set B₁ := fun m ↦ {φ : B₁ | B.mackeySeminorm D hD_disk φ.val < (m + 1 : ℝ)⁻¹}
  have hws : WithSeminorms (fun K' : {K' : Set X // B.IsMackeyDisk K'} ↦
      (B.mackeySeminorm K'.val K'.property).comp
        (toWithLinTop 𝕜 B.mackeyTopology).symm.toLinearMap) :=
    MackeySpace.withSeminorms B
  have hbasis : (@nhds B₁ (TopologicalSpace.induced Subtype.val
      (dualMackeySaks 𝕜 X).coarseTopology) ⟨0, Metric.mem_closedBall_self zero_le_one⟩).HasBasis
      (fun _ : ℕ ↦ True) U := by
    rw [dualMackeySaks_coarseTopology,
      @nhds_induced (StrongDual 𝕜 X) B₁ B.mackeyTopology Subtype.val
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩]
    refine Filter.hasBasis_iff.mpr fun V ↦ ⟨fun hV ↦ ?_, fun ⟨m, _, hmV⟩ ↦ ?_⟩
    · obtain ⟨W, hW_nhds, hWV⟩ := Filter.mem_comap.mp hV
      obtain ⟨s, ε, hε_pos, hsW⟩ := (hws.mem_nhds_iff 0 W).mp hW_nhds
      obtain ⟨L, hL_disk, hL_sub⟩ := B.exists_isMackeyDisk_superset_finset s
      obtain ⟨n, hn⟩ := hK_abs L hL_disk.isCompact (ε / 2) (half_pos hε_pos)
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (n + 1 : ℝ) / ε)
      refine ⟨m, trivial, fun φ hφU ↦ hWV (hsW ?_)⟩
      change toWithLinTop 𝕜 B.mackeyTopology φ.val ∈ _
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hε_pos fun K' hK's ↦ ?_
      change B.mackeySeminorm K'.val K'.property φ.val < ε
      have hφ_norm : ‖φ.val‖ ≤ 1 := by
        have h := φ.property; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hL_le : B.mackeySeminorm L hL_disk φ.val ≤ (n : ℝ) * B.mackeySeminorm D hD_disk φ.val +
          ε / 2 := by
        rw [B.mackeySeminorm_le_iff hL_disk]; intro x hxL
        rcases hn hxL with ⟨_, ⟨y, hyK, rfl⟩, z, hz_ball, rfl⟩
        have hz_norm : ‖z‖ ≤ ε / 2 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz_ball
        have hny : ‖φ.val ((n : ℝ) • y)‖ ≤ (n : ℝ) * B.mackeySeminorm D hD_disk φ.val := by
          rw [show (n : ℝ) • y = ((n : ℝ) : 𝕜) • y by
            rw [← algebraMap_smul 𝕜 (n : ℝ) y, RCLike.algebraMap_eq_ofReal],
            map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_left
            (B.norm_apply_le_mackeySeminorm hD_disk φ.val (hKD hyK)) (Nat.cast_nonneg n)
        have hz_le : ‖φ.val z‖ ≤ ε / 2 := (φ.val.le_opNorm z).trans
          ((mul_le_mul hφ_norm hz_norm (norm_nonneg z) zero_le_one).trans_eq (one_mul _))
        exact (map_add φ.val _ _ ▸ norm_add_le _ _).trans (add_le_add hny hz_le)
      have hK'_le :
          B.mackeySeminorm K'.val K'.property φ.val ≤ B.mackeySeminorm L hL_disk φ.val :=
        (B.mackeySeminorm_le_iff K'.property).mpr fun x hx ↦
          B.norm_apply_le_mackeySeminorm hL_disk φ.val (hL_sub K' hK's hx)
      have hinv : (m + 1 : ℝ)⁻¹ < ε / (2 * (n + 1 : ℝ)) := by
        rw [inv_lt_comm₀ (by positivity) (by positivity), inv_div]; linarith
      have hterm : (n : ℝ) * B.mackeySeminorm D hD_disk φ.val < ε / 2 :=
        calc (n : ℝ) * B.mackeySeminorm D hD_disk φ.val
            ≤ (n + 1 : ℝ) * B.mackeySeminorm D hD_disk φ.val :=
              mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
          _ < (n + 1 : ℝ) * (m + 1 : ℝ)⁻¹ := mul_lt_mul_of_pos_left hφU (by positivity)
          _ < (n + 1 : ℝ) * (ε / (2 * (n + 1 : ℝ))) := mul_lt_mul_of_pos_left hinv (by positivity)
          _ = ε / 2 := by field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]
      linarith
    · exact Filter.mem_comap.mpr ⟨{φ | B.mackeySeminorm D hD_disk φ < (m + 1 : ℝ)⁻¹},
        (hws.mem_nhds_iff 0 _).mpr ⟨{⟨D, hD_disk⟩}, (m + 1 : ℝ)⁻¹, by positivity, fun φ hφ ↦ by
          rw [Seminorm.mem_ball_zero, Finset.sup_singleton] at hφ; exact hφ⟩, hmV⟩
  exact hbasis.isCountablyGenerated

end SWCGSaks

end DualMackeySaks

end LocallyConvex
