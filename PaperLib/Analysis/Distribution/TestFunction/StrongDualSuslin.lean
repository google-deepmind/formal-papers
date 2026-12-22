/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.TestFunction.Nuclear
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Strong-Dual Completeness, LF Boundedness Regularity, and Suslin Structure

This module establishes completeness of operator and strong-dual spaces over bornological domains,
Suslin regularity for strong duals of separable Schwartz Fréchet spaces, strict LF boundedness
regularity and Montel compactness for `𝓓(Ω, ℝ)` together with Suslinness of `StrongDual ℝ 𝓓(Ω, ℝ)`,
and canonical continuous distributional embeddings of `𝓢(E, ℝ)` and `𝓓(⊤, ℝ)` into strong duals.

## Main declarations

- `ContinuousLinearMap.completeSpace_of_bornologicalSpace`,
  `StrongDual.completeSpace_of_bornologicalSpace`, `TestFunction.strongDual_completeSpace`:
  completeness of `E →L[𝕜] F` and `StrongDual 𝕜 E` for bornological domains `E` and complete
  polynormable codomains `F`.
- `StrongDual.isSuslinSpace_of_isFrechet_isSchwartz_separable`,
  `SchwartzMap.strongDual_isSuslinSpace`, `ContDiffMapSupportedIn.strongDual_isSuslinSpace`:
  Suslinness of the strong dual of every separable real Schwartz Fréchet space, specialized to
  `StrongDual ℝ 𝓢(E, ℝ)` and `StrongDual ℝ 𝓓_{K}(E, ℝ)`.
- `TestFunction.isVonNBounded_iff_exists_subset_ofSupportedIn`,
  `TestFunction.isCompact_of_isClosed_isVonNBounded`, `TestFunction.strongDual_isSuslinSpace`:
  regularity of von Neumann bounded sets in `𝓓^{n}(Ω, F)`, Montel compactness of closed bounded
  sets in `𝓓(Ω, ℝ)`, and Suslinness of `StrongDual ℝ 𝓓(Ω, ℝ)`.
- `SchwartzMap.toStrongDualCLM`, `SchwartzMap.toStrongDualCLM_injective`,
  `SchwartzMap.toTestFunctionDualCLM`, `SchwartzMap.toTestFunctionDualCLM_injective`,
  `TestFunction.toStrongDualCLM`, `TestFunction.toStrongDualCLM_injective`:
  canonical continuous `L²`-pairing embeddings into `StrongDual ℝ 𝓢(E, ℝ)` and
  `StrongDual ℝ 𝓓(⊤, ℝ)`.
- `TestFunction.strongDual_witness_euclideanSpace_fin_two`,
  `SchwartzMap.strongDual_witness_euclideanSpace_fin_two`,
  `TestFunction.exists_isClosed_not_isCompact_euclideanSpace_fin_two`:
  non-vacuity and hypothesis-sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Jobst Ziebell, *$\theta$-splitting Densities and Reflection Positivity*, arXiv:2308.01051
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Topology UniformSpace
open scoped ContDiffMapSupportedIn Distributions ENNReal InnerProductSpace NNReal Pointwise
  SchwartzMap TestFunction UniformConvergence Uniformity

/-! ### Completeness of `E →L[𝕜] F` and `StrongDual` for bornological domains -/

section BornologicalCompleteness

private theorem continuousLinearMap_completeSpace_of_t2
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [CompleteSpace F] [T2Space F] :
    CompleteSpace (E →L[𝕜] F) := by
  let 𝔖 : Set (Set E) := {s | IsVonNBounded 𝕜 s}
  have hcov : ⋃₀ 𝔖 = Set.univ := Bornology.sUnion_isVonNBounded_eq_univ
  have hemb : IsUniformEmbedding (fun f : E →L[𝕜] F ↦ UniformOnFun.ofFun 𝔖 (f : E → F)) :=
    ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
  rw [completeSpace_iff_isComplete_range hemb.isUniformInducing]
  refine IsClosed.isComplete ?_
  rw [isClosed_iff_forall_filter]
  intro g l hl hle hgl
  have htend : ∀ s ∈ 𝔖, TendstoUniformlyOn (fun h : E →ᵤ[𝔖] F ↦ UniformOnFun.toFun 𝔖 h)
      (UniformOnFun.toFun 𝔖 g) l s :=
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn (p := l) (F := id) (f := g)).mp hgl
  have hpt : ∀ x : E, Tendsto (fun h : E →ᵤ[𝔖] F ↦ UniformOnFun.toFun 𝔖 h x) l
      (𝓝 (UniformOnFun.toFun 𝔖 g x)) := fun x ↦
    (UniformOnFun.uniformContinuous_eval hcov x).continuous.tendsto g |>.comp hgl
  have hmem : ∀ᶠ h in l, ∃ f : E →L[𝕜] F, UniformOnFun.ofFun 𝔖 (f : E → F) = h :=
    le_principal_iff.mp hle
  have hadd : ∀ x y : E, UniformOnFun.toFun 𝔖 g (x + y) =
      UniformOnFun.toFun 𝔖 g x + UniformOnFun.toFun 𝔖 g y := fun x y ↦ by
    have h1 := hpt (x + y)
    have h2 : Tendsto (fun h : E →ᵤ[𝔖] F ↦ UniformOnFun.toFun 𝔖 h (x + y)) l
        (𝓝 (UniformOnFun.toFun 𝔖 g x + UniformOnFun.toFun 𝔖 g y)) := by
      refine ((hpt x).add (hpt y)).congr' ?_
      filter_upwards [hmem] with h hf
      rcases hf with ⟨f, rfl⟩
      exact (map_add f x y).symm
    exact tendsto_nhds_unique h1 h2
  have hsmul : ∀ (c : 𝕜) (x : E), UniformOnFun.toFun 𝔖 g (c • x) =
      c • UniformOnFun.toFun 𝔖 g x := fun c x ↦ by
    have h1 := hpt (c • x)
    have h2 : Tendsto (fun h : E →ᵤ[𝔖] F ↦ UniformOnFun.toFun 𝔖 h (c • x)) l
        (𝓝 (c • UniformOnFun.toFun 𝔖 g x)) := by
      refine ((hpt x).const_smul c).congr' ?_
      filter_upwards [hmem] with h hf
      rcases hf with ⟨f, rfl⟩
      exact (map_smul f c x).symm
    exact tendsto_nhds_unique h1 h2
  let gLM : E →ₗ[𝕜] F :=
    { toFun := UniformOnFun.toFun 𝔖 g
      map_add' := hadd
      map_smul' := hsmul }
  have hg_cont : Continuous gLM := by
    refine BornologicalSpace.continuous_of_isVonNBounded_image gLM fun s hs ↦ ?_
    rw [(PolynormableSpace.withSeminorms 𝕜 F).isVonNBounded_iff_seminorm_bddAbove]
    rintro ⟨q, hq⟩
    have hq_unif : {p : F × F | p.2 - p.1 ∈ q.ball 0 1} ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero F]
      exact Filter.preimage_mem_comap (Seminorm.ball_mem_nhds hq one_pos)
    have hev : ∀ᶠ h in l, ∀ x ∈ s, UniformOnFun.toFun 𝔖 h x - gLM x ∈ q.ball 0 1 :=
      htend s hs _ hq_unif
    obtain ⟨h, ⟨f, rfl⟩, hh⟩ := (hmem.and hev).exists
    obtain ⟨M, hM⟩ := (PolynormableSpace.withSeminorms 𝕜 F).isVonNBounded_iff_seminorm_bddAbove.mp
      (hs.image f) ⟨q, hq⟩
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hfx : q (f x) ≤ M := hM ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    have hdiff : q (f x - gLM x) < 1 := by
      simpa [Seminorm.mem_ball_zero] using hh x hx
    calc
      q (gLM x) = q (f x - (f x - gLM x)) := by rw [sub_sub_cancel]
      _ ≤ q (f x) + q (f x - gLM x) := map_sub_le_add q _ _
      _ ≤ M + 1 := add_le_add hfx hdiff.le
  exact ⟨⟨gLM, hg_cont⟩, rfl⟩

namespace ContinuousLinearMap

/-- If `E` is a bornological topological vector space over a nontrivially normed field `𝕜` and `F`
is a complete polynormable uniform vector space over `𝕜`, then `E →L[𝕜] F` equipped with the
topology of bounded convergence is complete. -/
theorem completeSpace_of_bornologicalSpace {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [CompleteSpace F] :
    CompleteSpace (E →L[𝕜] F) := by
  let Q := SeparationQuotient F
  have hQ_poly : PolynormableSpace 𝕜 Q := by
    have hout : IsInducing (SeparationQuotient.outCLM 𝕜 F) :=
      (SeparationQuotient.isEmbedding_outCLM 𝕜 F).isInducing
    exact hout.polynormableSpace (f := (SeparationQuotient.outCLM 𝕜 F).toLinearMap)
  have _ : CompleteSpace (E →L[𝕜] Q) := continuousLinearMap_completeSpace_of_t2
  rw [(ContinuousLinearMap.isUniformInducing_postcomp (E := E) (SeparationQuotient.mkCLM 𝕜 F)
    SeparationQuotient.isUniformInducing_mk).completeSpace_congr]
  · infer_instance
  · exact SeparationQuotient.postcomp_mkCLM_surjective F (RingHom.id 𝕜) E

end ContinuousLinearMap

namespace StrongDual

/-- The strong dual `StrongDual 𝕜 E` of any bornological topological vector space `E` over a
complete nontrivially normed field `𝕜` is complete. -/
theorem completeSpace_of_bornologicalSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E] :
    CompleteSpace (StrongDual 𝕜 E) :=
  ContinuousLinearMap.completeSpace_of_bornologicalSpace

end StrongDual

namespace TestFunction

/-- The strong dual `StrongDual ℝ 𝓓^{n}(Ω, F)` of every test-function space `𝓓^{n}(Ω, F)` is
complete. -/
scoped instance strongDual_completeSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞} :
    CompleteSpace (StrongDual ℝ 𝓓^{n}(Ω, F)) :=
  StrongDual.completeSpace_of_bornologicalSpace

end TestFunction

end BornologicalCompleteness

/-! ### Suslinness of strong duals of separable Schwartz Fréchet spaces -/

section StrongDualSuslinFrechet

namespace StrongDual

/-- The strong dual `StrongDual ℝ E` of any separable real Schwartz Fréchet space `E` is a Suslin
space. -/
theorem isSuslinSpace_of_isFrechet_isSchwartz_separable {E : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [hF : IsFrechetSpace ℝ E] [IsSchwartzSpace ℝ E] [SeparableSpace E] :
    IsSuslinSpace (StrongDual ℝ E) := by
  have _ : FirstCountableTopology E := hF.firstCountableTopology
  have _ : T2Space E := hF.t2Space
  have _ : CompleteSpace E := hF.completeSpace
  have _ : BornologicalSpace ℝ E := inferInstance
  have _ : CompleteSpace (StrongDual ℝ E) := StrongDual.completeSpace_of_bornologicalSpace
  obtain ⟨p, hp_mono, hp_with⟩ := hF.exists_monotone_nat
  let B : ℕ → Set (StrongDual ℝ E) :=
    fun k ↦ {φ : StrongDual ℝ E | ∀ x : E, |φ x| ≤ ((k : ℝ) + 1) * p k x}
  have hB_closed : ∀ k : ℕ, IsClosed (B k) := fun k ↦ by
    have heq : B k = ⋂ x : E, {φ : StrongDual ℝ E | |φ x| ≤ ((k : ℝ) + 1) * p k x} := by
      ext φ
      simp [B]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_le (continuous_eval_const x).abs continuous_const
  have hB_cov : (⋃ k : ℕ, B k) = Set.univ := by
    ext φ
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨s, C, hC_ne, hφC⟩ := Seminorm.bound_of_continuous hp_with
      ((normSeminorm ℝ ℝ).comp φ.toLinearMap) (continuous_norm.comp φ.continuous)
    let N : ℕ := s.sup id
    let k : ℕ := max N ⌈(C : ℝ)⌉₊
    refine Set.mem_iUnion.mpr ⟨k, fun x ↦ ?_⟩
    have hsup_le : (s.sup p) x ≤ p k x :=
      Finset.sup_le (fun i hi ↦ hp_mono ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))) x
    have hC_le : (C : ℝ) ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil (C : ℝ)).trans (by
        have hle : ⌈(C : ℝ)⌉₊ ≤ k + 1 := (le_max_right _ _).trans k.le_succ
        exact_mod_cast hle)
    have hpx : |φ x| ≤ (C : ℝ) * (s.sup p) x := by
      have hx : ((normSeminorm ℝ ℝ).comp φ.toLinearMap) x ≤ (C • s.sup p) x := hφC x
      simpa [Real.norm_eq_abs, NNReal.smul_def] using hx
    exact hpx.trans <| (mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg).trans <|
      mul_le_mul_of_nonneg_right hC_le (apply_nonneg (p k) x)
  let 𝔖B : Set (Set E) := {s | IsVonNBounded ℝ s}
  let 𝔖K : Set (Set E) := {K | IsCompact K}
  have huc_BK : UniformContinuous
      (UniformOnFun.ofFun 𝔖K ∘ UniformOnFun.toFun 𝔖B : (E →ᵤ[𝔖B] ℝ) → (E →ᵤ[𝔖K] ℝ)) :=
    UniformOnFun.uniformContinuous_ofFun_toFun (α := E) (β := ℝ) 𝔖K 𝔖B fun K hK ↦
      ⟨{K}, Set.singleton_subset_iff.mpr (hK.isVonNBounded ℝ), Set.finite_singleton K, by simp⟩
  have huc_KB : UniformContinuous
      (UniformOnFun.ofFun 𝔖B ∘ UniformOnFun.toFun 𝔖K : (E →ᵤ[𝔖K] ℝ) → (E →ᵤ[𝔖B] ℝ)) :=
    UniformOnFun.uniformContinuous_ofFun_toFun (α := E) (β := ℝ) 𝔖B 𝔖K fun s hs ↦
      ⟨{closure s}, Set.singleton_subset_iff.mpr
        (IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded isClosed_closure hs.closure),
        Set.finite_singleton _, by simpa using subset_closure⟩
  let eU : (E →ᵤ[𝔖B] ℝ) ≃ᵤ (E →ᵤ[𝔖K] ℝ) :=
    { toEquiv := (UniformOnFun.ofFun 𝔖B).symm.trans (UniformOnFun.ofFun 𝔖K)
      uniformContinuous_toFun := huc_BK
      uniformContinuous_invFun := huc_KB }
  have hcl_K : IsClosedEmbedding (fun φ : StrongDual ℝ E ↦ UniformOnFun.ofFun 𝔖K (φ : E → ℝ)) := by
    have hemb_K : IsUniformEmbedding (fun φ : StrongDual ℝ E ↦ UniformOnFun.ofFun 𝔖K (φ : E → ℝ)) :=
      eU.isUniformEmbedding.comp ContinuousLinearMap.isUniformEmbedding_toUniformOnFun
    have hT2_K : T2Space (E →ᵤ[𝔖K] ℝ) :=
      UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_sUnion.mpr ⟨{x}, isCompact_singleton, Set.mem_singleton x⟩)
    refine ⟨hemb_K.isEmbedding, ?_⟩
    exact (hemb_K.isUniformInducing.isComplete_range).isClosed
  let seq : ℕ → E := TopologicalSpace.denseSeq E
  have hseq : DenseRange seq := TopologicalSpace.denseRange_denseSeq E
  let Ψ : StrongDual ℝ E → (ℕ → ℝ) := fun φ n ↦ φ (seq n)
  have hΨ_cont : Continuous Ψ := continuous_pi fun n ↦ continuous_eval_const (seq n)
  have hΨ_inj : Function.Injective Ψ := fun φ ψ hφψ ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hfun : (φ : E → ℝ) = (ψ : E → ℝ) :=
      φ.continuous.ext_on hseq ψ.continuous (Set.eqOn_range.mpr (funext fun n ↦ congrFun hφψ n))
    exact congrFun hfun x
  have hB_suslin : ∀ k : ℕ, IsSuslinSpace (B k) := fun k ↦ by
    have hBk_eqcont : Equicontinuous (fun (φ : B k) (x : E) ↦ (φ : StrongDual ℝ E) x) := by
      intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have hnhds : {x : E | p k (x - x₀) < ε / ((k : ℝ) + 1)} ∈ 𝓝 x₀ := by
        have hcont : Continuous fun x : E ↦ p k (x - x₀) :=
          (hp_with.continuous_seminorm k).comp (continuous_id.sub continuous_const)
        have h0 : p k (x₀ - x₀) = 0 := by rw [sub_self, map_zero]
        exact (hcont.tendsto' x₀ 0 h0) (Iio_mem_nhds (div_pos hε hk_pos))
      filter_upwards [hnhds] with x hx φ
      rw [Real.dist_eq, abs_sub_comm, ← map_sub]
      calc
        |φ.val (x - x₀)| ≤ ((k : ℝ) + 1) * p k (x - x₀) := φ.property (x - x₀)
        _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left hx hk_pos
        _ = ε := mul_div_cancel₀ ε hk_pos.ne'
    have hBk_compact : CompactSpace (B k) := by
      refine ArzelaAscoli.compactSpace_of_isClosedEmbedding (𝔖 := 𝔖K) (fun _ hK ↦ hK)
        (hcl_K.comp (hB_closed k).isClosedEmbedding_subtypeVal)
        (fun K _ ↦ hBk_eqcont.equicontinuousOn K)
        (fun _ _ x _ ↦ ⟨Set.Icc (-(((k : ℝ) + 1) * p k x)) (((k : ℝ) + 1) * p k x),
          isCompact_Icc, fun φ ↦ abs_le.mp (φ.property x)⟩)
    have hΨ_closed : IsClosedEmbedding (fun φ : B k ↦ Ψ φ) :=
      (hΨ_cont.comp continuous_subtypeVal).isClosedEmbedding (hΨ_inj.comp Subtype.val_injective)
    have _ : PolishSpace (B k) := hΨ_closed.polishSpace
    infer_instance
  exact IsSuslinSpace.of_countable_iUnion_eq_univ hB_suslin hB_cov

end StrongDual

namespace SchwartzMap

/-- The strong dual `StrongDual ℝ 𝓢(E, ℝ)` of the real Schwartz space on any finite-dimensional
real normed space `E` is a Suslin space. -/
instance strongDual_isSuslinSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsSuslinSpace (StrongDual ℝ 𝓢(E, ℝ)) := by
  have _ : IsFrechetSpace ℝ 𝓢(E, ℝ) := SchwartzMap.isFrechetSpace
  have _ : IsSchwartzSpace ℝ 𝓢(E, ℝ) := SchwartzMap.isSchwartzSpace_real E
  exact StrongDual.isSuslinSpace_of_isFrechet_isSchwartz_separable

end SchwartzMap

namespace ContDiffMapSupportedIn

/-- The strong dual `StrongDual ℝ 𝓓_{K}(E, ℝ)` of every fixed-compact smooth test-function space
on a finite-dimensional real normed space `E` is a Suslin space. -/
instance strongDual_isSuslinSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Compacts E} : IsSuslinSpace (StrongDual ℝ 𝓓_{K}(E, ℝ)) := by
  have _ : IsFrechetSpace ℝ 𝓓_{K}(E, ℝ) := ContDiffMapSupportedIn.isFrechetSpace
  have _ : IsSchwartzSpace ℝ 𝓓_{K}(E, ℝ) := ContDiffMapSupportedIn.isSchwartzSpace
  exact StrongDual.isSuslinSpace_of_isFrechet_isSchwartz_separable

end ContDiffMapSupportedIn

end StrongDualSuslinFrechet

/-! ### LF boundedness regularity, Montel compactness, and strong-dual Suslinness of `𝓓(Ω, ℝ)` -/

namespace TestFunction

section SupportBoundedness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_support_subset_openExhaustion_of_isVonNBounded {Ω : Opens E} {n : ℕ∞}
    {S : Set 𝓓^{n}(Ω, F)} (hS : IsVonNBounded ℝ S) :
    ∃ m : ℕ, ∀ φ ∈ S, tsupport (φ : E → F) ⊆ openExhaustion Ω m := by
  classical
  by_contra hnot
  push Not at hnot
  have hstep : ∀ m : ℕ, ∃ (m' : ℕ) (φ : 𝓓^{n}(Ω, F)) (x : E),
      m < m' ∧ φ ∈ S ∧ tsupport (φ : E → F) ⊆ openExhaustion Ω m' ∧
      x ∉ (openExhaustion Ω m : Set E) ∧ φ x ≠ 0 := by
    intro m
    obtain ⟨φ, hφS, hφ_not⟩ := hnot m
    obtain ⟨x, hx_tsupp, hx_not⟩ := Set.not_subset.mp hφ_not
    have hnot_eq : ¬ EqOn (φ : E → F) 0 (openExhaustion Ω m : Set E)ᶜ := fun hzero ↦
      hx_not (closure_minimal (Function.support_subset_iff'.mpr hzero)
        (openExhaustion Ω m).isCompact.isClosed hx_tsupp)
    obtain ⟨y, hy_compl, hy_ne⟩ : ∃ y ∉ (openExhaustion Ω m : Set E), φ y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot_eq fun z hz ↦ hall z hz
    obtain ⟨m₀, hm₀⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
      φ.tsupport_subset
    let m' : ℕ := max (m + 1) m₀
    exact ⟨m', φ, y, Nat.lt_of_lt_of_le m.lt_succ_self (le_max_left _ _), hφS,
      hm₀.trans (openExhaustion_mono Ω (le_max_right _ _)), hy_compl, hy_ne⟩
  choose nextM nextΦ nextX hnext_lt hnext_S hnext_supp hnext_not hnext_ne using hstep
  let seq : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nextM prev
  have hseq_lt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦ hnext_lt (seq k)
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt
  have hseq_ge : ∀ k : ℕ, k ≤ seq k := hseq_mono.id_le
  let φ : ℕ → 𝓓^{n}(Ω, F) := fun k ↦ nextΦ (seq k)
  let x : ℕ → E := fun k ↦ nextX (seq k)
  have hφS : ∀ k, φ k ∈ S := fun k ↦ hnext_S (seq k)
  have hx_not : ∀ k, x k ∉ (openExhaustion Ω (seq k) : Set E) := fun k ↦ hnext_not (seq k)
  have hφx_ne : ∀ k, φ k (x k) ≠ 0 := fun k ↦ hnext_ne (seq k)
  let w : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ‖φ k (x k)‖
  have hw_pos : ∀ k, 0 < w k := fun k ↦ div_pos (by positivity) (norm_pos_iff.mpr (hφx_ne k))
  have hzero_tail : ∀ (ψ : 𝓓^{n}(Ω, F)) {N k : ℕ},
      tsupport (ψ : E → F) ⊆ openExhaustion Ω N → N ≤ k → ψ (x k) = 0 := by
    intro ψ N k hψN hNk
    have hxN : x k ∉ (openExhaustion Ω N : Set E) := fun hmem ↦
      hx_not k (openExhaustion_mono Ω (hNk.trans (hseq_ge k)) hmem)
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxN (hψN hmem)
  have hsum : ∀ ψ : 𝓓^{n}(Ω, F), Summable fun k ↦ w k * ‖ψ (x k)‖ := fun ψ ↦ by
    obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω ψ.hasCompactSupport
      ψ.tsupport_subset
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    rw [hzero_tail ψ hN (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, mul_zero]
  let p : Seminorm ℝ 𝓓^{n}(Ω, F) :=
    { toFun := fun ψ ↦ ∑' k, w k * ‖ψ (x k)‖
      map_zero' := by simp
      add_le' := fun ψ₁ ψ₂ ↦ calc
        ∑' k, w k * ‖(ψ₁ + ψ₂) (x k)‖
          ≤ ∑' k, (w k * ‖ψ₁ (x k)‖ + w k * ‖ψ₂ (x k)‖) :=
            Summable.tsum_le_tsum (fun k ↦ by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (norm_add_le (ψ₁ (x k)) (ψ₂ (x k))) (hw_pos k).le)
              (hsum (ψ₁ + ψ₂)) ((hsum ψ₁).add (hsum ψ₂))
        _ = (∑' k, w k * ‖ψ₁ (x k)‖) + ∑' k, w k * ‖ψ₂ (x k)‖ :=
            Summable.tsum_add (hsum ψ₁) (hsum ψ₂)
      neg' := fun ψ ↦ by simp
      smul' := fun a ψ ↦ by
        simp_rw [smul_apply, norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm (w _) |a|,
          mul_assoc, tsum_mul_left] }
  have hp_cont : Continuous p := by
    have hL_cont : Continuous p.toLocalCompletion := by
      rw [TestFunction.continuous_iff_continuous_comp]
      intro C hC
      obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω C.isCompact hC
      let pC : 𝓓^{n}_{C}(E, F) → ℝ := fun f ↦ ∑ k ∈ Finset.range N, w k * ‖f (x k)‖
      have hpC_cont : Continuous pC := by
        dsimp only [pC]
        have hterm : ∀ k, Continuous fun f : 𝓓^{n}_{C}(E, F) ↦ w k * ‖f (x k)‖ := fun k ↦
          continuous_const.mul (continuous_eval_const (x k)).norm
        fun_prop
      have hpC_zero : pC 0 = 0 := by simp [pC]
      refine continuous_of_continuousAt_zero
        (p.toLocalCompletion.comp (ofSupportedInCLM ℝ hC).toLinearMap) ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hpC_cont.tendsto' 0 0 hpC_zero) (Iio_mem_nhds hε)] with f hf
      rw [dist_zero_right, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Seminorm.norm_toLocalCompletion]
      have hpeq : p (ofSupportedIn hC f) = pC f := by
        refine tsum_eq_sum fun k hk ↦ ?_
        have hsupp : tsupport ((ofSupportedIn hC f : 𝓓^{n}(Ω, F)) : E → F) ⊆
            openExhaustion Ω N := f.tsupport_subset.trans hN
        rw [hzero_tail _ hsupp (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, mul_zero]
      change p (ofSupportedIn hC f) < ε
      rw [hpeq]
      exact hf
    simpa only [Function.comp_def, Seminorm.norm_toLocalCompletion] using
      continuous_norm.comp hL_cont
  obtain ⟨M, hM⟩ := p.isBornivorous_of_continuous hp_cont S hS
  let k : ℕ := ⌈M⌉₊
  have hk_le : p (φ k) ≤ M := hM ⟨φ k, hφS k, rfl⟩
  have hge : (k : ℝ) + 1 ≤ p (φ k) := by
    have hterm_le : w k * ‖φ k (x k)‖ ≤ p (φ k) :=
      (hsum (φ k)).le_tsum k fun j _ ↦ mul_nonneg (hw_pos j).le (norm_nonneg _)
    have hw_mul : w k * ‖φ k (x k)‖ = (k : ℝ) + 1 :=
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hφx_ne k))
    linarith
  have hMk : M ≤ (k : ℝ) := Nat.le_ceil M
  linarith

end SupportBoundedness

section GlobalDerivSeminorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def globalDerivSeminorm (Ω : Opens E) (n : ℕ∞) (i : ℕ) :
    Seminorm ℝ 𝓓^{n}(Ω, F) :=
  let evalVal (ψ : 𝓓^{n}(Ω, F)) : ℝ :=
    if (i : ℕ∞) ≤ n then sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ i (ψ : E → F) x‖) else 0
  have hbdd : ∀ ψ : 𝓓^{n}(Ω, F), (i : ℕ∞) ≤ n →
      BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ i (ψ : E → F) x‖) := fun ψ hi ↦ by
    obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
      (ψ.contDiff.continuous_iteratedFDeriv (mod_cast hi)) (ψ.hasCompactSupport.iteratedFDeriv i)
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hnonneg : ∀ ψ : 𝓓^{n}(Ω, F), 0 ≤ evalVal ψ := fun ψ ↦ by
    dsimp only [evalVal]
    split_ifs with hi
    · exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
    · exact le_rfl
  { toFun := evalVal
    map_zero' := by
      dsimp only [evalVal]
      split_ifs with hi
      · have hrange : (Set.range fun x : E ↦
            ‖iteratedFDeriv ℝ i ((0 : 𝓓^{n}(Ω, F)) : E → F) x‖) = {0} := by
          ext r
          simp only [Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, rfl⟩; simp
          · rintro rfl; exact ⟨0, by simp⟩
        rw [hrange, csSup_singleton]
      · rfl
    add_le' := fun ψ₁ ψ₂ ↦ by
      dsimp only [evalVal]
      split_ifs with hi
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        dsimp only
        have h1 : ContDiff ℝ i (ψ₁ : E → F) := ψ₁.contDiff.of_le (mod_cast hi)
        have h2 : ContDiff ℝ i (ψ₂ : E → F) := ψ₂.contDiff.of_le (mod_cast hi)
        have hadd : iteratedFDeriv ℝ i ((ψ₁ + ψ₂ : 𝓓^{n}(Ω, F)) : E → F) x =
            iteratedFDeriv ℝ i (ψ₁ : E → F) x + iteratedFDeriv ℝ i (ψ₂ : E → F) x := by
          simpa using congrFun (iteratedFDeriv_add h1 h2) x
        rw [hadd]
        exact (norm_add_le _ _).trans
          (add_le_add (le_csSup (hbdd ψ₁ hi) ⟨x, rfl⟩) (le_csSup (hbdd ψ₂ hi) ⟨x, rfl⟩))
      · simp
    neg' := fun ψ ↦ by
      dsimp only [evalVal]
      split_ifs with hi
      · congr 1
        ext r
        simp [iteratedFDeriv_neg]
      · rfl
    smul' := fun a ψ ↦ by
      dsimp only [evalVal]
      split_ifs with hi
      · have hrange : (Set.range fun x : E ↦
            ‖iteratedFDeriv ℝ i ((a • ψ : 𝓓^{n}(Ω, F)) : E → F) x‖) =
            (|a| • (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ i (ψ : E → F) x‖)) := by
          ext r
          simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, exists_exists_eq_and]
          refine exists_congr fun x ↦ ?_
          have hsmul : iteratedFDeriv ℝ i ((a • ψ : 𝓓^{n}(Ω, F)) : E → F) x =
              a • iteratedFDeriv ℝ i (ψ : E → F) x := by
            have hc : ContDiffAt ℝ i (ψ : E → F) x := (ψ.contDiff.of_le (mod_cast hi)).contDiffAt
            simpa using iteratedFDeriv_const_smul_apply hc (a := a)
          rw [hsmul, norm_smul, Real.norm_eq_abs]
        rw [hrange, Real.norm_eq_abs, Real.sSup_smul_of_nonneg (abs_nonneg a), smul_eq_mul]
      · simp }

private theorem globalDerivSeminorm_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {C : Compacts E}
    (hC : (C : Set E) ⊆ Ω) (i : ℕ) (f : 𝓓^{n}_{C}(E, F)) :
    globalDerivSeminorm Ω n i (ofSupportedIn hC f) = N[ℝ]_{C, n, i} f := by
  change (if (i : ℕ∞) ≤ n then
      sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ i (f : E → F) x‖) else 0) =
    N[ℝ]_{C, n, i} f
  split_ifs with hi
  · rw [ContDiffMapSupportedIn.seminorm_apply, BoundedContinuousFunction.norm_eq_iSup_norm]
    simp only [ContDiffMapSupportedIn.structureMapCLM_apply, hi, ↓reduceIte]
    exact sSup_range
  · have hgt : n < (i : ℕ∞) := not_le.mp hi
    simp [ContDiffMapSupportedIn.seminorm_eq_bot_of_gt ℝ hgt]

private theorem continuous_globalDerivSeminorm (Ω : Opens E) (n : ℕ∞) (i : ℕ) :
    Continuous (globalDerivSeminorm (F := F) Ω n i) := by
  let P := globalDerivSeminorm (F := F) Ω n i
  have hL : Continuous P.toLocalCompletion := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro C hC
    refine continuous_of_continuousAt_zero
      (P.toLocalCompletion.comp (ofSupportedInCLM ℝ hC).toLinearMap) ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hcont : Continuous (N[ℝ; F]_{C, n, i}) :=
      (ContDiffMapSupportedIn.withSeminorms ℝ E F n C).continuous_seminorm i
    filter_upwards [(hcont.tendsto' 0 0 (map_zero _)) (Iio_mem_nhds hε)] with f hf
    rw [dist_zero_right, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Seminorm.norm_toLocalCompletion]
    change P (ofSupportedIn hC f) < ε
    rwa [globalDerivSeminorm_ofSupportedIn hC i f]
  simpa only [Function.comp_def, Seminorm.norm_toLocalCompletion] using continuous_norm.comp hL

end GlobalDerivSeminorm

section BoundednessRegularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Strict LF Boundedness Regularity for `𝓓^{n}(Ω, F)`**: a subset `S ⊆ 𝓓^{n}(Ω, F)` (with `E`
finite-dimensional) is von Neumann bounded if and only if there exists a stage `m : ℕ` and a von
Neumann bounded subset `B ⊆ 𝓓^{n}_{openExhaustion Ω m}(E, F)` whose image contains `S`. -/
theorem isVonNBounded_iff_exists_subset_ofSupportedIn {Ω : Opens E} {n : ℕ∞}
    {S : Set 𝓓^{n}(Ω, F)} :
    IsVonNBounded ℝ S ↔
      ∃ m : ℕ, ∃ B : Set 𝓓^{n}_{openExhaustion Ω m}(E, F),
        IsVonNBounded ℝ B ∧ S ⊆ ofSupportedIn (openExhaustion_subset_opens Ω m) '' B := by
  constructor
  · intro hS
    obtain ⟨m, hm⟩ := exists_support_subset_openExhaustion_of_isVonNBounded hS
    let B : Set 𝓓^{n}_{openExhaustion Ω m}(E, F) :=
      ofSupportedIn (openExhaustion_subset_opens Ω m) ⁻¹' S
    refine ⟨m, B, ?_, ?_⟩
    · rw [(ContDiffMapSupportedIn.withSeminorms ℝ E F n (openExhaustion Ω m)
        ).isVonNBounded_iff_seminorm_bddAbove]
      intro i
      obtain ⟨M, hM⟩ := (globalDerivSeminorm (F := F) Ω n i).isBornivorous_of_continuous
        (continuous_globalDerivSeminorm Ω n i) S hS
      refine ⟨M, ?_⟩
      rintro _ ⟨f, hfB, rfl⟩
      rw [← globalDerivSeminorm_ofSupportedIn (openExhaustion_subset_opens Ω m) i f]
      exact hM ⟨ofSupportedIn (openExhaustion_subset_opens Ω m) f, hfB, rfl⟩
    · intro φ hφS
      let f : 𝓓^{n}_{openExhaustion Ω m}(E, F) :=
        ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans (hm φ hφS))
      have hf_eq : ofSupportedIn (openExhaustion_subset_opens Ω m) f = φ := by
        ext x; rfl
      exact ⟨f, by simpa [B, hf_eq] using hφS, hf_eq⟩
  · rintro ⟨m, B, hB, hSB⟩
    exact (hB.image (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m))).subset hSB

end BoundednessRegularity

section MontelAndStrongDualSuslin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Montel Property of `𝓓(Ω, ℝ)`**: every closed von Neumann bounded subset of `𝓓(Ω, ℝ)` (for
finite-dimensional `E`) is compact. -/
theorem isCompact_of_isClosed_isVonNBounded {Ω : Opens E} {S : Set 𝓓(Ω, ℝ)}
    (hS_closed : IsClosed S) (hS_bdd : IsVonNBounded ℝ S) : IsCompact S := by
  obtain ⟨m, B, hB_bdd, hSB⟩ := isVonNBounded_iff_exists_subset_ofSupportedIn.mp hS_bdd
  let ι : 𝓓_{openExhaustion Ω m}(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
    ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m)
  let K : Set 𝓓_{openExhaustion Ω m}(E, ℝ) := ι ⁻¹' S
  have hK_closed : IsClosed K := hS_closed.preimage ι.continuous
  have hK_sub : K ⊆ B := by
    intro f hfK
    obtain ⟨g, hgB, hgf⟩ := hSB hfK
    have hfg : f = g := ContDiffMapSupportedIn.ext fun x ↦ by
      have hx := DFunLike.congr_fun hgf x
      exact hx.symm
    exact hfg ▸ hgB
  have hK_bdd : IsVonNBounded ℝ K := hB_bdd.subset hK_sub
  have hFr : IsFrechetSpace ℝ 𝓓_{openExhaustion Ω m}(E, ℝ) := ContDiffMapSupportedIn.isFrechetSpace
  have _ : CompleteSpace 𝓓_{openExhaustion Ω m}(E, ℝ) := hFr.completeSpace
  have _ : IsSchwartzSpace ℝ 𝓓_{openExhaustion Ω m}(E, ℝ) := ContDiffMapSupportedIn.isSchwartzSpace
  have hK_compact : IsCompact K :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hK_closed hK_bdd
  have himage : ι '' K = S := by
    refine Subset.antisymm (image_preimage_subset _ _) fun φ hφS ↦ ?_
    obtain ⟨f, _, rfl⟩ := hSB hφS
    exact ⟨f, hφS, rfl⟩
  rw [← himage]
  exact hK_compact.image ι.continuous

/-- The strong dual `StrongDual ℝ 𝓓(Ω, ℝ)` (the space of Schwartz distributions on `Ω` with the
strong topology) is a Suslin space for every open subset `Ω` of a finite-dimensional real normed
space `E`. -/
instance strongDual_isSuslinSpace {Ω : Opens E} : IsSuslinSpace (StrongDual ℝ 𝓓(Ω, ℝ)) := by
  let stage (m : ℕ) := StrongDual ℝ 𝓓_{openExhaustion Ω m}(E, ℝ)
  let Φ : StrongDual ℝ 𝓓(Ω, ℝ) →+ ∀ m : ℕ, stage m :=
    { toFun := fun T m ↦ T.comp (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m))
      map_zero' := by ext m f; simp
      map_add' := fun S T ↦ by ext m f; simp }
  have hΦ_cont : Continuous Φ := continuous_pi fun m ↦
    (ContinuousLinearMap.precomp ℝ
      (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m))).continuous
  have hΦ_inj : Function.Injective Φ := fun S T hST ↦ by
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    obtain ⟨m, hm⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
      φ.tsupport_subset
    let f : 𝓓_{openExhaustion Ω m}(E, ℝ) :=
      ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans hm)
    have hf_eq : ofSupportedIn (openExhaustion_subset_opens Ω m) f = φ := by ext x; rfl
    have hfm : S (ofSupportedIn (openExhaustion_subset_opens Ω m) f) =
        T (ofSupportedIn (openExhaustion_subset_opens Ω m) f) :=
      DFunLike.congr_fun (congrFun hST m) f
    rwa [hf_eq] at hfm
  have hΦ_nhds : (𝓝 (0 : ∀ m : ℕ, stage m)).comap Φ ≤ 𝓝 (0 : StrongDual ℝ 𝓓(Ω, ℝ)) := by
    intro U hU
    obtain ⟨⟨S, V⟩, ⟨hS_bdd, hV⟩, hSV⟩ := ContinuousLinearMap.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨m, B, hB_bdd, hSB⟩ := isVonNBounded_iff_exists_subset_ofSupportedIn.mp hS_bdd
    let Wm : Set (stage m) := {L : stage m | ∀ f ∈ B, L f ∈ V}
    have hWm : Wm ∈ 𝓝 (0 : stage m) :=
      ContinuousLinearMap.hasBasis_nhds_zero.mem_iff.mpr ⟨⟨B, V⟩, ⟨hB_bdd, hV⟩, subset_rfl⟩
    let W : Set (∀ k : ℕ, stage k) := (fun g : ∀ k : ℕ, stage k ↦ g m) ⁻¹' Wm
    have hW : W ∈ 𝓝 (0 : ∀ k : ℕ, stage k) :=
      (continuous_apply m).continuousAt (by simpa using hWm)
    rw [Filter.mem_comap]
    refine ⟨W, hW, fun T hT ↦ hSV fun φ hφS ↦ ?_⟩
    obtain ⟨f, hfB, rfl⟩ := hSB hφS
    exact hT f hfB
  have hΦ_ind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro T
    refine le_antisymm hΦ_cont.continuousAt.tendsto.le_comap ?_
    rw [← map_add_left_nhds_zero T, ← map_add_left_nhds_zero (Φ T)]
    intro U hU
    have hU0 : (T + ·) ⁻¹' U ∈ 𝓝 (0 : StrongDual ℝ 𝓓(Ω, ℝ)) := Filter.mem_map.mp hU
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp (hΦ_nhds hU0)
    rw [Filter.mem_comap]
    refine ⟨(-Φ T + ·) ⁻¹' W, ?_, fun S hS ↦ ?_⟩
    · rw [Filter.mem_map]
      convert hW using 1
      ext g
      simp
    · have hST : Φ (S - T) ∈ W := by
        simpa [sub_eq_add_neg, map_add, map_neg, add_comm] using hS
      have hmem : T + (S - T) ∈ U := hWU hST
      simpa [add_sub_cancel] using hmem
  have hΦ_uind : IsUniformInducing Φ := AddMonoidHom.isUniformInducing_of_isInducing hΦ_ind
  have hΦ_closed : IsClosedEmbedding Φ :=
    ⟨⟨hΦ_ind, hΦ_inj⟩, hΦ_uind.isComplete_range.isClosed⟩
  exact IsSuslinSpace.of_isClosedEmbedding hΦ_closed

end MontelAndStrongDualSuslin

end TestFunction

/-! ### Canonical distributional embeddings into strong duals -/

section CanonicalEmbeddings

namespace SchwartzMap

section GeneralMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_mul_schwartz (μ : Measure E) [μ.HasTemperateGrowth]
    (φ ψ : 𝓢(E, ℝ)) : Integrable (fun x ↦ ψ x * φ x) μ := by
  have h1 : MemLp (⇑ψ * ⇑φ) 1 μ := by
    have hmul := (ψ.memLp 2 (by simp) μ).mul (φ.memLp 2 (by simp) μ) (p := 2) (q := 2) (r := 1)
    simpa [one_div] using hmul
  exact memLp_one_iff_integrable.mp h1

private lemma inner_toLp_two_eq_integral (μ : Measure E) [μ.HasTemperateGrowth]
    (φ ψ : 𝓢(E, ℝ)) :
    ⟪SchwartzMap.toLpCLM ℝ ℝ 2 μ ψ, SchwartzMap.toLpCLM ℝ ℝ 2 μ φ⟫_ℝ =
      ∫ x, ψ x * φ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp (p := 2) (by simp) μ, φ.coeFn_toLp (p := 2) (by simp) μ]
    with x hψ hφ
  simp only [toLpCLM_apply, RCLike.inner_apply, conj_trivial, hψ, hφ, mul_comm]

/-- Canonical continuous `ℝ`-linear embedding `𝓢(E, ℝ) →L[ℝ] StrongDual ℝ 𝓢(E, ℝ)` defined by
`L²(μ)` pairing `φ ↦ (ψ ↦ ∫ x, ψ x * φ x ∂μ)` for any temperate-growth Borel measure `μ`
(defaulting to `volume` when `[MeasureSpace E]`). -/
def toStrongDualCLM (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] :
    𝓢(E, ℝ) →L[ℝ] StrongDual ℝ 𝓢(E, ℝ) :=
  let ι2 : 𝓢(E, ℝ) →L[ℝ] Lp ℝ 2 μ := SchwartzMap.toLpCLM ℝ ℝ 2 μ
  let pairingCLM (φ : 𝓢(E, ℝ)) : StrongDual ℝ 𝓢(E, ℝ) :=
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (ι2 φ)).comp ι2)
  let B : 𝓢(E, ℝ) →ₗ[ℝ] StrongDual ℝ 𝓢(E, ℝ) :=
    { toFun := pairingCLM
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp [pairingCLM]
      map_smul' := fun c φ ↦ by
        ext ψ
        simp [pairingCLM] }
  have hB_cont : Continuous (fun p : 𝓢(E, ℝ) × 𝓢(E, ℝ) ↦ B p.1 p.2) := by
    have heq : (fun p : 𝓢(E, ℝ) × 𝓢(E, ℝ) ↦ B p.1 p.2) =
        fun p ↦ ⟪ι2 p.1, ι2 p.2⟫_ℝ := by
      funext p
      simp [B, pairingCLM]
    rw [heq]
    exact continuous_inner.comp ((ι2.continuous.comp continuous_fst).prodMk
      (ι2.continuous.comp continuous_snd))
  { toLinearMap := B
    cont := ContinuousLinearMap.continuous_of_continuous_uncurry B hB_cont }

/-- Evaluation formula for `SchwartzMap.toStrongDualCLM`. -/
@[simp, grind =]
theorem toStrongDualCLM_apply (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth]
    (φ ψ : 𝓢(E, ℝ)) :
    toStrongDualCLM μ φ ψ = ∫ x, ψ x * φ x ∂μ := by
  have h1 : toStrongDualCLM μ φ ψ =
      ⟪SchwartzMap.toLpCLM ℝ ℝ 2 μ φ, SchwartzMap.toLpCLM ℝ ℝ 2 μ ψ⟫_ℝ := by
    simp [toStrongDualCLM]
  rw [h1, real_inner_comm]
  exact inner_toLp_two_eq_integral μ φ ψ

/-- `SchwartzMap.toStrongDualCLM μ` is injective whenever `μ` assigns positive measure to every
nonempty open set (`μ.IsOpenPosMeasure`). -/
theorem toStrongDualCLM_injective (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth]
    [μ.IsOpenPosMeasure] :
    Function.Injective (toStrongDualCLM μ) := by
  intro φ₁ φ₂ h
  suffices h0 : φ₁ - φ₂ = 0 from sub_eq_zero.mp h0
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, (φ₁ - φ₂) x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (SchwartzMap.ext hall)
  have hzero : ∫ x, (φ₁ - φ₂) x * (φ₁ - φ₂) x ∂μ = 0 := by
    have hsub : toStrongDualCLM μ (φ₁ - φ₂) (φ₁ - φ₂) = 0 := by
      rw [map_sub (toStrongDualCLM μ), h, sub_self, zero_apply]
    simpa only [toStrongDualCLM_apply] using hsub
  have hpos : 0 < ∫ x, (φ₁ - φ₂) x * (φ₁ - φ₂) x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero
      ((φ₁ - φ₂).continuous.mul (φ₁ - φ₂).continuous)
      (integrable_mul_schwartz μ (φ₁ - φ₂) (φ₁ - φ₂))
      (fun x ↦ mul_self_nonneg _)
      (mul_ne_zero hx₀ hx₀)
  exact hpos.ne' hzero

/-- Canonical continuous `ℝ`-linear map `𝓢(E, ℝ) →L[ℝ] StrongDual ℝ 𝓓(⊤, ℝ)` obtained by
restricting `SchwartzMap.toStrongDualCLM` along `TestFunction.toSchwartzRealCLM`. -/
def toTestFunctionDualCLM (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] :
    𝓢(E, ℝ) →L[ℝ] StrongDual ℝ 𝓓((⊤ : Opens E), ℝ) :=
  (ContinuousLinearMap.precomp ℝ (TestFunction.toSchwartzRealCLM (E := E))).comp
    (toStrongDualCLM μ)

/-- Evaluation formula for `SchwartzMap.toTestFunctionDualCLM`. -/
@[simp, grind =]
theorem toTestFunctionDualCLM_apply (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth]
    (φ : 𝓢(E, ℝ)) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    toTestFunctionDualCLM μ φ ψ = ∫ x, ψ x * φ x ∂μ := by
  change toStrongDualCLM μ φ (TestFunction.toSchwartzRealCLM ψ) = ∫ x, ψ x * φ x ∂μ
  rw [toStrongDualCLM_apply μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TestFunction.toSchwartzRealCLM_apply]

/-- `SchwartzMap.toTestFunctionDualCLM μ` is injective on finite-dimensional `E` whenever `μ` is
an open-positive temperate-growth measure. -/
theorem toTestFunctionDualCLM_injective [FiniteDimensional ℝ E]
    (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] :
    Function.Injective (toTestFunctionDualCLM μ) := by
  intro φ₁ φ₂ h
  suffices h0 : φ₁ - φ₂ = 0 from sub_eq_zero.mp h0
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, (φ₁ - φ₂) x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (SchwartzMap.ext hall)
  let f : 𝓢(E, ℝ) := φ₁ - φ₂
  have hf_ne : f x₀ ≠ 0 := hx₀
  have hsign : ∃ s : ℝ, s ≠ 0 ∧ 0 < s * f x₀ := by
    refine ⟨f x₀, hf_ne, mul_self_pos.mpr hf_ne⟩
  obtain ⟨s, hs_ne, hs_pos⟩ := hsign
  let U : Set E := {x : E | 0 < s * f x}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.mul f.continuous)
  have hx₀U : x₀ ∈ U := hs_pos
  obtain ⟨χ, hχ_supp, hχ_x₀⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := E) (Ω := ⊤) (n := ⊤) (hU_open.mem_nhds hx₀U) (Set.mem_univ x₀) (1 : ℝ)
  have hsupp_psi : HasCompactSupport (fun x ↦ s * (χ x * χ x)) :=
    (χ.hasCompactSupport.mul_right (f' := (χ : E → ℝ))).mul_left (f := fun _ ↦ s)
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ s * (χ x * χ x),
      contDiff_const.mul (χ.contDiff.mul χ.contDiff),
      hsupp_psi,
      subset_univ _⟩
  have hψ_nonneg : ∀ x : E, 0 ≤ ψ x * f x := fun x ↦ by
    by_cases hx : x ∈ U
    · have h1 : 0 ≤ χ x * χ x := mul_self_nonneg (χ x)
      have h2 : 0 ≤ s * f x := le_of_lt hx
      change 0 ≤ s * (χ x * χ x) * f x
      have heq : s * (χ x * χ x) * f x = (χ x * χ x) * (s * f x) := by ring
      rw [heq]
      exact mul_nonneg h1 h2
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem)
      change 0 ≤ s * (χ x * χ x) * f x
      simp [hχ0]
  have hψ_x₀ : ψ x₀ * f x₀ ≠ 0 := by
    change s * (χ x₀ * χ x₀) * f x₀ ≠ 0
    rw [hχ_x₀, mul_one, mul_one]
    exact mul_ne_zero hs_ne hf_ne
  have hzero : ∫ x, ψ x * f x ∂μ = 0 := by
    have hsub : toTestFunctionDualCLM μ (φ₁ - φ₂) ψ = 0 := by
      rw [map_sub (toTestFunctionDualCLM μ), h, sub_self, zero_apply]
    simpa only [toTestFunctionDualCLM_apply] using hsub
  have hint : Integrable (fun x ↦ ψ x * f x) μ := by
    have h := integrable_mul_schwartz μ f (TestFunction.toSchwartzRealCLM ψ)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TestFunction.toSchwartzRealCLM_apply]
  have hpos : 0 < ∫ x, ψ x * f x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (ψ.continuous.mul f.continuous) hint hψ_nonneg hψ_x₀
  exact hpos.ne' hzero

end GeneralMeasure

end SchwartzMap

namespace TestFunction

section GeneralMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical continuous `ℝ`-linear embedding `𝓓(⊤, ℝ) →L[ℝ] StrongDual ℝ 𝓓(⊤, ℝ)` defined by
`φ ↦ (ψ ↦ ∫ x, ψ x * φ x ∂μ)` for any temperate-growth Borel measure `μ` (defaulting to `volume`
when `[MeasureSpace E]`). -/
def toStrongDualCLM (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] :
    𝓓((⊤ : Opens E), ℝ) →L[ℝ] StrongDual ℝ 𝓓((⊤ : Opens E), ℝ) :=
  (SchwartzMap.toTestFunctionDualCLM μ).comp (TestFunction.toSchwartzRealCLM (E := E))

/-- Evaluation formula for `TestFunction.toStrongDualCLM`. -/
@[simp, grind =]
theorem toStrongDualCLM_apply (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth]
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    toStrongDualCLM μ φ ψ = ∫ x, ψ x * φ x ∂μ := by
  change SchwartzMap.toTestFunctionDualCLM μ (TestFunction.toSchwartzRealCLM φ) ψ =
    ∫ x, ψ x * φ x ∂μ
  rw [SchwartzMap.toTestFunctionDualCLM_apply μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TestFunction.toSchwartzRealCLM_apply]

/-- `TestFunction.toStrongDualCLM μ` is injective on finite-dimensional `E` whenever `μ` is an
open-positive temperate-growth measure. -/
theorem toStrongDualCLM_injective [FiniteDimensional ℝ E] (μ : Measure E := by volume_tac)
    [μ.HasTemperateGrowth] [μ.IsOpenPosMeasure] :
    Function.Injective (toStrongDualCLM μ) :=
  (SchwartzMap.toTestFunctionDualCLM_injective μ).comp TestFunction.toSchwartzRealCLM_injective

end GeneralMeasure

end TestFunction

end CanonicalEmbeddings

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private theorem exists_nonzero_testFunction_euclideanSpace_fin_two :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ), φ 0 = 1 ∧ φ ≠ 0 := by
  obtain ⟨φ, -, hφ0⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := EuclideanSpace ℝ (Fin 2)) (Ω := ⊤) (n := ⊤) (x := 0)
    (s := Set.univ) Filter.univ_mem (Set.mem_univ 0) (1 : ℝ)
  refine ⟨φ, hφ0, fun h ↦ ?_⟩
  have h0 := congrArg (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ↦ ψ 0) h
  simp [hφ0] at h0

namespace TestFunction

/-- Positive nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: `StrongDual ℝ 𝓓(⊤, ℝ)` is
nontrivial, complete, and Suslin, and the canonical distributional embedding
`TestFunction.toStrongDualCLM volume` is injective. -/
theorem strongDual_witness_euclideanSpace_fin_two :
    Nontrivial (StrongDual ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) ∧
      CompleteSpace (StrongDual ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) ∧
      IsSuslinSpace (StrongDual ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) ∧
      Function.Injective
        (TestFunction.toStrongDualCLM (E := EuclideanSpace ℝ (Fin 2)) volume) := by
  obtain ⟨φ, -, hφ_ne⟩ := exists_nonzero_testFunction_euclideanSpace_fin_two
  have hinj := TestFunction.toStrongDualCLM_injective (E := EuclideanSpace ℝ (Fin 2)) volume
  have hnt : Nontrivial (StrongDual ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :=
    ⟨⟨TestFunction.toStrongDualCLM volume φ, 0, fun h ↦ hφ_ne (hinj (by simpa using h))⟩⟩
  exact ⟨hnt, inferInstance, inferInstance, hinj⟩

/-- Sharpness witness for Montel compactness and boundedness regularity in `𝓓(⊤, ℝ)` on
`EuclideanSpace ℝ (Fin 2)`: the unbounded discrete ray `{ (n : ℝ) • φ₀ | n : ℕ }` is closed in
`𝓓(⊤, ℝ)`, fails to be von Neumann bounded, fails to be compact, and is not contained in the image
of any von Neumann bounded stage subset `B ⊆ 𝓓_{openExhaustion ⊤ m}`. -/
theorem exists_isClosed_not_isCompact_euclideanSpace_fin_two :
    ∃ S : Set 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
      IsClosed S ∧ ¬ IsVonNBounded ℝ S ∧ ¬ IsCompact S ∧
        ¬ ∃ (m : ℕ) (B : Set 𝓓_{openExhaustion (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) m}(
            EuclideanSpace ℝ (Fin 2), ℝ)),
          IsVonNBounded ℝ B ∧ S ⊆ ofSupportedIn (openExhaustion_subset_opens ⊤ m) '' B := by
  obtain ⟨φ₀, hφ₀_zero, -⟩ := exists_nonzero_testFunction_euclideanSpace_fin_two
  let S : Set 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    Set.range fun n : ℕ ↦ (n : ℝ) • φ₀
  let ev0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) →L[ℝ] ℝ :=
    { toFun := fun ψ ↦ ψ 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const 0 }
  have hS_closed : IsClosed S := by
    refine isClosed_iff_forall_filter.mpr fun ψ l hl hle hψ ↦ ?_
    have hmem : ∀ᶠ g in l, g ∈ S := le_principal_iff.mp hle
    have hev_tend : Tendsto (fun g ↦ ev0 g) l (𝓝 (ev0 ψ)) := (ev0.continuous.tendsto ψ).comp hψ
    have hnat_mem : ∀ᶠ g in l, ev0 g ∈ Set.range ((↑) : ℕ → ℝ) := by
      filter_upwards [hmem] with g hg
      rcases hg with ⟨n, rfl⟩
      exact ⟨n, by simp [ev0, hφ₀_zero]⟩
    have hnat_closed : IsClosed (Set.range ((↑) : ℕ → ℝ)) :=
      Nat.isClosedEmbedding_coe_real.isClosed_range
    have hψ0_mem : ev0 ψ ∈ Set.range ((↑) : ℕ → ℝ) :=
      hnat_closed.mem_of_tendsto hev_tend hnat_mem
    obtain ⟨n, hn⟩ := hψ0_mem
    have hopen : Metric.ball (n : ℝ) (1 / 2) ∈ 𝓝 (ev0 ψ) := by
      rw [← hn]
      exact Metric.ball_mem_nhds (n : ℝ) (by norm_num)
    have hconst : ∀ᶠ g in l, g = (n : ℝ) • φ₀ := by
      filter_upwards [hmem, hev_tend hopen] with g hg hm
      rcases hg with ⟨m, rfl⟩
      have hdist : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq, ev0, hφ₀_zero] using hm
      have hmn : m = n := by
        by_contra hne
        have hge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          have h1 : (1 : ℝ) ≤ |((m : ℤ) - (n : ℤ) : ℝ)| := by
            have hneZ : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
            have h1Z : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs hneZ
            exact_mod_cast h1Z
          simpa using h1
        linarith
      rw [hmn]
    have hψ_eq : ψ = (n : ℝ) • φ₀ := tendsto_nhds_unique hψ (tendsto_const_nhds.congr'
      (hconst.mono fun _ hg ↦ hg.symm))
    exact ⟨n, hψ_eq.symm⟩
  have hS_not_bdd : ¬ IsVonNBounded ℝ S := by
    intro hbdd
    obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hbdd.image ev0)
    let m : ℕ := ⌈R⌉₊ + 1
    have hm : ‖ev0 ((m : ℝ) • φ₀)‖ ≤ R := hR _ ⟨(m : ℝ) • φ₀, ⟨m, rfl⟩, rfl⟩
    have hm_eq : ‖ev0 ((m : ℝ) • φ₀)‖ = (m : ℝ) := by
      simp [ev0, hφ₀_zero]
    have hRm : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have hm_gt : (⌈R⌉₊ : ℝ) < (m : ℝ) := by
      push_cast [m]
      linarith
    linarith
  have hS_not_compact : ¬ IsCompact S := fun hcomp ↦ hS_not_bdd (hcomp.isVonNBounded ℝ)
  have hS_not_stage :
      ¬ ∃ (m : ℕ) (B : Set 𝓓_{openExhaustion (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) m}(
          EuclideanSpace ℝ (Fin 2), ℝ)),
        IsVonNBounded ℝ B ∧ S ⊆ ofSupportedIn (openExhaustion_subset_opens ⊤ m) '' B :=
    fun h ↦ hS_not_bdd (isVonNBounded_iff_exists_subset_ofSupportedIn.mpr h)
  exact ⟨S, hS_closed, hS_not_bdd, hS_not_compact, hS_not_stage⟩

end TestFunction

namespace SchwartzMap

/-- Positive nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: `StrongDual ℝ 𝓢(E, ℝ)` is
nontrivial, complete, and Suslin, and the canonical distributional embedding
`SchwartzMap.toStrongDualCLM volume` is injective. -/
theorem strongDual_witness_euclideanSpace_fin_two :
    Nontrivial (StrongDual ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ∧
      CompleteSpace (StrongDual ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ∧
      IsSuslinSpace (StrongDual ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ∧
      Function.Injective
        (SchwartzMap.toStrongDualCLM (E := EuclideanSpace ℝ (Fin 2)) volume) := by
  obtain ⟨φ, -, hφ_ne⟩ := exists_nonzero_testFunction_euclideanSpace_fin_two
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ) := TestFunction.toSchwartzRealCLM φ
  have hψ_ne : ψ ≠ 0 := fun h ↦
    hφ_ne (TestFunction.toSchwartzRealCLM_injective (by simpa [ψ] using h))
  have hinj := SchwartzMap.toStrongDualCLM_injective (E := EuclideanSpace ℝ (Fin 2)) volume
  have hnt : Nontrivial (StrongDual ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) :=
    ⟨⟨SchwartzMap.toStrongDualCLM volume ψ, 0, fun h ↦ hψ_ne (hinj (by simpa using h))⟩⟩
  have _ : FirstCountableTopology 𝓢(EuclideanSpace ℝ (Fin 2), ℝ) :=
    (SchwartzMap.isFrechetSpace (𝕜 := ℝ)).firstCountableTopology
  have _ : CompleteSpace (StrongDual ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) :=
    StrongDual.completeSpace_of_bornologicalSpace
  exact ⟨hnt, inferInstance, inferInstance, hinj⟩

end SchwartzMap

end Witnesses
