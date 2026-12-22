/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Locally Bounded Maps, the SCBS Property, and the Djakov–Yurdakul–Zakharyuta Theorem

This module develops locally bounded linear operators between topological vector spaces, the
Djakov–Yurdakul–Zakharyuta smallness up to a complemented Banach subspace property (`HasSCBS`),
and the Neumann-series invertibility theorem for `1 - π_F T i_F` on a Banach-complemented
subspace under a locally bounded operator.

## Main declarations

- `IsLocallyBoundedMap`, `isLocallyBoundedMap_def`, `isLocallyBoundedMap_iff`: maps sending a
  neighborhood of `0` into a von Neumann bounded set.
- `IsLocallyBoundedMap.continuous`, `IsLocallyBoundedMap.toContinuousLinearMap`,
  `IsLocallyBoundedMap.comp`, `ContinuousLinearMap.comp_isLocallyBoundedMap`,
  `IsLocallyBoundedMap.add`, `IsLocallyBoundedMap.smul`,
  `ContinuousLinearMap.isLocallyBoundedMap_of_isNormableSpace`,
  `not_isLocallyBoundedMap_id_pi_nat`: continuity, ideal/linear closure, normable
  sufficiency, and a non-normable Fréchet separation witness on `ℕ → 𝕜`.
- `HasSCBS`, `hasSCBS_iff`, `HasSCBS.exists_banach_compl_ball`,
  `HasSCBS.exists_banach_compl_closedBall`, `HasSCBS.exists_banach_compl_smul_closedBall`,
  `hasSCBS_of_withSeminorms_directed`, `hasSCBS_of_withSeminorms_monotone`,
  `hasSCBS_iff_withSeminorms_ball`, `hasSCBS_iff_withSeminorms_closedBall`: SCBS property and
  directed seminorm characterizations.
- `HasSCBS.of_continuousLinearEquiv`, `ContinuousLinearEquiv.hasSCBS_iff`,
  `HasSCBS.of_complete_normedSpace`, `CompleteSpace.of_normedSpace_hasSCBS`,
  `hasSCBS_euclideanSpace_fin_two`, `not_hasSCBS_finiteSupportL2`: topological invariance,
  Banach/normed equivalence with completeness, and nontrivial separation witnesses.
- `HasSCBS.exists_banach_complement_isUnit_sub`,
  `HasSCBS.exists_banach_complement_isUnit_sub_clm`: Djakov–Yurdakul–Zakharyuta Neumann-series
  complemented-automorphism theorem.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped NNReal Pointwise

section LocallyBoundedMaps

/-- A map `T : E → F` is **locally bounded** over `𝕜` (`IsLocallyBoundedMap 𝕜 T`) if there
exists a neighborhood `U` of `0 : E` whose image `T '' U` is von Neumann bounded over `𝕜`. -/
def IsLocallyBoundedMap (𝕜 : Type*) {E F : Type*} [NormedField 𝕜] [Zero E]
    [TopologicalSpace E] [SMul 𝕜 F] [Zero F] [TopologicalSpace F] (T : E → F) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), IsVonNBounded 𝕜 (T '' U)

/-- Definitional unfolding of `IsLocallyBoundedMap`. -/
theorem isLocallyBoundedMap_def (𝕜 : Type*) {E F : Type*} [NormedField 𝕜] [Zero E]
    [TopologicalSpace E] [SMul 𝕜 F] [Zero F] [TopologicalSpace F] (T : E → F) :
    IsLocallyBoundedMap 𝕜 T = ∃ U ∈ 𝓝 (0 : E), IsVonNBounded 𝕜 (T '' U) := rfl

/-- Equivalence characterization of `IsLocallyBoundedMap`. -/
theorem isLocallyBoundedMap_iff (𝕜 : Type*) {E F : Type*} [NormedField 𝕜] [Zero E]
    [TopologicalSpace E] [SMul 𝕜 F] [Zero F] [TopologicalSpace F] (T : E → F) :
    IsLocallyBoundedMap 𝕜 T ↔ ∃ U ∈ 𝓝 (0 : E), IsVonNBounded 𝕜 (T '' U) :=
  Iff.rfl

/-- The zero map is locally bounded over any normed field `𝕜`. -/
theorem isLocallyBoundedMap_zero (𝕜 E F : Type*) [NormedField 𝕜] [Zero E] [TopologicalSpace E]
    [Zero F] [SMulZeroClass 𝕜 F] [TopologicalSpace F] :
    IsLocallyBoundedMap 𝕜 (fun _ : E ↦ (0 : F)) := by
  refine ⟨univ, univ_mem, fun V hV ↦ (Absorbs.zero (mem_of_mem_nhds hV)).mono_right ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact rfl

section LinearLocallyBounded

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Every locally bounded `𝕜`-linear map between topological vector spaces over a nontrivially
normed field `𝕜` is continuous. -/
theorem IsLocallyBoundedMap.continuous {T : E →ₗ[𝕜] F} (hT : IsLocallyBoundedMap 𝕜 T) :
    Continuous T := by
  refine continuous_of_continuousAt_zero T ?_
  rw [continuousAt_def, map_zero]
  intro W hW
  rcases hT with ⟨V, hV, hTV⟩
  rcases (hTV hW).exists_pos with ⟨r, hr, hrW⟩
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 r
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (hr.trans ha)
  have hsub : a⁻¹ • V ⊆ T ⁻¹' W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := hrW a ha.le (mem_image_of_mem T hx)
    change T (a⁻¹ • x) ∈ W
    rw [map_smul, ← hxw, inv_smul_smul₀ ha_ne]
    exact hw
  exact Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff (inv_ne_zero ha_ne)).mpr hV) hsub

/-- Packages a locally bounded `𝕜`-linear map as a continuous `𝕜`-linear map. -/
def IsLocallyBoundedMap.toContinuousLinearMap {T : E →ₗ[𝕜] F}
    (hT : IsLocallyBoundedMap 𝕜 T) : E →L[𝕜] F :=
  ⟨T, hT.continuous⟩

@[simp, grind =]
theorem IsLocallyBoundedMap.toContinuousLinearMap_apply {T : E →ₗ[𝕜] F}
    (hT : IsLocallyBoundedMap 𝕜 T) (x : E) : hT.toContinuousLinearMap x = T x := rfl

@[simp]
theorem IsLocallyBoundedMap.coe_toContinuousLinearMap {T : E →ₗ[𝕜] F}
    (hT : IsLocallyBoundedMap 𝕜 T) : ⇑hT.toContinuousLinearMap = T := rfl

@[simp]
theorem IsLocallyBoundedMap.toLinearMap_toContinuousLinearMap {T : E →ₗ[𝕜] F}
    (hT : IsLocallyBoundedMap 𝕜 T) : (hT.toContinuousLinearMap : E →ₗ[𝕜] F) = T := rfl

end LinearLocallyBounded

section LocallyBoundedClosure

/-- Precomposing a locally bounded map with a map tending to `0` at `0` is locally bounded. -/
theorem IsLocallyBoundedMap.comp_tendsto {𝕜 E F G : Type*} [NormedField 𝕜]
    [Zero E] [TopologicalSpace E] [Zero F] [TopologicalSpace F]
    [SMul 𝕜 G] [Zero G] [TopologicalSpace G] {S : F → G} {T : E → F}
    (hS : IsLocallyBoundedMap 𝕜 S) (hT : Tendsto T (𝓝 0) (𝓝 0)) :
    IsLocallyBoundedMap 𝕜 (S ∘ T) := by
  rcases hS with ⟨V, hV, hSV⟩
  refine ⟨T ⁻¹' V, hT hV, hSV.subset ?_⟩
  rw [image_comp]
  exact image_mono (image_preimage_subset T V)

/-- Precomposing a locally bounded map with a continuous linear map is locally bounded. -/
theorem IsLocallyBoundedMap.comp_continuousLinearMap {𝕜 E F G : Type*} [NormedField 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    [SMul 𝕜 G] [Zero G] [TopologicalSpace G] {S : F → G}
    (hS : IsLocallyBoundedMap 𝕜 S) (T : E →L[𝕜] F) :
    IsLocallyBoundedMap 𝕜 (S ∘ T) :=
  hS.comp_tendsto (T.continuous.tendsto' 0 0 (map_zero T))

/-- Composing with a locally bounded linear map on the right preserves local boundedness. -/
theorem IsLocallyBoundedMap.comp {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [SMul 𝕜 G] [Zero G] [TopologicalSpace G] {S : F → G} {T : E →ₗ[𝕜] F}
    (hS : IsLocallyBoundedMap 𝕜 S) (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (S ∘ T) :=
  hS.comp_tendsto (hT.continuous.tendsto' 0 0 (map_zero T))

/-- Postcomposing a locally bounded map with a continuous linear map is locally bounded. -/
theorem ContinuousLinearMap.comp_isLocallyBoundedMap {𝕜 E F G : Type*} [NormedField 𝕜]
    [Zero E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (S : F →L[𝕜] G) {T : E → F} (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (S ∘ T) := by
  rcases hT with ⟨U, hU, hTU⟩
  exact ⟨U, hU, by rw [image_comp]; exact hTU.image S⟩

/-- Pointwise sum of two locally bounded maps is locally bounded when addition is continuous. -/
theorem IsLocallyBoundedMap.add {𝕜 E F : Type*} [NormedField 𝕜] [Zero E] [TopologicalSpace E]
    [AddZeroClass F] [TopologicalSpace F] [ContinuousAdd F] [DistribSMul 𝕜 F]
    {S T : E → F} (hS : IsLocallyBoundedMap 𝕜 S) (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (S + T) := by
  rcases hS with ⟨U₁, hU₁, hSU₁⟩
  rcases hT with ⟨U₂, hU₂, hTU₂⟩
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, (hSU₁.add hTU₂).subset ?_⟩
  rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
  exact ⟨S x, mem_image_of_mem S hx₁, T x, mem_image_of_mem T hx₂, rfl⟩

/-- Scalar multiplication preserves `IsLocallyBoundedMap`. -/
theorem IsLocallyBoundedMap.smul {𝕜 E F : Type*} [NormedField 𝕜] [Zero E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 F]
    {T : E → F} (c : 𝕜) (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (c • T) := by
  by_cases hc : c = 0
  · subst hc
    have hzero : (0 : 𝕜) • T = fun _ : E ↦ (0 : F) := by ext x; simp
    rw [hzero]
    exact isLocallyBoundedMap_zero 𝕜 E F
  · rcases hT with ⟨U, hU, hTU⟩
    refine ⟨U, hU, fun V hV ↦ ?_⟩
    have hW : (fun y : F ↦ c • y) ⁻¹' V ∈ 𝓝 (0 : F) :=
      (continuous_const_smul c).continuousAt.preimage_mem_nhds (by simpa using hV)
    filter_upwards [hTU hW] with a ha
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := ha (mem_image_of_mem T hx)
    refine ⟨c • w, hw, ?_⟩
    change a • w = T x at hxw
    change a • (c • w) = c • T x
    rw [smul_comm, hxw]

/-- Negation preserves `IsLocallyBoundedMap`. -/
theorem IsLocallyBoundedMap.neg {𝕜 E F : Type*} [NormedField 𝕜] [Zero E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 F]
    {T : E → F} (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (-T) := by
  simpa using hT.smul (-1 : 𝕜)

/-- Pointwise difference of locally bounded maps is locally bounded. -/
theorem IsLocallyBoundedMap.sub {𝕜 E F : Type*} [NormedField 𝕜] [Zero E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
    [ContinuousConstSMul 𝕜 F] {S T : E → F}
    (hS : IsLocallyBoundedMap 𝕜 S) (hT : IsLocallyBoundedMap 𝕜 T) :
    IsLocallyBoundedMap 𝕜 (S - T) := by
  simpa [sub_eq_add_neg] using hS.add hT.neg

end LocallyBoundedClosure

section LocallyBoundedWitnesses

/-- Every continuous linear map out of a normable space is locally bounded. -/
theorem ContinuousLinearMap.isLocallyBoundedMap_of_isNormableSpace {𝕜 E F : Type*}
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (T : E →L[𝕜] F) :
    IsLocallyBoundedMap 𝕜 T := by
  let p := IsNormableSpace.seminorm 𝕜 E
  have hp : WithSeminorms (fun _ : Unit ↦ p) := IsNormableSpace.withSeminorms_seminorm 𝕜 E
  have hp_mem : p.ball 0 1 ∈ 𝓝 (0 : E) :=
    (hp.mem_nhds_iff 0 (p.ball 0 1)).mpr ⟨{()}, 1, one_pos, by simp⟩
  have hp_bdd : IsVonNBounded 𝕜 (p.ball 0 1) := by
    intro V hV
    rcases (hp.mem_nhds_iff 0 V).mp hV with ⟨s, r, hr, hrV⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sup_empty, Seminorm.ball_bot _ hr] at hrV
      exact Absorbs.univ.mono_left hrV
    · have hs_univ : s = {()} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hs.choose_spec, fun _ _ ↦ Subsingleton.elim _ _⟩
      rw [hs_univ, Finset.sup_singleton] at hrV
      exact (p.ball_zero_absorbs_ball_zero hr).mono_left hrV
  exact ⟨p.ball 0 1, hp_mem, hp_bdd.image T⟩

/-- Positive witness: the identity on `EuclideanSpace 𝕜 (Fin 2)` is locally bounded. -/
theorem isLocallyBoundedMap_id_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsLocallyBoundedMap 𝕜 (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
  (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))).isLocallyBoundedMap_of_isNormableSpace

/-- Negative witness: on the non-normable Fréchet product space `ℕ → 𝕜`, the identity continuous
linear map is not locally bounded. -/
theorem not_isLocallyBoundedMap_id_pi_nat (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ IsLocallyBoundedMap 𝕜 (ContinuousLinearMap.id 𝕜 (ℕ → 𝕜)) := by
  rintro ⟨U, hU, hUb⟩
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, t, ht, htU⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  have hU' : IsVonNBounded 𝕜 U := by simpa using hUb
  have heval : IsVonNBounded 𝕜 (Function.eval n '' U) := isVonNBounded_pi_iff.mp hU' n
  have huniv : Function.eval n '' U = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun c ↦ ⟨Pi.single n c, htU fun i hi ↦ ?_, by simp⟩
    have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
    simpa [Pi.single_eq_of_ne hin] using mem_of_mem_nhds (ht i)
  rw [huniv, NormedSpace.isVonNBounded_iff 𝕜, isBounded_iff_forall_norm_le] at heval
  obtain ⟨R, hR⟩ := heval
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 R
  exact hc.not_ge (hR c (mem_univ c))

end LocallyBoundedWitnesses

end LocallyBoundedMaps

section SCBSDefinition

/-- A topological vector space `E` over a nontrivially normed field `𝕜` has the **SCBS**
(smallness up to a complemented Banach subspace) property (`HasSCBS 𝕜 E`) if for every von
Neumann bounded set `Ω ⊆ E` and every neighborhood `U` of `0`, there exist topologically
complementary submodules `B, F : Submodule 𝕜 E` such that `B` is normable and complete and
`Ω ⊆ B + (U ∩ F)`. -/
@[mk_iff]
class HasSCBS (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] : Prop where
  /-- Every von Neumann bounded subset decomposes into a Banach complement `B` plus a
  `U`-small piece in `F`. -/
  scbs : ∀ Ω : Set E, IsVonNBounded 𝕜 Ω → ∀ U ∈ 𝓝 (0 : E),
    ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
      Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + (U ∩ (F : Set E))

section SeminormCharacterizations

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E]

/-- Under `WithSeminorms p`, `HasSCBS 𝕜 E` yields a Banach complement decomposition with
smallness measured in `(p k₀).ball 0 ε`. -/
theorem HasSCBS.exists_banach_compl_ball [HasSCBS 𝕜 E] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) {Ω : Set E} (hΩ : IsVonNBounded 𝕜 Ω) (k₀ : ι) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
      Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).ball 0 ε ∩ (F : Set E)) :=
  HasSCBS.scbs Ω hΩ ((p k₀).ball 0 ε) (Seminorm.ball_mem_nhds (hp.continuous_seminorm k₀) hε)

/-- Under `WithSeminorms p`, `HasSCBS 𝕜 E` yields a Banach complement decomposition with
smallness measured in `(p k₀).closedBall 0 ε`. -/
theorem HasSCBS.exists_banach_compl_closedBall [HasSCBS 𝕜 E] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) {Ω : Set E} (hΩ : IsVonNBounded 𝕜 Ω) (k₀ : ι) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
      Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).closedBall 0 ε ∩ (F : Set E)) := by
  obtain ⟨B, F, hBn, hBc, hBF, hsub⟩ := HasSCBS.exists_banach_compl_ball hp hΩ k₀ hε
  refine ⟨B, F, hBn, hBc, hBF, hsub.trans (add_subset_add Subset.rfl ?_)⟩
  exact inter_subset_inter_left (F : Set E) ((p k₀).ball_subset_closedBall 0 ε)

/-- Under `WithSeminorms p` over a normed `ℝ`-algebra `𝕜`, `HasSCBS 𝕜 E` yields a Banach
complement decomposition with smallness measured in `ε • (p k₀).closedBall 0 1`. -/
theorem HasSCBS.exists_banach_compl_smul_closedBall [HasSCBS 𝕜 E] [NormedSpace ℝ 𝕜]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    {Ω : Set E} (hΩ : IsVonNBounded 𝕜 Ω) (k₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
      Submodule.IsTopCompl B F ∧
      Ω ⊆ (B : Set E) + ((ε • (p k₀).closedBall 0 1) ∩ (F : Set E)) := by
  obtain ⟨B, F, hBn, hBc, hBF, hsub⟩ := HasSCBS.exists_banach_compl_closedBall hp hΩ k₀ hε
  have hsmul : (p k₀).closedBall 0 ε ⊆ ε • (p k₀).closedBall 0 1 := by
    intro x hx
    refine ⟨ε⁻¹ • x, ?_, smul_inv_smul₀ hε.ne' x⟩
    rw [Seminorm.mem_closedBall_zero, ← smul_one_smul 𝕜 ε⁻¹ x, map_smul_eq_mul, norm_smul,
      norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_le_iff₀ hε,
      mul_one]
    exact (Seminorm.mem_closedBall_zero (p k₀)).mp hx
  exact ⟨B, F, hBn, hBc, hBF,
    hsub.trans (add_subset_add Subset.rfl (inter_subset_inter_left (F : Set E) hsmul))⟩

/-- If `p` is a directed family of seminorms generating the topology of `E` (`WithSeminorms p`)
and the SCBS decomposition holds for every single closed seminorm ball `(p k₀).closedBall 0 ε`,
then `HasSCBS 𝕜 E` holds. -/
theorem hasSCBS_of_withSeminorms_directed {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    (hdir : ∀ s : Finset ι, ∃ k : ι, ∃ C : ℝ≥0, 0 < C ∧ s.sup p ≤ C • p k)
    (h : ∀ Ω : Set E, IsVonNBounded 𝕜 Ω → ∀ k₀ : ι, ∀ ε > 0,
      ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
        Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).closedBall 0 ε ∩ (F : Set E))) :
    HasSCBS 𝕜 E := by
  refine ⟨fun Ω hΩ U hU ↦ ?_⟩
  obtain ⟨⟨s, r⟩, hr, hsrU⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨k, C, hC, hkC⟩ := hdir s
  have hε : 0 < r / (2 * (C : ℝ)) := by positivity
  obtain ⟨B, F, hBn, hBc, hBF, hsub⟩ := h Ω hΩ k (r / (2 * (C : ℝ))) hε
  refine ⟨B, F, hBn, hBc, hBF, hsub.trans (add_subset_add Subset.rfl ?_)⟩
  refine inter_subset_inter_left (F : Set E) fun x hx ↦ hsrU ?_
  rw [Seminorm.mem_ball_zero]
  have hle : (s.sup p) x ≤ (C : ℝ) * (p k x) := hkC x
  have hx' : p k x ≤ r / (2 * (C : ℝ)) := (Seminorm.mem_closedBall_zero (p k)).mp hx
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr hC
  calc (s.sup p) x ≤ (C : ℝ) * (r / (2 * (C : ℝ))) :=
        hle.trans (mul_le_mul_of_nonneg_left hx' hC_pos.le)
    _ = r / 2 := by field_simp [hC_pos.ne']
    _ < r := half_lt_self hr

/-- Specialization of `hasSCBS_of_withSeminorms_directed` to monotone seminorm families over a
nonempty `SemilatticeSup ι`. -/
theorem hasSCBS_of_withSeminorms_monotone [SemilatticeSup ι] [Nonempty ι]
    {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (hp_mono : Monotone p)
    (h : ∀ Ω : Set E, IsVonNBounded 𝕜 Ω → ∀ k₀ : ι, ∀ ε > 0,
      ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
        Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).closedBall 0 ε ∩ (F : Set E))) :
    HasSCBS 𝕜 E := by
  classical
  refine hasSCBS_of_withSeminorms_directed hp (fun s ↦ ?_) h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(insert i₀ s).sup' (Finset.insert_nonempty i₀ s) id, 1, one_pos, ?_⟩
  rw [one_smul]
  exact Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup' id (Finset.mem_insert_of_mem hi))

/-- Directed `WithSeminorms` characterization of `HasSCBS 𝕜 E` using open seminorm balls. -/
theorem hasSCBS_iff_withSeminorms_ball {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    (hdir : ∀ s : Finset ι, ∃ k : ι, ∃ C : ℝ≥0, 0 < C ∧ s.sup p ≤ C • p k) :
    HasSCBS 𝕜 E ↔
      ∀ Ω : Set E, IsVonNBounded 𝕜 Ω → ∀ k₀ : ι, ∀ ε > 0,
        ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
          Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).ball 0 ε ∩ (F : Set E)) := by
  refine ⟨fun _ _ hΩ k₀ _ hε ↦ HasSCBS.exists_banach_compl_ball hp hΩ k₀ hε, fun h ↦ ?_⟩
  refine hasSCBS_of_withSeminorms_directed hp hdir fun Ω hΩ k₀ ε hε ↦ ?_
  obtain ⟨B, F, hBn, hBc, hBF, hsub⟩ := h Ω hΩ k₀ ε hε
  exact ⟨B, F, hBn, hBc, hBF, hsub.trans (add_subset_add Subset.rfl
    (inter_subset_inter_left (F : Set E) ((p k₀).ball_subset_closedBall 0 ε)))⟩

/-- Directed `WithSeminorms` characterization of `HasSCBS 𝕜 E` using closed seminorm balls. -/
theorem hasSCBS_iff_withSeminorms_closedBall {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    (hdir : ∀ s : Finset ι, ∃ k : ι, ∃ C : ℝ≥0, 0 < C ∧ s.sup p ≤ C • p k) :
    HasSCBS 𝕜 E ↔
      ∀ Ω : Set E, IsVonNBounded 𝕜 Ω → ∀ k₀ : ι, ∀ ε > 0,
        ∃ B F : Submodule 𝕜 E, IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
          Submodule.IsTopCompl B F ∧ Ω ⊆ (B : Set E) + ((p k₀).closedBall 0 ε ∩ (F : Set E)) :=
  ⟨fun _ _ hΩ k₀ _ hε ↦ HasSCBS.exists_banach_compl_closedBall hp hΩ k₀ hε,
    hasSCBS_of_withSeminorms_directed hp hdir⟩

end SeminormCharacterizations

section SCBSPermanenceAndNormed

private lemma isTopCompl_map_of_continuousLinearEquiv {𝕜 E F : Type*} [Ring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) {B₀ F₀ : Submodule 𝕜 E} (h : Submodule.IsTopCompl B₀ F₀) :
    Submodule.IsTopCompl (B₀.map (e : E →ₗ[𝕜] F)) (F₀.map (e : E →ₗ[𝕜] F)) := by
  set B := B₀.map (e : E →ₗ[𝕜] F)
  set F' := F₀.map (e : E →ₗ[𝕜] F)
  have hcompl : IsCompl B F' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun y ⟨hyB, hyF⟩ ↦ ?_, eq_top_iff.mpr fun y _ ↦ ?_⟩
    · rcases Submodule.mem_map.mp hyB with ⟨b, hb, rfl⟩
      rcases Submodule.mem_map.mp hyF with ⟨f, hf, hfe⟩
      have hbf : b = f := e.injective hfe.symm
      have hb0 : b = 0 := (Submodule.mem_bot 𝕜).mp
        (h.isCompl.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hb, hbf ▸ hf⟩)
      simp [hb0]
    · obtain ⟨b, hb, f, hf, hbf⟩ := Submodule.mem_sup.mp
        (h.isCompl.sup_eq_top ▸ (Submodule.mem_top : e.symm y ∈ ⊤))
      refine Submodule.mem_sup.mpr ⟨e b, Submodule.mem_map_of_mem hb,
        e f, Submodule.mem_map_of_mem hf, ?_⟩
      rw [← map_add, hbf, e.apply_symm_apply]
  refine ⟨hcompl, ?_⟩
  have hproj_eq : (B.projection F' hcompl : F → F) =
      fun y ↦ e (B₀.projection F₀ h.isCompl (e.symm y)) := by
    ext y
    set p₀ := B₀.projection F₀ h.isCompl (e.symm y)
    set q₀ := F₀.projection B₀ h.isCompl.symm (e.symm y)
    have hsum : e p₀ + e q₀ = y := by
      rw [← map_add, Submodule.projection_add_projection_eq_self h.isCompl, e.apply_symm_apply]
    have hp : B.projection F' hcompl (e p₀) = e p₀ :=
      Submodule.projection_apply_of_mem_left hcompl (Submodule.mem_map_of_mem (SetLike.coe_mem _))
    have hq : B.projection F' hcompl (e q₀) = 0 :=
      Submodule.projection_apply_of_mem_right hcompl (Submodule.mem_map_of_mem (SetLike.coe_mem _))
    rw [← hsum, map_add, hp, hq, add_zero]
  rw [hproj_eq]
  exact (e.continuous.comp h.continuous_projection).comp e.symm.continuous

/-- The SCBS property is invariant under continuous linear equivalences between uniform additive
groups. -/
theorem HasSCBS.of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    (e : E ≃L[𝕜] F) [HasSCBS 𝕜 E] : HasSCBS 𝕜 F := by
  refine ⟨fun Ω hΩ U hU ↦ ?_⟩
  have hΩE : IsVonNBounded 𝕜 (e.symm '' Ω) := hΩ.image e.symm.toContinuousLinearMap
  have hUE : e ⁻¹' U ∈ 𝓝 (0 : E) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [e.map_zero] using hU)
  obtain ⟨B₀, F₀, hB₀n, hB₀c, hB₀F₀, hsub⟩ := HasSCBS.scbs (e.symm '' Ω) hΩE (e ⁻¹' U) hUE
  set B := B₀.map (e : E →ₗ[𝕜] F)
  set F' := F₀.map (e : E →ₗ[𝕜] F)
  let eB : B₀ ≃L[𝕜] B := e.submoduleMap B₀
  have hBn : IsNormableSpace 𝕜 B := eB.symm.isNormableSpace
  have : IsUniformAddGroup ↥B₀ := B₀.toAddSubgroup.isUniformAddGroup
  have : IsUniformAddGroup ↥B := B.toAddSubgroup.isUniformAddGroup
  have hBc : CompleteSpace B :=
    (completeSpace_congr (e := eB.toEquiv) eB.isUniformEmbedding).mp hB₀c
  have hBF : Submodule.IsTopCompl B F' := isTopCompl_map_of_continuousLinearEquiv e hB₀F₀
  refine ⟨B, F', hBn, hBc, hBF, fun y hy ↦ ?_⟩
  obtain ⟨b₀, hb₀, f₀, ⟨hf₀U, hf₀F₀⟩, hdecomp⟩ := hsub (mem_image_of_mem e.symm hy)
  refine ⟨e b₀, Submodule.mem_map_of_mem hb₀, e f₀, ⟨hf₀U, Submodule.mem_map_of_mem hf₀F₀⟩, ?_⟩
  change e b₀ + e f₀ = y
  change b₀ + f₀ = e.symm y at hdecomp
  rw [← map_add, hdecomp, e.apply_symm_apply]

/-- A continuous linear equivalence preserves and reflects `HasSCBS`. -/
theorem ContinuousLinearEquiv.hasSCBS_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    (e : E ≃L[𝕜] F) : HasSCBS 𝕜 E ↔ HasSCBS 𝕜 F :=
  ⟨fun _ ↦ HasSCBS.of_continuousLinearEquiv e, fun _ ↦ HasSCBS.of_continuousLinearEquiv e.symm⟩

/-- Every complete (semi-)normed space over a nontrivially normed field has `HasSCBS`. -/
theorem HasSCBS.of_complete_normedSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] : HasSCBS 𝕜 E := by
  refine ⟨fun Ω _ U hU ↦ ⟨⊤, ⊥, inferInstance, ?_, Submodule.isTopCompl_top_bot, ?_⟩⟩
  · have : IsUniformAddGroup ↥(⊤ : Submodule 𝕜 E) :=
      (⊤ : Submodule 𝕜 E).toAddSubgroup.isUniformAddGroup
    let eTop := Submodule.topContEquiv (R := 𝕜) (M := E)
    exact (completeSpace_congr (e := eTop.toEquiv) eTop.isUniformEmbedding).mpr ‹CompleteSpace E›
  · intro x _
    exact ⟨x, Submodule.mem_top, 0, ⟨mem_of_mem_nhds hU, Submodule.zero_mem ⊥⟩, add_zero x⟩

/-- Any normed space with `HasSCBS` over a nontrivially normed field is complete (Banach). -/
theorem CompleteSpace.of_normedSpace_hasSCBS {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSCBS 𝕜 E] : CompleteSpace E := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm 𝕜
  have ha_pos : 0 < ‖a‖ := zero_lt_one.trans ha
  have hΩ : IsVonNBounded 𝕜 (Metric.closedBall (0 : E) 1) :=
    NormedSpace.isVonNBounded_closedBall 𝕜 E 1
  have hU : Metric.ball (0 : E) (‖a‖⁻¹) ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds 0 (inv_pos.mpr ha_pos)
  obtain ⟨B, F, _, hBc, hBF, hsub⟩ := HasSCBS.scbs _ hΩ _ hU
  have hF_bot : F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hyF
    by_contra hy0
    have hy_norm : normSeminorm 𝕜 E y ≠ 0 := norm_ne_zero_iff.mpr hy0
    obtain ⟨n, _, hn_lt, hn_ge, -⟩ := (normSeminorm 𝕜 E).rescale_to_shell_zpow ha one_pos hy_norm
    set z : E := a ^ n • y
    have hz_cb : z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn_lt.le
    have hzF : z ∈ F := F.smul_mem (a ^ n) hyF
    obtain ⟨b, hbB, f, ⟨hfU, hfF⟩, hbf⟩ := hsub hz_cb
    change b + f = z at hbf
    have hbF : b ∈ F := by
      have : b = z - f := eq_sub_of_add_eq hbf
      exact this ▸ F.sub_mem hzF hfF
    have hb0 : b = 0 := (Submodule.mem_bot 𝕜).mp
      (hBF.isCompl.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hbB, hbF⟩)
    rw [hb0, zero_add] at hbf
    have hz_ball : z ∈ Metric.ball (0 : E) (‖a‖⁻¹) := hbf ▸ hfU
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    rw [one_div] at hn_ge
    exact not_lt_of_ge hn_ge hz_ball
  have hB_top : B = ⊤ := by
    have hsup := hBF.isCompl.sup_eq_top
    rwa [hF_bot, sup_bot_eq] at hsup
  let e : B ≃L[𝕜] E := (ContinuousLinearEquiv.ofEq B ⊤ hB_top).trans Submodule.topContEquiv
  have : IsUniformAddGroup ↥B := B.toAddSubgroup.isUniformAddGroup
  exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mp hBc

/-- Positive witness: `EuclideanSpace 𝕜 (Fin 2)` satisfies `HasSCBS`. -/
theorem hasSCBS_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    HasSCBS 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  HasSCBS.of_complete_normedSpace

/-- Negative witness: the incomplete normed space `TauCeti.finiteSupportL2 𝕜` fails `HasSCBS`. -/
theorem not_hasSCBS_finiteSupportL2 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasSCBS 𝕜 (TauCeti.finiteSupportL2 𝕜) := fun _ ↦
  TauCeti.not_completeSpace_finiteSupportL2 𝕜 (CompleteSpace.of_normedSpace_hasSCBS (𝕜 := 𝕜))

end SCBSPermanenceAndNormed

end SCBSDefinition

section DjakovYurdakulZakharyuta

private lemma seminorm_le_of_ball_lt_one {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup G] [Module 𝕜 G] {p r : Seminorm 𝕜 G} {c : 𝕜} (hc : 1 < ‖c‖)
    {K : ℝ} (hK : 0 ≤ K) (hball : ∀ y : G, p y < 1 → r y ≤ K) (y : G) :
    r y ≤ (K * ‖c‖) * p y := by
  by_cases hy : p y = 0
  · rw [hy, mul_zero]
    by_contra! hpos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / r y) hc
    have hpy_n : p (c ^ n • y) < 1 := by simp [map_smul_eq_mul, hy]
    have hle := hball (c ^ n • y) hpy_n
    rw [map_smul_eq_mul, norm_pow] at hle
    exact ((div_lt_iff₀ hpos).mp hn).not_ge hle
  · obtain ⟨n, hn_ne, hn_lt, hn_ge, -⟩ := p.rescale_to_shell_zpow hc one_pos hy
    have hcn_pos : 0 < ‖c ^ n‖ := norm_pos_iff.mpr hn_ne
    have hle := hball (c ^ n • y) hn_lt
    rw [map_smul_eq_mul] at hle
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
    have hmul : ‖c ^ n‖ * r y ≤ ‖c ^ n‖ * ((K * ‖c‖) * p y) := by
      calc ‖c ^ n‖ * r y ≤ K := hle
        _ = (K * ‖c‖) * (1 / ‖c‖) := by field_simp [hc_pos.ne']
        _ ≤ (K * ‖c‖) * p (c ^ n • y) := mul_le_mul_of_nonneg_left hn_ge (by positivity)
        _ = ‖c ^ n‖ * ((K * ‖c‖) * p y) := by rw [map_smul_eq_mul]; ring
    exact le_of_mul_le_mul_left hmul hcn_pos

private lemma neumann_series_inverse_exists {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
    [T2Space F] [CompleteSpace F] {p : SeminormFamily 𝕜 F ι} (hp : WithSeminorms p)
    (i₀ : ι) (S : F →L[𝕜] F)
    (hp₀ : ∀ y : F, p i₀ (S y) ≤ (1 / 2 : ℝ) * p i₀ y)
    (hq : ∀ i : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, p i (S y) ≤ C * p i₀ y) :
    ∃ e : F ≃L[𝕜] F, ∀ y : F, e y = y - S y := by
  have hp₀_pow : ∀ (n : ℕ) (y : F), p i₀ ((S ^ n) y) ≤ (1 / 2 : ℝ) ^ n * p i₀ y := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      calc p i₀ ((S ^ (n + 1)) y) = p i₀ (S ((S ^ n) y)) := by rw [pow_succ']; rfl
        _ ≤ (1 / 2 : ℝ) * p i₀ ((S ^ n) y) := hp₀ _
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * p i₀ y) := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * p i₀ y := by rw [pow_succ']; ring
  choose C hC_nonneg hC_bound using hq
  have hpow_bound : ∀ (i : ι) (n : ℕ) (y : F),
      p i ((S ^ (n + 1)) y) ≤ (C i * p i₀ y) * (1 / 2 : ℝ) ^ n := by
    intro i n y
    calc p i ((S ^ (n + 1)) y) = p i (S ((S ^ n) y)) := by rw [pow_succ']; rfl
      _ ≤ C i * p i₀ ((S ^ n) y) := hC_bound i _
      _ ≤ C i * ((1 / 2 : ℝ) ^ n * p i₀ y) := mul_le_mul_of_nonneg_left (hp₀_pow n y) (hC_nonneg i)
      _ = (C i * p i₀ y) * (1 / 2 : ℝ) ^ n := by ring
  have hsem_sum : ∀ (i : ι) (y : F), Summable fun n : ℕ ↦ p i ((S ^ n) y) := by
    intro i y
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun n ↦ hpow_bound i n y) ?_
    exact summable_geometric_two.mul_left (C i * p i₀ y)
  have hsum : ∀ y : F, Summable fun n : ℕ ↦ (S ^ n) y :=
    fun y ↦ hp.summable_of_summable_seminorm fun i ↦ hsem_sum i y
  let invLin : F →ₗ[𝕜] F :=
    { toFun := fun y ↦ ∑' n : ℕ, (S ^ n) y
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add]
        exact (hsum y₁).tsum_add (hsum y₂)
      map_smul' := fun a y ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact ((hsum y).hasSum.const_smul a).tsum_eq }
  have hinv_cont : Continuous invLin := by
    refine hp.continuous_of_continuous_comp invLin fun i ↦ ?_
    let M : NNReal := (2 * C i).toNNReal
    have hle : (p i).comp invLin ≤ p i + M • p i₀ := by
      intro y
      have h1 : p i (invLin y) ≤ ∑' n : ℕ, p i ((S ^ n) y) :=
        le_of_tendsto_of_tendsto
          ((hp.continuous_seminorm i).continuousAt.tendsto.comp (hsum y).hasSum.tendsto_sum_nat)
          (hsem_sum i y).hasSum.tendsto_sum_nat
          (Eventually.of_forall fun N ↦
            Finset.le_sum_of_subadditive (p i) (map_zero (p i)).le (map_add_le_add (p i)) _ _)
      have h2 : ∑' n : ℕ, p i ((S ^ n) y) = p i y + ∑' n : ℕ, p i ((S ^ (n + 1)) y) :=
        (hsem_sum i y).tsum_eq_zero_add
      have h3 : ∑' n : ℕ, p i ((S ^ (n + 1)) y) ≤ ∑' n : ℕ, (C i * p i₀ y) * (1 / 2 : ℝ) ^ n :=
        ((hsem_sum i y).comp_injective (add_left_injective 1)).tsum_le_tsum
          (fun n ↦ hpow_bound i n y) (summable_geometric_two.mul_left _)
      have h4 : ∑' n : ℕ, (C i * p i₀ y) * (1 / 2 : ℝ) ^ n = (2 * C i) * p i₀ y := by
        rw [tsum_mul_left, tsum_geometric_two]; ring
      have h5 : (2 * C i) * p i₀ y ≤ (M : ℝ) * p i₀ y :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (apply_nonneg _ _)
      change p i (invLin y) ≤ p i y + (M : ℝ) * p i₀ y
      linarith
    exact Seminorm.continuous_of_le
      ((hp.continuous_seminorm i).add ((hp.continuous_seminorm i₀).const_smul M)) hle
  let A : F →L[𝕜] F := ContinuousLinearMap.id 𝕜 F - S
  let B : F →L[𝕜] F := ⟨invLin, hinv_cont⟩
  have htelescoping : ∀ y : F,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((S ^ n) y - (S ^ (n + 1)) y))
        atTop (𝓝 y) := by
    intro y
    have hsum_eq : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((S ^ n) y - (S ^ (n + 1)) y) = y - (S ^ N) y := by
      intro N
      rw [Finset.sum_range_sub' (fun n ↦ (S ^ n) y) N]
      simp
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub (hsum y).tendsto_atTop_zero
  have hAB : Function.RightInverse B A := fun y ↦ by
    have hhas : HasSum (fun n : ℕ ↦ A ((S ^ n) y)) (A (B y)) :=
      A.hasSum (hsum y).hasSum
    have h_eq : (fun n : ℕ ↦ A ((S ^ n) y)) = fun n : ℕ ↦ (S ^ n) y - (S ^ (n + 1)) y := by
      ext n
      simp [A, pow_succ']
    have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, A ((S ^ n) y)) atTop (𝓝 (A (B y))) :=
      hhas.tendsto_sum_nat
    rw [h_eq] at ht1
    exact tendsto_nhds_unique ht1 (htelescoping y)
  have hBA : Function.LeftInverse B A := fun y ↦ by
    have hhas : HasSum (fun n : ℕ ↦ (S ^ n) (A y)) (B (A y)) := (hsum (A y)).hasSum
    have h_eq : (fun n : ℕ ↦ (S ^ n) (A y)) = fun n : ℕ ↦ (S ^ n) y - (S ^ (n + 1)) y := by
      ext n
      simp [A, pow_succ]
    have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (S ^ n) (A y)) atTop (𝓝 (B (A y))) :=
      hhas.tendsto_sum_nat
    rw [h_eq] at ht1
    exact tendsto_nhds_unique ht1 (htelescoping y)
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap A B
    (by ext y; exact hAB y) (by ext y; exact hBA y), fun _ ↦ rfl⟩

/-- **Djakov–Yurdakul–Zakharyuta Theorem**: Let `E` be a complete Hausdorff polynormable space
with `HasSCBS 𝕜 E` over a nontrivially normed field `𝕜`, and let `T : E →ₗ[𝕜] E` be locally
bounded (`IsLocallyBoundedMap 𝕜 T`). Then there exist topologically complementary submodules
`B, F : Submodule 𝕜 E` such that `B` is a Banach space (`IsNormableSpace 𝕜 B ∧ CompleteSpace B`)
and `1_F - π_F ∘ T ∘ i_F` is a topological linear automorphism of `F`. -/
theorem HasSCBS.exists_banach_complement_isUnit_sub {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]
    [HasSCBS 𝕜 E] {T : E →ₗ[𝕜] E} (hT : IsLocallyBoundedMap 𝕜 T) :
    ∃ (B F : Submodule 𝕜 E) (hBF : Submodule.IsTopCompl B F),
      IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
        ∃ e : F ≃L[𝕜] F, ∀ y : F,
          e y = y - F.projectionOntoL B hBF.symm (T (F.subtypeL y)) := by
  let T_L : E →L[𝕜] E := hT.toContinuousLinearMap
  rcases hT with ⟨U, hU, hTU⟩
  obtain ⟨p₀, hp₀, hp₀U⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
  let Ω : Set E := T '' p₀.ball 0 1
  have hΩ : IsVonNBounded 𝕜 Ω := hTU.subset (image_mono hp₀U)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 2
  have hc1 : 1 < ‖c‖ := one_lt_two.trans hc
  have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc1
  let W : Set E := p₀.ball 0 (1 / (2 * ‖c‖))
  have hW : W ∈ 𝓝 (0 : E) := p₀.ball_mem_nhds hp₀ (by positivity)
  obtain ⟨B, F, hBn, hBc, hBF, hΩ_sub⟩ := HasSCBS.scbs Ω hΩ W hW
  let πF : E →L[𝕜] F := F.projectionOntoL B hBF.symm
  let S : F →L[𝕜] F := πF.comp (T_L.comp F.subtypeL)
  have hF_closed : IsClosed (F : Set E) := hBF.isClosed'
  have hF_comp : CompleteSpace F := hF_closed.completeSpace_coe
  let p_all : SeminormFamily 𝕜 E {q : Seminorm 𝕜 E // Continuous q} := fun q ↦ q.val
  have hp_all : WithSeminorms p_all := PolynormableSpace.withSeminorms 𝕜 E
  let pF : SeminormFamily 𝕜 F {q : Seminorm 𝕜 E // Continuous q} := p_all.comp F.subtype
  have hpF : WithSeminorms pF := Topology.IsInducing.subtypeVal.withSeminorms hp_all
  let i₀ : {q : Seminorm 𝕜 E // Continuous q} := ⟨p₀, hp₀⟩
  have hp₀_ball : ∀ y : F, pF i₀ y < 1 → pF i₀ (S y) ≤ 1 / (2 * ‖c‖) := by
    intro y hy
    have hy' : (y : E) ∈ p₀.ball 0 1 := (Seminorm.mem_ball_zero p₀).mpr hy
    obtain ⟨b, hbB, w, ⟨hwW, hwF⟩, hdecomp⟩ := hΩ_sub (mem_image_of_mem T hy')
    change b + w = T (y : E) at hdecomp
    have hπb : πF b = 0 := Submodule.projectionOntoL_apply_eq_zero_of_mem_right hBF.symm hbB
    have hπw : πF w = ⟨w, hwF⟩ := Submodule.projectionOntoL_apply_left hBF.symm ⟨w, hwF⟩
    have hS_eq : S y = ⟨w, hwF⟩ := by
      change πF (T (y : E)) = ⟨w, hwF⟩
      rw [← hdecomp, map_add, hπb, hπw, zero_add]
    change p₀ (S y : E) ≤ 1 / (2 * ‖c‖)
    rw [hS_eq]
    exact ((Seminorm.mem_ball_zero p₀).mp hwW).le
  have hp₀_contr : ∀ y : F, pF i₀ (S y) ≤ (1 / 2 : ℝ) * pF i₀ y := by
    intro y
    have h := seminorm_le_of_ball_lt_one (p := pF i₀) (r := (pF i₀).comp S.toLinearMap)
      hc1 (by positivity) hp₀_ball y
    have hc_eq : 1 / (2 * ‖c‖) * ‖c‖ = (1 / 2 : ℝ) := by field_simp [hc_pos.ne']
    exact h.trans_eq (by rw [hc_eq])
  have hq_bound : ∀ i : {q : Seminorm 𝕜 E // Continuous q},
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, pF i (S y) ≤ C * pF i₀ y := by
    intro i
    let q' : Seminorm 𝕜 E := (i.val.comp F.subtype).comp πF.toLinearMap
    have hq'_cont : Continuous q' := i.property.comp (F.subtypeL.comp πF).continuous
    obtain ⟨M, hM⟩ := (hp_all.isVonNBounded_iff_seminorm_bddAbove.mp hΩ) ⟨q', hq'_cont⟩
    let K : ℝ := max M 0
    have hK : 0 ≤ K := le_max_right M 0
    refine ⟨K * ‖c‖, by positivity, ?_⟩
    refine seminorm_le_of_ball_lt_one (p := pF i₀) (r := (pF i).comp S.toLinearMap) hc1 hK
      fun y hy ↦ ?_
    have hy' : (y : E) ∈ p₀.ball 0 1 := (Seminorm.mem_ball_zero p₀).mpr hy
    exact (hM (mem_image_of_mem _ (mem_image_of_mem T hy'))).trans (le_max_left M 0)
  have : IsUniformAddGroup ↥F := F.toAddSubgroup.isUniformAddGroup
  obtain ⟨e, he⟩ := neumann_series_inverse_exists hpF i₀ S hp₀_contr hq_bound
  exact ⟨B, F, hBF, hBn, hBc, e, he⟩

/-- Corollary of `HasSCBS.exists_banach_complement_isUnit_sub` for a continuous linear operator
`T : E →L[𝕜] E` that is locally bounded. -/
theorem HasSCBS.exists_banach_complement_isUnit_sub_clm {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]
    [HasSCBS 𝕜 E] {T : E →L[𝕜] E} (hT : IsLocallyBoundedMap 𝕜 T) :
    ∃ (B F : Submodule 𝕜 E) (hBF : Submodule.IsTopCompl B F),
      IsNormableSpace 𝕜 B ∧ CompleteSpace B ∧
        ∃ e : F ≃L[𝕜] F, ∀ y : F,
          e y = y - F.projectionOntoL B hBF.symm (T (F.subtypeL y)) :=
  HasSCBS.exists_banach_complement_isUnit_sub (T := (T : E →ₗ[𝕜] E)) hT

end DjakovYurdakulZakharyuta
