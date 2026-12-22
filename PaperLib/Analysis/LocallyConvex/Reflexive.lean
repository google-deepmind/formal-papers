/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Analysis.LocallyConvex.SemiReflexive
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.DoubleDual
import TauCeti.Analysis.LocallyConvex.IsWeak
import TauCeti.Analysis.LocallyConvex.Polar
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.BanachAlaoglu
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Semireflexive and Reflexive Locally Convex Spaces

This module develops the duality theory of semireflexive and reflexive topological vector spaces
over nontrivially normed fields and `RCLike` fields (`ℝ` and `ℂ`), building on the canonical
semireflexivity class `LocallyConvex.IsSemiReflexive` from
`PaperLib.Analysis.LocallyConvex.SemiReflexive` and Mathlib's canonical evaluation map
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`:

1. **Dual equicontinuity and uniform convergence**: the equicontinuity predicate
   `WeakDual.isEquicontinuous` and its polar characterization
   `WeakDual.isEquicontinuous_iff_subset_polar`, relative weak-$*$ compactness of equicontinuous
   sets via TauCeti's Bourbaki–Alaoglu theorem `WeakDual.isCompact_polar_of_mem_nhds`
   (`WeakDual.isCompact_closure_of_isEquicontinuous`, `WeakDual.isCompact_of_isEquicontinuous`),
   uniform convergence on compact sets for equicontinuous families
   (`Equicontinuous.tendstoUniformlyOn_of_isCompact`) and on von Neumann bounded sets in Montel
   spaces (`MontelSpace.tendstoUniformlyOn_of_isVonNBounded`), and Banach–Steinhaus equicontinuity
   on barrelled spaces (`BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual`).
2. **Canonical bidual evaluation, `SemiReflexiveSpace`, and `ReflexiveSpace`**: injectivity of
   `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` under point separation
   (`StrongDual.injective_applyₗ_iff`), continuity on barrelled spaces (`TauCeti.continuous_applyₗ`
   / `TauCeti.strongEval`), open-mapping property on locally convex spaces when bijective
   (`StrongDual.isOpenMap_applyₗ_of_bijective`), the abbreviation `SemiReflexiveSpace 𝕜 E` for
   `LocallyConvex.IsSemiReflexive 𝕜 E`, and the class `ReflexiveSpace 𝕜 E` extending
   `LocallyConvex.IsSemiReflexive 𝕜 E` with `SemiReflexiveSpace.bidualEquiv` and
   `ReflexiveSpace.bidualStrongDualEquiv`.
3. **Strong-dual barrelledness and characterizations**: the strong dual of a semireflexive locally
   convex space is barrelled (`SemiReflexiveSpace.barrelledSpace_strongDual`); every reflexive
   locally convex space is barrelled (`ReflexiveSpace.barrelledSpace`); a Hausdorff locally convex
   space is reflexive iff it is semireflexive and barrelled
   (`reflexiveSpace_iff_semireflexiveSpace_and_barreled`), iff it is semireflexive and every
   `β(E', E)`-bounded set is equicontinuous; and a locally convex space is semireflexive iff every
   von Neumann bounded subset has weakly compact closure
   (`semiReflexiveSpace_iff_isCompact_closure_toWeakSpace`, factored through
   `LocallyConvex.isSemiReflexive_iff_weakCompact_bounded`), identifying `σ(E', E)` with
   `σ(E', E'')` (`SemiReflexiveSpace.weakDualEquiv`) and `τ(E', E)` with `β(E', E)`
   (`SemiReflexiveSpace.mackeyTopology_strongDual_eq`).
4. **Permanence, Montel/Hilbert/Banach criteria, and separation witnesses**: closed subspaces and
   weak spaces of semireflexive spaces are semireflexive; strong duals and closed Fréchet/Banach
   subspaces of reflexive spaces are reflexive; every Hausdorff barrelled Montel space, Hilbert
   space, finite-dimensional Hausdorff space, and `ℓᵖ` (`1 < p < ∞`) is reflexive; and explicit
   witnesses separate barrelled non-semireflexive spaces (`C₀(ℕ, ℝ)`, `ℓ¹(ℕ, ℝ)`) and
   semireflexive non-barrelled spaces (`(ℓ²(ℕ, ℝ), σ(ℓ², ℓ²))`) from reflexive spaces.

## Main declarations

- `WeakDual.isEquicontinuous`, `WeakDual.isEquicontinuous_iff_subset_polar`,
  `WeakDual.isCompact_closure_of_isEquicontinuous`, `WeakDual.isCompact_of_isEquicontinuous`,
  `Equicontinuous.tendstoUniformlyOn_of_isCompact`,
  `MontelSpace.tendstoUniformlyOn_of_isVonNBounded`,
  `BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual`,
  `BarrelledSpace.isVonNBounded_strongDual_iff_isEquicontinuous`
- `StrongDual.injective_applyₗ_iff`, `PaperLib.StrongDual.injective_applyₗ`,
  `StrongDual.isOpenMap_applyₗ_of_bijective`,
  `SemiReflexiveSpace`, `SemiReflexiveSpace.bidualEquiv`,
  `ReflexiveSpace`, `ReflexiveSpace.bidualStrongDualEquiv`
- `SemiReflexiveSpace.barrelledSpace_strongDual`, `SemiReflexiveSpace.barreled_of_semireflexive`,
  `ReflexiveSpace.barrelledSpace`, `reflexiveSpace_iff_semireflexiveSpace_and_barreled`,
  `reflexiveSpace_iff_isEquicontinuous_of_isVonNBounded_strongDual`,
  `SemiReflexiveSpace.isCompact_closure_toWeakSpace`,
  `semiReflexiveSpace_iff_isCompact_closure_toWeakSpace`,
  `SemiReflexiveSpace.isCompact_of_isClosed_convex_isVonNBounded`,
  `SemiReflexiveSpace.weakDualEquiv`, `SemiReflexiveSpace.mackeyTopology_strongDual_eq`
- `SemiReflexiveSpace.submodule_of_isClosed`, `SemiReflexiveSpace.weakSpace`,
  `ReflexiveSpace.strongDual`, `ReflexiveSpace.of_isMontel`, `ReflexiveSpace.submodule_of_isClosed`,
  `ReflexiveSpace.of_normedSpace_completeSpace`, `ReflexiveSpace.of_innerProductSpace`,
  `ReflexiveSpace.of_finiteDimensional`, `ReflexiveSpace.lp_of_one_lt`
- `reflexiveSpace_euclideanSpace_real_fin_two`, `reflexiveSpace_euclideanSpace_complex_fin_two`,
  `reflexiveSpace_lp_two_real`, `barrelledSpace_c0_real`, `not_semiReflexiveSpace_c0_real`,
  `not_reflexiveSpace_c0_real`, `barrelledSpace_lp_one_real`,
  `not_semiReflexiveSpace_lp_one_real`, `not_reflexiveSpace_lp_one_real`,
  `semiReflexiveSpace_weakSpace_lp_two_real`, `not_reflexiveSpace_weakSpace_lp_two_real`

## References

* Daniel Santacreu, Pablo Sevilla-Peris, *Transference of ergodic properties of operators via
  matrix actions*, arXiv:2605.25684 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder ENNReal Pointwise Uniformity ZeroAtInfty

/-! ### Private helper lemmas -/

private lemma isVonNBounded_closure_of_nhds {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (closure s) := by
  intro V hV
  obtain ⟨W, hW₁, hW₂, hW₃⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨r, hr_pos, hr⟩ := (hs hW₁).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  exact (closure_minimal (hr c hc)
    (isClosedMap_smul_of_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hr_pos hc)) W hW₂)).trans
    (smul_set_mono hW₃)

private lemma strongDual_ball_mem_nhds_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    {f : StrongDual 𝕜 E | ∀ x ∈ B, f x ∈ Metric.ball (0 : 𝕜) 1} ∈ 𝓝 (0 : StrongDual 𝕜 E) :=
  ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem (i := (B, Metric.ball (0 : 𝕜) 1))
    ⟨hB, Metric.ball_mem_nhds (0 : 𝕜) one_pos⟩

private lemma strongDual_polar_mem_nhds_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    StrongDual.polar 𝕜 B ∈ 𝓝 (0 : StrongDual 𝕜 E) := by
  refine mem_of_superset (strongDual_ball_mem_nhds_zero hB) fun φ hφ x hx ↦ ?_
  have hmem : φ x ∈ Metric.ball (0 : 𝕜) 1 := hφ x hx
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact hmem.le

/-! ### Section 1: Dual equicontinuity and uniform convergence -/

section AlaogluAndEquicontinuity

namespace WeakDual

section EquicontinuousDef

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset `H ⊆ WeakDual 𝕜 E` is **equicontinuous** if the evaluation family
`fun (φ : H) (x : E) ↦ φ x` is equicontinuous on `E`. -/
def isEquicontinuous (H : Set (WeakDual 𝕜 E)) : Prop :=
  Equicontinuous (fun (φ : H) (x : E) ↦ (φ : WeakDual 𝕜 E) x)

/-- Definitional unfolding of `WeakDual.isEquicontinuous`. -/
theorem isEquicontinuous_def (H : Set (WeakDual 𝕜 E)) :
    isEquicontinuous H = Equicontinuous (fun (φ : H) (x : E) ↦ (φ : WeakDual 𝕜 E) x) := by rfl

/-- Equivalence characterization of `WeakDual.isEquicontinuous`. -/
@[simp, grind =]
theorem isEquicontinuous_iff {H : Set (WeakDual 𝕜 E)} :
    isEquicontinuous H ↔ Equicontinuous (fun (φ : H) (x : E) ↦ (φ : WeakDual 𝕜 E) x) := by rfl

/-- Every subset of an equicontinuous subset of `WeakDual 𝕜 E` is equicontinuous. -/
theorem isEquicontinuous.subset {H₁ H₂ : Set (WeakDual 𝕜 E)} (hH₂ : isEquicontinuous H₂)
    (hsub : H₁ ⊆ H₂) : isEquicontinuous H₁ :=
  hH₂.comp (Subtype.map id hsub)

end EquicontinuousDef

section EquicontinuousPolar

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- A subset `H ⊆ WeakDual 𝕜 E` is equicontinuous if and only if it is contained in
`WeakDual.polar 𝕜 U` for some `0`-neighborhood `U ∈ 𝓝 (0 : E)`. -/
theorem isEquicontinuous_iff_subset_polar {H : Set (WeakDual 𝕜 E)} :
    isEquicontinuous H ↔ ∃ U ∈ 𝓝 (0 : E), H ⊆ WeakDual.polar 𝕜 U := by
  constructor
  · intro heq
    have h0 := Metric.equicontinuousAt_iff_right.mp (heq 0) 1 one_pos
    refine ⟨{x : E | ∀ φ : H, ‖(φ : WeakDual 𝕜 E) x‖ ≤ 1}, ?_, fun φ hφ x hx ↦ hx ⟨φ, hφ⟩⟩
    filter_upwards [h0] with x hx φ
    have hx' := hx φ
    rw [map_zero, dist_zero_left] at hx'
    exact hx'.le
  · rintro ⟨U, hU, hHU⟩ x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
    have hV : (fun x ↦ x₀ + x) '' (c • U) ∈ 𝓝 x₀ := by
      rw [← map_add_left_nhds_zero]
      exact image_mem_map ((set_smul_mem_nhds_zero_iff hc_ne).mpr hU)
    filter_upwards [hV] with x hx φ
    rcases hx with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    dsimp only
    rw [map_add, dist_eq_norm, sub_add_cancel_left, norm_neg, map_smul, norm_smul]
    exact (mul_le_of_le_one_right hc0.le (hHU φ.property u hu)).trans_lt hcε

/-- The polar `WeakDual.polar 𝕜 U` of any `0`-neighborhood `U ∈ 𝓝 (0 : E)` is equicontinuous. -/
theorem isEquicontinuous_polar_nhds {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    isEquicontinuous (WeakDual.polar 𝕜 U) :=
  isEquicontinuous_iff_subset_polar.mpr ⟨U, hU, Subset.rfl⟩

/-- The weak-$*$ closure of an equicontinuous subset of `WeakDual 𝕜 E` is equicontinuous. -/
theorem isEquicontinuous.closure {H : Set (WeakDual 𝕜 E)} (hH : isEquicontinuous H) :
    isEquicontinuous (closure H) := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_subset_polar.mp hH
  exact (isEquicontinuous_polar_nhds hU).subset (closure_minimal hHU (WeakDual.isClosed_polar 𝕜 U))

/-- Every equicontinuous subset of `WeakDual 𝕜 E` is von Neumann bounded in `WeakDual 𝕜 E`. -/
theorem isEquicontinuous.isVonNBounded {H : Set (WeakDual 𝕜 E)} (hH : isEquicontinuous H) :
    Bornology.IsVonNBounded 𝕜 H := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_subset_polar.mp hH
  have := WeakDual.isWeak (𝕜 := 𝕜) (E := E)
  rw [LinearMap.IsWeak.isVonNBounded_iff (WeakDual.pairing 𝕜 E)]
  intro x
  obtain ⟨r, _, hr⟩ := (absorbent_nhds_zero (𝕜 := 𝕜) hU x).exists_pos
  obtain ⟨c, hc_lt⟩ := NormedField.exists_lt_norm 𝕜 r
  obtain ⟨u, hu, hxu⟩ := hr c hc_lt.le (mem_singleton x)
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  change ‖φ x‖ ≤ ‖c‖
  rw [← hxu, map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hHU hφ u hu)

/-- If `StrongDual.toWeakDual '' H` is equicontinuous, then `H` is von Neumann bounded in
`StrongDual 𝕜 E`. -/
theorem isEquicontinuous.isVonNBounded_strongDual {H : Set (StrongDual 𝕜 E)}
    (hH : isEquicontinuous (StrongDual.toWeakDual '' H)) : Bornology.IsVonNBounded 𝕜 H := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_subset_polar.mp hH
  refine (StrongDual.isVonNBounded_polar hU).subset fun φ hφ ↦ ?_
  exact hHU (mem_image_of_mem StrongDual.toWeakDual hφ)

end EquicontinuousPolar

section EquicontinuousCompact

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Every equicontinuous subset `H ⊆ WeakDual 𝕜 E` is relatively compact in `WeakDual 𝕜 E`. -/
theorem isCompact_closure_of_isEquicontinuous {H : Set (WeakDual 𝕜 E)}
    (hH : isEquicontinuous H) : IsCompact (closure H) := by
  obtain ⟨U, hU, hHU⟩ := isEquicontinuous_iff_subset_polar.mp hH
  exact (WeakDual.isCompact_polar_of_mem_nhds hU).of_isClosed_subset isClosed_closure
    (closure_minimal hHU (WeakDual.isClosed_polar 𝕜 U))

/-- Every weak-$*$ closed equicontinuous subset `H ⊆ WeakDual 𝕜 E` is compact in `WeakDual 𝕜 E`. -/
theorem isCompact_of_isEquicontinuous {H : Set (WeakDual 𝕜 E)} (hH : isEquicontinuous H)
    (hH_closed : IsClosed H) : IsCompact H := by
  rw [← hH_closed.closure_eq]
  exact isCompact_closure_of_isEquicontinuous hH

/-- An equicontinuous subset `H ⊆ WeakDual 𝕜 E` is compact if and only if it is weak-$*$ closed. -/
theorem isCompact_iff_isClosed_of_isEquicontinuous {H : Set (WeakDual 𝕜 E)}
    (hH : isEquicontinuous H) : IsCompact H ↔ IsClosed H :=
  have : T2Space (WeakDual 𝕜 E) := inferInstance
  ⟨IsCompact.isClosed, isCompact_of_isEquicontinuous hH⟩

end EquicontinuousCompact

end WeakDual

section UniformConvergenceAndBanachSteinhaus

/-- On any compact set `K ⊆ X`, an equicontinuous family `F : ι → X → α` that converges pointwise
along a filter `l` to `f` converges uniformly on `K` along `l` (`TendstoUniformlyOn`). -/
theorem _root_.Equicontinuous.tendstoUniformlyOn_of_isCompact {ι X α : Type*}
    [TopologicalSpace X] [UniformSpace α] {F : ι → X → α} (hF : Equicontinuous F)
    {K : Set X} (hK : IsCompact K) {l : Filter ι} {f : X → α}
    (hpt : ∀ x ∈ K, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hFK : Equicontinuous (fun i (x : K) ↦ F i x) := by
    rw [equicontinuous_iff_continuous] at hF ⊢
    exact hF.comp continuous_subtypeVal
  have hpi : Tendsto (fun i (x : K) ↦ F i x) l (𝓝 (f ∘ (↑))) :=
    tendsto_pi_nhds.mpr fun x ↦ hpt x x.property
  have hunif : Tendsto (UniformFun.ofFun ∘ fun i (x : K) ↦ F i x) l
      (𝓝 (UniformFun.ofFun (f ∘ (↑)))) :=
    (hFK.tendsto_uniformFun_iff_pi l (f ∘ (↑))).mpr hpi
  rw [UniformFun.tendsto_iff_tendstoUniformly] at hunif
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hunif

/-- In a Montel space `E` over `[NontriviallyNormedField 𝕜]`, an equicontinuous family
`F : ι → E → α` converging pointwise on `E` along `l` to `f` converges uniformly on every von
Neumann bounded subset `B ⊆ E`. -/
theorem MontelSpace.tendstoUniformlyOn_of_isVonNBounded {ι 𝕜 E α : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [MontelSpace 𝕜 E] [UniformSpace α]
    {F : ι → E → α} (hF : Equicontinuous F) {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B)
    {l : Filter ι} {f : E → α} (hpt : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l B := by
  have hK : IsCompact (closure B) :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure
      (isVonNBounded_closure_of_nhds hB)
  exact (hF.tendstoUniformlyOn_of_isCompact hK fun x _ ↦ hpt x).mono subset_closure

/-- On a Montel space `E`, weak-$*$ convergence of an equicontinuous family in `StrongDual 𝕜 E`
implies convergence in the strong dual topology `β(E', E)`. -/
theorem MontelSpace.tendsto_strongDual_of_tendsto_weakDual {ι 𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [MontelSpace 𝕜 E]
    {F : ι → StrongDual 𝕜 E} (hF : Equicontinuous (fun i (x : E) ↦ F i x))
    {l : Filter ι} {φ₀ : StrongDual 𝕜 E}
    (hconv : Tendsto (fun i ↦ StrongDual.toWeakDual (F i)) l (𝓝 (StrongDual.toWeakDual φ₀))) :
    Tendsto F l (𝓝 φ₀) := by
  have hpt : ∀ x : E, Tendsto (fun i ↦ F i x) l (𝓝 (φ₀ x)) := fun x ↦
    (WeakDual.continuous_eval continuous_id x).tendsto (StrongDual.toWeakDual φ₀) |>.comp hconv
  rw [← tendsto_sub_nhds_zero_iff]
  refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr fun ⟨B, V⟩ ⟨hB, hV⟩ ↦ ?_
  have hunif : TendstoUniformlyOn (fun i (x : E) ↦ F i x) (fun x ↦ φ₀ x) l B :=
    MontelSpace.tendstoUniformlyOn_of_isVonNBounded hF hB hpt
  have hent : {p : 𝕜 × 𝕜 | p.2 - p.1 ∈ V} ∈ 𝓤 𝕜 :=
    (uniformity_eq_comap_nhds_zero 𝕜 ▸ preimage_mem_comap hV : )
  filter_upwards [hunif _ hent] with i hi x hx
  exact hi x hx

/-- **Banach–Steinhaus Theorem** on barrelled spaces: every `σ(E', E)`-bounded subset of
`WeakDual 𝕜 E` is equicontinuous. -/
theorem BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    {H : Set (WeakDual 𝕜 E)} (hH : Bornology.IsVonNBounded 𝕜 H) :
    WeakDual.isEquicontinuous H := by
  have := WeakDual.isWeak (𝕜 := 𝕜) (E := E)
  rw [LinearMap.IsWeak.isVonNBounded_iff (WeakDual.pairing 𝕜 E)] at hH
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hpt : ∀ x : E, Bornology.IsVonNBounded 𝕜
      (Set.range fun φ : H ↦ (φ.val.toStrongDual : E →L[𝕜] 𝕜) x) := fun x ↦ by
    obtain ⟨M, hM⟩ := hH x
    refine (NormedSpace.isVonNBounded_iff 𝕜).mpr (isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩)
    rintro _ ⟨⟨φ, hφ⟩, rfl⟩
    exact hM (mem_image_of_mem _ hφ)
  exact (PolynormableSpace.banach_steinhaus (𝓕 :=
      fun φ : H ↦ φ.val.toStrongDual) hpt).equicontinuous

/-- On a barrelled space `E`, `σ(E', E)`-boundedness and equicontinuity coincide for subsets of
`WeakDual 𝕜 E`. -/
theorem BarrelledSpace.isVonNBounded_weakDual_iff_isEquicontinuous {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    {H : Set (WeakDual 𝕜 E)} :
    Bornology.IsVonNBounded 𝕜 H ↔ WeakDual.isEquicontinuous H :=
  ⟨BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual,
    WeakDual.isEquicontinuous.isVonNBounded⟩

/-- On a barrelled space `E`, `β(E', E)`-boundedness and equicontinuity coincide for subsets of
`StrongDual 𝕜 E`. -/
theorem BarrelledSpace.isVonNBounded_strongDual_iff_isEquicontinuous {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    {H : Set (StrongDual 𝕜 E)} :
    Bornology.IsVonNBounded 𝕜 H ↔ WeakDual.isEquicontinuous (StrongDual.toWeakDual '' H) := by
  refine ⟨fun hH ↦ BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual ?_,
    WeakDual.isEquicontinuous.isVonNBounded_strongDual⟩
  have := WeakDual.isWeak (𝕜 := 𝕜) (E := E)
  rw [LinearMap.IsWeak.isVonNBounded_iff (WeakDual.pairing 𝕜 E)]
  intro x
  have hb := ContinuousLinearMap.isVonNBounded_image2_apply hH (isVonNBounded_singleton x)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hb)
  refine ⟨C, ?_⟩
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact hC (φ x) ⟨φ, hφ, x, mem_singleton x, rfl⟩

/-- On a barrelled space over `[NontriviallyNormedField 𝕜] [ProperSpace 𝕜]`, every
`σ(E', E)`-bounded subset of `WeakDual 𝕜 E` has compact weak-$*$ closure. -/
theorem BarrelledSpace.isCompact_closure_weakDual_of_isVonNBounded {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
    {H : Set (WeakDual 𝕜 E)} (hH : Bornology.IsVonNBounded 𝕜 H) :
    IsCompact (closure H) :=
  WeakDual.isCompact_closure_of_isEquicontinuous
    (BarrelledSpace.isEquicontinuous_of_isVonNBounded_weakDual hH)

end UniformConvergenceAndBanachSteinhaus

end AlaogluAndEquicontinuity

/-! ### Section 2: Canonical bidual evaluation, `SemiReflexiveSpace`, and `ReflexiveSpace` -/

section CanonicalEvalAndClasses

section CanonicalEval

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- Canonical bidual evaluation `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` is injective if and
only if `SeparatingDual 𝕜 E` holds. -/
theorem StrongDual.injective_applyₗ_iff :
    Function.Injective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ↔ SeparatingDual 𝕜 E := by
  rw [injective_iff_map_eq_zero, separatingDual_def]
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.applyₗ_apply_apply, zero_apply]
  exact ⟨fun h x hx ↦ by_contra fun hnot ↦ hx (h x (by simpa using hnot)),
    fun h x hx ↦ by_contra fun hx0 ↦ let ⟨f, hf⟩ := h x hx0; hf (hx f)⟩

/-- When `SeparatingDual 𝕜 E` holds, canonical bidual evaluation
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` is injective. -/
theorem _root_.PaperLib.StrongDual.injective_applyₗ [SeparatingDual 𝕜 E] :
    Function.Injective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  StrongDual.injective_applyₗ_iff.mpr inferInstance

end CanonicalEval

section CanonicalEvalTopology

/-- On any `T1` locally convex space over `[RCLike 𝕜]`, canonical bidual evaluation
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` is injective. -/
theorem StrongDual.injective_applyₗ_of_locallyConvex {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] :
    Function.Injective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  PaperLib.StrongDual.injective_applyₗ

/-- In any locally convex space `E` over `[RCLike 𝕜]`, if canonical bidual evaluation
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` is bijective, then it is an open mapping onto
`StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
theorem StrongDual.isOpenMap_applyₗ_of_bijective {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E]
    (hbij : Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))) :
    IsOpenMap (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) := by
  let e : E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)) hbij
  suffices hcont : Continuous e.symm from
    IsOpenMap.of_inverse hcont (fun Φ ↦ e.right_inv Φ) (fun x ↦ e.left_inv x)
  refine continuous_of_continuousAt_zero e.symm ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := TauCeti.comap_applyₗ_le_nhds_zero (E := E) 𝕜 hU
  rw [Filter.mem_map]
  refine mem_of_superset hV fun Φ hΦ ↦ hVU ?_
  simpa only [mem_preimage] using show (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
    E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) (e.symm Φ) ∈ V by
    simpa [e] using hΦ

end CanonicalEvalTopology

section ClassDefs

/-- A topological vector space `E` over `𝕜` is **semireflexive** (`SemiReflexiveSpace 𝕜 E`) if the
canonical evaluation map
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` is
surjective. Abbreviation for `LocallyConvex.IsSemiReflexive 𝕜 E`. -/
abbrev SemiReflexiveSpace (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] : Prop :=
  LocallyConvex.IsSemiReflexive 𝕜 E

/-- Every strongly continuous linear functional on `StrongDual 𝕜 E` is evaluation at a vector of
`E`. -/
theorem SemiReflexiveSpace.surjective_canonicalEval {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [SemiReflexiveSpace 𝕜 E] :
    Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  LocallyConvex.IsSemiReflexive.surjective_canonicalEval

/-- Definitional unfolding of `SemiReflexiveSpace`. -/
theorem semiReflexiveSpace_def (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    SemiReflexiveSpace 𝕜 E =
      Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
        E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  propext ⟨fun h ↦ h.surjective_canonicalEval, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `SemiReflexiveSpace`. -/
@[grind =]
theorem semiReflexiveSpace_iff {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    SemiReflexiveSpace 𝕜 E ↔
      Function.Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
        E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ⟨fun h ↦ h.surjective_canonicalEval, fun h ↦ ⟨h⟩⟩

/-- A topological vector space `E` over `𝕜` is **reflexive** (`ReflexiveSpace 𝕜 E`) if it is
semireflexive (`LocallyConvex.IsSemiReflexive 𝕜 E`) and the canonical evaluation map
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` is
injective, continuous, and an open mapping (equivalently, a topological linear isomorphism). -/
class ReflexiveSpace (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] : Prop
    extends LocallyConvex.IsSemiReflexive 𝕜 E where
  /-- The canonical evaluation map `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is injective. -/
  injective_canonicalEval :
    Function.Injective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  /-- The canonical evaluation map `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is continuous. -/
  continuous_canonicalEval :
    Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  /-- The canonical evaluation map `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is an open mapping. -/
  isOpenMap_canonicalEval :
    IsOpenMap (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))

/-- The canonical evaluation map `E → StrongDual 𝕜 (StrongDual 𝕜 E)` is bijective for a reflexive
space. -/
theorem ReflexiveSpace.bijective_canonicalEval {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [ReflexiveSpace 𝕜 E] :
    Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ⟨ReflexiveSpace.injective_canonicalEval, LocallyConvex.IsSemiReflexive.surjective_canonicalEval⟩

/-- Every reflexive topological vector space is semireflexive. -/
theorem ReflexiveSpace.toSemiReflexiveSpace {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [ReflexiveSpace 𝕜 E] : SemiReflexiveSpace 𝕜 E :=
  inferInstance

/-- Definitional unfolding of `ReflexiveSpace`. -/
theorem reflexiveSpace_def (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    ReflexiveSpace 𝕜 E =
      (Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ∧
        Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ∧
        IsOpenMap (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))) :=
  propext
    ⟨fun h ↦ ⟨h.bijective_canonicalEval, h.continuous_canonicalEval, h.isOpenMap_canonicalEval⟩,
      fun ⟨h1, h2, h3⟩ ↦
        { toIsSemiReflexive := ⟨h1.2⟩
          injective_canonicalEval := h1.1
          continuous_canonicalEval := h2
          isOpenMap_canonicalEval := h3 }⟩

/-- Equivalence characterization of `ReflexiveSpace`. -/
@[grind =]
theorem reflexiveSpace_iff {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    ReflexiveSpace 𝕜 E ↔
      Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ∧
        Continuous (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ∧
        IsOpenMap (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ⟨fun h ↦ ⟨h.bijective_canonicalEval, h.continuous_canonicalEval, h.isOpenMap_canonicalEval⟩,
    fun ⟨h1, h2, h3⟩ ↦
      { toIsSemiReflexive := ⟨h1.2⟩
        injective_canonicalEval := h1.1
        continuous_canonicalEval := h2
        isOpenMap_canonicalEval := h3 }⟩

end ClassDefs

section EquivsAndBasicProps

section ExplicitEquivs

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- Canonical linear isomorphism `E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` for a semireflexive
space with separating dual. -/
noncomputable def SemiReflexiveSpace.bidualEquiv [SeparatingDual 𝕜 E] [SemiReflexiveSpace 𝕜 E] :
    E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearEquiv.ofBijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜))
    ⟨PaperLib.StrongDual.injective_applyₗ, SemiReflexiveSpace.surjective_canonicalEval⟩

/-- Canonical topological linear isomorphism `E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` for a
reflexive space. -/
noncomputable def ReflexiveSpace.bidualStrongDualEquiv [ReflexiveSpace 𝕜 E] :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  let e := LinearEquiv.ofBijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    ReflexiveSpace.bijective_canonicalEval
  { toLinearEquiv := e
    continuous_toFun := ReflexiveSpace.continuous_canonicalEval
    continuous_invFun := by
      have hq : Topology.IsQuotientMap (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
          E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
        ReflexiveSpace.isOpenMap_canonicalEval.isQuotientMap
          ReflexiveSpace.continuous_canonicalEval ReflexiveSpace.bijective_canonicalEval.2
      rw [hq.continuous_iff]
      convert continuous_id
      ext x
      exact e.left_inv x }

end ExplicitEquivs

section BasicProps

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- In a semireflexive space with separating dual, canonical bidual evaluation
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` is bijective. -/
theorem SemiReflexiveSpace.canonicalEval_bijective [SeparatingDual 𝕜 E] [SemiReflexiveSpace 𝕜 E] :
    Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
  ⟨PaperLib.StrongDual.injective_applyₗ, SemiReflexiveSpace.surjective_canonicalEval⟩

/-- Application of `SemiReflexiveSpace.bidualEquiv`. -/
@[simp, grind =]
theorem SemiReflexiveSpace.bidualEquiv_apply [SeparatingDual 𝕜 E] [SemiReflexiveSpace 𝕜 E]
    (x : E) (φ : StrongDual 𝕜 E) : SemiReflexiveSpace.bidualEquiv 𝕜 E x φ = φ x := by rfl

/-- Evaluation of `φ` on `(SemiReflexiveSpace.bidualEquiv 𝕜 E).symm Φ` recovers `Φ φ`. -/
theorem SemiReflexiveSpace.bidualEquiv_symm_apply_apply [SeparatingDual 𝕜 E]
    [SemiReflexiveSpace 𝕜 E] (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    φ ((SemiReflexiveSpace.bidualEquiv 𝕜 E).symm Φ) = Φ φ := by
  simpa only [← SemiReflexiveSpace.bidualEquiv_apply] using
    DFunLike.congr_fun ((SemiReflexiveSpace.bidualEquiv 𝕜 E).apply_symm_apply Φ) φ

/-- Application of `ReflexiveSpace.bidualStrongDualEquiv`. -/
@[simp, grind =]
theorem ReflexiveSpace.bidualStrongDualEquiv_apply [ReflexiveSpace 𝕜 E]
    (x : E) (φ : StrongDual 𝕜 E) : ReflexiveSpace.bidualStrongDualEquiv 𝕜 E x φ = φ x := by rfl

/-- Evaluation of `φ` on `(ReflexiveSpace.bidualStrongDualEquiv 𝕜 E).symm Φ` recovers `Φ φ`. -/
theorem ReflexiveSpace.bidualStrongDualEquiv_symm_apply_apply [ReflexiveSpace 𝕜 E]
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    φ ((ReflexiveSpace.bidualStrongDualEquiv 𝕜 E).symm Φ) = Φ φ := by
  simpa only [← ReflexiveSpace.bidualStrongDualEquiv_apply] using
    DFunLike.congr_fun ((ReflexiveSpace.bidualStrongDualEquiv 𝕜 E).apply_symm_apply Φ) φ

/-- Constructor for `ReflexiveSpace 𝕜 E` from a topological linear equivalence
`e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` agreeing with canonical evaluation. -/
theorem ReflexiveSpace.of_continuousLinearEquiv
    (e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (he : ∀ x : E, e x = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x) :
    ReflexiveSpace 𝕜 E :=
  have heq : ((ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) : E → StrongDual 𝕜 (StrongDual 𝕜 E)) = e :=
    funext fun x ↦ (he x).symm
  reflexiveSpace_iff.mpr ⟨heq ▸ e.bijective, heq ▸ e.continuous, heq ▸ e.toHomeomorph.isOpenMap⟩

/-- A topological vector space `E` over `𝕜` is reflexive if and only if there exists a continuous
linear equivalence `E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` agreeing with canonical evaluation. -/
theorem reflexiveSpace_iff_exists_continuousLinearEquiv :
    ReflexiveSpace 𝕜 E ↔
      ∃ e : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E),
        ∀ x : E, e x = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x :=
  ⟨fun _ ↦ ⟨ReflexiveSpace.bidualStrongDualEquiv 𝕜 E, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩,
    fun ⟨e, he⟩ ↦ ReflexiveSpace.of_continuousLinearEquiv e he⟩

end BasicProps

/-- Every reflexive topological vector space over a `NontriviallyNormedField` is Hausdorff. -/
theorem ReflexiveSpace.t2Space {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [ReflexiveSpace 𝕜 E] : T2Space E :=
  T2Space.of_injective_continuous (ReflexiveSpace.bijective_canonicalEval (𝕜 := 𝕜) (E := E)).1
    ReflexiveSpace.continuous_canonicalEval

end EquivsAndBasicProps

end CanonicalEvalAndClasses

/-! ### Section 3: Strong-dual barrelledness and characterizations of reflexivity -/

section BarrellednessAndCharacterizations

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Bourbaki–Schaefer Theorem**: the strong dual `StrongDual 𝕜 E` of a semireflexive locally
convex space `E` over `𝕜` (`ℝ` or `ℂ`) is barrelled. -/
theorem SemiReflexiveSpace.barrelledSpace_strongDual [SemiReflexiveSpace 𝕜 E] :
    BarrelledSpace 𝕜 (StrongDual 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds (𝕜 := 𝕜)]
  intro T hT
  let B : Set E := {x : E | ∀ φ ∈ T, ‖φ x‖ ≤ 1}
  have hB_bdd : Bornology.IsVonNBounded 𝕜 B := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)]
    intro φ
    obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent φ).exists_pos
    rw [isBounded_iff_forall_norm_le]
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ψ, hψ, hφψ⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton φ)
    have hφ_eq : φ = (r : 𝕜) • ψ := ((RCLike.real_smul_eq_coe_smul r ψ).symm.trans hφψ).symm
    rw [hφ_eq, smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    exact mul_le_of_le_one_right hr_pos.le (hx ψ hψ)
  have hpol_sub : StrongDual.polar 𝕜 B ⊆ T := by
    intro φ hφ
    have hbip : φ ∈ (topDualPairing 𝕜 (StrongDual 𝕜 E)).polar (StrongDual.polar 𝕜 T) := by
      intro Φ hΦ
      obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E) Φ
      have hxB : x ∈ B := fun ψ hψ ↦ by
        have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) T).mp hΦ ψ hψ
        rwa [← hx, ContinuousLinearMap.applyₗ_apply_apply] at h1
      change ‖Φ φ‖ ≤ 1
      rw [← hx, ContinuousLinearMap.applyₗ_apply_apply]
      exact (StrongDual.mem_polar_iff (𝕜 := 𝕜) B).mp hφ x hxB
    rw [hT.absConvex.bipolar_eq_closure hT.nonempty, hT.isClosed.closure_eq] at hbip
    exact hbip
  exact mem_of_superset (strongDual_polar_mem_nhds_zero hB_bdd) hpol_sub

/-- Alias for `SemiReflexiveSpace.barrelledSpace_strongDual`. -/
alias SemiReflexiveSpace.barreled_of_semireflexive := SemiReflexiveSpace.barrelledSpace_strongDual

/-- Every reflexive locally convex space over `𝕜` (`ℝ` or `ℂ`) is barrelled. -/
theorem ReflexiveSpace.barrelledSpace [ReflexiveSpace 𝕜 E] : BarrelledSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds (𝕜 := 𝕜)]
  intro T hT
  have hpol_pt : ∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' StrongDual.polar 𝕜 T) := by
    intro x
    obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent x).exists_pos
    refine ⟨r, forall_mem_image.mpr fun φ hφ ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton x)
    have hx_eq : x = (r : 𝕜) • y := ((RCLike.real_smul_eq_coe_smul r y).symm.trans hxy).symm
    rw [hx_eq, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    exact mul_le_of_le_one_right hr_pos.le (hφ y hy)
  have hpol_bdd : Bornology.IsVonNBounded 𝕜 (StrongDual.polar 𝕜 T) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜) (E := StrongDual 𝕜 E)]
    intro Φ
    obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E) Φ
    obtain ⟨M, hM⟩ := hpol_pt x
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← hx, ContinuousLinearMap.applyₗ_apply_apply]
    exact hM (mem_image_of_mem _ hφ)
  have hpre : (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) ⁻¹'
      {Φ : StrongDual 𝕜 (StrongDual 𝕜 E) |
        ∀ φ ∈ StrongDual.polar 𝕜 T, Φ φ ∈ Metric.ball (0 : 𝕜) 1} ∈ 𝓝 (0 : E) := by
    have hcont := ReflexiveSpace.continuous_canonicalEval (𝕜 := 𝕜) (E := E)
    rw [continuous_iff_continuousAt] at hcont
    exact (hcont 0).preimage_mem_nhds
      (by simpa only [map_zero] using strongDual_ball_mem_nhds_zero hpol_bdd)
  refine mem_of_superset hpre fun x hx ↦ ?_
  have hbip : x ∈ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) := fun φ hφ ↦ by
    have hx' := hx φ hφ
    rw [ContinuousLinearMap.applyₗ_apply_apply, Metric.mem_ball, dist_zero_right] at hx'
    exact hx'.le
  rwa [hT.absConvex.bipolar_eq_closure hT.nonempty, hT.isClosed.closure_eq] at hbip

/-- Alias for `ReflexiveSpace.barrelledSpace`. -/
alias ReflexiveSpace.toBarrelledSpace := ReflexiveSpace.barrelledSpace

/-- **Characterization of Reflexive Spaces**: a Hausdorff locally convex space `E` over `𝕜`
(`ℝ` or `ℂ`) is reflexive if and only if it is semireflexive and barrelled. -/
theorem reflexiveSpace_iff_semireflexiveSpace_and_barreled [T2Space E] :
    ReflexiveSpace 𝕜 E ↔ SemiReflexiveSpace 𝕜 E ∧ BarrelledSpace 𝕜 E := by
  refine ⟨fun h ↦ ⟨h.toSemiReflexiveSpace, h.barrelledSpace⟩, ?_⟩
  rintro ⟨_, _⟩
  have hbij : Function.Bijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    ⟨StrongDual.injective_applyₗ_of_locallyConvex,
      SemiReflexiveSpace.surjective_canonicalEval⟩
  exact reflexiveSpace_iff.mpr ⟨hbij, TauCeti.continuous_applyₗ,
    StrongDual.isOpenMap_applyₗ_of_bijective hbij⟩

/-- A Hausdorff locally convex space `E` over `𝕜` is reflexive if and only if it is semireflexive
and every `β(E', E)`-bounded subset of `StrongDual 𝕜 E` is equicontinuous. -/
theorem reflexiveSpace_iff_isEquicontinuous_of_isVonNBounded_strongDual [T2Space E] :
    ReflexiveSpace 𝕜 E ↔
      SemiReflexiveSpace 𝕜 E ∧
        ∀ H : Set (StrongDual 𝕜 E),
          Bornology.IsVonNBounded 𝕜 H → WeakDual.isEquicontinuous (StrongDual.toWeakDual '' H) := by
  rw [reflexiveSpace_iff_semireflexiveSpace_and_barreled]
  refine and_congr_right fun hsemi ↦ ⟨fun hbar H hH ↦
    BarrelledSpace.isVonNBounded_strongDual_iff_isEquicontinuous.mp hH, fun heq ↦ ?_⟩
  rw [barrelledSpace_iff_polar_of_pointwise_bddAbove (𝕜 := 𝕜)]
  intro H hH
  have hH_bdd : Bornology.IsVonNBounded 𝕜 H := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜) (E := StrongDual 𝕜 E)]
    intro Φ
    obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E) Φ
    obtain ⟨M, hM⟩ := hH x
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← hx, ContinuousLinearMap.applyₗ_apply_apply]
    exact hM (mem_image_of_mem _ hφ)
  obtain ⟨U, hU, hHU⟩ := WeakDual.isEquicontinuous_iff_subset_polar.mp (heq H hH_bdd)
  exact ⟨U, hU, fun φ hφ ↦ hHU (mem_image_of_mem StrongDual.toWeakDual hφ)⟩

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] in
/-- In a semireflexive locally convex space `E`, every von Neumann bounded subset has weakly compact
closure in `WeakSpace 𝕜 E`. -/
theorem SemiReflexiveSpace.isCompact_closure_toWeakSpace [SemiReflexiveSpace 𝕜 E]
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    IsCompact (closure (toWeakSpace 𝕜 E '' B)) :=
  LocallyConvex.IsSemiReflexive.isCompact_closure_toWeakSpace hB

omit [IsTopologicalAddGroup E] in
/-- **Characterization of Semireflexive Spaces**: a locally convex space `E` over `𝕜` (`ℝ` or `ℂ`)
is semireflexive if and only if every von Neumann bounded subset `B ⊆ E` has compact closure in
`WeakSpace 𝕜 E`. -/
theorem semiReflexiveSpace_iff_isCompact_closure_toWeakSpace :
    SemiReflexiveSpace 𝕜 E ↔
      ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → IsCompact (closure (toWeakSpace 𝕜 E '' B)) :=
  LocallyConvex.isSemiReflexive_iff_weakCompact_bounded

/-- A Hausdorff locally convex space `E` over `𝕜` is reflexive if and only if it is barrelled and
every von Neumann bounded subset has weakly compact closure in `WeakSpace 𝕜 E`. -/
theorem reflexiveSpace_iff_barrelledSpace_and_isCompact_closure_toWeakSpace [T2Space E] :
    ReflexiveSpace 𝕜 E ↔
      BarrelledSpace 𝕜 E ∧
        ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → IsCompact (closure (toWeakSpace 𝕜 E '' B)) := by
  rw [reflexiveSpace_iff_semireflexiveSpace_and_barreled,
    semiReflexiveSpace_iff_isCompact_closure_toWeakSpace, and_comm]

/-- In a semireflexive locally convex space `E`, every closed `ℝ`-convex von Neumann bounded subset
is compact in `WeakSpace 𝕜 E`. -/
theorem SemiReflexiveSpace.isCompact_of_isClosed_convex_isVonNBounded [SemiReflexiveSpace 𝕜 E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsVonNBounded 𝕜 K) : IsCompact (toWeakSpace 𝕜 E '' K) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hweak_closed : IsClosed (toWeakSpace 𝕜 E '' K) :=
    closure_eq_iff_isClosed.mp
      ((Convex.toWeakSpace_closure 𝕜 hK_conv).symm.trans (congr_arg _ hK_closed.closure_eq))
  rw [← hweak_closed.closure_eq]
  exact SemiReflexiveSpace.isCompact_closure_toWeakSpace hK_bdd

end BarrellednessAndCharacterizations

/-- In a semireflexive space `E`, the weak-$*$ topology `σ(E', E)` (`WeakDual 𝕜 E`) coincides with
the weak topology `σ(E', E'')` (`WeakSpace 𝕜 (StrongDual 𝕜 E)`). -/
noncomputable def SemiReflexiveSpace.weakDualEquiv (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] [SemiReflexiveSpace 𝕜 E] :
    WeakDual 𝕜 E ≃L[𝕜] WeakSpace 𝕜 (StrongDual 𝕜 E) where
  toFun φ := toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ)
  invFun φ := StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm φ)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    refine WeakSpace.continuous_of_continuous_eval fun Φ ↦ ?_
    obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E) Φ
    have hfun : (fun φ : WeakDual 𝕜 E ↦
        WeakSpace.pairing 𝕜 (StrongDual 𝕜 E)
          (toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ)) Φ) =
        fun φ : WeakDual 𝕜 E ↦ φ x := by
      ext φ
      rw [WeakSpace.pairing_apply_toWeakSpace_apply]
      change Φ (WeakDual.toStrongDual φ) = φ x
      rw [← hx, ContinuousLinearMap.applyₗ_apply_apply]
      rfl
    rw [hfun]
    exact WeakDual.continuous_eval continuous_id x
  continuous_invFun := by
    refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
    have hfun : (fun φ : WeakSpace 𝕜 (StrongDual 𝕜 E) ↦
        (StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm φ)) x) =
        fun φ ↦ WeakSpace.pairing 𝕜 (StrongDual 𝕜 E) φ
          (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x) := by
      ext φ
      rw [← WeakSpace.pairing_apply_apply]
      rfl
    rw [hfun]
    have := WeakSpace.isWeak (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
    exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 (StrongDual 𝕜 E))
      (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x)

section WeakDualEquivProps

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] in
/-- Application of `SemiReflexiveSpace.weakDualEquiv`. -/
@[simp, grind =]
theorem SemiReflexiveSpace.weakDualEquiv_apply [SemiReflexiveSpace 𝕜 E]
    (φ : WeakDual 𝕜 E) :
    SemiReflexiveSpace.weakDualEquiv 𝕜 E φ =
      toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ) := by rfl

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] in
/-- Evaluation of `(SemiReflexiveSpace.weakDualEquiv 𝕜 E).symm φ` at `x : E`. -/
theorem SemiReflexiveSpace.weakDualEquiv_symm_apply [SemiReflexiveSpace 𝕜 E]
    (φ : WeakSpace 𝕜 (StrongDual 𝕜 E)) (x : E) :
    (SemiReflexiveSpace.weakDualEquiv 𝕜 E).symm φ x =
      ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm φ) x := by rfl

/-- In a semireflexive locally convex space `E`, the Mackey topology `τ(E', E)` on `StrongDual 𝕜 E`
coincides with the strong topology `β(E', E)`. -/
theorem SemiReflexiveSpace.mackeyTopology_strongDual_eq [SemiReflexiveSpace 𝕜 E] :
    (topDualPairing 𝕜 E).mackeyTopology = (inferInstance : TopologicalSpace (StrongDual 𝕜 E)) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have hle : (topDualPairing 𝕜 E).mackeyTopology ≤
      (inferInstance : TopologicalSpace (StrongDual 𝕜 E)) := by
    refine ((LinearMap.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin
      (topDualPairing 𝕜 E) inferInstance inferInstance inferInstance).mp fun Φ ↦ ?_).1
    refine ⟨fun hΦ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · let Φc : StrongDual 𝕜 (StrongDual 𝕜 E) := { toLinearMap := Φ, cont := hΦ }
      obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E) Φc
      exact ⟨x, fun φ ↦ (DFunLike.congr_fun hx φ).symm⟩
    · have hfun : (Φ : StrongDual 𝕜 E → 𝕜) =
          fun φ ↦ (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x :
            StrongDual 𝕜 (StrongDual 𝕜 E)) φ :=
        funext hx
      rw [hfun]
      exact (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x :
        StrongDual 𝕜 (StrongDual 𝕜 E)).continuous
  refine le_antisymm hle ?_
  have hcont : Continuous (toMackeySpace (topDualPairing 𝕜 E)).toLinearMap := by
    refine (MackeySpace.withSeminorms (topDualPairing 𝕜 E)).continuous_of_continuous_comp
      (toMackeySpace (topDualPairing 𝕜 E)).toLinearMap
      fun ⟨K, hK⟩ ↦ Seminorm.continuous_of_continuousAt_zero ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hK_bdd : Bornology.IsVonNBounded 𝕜 K :=
      (@Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace 𝕜 E _ _ _ _ _ _ _ _ _ K).mpr
        (hK.isCompact.isVonNBounded 𝕜)
    obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
    have hmem : {φ : StrongDual 𝕜 E | ∀ x ∈ K, φ x ∈ Metric.ball (0 : 𝕜) ‖c‖} ∈
        𝓝 (0 : StrongDual 𝕜 E) :=
      ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem
        (i := (K, Metric.ball (0 : 𝕜) ‖c‖)) ⟨hK_bdd, Metric.ball_mem_nhds (0 : 𝕜) hc0⟩
    filter_upwards [hmem] with φ hφ
    have hsymm : (toMackeySpace (topDualPairing 𝕜 E)).symm
        ((toMackeySpace (topDualPairing 𝕜 E)).toLinearMap φ) = φ := rfl
    rw [dist_zero_right, Real.norm_of_nonneg (apply_nonneg _ _), Seminorm.comp_apply,
      MackeySpace.seminormFamily_apply, hsymm]
    refine ((topDualPairing 𝕜 E).mackeySeminorm_le_iff hK).mpr (fun x hx ↦ ?_) |>.trans_lt hcε
    have hφx : φ x ∈ Metric.ball (0 : 𝕜) ‖c‖ := hφ x hx
    rw [Metric.mem_ball, dist_zero_right] at hφx
    exact hφx.le
  have hcont' : @Continuous (StrongDual 𝕜 E) (StrongDual 𝕜 E)
      inferInstance (topDualPairing 𝕜 E).mackeyTopology id := hcont
  exact continuous_id_iff_le.mp hcont'

end WeakDualEquivProps

/-! ### Section 4: Permanence, Montel/Hilbert/Banach criteria, and separation witnesses -/

section PermanenceAndCriteria

section GeneralPermanence

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- Every closed linear subspace of a semireflexive locally convex space over `𝕜` (`ℝ` or `ℂ`) is
semireflexive. -/
theorem SemiReflexiveSpace.submodule_of_isClosed [SemiReflexiveSpace 𝕜 E]
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) : SemiReflexiveSpace 𝕜 S := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  refine ⟨fun Φ ↦ ?_⟩
  obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E)
    (Φ.comp (ContinuousLinearMap.precomp 𝕜 S.subtypeL))
  have hxS : x ∈ S := by
    by_contra hx_not
    have hS_conv : Convex ℝ (S : Set E) := (S.restrictScalars ℝ).convex
    obtain ⟨g, u, hgu, hux⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hS_conv hS hx_not
    have hg0 : g.comp S.subtypeL = 0 := by
      ext y
      by_contra hy0
      change g y ≠ 0 at hy0
      let c : 𝕜 := (((max u 0 + 1) : ℝ) : 𝕜) * (g y)⁻¹
      have hcy : c • (y : E) ∈ S := S.smul_mem c y.property
      have hle := hgu (c • (y : E)) hcy
      have hval : g (c • (y : E)) = (((max u 0 + 1) : ℝ) : 𝕜) := by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      rw [hval, RCLike.ofReal_re] at hle
      linarith [le_max_left u 0]
    have hgx : g x = 0 := by
      have h1 := DFunLike.congr_fun hx g
      rw [ContinuousLinearMap.applyₗ_apply_apply] at h1
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        hg0, map_zero] using h1
    have h0 := hgu 0 S.zero_mem
    rw [map_zero, map_zero] at h0
    rw [hgx, map_zero] at hux
    linarith
  refine ⟨⟨x, hxS⟩, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := StrongDual.exists_extension S f
  have hcomp : g.comp S.subtypeL = f := ContinuousLinearMap.ext fun y ↦ hg y
  have h1 := DFunLike.congr_fun hx g
  rw [ContinuousLinearMap.applyₗ_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, hcomp] at h1
  change f ⟨x, hxS⟩ = Φ f
  rw [← hg ⟨x, hxS⟩]
  exact h1

/-- Equipped with its weak topology `σ(E, E')`, every semireflexive locally convex space `E` is
semireflexive. -/
theorem SemiReflexiveSpace.weakSpace [SemiReflexiveSpace 𝕜 E] :
    SemiReflexiveSpace 𝕜 (WeakSpace 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  let e : WeakSpace 𝕜 E ≃ₗ[𝕜] E := (toWeakSpace 𝕜 E).symm
  have hcont : ∀ φ : StrongDual 𝕜 E, Continuous fun x : WeakSpace 𝕜 E ↦ φ (e x) := fun φ ↦ by
    have := WeakSpace.isWeak (𝕜 := 𝕜) (E := E)
    have hfun : (fun x : WeakSpace 𝕜 E ↦ φ (e x)) = fun x ↦ WeakSpace.pairing 𝕜 E x φ := by
      ext x
      exact WeakSpace.pairing_apply_apply x φ
    rw [hfun]
    exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) φ
  let eDual : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 (WeakSpace 𝕜 E) :=
    { toFun φ :=
        { toLinearMap := φ.toLinearMap.comp e.toLinearMap
          cont := hcont φ }
      invFun ψ :=
        { toLinearMap := ψ.toLinearMap.comp (toWeakSpace 𝕜 E).toLinearMap
          cont := ψ.continuous.comp (toWeakSpaceCLM 𝕜 E).continuous }
      left_inv φ := by ext x; rfl
      right_inv ψ := by ext x; rfl
      map_add' _ _ := by ext x; rfl
      map_smul' _ _ := by ext x; rfl
      continuous_toFun := by
        let F : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 (WeakSpace 𝕜 E) :=
          { toFun φ :=
              { toLinearMap := φ.toLinearMap.comp e.toLinearMap
                cont := hcont φ }
            map_add' _ _ := by ext x; rfl
            map_smul' _ _ := by ext x; rfl }
        have : IsTopologicalAddGroup (StrongDual 𝕜 (WeakSpace 𝕜 E)) :=
          ContinuousLinearMap.isTopologicalAddGroup
        refine continuous_of_continuousAt_zero F ?_
        rw [ContinuousAt, map_zero]
        refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr fun ⟨S, V⟩ ⟨hS, hV⟩ ↦ ?_
        have himg : toWeakSpace 𝕜 E '' (e '' S) = S := by ext y; simp [e]
        have hB : Bornology.IsVonNBounded 𝕜 (e '' S) :=
          (@Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace
            𝕜 E _ _ _ _ _ _ _ _ _ (e '' S)).mpr (himg.symm ▸ hS)
        have hmem : {f : StrongDual 𝕜 E | ∀ x ∈ e '' S, f x ∈ V} ∈ 𝓝 (0 : StrongDual 𝕜 E) :=
          ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem (i := (e '' S, V)) ⟨hB, hV⟩
        refine mem_of_superset hmem fun φ hφ y hy ↦ hφ (e y) (mem_image_of_mem e hy)
      continuous_invFun := by
        let G : StrongDual 𝕜 (WeakSpace 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E :=
          { toFun ψ :=
              { toLinearMap := ψ.toLinearMap.comp (toWeakSpace 𝕜 E).toLinearMap
                cont := ψ.continuous.comp (toWeakSpaceCLM 𝕜 E).continuous }
            map_add' _ _ := by ext x; rfl
            map_smul' _ _ := by ext x; rfl }
        refine continuous_of_continuousAt_zero G ?_
        rw [ContinuousAt, map_zero]
        refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr fun ⟨B, V⟩ ⟨hB, hV⟩ ↦ ?_
        have hS : Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' B) :=
          (@Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace
            𝕜 E _ _ _ _ _ _ _ _ _ B).mp hB
        have hmem : {f : StrongDual 𝕜 (WeakSpace 𝕜 E) |
            ∀ y ∈ toWeakSpace 𝕜 E '' B, f y ∈ V} ∈ 𝓝 (0 : StrongDual 𝕜 (WeakSpace 𝕜 E)) :=
          ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem
            (i := (toWeakSpace 𝕜 E '' B, V)) ⟨hS, hV⟩
        refine mem_of_superset hmem fun ψ hψ x hx ↦
          hψ (toWeakSpace 𝕜 E x) (mem_image_of_mem _ hx) }
  refine semiReflexiveSpace_iff.mpr fun Φ ↦ ?_
  obtain ⟨x, hx⟩ := SemiReflexiveSpace.surjective_canonicalEval (𝕜 := 𝕜) (E := E)
    (Φ.comp eDual.toContinuousLinearMap)
  refine ⟨toWeakSpace 𝕜 E x, ContinuousLinearMap.ext fun ψ ↦ ?_⟩
  have h1 := DFunLike.congr_fun hx (eDual.symm ψ)
  rw [ContinuousLinearMap.applyₗ_apply_apply] at h1
  change ψ (toWeakSpace 𝕜 E x) = (Φ.comp eDual.toContinuousLinearMap) (eDual.symm ψ) at h1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    eDual.apply_symm_apply, ContinuousLinearMap.applyₗ_apply_apply] using h1

/-- The strong dual `StrongDual 𝕜 E` of a reflexive locally convex space `E` over `𝕜` (`ℝ` or `ℂ`)
is reflexive. -/
theorem ReflexiveSpace.strongDual [ReflexiveSpace 𝕜 E] :
    ReflexiveSpace 𝕜 (StrongDual 𝕜 E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : BarrelledSpace 𝕜 (StrongDual 𝕜 E) := SemiReflexiveSpace.barrelledSpace_strongDual
  have hsemi : SemiReflexiveSpace 𝕜 (StrongDual 𝕜 E) := by
    refine semiReflexiveSpace_iff.mpr fun Ψ ↦ ?_
    let e := ReflexiveSpace.bidualStrongDualEquiv 𝕜 E
    refine ⟨Ψ.comp e.toContinuousLinearMap, ContinuousLinearMap.ext fun Φ ↦ ?_⟩
    have heq : Φ = e (e.symm Φ) := (e.apply_symm_apply Φ).symm
    conv_lhs => rw [heq, ContinuousLinearMap.applyₗ_apply_apply]
    change Ψ (e (e.symm Φ)) = Ψ Φ
    rw [e.apply_symm_apply]
  exact reflexiveSpace_iff_semireflexiveSpace_and_barreled.mpr ⟨hsemi, inferInstance⟩

/-- Every Hausdorff barrelled Montel space over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem ReflexiveSpace.of_isMontel [T2Space E] [BarrelledSpace 𝕜 E] [MontelSpace 𝕜 E] :
    ReflexiveSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hsep : SeparatingDual 𝕜 E := inferInstance
  have : T2Space (WeakSpace 𝕜 E) :=
    have := WeakSpace.isWeak (𝕜 := 𝕜) (E := E)
    (LinearMap.IsWeak.isEmbedding (B := WeakSpace.pairing 𝕜 E) fun x y hxy ↦ by
      by_contra hne
      obtain ⟨f, hf⟩ := hsep.exists_separating_of_ne ((toWeakSpace 𝕜 E).symm.injective.ne hne)
      apply hf
      simpa only [WeakSpace.pairing_apply_apply] using DFunLike.congr_fun hxy f).t2Space
  refine reflexiveSpace_iff_barrelledSpace_and_isCompact_closure_toWeakSpace.mpr
    ⟨inferInstance, fun B hB ↦ ?_⟩
  have hK : IsCompact (closure B) :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure hB.closure
  have hcl_sub : closure (toWeakSpace 𝕜 E '' B) ⊆ toWeakSpace 𝕜 E '' closure B :=
    closure_minimal (image_mono subset_closure)
      (hK.image (toWeakSpaceCLM 𝕜 E).continuous).isClosed
  exact (hK.image (toWeakSpaceCLM 𝕜 E).continuous).of_isClosed_subset isClosed_closure hcl_sub

/-- A closed linear subspace `S` of a Hausdorff reflexive locally convex space `E` is reflexive
whenever `S` is barrelled. -/
theorem ReflexiveSpace.submodule_of_isClosed_of_barrelled [T2Space E] [ReflexiveSpace 𝕜 E]
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) [BarrelledSpace 𝕜 S] :
    ReflexiveSpace 𝕜 S := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  let _ : Module ℝ S := Submodule.module' S
  let _ : IsScalarTower ℝ 𝕜 S := Submodule.isScalarTower S
  have : LocallyConvexSpace ℝ S :=
    (inferInstance : LocallyConvexSpace ℝ (S.restrictScalars ℝ))
  have : SemiReflexiveSpace 𝕜 S := SemiReflexiveSpace.submodule_of_isClosed S hS
  exact reflexiveSpace_iff_semireflexiveSpace_and_barreled.mpr ⟨inferInstance, inferInstance⟩

end GeneralPermanence

section FrechetAndNormedCriteria

/-- Every closed linear subspace of a reflexive Fréchet space over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem ReflexiveSpace.submodule_of_isClosed {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [hF : IsFrechetSpace 𝕜 E] [ReflexiveSpace 𝕜 E]
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) : ReflexiveSpace 𝕜 S := by
  have := hF.isUniformAddGroup
  have := hF.t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : LocallyConvexSpace ℝ E := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜)
  have : IsFrechetSpace 𝕜 S := IsFrechetSpace.submodule_of_isClosed (𝕜 := 𝕜) hS
  have : BarrelledSpace 𝕜 S := IsFrechetSpace.barrelledSpace (𝕜 := 𝕜)
  exact ReflexiveSpace.submodule_of_isClosed_of_barrelled S hS

/-- A normed space `E` over `𝕜` (`ℝ` or `ℂ`) is reflexive (`ReflexiveSpace 𝕜 E`) whenever the
canonical bidual inclusion `NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective. -/
theorem ReflexiveSpace.of_surjective_inclusionInDoubleDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    ReflexiveSpace 𝕜 E :=
  ReflexiveSpace.of_continuousLinearEquiv
    (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E))
      hsurj).toContinuousLinearEquiv
    fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- A Banach space `E` over `𝕜` (`ℝ` or `ℂ`) is reflexive (`ReflexiveSpace 𝕜 E`) if and only if
`NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective. -/
theorem ReflexiveSpace.of_normedSpace_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ReflexiveSpace 𝕜 E ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) :=
  ⟨fun _ ↦ (LocallyConvex.isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 E).mp
      inferInstance,
    ReflexiveSpace.of_surjective_inclusionInDoubleDual⟩

/-- Every closed linear subspace of a reflexive normed space over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem ReflexiveSpace.normed_submodule_of_isClosed {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ReflexiveSpace 𝕜 E]
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) : ReflexiveSpace 𝕜 S := by
  have : CompleteSpace E :=
    TauCeti.completeSpace_of_surjective_inclusionInDoubleDual
      ((LocallyConvex.isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 E).mp inferInstance)
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let _ : Module ℝ E := .restrictScalars ℝ 𝕜 E
  let _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have : IsFrechetSpace 𝕜 E := IsFrechetSpace.of_normed
  exact ReflexiveSpace.submodule_of_isClosed S hS

/-- Every Hilbert space over `𝕜` (`ℝ` or `ℂ`) is reflexive (`ReflexiveSpace 𝕜 E`). -/
theorem ReflexiveSpace.of_innerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ReflexiveSpace 𝕜 E := by
  refine ReflexiveSpace.of_surjective_inclusionInDoubleDual fun Φ ↦ ?_
  let D := InnerProductSpace.toDual 𝕜 E
  let ψ : StrongDual 𝕜 E :=
    { toLinearMap :=
        { toFun x := star (Φ (D x))
          map_add' x y := by rw [map_add, map_add, star_add]
          map_smul' c x := by
            rw [D.map_smulₛₗ, Φ.map_smul, smul_eq_mul, star_mul', starRingEnd_apply,
              star_star, RingHom.id_apply, smul_eq_mul, mul_comm] }
      cont := continuous_star.comp (Φ.continuous.comp D.continuous) }
  refine ⟨D.symm ψ, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := D.surjective φ
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    InnerProductSpace.toDual_symm_apply]
  exact star_star (Φ (D x))

/-- Every finite-dimensional Hausdorff locally convex space over `𝕜` (`ℝ` or `ℂ`) is reflexive. -/
theorem ReflexiveSpace.of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [FiniteDimensional 𝕜 E] :
    ReflexiveSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have : BarrelledSpace 𝕜 E :=
    have : BaireSpace E :=
      (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜)).toHomeomorph.baireSpace
    BaireSpace.instBarrelledSpace
  have hsemi : SemiReflexiveSpace 𝕜 E := by
    refine ⟨fun Φ ↦ ?_⟩
    let e : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E :=
      { toFun φ := ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩, invFun φ := φ.toLinearMap
        left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    obtain ⟨x, hx⟩ := (Module.bijective_dual_eval 𝕜 E).2 (Φ.toLinearMap ∘ₗ e.toLinearMap)
    refine ⟨x, ContinuousLinearMap.ext fun φ ↦ ?_⟩
    have h1 := LinearMap.congr_fun hx (e.symm φ)
    change φ x = Φ (e (e.symm φ)) at h1
    rwa [e.apply_symm_apply] at h1
  exact reflexiveSpace_iff_semireflexiveSpace_and_barreled.mpr ⟨hsemi, inferInstance⟩

/-- For `1 < p < ∞`, the sequence space `lp (fun _ : ι ↦ 𝕜) p` over `𝕜` (`ℝ` or `ℂ`) is
reflexive. -/
theorem ReflexiveSpace.lp_of_one_lt {𝕜 ι : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ReflexiveSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  ReflexiveSpace.of_surjective_inclusionInDoubleDual (lp.surjective_inclusionInDoubleDual hp₁ hp)

end FrechetAndNormedCriteria

end PermanenceAndCriteria

/-! ### Section 5: Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- Positive finite-dimensional real witness: `EuclideanSpace ℝ (Fin 2)` is nontrivial, reflexive,
semireflexive, and barrelled. -/
theorem reflexiveSpace_euclideanSpace_real_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ ReflexiveSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      SemiReflexiveSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      BarrelledSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let h : ReflexiveSpace ℝ (EuclideanSpace ℝ (Fin 2)) := ReflexiveSpace.of_innerProductSpace
  ⟨inferInstance, h, h.toSemiReflexiveSpace, inferInstance⟩

/-- Positive finite-dimensional complex witness: `EuclideanSpace ℂ (Fin 2)` is nontrivial,
reflexive, semireflexive, and barrelled. -/
theorem reflexiveSpace_euclideanSpace_complex_fin_two :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧ ReflexiveSpace ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      SemiReflexiveSpace ℂ (EuclideanSpace ℂ (Fin 2)) ∧
      BarrelledSpace ℂ (EuclideanSpace ℂ (Fin 2)) :=
  let h : ReflexiveSpace ℂ (EuclideanSpace ℂ (Fin 2)) := ReflexiveSpace.of_innerProductSpace
  ⟨inferInstance, h, h.toSemiReflexiveSpace, inferInstance⟩

/-- Positive infinite-dimensional Hilbert witness: `lp (fun _ : ℕ ↦ ℝ) 2` is nontrivial,
infinite-dimensional, reflexive, semireflexive, and barrelled. -/
theorem reflexiveSpace_lp_two_real :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧ ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ SemiReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      BarrelledSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnontriv : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
      have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
      rw [lp.single_apply_self, FunLike.coe_zero, Pi.zero_apply] at h0
      exact one_ne_zero h0⟩⟩
  have hrefl : ReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ReflexiveSpace.of_innerProductSpace (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)
  have hnfd : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfd ↦ by
    have hli := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).comp
      (Fin.val : Fin (Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1) → ℕ) Fin.val_injective
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  exact ⟨hnontriv, hnfd, hrefl, hrefl.toSemiReflexiveSpace, inferInstance⟩

/-- The real sequence space `C₀(ℕ, ℝ)` is barrelled (being a Banach space). -/
theorem barrelledSpace_c0_real : BarrelledSpace ℝ C₀(ℕ, ℝ) := inferInstance

/-- Separation witness: `C₀(ℕ, ℝ)` is barrelled yet not semireflexive over `ℝ`. -/
theorem not_semiReflexiveSpace_c0_real : ¬ SemiReflexiveSpace ℝ C₀(ℕ, ℝ) :=
  LocallyConvex.not_isSemiReflexive_zeroAtInfty_nat ℝ

/-- Separation witness: `C₀(ℕ, ℝ)` is barrelled yet not reflexive over `ℝ`. -/
theorem not_reflexiveSpace_c0_real : ¬ ReflexiveSpace ℝ C₀(ℕ, ℝ) := fun h ↦
  not_semiReflexiveSpace_c0_real h.toSemiReflexiveSpace

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 1` is barrelled (being a Banach space). -/
theorem barrelledSpace_lp_one_real : BarrelledSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := inferInstance

/-- Separation witness: `lp (fun _ : ℕ ↦ ℝ) 1` is barrelled yet not semireflexive over `ℝ`. -/
theorem not_semiReflexiveSpace_lp_one_real : ¬ SemiReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LocallyConvex.not_isSemiReflexive_lp_one ℝ

/-- Separation witness: `lp (fun _ : ℕ ↦ ℝ) 1` is barrelled yet not reflexive over `ℝ`. -/
theorem not_reflexiveSpace_lp_one_real : ¬ ReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun h ↦
  not_semiReflexiveSpace_lp_one_real h.toSemiReflexiveSpace

/-- Separation witness: the weak Hilbert space `(lp (fun _ : ℕ ↦ ℝ) 2, σ(ℓ², ℓ²))` is
semireflexive over `ℝ`. -/
theorem semiReflexiveSpace_weakSpace_lp_two_real :
    SemiReflexiveSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : SemiReflexiveSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LocallyConvex.isSemiReflexive_lp_two ℝ
  exact SemiReflexiveSpace.weakSpace

/-- Separation witness: the weak Hilbert space `(lp (fun _ : ℕ ↦ ℝ) 2, σ(ℓ², ℓ²))` is
semireflexive yet not reflexive (nor barrelled) over `ℝ`. -/
theorem not_reflexiveSpace_weakSpace_lp_two_real :
    ¬ ReflexiveSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := fun h ↦
  not_barrelledSpace_weakSpace_lp_two
    (@ReflexiveSpace.barrelledSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      _ _ _ _ _ _ _ _ WeakBilin.locallyConvexSpace h)

end ConcreteWitnesses
