module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Local Lie Group Calculus and Cartan Convolution Smoothing

This module develops local smooth chart calculus and the squaring-based no-small-subgroups proof
for smooth Lie groups, followed by Cartan convolution smoothing proving Fréchet differentiability
of every norm-continuous finite-dimensional complex representation of a compact Hausdorff smooth
Lie group:

1. **No small subgroups witnesses and local Lie squaring calculus**:
   Positive and negative witnesses for `TopologicalGroup.HasNoSmallSubgroups` on `Multiplicative ℝ`
   and `ℕ → Multiplicative (ZMod 2)`, shifted chart operations at `1 : G`
   (`LieGroup.localChartInv`, `LieGroup.localChartMul`, `LieGroup.localChartSq`,
   `LieGroup.localChartInvMul`), strict Fréchet derivatives at `0`, quadratic squaring remainder
   bounds, and `LieGroup.hasNoSmallSubgroups_of_localChartSq` (complementing
   `LieGroup.hasNoSmallSubgroups`).
2. **Cartan convolution smoothing**:
   Smooth bump convolution mollification against `TauCeti.haarProb G` into arbitrary real normed
   spaces (`LieGroup.exists_cartan_bump_hasFDerivAt`,
   `LieGroup.exists_cartan_bump_differentiableAt`) and Cartan's differentiability theorem
   (`ContRepresentation.differentiableAt_comp_localChartInv`,
   `ContRepresentation.mdifferentiableAt_one`,
   `TauCeti.IrrepModel.differentiableAt_rep_comp_localChartInv`).

## Main declarations

* `TopologicalGroup.hasNoSmallSubgroups_multiplicative_real`,
  `TopologicalGroup.not_hasNoSmallSubgroups_cantor`: positive and negative witnesses for
  `TopologicalGroup.HasNoSmallSubgroups`.
* `LieGroup.localChartInv`, `LieGroup.localChartMul`, `LieGroup.localChartSq`,
  `LieGroup.localChartInvMul`, `LieGroup.hasStrictFDerivAt_localChartMul_zero`,
  `LieGroup.hasStrictFDerivAt_localChartSq_zero`,
  `LieGroup.exists_norm_localChartSq_sub_two_smul_le_sq`,
  `LieGroup.hasNoSmallSubgroups_of_localChartSq`: local chart group operations at `1 : G`, strict
  Fréchet derivatives, quadratic squaring remainder bound, and the squaring proof of no small
  subgroups.
* `LieGroup.exists_cartan_bump_hasFDerivAt`, `LieGroup.exists_cartan_bump_differentiableAt`,
  `ContRepresentation.differentiableAt_comp_localChartInv`,
  `ContRepresentation.mdifferentiableAt_one`,
  `TauCeti.IrrepModel.differentiableAt_rep_comp_localChartInv`: Cartan bump convolution smoothing
  and Fréchet differentiability of finite-dimensional norm-continuous representations at `1 : G`.
-/

@[expose] public section

open Manifold MeasureTheory Metric Topology
open scoped ContDiff

section NoSmallSubgroupsWitnesses

namespace TopologicalGroup

/-- Positive witness: `Multiplicative ℝ` has no small subgroups. -/
theorem hasNoSmallSubgroups_multiplicative_real :
    HasNoSmallSubgroups (Multiplicative ℝ) := by
  let U : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Set.Ioo (-1 : ℝ) 1
  have hU_nhds : U ∈ 𝓝 (1 : Multiplicative ℝ) :=
    (isOpen_Ioo.preimage continuous_toAdd).mem_nhds (by simp)
  refine ⟨U, hU_nhds, fun H hHU ↦ (Subgroup.eq_bot_iff_forall H).mpr fun x hxH ↦ ?_⟩
  by_contra hx1
  have ha_ne : Multiplicative.toAdd x ≠ 0 := fun h0 ↦ hx1 (Multiplicative.toAdd.injective h0)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |Multiplicative.toAdd x|)
  have hU_mem : |Multiplicative.toAdd (x ^ n)| < 1 := abs_lt.mpr (hHU (H.pow_mem hxH n))
  rw [toAdd_pow, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hU_mem
  have hgt : 1 < (n : ℝ) * |Multiplicative.toAdd x| := (div_lt_iff₀ (abs_pos.mpr ha_ne)).mp hn
  linarith

/-- Negative witness: the compact Cantor profinite group `ℕ → Multiplicative (ZMod 2)` fails
`TopologicalGroup.HasNoSmallSubgroups`. -/
theorem not_hasNoSmallSubgroups_cantor :
    ¬ HasNoSmallSubgroups (ℕ → Multiplicative (ZMod 2)) := by
  rintro ⟨U, hU_nhds, hU_bot⟩
  rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hU_nhds
  obtain ⟨I_fs, rfl⟩ := hI_fin.exists_finset_coe
  let n₀ : ℕ := I_fs.sup id + 1
  have hn₀_notMem : n₀ ∉ (I_fs : Set ℕ) := by
    simp only [Finset.mem_coe]
    intro hn
    have hle : n₀ ≤ I_fs.sup id := Finset.le_sup (f := id) hn
    omega
  let g₀ : ℕ → Multiplicative (ZMod 2) := Pi.mulSingle n₀ (Multiplicative.ofAdd 1)
  let H : Subgroup (ℕ → Multiplicative (ZMod 2)) := Subgroup.zpowers g₀
  have hHU : (H : Set (ℕ → Multiplicative (ZMod 2))) ⊆ U := by
    intro f hf
    apply ht_sub
    intro i hi
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hne : i ≠ n₀ := fun heq ↦ hn₀_notMem (heq ▸ hi)
    have h1 : (g₀ ^ m) i = 1 := by simp [g₀, Pi.mulSingle_eq_of_ne hne]
    rw [h1]
    exact mem_of_mem_nhds (ht_nhds i)
  have hg₀_mem : g₀ ∈ H := Subgroup.mem_zpowers g₀
  rw [hU_bot H hHU, Subgroup.mem_bot] at hg₀_mem
  have hval := congrFun hg₀_mem n₀
  simp [g₀] at hval

end TopologicalGroup

end NoSmallSubgroupsWitnesses

section LocalLieChartCalculus

namespace LieGroup

section ChartedSpace

variable (G E : Type*) [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [ChartedSpace E G]

/-- Shifted inverse chart map `v ↦ (chartAt E 1).symm (chartAt E 1 1 + v)` centered at `1 : G`. -/
noncomputable def localChartInv (v : E) : G :=
  (chartAt E (1 : G)).symm (chartAt E (1 : G) 1 + v)

/-- Local group multiplication `M(u, w) := chartAt E 1 (localChartInv u * localChartInv w) -
chartAt E 1 1` in the preferred chart at `1 : G`. -/
noncomputable def localChartMul (p : E × E) : E :=
  chartAt E (1 : G) (localChartInv G E p.1 * localChartInv G E p.2) - chartAt E (1 : G) 1

/-- Local group squaring map `S(v) := localChartMul G E (v, v)` in the preferred chart at
`1 : G`. -/
noncomputable def localChartSq (v : E) : E :=
  localChartMul G E (v, v)

/-- Local inverse-multiplication map `Q(u, w) := chartAt E 1 ((localChartInv u)⁻¹ *
localChartInv w) - chartAt E 1 1` in the preferred chart at `1 : G`. -/
noncomputable def localChartInvMul (p : E × E) : E :=
  chartAt E (1 : G) ((localChartInv G E p.1)⁻¹ * localChartInv G E p.2) - chartAt E (1 : G) 1

variable {G E}

/-- Definitional unfolding of `LieGroup.localChartInv`. -/
theorem localChartInv_def :
    localChartInv G E = fun v ↦ (chartAt E (1 : G)).symm (chartAt E (1 : G) 1 + v) := rfl

/-- Pointwise formula for `LieGroup.localChartInv G E v`. -/
@[grind =]
theorem localChartInv_apply (v : E) :
    localChartInv G E v = (chartAt E (1 : G)).symm (chartAt E (1 : G) 1 + v) := rfl

/-- Definitional unfolding of `LieGroup.localChartMul`. -/
theorem localChartMul_def :
    localChartMul G E = fun p ↦
      chartAt E (1 : G) (localChartInv G E p.1 * localChartInv G E p.2) -
        chartAt E (1 : G) 1 := rfl

/-- Pointwise formula for `LieGroup.localChartMul G E p`. -/
@[grind =]
theorem localChartMul_apply (p : E × E) :
    localChartMul G E p =
      chartAt E (1 : G) (localChartInv G E p.1 * localChartInv G E p.2) -
        chartAt E (1 : G) 1 := rfl

/-- Definitional unfolding of `LieGroup.localChartSq`. -/
theorem localChartSq_def : localChartSq G E = fun v ↦ localChartMul G E (v, v) := rfl

/-- Pointwise formula for `LieGroup.localChartSq G E v`. -/
@[grind =]
theorem localChartSq_apply (v : E) : localChartSq G E v = localChartMul G E (v, v) := rfl

/-- Definitional unfolding of `LieGroup.localChartInvMul`. -/
theorem localChartInvMul_def :
    localChartInvMul G E = fun p ↦
      chartAt E (1 : G) ((localChartInv G E p.1)⁻¹ * localChartInv G E p.2) -
        chartAt E (1 : G) 1 := rfl

/-- Pointwise formula for `LieGroup.localChartInvMul G E p`. -/
@[grind =]
theorem localChartInvMul_apply (p : E × E) :
    localChartInvMul G E p =
      chartAt E (1 : G) ((localChartInv G E p.1)⁻¹ * localChartInv G E p.2) -
        chartAt E (1 : G) 1 := rfl

/-- `localChartInv G E` maps `0 : E` to `1 : G`. -/
@[simp, grind =]
theorem localChartInv_zero : localChartInv G E 0 = 1 := by simp [localChartInv]

/-- `localChartMul G E` vanishes at `(0, 0)`. -/
@[simp, grind =]
theorem localChartMul_zero : localChartMul G E (0, 0) = 0 := by simp [localChartMul]

/-- `localChartSq G E` vanishes at `0`. -/
@[simp, grind =]
theorem localChartSq_zero : localChartSq G E 0 = 0 := by simp [localChartSq]

/-- `localChartInvMul G E` vanishes on the diagonal `(v, v)`. -/
@[simp, grind =]
theorem localChartInvMul_self (v : E) : localChartInvMul G E (v, v) = 0 := by
  simp [localChartInvMul]

/-- `localChartInvMul G E` vanishes at `(0, 0)`. -/
theorem localChartInvMul_zero : localChartInvMul G E (0, 0) = 0 :=
  localChartInvMul_self 0

/-- Left-inverse identity for `localChartInv G E` on `(chartAt E 1).source`. -/
@[simp, grind =]
theorem localChartInv_sub_chartAt_one {x : G} (hx : x ∈ (chartAt E (1 : G)).source) :
    localChartInv G E (chartAt E (1 : G) x - chartAt E (1 : G) 1) = x := by
  rw [localChartInv_apply, add_sub_cancel, (chartAt E (1 : G)).left_inv hx]

/-- `localChartInv G E v` lies in `(chartAt E 1).source` when `chartAt E 1 1 + v` lies in
`(chartAt E 1).target`. -/
theorem localChartInv_mem_source {v : E}
    (hv : chartAt E (1 : G) 1 + v ∈ (chartAt E (1 : G)).target) :
    localChartInv G E v ∈ (chartAt E (1 : G)).source :=
  (chartAt E (1 : G)).map_target hv

/-- Right-inverse identity for `localChartInv G E` on shifted points in `(chartAt E 1).target`. -/
@[simp, grind =]
theorem chartAt_localChartInv {v : E}
    (hv : chartAt E (1 : G) 1 + v ∈ (chartAt E (1 : G)).target) :
    chartAt E (1 : G) (localChartInv G E v) = chartAt E (1 : G) 1 + v :=
  (chartAt E (1 : G)).right_inv hv

/-- Near `0 : E`, `localChartInv G E v = 1` if and only if `v = 0`. -/
theorem localChartInv_eq_one_iff {v : E}
    (hv : chartAt E (1 : G) 1 + v ∈ (chartAt E (1 : G)).target) :
    localChartInv G E v = 1 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv0 ↦ hv0 ▸ localChartInv_zero⟩
  have hc := congrArg (chartAt E (1 : G)) h
  rw [chartAt_localChartInv hv] at hc
  simpa using hc

/-- `localChartInv G E` intertwines `localChartMul G E` with multiplication on
`(chartAt E 1).source`. -/
theorem localChartInv_localChartMul {p : E × E}
    (hp : localChartInv G E p.1 * localChartInv G E p.2 ∈ (chartAt E (1 : G)).source) :
    localChartInv G E (localChartMul G E p) =
      localChartInv G E p.1 * localChartInv G E p.2 :=
  localChartInv_sub_chartAt_one hp

/-- `localChartInv G E` intertwines `localChartSq G E` with squaring on `(chartAt E 1).source`. -/
theorem localChartInv_localChartSq {v : E}
    (hv : localChartInv G E v * localChartInv G E v ∈ (chartAt E (1 : G)).source) :
    localChartInv G E (localChartSq G E v) = localChartInv G E v * localChartInv G E v :=
  localChartInv_localChartMul hv

/-- Continuity of `localChartInv G E` at `0 : E`. -/
theorem continuousAt_localChartInv_zero : ContinuousAt (localChartInv G E) 0 :=
  ((chartAt E (1 : G)).continuousOn_symm.continuousAt
    ((chartAt E (1 : G)).open_target.mem_nhds (by simp))).comp
    (continuous_const.add continuous_id).continuousAt

private lemma localChartMul_fst_eventuallyEq :
    (fun u : E ↦ localChartMul G E (u, 0)) =ᶠ[𝓝 0] id := by
  have htgt : (fun u : E ↦ chartAt E (1 : G) 1 + u) ⁻¹' (chartAt E (1 : G)).target ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      ((chartAt E (1 : G)).open_target.mem_nhds (by simp))
  filter_upwards [htgt] with u hu
  rw [localChartMul_apply, localChartInv_zero, mul_one, chartAt_localChartInv hu,
    add_sub_cancel_left, id_eq]

private lemma localChartMul_snd_eventuallyEq :
    (fun w : E ↦ localChartMul G E (0, w)) =ᶠ[𝓝 0] id := by
  have htgt : (fun w : E ↦ chartAt E (1 : G) 1 + w) ⁻¹' (chartAt E (1 : G)).target ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      ((chartAt E (1 : G)).open_target.mem_nhds (by simp))
  filter_upwards [htgt] with w hw
  rw [localChartMul_apply, localChartInv_zero, one_mul, chartAt_localChartInv hw,
    add_sub_cancel_left, id_eq]

end ChartedSpace

section SmoothLieGroup

variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Manifold smoothness of `LieGroup.localChartInv G E` at `0 : E`. -/
theorem contMDiffAt_localChartInv_zero :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (localChartInv G E) 0 := by
  have h1 : chartAt E (1 : G) 1 + (0 : E) ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target := by
    simp [extChartAt]
  have hadd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E ↦ chartAt E (1 : G) 1 + v) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (1 : G)).symm
      (chartAt E (1 : G) 1 + 0) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G) _ h1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds h1)
  exact hsymm.comp 0 hadd

/-- Smoothness of `LieGroup.localChartMul G E` at `(0, 0)`. -/
theorem contDiffAt_localChartMul_zero : ContDiffAt ℝ ∞ (localChartMul G E) (0, 0) := by
  have hmul_G : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
      (fun p : E × E ↦ localChartInv G E p.1 * localChartInv G E p.2) (0, 0) :=
    (ContMDiffAt.comp ((0 : E), (0 : E)) (contMDiffAt_localChartInv_zero (G := G) (E := E))
      ((contDiff_fst (𝕜 := ℝ) (E := E) (F := E) (n := ∞)).contDiffAt.contMDiffAt)).mul
      (ContMDiffAt.comp ((0 : E), (0 : E)) (contMDiffAt_localChartInv_zero (G := G) (E := E))
        ((contDiff_snd (𝕜 := ℝ) (E := E) (F := E) (n := ∞)).contDiffAt.contMDiffAt))
  have h1 : localChartInv G E (0 : E) * localChartInv G E (0 : E) = 1 := by simp
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (1 : G))
      (localChartInv G E 0 * localChartInv G E 0) := h1.symm ▸ contMDiffAt_extChartAt
  exact ((hchart.comp (0, 0) hmul_G).contDiffAt).sub contDiffAt_const

/-- Smoothness of `LieGroup.localChartSq G E` at `0 : E`. -/
theorem contDiffAt_localChartSq_zero : ContDiffAt ℝ ∞ (localChartSq G E) 0 := by
  have hdiag : ContDiffAt ℝ ∞ (fun v : E ↦ (v, v)) 0 :=
    (contDiff_id (𝕜 := ℝ) (E := E) (n := ∞)).prodMk contDiff_id |>.contDiffAt
  exact ContDiffAt.comp (f := fun v : E ↦ (v, v)) 0
    (contDiffAt_localChartMul_zero (G := G) (E := E)) hdiag

/-- Smoothness of `LieGroup.localChartInvMul G E` at `(0, 0)`. -/
theorem contDiffAt_localChartInvMul_zero : ContDiffAt ℝ ∞ (localChartInvMul G E) (0, 0) := by
  have hmul_G : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
      (fun p : E × E ↦ (localChartInv G E p.1)⁻¹ * localChartInv G E p.2) (0, 0) :=
    (ContMDiffAt.comp ((0 : E), (0 : E)) (contMDiffAt_localChartInv_zero (G := G) (E := E))
      ((contDiff_fst (𝕜 := ℝ) (E := E) (F := E) (n := ∞)).contDiffAt.contMDiffAt)).inv.mul
      (ContMDiffAt.comp ((0 : E), (0 : E)) (contMDiffAt_localChartInv_zero (G := G) (E := E))
        ((contDiff_snd (𝕜 := ℝ) (E := E) (F := E) (n := ∞)).contDiffAt.contMDiffAt))
  have h1 : (localChartInv G E (0 : E))⁻¹ * localChartInv G E (0 : E) = 1 := by simp
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (1 : G))
      ((localChartInv G E 0)⁻¹ * localChartInv G E 0) := h1.symm ▸ contMDiffAt_extChartAt
  exact ((hchart.comp (0, 0) hmul_G).contDiffAt).sub contDiffAt_const

/-- Strict Fréchet derivative of `LieGroup.localChartMul G E` at `(0, 0)` equals addition
`(u, w) ↦ u + w`. -/
theorem hasStrictFDerivAt_localChartMul_zero :
    HasStrictFDerivAt (localChartMul G E)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (0, 0) := by
  have hstrict := (contDiffAt_localChartMul_zero (G := G) (E := E)).hasStrictFDerivAt_fderiv
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  suffices fderiv ℝ (localChartMul G E) (0, 0) =
      ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E by rwa [← this]
  refine ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_
  have h1 : HasFDerivAt (fun x : E ↦ localChartMul G E (x, 0))
      ((fderiv ℝ (localChartMul G E) (0, 0)).comp (ContinuousLinearMap.inl ℝ E E)) 0 :=
    HasFDerivAt.comp (f := ContinuousLinearMap.inl ℝ E E) (0 : E)
      hstrict.hasFDerivAt (ContinuousLinearMap.inl ℝ E E).hasFDerivAt
  have h1_id : HasFDerivAt (fun x : E ↦ localChartMul G E (x, 0)) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq localChartMul_fst_eventuallyEq
  have eq1 := ContinuousLinearMap.ext_iff.mp (h1.unique h1_id) u
  have h2 : HasFDerivAt (fun y : E ↦ localChartMul G E (0, y))
      ((fderiv ℝ (localChartMul G E) (0, 0)).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
    HasFDerivAt.comp (f := ContinuousLinearMap.inr ℝ E E) (0 : E)
      hstrict.hasFDerivAt (ContinuousLinearMap.inr ℝ E E).hasFDerivAt
  have h2_id : HasFDerivAt (fun y : E ↦ localChartMul G E (0, y)) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq localChartMul_snd_eventuallyEq
  have eq2 := ContinuousLinearMap.ext_iff.mp (h2.unique h2_id) w
  have hsplit : (u, w) = (u, (0 : E)) + ((0 : E), w) := by simp
  rw [hsplit, map_add]
  simpa using congrArg₂ (· + ·) eq1 eq2

/-- Strict Fréchet derivative of `LieGroup.localChartSq G E` at `0 : E` equals doubling
`v ↦ (2 : ℝ) • v`. -/
theorem hasStrictFDerivAt_localChartSq_zero :
    HasStrictFDerivAt (localChartSq G E) ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0 := by
  have hdiag : HasStrictFDerivAt (fun v : E ↦ (v, v))
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) 0 :=
    (hasStrictFDerivAt_id (0 : E)).prodMk (hasStrictFDerivAt_id (0 : E))
  have h := HasStrictFDerivAt.comp (f := fun v : E ↦ (v, v)) (0 : E)
    (hasStrictFDerivAt_localChartMul_zero (G := G) (E := E)) hdiag
  have hL : (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ (two_smul ℝ v).symm
  rwa [hL] at h

/-- Quadratic remainder bound `‖localChartSq G E v - (2 : ℝ) • v‖ ≤ C * ‖v‖ ^ 2` near `0 : E`. -/
theorem exists_norm_localChartSq_sub_two_smul_le_sq :
    ∃ r > 0, ∃ C > 0, ∀ v : E, ‖v‖ < r →
      ‖localChartSq G E v - (2 : ℝ) • v‖ ≤ C * ‖v‖ ^ 2 := by
  let R : E → E := fun v ↦ localChartSq G E v - (2 : ℝ) • v
  have hR2 : ContDiffAt ℝ ((1 : ℕ) + 1) R 0 :=
    ((contDiffAt_localChartSq_zero (G := G) (E := E)).sub
      ((contDiff_id (𝕜 := ℝ) (E := E)).const_smul (2 : ℝ)).contDiffAt).of_le (by simp)
  obtain ⟨f', ⟨u_R, hu_R_nhds, hf'_u⟩, hf'_c1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hR2
  have hf'_ev : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt R (f' x) x :=
    Filter.mem_of_superset hu_R_nhds hf'_u
  have hR_fd0 : HasFDerivAt R (0 : E →L[ℝ] E) 0 := by
    have h1 := (hasStrictFDerivAt_localChartSq_zero (G := G) (E := E)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : E ↦ (2 : ℝ) • v) ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul (2 : ℝ)
    simpa only [sub_self] using h1.fun_sub h2
  have hf'0 : f' 0 = 0 := (hf'_ev.self_of_nhds).unique hR_fd0
  obtain ⟨C₁, hC₁_pos, hC₁_bound⟩ := (hf'_c1.differentiableAt one_ne_zero).isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC₁_bound
  obtain ⟨r_S, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hf'_ev.and hC₁_bound)
  refine ⟨r_S, hr_pos, C₁, hC₁_pos, fun v hv ↦ ?_⟩
  have hv_mem : ∀ w ∈ closedBall (0 : E) ‖v‖, w ∈ ball (0 : E) r_S := fun w hw ↦ by
    rw [mem_ball, dist_zero_right]
    exact (by simpa [dist_zero_right] using hw : ‖w‖ ≤ ‖v‖).trans_lt hv
  have hconv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := closedBall (0 : E) ‖v‖) (f := R) (f' := f') (C := C₁ * ‖v‖) (x := 0) (y := v)
    (fun w hw ↦ (hr_ball (hv_mem w hw)).1.hasFDerivWithinAt)
    (fun w hw ↦ by
      have hb := (hr_ball (hv_mem w hw)).2; rw [hf'0, sub_zero, sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (by simpa [dist_zero_right] using hw) hC₁_pos.le))
    (convex_closedBall 0 ‖v‖) (mem_closedBall_self (norm_nonneg v))
    (by simp [mem_closedBall, dist_zero_right])
  have hR0 : R 0 = 0 := by simp [R]
  rw [hR0, sub_zero, sub_zero] at hconv
  simpa [R, sq, mul_assoc] using hconv

include E in
variable (G E) in
/-- **No-small-subgroups theorem for smooth Lie groups** via local squaring: every smooth Lie group
`G` modeled on a real normed space `E` satisfies `TopologicalGroup.HasNoSmallSubgroups G`. -/
theorem hasNoSmallSubgroups_of_localChartSq : TopologicalGroup.HasNoSmallSubgroups G := by
  let φ := chartAt E (1 : G); let x₀ := φ 1
  have hev := (hasStrictFDerivAt_localChartSq_zero (G := G) (E := E)).isLittleO.def
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_same_iff] at hev
  obtain ⟨W, hW_nhds, hW_bound⟩ := hev
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hW_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_tgt⟩ := Metric.isOpen_iff.mp φ.open_target x₀ (mem_chart_target E 1)
  let r := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let U : Set G := φ.symm '' ball x₀ r
  have hU_open : IsOpen U := by
    have hsub : ball x₀ r ⊆ φ.target := fun y hy ↦
      hr₂_tgt (mem_ball.mpr ((mem_ball.mp hy).trans_le
        ((min_le_right _ _).trans (half_le_self hr₂_pos.le))))
    rw [show U = φ.source ∩ φ ⁻¹' ball x₀ r from φ.symm_image_eq_source_inter_preimage hsub]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
  have h1U : (1 : G) ∈ U := ⟨x₀, mem_ball_self hr_pos, φ.left_inv (mem_chart_source E 1)⟩
  refine ⟨U, hU_open.mem_nhds h1U, fun H hHU ↦ (Subgroup.eq_bot_iff_forall H).mpr fun h hhH ↦ ?_⟩
  by_contra hh1
  have hstep : ∀ k : G, k ∈ H → k ≠ 1 →
      (3 / 2 : ℝ) * ‖φ k - x₀‖ ≤ ‖φ (k * k) - x₀‖ ∧ k * k ≠ 1 := fun k hkH hk1 ↦ by
    obtain ⟨y, hy_ball, rfl⟩ := hHU hkH
    have hy_tgt : y ∈ φ.target := hr₂_tgt (mem_ball.mpr
      ((mem_ball.mp hy_ball).trans_le ((min_le_right _ _).trans (half_le_self hr₂_pos.le))))
    let u := y - x₀
    have hu_eq : φ (φ.symm y) - x₀ = u := by rw [φ.right_inv hy_tgt]
    have hu_norm : ‖u‖ < r := by simpa [u, dist_eq_norm] using mem_ball.mp hy_ball
    have hu_ne : u ≠ 0 := fun hu0 ↦ hk1 (by
      rw [sub_eq_zero.mp hu0]; exact φ.left_inv (mem_chart_source E 1))
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hu_W : u ∈ W := hr₁_ball (by
      rw [mem_ball, dist_zero_right]
      exact hu_norm.trans_le ((min_le_left _ _).trans (half_le_self hr₁_pos.le)))
    have h0_W : (0 : E) ∈ W := hr₁_ball (mem_ball_self hr₁_pos)
    have hb : ‖localChartSq G E u - localChartSq G E 0 -
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E) (u - 0)‖ ≤ (1 / 2 : ℝ) * ‖u - 0‖ :=
      hW_bound (Set.mk_mem_prod hu_W h0_W)
    simp only [localChartSq_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply] at hb
    have hsq_eq : localChartSq G E u = φ (φ.symm y * φ.symm y) - x₀ := by
      change φ (φ.symm (x₀ + (y - x₀)) * φ.symm (x₀ + (y - x₀))) - x₀ = _
      rw [add_sub_cancel]
    rw [hsq_eq] at hb
    have htri : ‖(2 : ℝ) • u‖ - ‖φ (φ.symm y * φ.symm y) - x₀ - (2 : ℝ) • u‖ ≤
        ‖φ (φ.symm y * φ.symm y) - x₀‖ := by
      have := norm_sub_norm_le ((2 : ℝ) • u) ((2 : ℝ) • u - (φ (φ.symm y * φ.symm y) - x₀))
      rwa [sub_sub_cancel, norm_sub_rev] at this
    rw [norm_smul, Real.norm_ofNat] at htri
    have hge : (3 / 2 : ℝ) * ‖u‖ ≤ ‖φ (φ.symm y * φ.symm y) - x₀‖ := by linarith
    refine ⟨by rwa [hu_eq], fun hsq1 ↦ ?_⟩
    rw [hsq1] at hge
    linarith [show ‖φ 1 - x₀‖ = 0 by simp [x₀]]
  let seq : ℕ → G := fun m ↦ Nat.iterate (fun x ↦ x * x) m h
  have hseq_mem : ∀ m : ℕ, seq m ∈ H := fun m ↦ by
    induction m with
    | zero => exact hhH
    | succ m ih => dsimp only [seq]; rw [Function.iterate_succ_apply']; exact H.mul_mem ih ih
  have hseq_bound : ∀ m : ℕ, seq m ≠ 1 ∧
      (3 / 2 : ℝ) ^ m * ‖φ h - x₀‖ ≤ ‖φ (seq m) - x₀‖ := fun m ↦ by
    induction m with
    | zero => simp [seq, hh1]
    | succ m ih =>
      dsimp only [seq]; rw [Function.iterate_succ_apply']
      obtain ⟨hge, hne⟩ := hstep (seq m) (hseq_mem m) ih.1
      refine ⟨hne, ?_⟩
      calc (3 / 2 : ℝ) ^ (m + 1) * ‖φ h - x₀‖
          = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ m * ‖φ h - x₀‖) := by ring
        _ ≤ (3 / 2 : ℝ) * ‖φ (seq m) - x₀‖ := by gcongr; exact ih.2
        _ ≤ ‖φ (seq m * seq m) - x₀‖ := hge
  have hu0_pos : 0 < ‖φ h - x₀‖ := by
    obtain ⟨y, hy_ball, hy_eq⟩ := hHU hhH
    have hy_tgt : y ∈ φ.target := hr₂_tgt (mem_ball.mpr
      ((mem_ball.mp hy_ball).trans_le ((min_le_right _ _).trans (half_le_self hr₂_pos.le))))
    rw [← hy_eq, φ.right_inv hy_tgt, norm_pos_iff, sub_ne_zero]
    intro hyx; apply hh1; rw [← hy_eq, hyx]; exact φ.left_inv (mem_chart_source E 1)
  have hseq_lt : ∀ m : ℕ, ‖φ (seq m) - x₀‖ < r := fun m ↦ by
    obtain ⟨y, hy_ball, hy_eq⟩ := hHU (hseq_mem m)
    have hy_tgt : y ∈ φ.target := hr₂_tgt (mem_ball.mpr
      ((mem_ball.mp hy_ball).trans_le ((min_le_right _ _).trans (half_le_self hr₂_pos.le))))
    rw [← hy_eq, φ.right_inv hy_tgt]
    simpa [dist_eq_norm] using mem_ball.mp hy_ball
  have htend : Filter.Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) ^ m * ‖φ h - x₀‖)
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hu0_pos
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend r).exists
  linarith [(hseq_bound m).2, hseq_lt m]

end SmoothLieGroup

end LieGroup

end LocalLieChartCalculus

section CartanSmoothing

namespace LieGroup

section BumpIntegral

variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem hasFDerivAt_integral_chart_bump [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    {F_im : E × E → (E × E →L[ℝ] E)} {U_im : Set (E × E)}
    (hF_im_cont : ContinuousOn F_im U_im)
    (hF_im_deriv : ∀ p ∈ U_im, HasFDerivAt (localChartInvMul G E) (F_im p) p)
    {r₁ r₁' r₂ r₂' : ℝ} (hr₂_pos : 0 < r₂)
    (hr₁_r₁' : r₁ ≤ r₁' / 2) (hr₂_r₁ : r₂ ≤ r₁ / 2) (hr₂_r₂' : r₂ ≤ r₂' / 2)
    (hr₁_tgt : closedBall (chartAt E (1 : G) 1) r₁ ⊆ (chartAt E (1 : G)).target)
    (hr₁'_sub : ball ((0 : E), (0 : E)) r₁' ⊆
      U_im ∩ {p | (localChartInv G E p.1)⁻¹ * localChartInv G E p.2 ∈ (chartAt E (1 : G)).source})
    (hr₂'_mul : ball ((0 : E), (0 : E)) r₂' ⊆
      {p | localChartInv G E p.1 * localChartInv G E p.2 ∈
        (chartAt E (1 : G)).symm '' ball (chartAt E (1 : G) 1) r₁})
    {ψ : E → ℝ} (hψ_supp : tsupport ψ ⊆ ball 0 r₂) (hψ_c1 : ContDiff ℝ 1 ψ)
    {χ : C(G, ℝ)}
    (hχ_src : ∀ y ∈ (chartAt E (1 : G)).source,
      χ y = ψ (chartAt E (1 : G) y - chartAt E (1 : G) 1))
    (hχ_zero : ∀ z ∉ localChartInv G E '' tsupport ψ, χ z = 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : C(G, F)) :
    ∃ L : E →L[ℝ] F,
      HasFDerivAt (fun v : E ↦ ∫ y, χ ((localChartInv G E v)⁻¹ * y) • h y ∂μ) L 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  let φ := chartAt E (1 : G); let x₀ := φ 1; let g := localChartInv G E
  let B₁ : Set G := φ.symm '' ball x₀ r₁
  have hB1_open : IsOpen B₁ := by
    rw [show B₁ = φ.source ∩ φ ⁻¹' ball x₀ r₁ from
      φ.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hr₁_tgt)]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
  let K₁ : Set (E × E) := closedBall (0 : E) r₂ ×ˢ closedBall (0 : E) r₁
  have hK₁_sub : K₁ ⊆ ball ((0 : E), (0 : E)) r₁' := fun ⟨u, w⟩ ⟨hu, hw⟩ ↦ by
    rw [← ball_prod_same, Set.mem_prod, mem_ball, mem_ball, dist_zero_right, dist_zero_right]
    have hu1 : ‖u‖ ≤ r₂ := by simpa [dist_zero_right] using hu
    have hw1 : ‖w‖ ≤ r₁ := by simpa [dist_zero_right] using hw
    exact ⟨by linarith, by linarith⟩
  let Dψ : E × E → (E →L[ℝ] ℝ) := fun p ↦ (fderiv ℝ ψ (localChartInvMul G E p)).comp
    ((F_im p).comp (ContinuousLinearMap.inl ℝ E E))
  have hDψ_contOn : ContinuousOn Dψ K₁ := by
    have h1 : ContinuousOn (fun p : E × E ↦ fderiv ℝ ψ (localChartInvMul G E p)) K₁ :=
      (hψ_c1.continuous_fderiv one_ne_zero).continuousOn.comp
        (fun p hp ↦ (hF_im_deriv p (hr₁'_sub (hK₁_sub hp)).1).continuousAt.continuousWithinAt)
        (Set.mapsTo_univ _ _)
    have h2 : ContinuousOn (fun p : E × E ↦ (F_im p).comp (ContinuousLinearMap.inl ℝ E E)) K₁ :=
      ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
        (ContinuousLinearMap.inl ℝ E E)).continuous.comp_continuousOn
        (hF_im_cont.mono fun p hp ↦ (hr₁'_sub (hK₁_sub hp)).1)
    exact (ContinuousLinearMap.compL ℝ E E ℝ).continuous₂.comp_continuousOn (h1.prodMk h2)
  obtain ⟨M_D, hM_D⟩ :=
    ((isCompact_closedBall 0 r₂).prod (isCompact_closedBall 0 r₁)).bddAbove_image
    (continuous_norm.continuousOn.comp hDψ_contOn (Set.mapsTo_univ _ _))
  let F_val : E → G → F := fun u y ↦ χ ((g u)⁻¹ * y) • h y
  let F_der : E → G → (E →L[ℝ] F) := fun u y ↦
    B₁.indicator (fun y' ↦ (Dψ (u, φ y' - x₀)).smulRight (h y')) y
  have hF'_meas : AEStronglyMeasurable (F_der 0) μ := by
    rw [aestronglyMeasurable_indicator_iff hB1_open.measurableSet]
    let K_G : Set G := φ.symm '' closedBall x₀ r₁
    have hmap : Set.MapsTo (fun y : G ↦ ((0 : E), φ y - x₀)) K_G K₁ := by
      rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [φ.right_inv (hr₁_tgt hz)]
      exact ⟨mem_closedBall_self hr₂_pos.le, by simpa [dist_eq_norm] using hz⟩
    have hKG_src : K_G ⊆ φ.source := by rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hr₁_tgt hz)
    have hDψ_0 : ContinuousOn (fun y : G ↦ Dψ (0, φ y - x₀)) K_G :=
      hDψ_contOn.comp (continuousOn_const.prodMk
        ((φ.continuousOn.mono hKG_src).sub continuousOn_const)) hmap
    have hf_cont : ContinuousOn (fun y : G ↦ (Dψ (0, φ y - x₀)).smulRight (h y)) K_G :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).continuous₂.comp_continuousOn
        (hDψ_0.prodMk h.continuous.continuousOn)
    exact hf_cont.aestronglyMeasurable_of_subset_isCompact
      ((isCompact_closedBall x₀ r₁).image_of_continuousOn (φ.continuousOn_symm.mono hr₁_tgt))
      hB1_open.measurableSet (Set.image_mono ball_subset_closedBall)
  have h_bound : ∀ᵐ y ∂μ, ∀ u ∈ ball (0 : E) r₂, ‖F_der u y‖ ≤ max M_D 0 * (‖h‖ + 1) := by
    refine Filter.Eventually.of_forall fun y u hu ↦ ?_
    by_cases hy : y ∈ B₁
    · obtain ⟨z, hz_b, rfl⟩ := hy
      simp only [F_der, Set.indicator_of_mem (show φ.symm z ∈ B₁ from ⟨z, hz_b, rfl⟩)]
      rw [φ.right_inv (ball_subset_closedBall.trans hr₁_tgt hz_b),
        ContinuousLinearMap.norm_smulRight_apply]
      have hp_K1 : (u, z - x₀) ∈ K₁ :=
        ⟨ball_subset_closedBall hu, by simpa [dist_eq_norm] using ball_subset_closedBall hz_b⟩
      have hD_le : ‖Dψ (u, z - x₀)‖ ≤ max M_D 0 :=
        (hM_D ⟨(u, z - x₀), hp_K1, rfl⟩).trans (le_max_left _ _)
      have hh_le : ‖h (φ.symm z)‖ ≤ ‖h‖ + 1 := by
        linarith [ContinuousMap.norm_coe_le_norm h (φ.symm z)]
      exact mul_le_mul hD_le hh_le (norm_nonneg _) (le_max_right _ _)
    · dsimp only [F_der]; rw [Set.indicator_of_notMem hy, norm_zero]; positivity
  have h_diff : ∀ᵐ y ∂μ, ∀ u ∈ ball (0 : E) r₂, HasFDerivAt (F_val · y) (F_der u y) u := by
    refine Filter.Eventually.of_forall fun y u hu ↦ ?_
    by_cases hy : y ∈ B₁
    · obtain ⟨z, hz_b, rfl⟩ := hy
      simp only [F_der, Set.indicator_of_mem (show φ.symm z ∈ B₁ from ⟨z, hz_b, rfl⟩)]
      rw [φ.right_inv (ball_subset_closedBall.trans hr₁_tgt hz_b)]
      have h_eq : (fun u' : E ↦ F_val u' (φ.symm z)) =ᶠ[𝓝 u] fun u' : E ↦
          ψ (localChartInvMul G E (u', z - x₀)) • h (φ.symm z) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
        have hp_K1 : (u', z - x₀) ∈ K₁ :=
          ⟨ball_subset_closedBall hu', by simpa [dist_eq_norm] using ball_subset_closedBall hz_b⟩
        have hgz : g (z - x₀) = φ.symm z := by
          dsimp only [g, localChartInv]; rw [add_sub_cancel]
        have hp_src : (g u')⁻¹ * φ.symm z ∈ φ.source := hgz ▸ (hr₁'_sub (hK₁_sub hp_K1)).2
        dsimp only [F_val]; rw [hχ_src _ hp_src]; dsimp only [localChartInvMul, φ, x₀]
        rw [show localChartInv G E (z - chartAt E (1 : G) 1) = (chartAt E (1 : G)).symm z from hgz]
      have hp_K1 : (u, z - x₀) ∈ K₁ :=
        ⟨ball_subset_closedBall hu, by simpa [dist_eq_norm] using ball_subset_closedBall hz_b⟩
      have hinl : HasFDerivAt (fun u' : E ↦ (u', z - x₀)) (ContinuousLinearMap.inl ℝ E E) u :=
        ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) (z - x₀) u)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have him := HasFDerivAt.comp (f := fun u' : E ↦ (u', z - x₀)) u
        (hF_im_deriv (u, z - x₀) (hr₁'_sub (hK₁_sub hp_K1)).1) hinl
      have hψ_at : HasFDerivAt (fun u' ↦ ψ (localChartInvMul G E (u', z - x₀)))
          (Dψ (u, z - x₀)) u :=
        ((hψ_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp u him
      exact (hψ_at.smul_const (h (φ.symm z))).congr_of_eventuallyEq h_eq
    · dsimp only [F_der]; rw [Set.indicator_of_notMem hy]
      refine (hasFDerivAt_const (𝕜 := ℝ) (0 : F) u).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
      have hnot : (g u')⁻¹ * y ∉ g '' tsupport ψ := by
        rintro ⟨w, hw, hw_eq⟩
        have hy_eq : y = g u' * g w := by rw [hw_eq, mul_inv_cancel_left]
        have hm : (u', w) ∈ ball ((0 : E), (0 : E)) r₂' := by
          rw [← ball_prod_same, Set.mem_prod, mem_ball, mem_ball, dist_zero_right, dist_zero_right]
          have hu1 : ‖u'‖ < r₂ := by simpa [dist_zero_right] using hu'
          have hw1 : ‖w‖ < r₂ := by simpa [dist_zero_right] using hψ_supp hw
          exact ⟨by linarith, by linarith⟩
        exact hy (hy_eq ▸ hr₂'_mul hm)
      simp [F_val, hχ_zero _ hnot]
  exact ⟨∫ y, F_der 0 y ∂μ, hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds 0 hr₂_pos)
    (Filter.Eventually.of_forall fun u ↦
      ((χ.continuous.comp (continuous_const.mul continuous_id)).smul
        h.continuous).aestronglyMeasurable)
    (((χ.continuous.comp (continuous_const.mul continuous_id)).smul
      h.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_meas h_bound (integrable_const _) h_diff⟩

/-- **Cartan bump convolution smoothing**: on any compact Hausdorff smooth Lie group `G` modeled on
a finite-dimensional real normed space `E` with normalized Borel Haar measure `TauCeti.haarProb G`,
for every radius `r > 0` there exists a nonnegative `χ : C(G, ℝ)` supported inside
`LieGroup.localChartInv G E '' Metric.ball 0 r` with positive Haar integral such that for every
continuous map `h : C(G, F)` into a real normed space `F`,
`v ↦ ∫ y, χ ((localChartInv G E v)⁻¹ * y) • h y ∂TauCeti.haarProb G` has a Fréchet derivative at
`0 : E`. -/
theorem exists_cartan_bump_hasFDerivAt [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr_pos : 0 < r) :
    ∃ χ : C(G, ℝ), (∀ y : G, 0 ≤ χ y) ∧
      Function.support χ ⊆ localChartInv G E '' ball (0 : E) r ∧
      0 < ∫ y, χ y ∂TauCeti.haarProb G ∧
      ∀ h : C(G, F), ∃ L : E →L[ℝ] F,
        HasFDerivAt (fun v : E ↦ ∫ y, χ ((localChartInv G E v)⁻¹ * y) • h y ∂TauCeti.haarProb G)
          L 0 := by
  classical
  let φ := chartAt E (1 : G); let x₀ := φ 1; let g := localChartInv G E
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt⟩ := Metric.isOpen_iff.mp φ.open_target x₀ (mem_chart_target E 1)
  have hg_cont : ContinuousAt g 0 := continuousAt_localChartInv_zero
  obtain ⟨F_im, U_im, hU_im_nhds, hF_im_cont, hF_im_deriv⟩ :=
    contDiffAt_one_iff.mp ((contDiffAt_localChartInvMul_zero (G := G) (E := E)).of_le (by simp))
  have hsrc_im : ∀ᶠ p : E × E in 𝓝 (0, 0), (g p.1)⁻¹ * g p.2 ∈ φ.source :=
    ((ContinuousAt.comp_of_eq hg_cont continuous_fst.continuousAt rfl).inv.mul
      (ContinuousAt.comp_of_eq hg_cont continuous_snd.continuousAt rfl)).preimage_mem_nhds
      (φ.open_source.mem_nhds (by simp [g, φ, mem_chart_source]))
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_im_nhds hsrc_im)
  let r₁ := min (min (r_tgt / 2) (r₁' / 2)) (r / 2)
  have hr₁_pos : 0 < r₁ :=
    lt_min (lt_min (half_pos hr_tgt_pos) (half_pos hr₁'_pos)) (half_pos hr_pos)
  have hr₁_tgt : closedBall x₀ r₁ ⊆ φ.target := fun y hy ↦ hr_tgt (mem_ball.mpr
    ((mem_closedBall.mp hy).trans_lt (by
      have : r₁ ≤ r_tgt / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)))
  have hg_contOn : ContinuousOn g (closedBall 0 r₁) := fun v hv ↦
    (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hr₁_tgt (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hv)))).comp_continuousWithinAt
      (continuous_const.add continuous_id).continuousWithinAt
  have hB1_open : IsOpen (φ.symm '' ball x₀ r₁) := by
    rw [φ.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hr₁_tgt)]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
  have hmul_cont : ContinuousAt (fun p : E × E ↦ g p.1 * g p.2) (0, 0) :=
    (ContinuousAt.comp (x := ((0 : E), (0 : E))) hg_cont continuous_fst.continuousAt).mul
      (ContinuousAt.comp (x := ((0 : E), (0 : E))) hg_cont continuous_snd.continuousAt)
  obtain ⟨r₂', hr₂'_pos, hr₂'_mul⟩ := Metric.mem_nhds_iff.mp (hmul_cont.preimage_mem_nhds
    (hB1_open.mem_nhds
      ⟨x₀, mem_ball_self hr₁_pos, by simpa [g] using φ.left_inv (mem_chart_source E 1)⟩))
  let r₂ := min (r₁ / 2) (r₂' / 2)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr₁_pos) (half_pos hr₂'_pos)
  obtain ⟨ψ, hψ_supp, hψ_comp, hψ_smooth, hψ_range, hψ0⟩ :=
    exists_contDiff_tsupport_subset (s := ball (0 : E) r₂) (x := 0) (n := (⊤ : ℕ∞))
      (ball_mem_nhds 0 hr₂_pos)
  let χ_fn : G → ℝ := fun y ↦ if y ∈ φ.source then ψ (φ y - x₀) else 0
  have hsupp_src : g '' tsupport ψ ⊆ φ.source := by
    rintro _ ⟨v, hv, rfl⟩
    refine φ.map_target (hr₁_tgt ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.mp (hψ_supp hv)).le.trans
      ((min_le_left _ _).trans (half_le_self hr₁_pos.le))
  have hχ_zero : ∀ z ∉ g '' tsupport ψ, χ_fn z = 0 := fun z hz ↦ by
    by_cases hzs : z ∈ φ.source
    · simp only [χ_fn, hzs, ↓reduceIte]; by_contra hnz
      exact hz ⟨φ z - x₀, subset_tsupport ψ (Function.mem_support.mpr hnz),
        localChartInv_sub_chartAt_one hzs⟩
    · simp [χ_fn, hzs]
  have hχ_cont : Continuous χ_fn := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y ∈ φ.source
    · have hc1 : ContinuousAt (fun z : G ↦ ψ (φ z - x₀)) y :=
        hψ_smooth.continuous.continuousAt.comp
          ((φ.continuousOn.continuousAt (φ.open_source.mem_nhds hy)).sub continuousAt_const)
      refine hc1.congr ?_
      filter_upwards [φ.open_source.mem_nhds hy] with z hz; simp [χ_fn, hz]
    · have hK : IsCompact (g '' tsupport ψ) := hψ_comp.image_of_continuousOn
        (hg_contOn.mono fun v hv ↦ mem_closedBall.mpr ((mem_ball.mp (hψ_supp hv)).le.trans
          ((min_le_left _ _).trans (half_le_self hr₁_pos.le))))
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hm ↦ hy (hsupp_src hm))] with z hz
      exact (hχ_zero z hz).symm
  let χ : C(G, ℝ) := ⟨χ_fn, hχ_cont⟩
  have hχ_nn : ∀ y : G, 0 ≤ χ y := fun y ↦ by
    by_cases hy : y ∈ φ.source
    · change 0 ≤ χ_fn y; simp only [χ_fn, hy, ↓reduceIte]; exact (hψ_range ⟨φ y - x₀, rfl⟩).1
    · change 0 ≤ χ_fn y; simp [χ_fn, hy]
  have hIχ_pos : 0 < ∫ y, χ y ∂TauCeti.haarProb G := by
    have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
    rw [integral_pos_iff_support_of_nonneg hχ_nn
      (χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact χ.continuous.isOpen_support.measure_pos (TauCeti.haarProb G) ⟨1, by
      change χ_fn 1 ≠ 0
      dsimp only [χ_fn, φ, x₀]; simp [mem_chart_source E (1 : G), hψ0]⟩
  refine ⟨χ, hχ_nn, fun y hy ↦ ?_, hIχ_pos, fun h ↦
    hasFDerivAt_integral_chart_bump (χ := χ) (TauCeti.haarProb G) hF_im_cont hF_im_deriv hr₂_pos
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_left _ _) (min_le_right _ _)
      hr₁_tgt hr₁'_sub hr₂'_mul hψ_supp (hψ_smooth.of_le (by simp))
      (fun z hz ↦ by change χ_fn z = _; simp only [χ_fn, φ, x₀, hz, ↓reduceIte]) hχ_zero h⟩
  by_contra hnot
  refine hy (hχ_zero y ?_)
  rintro ⟨w, hw, rfl⟩
  refine hnot ⟨w, mem_ball.mpr ((mem_ball.mp (hψ_supp hw)).trans_le ?_), rfl⟩
  have : r₂ ≤ r₁ / 2 := min_le_left _ _; have : r₁ ≤ r / 2 := min_le_right _ _; linarith

/-- Differentiability form of `LieGroup.exists_cartan_bump_hasFDerivAt` at `0 : E`. -/
theorem exists_cartan_bump_differentiableAt [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr_pos : 0 < r) :
    ∃ χ : C(G, ℝ), (∀ y : G, 0 ≤ χ y) ∧
      Function.support χ ⊆ localChartInv G E '' ball (0 : E) r ∧
      0 < ∫ y, χ y ∂TauCeti.haarProb G ∧
      ∀ h : C(G, F),
        DifferentiableAt ℝ
          (fun v : E ↦ ∫ y, χ ((localChartInv G E v)⁻¹ * y) • h y ∂TauCeti.haarProb G) 0 := by
  obtain ⟨χ, hnn, hsupp, hpos, hfd⟩ :=
    exists_cartan_bump_hasFDerivAt (G := G) (E := E) (F := F) hr_pos
  exact ⟨χ, hnn, hsupp, hpos, fun h ↦ (hfd h).choose_spec.differentiableAt⟩

end BumpIntegral

end LieGroup

namespace ContRepresentation

variable {G E V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

include E in
variable (E) in
/-- **Cartan's Differentiability Theorem** (local chart form): on any compact Hausdorff smooth Lie
group `G` modeled on a finite-dimensional real normed space `E`, for every finite-dimensional
complex normed space `V` and every norm-continuous `π : ContRepresentation ℂ G V`, the map
`v ↦ π (LieGroup.localChartInv G E v)` is Fréchet differentiable at `0 : E`. -/
theorem differentiableAt_comp_localChartInv (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    DifferentiableAt ℝ (fun v : E ↦ π (LieGroup.localChartInv G E v)) 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  borelize G
  let g := LieGroup.localChartInv G E
  have hg_cont : ContinuousAt g 0 := LieGroup.continuousAt_localChartInv_zero
  have hsub_cont : ContinuousAt (fun w : E ↦ ‖(1 : V →L[ℂ] V) - π (g w)‖) 0 :=
    (continuous_norm.comp (continuous_const.sub hπ)).continuousAt.comp hg_cont
  have hlt0 : ‖(1 : V →L[ℂ] V) - π (g 0)‖ < 1 / 2 := by
    simp [g]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hsub_cont.eventually (gt_mem_nhds hlt0))
  obtain ⟨χ, hχ_nn, hχ_supp, hIχ_pos, hχ_diff⟩ :=
    LieGroup.exists_cartan_bump_differentiableAt (G := G) (E := E) (F := V →L[ℂ] V) hr_pos
  set μ := TauCeti.haarProb G
  let Iχ : ℝ := ∫ y, χ y ∂μ
  let πC : C(G, V →L[ℂ] V) := ⟨π, hπ⟩
  let Mχ : V →L[ℂ] V := ∫ y, χ y • π y ∂μ
  have hχ_int : Integrable χ μ :=
    χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hπ_int : Integrable (fun y : G ↦ χ y • π y) μ :=
    (χ.continuous.smul hπ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMχ_unit : IsUnit Mχ := by
    let A : V →L[ℂ] V := Iχ⁻¹ • Mχ
    have hdiff_A : (1 : V →L[ℂ] V) - A = Iχ⁻¹ • ∫ y, χ y • ((1 : V →L[ℂ] V) - π y) ∂μ := by
      have hi1 : Integrable (fun y : G ↦ χ y • (1 : V →L[ℂ] V)) μ := hχ_int.smul_const _
      have hfun : (fun y : G ↦ χ y • ((1 : V →L[ℂ] V) - π y)) =
          fun y ↦ χ y • (1 : V →L[ℂ] V) - χ y • π y := funext fun y ↦ smul_sub _ _ _
      rw [hfun, integral_sub hi1 hπ_int, integral_smul_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hIχ_pos.ne', one_smul]
    have hpt : ∀ y : G, ‖χ y • ((1 : V →L[ℂ] V) - π y)‖ ≤ χ y * (1 / 2) := fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hχ_nn y)]
      by_cases hy0 : χ y = 0
      · simp [hy0]
      · obtain ⟨w, hw, rfl⟩ := hχ_supp (Function.mem_support.mpr hy0)
        exact mul_le_mul_of_nonneg_left (hr_ball hw).le (hχ_nn _)
    have hint_bd : ‖∫ y, χ y • ((1 : V →L[ℂ] V) - π y) ∂μ‖ ≤ Iχ * (1 / 2) :=
      (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hχ_int.mul_const (1 / 2))
        (Filter.Eventually.of_forall hpt)).trans_eq (integral_mul_const (1 / 2) χ))
    have hnorm_lt : ‖(1 : V →L[ℂ] V) - A‖ < 1 := by
      rw [hdiff_A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hIχ_pos.le)]
      have hle : Iχ⁻¹ * ‖∫ y, χ y • ((1 : V →L[ℂ] V) - π y) ∂μ‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hIχ_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hIχ_pos.ne' (1 / 2))
      linarith
    have hA_unit : IsUnit A := by
      simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm_lt
    have hM_eq : Mχ = algebraMap ℝ (V →L[ℂ] V) Iχ * A := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
        mul_inv_cancel₀ hIχ_pos.ne', one_smul]
    rw [hM_eq]
    exact ((IsUnit.mk0 Iχ hIχ_pos.ne').map _).mul hA_unit
  obtain ⟨uM, huM⟩ := hMχ_unit
  let Rinv : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
    (ContinuousLinearMap.mul ℝ (V →L[ℂ] V)).flip (↑uM⁻¹ : V →L[ℂ] V)
  have hconv_eq : ∀ v : E,
      π (g v) = Rinv (∫ y, χ ((g v)⁻¹ * y) • πC y ∂μ) := fun v ↦ by
    have h1 : (∫ y, χ ((g v)⁻¹ * y) • πC y ∂μ) = ∫ z, χ z • π (g v * z) ∂μ := by
      have h1a : (∫ y, χ ((g v)⁻¹ * y) • πC y ∂μ) =
          ∫ y, χ ((g v)⁻¹ * y) • π (g v * ((g v)⁻¹ * y)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          change χ ((g v)⁻¹ * y) • π y = χ ((g v)⁻¹ * y) • π (g v * ((g v)⁻¹ * y))
          rw [mul_inv_cancel_left])
      exact h1a.trans (integral_mul_left_eq_self (μ := μ) (fun z : G ↦ χ z • π (g v * z)) (g v)⁻¹)
    let L : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) := ContinuousLinearMap.mul ℝ (V →L[ℂ] V) (π (g v))
    have h2 : (fun z : G ↦ χ z • π (g v * z)) = fun z : G ↦ L (χ z • π z) := by
      ext z w
      simp [L, map_mul]
    have hprod : (∫ y, χ ((g v)⁻¹ * y) • πC y ∂μ) = π (g v) * Mχ := by
      rw [h1, h2, L.integral_comp_comm hπ_int]
      rfl
    have hright : Mχ * (↑uM⁻¹ : V →L[ℂ] V) = 1 := by rw [← huM]; exact Units.mul_inv uM
    change π (g v) = (∫ y, χ ((g v)⁻¹ * y) • πC y ∂μ) * (↑uM⁻¹ : V →L[ℂ] V)
    rw [hprod, mul_assoc, hright, mul_one]
  exact (Rinv.differentiableAt.comp 0 (hχ_diff πC)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hconv_eq)

/-- **Cartan's Differentiability Theorem** (manifold form): every norm-continuous finite-dimensional
complex representation `π : ContRepresentation ℂ G V` of a compact Hausdorff smooth Lie group `G`
is manifold-differentiable at `1 : G`. -/
theorem mdifferentiableAt_one (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) π 1 := by
  rw [mdifferentiableAt_iff]
  refine ⟨hπ.continuousAt, ?_⟩
  have hsub : DifferentiableAt ℝ (fun u : E ↦ u - chartAt E (1 : G) 1)
      ((extChartAt 𝓘(ℝ, E) (1 : G)) 1) := differentiableAt_id.sub (differentiableAt_const _)
  have h0 : (extChartAt 𝓘(ℝ, E) (1 : G)) 1 - chartAt E (1 : G) 1 = 0 := by simp
  have hcomp : DifferentiableAt ℝ
      ((fun v : E ↦ π (LieGroup.localChartInv G E v)) ∘ fun u : E ↦ u - chartAt E (1 : G) 1)
      ((extChartAt 𝓘(ℝ, E) (1 : G)) 1) :=
    DifferentiableAt.comp ((extChartAt 𝓘(ℝ, E) (1 : G)) 1)
      (h0.symm ▸ differentiableAt_comp_localChartInv E π hπ) hsub
  have heq : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) (1 : G) π =
      (fun v : E ↦ π (LieGroup.localChartInv G E v)) ∘ fun u : E ↦ u - chartAt E (1 : G) 1 := by
    ext u w
    simp [writtenInExtChartAt, LieGroup.localChartInv, add_sub_cancel]
  rw [heq]
  exact hcomp.differentiableWithinAt

end ContRepresentation

namespace TauCeti.IrrepModel

/-- Every irreducible continuous unitary representation model `M : TauCeti.IrrepModel ℂ G` of a
compact Hausdorff smooth Lie group `G` is Fréchet differentiable along
`LieGroup.localChartInv G E` at `0 : E`. -/
theorem differentiableAt_rep_comp_localChartInv {G E : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (M : TauCeti.IrrepModel ℂ G) :
    DifferentiableAt ℝ (fun v : E ↦ M.rep (LieGroup.localChartInv G E v)) 0 :=
  ContRepresentation.differentiableAt_comp_localChartInv E M.rep M.continuous_rep

end TauCeti.IrrepModel

end CartanSmoothing
