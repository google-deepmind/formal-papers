module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.FreeLcs.Basic
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Analysis.LocallyConvex.WeakDual

import PaperLib.Analysis.LocallyConvex.BanachDisk
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Quasibarrelled Spaces and the Buchwalter--Schmets Theorem

This module develops quasibarrelled locally convex spaces and the duality, quasibarrelledness, and
Buchwalter--Schmets barrelledness theory of $C_p(X, \mathbb{K})$ for
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, built on the canonical free locally convex space
`LocallyConvex.FreeLocallyConvexSpace 𝕜 X` and `TopologicalSpace.IsFunctionallyBounded` from
`PaperLib.Analysis.LocallyConvex.FreeLcs.Basic`:

1. **Quasibarrelled spaces (`LocallyConvex.QuasibarrelledSpace`)**: strong-bounded dual sets are
   equicontinuous; barrelled and bornological spaces are quasibarrelled; bornivorous-barrel
   characterization; and every quasibarrelled space carries its Mackey topology
   (`LocallyConvex.QuasibarrelledSpace.mackeySpace`).
2. **$C_p(X, \mathbb{K})$ duality, quasibarrelledness, and Buchwalter--Schmets**:
   `PointwiseContinuousMap.strongDualEquiv`, `LocallyConvex.IsFunctionallyBounded`,
   `T2Space.exists_pairwise_disjoint_open_mem`, Gabriyelyan's bounded-support theorem,
   `PointwiseContinuousMap.instQuasibarrelledSpace`, Buchwalter--Schmets, and `[Nontrivial]`
   witnesses.

## Main declarations

- `LocallyConvex.QuasibarrelledSpace`, `LocallyConvex.quasibarrelledSpace_iff`,
  `BarrelledSpace.toQuasibarrelledSpace`, `BornologicalSpace.toQuasibarrelledSpace`,
  `LocallyConvex.quasibarrelledSpace_iff_forall_isBarrel_isBornivorous_mem_nhds`,
  `LocallyConvex.QuasibarrelledSpace.mackeySpace`,
  `PointwiseContinuousMap.strongDualEquiv`, `LocallyConvex.IsFunctionallyBounded`,
  `T2Space.exists_pairwise_disjoint_open_mem`,
  `LocallyConvex.FreeLocallyConvexSpace.isFunctionallyBounded_iUnion_support_of_isVonNBounded`,
  `LocallyConvex.FreeLocallyConvexSpace.exists_finiteDimensional_superset_of_isVonNBounded`,
  `PointwiseContinuousMap.instQuasibarrelledSpace`,
  `PointwiseContinuousMap.barrelledSpace_iff_forall_isFunctionallyBounded_finite`.

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Bornology Filter Function Set Topology
open scoped BigOperators ComplexOrder NNReal Pointwise

/-! ### Part 1: Quasibarrelled spaces -/
namespace LocallyConvex
/-- A topological vector space `E` over a normed field `𝕜` is *quasibarrelled* if every
strong-bounded (`Bornology.IsVonNBounded 𝕜`) subset of `StrongDual 𝕜 E` lies in the polar of a
$0$-neighborhood in `E`. -/
class QuasibarrelledSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every strong-bounded subset of `StrongDual 𝕜 E` lies in the polar of a $0$-neighborhood. -/
  exists_mem_nhds_polar_of_isVonNBounded :
    ∀ H : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 H → ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U

/-- Characterization of `QuasibarrelledSpace 𝕜 E` via polars of $0$-neighborhoods. -/
theorem quasibarrelledSpace_iff (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : QuasibarrelledSpace 𝕜 E ↔
      ∀ H : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 H → ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U :=
  ⟨fun h ↦ h.exists_mem_nhds_polar_of_isVonNBounded, fun h ↦ ⟨h⟩⟩
end LocallyConvex

namespace StrongDual
open LocallyConvex
/-- In a quasibarrelled space, every strong-bounded subset of `StrongDual 𝕜 E` is contained in the
polar of some $0$-neighborhood of `E`. -/
theorem exists_mem_nhds_polar_of_isVonNBounded {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [QuasibarrelledSpace 𝕜 E]
    {H : Set (StrongDual 𝕜 E)} (hH : IsVonNBounded 𝕜 H) :
    ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U :=
  QuasibarrelledSpace.exists_mem_nhds_polar_of_isVonNBounded H hH

/-- A subset `H ⊆ StrongDual 𝕜 E` is von Neumann bounded iff uniformly bounded on bounded sets. -/
theorem isVonNBounded_iff_forall_isVonNBounded_bddAbove {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {H : Set (StrongDual 𝕜 E)} : IsVonNBounded 𝕜 H ↔
      ∀ B : Set E, IsVonNBounded 𝕜 B → ∃ r : ℝ, ∀ φ ∈ H, ∀ x ∈ B, ‖φ x‖ ≤ r := by
  rw [ContinuousLinearMap.isVonNBounded_iff]; refine forall₂_congr fun B _ ↦ ?_
  rw [NormedSpace.isVonNBounded_iff' 𝕜]; simp only [Set.mem_image2, forall_exists_index, and_imp]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun φ hφ x hx ↦ hr (φ x) φ hφ x hx rfl⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, fun _ φ hφ x hx h ↦ h ▸ hr φ hφ x hx⟩⟩

/-- In a quasibarrelled space over `[RCLike 𝕜]`, every strong-bounded dual set is equicontinuous. -/
theorem equicontinuous_of_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [QuasibarrelledSpace 𝕜 E] {H : Set (StrongDual 𝕜 E)} (hH : IsVonNBounded 𝕜 H) :
    Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) :=
  StrongDual.equicontinuous_iff_exists_mem_nhds_polar.mpr
    (StrongDual.exists_mem_nhds_polar_of_isVonNBounded hH)
end StrongDual

namespace LocallyConvex
/-- Equicontinuity characterization of `QuasibarrelledSpace 𝕜 E` over `[RCLike 𝕜]`. -/
theorem quasibarrelledSpace_iff_equicontinuous_of_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] : QuasibarrelledSpace 𝕜 E ↔
      ∀ H : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 H →
        Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) := by
  simp_rw [StrongDual.equicontinuous_iff_exists_mem_nhds_polar]; exact quasibarrelledSpace_iff 𝕜 E

private lemma strongDual_iSup_bddAbove {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {H : Set (StrongDual 𝕜 E)} (hH : IsVonNBounded 𝕜 H) :
    BddAbove (Set.range fun φ : H ↦ φ.val.toSeminorm) := by
  rw [Seminorm.bddAbove_range_iff]; intro x
  obtain ⟨r, hr⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH
    {x} (isVonNBounded_singleton x)
  exact ⟨r, forall_mem_range.mpr fun φ ↦ hr φ.val φ.property x rfl⟩

private lemma exists_mem_nhds_polar_of_iSup_continuous {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {H : Set (StrongDual 𝕜 E)}
    (hbdd : BddAbove (Set.range fun φ : H ↦ φ.val.toSeminorm))
    (hcont : Continuous ⇑(⨆ φ : H, φ.val.toSeminorm)) :
    ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U := by
  by_cases hH : H.Nonempty
  · have : Nonempty H := hH.to_subtype
    refine ⟨(⨆ φ : H, φ.val.toSeminorm).closedBall 0 1, mem_of_superset
      (Seminorm.ball_mem_nhds hcont one_pos) (Seminorm.ball_subset_closedBall _ _ _),
      fun φ hφ x hx ↦ ?_⟩
    rw [Seminorm.mem_closedBall_zero, Seminorm.iSup_apply hbdd] at hx
    exact (le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd x) ⟨φ, hφ⟩).trans hx
  · rw [Set.not_nonempty_iff_eq_empty] at hH; subst hH; exact ⟨Set.univ, Filter.univ_mem, by simp⟩
end LocallyConvex

namespace BarrelledSpace
open LocallyConvex
/-- Every barrelled topological vector space over a nontrivially normed field is quasibarrelled. -/
instance (priority := 100) toQuasibarrelledSpace {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] : QuasibarrelledSpace 𝕜 E where
  exists_mem_nhds_polar_of_isVonNBounded H hH := by
    have hbdd := strongDual_iSup_bddAbove hH
    have hcont : Continuous ⇑(⨆ φ : H, φ.val.toSeminorm) := by
      rw [Seminorm.coe_iSup_eq hbdd]
      exact Seminorm.continuous_iSup _ (fun φ ↦ continuous_norm.comp φ.val.continuous) hbdd
    exact exists_mem_nhds_polar_of_iSup_continuous hbdd hcont
end BarrelledSpace

namespace BornologicalSpace
open LocallyConvex
/-- Every bornological topological vector space over a nontrivially normed field is
quasibarrelled. -/
instance (priority := 100) toQuasibarrelledSpace {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E] : QuasibarrelledSpace 𝕜 E where
  exists_mem_nhds_polar_of_isVonNBounded H hH := by
    by_cases hHne : H.Nonempty
    · have : Nonempty H := hHne.to_subtype; have hbdd := strongDual_iSup_bddAbove hH
      have hborn : (⨆ φ : H, φ.val.toSeminorm).IsBornivorous := fun B hB ↦ by
        obtain ⟨r, hr⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH B hB
        exact ⟨r, forall_mem_image.mpr fun x hx ↦ by
          rw [Seminorm.iSup_apply hbdd]; exact ciSup_le fun φ ↦ hr φ.val φ.property x hx⟩
      exact exists_mem_nhds_polar_of_iSup_continuous hbdd
        (Seminorm.continuous_of_isBornivorous hborn)
    · rw [Set.not_nonempty_iff_eq_empty] at hHne; subst hHne
      exact ⟨Set.univ, Filter.univ_mem, by simp⟩
end BornologicalSpace

namespace LocallyConvex
/-- **Bornivorous-Barrel Characterization of Quasibarrelled Spaces**: a locally convex space `E`
over `𝕜 ∈ {ℝ, ℂ}` is quasibarrelled iff every bornivorous barrel in `E` is a $0$-neighborhood. -/
theorem quasibarrelledSpace_iff_forall_isBarrel_isBornivorous_mem_nhds {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    QuasibarrelledSpace 𝕜 E ↔
      ∀ T : Set E, IsBarrel 𝕜 T → Bornology.IsBornivorous 𝕜 T → T ∈ 𝓝 (0 : E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  constructor
  · intro hqb T hT hT_born
    have hpol_bdd : IsVonNBounded 𝕜 (StrongDual.polar 𝕜 T) := by
      rw [StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove]; intro B hB
      obtain ⟨r, hr_pos, hr⟩ := (hT_born B hB).exists_pos
      refine ⟨r, fun φ hφ x hx ↦ ?_⟩
      obtain ⟨t, ht, hxt⟩ := hr (r : 𝕜) (by simp [abs_of_pos hr_pos]) hx
      rw [← hxt, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (hφ t ht)
    obtain ⟨U, hU, hTU⟩ := hqb.exists_mem_nhds_polar_of_isVonNBounded _ hpol_bdd
    refine mem_of_superset hU ?_
    calc U ⊆ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 U) :=
          (topDualPairing 𝕜 E).flip.subset_bipolar U
      _ ⊆ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) :=
          (topDualPairing 𝕜 E).polar_antitone hTU
      _ = closure T := hT.absConvex.bipolar_eq_closure hT.nonempty
      _ = T := hT.isClosed.closure_eq
  · intro hbar; refine ⟨fun H hH ↦ ?_⟩
    have hT_abs : AbsConvex 𝕜 ((topDualPairing 𝕜 E).polar H) :=
      ⟨balanced_iff_smul_mem.mpr fun a ha x hx φ hφ ↦ by
        rw [topDualPairing_apply, map_smul, norm_smul]
        exact (mul_le_mul ha (hx φ hφ) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1),
      fun x hx y hy a b ha hb hab φ hφ ↦ by
        obtain ⟨ra, hra, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ha
        obtain ⟨rb, hrb, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hb
        have hrab : ra + rb = 1 := by simpa using congrArg RCLike.re hab
        rw [topDualPairing_apply, map_add, map_smul, map_smul]
        refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq hrab)
        · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hra]
          exact mul_le_of_le_one_right hra (hx φ hφ)
        · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hrb]
          exact mul_le_of_le_one_right hrb (hy φ hφ)⟩
    have hT_barrel : IsBarrel 𝕜 ((topDualPairing 𝕜 E).polar H) := by
      refine ⟨by rw [LinearMap.polar_eq_iInter]; exact isClosed_biInter fun φ _ ↦
        isClosed_le φ.continuous.norm continuous_const, fun x ↦ ?_, hT_abs⟩
      obtain ⟨M, hM⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH
        {x} (isVonNBounded_singleton x)
      refine Absorbs.of_norm ⟨max M 0 + 1, fun c hc y hy ↦ ?_⟩; rw [mem_singleton_iff.mp hy]
      have hc_abs : max M 0 + 1 ≤ |c| := by rwa [Real.norm_eq_abs] at hc
      have hc_pos : 0 < |c| := lt_of_lt_of_le (by positivity) hc_abs
      rw [mem_smul_set_iff_inv_smul_mem₀ (abs_pos.mp hc_pos)]; intro φ hφ
      rw [topDualPairing_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul,
        RCLike.norm_ofReal, abs_inv, ← div_eq_inv_mul, div_le_one hc_pos]
      exact ((hM φ hφ x rfl).trans (le_max_left M 0)).trans ((lt_add_one _).le.trans hc_abs)
    have hT_born : Bornology.IsBornivorous 𝕜 ((topDualPairing 𝕜 E).polar H) := fun B hB ↦ by
      obtain ⟨M, hM⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH B hB
      refine Absorbs.of_norm ⟨max M 0 + 1, fun c hc x hx ↦ ?_⟩
      have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
      rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hc_pos)]; intro φ hφ
      rw [topDualPairing_apply, map_smul, norm_smul, norm_inv, ← div_eq_inv_mul, div_le_one hc_pos]
      exact ((hM φ hφ x hx).trans (le_max_left M 0)).trans ((lt_add_one _).le.trans hc)
    exact ⟨(topDualPairing 𝕜 E).polar H, hbar _ hT_barrel hT_born,
      (topDualPairing 𝕜 E).subset_bipolar H⟩

private lemma isVonNBounded_strongDual_of_isMackeyDisk {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {K : Set (StrongDual 𝕜 E)}
    (hK : (topDualPairing 𝕜 E).flip.IsMackeyDisk K) : IsVonNBounded 𝕜 K := by
  let Kw : Set (WeakDual 𝕜 E) := StrongDual.toWeakDual '' K
  have hKw_cpt : IsCompact Kw := hK.isCompact
  have hKw_bd : IsBoundedDisk Kw := by
    refine ⟨⟨0, hK.zero_mem, rfl⟩, ?_, hK.convex.linear_image
        ((StrongDual.toWeakDual (𝕜 := 𝕜) (E := E)).restrictScalars ℝ).toLinearMap,
      hKw_cpt.isVonNBounded ℝ⟩
    rintro c hc _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨(c : 𝕜) • φ, hK.balanced (c : 𝕜) (by simpa using hc) (smul_mem_smul_set hφ),
      (RCLike.real_smul_eq_coe_smul (K := 𝕜) c φ).symm⟩
  have hKw_comp : CompleteSpace (DiskSpan Kw) := by
    let _ : IsBoundedDisk Kw := hKw_bd
    let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
    have : IsUniformAddGroup (WeakDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
    obtain ⟨C, _, hC⟩ := hv.isBounded_range.exists_pos_norm_le
    have hc_cpt : ∀ r : ℝ, IsCompact (r • Kw) := fun r ↦ by
      rw [← Set.image_smul]; exact hKw_cpt.image (continuous_const_smul r)
    obtain ⟨x, _, hx_lim⟩ := cauchySeq_tendsto_of_isComplete (hc_cpt (C + 1)).isComplete
      (fun n ↦ DiskSpan.norm_lt_imp_mem_smul ((hC (v n) ⟨n, rfl⟩).trans_lt (lt_add_one C)))
      ((diskSpanInclusion Kw).uniformContinuous.comp_cauchySeq hv)
    have hx_sub : ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (v n : WeakDual 𝕜 E) - x ∈ ε • Kw :=
      fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv ε hε
        refine ⟨N, fun n hn ↦ (hc_cpt ε).isClosed.mem_of_tendsto
          (tendsto_const_nhds.sub hx_lim) ((eventually_ge_atTop N).mono fun m hm ↦ ?_)⟩
        have hdist : ‖v n - v m‖ < ε := by simpa [dist_eq_norm] using hN n hn m hm
        exact DiskSpan.norm_lt_imp_mem_smul hdist
    obtain ⟨N₀, hN₀⟩ := hx_sub 1 one_pos; obtain ⟨k, hk, hkx⟩ := hN₀ N₀ le_rfl
    change (1 : ℝ) • k = (v N₀ : WeakDual 𝕜 E) - x at hkx
    have hx_span : x ∈ Submodule.span ℝ Kw := by
      rw [show x = (v N₀ : WeakDual 𝕜 E) - (1 : ℝ) • k by rw [hkx]; abel]
      exact (Submodule.span ℝ Kw).sub_mem (v N₀).coe_mem
        ((Submodule.span ℝ Kw).smul_mem 1 (Submodule.subset_span hk))
    refine ⟨DiskSpan.ofMem Kw hx_span, tendsto_iff_norm_sub_tendsto_zero.mpr
      (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
    obtain ⟨N, hN⟩ := hx_sub (ε / 2) (by positivity); refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (DiskSpan.norm_le_of_mem_smul (by positivity)
      (by simpa [DiskSpan.coe_sub] using hN n hn)).trans_lt (half_lt_self hε)
  rw [StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove]; intro S hS
  let _ : IsBoundedDisk Kw := hKw_bd; let _ : CompleteSpace (DiskSpan Kw) := hKw_comp
  let Λ : S → DiskSpan Kw →L[ℝ] 𝕜 := fun x ↦
    { toFun := fun ψ ↦ (ψ : WeakDual 𝕜 E) x.val, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl,
      cont := WeakDual.continuous_eval (diskSpanInclusion Kw).continuous x.val }
  obtain ⟨C, hC⟩ := banach_steinhaus (g := Λ) fun ψ ↦ by
    obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).mp
      (hS.image (WeakDual.toStrongDual (ψ : WeakDual 𝕜 E)))
    exact ⟨C, fun x ↦ hC _ (mem_image_of_mem _ x.property)⟩
  refine ⟨max C 0, fun φ hφ x hx ↦ ?_⟩
  let ψφ : DiskSpan Kw := DiskSpan.ofMem Kw (Submodule.subset_span (mem_image_of_mem _ hφ))
  exact ((Λ ⟨x, hx⟩).le_opNorm ψφ).trans ((mul_le_mul ((hC ⟨x, hx⟩).trans (le_max_left C 0))
    (DiskSpan.norm_le_one_of_mem (mem_image_of_mem _ hφ)) (norm_nonneg _)
    (le_max_right C 0)).trans_eq (mul_one _))

/-- Every quasibarrelled locally convex space over `𝕜 ∈ {ℝ, ℂ}` carries its Mackey topology
`μ(E, E')`. -/
theorem QuasibarrelledSpace.mackeySpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasibarrelledSpace 𝕜 E] :
    (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology := by
  let B := (topDualPairing 𝕜 E).flip
  have hcompat : ∀ φ : E →ₗ[𝕜] 𝕜, Continuous φ ↔ ∃ y : StrongDual 𝕜 E, ∀ x : E, φ x = B x y :=
    fun φ ↦ ⟨fun hφ ↦ ⟨⟨φ, hφ⟩, fun _ ↦ rfl⟩, fun ⟨y, hy⟩ ↦ (funext hy : ⇑φ = ⇑y) ▸ y.continuous⟩
  have hle : B.mackeyTopology ≤ (inferInstance : TopologicalSpace E) :=
    (B.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin inferInstance inferInstance
      inferInstance).mp hcompat |>.1
  refine le_antisymm ((@continuous_id_iff_le E inferInstance B.mackeyTopology).mp
    (WithSeminorms.continuous_of_continuous_comp (MackeySpace.withSeminorms B)
      (toMackeySpace B).toLinearMap fun K ↦ by
        obtain ⟨U, hU, hKU⟩ := StrongDual.exists_mem_nhds_polar_of_isVonNBounded (𝕜 := 𝕜) (E := E)
          (isVonNBounded_strongDual_of_isMackeyDisk K.property)
        refine Seminorm.continuous' (r := 1) (mem_of_superset hU fun x hx ↦ ?_)
        rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply, MackeySpace.seminormFamily_apply]
        change B.mackeySeminorm K.val K.property x ≤ 1
        exact (LinearMap.mackeySeminorm_le_iff B K.property).mpr fun φ hφ ↦ hKU hφ x hx)) hle

/-- Canonical continuous linear equivalence identifying a quasibarrelled space `E` with
`MackeySpace (topDualPairing 𝕜 E).flip`. -/
@[expose] def QuasibarrelledSpace.toMackeySpaceCLE {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasibarrelledSpace 𝕜 E] :
    E ≃L[𝕜] MackeySpace (topDualPairing 𝕜 E).flip where
  __ := toMackeySpace (topDualPairing 𝕜 E).flip
  continuous_toFun := by
    change @Continuous E E inferInstance ((topDualPairing 𝕜 E).flip.mackeyTopology) id
    rw [continuous_id_iff_le]; exact (QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜) (E := E)).le
  continuous_invFun := by
    change @Continuous E E ((topDualPairing 𝕜 E).flip.mackeyTopology) inferInstance id
    rw [continuous_id_iff_le]; exact (QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜) (E := E)).ge

@[simp, grind =] theorem QuasibarrelledSpace.toMackeySpaceCLE_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [QuasibarrelledSpace 𝕜 E] (x : E) :
    (QuasibarrelledSpace.toMackeySpaceCLE (𝕜 := 𝕜) x : MackeySpace (topDualPairing 𝕜 E).flip) =
      toMackeySpace (topDualPairing 𝕜 E).flip x := rfl
end LocallyConvex

/-! ### Part 2: `C_p(X, 𝕜)` duality, quasibarrelledness, and Buchwalter--Schmets -/
section PointwiseContinuousMapDuality
variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

namespace PointwiseContinuousMap
open LocallyConvex

variable (𝕜 X) in
/-- Point evaluation at `x : X` as a continuous `𝕜`-linear functional on `C_p(X, 𝕜)`. -/
@[expose] def evalCLM (x : X) : StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) where
  toFun f := f x; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := continuous_eval_const x
@[simp, grind =] theorem evalCLM_apply (x : X) (f : PointwiseContinuousMap X 𝕜) :
    evalCLM 𝕜 X x f = f x := rfl

variable (𝕜 X) in
/-- The topology of `C_p(X, 𝕜)` is generated by the point-evaluation seminorms `f ↦ ‖f x‖`. -/
theorem withSeminorms : WithSeminorms (fun x : X ↦ (evalCLM 𝕜 X x).toLinearMap.toSeminorm) := by
  let p := withSeminorms_pi (fun _ : X ↦ norm_withSeminorms 𝕜 𝕜)
  let F : PointwiseContinuousMap X 𝕜 →ₗ[𝕜] (X → 𝕜) :=
    { toFun := fun f x ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((isInducing_coeFn (X := X) (Y := 𝕜)).withSeminorms (f := F) p).congr_equiv
    (Equiv.sigmaUnique _ _).symm

/-- `PointwiseContinuousMap X 𝕜` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (PointwiseContinuousMap X 𝕜) :=
  (withSeminorms 𝕜 X).toLocallyConvexSpace

/-- A subset `D` of `PointwiseContinuousMap X 𝕜` is von Neumann bounded iff pointwise bounded. -/
theorem isVonNBounded_iff_forall_bddAbove {D : Set (PointwiseContinuousMap X 𝕜)} :
    IsVonNBounded 𝕜 D ↔
      ∀ x : X, BddAbove ((fun f : PointwiseContinuousMap X 𝕜 ↦ ‖f x‖) '' D) :=
  (withSeminorms 𝕜 X).isVonNBounded_iff_seminorm_bddAbove

variable (𝕜 X) in
/-- Canonical `𝕜`-linear map `FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] StrongDual 𝕜 (C_p(X, 𝕜))`. -/
@[expose] def toStrongDual :
    FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) where
  toFun μ :=
    { toFun := fun f ↦ Finsupp.linearCombination 𝕜 f μ.toFinsupp
      map_add' := fun f g ↦ by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_apply, smul_eq_mul,
          Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
      cont := by
        have heq : (fun f : PointwiseContinuousMap X 𝕜 ↦
              Finsupp.linearCombination 𝕜 f μ.toFinsupp) =
            fun f ↦ ∑ x ∈ μ.support, μ.toFinsupp x * f x := by ext f; rfl
        rw [heq]; fun_prop }
  map_add' μ ν := by
    ext f; change FreeLocallyConvexSpace.liftLinear (𝕜 := 𝕜) f (μ + ν) =
      FreeLocallyConvexSpace.liftLinear (𝕜 := 𝕜) f μ +
        FreeLocallyConvexSpace.liftLinear (𝕜 := 𝕜) f ν
    rw [map_add]
  map_smul' c μ := by
    ext f; change FreeLocallyConvexSpace.liftLinear (𝕜 := 𝕜) f (c • μ) =
      c • FreeLocallyConvexSpace.liftLinear (𝕜 := 𝕜) f μ
    rw [map_smul]

@[simp, grind =] theorem toStrongDual_apply (μ : FreeLocallyConvexSpace 𝕜 X)
    (f : PointwiseContinuousMap X 𝕜) :
    toStrongDual 𝕜 X μ f = Finsupp.linearCombination 𝕜 f μ.toFinsupp := rfl

/-- **Duality of $C_p(X, \mathbb{K})$**: for a Tychonoff space `X`, `FreeLocallyConvexSpace 𝕜 X` is
canonically `𝕜`-linearly isomorphic to `StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)`. -/
@[expose] def strongDualEquiv [T35Space X] :
    FreeLocallyConvexSpace 𝕜 X ≃ₗ[𝕜] StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) := by
  refine LinearEquiv.ofBijective (toStrongDual 𝕜 X) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro μ hμ; by_contra hne
    obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr
      fun h ↦ hne (FreeLocallyConvexSpace.toFinsupp_injective h)
    classical
    let K : Set X := ((μ.support.erase x₀ : Finset X) : Set X)
    obtain ⟨g, hc, hx0, hgK⟩ := CompletelyRegularSpace.completely_regular x₀ K
      (Finset.finite_toSet _).isClosed (by simp [K])
    let f : C(X, 𝕜) := ⟨fun x ↦ ((1 - (g x : ℝ) : ℝ) : 𝕜),
      RCLike.continuous_ofReal.comp (continuous_const.sub (continuous_subtypeVal.comp hc))⟩
    have h0 : toStrongDual 𝕜 X μ (ofContinuousMap f) = 0 := by rw [hμ]; rfl
    rw [toStrongDual_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single x₀
      (fun x hx hne' ↦ by
        have hmx : x ∈ K := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne', hx⟩)
        simp [f, congrArg Subtype.val (hgK hmx)]) (fun h ↦ absurd hx₀ h)] at h0
    change μ.toFinsupp x₀ * ((1 - (g x₀ : ℝ) : ℝ) : 𝕜) = 0 at h0
    rw [hx0] at h0; simp only [Set.Icc.coe_zero, sub_zero, RCLike.ofReal_one, mul_one] at h0
    exact (Finsupp.mem_support_iff.mp hx₀) h0
  · intro Φ; classical
    obtain ⟨S, C, _, hC⟩ := Seminorm.bound_of_continuous (withSeminorms 𝕜 X)
      ((normSeminorm 𝕜 𝕜).comp Φ.toLinearMap) Φ.continuous.norm
    let R : PointwiseContinuousMap X 𝕜 →ₗ[𝕜] (S → 𝕜) :=
      { toFun := fun f x ↦ f x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker : LinearMap.ker R ≤ LinearMap.ker Φ.toLinearMap := fun f hf ↦ by
      rw [LinearMap.mem_ker] at hf ⊢
      have hsup : (S.sup fun x : X ↦ (evalCLM 𝕜 X x).toLinearMap.toSeminorm) f ≤ 0 :=
        Seminorm.finset_sup_apply_le le_rfl fun x hx ↦ by
          have hfx : f x = 0 := congrFun hf ⟨x, hx⟩; simp [hfx]
      exact norm_eq_zero.mp (le_antisymm ((hC f).trans
        (mul_nonpos_of_nonneg_of_nonpos C.coe_nonneg hsup)) (norm_nonneg _))
    obtain ⟨G, hG⟩ := ((LinearMap.ker R).liftQ Φ.toLinearMap hker |>.comp
      R.quotKerEquivRange.symm.toLinearMap).exists_extend
    let c : X → 𝕜 := fun x ↦ if hx : x ∈ S then G (Pi.single ⟨x, hx⟩ (1 : 𝕜)) else 0
    refine ⟨∑ x ∈ S, c x • LocallyConvex.FreeLocallyConvexSpace.of x, ?_⟩
    ext f; rw [toStrongDual_apply]
    have hsum : (∑ x ∈ S, c x • LocallyConvex.FreeLocallyConvexSpace.of x).toFinsupp =
        ∑ x ∈ S, Finsupp.single x (c x) := by
      change LocallyConvex.FreeLocallyConvexSpace.toFinsuppEquiv
        (∑ x ∈ S, c x • LocallyConvex.FreeLocallyConvexSpace.of x) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp [LocallyConvex.FreeLocallyConvexSpace.toFinsupp_of]
    rw [hsum, map_sum]; simp_rw [Finsupp.linearCombination_single, smul_eq_mul]
    rw [← (by simpa [R.quotKerEquivRange_symm_apply_image] using
      LinearMap.congr_fun hG ⟨R f, LinearMap.mem_range_self R f⟩ : G (R f) = Φ f)]
    have hRf : R f = ∑ x : S, f x.val • Pi.single x (1 : 𝕜) := by
      ext y; simp [R, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hRf, map_sum]
    simp_rw [map_smul, smul_eq_mul]; rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [c, x.property, mul_comm]

@[simp, grind =] theorem strongDualEquiv_apply [T35Space X] (μ : FreeLocallyConvexSpace 𝕜 X)
    (f : PointwiseContinuousMap X 𝕜) :
    strongDualEquiv (𝕜 := 𝕜) (X := X) μ f = Finsupp.linearCombination 𝕜 f μ.toFinsupp := rfl

end PointwiseContinuousMap
end PointwiseContinuousMapDuality

namespace LocallyConvex
/-- A subset `s : Set X` is *functionally bounded* if `f '' s` is bounded for all `f : C(X, ℝ)`. -/
abbrev IsFunctionallyBounded {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  TopologicalSpace.IsFunctionallyBounded s
theorem isFunctionallyBounded_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsFunctionallyBounded s = ∀ f : C(X, ℝ), Bornology.IsBounded (f '' s) :=
  TopologicalSpace.isFunctionallyBounded_def s
/-- Characterization of `IsFunctionallyBounded`. -/
@[grind =] theorem isFunctionallyBounded_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsFunctionallyBounded s ↔ ∀ f : C(X, ℝ), Bornology.IsBounded (f '' s) :=
  TopologicalSpace.isFunctionallyBounded_iff

/-- Functional boundedness over `ℝ` is equivalent to functional boundedness against `C(X, 𝕜)`
for any `𝕜` with `[RCLike 𝕜]`. -/
theorem isFunctionallyBounded_iff_forall_continuousMap_rclike (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] {s : Set X} :
    IsFunctionallyBounded s ↔ ∀ f : C(X, 𝕜), Bornology.IsBounded (f '' s) :=
  TopologicalSpace.isFunctionallyBounded_iff_forall_continuousMap_rclike 𝕜

/-- The empty set is functionally bounded. -/
theorem isFunctionallyBounded_empty {X : Type*} [TopologicalSpace X] :
    IsFunctionallyBounded (∅ : Set X) := TopologicalSpace.isFunctionallyBounded_empty
/-- Any subset of a functionally bounded set is functionally bounded. -/
theorem IsFunctionallyBounded.subset {X : Type*} [TopologicalSpace X] {s t : Set X}
    (ht : IsFunctionallyBounded t) (hst : s ⊆ t) : IsFunctionallyBounded s :=
  TopologicalSpace.IsFunctionallyBounded.subset ht hst
/-- The union of two functionally bounded sets is functionally bounded. -/
theorem IsFunctionallyBounded.union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsFunctionallyBounded s) (ht : IsFunctionallyBounded t) :
    IsFunctionallyBounded (s ∪ t) :=
  TopologicalSpace.IsFunctionallyBounded.union hs ht
/-- The closure of a functionally bounded set is functionally bounded. -/
theorem IsFunctionallyBounded.closure {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsFunctionallyBounded s) : IsFunctionallyBounded (closure s) :=
  TopologicalSpace.IsFunctionallyBounded.closure hs
/-- Every compact set is functionally bounded. -/
theorem IsFunctionallyBounded.of_isCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) : IsFunctionallyBounded s :=
  _root_.IsCompact.isFunctionallyBounded hs

private lemma exists_continuousMap_eq_one_eqOn_zero {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [CompletelyRegularSpace X] (K : Set X) (hK : IsClosed K)
    (x₀ : X) (hx₀ : x₀ ∉ K) : ∃ f : C(X, 𝕜), f x₀ = 1 ∧ EqOn f 0 K := by
  obtain ⟨h, hc, hx0, hhK⟩ := CompletelyRegularSpace.completely_regular x₀ K hK hx₀
  refine ⟨⟨fun x ↦ ((1 - (h x : ℝ) : ℝ) : 𝕜), RCLike.continuous_ofReal.comp
    (continuous_const.sub (continuous_subtypeVal.comp hc))⟩, by simp [hx0], fun x hx ↦ ?_⟩
  simp [congrArg Subtype.val (hhK hx)]
end LocallyConvex

namespace T2Space
private lemma exists_split_open_mem_of_infinite {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] {s V : Set X} (hVo : IsOpen V) (hsV : (s ∩ V).Infinite) :
    ∃ x : X, ∃ U V' : Set X, x ∈ s ∧ x ∈ U ∧ IsOpen U ∧ U ⊆ V ∧
      IsOpen V' ∧ (s ∩ V').Infinite ∧ V' ⊆ V ∧ Disjoint U V' := by
  let A : Set X := s ∩ V; have hA : A.Infinite := hsV
  obtain ⟨a, haA⟩ := hA.nonempty
  obtain ⟨b, hbA, hba⟩ := (hA.sdiff (Set.finite_singleton a)).nonempty
  obtain ⟨W₁, W₂, hW₁o, hW₂o, haW₁, hbW₂, hWdisj⟩ :=
    t2_separation fun h ↦ hba (mem_singleton_iff.mpr h.symm)
  by_cases hAW₁ : (A ∩ W₁).Infinite
  · refine ⟨b, V ∩ W₂, V ∩ W₁, hbA.1, ⟨hbA.2, hbW₂⟩, hVo.inter hW₂o, Set.inter_subset_left,
      hVo.inter hW₁o, by rwa [← Set.inter_assoc], Set.inter_subset_left,
      hWdisj.symm.mono Set.inter_subset_right Set.inter_subset_right⟩
  · obtain ⟨K, hK_nhds, hK_closed, hKV⟩ :=
      exists_mem_nhds_isClosed_subset ((hVo.inter hW₁o).mem_nhds ⟨haA.2, haW₁⟩)
    have hK_fin : (s ∩ K).Finite := (Set.not_infinite.mp hAW₁).subset fun z hz ↦
      ⟨⟨hz.1, (hKV hz.2).1⟩, (hKV hz.2).2⟩
    refine ⟨a, interior K, V \ K, haA.1, mem_interior_iff_mem_nhds.mpr hK_nhds, isOpen_interior,
      interior_subset.trans (hKV.trans Set.inter_subset_left), hVo.sdiff hK_closed, ?_,
      Set.sdiff_subset, Set.disjoint_left.mpr fun z hzU hzV ↦ hzV.2 (interior_subset hzU)⟩
    have heq : s ∩ (V \ K) = A \ (s ∩ K) := by ext z; simp [A]; tauto
    rw [heq]; exact hA.sdiff hK_fin

/-- In a regular Hausdorff space, any infinite subset `s` contains an injective sequence
`x : ℕ → X` admitting pairwise disjoint open neighborhoods `U : ℕ → Set X` with `x n ∈ U n`. -/
theorem exists_pairwise_disjoint_open_mem {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] {s : Set X} (hs : s.Infinite) :
    ∃ (x : ℕ → X) (U : ℕ → Set X), Function.Injective x ∧ (∀ n, x n ∈ s) ∧
      (∀ n, IsOpen (U n)) ∧ (∀ n, x n ∈ U n) ∧ Pairwise (Disjoint on U) := by
  classical
  let State : Type _ := { V : Set X // IsOpen V ∧ (s ∩ V).Infinite }
  let StepOut (V : Set X) : Type _ := { d : X × Set X × State //
    d.1 ∈ s ∧ d.1 ∈ d.2.1 ∧ IsOpen d.2.1 ∧ d.2.1 ⊆ V ∧ d.2.2.val ⊆ V ∧ Disjoint d.2.1 d.2.2.val }
  let nextStep (st : State) : StepOut st.val :=
    let h := exists_split_open_mem_of_infinite st.property.1 st.property.2
    let hV' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
      ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
        hV'.2.2.2.2.1, hV'.2.2.2.2.2.1⟩),
      hV'.1, hV'.2.1, hV'.2.2.1, hV'.2.2.2.1, hV'.2.2.2.2.2.2.1, hV'.2.2.2.2.2.2.2⟩
  let recState : ℕ → State :=
    Nat.rec ⟨Set.univ, isOpen_univ, by simpa using hs⟩ fun _ st ↦ (nextStep st).val.2.2
  let x : ℕ → X := fun n ↦ (nextStep (recState n)).val.1
  let U : ℕ → Set X := fun n ↦ (nextStep (recState n)).val.2.1
  have hanti : Antitone (fun n ↦ (recState n).val) :=
    antitone_nat_of_succ_le fun n ↦ (nextStep (recState n)).property.2.2.2.2.1
  have hdisj : Pairwise (Disjoint on U) := fun m n hmn ↦ by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (U i) (U j) := fun {i j} hij ↦
      (nextStep (recState i)).property.2.2.2.2.2.mono_right
        ((nextStep (recState j)).property.2.2.2.1.trans (hanti (Nat.succ_le_of_lt hij)))
    exact (lt_or_gt_of_ne hmn).elim hlt fun h ↦ (hlt h).symm
  have hxU : ∀ n, x n ∈ U n := fun n ↦ (nextStep (recState n)).property.2.1
  refine ⟨x, U, fun m n heq ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (hxU m)
    (heq ▸ hxU n), fun n ↦ (nextStep (recState n)).property.1,
    fun n ↦ (nextStep (recState n)).property.2.2.1, hxU, hdisj⟩
end T2Space

namespace LocallyConvex
private lemma exists_mem_support_norm_gt {𝕜 X : Type*} [Zero 𝕜] [TopologicalSpace X]
    {B : Set (FreeLocallyConvexSpace 𝕜 X)} {f : C(X, ℝ)}
    (hunb : ¬ Bornology.IsBounded (f '' (⋃ μ ∈ B, (μ.support : Set X)))) (F : Finset X) :
    ∃ μ ∈ B, ∃ x ∈ μ.support, (∑ y ∈ F, |f y|) + 5 < |f x| := by
  rw [isBounded_iff_forall_norm_le] at hunb; push Not at hunb
  obtain ⟨_, ⟨x, hxS, rfl⟩, hxR⟩ := hunb ((∑ y ∈ F, |f y|) + 5)
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hxS; rcases hxS with ⟨μ, hμB, hxμ⟩
  exact ⟨μ, hμB, x, hxμ, by simpa [Real.norm_eq_abs] using hxR⟩

private lemma pairwise_disjoint_preimage_Ioo {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)}
    {x : ℕ → X} (hgap_x : ∀ {i j : ℕ}, i ≠ j → 5 < |f (x i) - f (x j)|) :
    Pairwise (Disjoint on fun n : ℕ ↦ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1)) :=
  fun m n hne ↦ Set.disjoint_left.mpr fun z hzm hzn ↦ by
    have h1 : |f z - f (x m)| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hzm.2], by linarith [hzm.1]⟩
    have h2 : |f z - f (x n)| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hzn.2], by linarith [hzn.1]⟩
    have hlt : |f (x m) - f (x n)| < 2 :=
      calc |f (x m) - f (x n)| = |(f z - f (x n)) - (f z - f (x m))| := by ring_nf
        _ ≤ |f z - f (x n)| + |f z - f (x m)| := abs_sub _ _
        _ < 2 := by linarith
    linarith [hgap_x hne]

private lemma continuous_disjoint_bump_sum {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)}
    {x : ℕ → X} {g : ℕ → C(X, ℝ)} (a : ℕ → ℝ) {gFun : X → ℝ}
    (hgap_x : ∀ {i j : ℕ}, i ≠ j → 5 < |f (x i) - f (x j)|)
    (hg_out : ∀ n z, z ∉ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1) → g n z = 0)
    (hgFun_in : ∀ n z, z ∈ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1) → gFun z = a n * g n z)
    (hgFun_out : ∀ z, (∀ n, z ∉ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1)) → gFun z = 0) :
    Continuous gFun := by
  classical
  let U : ℕ → Set X := fun n ↦ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1)
  rw [continuous_iff_continuousAt]; intro z₀
  let W : Set X := f ⁻¹' Set.Ioo (f z₀ - 1 / 2) (f z₀ + 1 / 2)
  have hz₀W : z₀ ∈ W := ⟨by linarith, by linarith⟩
  have hW_open : IsOpen W := isOpen_Ioo.preimage f.continuous
  by_cases hex : ∃ k : ℕ, (W ∩ U k).Nonempty
  · obtain ⟨k, z₁, hz₁W, hz₁Uk⟩ := hex
    have hW_disj : ∀ m : ℕ, m ≠ k → Disjoint W (U m) := fun m hmk ↦
      Set.disjoint_left.mpr fun z₂ hz₂W hz₂Um ↦ by
        have h1 : |f z₁ - f (x k)| < 1 := abs_lt.mpr ⟨by linarith [hz₁Uk.1], by linarith [hz₁Uk.2]⟩
        have h2 : |f z₁ - f z₀| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz₁W.1], by linarith [hz₁W.2]⟩
        have h3 : |f z₂ - f (x m)| < 1 := abs_lt.mpr ⟨by linarith [hz₂Um.1], by linarith [hz₂Um.2]⟩
        have h4 : |f z₂ - f z₀| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz₂W.1], by linarith [hz₂W.2]⟩
        have hdiff : |f (x k) - f (x m)| < 3 := by
          calc |f (x k) - f (x m)| = |((f z₁ - f z₀) - (f z₁ - f (x k))) -
              ((f z₂ - f z₀) - (f z₂ - f (x m)))| := by ring_nf
            _ ≤ |(f z₁ - f z₀) - (f z₁ - f (x k))| +
                |(f z₂ - f z₀) - (f z₂ - f (x m))| := abs_sub _ _
            _ ≤ (|f z₁ - f z₀| + |f z₁ - f (x k)|) +
                (|f z₂ - f z₀| + |f z₂ - f (x m)|) := add_le_add (abs_sub _ _) (abs_sub _ _)
            _ < 3 := by linarith
        linarith [hgap_x hmk.symm]
    refine ContinuousAt.congr (f := fun z ↦ a k * g k z)
      (continuous_const.mul (g k).continuous).continuousAt ?_
    filter_upwards [hW_open.mem_nhds hz₀W] with z hzW
    by_cases hzUk : z ∈ U k; · exact (hgFun_in k z hzUk).symm
    · have hnex : ∀ n : ℕ, z ∉ U n := fun m hzm ↦ (eq_or_ne m k).elim
        (fun h ↦ hzUk (h ▸ hzm)) (fun h ↦ Set.disjoint_left.mp (hW_disj m h) hzW hzm)
      rw [hgFun_out z hnex, hg_out k z hzUk, mul_zero]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hW_open.mem_nhds hz₀W] with z hzW
    exact (hgFun_out z fun k hzk ↦ hex ⟨k, z, hzW, hzk⟩).symm

/-- **Gabriyelyan's Bounded-Support Theorem**: for any topology `τ` on
`FreeLocallyConvexSpace 𝕜 X` compatible with the pairing against `C(X, 𝕜)`, every `τ`-von Neumann
bounded subset `B` has functionally bounded total support `⋃ μ ∈ B, (μ.support : Set X)`. -/
theorem FreeLocallyConvexSpace.isFunctionallyBounded_iUnion_support_of_isVonNBounded
    {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T35Space X]
    {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hcompat : ∀ φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜,
      @Continuous (FreeLocallyConvexSpace 𝕜 X) 𝕜 τ _ φ ↔
        ∃ f : C(X, 𝕜), ∀ μ : FreeLocallyConvexSpace 𝕜 X,
          φ μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp)
    {B : Set (FreeLocallyConvexSpace 𝕜 X)}
    (hB : @IsVonNBounded 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ τ B) :
    IsFunctionallyBounded (⋃ μ ∈ B, (μ.support : Set X)) := by
  classical
  by_contra hunb; simp only [isFunctionallyBounded_iff, not_forall] at hunb
  obtain ⟨f, hf_unb⟩ := hunb
  let stepPair (F : Finset X) : { p : FreeLocallyConvexSpace 𝕜 X × X //
      p.1 ∈ B ∧ p.2 ∈ p.1.support ∧ (∑ y ∈ F, |f y|) + 5 < |f p.2| } :=
    let h := exists_mem_support_norm_gt hf_unb F; let hμ := Classical.choose_spec h
    ⟨(Classical.choose h, Classical.choose hμ.2), hμ.1, Classical.choose_spec hμ.2⟩
  let accSupp : ℕ → Finset X := Nat.rec ∅ fun _ F ↦ F ∪ (stepPair F).val.1.support
  let μ : ℕ → FreeLocallyConvexSpace 𝕜 X := fun n ↦ (stepPair (accSupp n)).val.1
  let x : ℕ → X := fun n ↦ (stepPair (accSupp n)).val.2
  have hμB : ∀ n, μ n ∈ B := fun n ↦ (stepPair (accSupp n)).property.1
  have hx_supp : ∀ n, x n ∈ (μ n).support := fun n ↦ (stepPair (accSupp n)).property.2.1
  have hsupp_sub : ∀ {k n : ℕ}, k < n → (μ k).support ⊆ accSupp n := fun {k n} hkn ↦ by
    induction n with
    | zero => exact absurd hkn (Nat.not_lt_zero k)
    | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with h | rfl
                   exacts [(ih h).trans Finset.subset_union_left, Finset.subset_union_right]
  have hgap : ∀ {k n : ℕ}, k < n → ∀ y ∈ (μ k).support, |f y| + 5 < |f (x n)| :=
    fun {k n} hkn y hy ↦ by
      have hle : |f y| ≤ ∑ z ∈ accSupp n, |f z| :=
        Finset.single_le_sum (fun z _ ↦ abs_nonneg (f z)) (hsupp_sub hkn hy)
      linarith [(stepPair (accSupp n)).property.2.2]
  have hfar : ∀ {i j : ℕ}, i ≠ j → 5 < |f (x i) - f (x j)| := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · have := hgap h (x i) (hx_supp i)
      have h2 := (abs_sub_abs_le_abs_sub (f (x j)) (f (x i))).trans_eq (abs_sub_comm _ _); linarith
    · have := hgap h (x j) (hx_supp j)
      have h2 := abs_sub_abs_le_abs_sub (f (x i)) (f (x j)); linarith
  let U : ℕ → Set X := fun n ↦ f ⁻¹' Set.Ioo (f (x n) - 1) (f (x n) + 1)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_Ioo.preimage f.continuous
  have hxU : ∀ n, x n ∈ U n := fun n ↦ ⟨by linarith, by linarith⟩
  have hU_disj : Pairwise (Disjoint on U) := pairwise_disjoint_preimage_Ioo hfar
  have hmem_bump : ∀ n : ℕ, ∃ g : C(X, ℝ),
      g (x n) = 1 ∧ (∀ z ∉ U n, g z = 0) ∧ (∀ y ∈ (μ n).support, y ≠ x n → g y = 0) := fun n ↦ by
    let K : Set X := (U n)ᶜ ∪ (((μ n).support.erase (x n) : Finset X) : Set X)
    obtain ⟨g, hg1, hgK⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := ℝ)
      K ((hU_open n).isClosed_compl.union (Finset.finite_toSet _).isClosed) (x n)
      (by simp [K, hxU n])
    exact ⟨g, hg1, fun z hz ↦ hgK (Or.inl hz), fun y hy hne ↦
      hgK (Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hy⟩)))⟩
  choose g hg_x hg_out hg_supp using hmem_bump
  let evalG (k : ℕ) (ν : FreeLocallyConvexSpace 𝕜 X) : 𝕜 :=
    Finsupp.linearCombination 𝕜 (fun z ↦ (g k z : 𝕜)) ν.toFinsupp
  let nextCoeff (n : ℕ) (prev : ℕ → ℝ) : ℝ :=
    ((n : ℝ) + ‖∑ k ∈ Finset.range n, prev k • evalG k (μ n)‖) / ‖(μ n).toFinsupp (x n)‖
  let prefixFun : ℕ → ℕ → ℝ :=
    Nat.rec (fun _ ↦ 0) fun n prev k ↦ if k = n then nextCoeff n prev else prev k
  let a : ℕ → ℝ := fun n ↦ prefixFun (n + 1) n
  have hprefix_eq : ∀ {m k : ℕ}, k < m → prefixFun m k = a k := fun {m k} hkm ↦ by
    induction m with
    | zero => exact absurd hkm (Nat.not_lt_zero k)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | rfl
      · change (if k = m then nextCoeff m (prefixFun m) else prefixFun m k) = a k
        simp [Nat.ne_of_lt h, ih h]
      · rfl
  have ha_ge : ∀ n : ℕ, (n : ℝ) ≤ ‖∑ k ∈ Finset.range (n + 1), a k • evalG k (μ n)‖ := fun n ↦ by
    have hnorm_pos : 0 < ‖(μ n).toFinsupp (x n)‖ :=
      norm_pos_iff.mpr (Finsupp.mem_support_iff.mp (hx_supp n))
    have heval_nn : evalG n (μ n) = (μ n).toFinsupp (x n) := by
      simp only [evalG, Finsupp.linearCombination_apply, Finsupp.sum]
      change ∑ y ∈ (μ n).support, (μ n).toFinsupp y • (g n y : 𝕜) = _
      rw [Finset.sum_eq_single (x n) (fun y hy hne ↦ by simp [hg_supp n y hy hne])
        (fun h ↦ absurd (hx_supp n) h)]; simp [hg_x n]
    have hprev_sum : ∑ k ∈ Finset.range n, a k • evalG k (μ n) =
        ∑ k ∈ Finset.range n, prefixFun n k • evalG k (μ n) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hprefix_eq (Finset.mem_range.mp hk)]
    have ha_def : a n = nextCoeff n (prefixFun n) := by
      change (if n = n then nextCoeff n (prefixFun n) else prefixFun n n) = _; simp
    rw [Finset.sum_range_succ, hprev_sum, ha_def, heval_nn]
    have hmul : ‖nextCoeff n (prefixFun n) • (μ n).toFinsupp (x n)‖ =
        (n : ℝ) + ‖∑ k ∈ Finset.range n, prefixFun n k • evalG k (μ n)‖ := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (by dsimp only [nextCoeff]; positivity)]
      exact div_mul_cancel₀ _ hnorm_pos.ne'
    have hrev := norm_sub_norm_le (nextCoeff n (prefixFun n) • (μ n).toFinsupp (x n))
      (-(∑ k ∈ Finset.range n, prefixFun n k • evalG k (μ n)))
    rw [sub_neg_eq_add, norm_neg, add_comm] at hrev; linarith
  let gFun : X → ℝ := fun z ↦
    if h : ∃ n : ℕ, z ∈ U n then a (Classical.choose h) * g (Classical.choose h) z else 0
  have hgFun_at : ∀ n z, z ∈ U n → gFun z = a n * g n z := fun n z hzn ↦ by
    dsimp only [gFun]; split_ifs with hex
    · have hch : Classical.choose hex = n := by_contra fun hne ↦
        Set.disjoint_left.mp (hU_disj hne) (Classical.choose_spec hex) hzn
      rw [hch]
    · exact absurd ⟨n, hzn⟩ hex
  have hgFun_zero : ∀ z, (∀ n, z ∉ U n) → gFun z = 0 := fun z hz ↦ by
    dsimp only [gFun]; split_ifs with hex; · exact absurd hex fun ⟨n, hn⟩ ↦ hz n hn
    · rfl
  have hgFun_cont : Continuous gFun :=
    continuous_disjoint_bump_sum a hfar hg_out hgFun_at hgFun_zero
  let G : C(X, 𝕜) := ⟨fun z ↦ (gFun z : 𝕜), RCLike.continuous_ofReal.comp hgFun_cont⟩
  let φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜 :=
    (Finsupp.linearCombination 𝕜 G).comp FreeLocallyConvexSpace.toFinsuppEquiv.toLinearMap
  have hφ_cont : @Continuous (FreeLocallyConvexSpace 𝕜 X) 𝕜 τ _ φ :=
    (hcompat φ).mpr ⟨G, fun _ ↦ rfl⟩
  have hφB : IsVonNBounded 𝕜 (φ '' B) := fun V hV ↦ by
    have hpre : φ ⁻¹' V ∈ @nhds (FreeLocallyConvexSpace 𝕜 X) τ 0 :=
      (@Continuous.continuousAt _ _ τ _ φ 0 hφ_cont).preimage_mem_nhds (by simpa using hV)
    obtain ⟨r, _, hr⟩ := (hB hpre).exists_pos
    exact Absorbs.of_norm ⟨r, by
      rintro c hc _ ⟨ν, hνB, rfl⟩; rcases hr c hc hνB with ⟨z, hzV, hcz⟩
      exact ⟨φ z, hzV, by rw [← hcz, map_smul]⟩⟩
  obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).mp hφB
  obtain ⟨N, hNR⟩ := exists_nat_gt R
  have hsupp_eq : ∀ y ∈ (μ N).support,
      (gFun y : 𝕜) = ∑ k ∈ Finset.range (N + 1), (a k * g k y : 𝕜) := fun y hy ↦ by
    have hy_not_gt : ∀ m > N, y ∉ U m := fun m hm hyUm ↦ by
      have h1 : |f y - f (x m)| < 1 :=
        abs_sub_lt_iff.mpr ⟨by linarith [hyUm.2], by linarith [hyUm.1]⟩
      have hrev := (abs_sub_abs_le_abs_sub (f (x m)) (f y)).trans_eq (abs_sub_comm _ _)
      linarith [hgap hm y hy]
    by_cases hex : ∃ n : ℕ, y ∈ U n
    · let k := Classical.choose hex; have hyUk : y ∈ U k := Classical.choose_spec hex
      have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by by_contra hlt; exact hy_not_gt k (Nat.lt_of_not_le hlt) hyUk))
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        simp [hg_out j y fun hj ↦ Set.disjoint_left.mp (hU_disj hjk) hj hyUk])
        (fun hk ↦ absurd hk_mem hk), hgFun_at k y hyUk, RCLike.ofReal_mul]
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [hg_out j y fun hj ↦ hex ⟨j, hj⟩],
        hgFun_zero y fun j hj ↦ hex ⟨j, hj⟩, RCLike.ofReal_zero]
  have hval_eq : φ (μ N) = ∑ k ∈ Finset.range (N + 1), a k • evalG k (μ N) := by
    change Finsupp.linearCombination 𝕜 G (μ N).toFinsupp = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    change ∑ y ∈ (μ N).support, (μ N).toFinsupp y • (gFun y : 𝕜) = _
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [hsupp_eq y hy]]
    simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [evalG, Finsupp.linearCombination_apply, Finsupp.sum]
    change _ = a k • ∑ y ∈ (μ N).support, (μ N).toFinsupp y • (g k y : 𝕜)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [smul_eq_mul, mul_left_comm]
  linarith [(ha_ge N).trans (le_of_eq_of_le (by rw [← hval_eq])
    (hR _ (mem_image_of_mem _ (hμB N))))]

/-- Finite-dimensionality consequence of Gabriyelyan's bounded-support theorem: if every
functionally bounded subset of a Tychonoff space `X` is finite, then every bounded set in
`(FreeLocallyConvexSpace 𝕜 X, τ)` is contained in a finite-dimensional `𝕜`-subspace. -/
theorem FreeLocallyConvexSpace.exists_finiteDimensional_superset_of_isVonNBounded
    {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T35Space X]
    {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hcompat : ∀ φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜,
      @Continuous (FreeLocallyConvexSpace 𝕜 X) 𝕜 τ _ φ ↔
        ∃ f : C(X, 𝕜), ∀ μ : FreeLocallyConvexSpace 𝕜 X,
          φ μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp)
    (hfin : ∀ s : Set X, IsFunctionallyBounded s → s.Finite)
    {B : Set (FreeLocallyConvexSpace 𝕜 X)}
    (hB : @IsVonNBounded 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ τ B) :
    ∃ V : Submodule 𝕜 (FreeLocallyConvexSpace 𝕜 X), FiniteDimensional 𝕜 V ∧ B ⊆ (V : Set _) := by
  have hS : (⋃ μ ∈ B, (μ.support : Set X)).Finite :=
    hfin _ (FreeLocallyConvexSpace.isFunctionallyBounded_iUnion_support_of_isVonNBounded hcompat hB)
  refine ⟨Submodule.span 𝕜 (FreeLocallyConvexSpace.of '' (⋃ μ ∈ B, (μ.support : Set X))),
    FiniteDimensional.span_of_finite 𝕜 (hS.image _), fun μ hμ ↦ ?_⟩
  rw [← FreeLocallyConvexSpace.sum_support_smul_of μ]
  exact Submodule.sum_mem _ fun x hx ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ (Set.mem_biUnion hμ hx)))
end LocallyConvex

namespace PointwiseContinuousMap
open LocallyConvex

private lemma exists_nhds_polar_of_finite_iUnion_support {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {H : Set (StrongDual 𝕜 (PointwiseContinuousMap X 𝕜))}
    (hpt : ∀ f : PointwiseContinuousMap X 𝕜,
      BddAbove ((fun φ : StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) ↦ ‖φ f‖) '' H))
    (hS_fin : (⋃ μ ∈ (strongDualEquiv (𝕜 := 𝕜) (X := X)).symm '' H, (μ.support : Set X)).Finite) :
    ∃ U ∈ 𝓝 (0 : PointwiseContinuousMap X 𝕜), H ⊆ StrongDual.polar 𝕜 U := by
  classical
  let e := strongDualEquiv (𝕜 := 𝕜) (X := X)
  let B : Set (FreeLocallyConvexSpace 𝕜 X) := e.symm '' H
  let Sf : Finset X := hS_fin.toFinset
  have hcoeff : ∀ x ∈ Sf, ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ B, ‖μ.toFinsupp x‖ ≤ M := fun x _ ↦ by
    let K : Set X := ((Sf.erase x : Finset X) : Set X)
    obtain ⟨f, hf1, hf0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜)
      K (Finset.finite_toSet _).isClosed x (by simp [K])
    let fx : PointwiseContinuousMap X 𝕜 := ofContinuousMap f
    obtain ⟨M, hM⟩ := hpt fx
    refine ⟨max M 0, le_max_right M 0, fun μ hμB ↦ ?_⟩
    obtain ⟨φ, hφ, hφ_eq⟩ := hμB
    have hφ_mem : e μ ∈ H := by rwa [← hφ_eq, e.apply_symm_apply]
    have heval : e μ fx = μ.toFinsupp x := by
      change Finsupp.linearCombination 𝕜 fx μ.toFinsupp = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      change ∑ y ∈ μ.support, μ.toFinsupp y • (fx y : 𝕜) = _
      rw [Finset.sum_eq_single x ?_ ?_]
      · change μ.toFinsupp x * f x = _; rw [hf1, mul_one]
      · intro y hy hne; simp [fx, hf0 (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨hne, hS_fin.mem_toFinset.mpr (Set.mem_biUnion ⟨φ, hφ, hφ_eq⟩ hy)⟩))]
      · intro hmem; simp [Finsupp.notMem_support_iff.mp hmem]
    have hle : ‖e μ fx‖ ≤ M := hM (mem_image_of_mem (fun φ : StrongDual 𝕜 _ ↦ ‖φ fx‖) hφ_mem)
    rw [heval] at hle; exact hle.trans (le_max_left M 0)
  choose M hM_nonneg hM_bd using hcoeff
  let Mtot : ℝ := ∑ x ∈ Sf, if hx : x ∈ Sf then M x hx else 0
  have hMtot_nonneg : 0 ≤ Mtot := Finset.sum_nonneg fun x hx ↦ by
    simp only [hx, dite_true]; exact hM_nonneg x hx
  let r : ℝ := (Mtot + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  refine ⟨setSubbaseSet (Sf : Set X) (Metric.ball (0 : 𝕜) r),
    (isOpen_setSubbaseSet_of_finite Sf.finite_toSet Metric.isOpen_ball).mem_nhds
      (fun x _ ↦ by simp [hr_pos]), fun φ hφ f hf ↦ ?_⟩
  let μ : FreeLocallyConvexSpace 𝕜 X := e.symm φ
  have hμB : μ ∈ B := mem_image_of_mem e.symm hφ
  rw [← e.apply_symm_apply φ]
  change ‖Finsupp.linearCombination 𝕜 f μ.toFinsupp‖ ≤ 1
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  change ‖∑ x ∈ μ.support, μ.toFinsupp x • f x‖ ≤ 1
  calc ‖∑ x ∈ μ.support, μ.toFinsupp x • f x‖
      ≤ ∑ x ∈ μ.support, ‖μ.toFinsupp x‖ * ‖f x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ (norm_smul _ _).le)
    _ ≤ ∑ x ∈ Sf, ‖μ.toFinsupp x‖ * ‖f x‖ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ hS_fin.mem_toFinset.mpr (Set.mem_biUnion hμB hx)) fun _ _ _ ↦ by positivity
    _ ≤ ∑ x ∈ Sf, (if hx : x ∈ Sf then M x hx else 0) * r := Finset.sum_le_sum fun x hx ↦ by
        simp only [hx, dite_true]
        exact mul_le_mul (hM_bd x hx μ hμB) (mem_ball_zero_iff.mp (hf hx)).le
          (norm_nonneg _) (hM_nonneg x hx)
    _ = Mtot * r := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 := by dsimp only [r]; rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith

/-- **$C_p(X, \mathbb{K})$ is always quasibarrelled**: for any Tychonoff space `X`,
`PointwiseContinuousMap X 𝕜` is a `QuasibarrelledSpace` over `𝕜`. -/
instance instQuasibarrelledSpace {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T35Space X] :
    QuasibarrelledSpace 𝕜 (PointwiseContinuousMap X 𝕜) where
  exists_mem_nhds_polar_of_isVonNBounded H hH := by
    classical
    let e := strongDualEquiv (𝕜 := 𝕜) (X := X)
    let B : Set (FreeLocallyConvexSpace 𝕜 X) := e.symm '' H
    let S : Set X := ⋃ μ ∈ B, (μ.support : Set X)
    have hS_fin : S.Finite := by
      by_contra hS_inf
      obtain ⟨x, U, _, hxS, hU_open, hxU, hU_disj⟩ :=
        T2Space.exists_pairwise_disjoint_open_mem (Set.not_finite.mp hS_inf)
      choose μ hμB hx_supp using fun n : ℕ ↦ Set.mem_iUnion₂.mp (hxS n)
      have hg_ex : ∀ n : ℕ, ∃ g : PointwiseContinuousMap X 𝕜,
          (∀ z ∉ U n, g z = 0) ∧ e (μ n) g = (((n : ℝ) + 1 : ℝ) : 𝕜) := fun n ↦ by
        let K : Set X := (U n)ᶜ ∪ (((μ n).support.erase (x n) : Finset X) : Set X)
        obtain ⟨h, hh1, hhK⟩ :=
          exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜)
            K ((hU_open n).isClosed_compl.union (Finset.finite_toSet _).isClosed) (x n)
            (by simp [K, hxU n])
        let c : 𝕜 := (((n : ℝ) + 1 : ℝ) : 𝕜) / (μ n).toFinsupp (x n)
        let f : PointwiseContinuousMap X 𝕜 := ofContinuousMap
          ⟨fun z ↦ c * h z, continuous_const.mul h.continuous⟩
        refine ⟨f, fun z hz ↦ by simp [f, hhK (Or.inl hz)], ?_⟩
        rw [strongDualEquiv_apply, Finsupp.linearCombination_apply, Finsupp.sum]
        change ∑ y ∈ (μ n).support, (μ n).toFinsupp y • (f y : 𝕜) = _
        rw [Finset.sum_eq_single (x n) ?_ ?_]
        · change (μ n).toFinsupp (x n) * (c * h (x n)) = _
          rw [hh1, mul_one]; exact mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp (hx_supp n))
        · intro y hy hne; simp [f, hhK (Or.inr (Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨hne, hy⟩)))]
        · intro hmem; exact False.elim (hmem (hx_supp n))
      choose g hg_out hg_eval using hg_ex
      have hD_bdd : IsVonNBounded 𝕜 (Set.range g) := (isVonNBounded_iff_forall_bddAbove).mpr
        fun z ↦ by
          by_cases hex : ∃ n : ℕ, z ∈ U n
          · obtain ⟨n, hzn⟩ := hex
            refine ⟨‖g n z‖, forall_mem_image.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ ?_⟩
            exact (eq_or_ne m n).elim (fun h ↦ h ▸ le_rfl) fun hmn ↦ by
              simp [hg_out m z fun h ↦ Set.disjoint_left.mp (hU_disj hmn) h hzn]
          · exact ⟨0, forall_mem_image.mpr fun _ ⟨m, hm⟩ ↦
              by rw [← hm]; simp [hg_out m z fun h ↦ hex ⟨m, h⟩]⟩
      obtain ⟨r, hr⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH
        (Set.range g) hD_bdd
      obtain ⟨N, hN⟩ := exists_nat_gt r; obtain ⟨φ, hφ, hφ_eq⟩ := hμB N
      have hle : ‖e (μ N) (g N)‖ ≤ r :=
        hr _ (by rwa [← hφ_eq, e.apply_symm_apply]) _ (mem_range_self N)
      rw [hg_eval N, RCLike.norm_ofReal, abs_of_pos (by positivity)] at hle; linarith
    exact exists_nhds_polar_of_finite_iUnion_support (fun f ↦
      let ⟨r, hr⟩ := StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove.mp hH
        {f} (isVonNBounded_singleton f)
      ⟨r, forall_mem_image.mpr fun φ hφ ↦ hr φ hφ f rfl⟩) hS_fin

/-- **Buchwalter--Schmets Theorem**: for a Tychonoff space `X` and `𝕜 ∈ {ℝ, ℂ}`, `C_p(X, 𝕜)` is
barrelled if and only if every functionally bounded subset of `X` is finite. -/
theorem barrelledSpace_iff_forall_isFunctionallyBounded_finite {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] :
    BarrelledSpace 𝕜 (PointwiseContinuousMap X 𝕜) ↔
      ∀ s : Set X, IsFunctionallyBounded s → s.Finite := by
  constructor
  · intro hbar s hs; by_contra hs_inf
    have : Infinite s := (Set.not_finite.mp hs_inf).to_subtype
    let x : ℕ ↪ X := ⟨fun n ↦ (Infinite.natEmbedding s n : X),
      Subtype.coe_injective.comp (Infinite.natEmbedding s).injective⟩
    let H : Set (StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)) :=
      Set.range (fun n : ℕ ↦ evalCLM 𝕜 X (x n))
    have hH_pt : ∀ f : PointwiseContinuousMap X 𝕜,
        BddAbove ((fun φ : StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) ↦ ‖φ f‖) '' H) := fun f ↦ by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
        ((isFunctionallyBounded_iff_forall_continuousMap_rclike 𝕜).mp hs f.toContinuousMap)
      exact ⟨R, forall_mem_image.mpr fun _ ⟨n, hn⟩ ↦
        hn ▸ hR (f (x n)) (mem_image_of_mem _ (Infinite.natEmbedding s n).property)⟩
    obtain ⟨V, hV, hHV⟩ := barrelledSpace_iff_polar_of_pointwise_bddAbove.mp hbar H hH_pt
    obtain ⟨F, r, hr_pos, hFV⟩ := (withSeminorms 𝕜 X).mem_nhds_iff 0 V |>.mp hV
    have hnot : ∃ n : ℕ, x n ∉ F := by
      by_contra hall; push Not at hall
      exact absurd (Finite.of_injective (fun n : ℕ ↦ (⟨x n, hall n⟩ : F))
        fun a b h ↦ x.injective (Subtype.mk.inj h)) (not_finite_iff_infinite.mpr inferInstance)
    obtain ⟨n, hnF⟩ := hnot
    obtain ⟨h, hh1, hhK⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜)
      (F : Set X) F.finite_toSet.isClosed (x n) hnF
    let f : PointwiseContinuousMap X 𝕜 := ofContinuousMap
      ⟨fun z ↦ (2 : 𝕜) * h z, continuous_const.mul h.continuous⟩
    have hf_ball : f ∈ (F.sup fun y : X ↦ (evalCLM 𝕜 X y).toLinearMap.toSeminorm).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      exact Seminorm.finset_sup_apply_lt hr_pos fun y hy ↦ by simp [f, hhK hy, hr_pos]
    have hle : ‖evalCLM 𝕜 X (x n) f‖ ≤ 1 := hHV (mem_range_self n) f (hFV hf_ball)
    have hval : ‖evalCLM 𝕜 X (x n) f‖ = 2 := by simp [f, hh1]
    linarith
  · intro hfin; rw [barrelledSpace_iff_polar_of_pointwise_bddAbove]; intro H hH
    classical
    let e := strongDualEquiv (𝕜 := 𝕜) (X := X)
    let B : Set (FreeLocallyConvexSpace 𝕜 X) := e.symm '' H
    let ofCLinear : C(X, 𝕜) →ₗ[𝕜] PointwiseContinuousMap X 𝕜 :=
      { toFun := ofContinuousMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let P : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] C(X, 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun μ ↦ (toStrongDual 𝕜 X μ).toLinearMap.comp ofCLinear
        map_add' := fun μ ν ↦ by
          ext f; exact congrArg (· (ofContinuousMap f)) (map_add (toStrongDual 𝕜 X) μ ν)
        map_smul' := fun c μ ↦ by
          ext f; exact congrArg (· (ofContinuousMap f)) (map_smul (toStrongDual 𝕜 X) c μ) }
    have hcompat : ∀ φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜,
        @Continuous (FreeLocallyConvexSpace 𝕜 X) 𝕜 (WeakBilin.instTopologicalSpace P) _ φ ↔
          ∃ f : C(X, 𝕜), ∀ μ : FreeLocallyConvexSpace 𝕜 X,
            φ μ = Finsupp.linearCombination 𝕜 f μ.toFinsupp := fun φ ↦
      ⟨fun hφ ↦ by
        let φw : WeakBilin P →L[𝕜] 𝕜 := ⟨φ.comp (WeakBilin.linearEquiv P 𝕜).toLinearMap, hφ⟩
        obtain ⟨f, hf⟩ :=
          LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakBilin.pairing P) φw
        exact ⟨f, fun μ ↦ (DFunLike.congr_fun hf ((WeakBilin.linearEquiv P 𝕜).symm μ)).symm⟩,
      fun ⟨f, hf⟩ ↦ (funext hf : (φ : FreeLocallyConvexSpace 𝕜 X → 𝕜) = fun μ ↦ P μ f) ▸
        LinearMap.IsWeak.continuous_eval (WeakBilin.pairing P) f⟩
    let ew := (WeakBilin.linearEquiv P 𝕜).symm
    have hB_weak : IsVonNBounded 𝕜 (ew '' B) := by
      rw [(LinearMap.IsWeak.withSeminorms
        (WeakBilin.pairing P)).isVonNBounded_iff_seminorm_bddAbove]
      intro f
      obtain ⟨M, hM⟩ := hH (ofContinuousMap f)
      refine ⟨M, ?_⟩; rintro _ ⟨_, ⟨_, ⟨φ, hφH, rfl⟩, rfl⟩, rfl⟩
      calc ((WeakBilin.pairing P).toSeminormFamily f) (ew (e.symm φ))
          = ‖strongDualEquiv (𝕜 := 𝕜) (X := X) (e.symm φ) (ofContinuousMap f)‖ := rfl
        _ = ‖φ (ofContinuousMap f)‖ := by rw [e.apply_symm_apply φ]
        _ ≤ M := hM (mem_image_of_mem _ hφH)
    have hB_img : ⇑ew '' B = B := by
      ext μ; exact ⟨fun ⟨ν, hν, h⟩ ↦ h ▸ hν, fun h ↦ ⟨μ, h, rfl⟩⟩
    have hB_bdd : @IsVonNBounded 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _
        (WeakBilin.instTopologicalSpace P) B := fun U hU ↦ by rw [← hB_img]; exact hB_weak hU
    exact exists_nhds_polar_of_finite_iUnion_support hH (hfin _
      (FreeLocallyConvexSpace.isFunctionallyBounded_iUnion_support_of_isVonNBounded hcompat hB_bdd))
end PointwiseContinuousMap

/-! ### Part 3: Concrete `[Nontrivial]` separation witnesses -/
namespace LocallyConvex
/-- Non-vacuity witness: `FreeLocallyConvexSpace ℝ ℝ` is nontrivial, Hausdorff, and locally
convex over `ℝ`. -/
theorem FreeLocallyConvexSpace.nontrivial_t2_locallyConvex_real :
    Nontrivial (FreeLocallyConvexSpace ℝ ℝ) ∧ T2Space (FreeLocallyConvexSpace ℝ ℝ) ∧
      LocallyConvexSpace ℝ (FreeLocallyConvexSpace ℝ ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

-- Positive and negative witnesses for `IsFunctionallyBounded` on `ℝ`: `[0, 1]` vs `Set.univ`.
private theorem isFunctionallyBounded_separation_witnesses :
    IsFunctionallyBounded (Set.Icc (0 : ℝ) 1) ∧ ¬ IsFunctionallyBounded (Set.univ : Set ℝ) := by
  refine ⟨(IsFunctionallyBounded.of_isCompact isCompact_Icc), fun h ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (h (ContinuousMap.id ℝ))
  have hle := hR (|R| + 1) (mem_image_of_mem _ (mem_univ _))
  simp only [Real.norm_eq_abs] at hle
  linarith [le_abs_self R, abs_nonneg R, show |(|R| + 1)| = |R| + 1 from abs_of_pos (by positivity)]
end LocallyConvex

namespace PointwiseContinuousMap
open LocallyConvex
/-- Separation witness: `C_p(ℝ, ℝ)` is a nontrivial quasibarrelled space that is NOT barrelled. -/
theorem quasibarrelled_and_not_barrelled_real :
    Nontrivial (PointwiseContinuousMap ℝ ℝ) ∧
      QuasibarrelledSpace ℝ (PointwiseContinuousMap ℝ ℝ) ∧
      ¬ BarrelledSpace ℝ (PointwiseContinuousMap ℝ ℝ) :=
  ⟨⟨0, const ℝ 1, fun h ↦ one_ne_zero (congrFun (congrArg DFunLike.coe h.symm) 0)⟩,
    inferInstance, fun hbar ↦ (Set.Icc_infinite zero_lt_one)
      ((barrelledSpace_iff_forall_isFunctionallyBounded_finite.mp hbar) (Set.Icc (0 : ℝ) 1)
        (IsFunctionallyBounded.of_isCompact isCompact_Icc))⟩

/-- Positive witness for Buchwalter--Schmets: `C_p(ℕ, ℝ)` is nontrivial and barrelled. -/
theorem barrelled_nat :
    Nontrivial (PointwiseContinuousMap ℕ ℝ) ∧ BarrelledSpace ℝ (PointwiseContinuousMap ℕ ℝ) := by
  refine ⟨⟨0, const ℕ 1, fun h ↦ one_ne_zero (congrFun (congrArg DFunLike.coe h.symm) 0)⟩,
    barrelledSpace_iff_forall_isFunctionallyBounded_finite.mpr fun s hs ↦ ?_⟩
  let f : C(ℕ, ℝ) := ⟨fun n ↦ (n : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hs f)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  have hle : (n : ℝ) ≤ R := by simpa [f, Real.norm_eq_abs] using hR _ (mem_image_of_mem f hn)
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by exact_mod_cast hle.trans_lt hN))

/-- Finite discrete witness for Buchwalter--Schmets: `C_p(Fin 2, ℝ)` is nontrivial and barrelled. -/
theorem barrelled_fin_two :
    Nontrivial (PointwiseContinuousMap (Fin 2) ℝ) ∧
      BarrelledSpace ℝ (PointwiseContinuousMap (Fin 2) ℝ) :=
  ⟨⟨0, const (Fin 2) 1, fun h ↦ one_ne_zero (congrFun (congrArg DFunLike.coe h.symm) 0)⟩,
     barrelledSpace_iff_forall_isFunctionallyBounded_finite.mpr fun s _ ↦ s.toFinite⟩
end PointwiseContinuousMap

namespace LocallyConvex
/-- Negative witness for `QuasibarrelledSpace`: `σ(ℓ², (ℓ²)')` is NOT quasibarrelled. -/
theorem not_quasibarrelledSpace_weakSpace_lp_two :
    ¬ QuasibarrelledSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let e := toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2); intro hqb
  let H : Set (StrongDual ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) :=
    {φ | ∀ x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, ‖φ (e x)‖ ≤ 1}
  have hH_bdd : IsVonNBounded ℝ H := by
    rw [StrongDual.isVonNBounded_iff_forall_isVonNBounded_bddAbove]; intro B hB
    have hB_img : IsVonNBounded ℝ (e '' (e.symm '' B)) := by
      have h_eq : e '' (e.symm '' B) = B := by ext y; simp [e]
      rwa [h_eq]
    obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp
      ((Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace (S := e.symm '' B)).mpr hB_img)
    refine ⟨max R 0, fun φ hφ y hy ↦ ?_⟩
    rcases eq_or_lt_of_le (le_max_right R 0) with hR0 | hRpos
    · have hR_le : R ≤ 0 := (le_max_left R 0).trans_eq hR0.symm
      have hnorm0 : ‖e.symm y‖ = 0 := by
        have := hR (e.symm y) (mem_image_of_mem e.symm hy); linarith [norm_nonneg (e.symm y)]
      have hy0 : y = 0 := e.symm.injective (by simpa using norm_eq_zero.mp hnorm0)
      rw [hy0, map_zero, norm_zero, ← hR0]
    · have h1 := hφ ((max R 0)⁻¹ • e.symm y) (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hRpos, inv_mul_le_one₀ hRpos]
        exact (hR (e.symm y) (mem_image_of_mem e.symm hy)).trans (le_max_left R 0))
      have hy_eq : e ((max R 0)⁻¹ • e.symm y) = (max R 0)⁻¹ • y := by simp [e]
      rwa [hy_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos,
        inv_mul_le_iff₀ hRpos, mul_one] at h1
  obtain ⟨U, hU, hHU⟩ := hqb.exists_mem_nhds_polar_of_isVonNBounded H hH_bdd
  let q : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → Seminorm ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    LinearMap.toSeminormFamily (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  obtain ⟨s, r, hr, hsub⟩ :=
    ((LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).mem_nhds_iff
      0 U).mp hU
  let f : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (s → ℝ) :=
    { toFun x φ := φ.val x, map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
  have hker : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
    have hli := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).comp
      (Fin.val : Fin (s.card + 1) → ℕ) Fin.val_injective
    have hle := (hli.map' f hbot).fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hle; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := (2 / ‖v‖) • v
  have hw_norm : ‖w‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
  have hw_ball : e w ∈ (s.sup q).ball 0 r := by
    rw [Seminorm.mem_ball_zero]; exact Seminorm.finset_sup_apply_lt hr fun φ hφ ↦ by
      have hφv : φ v = 0 := congr_fun (LinearMap.mem_ker.mp hv_mem) ⟨φ, hφ⟩
      have hq : q φ (e w) = ‖φ w‖ := rfl
      rw [hq, show φ w = 0 by simp [w, map_smul, hφv], norm_zero]; exact hr
  obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_dual_vector ℝ w (by rw [hw_norm]; norm_num)
  let ψw : StrongDual ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    { toLinearMap := ψ.toLinearMap.comp e.symm.toLinearMap
      cont := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ψ }
  have hψw_mem : ψw ∈ H := fun x hx ↦ (ψ.le_opNorm x).trans
    ((mul_le_mul hψ_norm.le (mem_closedBall_zero_iff.mp hx)
      (norm_nonneg x) zero_le_one).trans_eq (one_mul 1))
  have hle : ‖ψw (e w)‖ ≤ 1 := hHU hψw_mem (e w) (hsub hw_ball)
  have hval : ψw (e w) = 2 := by change ψ w = 2; simp [hψ_eq, hw_norm]
  rw [hval, Real.norm_of_nonneg (by norm_num)] at hle; linarith
end LocallyConvex
end
