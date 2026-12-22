module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Foundational Lie Group, Component Quotient, and Locally Profinite Structures

This module develops the no-small-subgroups property (`TopologicalGroup.HasNoSmallSubgroups`),
Cartan's unconditional no-small-subgroups theorem for boundaryless $C^1$ real Lie groups
(`LieGroup.hasNoSmallSubgroups`), smooth finite-dimensional real Lie group predicates
(`TopologicalGroup.HasSmoothRealLieStructure`, `TopologicalGroup.IsFiniteDimRealLieGroup`),
component quotients and almost-connected topological groups (`TopologicalGroup.IsAlmostConnected`),
locally profinite groups and Van Dantzig's theorem (`TopologicalGroup.IsLocallyProfinite`), and
compact-kernel Lie quotient subgroups (`Subgroup.IsLieQuotientKernel`).

## Main declarations

- `TopologicalGroup.HasNoSmallSubgroups`, `LieGroup.hasNoSmallSubgroups`: the no-small-subgroups
  property and Cartan's unconditional theorem for $C^n$ ($1 \le n$) boundaryless real Lie groups.
- `TopologicalGroup.HasSmoothRealLieStructure`, `TopologicalGroup.IsFiniteDimRealLieGroup`:
  explicit $d$-dimensional smooth real Lie group structures and Hausdorff finite-dimensional real
  Lie groups, with invariance under `ContinuousMulEquiv` and restriction to `OpenSubgroup`.
- `TopologicalGroup.componentQuotientHomeomorph`, `TopologicalGroup.IsAlmostConnected`:
  homeomorphism $G / G^\circ \simeq_t \mathrm{ConnectedComponents}\,G$ and almost-connected groups.
- `TopologicalGroup.IsLocallyProfinite`,
  `TopologicalGroup.isLocallyProfinite_iff_totallyDisconnectedSpace`,
  `TopologicalGroup.exists_isAlmostConnected_openSubgroup`: locally profinite groups, Van Dantzig's
  characterization, and open almost-connected subgroup reduction on locally compact groups.
- `Subgroup.IsLieQuotientKernel`: compact normal subgroups with Hausdorff finite-dimensional Lie
  quotient.

## Source correspondence

- `TopologicalGroup.HasNoSmallSubgroups`,
  `TopologicalGroup.IsFiniteDimRealLieGroup`, `TopologicalGroup.IsAlmostConnected`,
  `TopologicalGroup.IsLocallyProfinite`, `Subgroup.IsLieQuotientKernel`
- `TopologicalGroup.HasNoSmallSubgroups`,
  `TopologicalGroup.HasSmoothRealLieStructure`, `TopologicalGroup.IsFiniteDimRealLieGroup`,
  `TopologicalGroup.IsAlmostConnected`, `TopologicalGroup.IsLocallyProfinite`,
  `Subgroup.IsLieQuotientKernel`
- `LieGroup.hasNoSmallSubgroups`,
  `LieGroup.hasNoSmallSubgroups_top`,
  `TopologicalGroup.HasSmoothRealLieStructure.hasNoSmallSubgroups`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.hasNoSmallSubgroups`,
  `TopologicalGroup.not_hasNoSmallSubgroups_cantorGroup`
-
  `TopologicalGroup.HasSmoothRealLieStructure.isTopologicalGroup`,
  `TopologicalGroup.HasSmoothRealLieStructure.of_continuousMulEquiv`,
  `TopologicalGroup.HasSmoothRealLieStructure.openSubgroup`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.t2Space`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.isTopologicalGroup`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.locallyCompactSpace`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.locallyConnectedSpace`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.isOpen_connectedComponent`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.discreteTopology_of_totallyDisconnectedSpace`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.of_continuousMulEquiv`,
  `TopologicalGroup.isFiniteDimRealLieGroup_congr`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.openSubgroup`,
  `TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology`,
  `TopologicalGroup.isFiniteDimRealLieGroup_circle`,
  `TopologicalGroup.not_isFiniteDimRealLieGroup_cantorGroup`,
  `TopologicalGroup.componentQuotientHomeomorph`,
  `TopologicalGroup.t2Space_quotient_connectedComponentOfOne`,
  `TopologicalGroup.isAlmostConnected_of_compactSpace`,
  `TopologicalGroup.isAlmostConnected_of_preconnectedSpace`,
  `TopologicalGroup.IsAlmostConnected.of_continuousMulEquiv`,
  `TopologicalGroup.not_isAlmostConnected_multiplicative_int`,
  `QuotientGroup.quotientBotContinuousMulEquiv`,
  `Subgroup.IsLieQuotientKernel.isFiniteDimRealLieGroup`,
  `Subgroup.isLieQuotientKernel_bot`,
  `Subgroup.not_isLieQuotientKernel_top_multiplicative_int`
-
  `TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace`,
  `TopologicalGroup.IsLocallyProfinite.totallyDisconnectedSpace`,
  `TopologicalGroup.isLocallyProfinite_iff_totallyDisconnectedSpace`,
  `TopologicalGroup.exists_isAlmostConnected_openSubgroup`,
  `TopologicalGroup.isLocallyProfinite_of_discreteTopology`,
  `TopologicalGroup.isLocallyProfinite_cantorGroup`,
  `TopologicalGroup.not_isLocallyProfinite_circle`
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

section NoSmallSubgroups

namespace TopologicalGroup

/-- A group $G$ equipped with a topology has **no small subgroups** (NSS) if there exists a
neighborhood $U \in \mathcal{N}(1)$ containing no nontrivial subgroup of $G$. -/
def HasNoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

/-- Definitional characterization of `HasNoSmallSubgroups`. -/
lemma hasNoSmallSubgroups_def (G : Type*) [Group G] [TopologicalSpace G] :
    HasNoSmallSubgroups G = (∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :=
  rfl

@[simp, grind =]
theorem hasNoSmallSubgroups_iff (G : Type*) [Group G] [TopologicalSpace G] :
    HasNoSmallSubgroups G ↔ ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ :=
  Iff.rfl

/-- Transporting `HasNoSmallSubgroups` along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
theorem HasNoSmallSubgroups.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : HasNoSmallSubgroups G) (e : H ≃ₜ* G) :
    HasNoSmallSubgroups H := by
  obtain ⟨U, hU, htriv⟩ := hG
  refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds (by simpa using hU), fun K hK ↦ ?_⟩
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hmap : K.map e.toMulEquiv.toMonoidHom = ⊥ := by
    refine htriv _ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hK hy
  have hx' : e x ∈ (⊥ : Subgroup G) := hmap ▸ Subgroup.mem_map_of_mem _ hx
  exact e.injective (hx'.trans (map_one e).symm)

/-- Invariance of `HasNoSmallSubgroups` under continuous multiplicative equivalences. -/
theorem hasNoSmallSubgroups_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    HasNoSmallSubgroups H ↔ HasNoSmallSubgroups G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Every subgroup of a group with no small subgroups has no small subgroups. -/
theorem HasNoSmallSubgroups.subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : HasNoSmallSubgroups G) (K : Subgroup G) : HasNoSmallSubgroups K := by
  obtain ⟨U, hU, htriv⟩ := hG
  refine ⟨(Subtype.val : K → G) ⁻¹' U,
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hU, fun L hL ↦ ?_⟩
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hmap : L.map K.subtype = ⊥ := by
    refine htriv _ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hL hy
  have hx' : (x : G) ∈ (⊥ : Subgroup G) := hmap ▸ Subgroup.mem_map_of_mem _ hx
  exact Subtype.ext hx'

/-- Every open subgroup of a group with no small subgroups has no small subgroups. -/
theorem HasNoSmallSubgroups.openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : HasNoSmallSubgroups G) (U : OpenSubgroup G) : HasNoSmallSubgroups U :=
  hG.subgroup U.toSubgroup

/-- Every discrete group has no small subgroups. -/
theorem hasNoSmallSubgroups_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : HasNoSmallSubgroups G :=
  ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun _ hH ↦ eq_bot_iff.mpr fun _ hx ↦ hH hx⟩

end TopologicalGroup

namespace LieGroup

/-- **Cartan's unconditional no-small-subgroups theorem**: every boundaryless $C^n$ ($1 \le n$)
real Lie group (modeled on any normed space $E$ over $\mathbb{R}$) has no small subgroups. -/
theorem hasNoSmallSubgroups {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] {n : ℕ∞ω} [LieGroup I n G]
    (hn : 1 ≤ n) : TopologicalGroup.HasNoSmallSubgroups G := by
  let e := extChartAt I (1 : G)
  let x₀ : E := e 1
  have h1_src : (1 : G) ∈ e.source := mem_extChartAt_source (1 : G)
  have hx₀_tgt : x₀ ∈ e.target := mem_extChartAt_target (1 : G)
  have he_open_src : IsOpen e.source := isOpen_extChartAt_source (1 : G)
  have he_open_tgt : IsOpen e.target := isOpen_extChartAt_target (1 : G)
  have hμ_mdiff : ContMDiffAt (I.prod I) I 1 (fun p : G × G ↦ p.1 * p.2) (1, 1) :=
    ((contMDiff_mul I n) (1, 1)).of_le hn
  have hμ_cdiff_within := (contMDiffAt_iff.mp hμ_mdiff).2
  have hrange_prod : Set.range (I.prod I) = Set.univ := by
    rw [ModelWithCorners.range_prod, I.range_eq_univ, Set.univ_prod_univ]
  rw [hrange_prod, contDiffWithinAt_univ, extChartAt_prod] at hμ_cdiff_within
  have hμ_cdiff : ContDiffAt ℝ 1 (fun p : E × E ↦ e (e.symm p.1 * e.symm p.2)) (x₀, x₀) := by
    simpa [e, x₀, mul_one, Function.comp_def] using hμ_cdiff_within
  let F : E × E → E := fun p ↦ e (e.symm (x₀ + p.1) * e.symm (x₀ + p.2)) - x₀
  have hshift : ContDiffAt ℝ 1 (fun p : E × E ↦ (x₀ + p.1, x₀ + p.2)) (0, 0) :=
    (contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd)
  have hF_cdiff : ContDiffAt ℝ 1 F (0, 0) := by
    have hcomp : ContDiffAt ℝ 1
        ((fun q : E × E ↦ e (e.symm q.1 * e.symm q.2)) ∘
          fun p : E × E ↦ (x₀ + p.1, x₀ + p.2)) (0, 0) :=
      ContDiffAt.comp (0, 0) (by simpa using hμ_cdiff) hshift
    exact hcomp.sub contDiffAt_const
  have hF_diff : DifferentiableAt ℝ F (0, 0) := hF_cdiff.differentiableAt one_ne_zero
  let L : E × E →L[ℝ] E := fderiv ℝ F (0, 0)
  have hL : HasFDerivAt F L (0, 0) := hF_diff.hasFDerivAt
  have hadd_cont : Continuous (fun u : E ↦ x₀ + u) := continuous_const.add continuous_id
  have htgt_nhds0 : (fun u : E ↦ x₀ + u) ⁻¹' e.target ∈ 𝓝 (0 : E) :=
    hadd_cont.continuousAt.preimage_mem_nhds
      (he_open_tgt.mem_nhds (by simpa using hx₀_tgt))
  have hF_left_ev : (F ∘ fun u : E ↦ (u, (0 : E))) =ᶠ[𝓝 0] id := by
    filter_upwards [htgt_nhds0] with u hu
    have hsymm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
    have hright : e (e.symm (x₀ + u)) = x₀ + u := e.right_inv hu
    simp [F, hsymm_x₀, hright]
  have hF_right_ev : (F ∘ fun v : E ↦ ((0 : E), v)) =ᶠ[𝓝 0] id := by
    filter_upwards [htgt_nhds0] with v hv
    have hsymm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
    have hright : e (e.symm (x₀ + v)) = x₀ + v := e.right_inv hv
    simp [F, hsymm_x₀, hright]
  have hL_inl : L.comp (.inl ℝ E E) = .id ℝ E :=
    (HasFDerivAt.comp (f := fun u : E ↦ (u, (0 : E))) (0 : E) hL
      (hasFDerivAt_prodMk_left (0 : E) (0 : E))).unique
      ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hF_left_ev)
  have hL_inr : L.comp (.inr ℝ E E) = .id ℝ E :=
    (HasFDerivAt.comp (f := fun v : E ↦ ((0 : E), v)) (0 : E) hL
      (hasFDerivAt_prodMk_right (0 : E) (0 : E))).unique
      ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hF_right_ev)
  have hL_eq : L = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have hsplit : (u, v) = (u, (0 : E)) + ((0 : E), v) := by simp
    have hu : L (u, 0) = u := congrArg (fun T : E →L[ℝ] E ↦ T u) hL_inl
    have hv : L (0, v) = v := congrArg (fun T : E →L[ℝ] E ↦ T v) hL_inr
    rw [hsplit, map_add, hu, hv]
    simp
  have hF_fderiv : HasFDerivAt F
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (0, 0) :=
    hL_eq ▸ hL
  have hF_zero : F (0, 0) = 0 := by
    have hsymm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
    simp [F, x₀, hsymm_x₀]
  have ho := hF_fderiv.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hmul_cont : ContinuousAt (fun p : E × E ↦ e.symm (x₀ + p.1) * e.symm (x₀ + p.2)) (0, 0) := by
    have hc1 : ContinuousAt (fun u : E ↦ e.symm (x₀ + u)) 0 :=
      (continuousAt_extChartAt_symm (I := I) (1 : G)).comp_of_eq
        hadd_cont.continuousAt (add_zero x₀)
    have hmul1 : ContinuousAt (fun q : G × G ↦ q.1 * q.2) (1, 1) :=
      (contMDiffAt_iff.mp hμ_mdiff).1
    have hsymm_x₀ : e.symm (x₀ + 0) = 1 := by simpa using e.left_inv h1_src
    exact hmul1.comp₂_of_eq (hc1.comp_of_eq continuousAt_fst rfl)
      (hc1.comp_of_eq continuousAt_snd rfl) (Prod.ext hsymm_x₀ hsymm_x₀)
  have hmul_src_nhds :
      (fun p : E × E ↦ e.symm (x₀ + p.1) * e.symm (x₀ + p.2)) ⁻¹' e.source ∈ 𝓝 (0, 0) := by
    refine hmul_cont.preimage_mem_nhds (he_open_src.mem_nhds ?_)
    have hsymm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
    simpa [hsymm_x₀] using h1_src
  have hcomb : ∀ᶠ p : E × E in 𝓝 (0, 0),
      x₀ + p.1 ∈ e.target ∧ x₀ + p.2 ∈ e.target ∧
        e.symm (x₀ + p.1) * e.symm (x₀ + p.2) ∈ e.source ∧
        ‖F p - (p.1 + p.2)‖ ≤ (1 / 2 : ℝ) * ‖p‖ := by
    filter_upwards [prod_mem_nhds htgt_nhds0 htgt_nhds0, hmul_src_nhds, ho] with p hp1 hp2 hp3
    have h00 : ((0 : E), (0 : E)) = 0 := rfl
    have hF_zero' : F 0 = 0 := hF_zero
    refine ⟨hp1.1, hp1.2, hp2, ?_⟩
    simpa [h00, hF_zero'] using hp3
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_lt_r : δ < r := half_lt_self hr_pos
  let U : Set G := e.source ∩ {g : G | ‖e g - x₀‖ ≤ δ}
  have hU_nhds : U ∈ 𝓝 (1 : G) := by
    refine Filter.inter_mem (he_open_src.mem_nhds h1_src) ?_
    have hcont : ContinuousAt (fun g : G ↦ ‖e g - x₀‖) 1 :=
      ((continuousAt_extChartAt (1 : G)).sub continuousAt_const).norm
    exact hcont.preimage_mem_nhds (Iic_mem_nhds (by simpa [x₀] using hδ_pos))
  refine ⟨U, hU_nhds, fun K hKU ↦ eq_bot_iff.mpr fun g hgK ↦ ?_⟩
  have hpow_est : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖e g - x₀‖ ≤ ‖e (g ^ (2 ^ k)) - x₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let hk : G := g ^ (2 ^ k)
      have hhk_U : hk ∈ U := hKU (K.pow_mem hgK (2 ^ k))
      let u : E := e hk - x₀
      have hu_norm : ‖u‖ < r := lt_of_le_of_lt hhk_U.2 hδ_lt_r
      have hp_mem : (u, u) ∈ Metric.ball (0, 0) r := by
        rw [Metric.mem_ball]
        simpa [Prod.dist_eq] using hu_norm
      obtain ⟨_, _, _, hF_est⟩ := hr_ball (u, u) hp_mem
      have hhk_symm : e.symm (x₀ + u) = hk := by
        simpa [u] using e.left_inv hhk_U.1
      have hsq : hk * hk = g ^ (2 ^ (k + 1)) := by
        rw [pow_succ, pow_mul, pow_two]
      have hF_uu : F (u, u) = e (g ^ (2 ^ (k + 1))) - x₀ := by
        simp [F, hhk_symm, hsq]
      have hnorm_pair : ‖(u, u)‖ = ‖u‖ := by simp [Prod.norm_def]
      have hrev : ‖u + u‖ - ‖F (u, u)‖ ≤ ‖F (u, u) - (u + u)‖ :=
        (norm_sub_norm_le (u + u) (F (u, u))).trans_eq (norm_sub_rev _ _)
      have htwo_u : ‖u + u‖ = 2 * ‖u‖ := by
        rw [← two_smul ℝ u, norm_smul, Real.norm_ofNat]
      have hstep : (3 / 2 : ℝ) * ‖u‖ ≤ ‖e (g ^ (2 ^ (k + 1))) - x₀‖ := by
        have h1 : 2 * ‖u‖ - ‖F (u, u)‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
          calc
            2 * ‖u‖ - ‖F (u, u)‖ = ‖u + u‖ - ‖F (u, u)‖ := by rw [htwo_u]
            _ ≤ ‖F (u, u) - (u + u)‖ := hrev
            _ ≤ (1 / 2 : ℝ) * ‖(u, u)‖ := hF_est
            _ = (1 / 2 : ℝ) * ‖u‖ := by rw [hnorm_pair]
        rw [hF_uu] at h1
        linarith
      calc
        (3 / 2 : ℝ) ^ (k + 1) * ‖e g - x₀‖
            = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ‖e g - x₀‖) := by ring
        _ ≤ (3 / 2 : ℝ) * ‖u‖ :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ‖e (g ^ (2 ^ (k + 1))) - x₀‖ := hstep
  have hnorm_zero : ‖e g - x₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖e g - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (by simp [h]))
    have htend : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖e g - x₀‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hpos
    obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop δ).exists
    have hbound : ‖e (g ^ (2 ^ k)) - x₀‖ ≤ δ := (hKU (K.pow_mem hgK (2 ^ k))).2
    linarith [hpow_est k]
  have heg : e g = e 1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  exact e.injOn (hKU hgK).1 h1_src heg

/-- Specialization of `LieGroup.hasNoSmallSubgroups` to smooth ($C^\infty$) boundaryless real Lie
groups. -/
theorem hasNoSmallSubgroups_top {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    TopologicalGroup.HasNoSmallSubgroups G :=
  hasNoSmallSubgroups (I := I) (n := ∞) G (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

end LieGroup

end NoSmallSubgroups

section SmoothRealLieGroups

namespace TopologicalGroup

/-- Explicit smooth ($C^\infty$) real Lie group structure of dimension $d$ on a group $G$ equipped
with a topology and a charted space `cs` modeled on $\mathbb{R}^d$. -/
def HasSmoothRealLieStructure (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) : Prop :=
  let _ := cs
  LieGroup (𝓡 d) ∞ G

/-- Definitional characterization of `HasSmoothRealLieStructure`. -/
lemma hasSmoothRealLieStructure_def (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) :
    HasSmoothRealLieStructure d G cs = (let _ := cs; LieGroup (𝓡 d) ∞ G) :=
  rfl

@[simp, grind =]
theorem hasSmoothRealLieStructure_iff (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) :
    HasSmoothRealLieStructure d G cs ↔ (let _ := cs; LieGroup (𝓡 d) ∞ G) :=
  Iff.rfl

/-- Every group carrying `HasSmoothRealLieStructure` is a topological group. -/
theorem HasSmoothRealLieStructure.isTopologicalGroup {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) : IsTopologicalGroup G := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hG
  exact { continuous_mul := (contMDiff_mul (𝓡 d) ∞).continuous
          continuous_inv := (contMDiff_inv (𝓡 d) ∞).continuous }

/-- Every group carrying `HasSmoothRealLieStructure` has no small subgroups (without assuming
Hausdorffness). -/
theorem HasSmoothRealLieStructure.hasNoSmallSubgroups {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) : HasNoSmallSubgroups G := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hG
  exact LieGroup.hasNoSmallSubgroups_top (I := 𝓡 d) G

/-- Zero-dimensional Euclidean chart isolating a point $a \in G$ of a discrete space. -/
def discreteZeroChart {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (a : G) :
    OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin 0)) where
  toFun _ := 0
  invFun _ := a
  source := {a}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' _ hx := hx.symm
  right_inv' y _ := Subsingleton.elim _ y
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_discrete _
  open_target := isOpen_univ

/-- Definitional forward function of `discreteZeroChart`. -/
lemma discreteZeroChart_def {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (a : G) :
    (discreteZeroChart a : G → EuclideanSpace ℝ (Fin 0)) = fun _ ↦ 0 :=
  rfl

@[simp, grind =]
theorem discreteZeroChart_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (a x : G) : discreteZeroChart a x = 0 :=
  rfl

@[simp, grind =]
theorem discreteZeroChart_symm_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (a : G) (y : EuclideanSpace ℝ (Fin 0)) : (discreteZeroChart a).symm y = a :=
  rfl

@[simp, grind =]
theorem discreteZeroChart_source {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (a : G) :
    (discreteZeroChart a).source = {a} :=
  rfl

@[simp, grind =]
theorem discreteZeroChart_target {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (a : G) :
    (discreteZeroChart a).target = Set.univ :=
  rfl

/-- Canonical $0$-dimensional `ChartedSpace` on any discrete topological space $G$. -/
@[instance_reducible]
def discreteChartedSpace (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    ChartedSpace (EuclideanSpace ℝ (Fin 0)) G where
  atlas := Set.range discreteZeroChart
  chartAt := discreteZeroChart
  mem_chart_source _ := rfl
  chart_mem_atlas a := ⟨a, rfl⟩

/-- Definitional atlas of `discreteChartedSpace`. -/
lemma discreteChartedSpace_def (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    (let _ := discreteChartedSpace G; atlas (EuclideanSpace ℝ (Fin 0)) G) =
      Set.range discreteZeroChart :=
  rfl

@[simp]
theorem discreteChartedSpace_atlas (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    (discreteChartedSpace G).atlas = Set.range discreteZeroChart :=
  rfl

@[simp, grind =]
theorem discreteChartedSpace_chartAt {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (a : G) :
    (discreteChartedSpace G).chartAt a = discreteZeroChart a :=
  rfl

/-- Every map from a discrete $0$-dimensional manifold into any charted space is smooth. -/
theorem contMDiff_of_discreteChartedSpace {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] (f : G → N) :
    (let _ := discreteChartedSpace G; ContMDiff (𝓡 0) I' ∞ f) := by
  let _ := discreteChartedSpace G
  refine fun x ↦ (contMDiffAt_const (c := f x)).congr_of_eventuallyEq ?_
  simp [nhds_discrete]
  rfl

/-- Every discrete group carries a $0$-dimensional smooth real Lie group structure. -/
theorem hasSmoothRealLieStructure_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    HasSmoothRealLieStructure 0 G (discreteChartedSpace G) := by
  let _ := discreteChartedSpace G
  have hman : IsManifold (𝓡 0) ∞ G := by
    refine isManifold_of_contDiffOn (𝓡 0) ∞ G fun _ _ _ _ ↦ ?_
    refine (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr fun _ _ ↦ ?_
    exact Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))
  have hmul : ContMDiff ((𝓡 0).prod (𝓡 0)) (𝓡 0) ∞ (fun p : G × G ↦ p.1 * p.2) := fun p ↦
    (contMDiffAt_const (c := p.1 * p.2)).congr_of_eventuallyEq (by simp [nhds_discrete]; rfl)
  have hinv : ContMDiff (𝓡 0) (𝓡 0) ∞ (fun g : G ↦ g⁻¹) :=
    contMDiff_of_discreteChartedSpace (I' := 𝓡 0) (fun g : G ↦ g⁻¹)
  exact { hman with contMDiff_mul := hmul, contMDiff_inv := hinv }

/-- Transporting `HasSmoothRealLieStructure` along a continuous multiplicative equivalence
`e : H ≃ₜ* G` via `Homeomorph.pullbackChartedSpace`. -/
theorem HasSmoothRealLieStructure.of_continuousMulEquiv {d : ℕ} {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) (e : H ≃ₜ* G) :
    HasSmoothRealLieStructure d H (let _ := cs; e.toHomeomorph.pullbackChartedSpace) := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hG
  exact e.lieGroup_pullbackChartedSpace (I := 𝓡 d) (n := ∞)

/-- Canonical homeomorphism between an `OpenSubgroup G` and `(U : TopologicalSpace.Opens G)`. -/
def openSubgroupToOpensHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) : U ≃ₜ (U : TopologicalSpace.Opens G) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _

/-- Definitional forward evaluation of `openSubgroupToOpensHomeomorph`. -/
lemma openSubgroupToOpensHomeomorph_def {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : U) :
    openSubgroupToOpensHomeomorph U x = ⟨x.val, x.property⟩ :=
  rfl

@[simp, grind =]
theorem openSubgroupToOpensHomeomorph_apply_coe {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : U) :
    ((openSubgroupToOpensHomeomorph U x : (U : TopologicalSpace.Opens G)) : G) = x.val :=
  rfl

@[simp, grind =]
theorem openSubgroupToOpensHomeomorph_symm_apply_coe {G : Type*} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (x : (U : TopologicalSpace.Opens G)) :
    (((openSubgroupToOpensHomeomorph U).symm x : U) : G) = x.val :=
  rfl

/-- Canonical open-submanifold `ChartedSpace` on an `OpenSubgroup U` of a charted group `G`. -/
@[instance_reducible]
noncomputable def openSubgroupChartedSpace {H G : Type*} [TopologicalSpace H] [Group G]
    [TopologicalSpace G] (cs : ChartedSpace H G) (U : OpenSubgroup G) : ChartedSpace H U :=
  let : ChartedSpace H G := cs
  (openSubgroupToOpensHomeomorph U).pullbackChartedSpace (H := H)

/-- Definitional characterization of `openSubgroupChartedSpace`. -/
lemma openSubgroupChartedSpace_def {H G : Type*} [TopologicalSpace H] [Group G]
    [TopologicalSpace G] (cs : ChartedSpace H G) (U : OpenSubgroup G) :
    openSubgroupChartedSpace cs U =
      (let : ChartedSpace H G := cs
       (openSubgroupToOpensHomeomorph U).pullbackChartedSpace (H := H)) :=
  rfl

@[simp]
theorem openSubgroupChartedSpace_atlas {H G : Type*} [TopologicalSpace H] [Group G]
    [TopologicalSpace G] (cs : ChartedSpace H G) (U : OpenSubgroup G) :
    (openSubgroupChartedSpace cs U).atlas =
      ((openSubgroupToOpensHomeomorph U).transOpenPartialHomeomorph ·) ''
        (⋃ x : (U : TopologicalSpace.Opens G), {(cs.chartAt x.val).subtypeRestr ⟨x⟩}) :=
  rfl

@[simp]
theorem openSubgroupChartedSpace_chartAt {H G : Type*} [TopologicalSpace H] [Group G]
    [TopologicalSpace G] (cs : ChartedSpace H G) (U : OpenSubgroup G) (x : U) :
    (openSubgroupChartedSpace cs U).chartAt x =
      (openSubgroupToOpensHomeomorph U).transOpenPartialHomeomorph
        ((cs.chartAt x.val).subtypeRestr ⟨openSubgroupToOpensHomeomorph U x⟩) :=
  rfl

/-- Inclusion `(Subtype.val : U → G)` of an open subgroup is smooth. -/
theorem contMDiff_openSubgroup_subtypeVal {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) (U : OpenSubgroup G) :
    (let : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
     let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U := openSubgroupChartedSpace cs U
     ContMDiff (𝓡 d) (𝓡 d) ∞ (Subtype.val : U → G)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  have _ : LieGroup (𝓡 d) ∞ G := hG
  let φ := (openSubgroupToOpensHomeomorph U).pullbackDiffeomorph (𝓡 d) ∞
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U := openSubgroupChartedSpace cs U
  have heq : (Subtype.val : ↥(U : TopologicalSpace.Opens G) → G) ∘ ⇑φ = (Subtype.val : U → G) := by
    ext x
    simp [φ]
  rw [← heq]
  exact contMDiff_subtypeVal.comp φ.contMDiff

/-- Every open subgroup of a smooth real Lie group inherits a smooth real Lie group structure of
the same dimension. -/
theorem HasSmoothRealLieStructure.openSubgroup {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : HasSmoothRealLieStructure d G cs) (U : OpenSubgroup G) :
    HasSmoothRealLieStructure d U (openSubgroupChartedSpace cs U) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  have _ : LieGroup (𝓡 d) ∞ G := hG
  have hval := contMDiff_openSubgroup_subtypeVal hG U
  have hmU := (openSubgroupToOpensHomeomorph U).pullback_isManifold (𝓡 d) ∞
  let φ := (openSubgroupToOpensHomeomorph U).pullbackDiffeomorph (𝓡 d) ∞
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) U := openSubgroupChartedSpace cs U
  have hmul_G : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
      (fun p : U × U ↦ (p.1 : G) * (p.2 : G)) :=
    (contMDiff_mul (𝓡 d) ∞).comp ((hval.comp contMDiff_fst).prodMk (hval.comp contMDiff_snd))
  have hmul_opens : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
      (fun p : U × U ↦ (⟨(p.1 : G) * (p.2 : G), U.mul_mem p.1.property p.2.property⟩ :
        (U : TopologicalSpace.Opens G))) :=
    (ContMDiff.subtypeVal_comp_iff (U : TopologicalSpace.Opens G) _).mp hmul_G
  have hinv_G : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : U ↦ (x : G)⁻¹) :=
    (contMDiff_inv (𝓡 d) ∞).comp hval
  have hinv_opens : ContMDiff (𝓡 d) (𝓡 d) ∞
      (fun x : U ↦ (⟨(x : G)⁻¹, U.inv_mem x.property⟩ : (U : TopologicalSpace.Opens G))) :=
    (ContMDiff.subtypeVal_comp_iff (U : TopologicalSpace.Opens G) _).mp hinv_G
  have hmul_eq : ⇑φ.symm ∘
      (fun p : U × U ↦ (⟨(p.1 : G) * (p.2 : G), U.mul_mem p.1.property p.2.property⟩ :
        (U : TopologicalSpace.Opens G))) = fun p : U × U ↦ p.1 * p.2 := by
    ext p
    simp [φ]
  have hinv_eq : ⇑φ.symm ∘
      (fun x : U ↦ (⟨(x : G)⁻¹, U.inv_mem x.property⟩ : (U : TopologicalSpace.Opens G))) =
        fun x : U ↦ x⁻¹ := by
    ext x
    simp [φ]
  exact { hmU with
    contMDiff_mul := hmul_eq ▸ φ.symm.contMDiff.comp hmul_opens
    contMDiff_inv := hinv_eq ▸ φ.symm.contMDiff.comp hinv_opens }

/-- Intrinsic predicate that a group $G$ equipped with a topology is a Hausdorff
finite-dimensional smooth real Lie group. -/
def IsFiniteDimRealLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  T2Space G ∧ ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
    HasSmoothRealLieStructure d G cs

/-- Definitional characterization of `IsFiniteDimRealLieGroup`. -/
lemma isFiniteDimRealLieGroup_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsFiniteDimRealLieGroup G =
      (T2Space G ∧ ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
        HasSmoothRealLieStructure d G cs) :=
  rfl

@[simp, grind =]
theorem isFiniteDimRealLieGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsFiniteDimRealLieGroup G ↔
      T2Space G ∧ ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
        HasSmoothRealLieStructure d G cs :=
  Iff.rfl

/-- Every `IsFiniteDimRealLieGroup` is Hausdorff. -/
theorem IsFiniteDimRealLieGroup.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : T2Space G :=
  hG.1

/-- Every `IsFiniteDimRealLieGroup` is a topological group. -/
theorem IsFiniteDimRealLieGroup.isTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : IsTopologicalGroup G := by
  obtain ⟨_, _, _, hlie⟩ := hG
  exact hlie.isTopologicalGroup

/-- Every `IsFiniteDimRealLieGroup` is locally compact. -/
theorem IsFiniteDimRealLieGroup.locallyCompactSpace {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : LocallyCompactSpace G := by
  obtain ⟨_, d, cs, _⟩ := hG
  let _ := cs
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G

/-- Every `IsFiniteDimRealLieGroup` is locally connected. -/
theorem IsFiniteDimRealLieGroup.locallyConnectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : LocallyConnectedSpace G := by
  obtain ⟨_, d, cs, _⟩ := hG
  let _ := cs
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) G

/-- Every `IsFiniteDimRealLieGroup` has no small subgroups. -/
theorem IsFiniteDimRealLieGroup.hasNoSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) : HasNoSmallSubgroups G := by
  obtain ⟨_, _, _, hlie⟩ := hG
  exact hlie.hasNoSmallSubgroups

/-- Every connected component of an `IsFiniteDimRealLieGroup` is open. -/
theorem IsFiniteDimRealLieGroup.isOpen_connectedComponent {G : Type*} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) (x : G) :
    IsOpen (connectedComponent x) := by
  have _ := hG.locallyConnectedSpace
  exact _root_.isOpen_connectedComponent

/-- A totally disconnected `IsFiniteDimRealLieGroup` has the discrete topology. -/
theorem IsFiniteDimRealLieGroup.discreteTopology_of_totallyDisconnectedSpace {G : Type*}
    [Group G] [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G)
    [TotallyDisconnectedSpace G] : DiscreteTopology G := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hcomp : connectedComponent x = {x} :=
    totallyDisconnectedSpace_iff_connectedComponent_singleton.mp ‹_› x
  rw [← hcomp]
  exact hG.isOpen_connectedComponent x

/-- Transporting `IsFiniteDimRealLieGroup` along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
theorem IsFiniteDimRealLieGroup.of_continuousMulEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsFiniteDimRealLieGroup G) (e : H ≃ₜ* G) :
    IsFiniteDimRealLieGroup H := by
  obtain ⟨ht2, d, cs, hlie⟩ := hG
  have _ := ht2
  exact ⟨Homeomorph.t2Space e.symm.toHomeomorph, d,
    let _ := cs; e.toHomeomorph.pullbackChartedSpace, hlie.of_continuousMulEquiv e⟩

/-- Invariance of `IsFiniteDimRealLieGroup` under continuous multiplicative equivalences. -/
theorem isFiniteDimRealLieGroup_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsFiniteDimRealLieGroup H ↔ IsFiniteDimRealLieGroup G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Every open subgroup of `IsFiniteDimRealLieGroup` is `IsFiniteDimRealLieGroup`. -/
theorem IsFiniteDimRealLieGroup.openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (U : OpenSubgroup G) :
    IsFiniteDimRealLieGroup U := by
  obtain ⟨ht2, d, cs, hlie⟩ := hG
  have _ := ht2
  exact ⟨inferInstance, d, openSubgroupChartedSpace cs U, hlie.openSubgroup U⟩

/-- Every discrete group is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsFiniteDimRealLieGroup G :=
  ⟨inferInstance, 0, discreteChartedSpace G, hasSmoothRealLieStructure_discrete G⟩

/-- Positive witness: `Circle` is a $1$-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_circle : IsFiniteDimRealLieGroup Circle :=
  ⟨inferInstance, 1, inferInstance, show LieGroup (𝓡 1) ∞ Circle from inferInstance⟩

/-- Subgroup $\{1, -1\} \le \mathrm{Circle}$ of order $2$. -/
noncomputable def circleOrderTwoSubgroup : Subgroup Circle where
  carrier := {1, -1}
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

/-- Definitional carrier of `circleOrderTwoSubgroup`. -/
lemma circleOrderTwoSubgroup_def :
    (circleOrderTwoSubgroup : Set Circle) = {1, -1} :=
  rfl

@[simp]
theorem coe_circleOrderTwoSubgroup :
    (circleOrderTwoSubgroup : Set Circle) = {1, -1} :=
  rfl

@[simp, grind =]
theorem mem_circleOrderTwoSubgroup_iff (z : Circle) :
    z ∈ circleOrderTwoSubgroup ↔ z = 1 ∨ z = -1 :=
  Iff.rfl

/-- Finiteness of the order-$2$ subgroup $\{1, -1\} \le \mathrm{Circle}$. -/
instance instFiniteCircleOrderTwoSubgroup : Finite circleOrderTwoSubgroup :=
  Set.Finite.to_subtype (by simp)

/-- Discrete subspace topology on the finite subgroup $\{1, -1\} \le \mathrm{Circle}$. -/
instance instDiscreteTopologyCircleOrderTwoSubgroup : DiscreteTopology circleOrderTwoSubgroup :=
  Finite.instDiscreteTopology

/-- Compactness of the finite subgroup $\{1, -1\} \le \mathrm{Circle}$. -/
instance instCompactSpaceCircleOrderTwoSubgroup : CompactSpace circleOrderTwoSubgroup :=
  Finite.compactSpace

/-- The Cantor group $\prod_{n \in \mathbb{N}} \{1, -1\}$, a compact Hausdorff totally disconnected
infinite topological group. -/
abbrev CantorGroup : Type := ℕ → circleOrderTwoSubgroup

/-- Negative witness: `CantorGroup` fails `HasNoSmallSubgroups`. -/
theorem not_hasNoSmallSubgroups_cantorGroup :
    ¬ HasNoSmallSubgroups CantorGroup := by
  rintro ⟨U, hU, htriv⟩
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, V, h1V, hpiU⟩ := hU
  let K : Subgroup CantorGroup :=
    { carrier := {f : CantorGroup | ∀ i ∈ I, f i = 1}
      mul_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun ha i hi ↦ by simp [ha i hi] }
  have hKU : (K : Set CantorGroup) ⊆ U := fun f hf ↦
    hpiU fun i hi ↦ by simpa [hf i hi] using mem_of_mem_nhds (h1V i)
  have hK_bot : K = ⊥ := htriv K hKU
  classical
  let m : ℕ := I.sup id + 1
  have hm_notMem : m ∉ I := fun hm ↦
    Nat.lt_irrefl _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  let g : CantorGroup := Function.update 1 m ⟨-1, Or.inr rfl⟩
  have hgK : g ∈ K := fun i hi ↦
    Function.update_of_ne (by rintro rfl; exact hm_notMem hi) _ _
  have hgK_bot : g ∈ (⊥ : Subgroup CantorGroup) := hK_bot ▸ hgK
  have hg1 : g = 1 := Subgroup.mem_bot.mp hgK_bot
  have hgm : (g m : Circle) = 1 := congrArg (fun f : CantorGroup ↦ (f m : Circle)) hg1
  have hgm' : (-1 : ℂ) = 1 := by simpa [g] using congrArg (Subtype.val : Circle → ℂ) hgm
  norm_num at hgm'

/-- Negative witness: `CantorGroup` is a compact Hausdorff topological group that is not a
finite-dimensional real Lie group. -/
theorem not_isFiniteDimRealLieGroup_cantorGroup :
    ¬ IsFiniteDimRealLieGroup CantorGroup :=
  fun h ↦ not_hasNoSmallSubgroups_cantorGroup h.hasNoSmallSubgroups

end TopologicalGroup

end SmoothRealLieGroups

section ComponentQuotientAndVanDantzig

namespace TopologicalGroup

/-- Canonical homeomorphism $G / G^\circ \simeq_t \mathrm{ConnectedComponents}\,G$ identifying the
coset space of the identity connected component with $\pi_0(G)$. -/
def componentQuotientHomeomorph (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    G ⧸ Subgroup.connectedComponentOfOne G ≃ₜ ConnectedComponents G := by
  have hrel : ∀ a b : G,
      (QuotientGroup.leftRel (Subgroup.connectedComponentOfOne G)) a b ↔
        connectedComponent a = connectedComponent b := by
    intro a b
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_connectedComponentOfOne_iff]
    have hmul_comp : connectedComponent b = a • connectedComponent (a⁻¹ * b) := by
      rw [smul_connectedComponent, mul_inv_cancel_left]
    have h1_comp : connectedComponent a = a • connectedComponent (1 : G) := by
      rw [smul_connectedComponent, mul_one]
    constructor
    · intro hmem
      rw [hmul_comp, h1_comp, connectedComponent_eq hmem]
    · intro heq
      rw [hmul_comp, h1_comp] at heq
      have hset : connectedComponent (1 : G) = connectedComponent (a⁻¹ * b) := by
        simpa [inv_smul_smul] using congrArg (a⁻¹ • ·) heq
      rw [hset]
      exact mem_connectedComponent
  exact
    { toFun := Quotient.lift ConnectedComponents.mk fun a b hab ↦
        ConnectedComponents.coe_eq_coe.mpr ((hrel a b).mp hab)
      invFun := Quotient.lift (QuotientGroup.mk (s := Subgroup.connectedComponentOfOne G))
        fun a b hab ↦ Quotient.sound ((hrel a b).mpr hab)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
      continuous_toFun := continuous_coinduced_dom.mpr ConnectedComponents.continuous_coe
      continuous_invFun := continuous_coinduced_dom.mpr QuotientGroup.continuous_mk }

/-- Definitional characterization of `componentQuotientHomeomorph`. -/
lemma componentQuotientHomeomorph_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ⇑(componentQuotientHomeomorph G) ∘
      (QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) =
        ConnectedComponents.mk :=
  rfl

@[simp, grind =]
theorem componentQuotientHomeomorph_mk (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) :
    componentQuotientHomeomorph G (QuotientGroup.mk g) = ConnectedComponents.mk g :=
  rfl

@[simp, grind =]
theorem componentQuotientHomeomorph_symm_mk (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) :
    (componentQuotientHomeomorph G).symm (ConnectedComponents.mk g) = QuotientGroup.mk g :=
  rfl

/-- For every topological group $G$, the component quotient $G / G^\circ$ is Hausdorff. -/
theorem t2Space_quotient_connectedComponentOfOne (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    T2Space (G ⧸ Subgroup.connectedComponentOfOne G) :=
  inferInstance

/-- A topological group $G$ is **almost connected** if $G / G^\circ$ is compact. -/
def IsAlmostConnected (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)

/-- Definitional characterization of `IsAlmostConnected`. -/
lemma isAlmostConnected_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsAlmostConnected G = CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) :=
  rfl

@[simp, grind =]
theorem isAlmostConnected_iff (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsAlmostConnected G ↔ CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) :=
  Iff.rfl

/-- Every compact topological group is almost connected. -/
theorem isAlmostConnected_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : IsAlmostConnected G :=
  Quotient.compactSpace

/-- Every preconnected topological group is almost connected. -/
theorem isAlmostConnected_of_preconnectedSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] : IsAlmostConnected G := by
  have _ : Subsingleton (G ⧸ Subgroup.connectedComponentOfOne G) := by
    refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ QuotientGroup.eq.mpr ?_⟩
    simp
  exact Finite.compactSpace

/-- Transporting `IsAlmostConnected` along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
theorem IsAlmostConnected.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hG : IsAlmostConnected G) (e : H ≃ₜ* G) : IsAlmostConnected H := by
  have _ : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) := hG
  have _ : CompactSpace (ConnectedComponents G) :=
    (componentQuotientHomeomorph G).compactSpace
  let f : ConnectedComponents G → ConnectedComponents H :=
    e.symm.continuous.connectedComponentsMap
  have hf_surj : Function.Surjective f := fun c ↦ by
    obtain ⟨h, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk (e h), congrArg ConnectedComponents.mk (e.symm_apply_apply h)⟩
  have _ : CompactSpace (ConnectedComponents H) :=
    hf_surj.compactSpace e.symm.continuous.connectedComponentsMap_continuous
  exact (componentQuotientHomeomorph H).symm.compactSpace

/-- Negative witness: `Multiplicative ℤ` with the discrete topology is not almost connected. -/
theorem not_isAlmostConnected_multiplicative_int :
    ¬ IsAlmostConnected (Multiplicative ℤ) := by
  intro hac
  let Q := Multiplicative ℤ ⧸ Subgroup.connectedComponentOfOne (Multiplicative ℤ)
  have _ : CompactSpace Q := hac
  have _ : DiscreteTopology Q := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    have heq : ({(QuotientGroup.mk x : Q)} : Set Q) =
        QuotientGroup.mk '' ({x} : Set (Multiplicative ℤ)) := by simp
    rw [heq]
    exact QuotientGroup.isOpenMap_coe _ (isOpen_discrete _)
  have hinj : Function.Injective (QuotientGroup.mk : Multiplicative ℤ → Q) := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ connectedComponent (1 : Multiplicative ℤ) := QuotientGroup.eq.mp hab
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance 1] at hmem
    exact inv_mul_eq_one.mp hmem
  have _ : Infinite Q := Infinite.of_injective _ hinj
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := Q))

/-- A topological group $G$ is **locally profinite** if $G$ is Hausdorff, locally compact, and
every identity neighborhood contains a compact open subgroup $K \le G$. -/
def IsLocallyProfinite (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  T2Space G ∧ LocallyCompactSpace G ∧
    ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, CompactSpace K ∧ (K : Set G) ⊆ U

/-- Definitional characterization of `IsLocallyProfinite`. -/
lemma isLocallyProfinite_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsLocallyProfinite G =
      (T2Space G ∧ LocallyCompactSpace G ∧
        ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, CompactSpace K ∧ (K : Set G) ⊆ U) :=
  rfl

@[simp, grind =]
theorem isLocallyProfinite_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsLocallyProfinite G ↔
      T2Space G ∧ LocallyCompactSpace G ∧
        ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, CompactSpace K ∧ (K : Set G) ⊆ U :=
  Iff.rfl

/-- **Van Dantzig's theorem**: in any locally compact Hausdorff totally disconnected topological
group $G$, every neighborhood $U \in \mathcal{N}(1)$ contains a compact open subgroup $K \le G$. -/
theorem exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, CompactSpace K ∧ (K : Set G) ⊆ U := by
  obtain ⟨U₀, hU₀U, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hC_comp, h1_intC, hCU₀⟩ := exists_compact_subset hU₀_open h1U₀
  obtain ⟨V, ⟨hV_closed, hV_open⟩, h1V, hV_intC⟩ :=
    (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp
      (inferInstance : ZeroDimensionalSpace G)).mem_nhds_iff.mp
      (isOpen_interior.mem_nhds h1_intC)
  have hV_comp : IsCompact V :=
    hC_comp.of_isClosed_subset hV_closed (hV_intC.trans interior_subset)
  let W : Set G := {g : G | g • V ⊆ V}
  have h1W : (1 : G) ∈ W := by simp [W]
  have hW_sub_V : W ⊆ V := fun g hg ↦ by simpa using hg (mem_smul_set.mpr ⟨1, h1V, mul_one g⟩)
  have hW_mul : ∀ {a b : G}, a ∈ W → b ∈ W → a * b ∈ W := by
    intro a b ha hb
    change (a * b) • V ⊆ V
    rw [mul_smul]
    exact (smul_set_mono hb).trans ha
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hprod : ({g} : Set G) ×ˢ V ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' V := by
      rintro ⟨g', v⟩ ⟨hg', hv⟩
      obtain rfl : g' = g := hg'
      exact hg (mem_smul_set.mpr ⟨v, hv, rfl⟩)
    obtain ⟨O₁, O₂, hO₁_open, _, hgO₁, hVO₂, hOO⟩ :=
      generalized_tube_lemma isCompact_singleton hV_comp
        (hV_open.preimage continuous_mul) hprod
    refine Filter.mem_of_superset (hO₁_open.mem_nhds (hgO₁ (mem_singleton g))) fun g' hg' ↦ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact @hOO (g', v) ⟨hg', hVO₂ hv⟩
  have hW_closed : IsClosed W := by
    have heq : W = ⋂ v ∈ V, (fun g : G ↦ g * v) ⁻¹' V := by
      ext g
      simp [W, subset_def, mem_smul_set]
    rw [heq]
    exact isClosed_biInter fun v _ ↦ hV_closed.preimage (continuous_mul_const v)
  let Kset : Set G := W ∩ W⁻¹
  have hK_open : IsOpen Kset := hW_open.inter hW_open.inv
  have hK_closed : IsClosed Kset := hW_closed.inter hW_closed.inv
  have hK_sub_V : Kset ⊆ V := inter_subset_left.trans hW_sub_V
  have hK_comp : IsCompact Kset := hV_comp.of_isClosed_subset hK_closed hK_sub_V
  let K : OpenSubgroup G :=
    { carrier := Kset
      mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨hW_mul ha1 hb1, by rw [Set.mem_inv, mul_inv_rev]; exact hW_mul hb2 ha2⟩
      one_mem' := ⟨h1W, by simp [h1W]⟩
      inv_mem' := fun ⟨ha1, ha2⟩ ↦ ⟨ha2, by simpa using ha1⟩
      isOpen' := hK_open }
  exact ⟨K, isCompact_iff_compactSpace.mp hK_comp,
    hK_sub_V.trans ((hV_intC.trans interior_subset).trans (hCU₀.trans hU₀U))⟩

/-- Every locally profinite topological group is totally disconnected. -/
theorem IsLocallyProfinite.totallyDisconnectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsLocallyProfinite G) :
    TotallyDisconnectedSpace G := by
  obtain ⟨ht2, _, hbase⟩ := hG
  have _ : T2Space G := ht2
  refine totallyDisconnectedSpace_iff_connectedComponent_singleton.mpr fun x ↦ ?_
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr mem_connectedComponent)
  by_contra hyx
  have hne : (1 : G) ≠ x⁻¹ * y := fun h1 ↦ hyx (inv_mul_eq_one.mp h1.symm).symm
  obtain ⟨K, _, hK_sub⟩ := hbase ({x⁻¹ * y}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hne)
  have hclopen : IsClopen ((x • (K : Set G)) : Set G) :=
    ⟨(Homeomorph.mulLeft x).isClosedMap _ K.isClosed,
      (Homeomorph.mulLeft x).isOpenMap _ K.isOpen⟩
  have hxK : x ∈ (x • (K : Set G) : Set G) := ⟨1, K.one_mem, mul_one x⟩
  have hyK : y ∈ (x • (K : Set G) : Set G) := hclopen.connectedComponent_subset hxK hy
  obtain ⟨k, hk, rfl⟩ := hyK
  exact hK_sub hk (by simp)

/-- **Van Dantzig characterization of locally profinite groups**: a topological group $G$ is
locally profinite if and only if it is Hausdorff, locally compact, and totally disconnected. -/
theorem isLocallyProfinite_iff_totallyDisconnectedSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsLocallyProfinite G ↔ T2Space G ∧ LocallyCompactSpace G ∧ TotallyDisconnectedSpace G :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.totallyDisconnectedSpace⟩,
   fun ⟨ht2, hlc, htd⟩ ↦
     have _ := ht2; have _ := hlc; have _ := htd
     ⟨ht2, hlc, fun _ hU ↦ exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hU⟩⟩

/-- **Almost-connected open-subgroup reduction**: every locally compact topological group $G$
contains an open (hence closed and locally compact) almost-connected subgroup $H \le G$ with
$G^\circ \le H$. -/
theorem exists_isAlmostConnected_openSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    ∃ H : OpenSubgroup G, IsAlmostConnected H ∧
      Subgroup.connectedComponentOfOne G ≤ H.toSubgroup := by
  let N₀ := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ N₀
  have _ : LocallyCompactSpace Q :=
    IsOpenQuotientMap.locallyCompactSpace
      ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk,
        fun V hV ↦ QuotientGroup.isOpenMap_coe _ hV⟩
  obtain ⟨KQ, hKQ_comp, _⟩ :=
    exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace (G := Q) Filter.univ_mem
  let H : OpenSubgroup G := KQ.comap (QuotientGroup.mk' N₀) QuotientGroup.continuous_mk
  have hN₀_le : N₀ ≤ H.toSubgroup := Subgroup.connectedComponentOfOne_le_of_isOpen H.isOpen
  have hconn_le : (Subgroup.connectedComponentOfOne G).comap H.toSubgroup.subtype ≤
      Subgroup.connectedComponentOfOne H := by
    let ι : N₀ → H := fun x ↦ ⟨x.val, hN₀_le x.property⟩
    have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtypeVal _
    have himg : ((Subtype.val : H → G) ⁻¹' (N₀ : Set G)) = Set.range ι := by
      ext ⟨h, hh⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_range]
      refine ⟨fun hn ↦ ⟨⟨h, hn⟩, rfl⟩, fun ⟨⟨x, hx⟩, hxh⟩ ↦ ?_⟩
      have hxh' : x = h := congrArg Subtype.val hxh
      exact hxh' ▸ hx
    have _ : PreconnectedSpace N₀ :=
      Subtype.preconnectedSpace (s := (N₀ : Set G)) isPreconnected_connectedComponent
    have hpre_G0 : IsPreconnected ((Subtype.val : H → G) ⁻¹' (N₀ : Set G)) := by
      rw [himg]
      exact isPreconnected_range hι_cont
    intro x hx
    exact hpre_G0.subset_connectedComponent
      (show (1 : H) ∈ (Subtype.val : H → G) ⁻¹' (N₀ : Set G) from N₀.one_mem) hx
  classical
  let πH : H → KQ := fun h ↦ ⟨QuotientGroup.mk h.val, h.property⟩
  have hπH_cont : Continuous πH :=
    Continuous.subtype_mk (QuotientGroup.continuous_mk.comp continuous_subtypeVal) _
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨g, hq⟩, rfl⟩
  let φ : KQ → H ⧸ Subgroup.connectedComponentOfOne H := fun k ↦
    Quotient.liftOn' k.val
      (fun g ↦ if hg : g ∈ H.toSubgroup then QuotientGroup.mk (⟨g, hg⟩ : H) else 1)
      fun a b hab ↦ by
        have hmk : (QuotientGroup.mk a : Q) = QuotientGroup.mk b := Quotient.sound hab
        have ha_iff : a ∈ H.toSubgroup ↔ b ∈ H.toSubgroup := by
          change (QuotientGroup.mk a : Q) ∈ KQ.toSubgroup ↔
            (QuotientGroup.mk b : Q) ∈ KQ.toSubgroup
          rw [hmk]
        by_cases ha : a ∈ H.toSubgroup
        · have hb : b ∈ H.toSubgroup := ha_iff.mp ha
          simp only [ha, hb, ↓reduceDIte]
          have hmem_ab : (⟨a, ha⟩ : H)⁻¹ * ⟨b, hb⟩ ∈
              (Subgroup.connectedComponentOfOne G).comap H.toSubgroup.subtype :=
            (QuotientGroup.leftRel_apply (s := N₀)).mp hab
          exact QuotientGroup.eq.mpr (hconn_le hmem_ab)
        · have hb : b ∉ H.toSubgroup := fun hb ↦ ha (ha_iff.mpr hb)
          simp only [ha, hb, ↓reduceDIte]
  have hφ_comp : φ ∘ πH = QuotientGroup.mk := by
    ext ⟨g, hg⟩
    change (if hg' : g ∈ H.toSubgroup then QuotientGroup.mk (⟨g, hg'⟩ : H) else 1) = _
    split_ifs with hg'
    · rfl
    · exact (hg' hg).elim
  have hπH_open : IsOpenMap πH := by
    intro V hV
    have hV_open_G : IsOpen ((Subtype.val : H → G) '' V) :=
      H.isOpen.isOpenMap_subtypeVal V hV
    have hQ_open : IsOpen (QuotientGroup.mk '' ((Subtype.val : H → G) '' V) : Set Q) :=
      QuotientGroup.isOpenMap_coe _ hV_open_G
    have hpre : πH '' V = (Subtype.val : KQ → Q) ⁻¹'
        (QuotientGroup.mk '' ((Subtype.val : H → G) '' V)) := by
      ext ⟨q, hq⟩
      constructor
      · rintro ⟨h, hhV, heq⟩
        exact ⟨h.val, ⟨h, hhV, rfl⟩, congrArg Subtype.val heq⟩
      · rintro ⟨g, ⟨h, hhV, rfl⟩, hmk⟩
        exact ⟨h, hhV, Subtype.ext hmk⟩
    rw [hpre]
    exact hQ_open.preimage continuous_subtypeVal
  have hφ_cont : Continuous φ :=
    (hπH_open.isQuotientMap hπH_cont hπH_surj).continuous_iff.mpr
      (hφ_comp ▸ QuotientGroup.continuous_mk)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨πH h, congrFun hφ_comp h⟩
  have _ : CompactSpace KQ := hKQ_comp
  exact ⟨H, hφ_surj.compactSpace hφ_cont, hN₀_le⟩

/-- Every discrete topological group is locally profinite. -/
theorem isLocallyProfinite_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsLocallyProfinite G := by
  refine ⟨inferInstance, inferInstance, fun U hU ↦ ?_⟩
  let K : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have _ : Subsingleton K := ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  exact ⟨K, Finite.compactSpace, fun x hx ↦ hx.symm ▸ mem_of_mem_nhds hU⟩

/-- Positive witness: the non-discrete Cantor group `CantorGroup` is locally profinite. -/
theorem isLocallyProfinite_cantorGroup : IsLocallyProfinite CantorGroup :=
  (isLocallyProfinite_iff_totallyDisconnectedSpace CantorGroup).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Negative witness: the connected compact Lie group `Circle` is not locally profinite. -/
theorem not_isLocallyProfinite_circle : ¬ IsLocallyProfinite Circle := by
  intro ⟨_, _, hbase⟩
  have hne : (1 : Circle) ≠ (-1 : Circle) := by
    intro h
    have hc := congrArg (Subtype.val : Circle → ℂ) h
    norm_num at hc
  obtain ⟨K, _, hsub⟩ := hbase ({(-1 : Circle)}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hne)
  have hsurj : Function.Surjective Circle.exp := fun z ↦
    ⟨Complex.arg z, Subtype.ext <| by
      simpa [Circle.coe_exp, mul_comm] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)⟩
  have _ : PreconnectedSpace Circle := ⟨hsurj.range_eq ▸ isPreconnected_range Circle.exp.continuous⟩
  rcases isClopen_iff.mp ⟨K.isClosed, K.isOpen⟩ with hempty | huniv
  · exact Set.notMem_empty (1 : Circle) (hempty ▸ K.one_mem)
  · exact hsub (huniv ▸ Set.mem_univ (-1 : Circle)) rfl

end TopologicalGroup

end ComponentQuotientAndVanDantzig

section LieQuotientKernels

namespace Subgroup

/-- A subgroup $N \le G$ is a **Lie quotient kernel** if $N$ is compact, normal in $G$, and the
quotient group $G / N$ is a Hausdorff finite-dimensional smooth real Lie group. -/
def IsLieQuotientKernel {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) : Prop :=
  CompactSpace N ∧ ∃ (_ : N.Normal), TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)

/-- Definitional characterization of `Subgroup.IsLieQuotientKernel`. -/
lemma isLieQuotientKernel_def {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    N.IsLieQuotientKernel =
      (CompactSpace N ∧ ∃ (_ : N.Normal), TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)) :=
  rfl

@[simp, grind =]
theorem isLieQuotientKernel_iff {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    N.IsLieQuotientKernel ↔
      CompactSpace N ∧ ∃ (_ : N.Normal), TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N) :=
  Iff.rfl

/-- Every `IsLieQuotientKernel` subgroup is compact. -/
theorem IsLieQuotientKernel.compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} (hN : N.IsLieQuotientKernel) : CompactSpace N :=
  hN.1

/-- Every `IsLieQuotientKernel` subgroup is normal. -/
theorem IsLieQuotientKernel.normal {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} (hN : N.IsLieQuotientKernel) : N.Normal :=
  hN.2.choose

/-- For every `IsLieQuotientKernel` subgroup $N \le G$, the quotient $G / N$ is a Hausdorff
finite-dimensional smooth real Lie group. -/
theorem IsLieQuotientKernel.isFiniteDimRealLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} (hN : N.IsLieQuotientKernel) :
    (let _ := hN.normal; TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N)) :=
  hN.2.choose_spec

/-- Positive witness: for any Hausdorff finite-dimensional smooth real Lie group $G$, the trivial
subgroup `⊥` is a Lie quotient kernel. -/
theorem isLieQuotientKernel_bot {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (⊥ : Subgroup G).IsLieQuotientKernel := by
  have _ : Subsingleton (⊥ : Subgroup G) :=
      ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  exact ⟨Finite.compactSpace, inferInstance,
    hG.of_continuousMulEquiv (QuotientGroup.quotientBotContinuousMulEquiv (G := G))⟩

/-- Negative witness: `(⊤ : Subgroup (Multiplicative ℤ))` is not a Lie quotient kernel because
`Multiplicative ℤ` is noncompact. -/
theorem not_isLieQuotientKernel_top_multiplicative_int :
    ¬ (⊤ : Subgroup (Multiplicative ℤ)).IsLieQuotientKernel := by
  intro htop
  have _ : CompactSpace (⊤ : Subgroup (Multiplicative ℤ)) := htop.compactSpace
  have hinj : Function.Injective (fun n : Multiplicative ℤ ↦
      (⟨n, trivial⟩ : (⊤ : Subgroup (Multiplicative ℤ)))) := fun _ _ h ↦ Subtype.ext_iff.mp h
  have _ : Infinite (⊤ : Subgroup (Multiplicative ℤ)) := Infinite.of_injective _ hinj
  exact Infinite.not_finite
    (finite_of_compact_of_discrete (X := (⊤ : Subgroup (Multiplicative ℤ))))

end Subgroup

end LieQuotientKernels

