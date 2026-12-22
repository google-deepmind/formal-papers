module

public import PaperLib.Analysis.Complex.Fuchsian.LimitSet
public import PaperLib.Geometry.Hyperbolic.CollarInequality
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction

import PaperLib.Geometry.Hyperbolic.SurfaceWitness
import PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPolygon
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Topology.Circle.Arc

/-!
# Mess's Rigidity Theorem for Second-Kind Convex-Cocompact Fuchsian Groups

This module proves Mess's rigidity theorem on discreteness and commensurability of axis
automorphisms and isoaxial Fuchsian groups of the second kind, together with a sharp
counterexample showing that the non-elementary hypothesis is essential. All results are proved
under standard Lean axioms.

## Main declarations

* `discreteTopology_of_invariant_discrete_two_points`,
  `finiteIndex_of_discrete_invariant_cocompact`, `commensurable_of_discrete_invariant_cocompact`,
  and `autAxes_discrete_and_finiteIndex_of_invariant_subset`: abstract discreteness and
  finite-index criteria in `PSL(2, ℝ)`.
* `boundarySideSet`, `boundarySideSet_def`, `mem_boundarySideSet_iff`,
  `smul_mem_boundarySideSet_of_mem_autAxes`, `subset_convexHullLimitSet_of_mem_boundarySideSet`,
  `infinite_boundarySideSet_of_isSecondKind`, `finite_boundarySideSet_inter_closedBall`, and
  `areUltraparallel_of_mem_boundarySideSet`: geometry, local finiteness, and ultraparallelism of
  boundary geodesics.
* `minimalPerpFeetSet`, `minimalPerpFeetSet_def`, `mem_minimalPerpFeetSet_iff`,
  `mess_autAxes_discrete_and_finiteIndex`, and `mess_commensurable_of_isIsoaxial_of_isSecondKind`:
  Mess's rigidity theorem for non-elementary convex-cocompact Fuchsian groups of the second kind.
* `exists_elementary_isIsoaxial_not_commensurable`: sharpness counterexample via `dilation 1` and
  `dilation √2`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

namespace Fuchsian

open Matrix.SpecialLinearGroup (dilation)
open PaperLib.Fuchsian

/-! ### 1. Discreteness and Finite Index from Invariant Discrete Subsets -/

/-- If `H ≤ PSL(2, ℝ)` stabilizes setwise a discrete subset `S ⊆ ℍ` containing at least two
distinct points, then `H` is discrete in `PSL(2, ℝ)`. -/
theorem discreteTopology_of_invariant_discrete_two_points {H : Subgroup PSL(2, ℝ)} {S : Set ℍ}
    (hdisc : DiscreteTopology S) (hinv : ∀ h ∈ H, h • S ⊆ S) {p₀ p₁ : ℍ}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hne : p₀ ≠ p₁) : DiscreteTopology H := by
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({⟨p₀, hp₀⟩} : Set S))
  obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({⟨p₁, hp₁⟩} : Set S))
  let V : Set PSL(2, ℝ) :=
    {g : PSL(2, ℝ) | g • p₀ ∈ U₀} ∩ {g : PSL(2, ℝ) | g • p₁ ∈ U₁}
  have hpre : (Subtype.val ⁻¹' V : Set H) = {1} := by
    ext ⟨h, hhH⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Subtype.ext_iff, Subgroup.coe_one, V]
    constructor
    · rintro ⟨h₀U, h₁U⟩
      have h₀_sub : (⟨h • p₀, hinv h hhH (Set.smul_mem_smul_set hp₀)⟩ : S) ∈
          ({⟨p₀, hp₀⟩} : Set S) := hU₀_eq ▸ h₀U
      have h₁_sub : (⟨h • p₁, hinv h hhH (Set.smul_mem_smul_set hp₁)⟩ : S) ∈
          ({⟨p₁, hp₁⟩} : Set S) := hU₁_eq ▸ h₁U
      exact Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
        (congrArg Subtype.val (Set.mem_singleton_iff.mp h₀_sub))
        (congrArg Subtype.val (Set.mem_singleton_iff.mp h₁_sub)) hne.symm
    · rintro rfl
      rw [one_smul, one_smul]
      exact ⟨by change (⟨p₀, hp₀⟩ : S) ∈ Subtype.val ⁻¹' U₀; rw [hU₀_eq]; rfl,
        by change (⟨p₁, hp₁⟩ : S) ∈ Subtype.val ⁻¹' U₁; rw [hU₁_eq]; rfl⟩
  exact discreteTopology_of_isOpen_singleton_one (hpre ▸ isOpen_induced_iff.mpr
    ⟨V, (hU₀_open.preimage (continuous_id.smul continuous_const)).inter
      (hU₁_open.preimage (continuous_id.smul continuous_const)), rfl⟩)

/-- If `Γ ≤ H ≤ PSL(2, ℝ)` with `H` discrete, and `X ⊆ ℍ` is nonempty, `H`-invariant, and
covered by `Γ`-translates of a compact set `K ⊆ ℍ`, then `Γ` has finite index in `H`. -/
theorem finiteIndex_of_discrete_invariant_cocompact {Γ H : Subgroup PSL(2, ℝ)} (hle : Γ ≤ H)
    [DiscreteTopology H] {X : Set ℍ} (hne : X.Nonempty) (hH : ∀ h ∈ H, h • X ⊆ X)
    (hK : ∃ K : Set ℍ, IsCompact K ∧ X ⊆ ⋃ γ : Γ, γ • K) :
    (Γ.subgroupOf H).FiniteIndex := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨K, hK_comp, hcov⟩ := hK
  have hfin : ({h : H | (h • ({z₀} : Set ℍ) ∩ K).Nonempty} : Set H).Finite :=
    (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul H ℍ))
      isCompact_singleton hK_comp
  let F : Set H := Inv.inv '' {h : H | (h • ({z₀} : Set ℍ) ∩ K).Nonempty}
  have hsurj : QuotientGroup.mk '' F = (Set.univ : Set (H ⧸ Γ.subgroupOf H)) := by
    ext q; simp only [Set.mem_univ, iff_true, Set.mem_image]
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, k, hkK, hkeq⟩ := Set.mem_iUnion.mp
      (hcov (hH (h⁻¹ : H) (H.inv_mem h.property) (Set.smul_mem_smul_set hz₀)))
    change (γ : PSL(2, ℝ)) • k = (h⁻¹ : PSL(2, ℝ)) • z₀ at hkeq
    let γH : H := ⟨(γ : PSL(2, ℝ)), hle γ.property⟩
    have hk_mem : ((γH⁻¹ * h⁻¹ : H) • z₀) ∈ K := by
      change ((γ : PSL(2, ℝ))⁻¹ * (h⁻¹ : PSL(2, ℝ))) • z₀ ∈ K
      rw [mul_smul, ← hkeq, inv_smul_smul]; exact hkK
    refine ⟨(γH⁻¹ * h⁻¹)⁻¹, ⟨γH⁻¹ * h⁻¹, ⟨_, ⟨z₀, Set.mem_singleton z₀, rfl⟩, hk_mem⟩, rfl⟩, ?_⟩
    rw [QuotientGroup.eq, _root_.mul_inv_rev, inv_inv, inv_inv, Subgroup.mem_subgroupOf]
    change (((h * γH : H)⁻¹ * h : H) : PSL(2, ℝ)) ∈ Γ
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact Γ.inv_mem γ.property
  have : Finite (H ⧸ Γ.subgroupOf H) :=
    Set.finite_univ_iff.mp (hsurj ▸ (hfin.image Inv.inv).image QuotientGroup.mk)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Under the hypotheses of `finiteIndex_of_discrete_invariant_cocompact`, `Γ` and `H` are
commensurable in `PSL(2, ℝ)`. -/
theorem commensurable_of_discrete_invariant_cocompact {Γ H : Subgroup PSL(2, ℝ)} (hle : Γ ≤ H)
    [DiscreteTopology H] {X : Set ℍ} (hne : X.Nonempty) (hH : ∀ h ∈ H, h • X ⊆ X)
    (hK : ∃ K : Set ℍ, IsCompact K ∧ X ⊆ ⋃ γ : Γ, γ • K) :
    Subgroup.Commensurable Γ H := by
  have hfin := finiteIndex_of_discrete_invariant_cocompact hle hne hH hK
  refine ⟨Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hfin, ?_⟩
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.subgroupOf_eq_top.mpr hle]
  infer_instance

/-- Specialization of discreteness and finite index to `H = autAxes Γ` when `Γ` is non-elementary,
convex-cocompact, and admits an `autAxes Γ`-invariant discrete subset `S ⊆ convexHullLimitSet Γ`
with at least two distinct points. -/
theorem autAxes_discrete_and_finiteIndex_of_invariant_subset {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (hcc : IsConvexCocompact Γ) {S : Set ℍ}
    (hsub : S ⊆ convexHullLimitSet Γ) (hdisc : DiscreteTopology S)
    (hinv : ∀ h ∈ autAxes Γ, h • S ⊆ S) {p₀ p₁ : ℍ} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S)
    (hne : p₀ ≠ p₁) :
    DiscreteTopology (autAxes Γ) ∧ (Γ.subgroupOf (autAxes Γ)).FiniteIndex ∧
      Subgroup.Commensurable Γ (autAxes Γ) := by
  have hdiscH := discreteTopology_of_invariant_discrete_two_points hdisc hinv hp₀ hp₁ hne
  have hX_inv : ∀ h ∈ autAxes Γ, h • convexHullLimitSet Γ ⊆ convexHullLimitSet Γ := fun h hh ↦
    (smul_convexHullLimitSet_eq_of_mem_autAxes hΓ hh).subset
  exact ⟨hdiscH,
    finiteIndex_of_discrete_invariant_cocompact (le_autAxes Γ) ⟨p₀, hsub hp₀⟩ hX_inv
      hcc.exists_compact_cover_convexHullLimitSet,
    commensurable_of_discrete_invariant_cocompact (le_autAxes Γ) ⟨p₀, hsub hp₀⟩ hX_inv
      hcc.exists_compact_cover_convexHullLimitSet⟩

/-! ### 2. Complementary Open Arcs of the Limit Set and Boundary Sides -/

/-- The collection of **boundary geodesics** (`Set ℍ`) of `Γ ≤ PSL(2, ℝ)`: hyperbolic geodesic
lines whose two ideal endpoints in `OnePoint ℝ` form the frontier of a connected component of
`(limitSet Γ)ᶜ`. -/
def boundarySideSet (Γ : Subgroup PSL(2, ℝ)) : Set (Set ℍ) :=
  {L : Set ℍ | ∃ (ξ : OnePoint ℝ) (g : PSL(2, ℝ)),
    ξ ∈ (limitSet Γ)ᶜ ∧
    frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
      {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} ∧
    L = Set.range (geodesicLine g)}

/-- Definitional unfolding of `Fuchsian.boundarySideSet`. -/
theorem boundarySideSet_def (Γ : Subgroup PSL(2, ℝ)) :
    boundarySideSet Γ =
      {L : Set ℍ | ∃ (ξ : OnePoint ℝ) (g : PSL(2, ℝ)),
        ξ ∈ (limitSet Γ)ᶜ ∧
        frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
          {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} ∧
        L = Set.range (geodesicLine g)} := by
  rfl

/-- Membership characterization for `Fuchsian.boundarySideSet`. -/
@[simp, grind =]
theorem mem_boundarySideSet_iff {Γ : Subgroup PSL(2, ℝ)} {L : Set ℍ} :
    L ∈ boundarySideSet Γ ↔
      ∃ (ξ : OnePoint ℝ) (g : PSL(2, ℝ)),
        ξ ∈ (limitSet Γ)ᶜ ∧
        frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
          {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} ∧
        L = Set.range (geodesicLine g) :=
  Iff.rfl

private lemma coe_cayleyBoundary_eq_onePointCayleyEquiv (ξ : OnePoint ℝ) :
    (cayleyBoundary ξ : ℂ) = (TopologicalSpace.onePointCayleyEquiv ξ : ℂ) := by
  cases ξ with
  | infty => rw [cayleyBoundary_infty, TopologicalSpace.coe_onePointCayleyEquiv_infty]; rfl
  | coe x =>
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley,
      TopologicalSpace.coe_onePointCayleyEquiv_coe]

private lemma endpoints_of_range_geodesicLine_eq {g₁ g₂ : PSL(2, ℝ)}
    (h : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂)) :
    ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
      {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • (∞ : OnePoint ℝ)} := by
  have hc := congrArg (fun S : Set ℂ ↦ S ∩ Metric.sphere (0 : ℂ) 1)
    (congrArg (fun T : Set ℍ ↦ closure (TopologicalSpace.cayleyEmbed '' T)) h)
  rw [TopologicalSpace.closure_cayleyEmbed_range_geodesicLine_inter_sphere g₁,
    TopologicalSpace.closure_cayleyEmbed_range_geodesicLine_inter_sphere g₂] at hc
  have hinj : Function.Injective
      (fun p : OnePoint ℝ ↦ (TopologicalSpace.onePointCayleyEquiv p : ℂ)) :=
    Subtype.val_injective.comp TopologicalSpace.onePointCayleyEquiv.injective
  ext p
  exact iff_of_eq (by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff] using
      congrArg (fun S : Set ℂ ↦ (TopologicalSpace.onePointCayleyEquiv p : ℂ) ∈ S) hc)

private lemma range_geodesicLine_eq_of_endpoints_eq {g₁ g₂ : PSL(2, ℝ)}
    (h : ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
      {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • (∞ : OnePoint ℝ)}) :
    Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) := by
  have hm0 : g₂ • ((0 : ℝ) : OnePoint ℝ) ∈
      ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • (∞ : OnePoint ℝ)} : Set _) := h ▸ Set.mem_insert _ _
  have hmi : g₂ • (∞ : OnePoint ℝ) ∈
      ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • (∞ : OnePoint ℝ)} : Set _) :=
    h ▸ Set.mem_insert_of_mem _ rfl
  have hne : g₂ • ((0 : ℝ) : OnePoint ℝ) ≠ g₂ • (∞ : OnePoint ℝ) := fun heq ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g₂ heq)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hmi
  rcases hm0 with h0 | h0 <;> rcases hmi with hi | hi
  · exact absurd (h0.trans hi.symm) hne
  · obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0.symm hi.symm
    exact (range_geodesicLine_mul_dilation g₁ s).symm
  · obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
      (g := g₁) (g' := g₂ * TauCeti.pslS)
      (by rw [mul_smul, pslS_smul_zero, hi]) (by rw [mul_smul, pslS_smul_infty, h0])
    rw [← range_geodesicLine_mul_pslS g₂, hs, range_geodesicLine_mul_dilation]
  · exact absurd (h0.trans hi.symm) hne

private lemma disjoint_Ioo_imp_le {a₁ b₁ a₂ b₂ : ℝ} (h : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂))
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra hnot; push Not at hnot
  let m : ℝ := (max a₁ a₂ + min b₁ b₂) / 2
  have hlt : max a₁ a₂ < min b₁ b₂ := lt_min (max_lt h₁ hnot.1) (max_lt hnot.2 h₂)
  exact Set.disjoint_left.mp h
    ⟨(le_max_left a₁ a₂).trans_lt (by dsimp only [m]; linarith),
      (show m < min b₁ b₂ by dsimp only [m]; linarith).trans_le (min_le_left _ _)⟩
    ⟨(le_max_right a₁ a₂).trans_lt (by dsimp only [m]; linarith),
      (show m < min b₁ b₂ by dsimp only [m]; linarith).trans_le (min_le_right _ _)⟩

private lemma isOpen_circleExp_image_Ioo (a b : ℝ) : IsOpen (Circle.exp '' Ioo a b) := by
  have heq : Circle.exp '' Ioo a b = (Circle.exp '' Icc (b - 2 * Real.pi) a)ᶜ := by
    rw [TauCeti.compl_circleExp_image_Icc, sub_add_cancel]
  exact heq ▸ (TauCeti.isClosed_circleExp_image_Icc _ _).isOpen_compl

private lemma frontier_circleExp_image_Ioo {a b : ℝ} (hab : a < b) (hba : b - a < 2 * Real.pi) :
    frontier (Circle.exp '' Ioo a b) = {Circle.exp a, Circle.exp b} := by
  have hcl : closure (Circle.exp '' Ioo a b) = Circle.exp '' Icc a b :=
    subset_antisymm (closure_minimal (Set.image_mono Ioo_subset_Icc_self)
      (TauCeti.isClosed_circleExp_image_Icc a b)) (by
      rw [← closure_Ioo hab.ne]; exact image_closure_subset_closure_image Circle.exp.continuous)
  rw [frontier, hcl, (isOpen_circleExp_image_Ioo a b).interior_eq,
    ← (Circle.exp_injOn_Icc hba).image_sdiff_subset Ioo_subset_Icc_self]
  have hdiff : Icc a b \ Ioo a b = {a, b} := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        fun h1' ↦ Or.inr (le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1', hlt⟩)), ?_⟩
    rintro (rfl | rfl) <;> [exact ⟨⟨le_rfl, hab.le⟩, fun h ↦ h.1.ne rfl⟩;
      exact ⟨⟨hab.le, le_rfl⟩, fun h ↦ h.2.ne rfl⟩]
  rw [hdiff, Set.image_pair]

private lemma isOpen_connectedComponentIn_real {W : Set ℝ} (hW : IsOpen W) (t : ℝ) :
    IsOpen (connectedComponentIn W t) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW y (connectedComponentIn_subset W t hy)
  refine mem_nhds_iff.mpr ⟨Metric.ball y r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  rw [connectedComponentIn_eq hy]
  exact (convex_ball y r).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hr) hball

private lemma endpoints_not_mem_of_connectedComponentIn_eq_Ioo {W : Set ℝ} {tx a b : ℝ}
    (hW : IsOpen W) (hab : a < b) (hJ : connectedComponentIn W tx = Ioo a b) :
    a ∉ W ∧ b ∉ W := by
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW a ha
    let r : ℝ := min δ (b - a); have hr : 0 < r := lt_min hδ (sub_pos.mpr hab)
    have hmid : a + r / 2 ∈ connectedComponentIn W tx :=
      hJ ▸ ⟨by linarith, by linarith [min_le_right δ (b - a)]⟩
    have hsub : Metric.ball a r ⊆ Ioo a b := by
      rw [← hJ, connectedComponentIn_eq hmid]
      exact (convex_ball a r).isPreconnected.subset_connectedComponentIn (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        exact half_lt_self hr) ((Metric.ball_subset_ball (min_le_left _ _)).trans hball)
    linarith [(hsub (by rw [Metric.mem_ball, Real.dist_eq, show a - r / 2 - a = -(r / 2) by ring,
      abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)).1]
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW b hb
    let r : ℝ := min δ (b - a); have hr : 0 < r := lt_min hδ (sub_pos.mpr hab)
    have hmid : b - r / 2 ∈ connectedComponentIn W tx :=
      hJ ▸ ⟨by linarith [min_le_right δ (b - a)], by linarith⟩
    have hsub : Metric.ball b r ⊆ Ioo a b := by
      rw [← hJ, connectedComponentIn_eq hmid]
      exact (convex_ball b r).isPreconnected.subset_connectedComponentIn (by
        rw [Metric.mem_ball, Real.dist_eq, show b - r / 2 - b = -(r / 2) by ring, abs_neg,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr)
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball)
    linarith [(hsub (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hr)]; exact half_lt_self hr)).2]

private lemma frontier_connectedComponentIn_compl_limitSet_rel {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {t₀ : ℝ}
    (hp₀ : cayleyBoundary.symm (Circle.exp t₀) ∈ limitSet Γ) {ξ : OnePoint ℝ}
    (hξ : ξ ∈ (limitSet Γ)ᶜ) :
    ∃ a b : ℝ, t₀ ≤ a ∧ a < b ∧ b ≤ t₀ + 2 * Real.pi ∧ b - a < 2 * Real.pi ∧
      cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ = Circle.exp '' Ioo a b ∧
      frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
        {cayleyBoundary.symm (Circle.exp a), cayleyBoundary.symm (Circle.exp b)} ∧
      cayleyBoundary.symm (Circle.exp a) ∈ limitSet Γ ∧
      cayleyBoundary.symm (Circle.exp b) ∈ limitSet Γ ∧
      cayleyBoundary.symm (Circle.exp a) ≠ cayleyBoundary.symm (Circle.exp b) := by
  let Λ : Set Circle := cayleyBoundary '' limitSet Γ
  let U : Set Circle := Λᶜ
  have hU_eq : U = cayleyBoundary '' (limitSet Γ)ᶜ := by simp [U, Λ, cayleyBoundary.image_compl]
  have hxU : cayleyBoundary ξ ∈ U := hU_eq ▸ ⟨ξ, hξ, rfl⟩
  have hp₀Λ : Circle.exp t₀ ∈ Λ := ⟨_, hp₀, cayleyBoundary.apply_symm_apply _⟩
  have hU_open : IsOpen U :=
    ((cayleyBoundary.isClosed_image).mpr (isClosed_limitSet Γ)).isOpen_compl
  have hc_t₀ : ({Circle.exp t₀} : Set Circle)ᶜ = Circle.exp '' Ioo t₀ (t₀ + 2 * Real.pi) := by
    simpa [Set.Icc_self] using TauCeti.compl_circleExp_image_Icc t₀ t₀
  have hU_sub : U ⊆ Circle.exp '' Ioo t₀ (t₀ + 2 * Real.pi) :=
    hc_t₀ ▸ fun _ hy heq ↦ hy ((Set.mem_singleton_iff.mp heq) ▸ hp₀Λ)
  obtain ⟨tx, htx_I, htx_exp⟩ := hU_sub hxU
  let W : Set ℝ := Circle.exp ⁻¹' U ∩ Ioo t₀ (t₀ + 2 * Real.pi)
  have hW_open : IsOpen W := (hU_open.preimage Circle.exp.continuous).inter isOpen_Ioo
  have htx_W : tx ∈ W := ⟨by simpa [htx_exp] using hxU, htx_I⟩
  let J : Set ℝ := connectedComponentIn W tx
  have hJ_open : IsOpen J := isOpen_connectedComponentIn_real hW_open tx
  have hJ_sub : J ⊆ Ioo t₀ (t₀ + 2 * Real.pi) :=
    (connectedComponentIn_subset W tx).trans Set.inter_subset_right
  have hJ_ne : J.Nonempty := ⟨tx, mem_connectedComponentIn htx_W⟩
  let a : ℝ := sInf J; let b : ℝ := sSup J
  have ha_ge : t₀ ≤ a := le_csInf hJ_ne fun _ hy ↦ (hJ_sub hy).1.le
  have hb_le : b ≤ t₀ + 2 * Real.pi := csSup_le hJ_ne fun _ hy ↦ (hJ_sub hy).2.le
  have hJ_eq : J = Ioo a b := by
    have hbddB : BddBelow J := ⟨t₀, fun _ hy ↦ (hJ_sub hy).1.le⟩
    have hbddA : BddAbove J := ⟨t₀ + 2 * Real.pi, fun _ hy ↦ (hJ_sub hy).2.le⟩
    refine subset_antisymm (fun y hy ↦ ?_) fun u hu ↦ ?_
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open y hy
      have h1 := csInf_le hbddB (hball (by
        rw [Metric.mem_ball, Real.dist_eq, show y - r / 2 - y = -(r / 2) by ring, abs_neg,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr))
      have h2 := le_csSup hbddA (hball (by
        rw [Metric.mem_ball, Real.dist_eq, show y + r / 2 - y = r / 2 by ring,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr))
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨y₁, hy₁, hy₁_lt⟩ := (csInf_lt_iff hbddB hJ_ne).mp hu.1
      obtain ⟨y₂, hy₂, hu_lt_y₂⟩ := (lt_csSup_iff hbddA hJ_ne).mp hu.2
      exact isPreconnected_connectedComponentIn.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hu_lt_y₂.le⟩
  have hab : a < b := by
    have htx_J : tx ∈ J := mem_connectedComponentIn htx_W
    rw [hJ_eq] at htx_J; exact htx_J.1.trans htx_J.2
  have hnot_ep := endpoints_not_mem_of_connectedComponentIn_eq_Ioo hW_open hab hJ_eq
  have haΛ : Circle.exp a ∈ Λ := (eq_or_lt_of_le ha_ge).elim (fun h ↦ h ▸ hp₀Λ)
    fun hta ↦ by_contra fun hn ↦ hnot_ep.1 ⟨hn, hta, hab.trans_le hb_le⟩
  have hbΛ : Circle.exp b ∈ Λ := (eq_or_lt_of_le hb_le).elim
    (fun hb_eq ↦ by rw [hb_eq, Circle.exp_add_two_pi]; exact hp₀Λ)
    fun hbt ↦ by_contra fun hn ↦ hnot_ep.2 ⟨hn, ha_ge.trans_lt hab, hbt⟩
  have hIoo_sub_U : Circle.exp '' Ioo a b ⊆ U := by
    rw [← hJ_eq]; rintro _ ⟨t, ht, rfl⟩; exact (connectedComponentIn_subset W tx ht).1
  have hba : b - a < 2 * Real.pi := by_contra fun hge ↦ by
    obtain ⟨y, hyΛ, hy_ne⟩ := (((infinite_limitSet_of_isNonElementary hΓ).image
      cayleyBoundary.injective.injOn).sdiff (Set.finite_singleton (Circle.exp t₀))).nonempty
    have hy_arc : y ∈ Circle.exp '' Ioo a b := by
      rw [show a = t₀ by linarith, show b = t₀ + 2 * Real.pi by linarith]
      exact hc_t₀ ▸ hy_ne
    exact hIoo_sub_U hy_arc hyΛ
  have hcomp_eq : cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ =
      Circle.exp '' Ioo a b := by
    rw [cayleyBoundary.image_connectedComponentIn hξ, ← hU_eq]
    have hxt : cayleyBoundary ξ ∈ Circle.exp '' Ioo a b := by
      have htx_J : tx ∈ J := mem_connectedComponentIn htx_W
      rw [hJ_eq] at htx_J; exact ⟨tx, htx_J, htx_exp⟩
    refine subset_antisymm ?_ ((isPreconnected_Ioo.image _
      Circle.exp.continuous.continuousOn).subset_connectedComponentIn hxt hIoo_sub_U)
    let O₂ : Set Circle := Circle.exp '' Ioo b (a + 2 * Real.pi)
    have hO₂_eq : O₂ = (Circle.exp '' Icc a b)ᶜ := (TauCeti.compl_circleExp_image_Icc a b).symm
    have hU_cov : U ⊆ Circle.exp '' Ioo a b ∪ O₂ := fun y hyU ↦ by
      by_cases hyI : y ∈ Circle.exp '' Icc a b
      · obtain ⟨t, ht, rfl⟩ := hyI
        exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h ↦ hyU (h ▸ haΛ)),
          lt_of_le_of_ne ht.2 (fun h ↦ hyU (h ▸ hbΛ))⟩, rfl⟩
      · exact Or.inr (hO₂_eq ▸ hyI)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_circleExp_image_Ioo a b) (isOpen_circleExp_image_Ioo b (a + 2 * Real.pi))
      (TauCeti.compl_circleExp_image_Icc a b ▸
        Disjoint.mono_left (Set.image_mono Ioo_subset_Icc_self) disjoint_compl_right)
      ((connectedComponentIn_subset U (cayleyBoundary ξ)).trans hU_cov)
      ⟨cayleyBoundary ξ, mem_connectedComponentIn hxU, hxt⟩
  have hfront : frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
      {cayleyBoundary.symm (Circle.exp a), cayleyBoundary.symm (Circle.exp b)} := by
    have himg : cayleyBoundary '' frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
        {Circle.exp a, Circle.exp b} := by
      rw [cayleyBoundary.image_frontier, hcomp_eq, frontier_circleExp_image_Ioo hab hba]
    simpa [Set.image_image, Set.image_pair] using
      congrArg (fun S : Set Circle ↦ cayleyBoundary.symm '' S) himg
  obtain ⟨wa, hwaΛ, hwa⟩ := haΛ; obtain ⟨wb, hwbΛ, hwb⟩ := hbΛ
  exact ⟨a, b, ha_ge, hab, hb_le, hba, hcomp_eq, hfront,
    by rwa [← hwa, cayleyBoundary.symm_apply_apply],
    by rwa [← hwb, cayleyBoundary.symm_apply_apply],
    fun heq ↦ hab.ne (Circle.exp_injOn_Icc hba ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
      (cayleyBoundary.symm.injective heq))⟩

private lemma exists_circleExp_mem_limitSet_ne {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (η : OnePoint ℝ) :
    ∃ t₀ : ℝ, cayleyBoundary.symm (Circle.exp t₀) ∈ limitSet Γ ∧
      cayleyBoundary.symm (Circle.exp t₀) ≠ η := by
  obtain ⟨ζ, hζ, hζ_ne⟩ := ((infinite_limitSet_of_isNonElementary hΓ).sdiff
    (Set.finite_singleton η)).nonempty
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (cayleyBoundary ζ)
  exact ⟨t₀, by rwa [ht₀, cayleyBoundary.symm_apply_apply],
    by simpa [ht₀, cayleyBoundary.symm_apply_apply] using hζ_ne⟩

private lemma disjoint_frontier_connectedComponentIn {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {ξ₁ ξ₂ : OnePoint ℝ}
    (hξ₁ : ξ₁ ∈ (limitSet Γ)ᶜ) (hξ₂ : ξ₂ ∈ (limitSet Γ)ᶜ)
    (hne : connectedComponentIn (limitSet Γ)ᶜ ξ₁ ≠ connectedComponentIn (limitSet Γ)ᶜ ξ₂) :
    Disjoint (frontier (connectedComponentIn (limitSet Γ)ᶜ ξ₁))
      (frontier (connectedComponentIn (limitSet Γ)ᶜ ξ₂)) := by
  rw [Set.disjoint_left]; intro η hη₁ hη₂
  obtain ⟨t₀, hp₀, hp₀_ne⟩ := exists_circleExp_mem_limitSet_ne hΓ η
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, _, hc₁, hf₁, ha₁Λ, hb₁Λ, _⟩ :=
    frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ₁
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, _, hc₂, hf₂, _, _, _⟩ :=
    frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ₂
  have hηΛ : η ∈ limitSet Γ := by rw [hf₁] at hη₁; rcases hη₁ with rfl | rfl <;> assumption
  have hdisjC : Disjoint (connectedComponentIn (limitSet Γ)ᶜ ξ₁)
      (connectedComponentIn (limitSet Γ)ᶜ ξ₂) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hdisjI : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂) := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
    have htc₁ : Circle.exp t ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₁ := by
      rw [hc₁]; exact ⟨t, ht₁, rfl⟩
    have htc₂ : Circle.exp t ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₂ := by
      rw [hc₂]; exact ⟨t, ht₂, rfl⟩
    obtain ⟨w₁, hw₁, hw₁e⟩ := htc₁; obtain ⟨w₂, hw₂, hw₂e⟩ := htc₂
    exact Set.disjoint_left.mp hdisjC hw₁ (cayleyBoundary.injective (hw₁e.trans hw₂e.symm) ▸ hw₂)
  have hor_or := disjoint_Ioo_imp_le hdisjI hab₁ hab₂
  have hce_ne : cayleyBoundary η ≠ Circle.exp t₀ := fun heq ↦ hp₀_ne
    (by simpa [cayleyBoundary.symm_apply_apply] using (congrArg cayleyBoundary.symm heq).symm)
  have hex_arc : ∀ {a b : ℝ} {ξ : OnePoint ℝ}, t₀ ≤ a → a < b → b ≤ t₀ + 2 * Real.pi →
      frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
        {cayleyBoundary.symm (Circle.exp a), cayleyBoundary.symm (Circle.exp b)} →
      η ∈ frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) →
      ∃ c ∈ Ioc t₀ (t₀ + 2 * Real.pi), Circle.exp c = cayleyBoundary η ∧ (c = a ∨ c = b) := by
    intro a b ξ ha hb_lt hb_le hf hη
    rw [hf] at hη; rcases hη with rfl | rfl
    · refine ⟨a, ⟨lt_of_le_of_ne ha ?_, hb_lt.le.trans hb_le⟩,
        (cayleyBoundary.apply_symm_apply _).symm, Or.inl rfl⟩
      rintro rfl; exact hce_ne (cayleyBoundary.apply_symm_apply _)
    · exact ⟨b, ⟨ha.trans_lt hb_lt, hb_le⟩, (cayleyBoundary.apply_symm_apply _).symm, Or.inr rfl⟩
  obtain ⟨c₁, hc₁I, hc₁e, hc₁ab⟩ := hex_arc ha₁ hab₁ hb₁ hf₁ hη₁
  obtain ⟨c₂, hc₂I, hc₂e, hc₂ab⟩ := hex_arc ha₂ hab₂ hb₂ hf₂ hη₂
  have hc_eq : c₁ = c₂ := Circle.exp_injOn_Ioc (by linarith) hc₁I hc₂I (hc₁e.trans hc₂e.symm)
  subst hc_eq
  have hnot : ∀ {a b : ℝ} {ξ : OnePoint ℝ},
      cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ = Circle.exp '' Ioo a b →
      ∀ t ∈ Ioo a b, Circle.exp t ∉ cayleyBoundary '' limitSet Γ := by
    rintro a b ξ hc t ht ⟨w, hwΛ, hweq⟩
    have hm : cayleyBoundary w ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ := by
      rw [hc]; exact ⟨t, ht, hweq.symm⟩
    exact connectedComponentIn_subset _ _ (cayleyBoundary.injective.mem_set_image.mp hm) hwΛ
  let r : ℝ := min (b₁ - a₁) (b₂ - a₂)
  have hr : 0 < r := lt_min (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  have havoid : ∀ t ∈ Ioo (c₁ - r) (c₁ + r), t ≠ c₁ →
      Circle.exp t ∉ cayleyBoundary '' limitSet Γ := by
    intro t ht hne
    rcases hc₁ab with h1 | h1 <;> rcases hc₂ab with h2 | h2
    · exfalso; subst h1; rcases hor_or with h | h <;> linarith
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot hc₂ t ⟨by linarith [ht.1, min_le_right (b₁ - a₁) (b₂ - a₂)], by linarith⟩
      · exact hnot hc₁ t ⟨by linarith, by linarith [ht.2, min_le_left (b₁ - a₁) (b₂ - a₂)]⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot hc₁ t ⟨by linarith [ht.1, min_le_left (b₁ - a₁) (b₂ - a₂)], by linarith⟩
      · exact hnot hc₂ t ⟨by linarith, by linarith [ht.2, min_le_right (b₁ - a₁) (b₂ - a₂)]⟩
    · exfalso; subst h1; rcases hor_or with h | h <;> linarith
  let V : Set (OnePoint ℝ) := cayleyBoundary ⁻¹' (Circle.exp '' Ioo (c₁ - r) (c₁ + r))
  obtain ⟨w, hwV, hwΛ, hwne⟩ := mem_closure_iff.mp
    (mem_closure_limitSet_sdiff_singleton hΓ hηΛ) V
    ((isOpen_circleExp_image_Ioo _ _).preimage cayleyBoundary.continuous)
    (by rw [Set.mem_preimage, ← hc₁e]; exact ⟨c₁, ⟨by linarith, by linarith⟩, rfl⟩)
  obtain ⟨t, ht, hteq⟩ := hwV
  have ht_ne : t ≠ c₁ := by
    rintro rfl; exact hwne (cayleyBoundary.injective (hteq.symm.trans hc₁e))
  exact havoid t ht ht_ne ⟨w, hwΛ, hteq.symm⟩

/-- Boundary geodesics are `autAxes Γ`-equivariant for non-elementary `Γ`. -/
theorem smul_mem_boundarySideSet_of_mem_autAxes {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    {h : PSL(2, ℝ)} (hh : h ∈ autAxes Γ) {L : Set ℍ} (hL : L ∈ boundarySideSet Γ) :
    h • L ∈ boundarySideSet Γ := by
  obtain ⟨ξ, g, hξ, hfr, rfl⟩ := hL
  have hlim : h • limitSet Γ = limitSet Γ := smul_limitSet_eq_of_mem_autAxes hΓ hh
  let he : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    { toFun := fun p ↦ h • p, invFun := fun p ↦ h⁻¹ • p,
      left_inv := inv_smul_smul h, right_inv := smul_inv_smul h,
      continuous_toFun := continuous_psl_smul_onePoint h,
      continuous_invFun := continuous_psl_smul_onePoint h⁻¹ }
  have hhe : ∀ p : OnePoint ℝ, he p = h • p := fun _ ↦ rfl
  have himg_compl : he '' (limitSet Γ)ᶜ = (limitSet Γ)ᶜ := by
    ext p; simp only [Set.mem_image, Set.mem_compl_iff, hhe]
    constructor
    · rintro ⟨q, hq, rfl⟩ hmem
      rw [← hlim] at hmem
      exact hq (Set.smul_mem_smul_set_iff.mp hmem)
    · intro hp
      refine ⟨h⁻¹ • p, fun hmem ↦ hp ?_, smul_inv_smul h p⟩
      rw [← hlim]; exact ⟨h⁻¹ • p, hmem, smul_inv_smul h p⟩
  refine ⟨h • ξ, h * g, himg_compl ▸ ⟨ξ, hξ, rfl⟩, ?_, smul_range_geodesicLine h g⟩
  have hfr' := congrArg (fun S : Set (OnePoint ℝ) ↦ he '' S) hfr
  rw [he.image_frontier, he.image_connectedComponentIn hξ, himg_compl] at hfr'
  simpa [hhe, Set.image_pair, mul_smul] using hfr'

/-- Every boundary geodesic of a non-elementary subgroup lies inside `convexHullLimitSet Γ`. -/
theorem subset_convexHullLimitSet_of_mem_boundarySideSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {L : Set ℍ} (hL : L ∈ boundarySideSet Γ) :
    L ⊆ convexHullLimitSet Γ := by
  obtain ⟨ξ, g, hξ, hfr, rfl⟩ := hL
  obtain ⟨t₀, hp₀, _⟩ := exists_circleExp_mem_limitSet_ne hΓ ξ
  obtain ⟨_, _, _, _, _, _, _, hfr', haΛ, hbΛ, _⟩ :=
    frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ
  have hsub : ({g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) ⊆
      limitSet Γ := by
    rw [← hfr, hfr']; rintro p (rfl | rfl) <;> assumption
  exact range_geodesicLine_subset_convexHullLimitSet
    (hsub (Set.mem_insert _ _)) (hsub (Set.mem_insert_of_mem _ rfl))

/-- Every non-elementary subgroup of the second kind has infinitely many boundary geodesics. -/
theorem infinite_boundarySideSet_of_isSecondKind {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (h2 : IsSecondKind Γ) : (boundarySideSet Γ).Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨t₀, hp₀, _⟩ := exists_circleExp_mem_limitSet_ne hΓ ∞
  let 𝒞 : Set (Set (OnePoint ℝ)) :=
    (fun ξ : OnePoint ℝ ↦ connectedComponentIn (limitSet Γ)ᶜ ξ) '' (limitSet Γ)ᶜ
  have hC_rep : ∀ C ∈ 𝒞, ∃ (g : PSL(2, ℝ)),
      frontier C = {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} ∧
      Set.range (geodesicLine g) ∈ boundarySideSet Γ := by
    rintro C ⟨ξ, hξ, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, hfr, _, _, hne⟩ :=
      frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ
    obtain ⟨g, hg0, hgi⟩ := OnePoint.exists_psl_smul_zero_infty_eq hne
    have hfr_g : frontier (connectedComponentIn (limitSet Γ)ᶜ ξ) =
        {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} := by rw [hfr, hg0, hgi]
    exact ⟨g, hfr_g, ⟨ξ, g, hξ, hfr_g, rfl⟩⟩
  let toLine : Set (OnePoint ℝ) → Set ℍ := fun C ↦
    if hC : C ∈ 𝒞 then Set.range (geodesicLine (hC_rep C hC).choose) else ∅
  have h𝒞_fin : 𝒞.Finite := by
    refine Set.Finite.of_finite_image (f := toLine) (hfin.subset ?_) ?_
    · rintro _ ⟨C, hC, rfl⟩
      simp only [toLine]; split_ifs; exact (hC_rep C hC).choose_spec.2
    · rintro C₁ ⟨ξ₁, hξ₁, rfl⟩ C₂ ⟨ξ₂, hξ₂, rfl⟩ heq
      have h1 : connectedComponentIn (limitSet Γ)ᶜ ξ₁ ∈ 𝒞 := ⟨ξ₁, hξ₁, rfl⟩
      have h2' : connectedComponentIn (limitSet Γ)ᶜ ξ₂ ∈ 𝒞 := ⟨ξ₂, hξ₂, rfl⟩
      simp only [toLine] at heq; split_ifs at heq
      have hfr_eq := (hC_rep _ h1).choose_spec.1.trans
        ((endpoints_of_range_geodesicLine_eq heq).trans (hC_rep _ h2').choose_spec.1.symm)
      by_contra hne
      have hmem2 : (hC_rep _ h2').choose • ((0 : ℝ) : OnePoint ℝ) ∈
          frontier (connectedComponentIn (limitSet Γ)ᶜ ξ₂) :=
        (Set.ext_iff.mp (hC_rep _ h2').choose_spec.1 _).mpr (Set.mem_insert _ _)
      have hmem1 : (hC_rep _ h2').choose • ((0 : ℝ) : OnePoint ℝ) ∈
          frontier (connectedComponentIn (limitSet Γ)ᶜ ξ₁) := by
        rw [hfr_eq]; exact hmem2
      exact Set.disjoint_left.mp
        (disjoint_frontier_connectedComponentIn hΓ hξ₁ hξ₂ hne) hmem1 hmem2
  let Ucov : Set (OnePoint ℝ) := ⋃ C ∈ 𝒞, closure C
  have hUcov_closed : IsClosed Ucov := h𝒞_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hF_sub : limitSet Γ ∩ Ucov ⊆ ⋃ C ∈ 𝒞, frontier C := by
    rintro η ⟨hη, hU⟩
    obtain ⟨C, ⟨ξ, hξ, rfl⟩, hη_cl⟩ := Set.mem_iUnion₂.mp hU
    exact Set.mem_biUnion ⟨ξ, hξ, rfl⟩ ⟨hη_cl, fun hint ↦
      connectedComponentIn_subset _ _ (interior_subset hint) hη⟩
  have hF_fin : (limitSet Γ ∩ Ucov).Finite := (h𝒞_fin.biUnion fun C hC ↦ by
    rw [(hC_rep C hC).choose_spec.1]; exact (Set.finite_singleton _).insert _).subset hF_sub
  obtain ⟨η, hηΛ, hη_not⟩ := ((infinite_limitSet_of_isNonElementary hΓ).sdiff hF_fin).nonempty
  have hint : η ∈ interior (limitSet Γ) := mem_interior.mpr ⟨Ucovᶜ,
    fun p hp ↦ by_contra fun hp_not ↦
      hp (Set.mem_biUnion ⟨p, hp_not, rfl⟩ (subset_closure (mem_connectedComponentIn hp_not))),
    hUcov_closed.isOpen_compl, fun h ↦ hη_not ⟨hηΛ, h⟩⟩
  rw [(isClosed_limitSet Γ).isNowhereDense_iff.mp (isNowhereDense_limitSet_of_isSecondKind hΓ h2)]
    at hint
  exact hint

/-! ### 3. Local Finiteness and Ultraparallelism of Boundary Sides -/

private lemma norm_cayleyBoundary_sub_eq_two_imp {ξ η : OnePoint ℝ}
    (h : ‖(cayleyBoundary ξ : ℂ) - (cayleyBoundary η : ℂ)‖ = 2) :
    (cayleyBoundary η : ℂ) = -(cayleyBoundary ξ : ℂ) := by
  let u : ℂ := (cayleyBoundary ξ : ℂ)
  let v : ℂ := (cayleyBoundary η : ℂ)
  have hu : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hv : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hsub : Complex.normSq (u - v) = 4 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  have hsum : Complex.normSq (u + v) = 0 := by
    rw [Complex.normSq_add, Complex.normSq_sub] at *; linarith [hu, hv, hsub]
  exact eq_neg_of_add_eq_zero_right (Complex.normSq_eq_zero.mp hsum)

private lemma norm_cayleyBoundary_dilation_pair_ge {d : ℝ} (hd : 0 ≤ d) {ξ₀ ξ₁ : OnePoint ℝ}
    (hanti : (cayleyBoundary ξ₁ : ℂ) = -(cayleyBoundary ξ₀ : ℂ)) :
    2 * Real.exp (-d) ≤
      ‖(cayleyBoundary (((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) • ξ₀) : ℂ) -
        (cayleyBoundary (((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) • ξ₁) : ℂ)‖ := by
  have he : 1 ≤ Real.exp d := Real.one_le_exp hd
  have hanti' : (cayleyBoundary ξ₀ : ℂ) = -(cayleyBoundary ξ₁ : ℂ) :=
    neg_eq_iff_eq_neg.mp hanti.symm
  have himp : ∀ x y : ℝ,
      (cayleyBoundary (x : OnePoint ℝ) : ℂ) = -(cayleyBoundary (y : OnePoint ℝ) : ℂ) →
      x * y = -1 := by
    intro x y hxy
    simp only [cayleyBoundary_coe, TauCeti.coe_boundaryCayley] at hxy
    have hzx : (x : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg le_rfl
    have hzy : (y : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg le_rfl
    have hmul : ((x : ℂ) - Complex.I) * ((y : ℂ) + Complex.I) =
        -(((y : ℂ) - Complex.I) * ((x : ℂ) + Complex.I)) := by
      rw [← div_mul_cancel₀ ((x : ℂ) - Complex.I) hzx, hxy]; field_simp
    have hre := congrArg Complex.re hmul
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, sub_zero, Complex.add_re, add_zero, Complex.neg_re, Complex.sub_im,
      Complex.add_im, mul_one, zero_add] at hre
    linarith
  cases ξ₀ with
  | infty =>
    have hξ₁ : ξ₁ = ((0 : ℝ) : OnePoint ℝ) := cayleyBoundary.injective (Subtype.ext (by
      rw [hanti, cayleyBoundary_infty, Circle.coe_one, cayleyBoundary_zero]))
    rw [hξ₁, dilation_smul_infty, dilation_smul_zero, cayleyBoundary_infty, Circle.coe_one,
      cayleyBoundary_zero]
    norm_num; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)]
  | coe x =>
    cases ξ₁ with
    | infty =>
      have hx0 : x = 0 := OnePoint.coe_eq_coe.mp (cayleyBoundary.injective (Subtype.ext (by
        rw [cayleyBoundary_zero, hanti', cayleyBoundary_infty, Circle.coe_one])))
      rw [hx0, dilation_smul_zero, dilation_smul_infty, cayleyBoundary_zero, cayleyBoundary_infty,
        Circle.coe_one]
      norm_num; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)]
    | coe y =>
      have hxy : x * y = -1 := himp x y hanti'
      have hx_ne : x ≠ 0 := left_ne_zero_of_mul (by linarith)
      rw [dilation_smul_coe, dilation_smul_coe, cayleyBoundary_coe, cayleyBoundary_coe,
        TauCeti.coe_boundaryCayley, TauCeti.coe_boundaryCayley]
      set u : ℝ := Real.exp d * x; set v : ℝ := Real.exp d * y
      have hzu : (u : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg le_rfl
      have hzv : (v : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg le_rfl
      have hdiff : ((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I) -
          ((v : ℂ) - Complex.I) / ((v : ℂ) + Complex.I) =
          (2 * Complex.I * ((u - v : ℝ) : ℂ)) /
            (((u : ℂ) + Complex.I) * ((v : ℂ) + Complex.I)) := by
        rw [div_sub_div _ _ hzu hzv]; push_cast; ring
      have hnorm_sum (w : ℝ) : ‖(w : ℂ) + Complex.I‖ = √(w ^ 2 + 1) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, hnorm_sum u, hnorm_sum v]
      have hy' : y = -1 / x := eq_div_of_mul_eq hx_ne (by linarith)
      have hnum : |u - v| = Real.exp d * (x ^ 2 + 1) / |x| := by
        rw [show u - v = Real.exp d * (x ^ 2 + 1) / x by simp only [u, v, hy']; field_simp; ring,
          abs_div, abs_of_pos (mul_pos (Real.exp_pos d) (by positivity))]
      have he2 : 1 ≤ Real.exp d ^ 2 := by nlinarith
      have hden1 : √(u ^ 2 + 1) ≤ Real.exp d * √(x ^ 2 + 1) := by
        rw [← Real.sqrt_sq (Real.exp_pos d).le, ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (by simp only [u, mul_pow]; nlinarith)
      have hden2 : √(v ^ 2 + 1) ≤ Real.exp d * √(x ^ 2 + 1) / |x| := by
        rw [show v ^ 2 + 1 = (Real.exp d ^ 2 + x ^ 2) / x ^ 2 by simp only [v, hy']; field_simp,
          Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
        refine div_le_div_of_nonneg_right ?_ (abs_nonneg x)
        calc √(Real.exp d ^ 2 + x ^ 2)
            ≤ √(Real.exp d ^ 2 * (x ^ 2 + 1)) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
          _ = Real.exp d * √(x ^ 2 + 1) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos d).le]
      have hden_pos : 0 < √(u ^ 2 + 1) * √(v ^ 2 + 1) :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
      have hden_le : √(u ^ 2 + 1) * √(v ^ 2 + 1) ≤ Real.exp d ^ 2 * (x ^ 2 + 1) / |x| := by
        calc √(u ^ 2 + 1) * √(v ^ 2 + 1)
            ≤ (Real.exp d * √(x ^ 2 + 1)) * (Real.exp d * √(x ^ 2 + 1) / |x|) :=
              mul_le_mul hden1 hden2 (Real.sqrt_nonneg _) (by positivity)
          _ = Real.exp d ^ 2 * (√(x ^ 2 + 1) ^ 2) / |x| := by ring
          _ = Real.exp d ^ 2 * (x ^ 2 + 1) / |x| := by rw [Real.sq_sqrt (by positivity)]
      rw [le_div_iff₀ hden_pos, hnum]
      calc 2 * Real.exp (-d) * (√(u ^ 2 + 1) * √(v ^ 2 + 1))
          ≤ 2 * Real.exp (-d) * (Real.exp d ^ 2 * (x ^ 2 + 1) / |x|) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 2 * (Real.exp (-d) * Real.exp d) * (Real.exp d * (x ^ 2 + 1) / |x|) := by ring
        _ = 2 * (Real.exp d * (x ^ 2 + 1) / |x|) := by
            rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos d).ne', mul_one]

private lemma norm_cayleyBoundary_endpoints_ge_of_dist_le {g : PSL(2, ℝ)} {t M : ℝ}
    (_hM : 0 ≤ M) (ht : dist (geodesicLine g t) UpperHalfPlane.I ≤ M) :
    2 * Real.exp (-M) ≤
      ‖(cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)‖ := by
  let g₁ : PSL(2, ℝ) := g * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))
  have hg₁0 : g₁ • ((0 : ℝ) : OnePoint ℝ) = g • ((0 : ℝ) : OnePoint ℝ) := by
    dsimp only [g₁]; rw [mul_smul, dilation_smul_zero]
  have hg₁i : g₁ • (∞ : OnePoint ℝ) = g • (∞ : OnePoint ℝ) := by
    dsimp only [g₁]; rw [mul_smul, dilation_smul_infty]
  rw [← hg₁0, ← hg₁i]
  let z : ℍ := g₁ • UpperHalfPlane.I
  have hz_eq : z = geodesicLine g t := by
    rw [show z = geodesicLine g₁ 0 by simp [z, geodesicLine_zero], geodesicLine_mul_dilation,
      add_zero]
  have hd : dist UpperHalfPlane.I z ≤ M := by rwa [hz_eq, dist_comm]
  obtain ⟨θ, hθ⟩ := exists_geodesicBetween_I_eq_rotation z
  let d : ℝ := dist UpperHalfPlane.I z
  let rot : PSL(2, ℝ) := (↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ))
  let k : PSL(2, ℝ) := rot * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))
  have hk_I : k • UpperHalfPlane.I = z := by
    rw [← geodesicLine_zero, show k = rot * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) from rfl,
      geodesicLine_mul_dilation, add_zero,
      show rot = geodesicBetween UpperHalfPlane.I z from hθ.symm,
      geodesicLine_geodesicBetween_dist]
  let r : PSL(2, ℝ) := k⁻¹ * g₁
  have hr_I : r • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [r]; rw [mul_smul, show g₁ • UpperHalfPlane.I = z from rfl, ← hk_I, inv_smul_smul]
  have hrot_I : rot • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [rot]; rw [UpperHalfPlane.pslMk_smul]; exact rotation_smul_I θ
  rw [show g₁ = rot * (((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * r) by simp [r, k, mul_assoc]]
  simp only [mul_smul]; rw [norm_cayleyBoundary_smul_sub_of_smul_I hrot_I]
  have hnorm_r : ‖(cayleyBoundary (r • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
      (cayleyBoundary (r • (∞ : OnePoint ℝ)) : ℂ)‖ = 2 := by
    rw [norm_cayleyBoundary_smul_sub_of_smul_I hr_I, cayleyBoundary_zero, cayleyBoundary_infty,
      Circle.coe_one]
    norm_num
  exact (by gcongr : 2 * Real.exp (-M) ≤ 2 * Real.exp (-d)).trans
    (norm_cayleyBoundary_dilation_pair_ge dist_nonneg
      (norm_cayleyBoundary_sub_eq_two_imp hnorm_r))

private lemma norm_circleExp_sub_le {a b : ℝ} (hab : a ≤ b) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ b - a := by
  refine le_of_sq_le_sq ?_ (sub_nonneg.mpr hab)
  have hnorm : ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ^ 2 =
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Circle.coe_exp, Circle.coe_exp,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
      zero_add, add_zero, sq]
  have hcos : Real.cos (b - a) = 1 - 2 * Real.sin ((b - a) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((b - a) / 2)
    rw [show 2 * ((b - a) / 2) = b - a by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((b - a) / 2)]
  have hsub : Real.cos (b - a) = Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
    rw [Real.cos_sub, mul_comm (Real.cos b), mul_comm (Real.sin b)]
  have hid : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      4 * Real.sin ((b - a) / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, hcos, hsub]
  have hsin_sq : Real.sin ((b - a) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin ((b - a) / 2))]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((b - a) / 2))])
      (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith)))
  linarith [hnorm, hid]

/-- **Local finiteness of boundary sides**: for any `w ∈ ℍ` and `R : ℝ`, only finitely many
boundary geodesics in `boundarySideSet Γ` intersect `Metric.closedBall w R`. -/
theorem finite_boundarySideSet_inter_closedBall {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (w : ℍ) (R : ℝ) :
    ({L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall w R).Nonempty}).Finite := by
  classical
  let S : Set (Set ℍ) := {L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall w R).Nonempty}
  let M : ℝ := max 0 (dist w UpperHalfPlane.I + R)
  let δ₀ : ℝ := 2 * Real.exp (-M)
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨t₀, hp₀, _⟩ := exists_circleExp_mem_limitSet_ne hΓ ∞
  have hdata : ∀ L ∈ S, ∃ p : ℝ × ℝ × OnePoint ℝ,
      p.2.2 ∈ (limitSet Γ)ᶜ ∧ t₀ ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ t₀ + 2 * Real.pi ∧
      p.2.1 - p.1 < 2 * Real.pi ∧ δ₀ ≤ p.2.1 - p.1 ∧
      cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ p.2.2 = Circle.exp '' Ioo p.1 p.2.1 ∧
      ∃ g : PSL(2, ℝ),
        frontier (connectedComponentIn (limitSet Γ)ᶜ p.2.2) =
          {g • ((0 : ℝ) : OnePoint ℝ), g • (∞ : OnePoint ℝ)} ∧
        L = Set.range (geodesicLine g) := by
    rintro L ⟨⟨ξ, g, hξ, hfr, rfl⟩, ⟨z, ⟨t, rfl⟩, hzw⟩⟩
    obtain ⟨a, b, ha, hab, hb, hba, hc, hfr', _, _, _⟩ :=
      frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ
    have hdist : dist (geodesicLine g t) UpperHalfPlane.I ≤ M :=
      ((dist_triangle _ w _).trans (add_le_add (by simpa [Metric.mem_closedBall] using hzw)
        (le_refl _))).trans ((add_comm _ _).le.trans (le_max_right 0 _))
    have hchord : δ₀ ≤ ‖(cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
        (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)‖ :=
      norm_cayleyBoundary_endpoints_ge_of_dist_le (le_max_left 0 _) hdist
    have hpair : ({cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)),
        cayleyBoundary (g • (∞ : OnePoint ℝ))} : Set Circle) =
        {Circle.exp a, Circle.exp b} := by
      simpa [Set.image_pair] using
        congrArg (fun T : Set (OnePoint ℝ) ↦ cayleyBoundary '' T) (hfr.symm.trans hfr')
    have hg0 : cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) ∈
        ({Circle.exp a, Circle.exp b} : Set Circle) := hpair ▸ Set.mem_insert _ _
    have hgi : cayleyBoundary (g • (∞ : OnePoint ℝ)) ∈
        ({Circle.exp a, Circle.exp b} : Set Circle) := hpair ▸ Set.mem_insert_of_mem _ rfl
    have hne : cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) ≠
        cayleyBoundary (g • (∞ : OnePoint ℝ)) := fun heq ↦
      OnePoint.coe_ne_infty 0 (MulAction.injective g (cayleyBoundary.injective heq))
    have hchord' : δ₀ ≤ ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ := by
      rcases hg0 with h0 | h0 <;> rcases hgi with hi | hi <;>
        first | exact absurd (h0.trans hi.symm) hne | rwa [← h0, ← hi] |
          (rw [norm_sub_rev]; rwa [← h0, ← hi])
    exact ⟨⟨a, b, ξ⟩, hξ, ha, hab, hb, hba, hchord'.trans (norm_circleExp_sub_le hab.le),
      hc, g, hfr, rfl⟩
  let idx : Set ℍ → ℤ := fun L ↦
    if hL : L ∈ S then Int.floor ((hdata L hL).choose.1 / δ₀) else 0
  have hidx : ∀ L (hL : L ∈ S), idx L = Int.floor ((hdata L hL).choose.1 / δ₀) := fun L hL ↦ by
    dsimp only [idx]; rw [dite_eq_left_of_eq_true (eq_true hL)]
  refine Set.Finite.of_finite_image (f := idx)
    ((Set.finite_Icc (Int.floor (t₀ / δ₀)) (Int.floor ((t₀ + 2 * Real.pi) / δ₀))).subset ?_) ?_
  · rintro _ ⟨L, hLS, rfl⟩
    rw [hidx L hLS, Set.mem_Icc]
    have hp := (hdata L hLS).choose_spec
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hp.2.1 hδ₀.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hp.2.2.1.le.trans hp.2.2.2.1) hδ₀.le)⟩
  · intro L₁ hL₁ L₂ hL₂ heq
    rw [hidx L₁ hL₁, hidx L₂ hL₂] at heq
    by_contra hne
    obtain ⟨_, _, hab₁, _, _, hlen₁, hc₁, g₁, hfg₁, hg₁_eq⟩ := (hdata L₁ hL₁).choose_spec
    obtain ⟨_, _, hab₂, _, _, hlen₂, hc₂, g₂, hfg₂, hg₂_eq⟩ := (hdata L₂ hL₂).choose_spec
    set a₁ := (hdata L₁ hL₁).choose.1; set b₁ := (hdata L₁ hL₁).choose.2.1
    set ξ₁ := (hdata L₁ hL₁).choose.2.2
    set a₂ := (hdata L₂ hL₂).choose.1; set b₂ := (hdata L₂ hL₂).choose.2.1
    set ξ₂ := (hdata L₂ hL₂).choose.2.2
    have hdisj : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂) := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      have ht1 : Circle.exp t ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₁ := by
        rw [hc₁]; exact ⟨t, ht₁, rfl⟩
      have ht2 : Circle.exp t ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₂ := by
        rw [hc₂]; exact ⟨t, ht₂, rfl⟩
      obtain ⟨w₁, hw₁', h1⟩ := ht1; obtain ⟨w₂, hw₂', h2⟩ := ht2
      have hc_eq := (connectedComponentIn_eq hw₁').trans
        (connectedComponentIn_eq ((cayleyBoundary.injective (h1.trans h2.symm)) ▸ hw₂')).symm
      exact hne (hg₁_eq.trans ((range_geodesicLine_eq_of_endpoints_eq
        (hfg₁.symm.trans ((congrArg frontier hc_eq).trans hfg₂))).trans hg₂_eq.symm))
    have hfl1 : (Int.floor (a₁ / δ₀) : ℝ) ≤ a₁ / δ₀ ∧ a₁ / δ₀ < Int.floor (a₁ / δ₀) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hfl2 : (Int.floor (a₂ / δ₀) : ℝ) ≤ a₂ / δ₀ ∧ a₂ / δ₀ < Int.floor (a₂ / δ₀) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    rw [heq] at hfl1
    rcases disjoint_Ioo_imp_le hdisj hab₁ hab₂ with h12 | h21
    · have hge1 : 1 ≤ (a₂ - a₁) / δ₀ := (one_le_div hδ₀).mpr (hlen₁.trans (by linarith))
      linarith [show (a₂ - a₁) / δ₀ = a₂ / δ₀ - a₁ / δ₀ by ring]
    · have hge1 : 1 ≤ (a₁ - a₂) / δ₀ := (one_le_div hδ₀).mpr (hlen₂.trans (by linarith))
      linarith [show (a₁ - a₂) / δ₀ = a₁ / δ₀ - a₂ / δ₀ by ring]

/-- Any two distinct boundary geodesics of a non-elementary subgroup are ultraparallel. -/
theorem areUltraparallel_of_mem_boundarySideSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) ∈ boundarySideSet Γ)
    (h₂ : Set.range (geodesicLine g₂) ∈ boundarySideSet Γ)
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    AreUltraparallel g₁ g₂ := by
  obtain ⟨ξ₁, k₁, hξ₁, hf₁, hr₁⟩ := h₁
  obtain ⟨ξ₂, k₂, hξ₂, hf₂, hr₂⟩ := h₂
  have hep₁ := endpoints_of_range_geodesicLine_eq hr₁
  have hep₂ := endpoints_of_range_geodesicLine_eq hr₂
  have hc_ne : connectedComponentIn (limitSet Γ)ᶜ ξ₁ ≠
      connectedComponentIn (limitSet Γ)ᶜ ξ₂ := fun heq ↦ hne
    (range_geodesicLine_eq_of_endpoints_eq
      (hep₁.trans (hf₁.symm.trans ((congrArg frontier heq).trans (hf₂.trans hep₂.symm)))))
  have hdisj_fr := disjoint_frontier_connectedComponentIn hΓ hξ₁ hξ₂ hc_ne
  have hdisj_ep : Disjoint ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • (∞ : OnePoint ℝ)} : Set _)
      {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • (∞ : OnePoint ℝ)} := by
    rwa [hf₁, ← hep₁, hf₂, ← hep₂] at hdisj_fr
  rw [areUltraparallel_iff_disjoint]
  refine ⟨?_, hdisj_ep⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hinter
  have hlink := (TopologicalSpace.geodesicLine_inter_nonempty_iff_endpointsLink hne).mp hinter
  let φ : Metric.sphere (0 : ℂ) 1 ≃ₜ Circle := TopologicalSpace.sphereZeroOneHomeoCircle
  have hφ_apply : ∀ ξ : OnePoint ℝ,
      φ (TopologicalSpace.onePointCayleyEquiv ξ) = cayleyBoundary ξ := fun ξ ↦ Subtype.ext (by
    rw [TopologicalSpace.coe_sphereZeroOneHomeoCircle, coe_cayleyBoundary_eq_onePointCayleyEquiv])
  have hφ_symm : ∀ ξ : OnePoint ℝ,
      φ.symm (cayleyBoundary ξ) = TopologicalSpace.onePointCayleyEquiv ξ := fun ξ ↦ by
    rw [← hφ_apply ξ, φ.symm_apply_apply]
  obtain ⟨t₀, hp₀, _⟩ := exists_circleExp_mem_limitSet_ne hΓ ∞
  obtain ⟨a₁, b₁, _, hab₁, _, _, hc₁, hfc₁, _, _, _⟩ :=
    frontier_connectedComponentIn_compl_limitSet_rel hΓ hp₀ hξ₁
  have hp_set : ({cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ)),
      cayleyBoundary (g₁ • (∞ : OnePoint ℝ))} : Set Circle) =
      {Circle.exp a₁, Circle.exp b₁} := by
    simpa [Set.image_pair] using
      congrArg (fun T ↦ cayleyBoundary '' T) (hep₁.trans (hf₁.symm.trans hfc₁))
  let A : Set Circle := Circle.exp '' Ioo b₁ (a₁ + 2 * Real.pi)
  have hA_eq : A = (Circle.exp '' Icc a₁ b₁)ᶜ := (TauCeti.compl_circleExp_image_Icc a₁ b₁).symm
  have hA_sub : A ⊆ ({cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ)),
      cayleyBoundary (g₁ • (∞ : OnePoint ℝ))} : Set Circle)ᶜ := by
    rw [hp_set, hA_eq]
    refine Set.compl_subset_compl.mpr fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact ⟨a₁, ⟨le_rfl, hab₁.le⟩, rfl⟩
    · exact ⟨b₁, ⟨hab₁.le, le_rfl⟩, rfl⟩
  have hC₂_sub_A : cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₂ ⊆ A := by
    rintro _ ⟨w, hw₂, rfl⟩
    rw [hA_eq]; rintro ⟨t, ht, hteq⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · exact connectedComponentIn_subset _ _ hw₂
        (by rwa [← cayleyBoundary.symm_apply_apply w, ← hteq])
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · exact connectedComponentIn_subset _ _ hw₂
          (by rwa [← cayleyBoundary.symm_apply_apply w, ← hteq])
      · have htc₁ : Circle.exp t ∈ cayleyBoundary '' connectedComponentIn (limitSet Γ)ᶜ ξ₁ := by
          rw [hc₁]; exact ⟨t, ⟨hlt1, hlt2⟩, rfl⟩
        obtain ⟨v, hv₁, hvw⟩ := htc₁
        exact hc_ne ((connectedComponentIn_eq hv₁).trans
          (connectedComponentIn_eq ((cayleyBoundary.injective (hvw.trans hteq)) ▸ hw₂)).symm)
  have hcl_A : closure A ⊆ Circle.exp '' Icc b₁ (a₁ + 2 * Real.pi) := closure_minimal
    (Set.image_mono Ioo_subset_Icc_self) (TauCeti.isClosed_circleExp_image_Icc _ _)
  have hmem_A : ∀ {p : OnePoint ℝ}, p ∈ ({g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • (∞ : OnePoint ℝ)} :
      Set (OnePoint ℝ)) → cayleyBoundary p ∈ A := by
    intro p hp
    have hp_cl := hcl_A (closure_mono hC₂_sub_A (by
      rw [← cayleyBoundary.image_closure]
      exact ⟨p, frontier_subset_closure (hf₂ ▸ hep₂ ▸ hp), rfl⟩))
    obtain ⟨t, ht, hteq⟩ := hp_cl
    have hp_not : cayleyBoundary p ∉ ({Circle.exp a₁, Circle.exp b₁} : Set Circle) := by
      rw [← hp_set]; rintro (h | h)
      · exact Set.disjoint_left.mp hdisj_ep (Set.mem_insert _ _)
          (by rwa [cayleyBoundary.injective h] at hp)
      · exact Set.disjoint_left.mp hdisj_ep (Set.mem_insert_of_mem _ rfl)
          (by rwa [cayleyBoundary.injective h] at hp)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hteq⟩
    · rintro rfl; exact hp_not (Or.inr hteq.symm)
    · rintro rfl; exact hp_not (Or.inl (by simpa [Circle.exp_add_two_pi] using hteq.symm))
  have hA'_sub : φ.symm '' A ⊆
      ({TopologicalSpace.onePointCayleyEquiv (g₁ • ((0 : ℝ) : OnePoint ℝ)),
        TopologicalSpace.onePointCayleyEquiv (g₁ • (∞ : OnePoint ℝ))} :
        Set (Metric.sphere (0 : ℂ) 1))ᶜ := by
    rintro _ ⟨x, hxA, rfl⟩ hmem
    apply hA_sub hxA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h <;> [left; right] <;> rw [← hφ_apply, ← h, φ.apply_symm_apply]
  have hpre : IsPreconnected (φ.symm '' A) :=
    (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).image φ.symm
      φ.symm.continuous.continuousOn
  exact hlink.2.2.2.2.2 (hpre.subset_connectedComponentIn
    ⟨_, hmem_A (Set.mem_insert _ _), hφ_symm _⟩ hA'_sub
    ⟨_, hmem_A (Set.mem_insert_of_mem _ rfl), hφ_symm _⟩)

/-! ### 4. Minimal Perpendicular Feet and Mess's Rigidity Theorem -/

/-- The set of **minimal perpendicular feet** `minimalPerpFeetSet Γ ⊆ ℍ`: points `p ∈ L₁` serving
as an orthogonal foot of the common perpendicular between a pair of distinct ultraparallel
boundary geodesics `L₁ ≠ L₂ ∈ boundarySideSet Γ` whose common perpendicular distance realizes the
global infimum over all distinct pairs of boundary geodesics. -/
def minimalPerpFeetSet (Γ : Subgroup PSL(2, ℝ)) : Set ℍ :=
  {p : ℍ | ∃ (g₁ g₂ : PSL(2, ℝ)) (hu : AreUltraparallel g₁ g₂),
    Set.range (geodesicLine g₁) ∈ boundarySideSet Γ ∧
    Set.range (geodesicLine g₂) ∈ boundarySideSet Γ ∧
    Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ∧
    p = orthoInter (areOrthogonal_left_commonPerpendicular hu) ∧
    ∀ (g₁' g₂' : PSL(2, ℝ)) (hu' : AreUltraparallel g₁' g₂'),
      Set.range (geodesicLine g₁') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₂') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₁') ≠ Set.range (geodesicLine g₂') →
      dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ≤
      dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm)}

/-- Definitional unfolding of `Fuchsian.minimalPerpFeetSet`. -/
theorem minimalPerpFeetSet_def (Γ : Subgroup PSL(2, ℝ)) :
    minimalPerpFeetSet Γ =
      {p : ℍ | ∃ (g₁ g₂ : PSL(2, ℝ)) (hu : AreUltraparallel g₁ g₂),
        Set.range (geodesicLine g₁) ∈ boundarySideSet Γ ∧
        Set.range (geodesicLine g₂) ∈ boundarySideSet Γ ∧
        Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ∧
        p = orthoInter (areOrthogonal_left_commonPerpendicular hu) ∧
        ∀ (g₁' g₂' : PSL(2, ℝ)) (hu' : AreUltraparallel g₁' g₂'),
          Set.range (geodesicLine g₁') ∈ boundarySideSet Γ →
          Set.range (geodesicLine g₂') ∈ boundarySideSet Γ →
          Set.range (geodesicLine g₁') ≠ Set.range (geodesicLine g₂') →
          dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
            (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ≤
          dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
            (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm)} := by
  rfl

/-- Membership characterization for `Fuchsian.minimalPerpFeetSet`. -/
@[simp, grind =]
theorem mem_minimalPerpFeetSet_iff {Γ : Subgroup PSL(2, ℝ)} {p : ℍ} :
    p ∈ minimalPerpFeetSet Γ ↔
      ∃ (g₁ g₂ : PSL(2, ℝ)) (hu : AreUltraparallel g₁ g₂),
        Set.range (geodesicLine g₁) ∈ boundarySideSet Γ ∧
        Set.range (geodesicLine g₂) ∈ boundarySideSet Γ ∧
        Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) ∧
        p = orthoInter (areOrthogonal_left_commonPerpendicular hu) ∧
        ∀ (g₁' g₂' : PSL(2, ℝ)) (hu' : AreUltraparallel g₁' g₂'),
          Set.range (geodesicLine g₁') ∈ boundarySideSet Γ →
          Set.range (geodesicLine g₂') ∈ boundarySideSet Γ →
          Set.range (geodesicLine g₁') ≠ Set.range (geodesicLine g₂') →
          dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
            (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ≤
          dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
            (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm) :=
  Iff.rfl

private lemma orthoInter_pair_eq_of_range_eq {g₁ g₁' g₂ g₂' : PSL(2, ℝ)}
    (h₁ : Set.range (geodesicLine g₁) = Set.range (geodesicLine g₁'))
    (h₂ : Set.range (geodesicLine g₂) = Set.range (geodesicLine g₂'))
    (hu : AreUltraparallel g₁ g₂) (hu' : AreUltraparallel g₁' g₂') :
    orthoInter (areOrthogonal_left_commonPerpendicular hu) =
        orthoInter (areOrthogonal_left_commonPerpendicular hu') ∧
      orthoInter (areOrthogonal_commonPerpendicular_right hu).symm =
        orthoInter (areOrthogonal_commonPerpendicular_right hu').symm := by
  have ha₁ : AreOrthogonal g₁' (commonPerpendicular hu) :=
    (areOrthogonal_of_range_eq h₁ rfl).mp (areOrthogonal_left_commonPerpendicular hu)
  have ha₂ : AreOrthogonal (commonPerpendicular hu) g₂' :=
    (areOrthogonal_of_range_eq rfl h₂).mp (areOrthogonal_commonPerpendicular_right hu)
  have hcp := range_eq_commonPerpendicular_of_areOrthogonal hu' ha₁ ha₂
  exact ⟨orthoInter_eq_of_range_eq h₁ hcp _ _, orthoInter_eq_of_range_eq h₂ hcp _ _⟩

private lemma orthoInter_pair_mul_left (a : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)}
    (hu : AreUltraparallel g₁ g₂) :
    orthoInter (areOrthogonal_left_commonPerpendicular
          ((areUltraparallel_mul_left a g₁ g₂).mpr hu)) =
        a • orthoInter (areOrthogonal_left_commonPerpendicular hu) ∧
      orthoInter (areOrthogonal_commonPerpendicular_right
          ((areUltraparallel_mul_left a g₁ g₂).mpr hu)).symm =
        a • orthoInter (areOrthogonal_commonPerpendicular_right hu).symm := by
  have hcp := range_commonPerpendicular_mul_left a hu
  exact ⟨(orthoInter_eq_of_range_eq rfl hcp _
      ((areOrthogonal_mul_left a g₁ (commonPerpendicular hu)).mpr
        (areOrthogonal_left_commonPerpendicular hu))).trans (orthoInter_mul_left a _),
    (orthoInter_eq_of_range_eq rfl hcp _
      ((areOrthogonal_mul_left a g₂ (commonPerpendicular hu)).mpr
        (areOrthogonal_commonPerpendicular_right hu).symm)).trans (orthoInter_mul_left a _)⟩

private lemma smul_mem_minimalPerpFeetSet_of_mem_autAxes {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {h : PSL(2, ℝ)} (hh : h ∈ autAxes Γ) {p : ℍ}
    (hp : p ∈ minimalPerpFeetSet Γ) : h • p ∈ minimalPerpFeetSet Γ := by
  obtain ⟨g₁, g₂, hu, hL₁, hL₂, hne, rfl, hmin⟩ := mem_minimalPerpFeetSet_iff.mp hp
  have hu_h := (areUltraparallel_mul_left h g₁ g₂).mpr hu
  have hfeet := orthoInter_pair_mul_left h hu
  refine mem_minimalPerpFeetSet_iff.mpr ⟨h * g₁, h * g₂, hu_h, ?_, ?_, ?_, hfeet.1.symm, ?_⟩
  · rw [← smul_range_geodesicLine]; exact smul_mem_boundarySideSet_of_mem_autAxes hΓ hh hL₁
  · rw [← smul_range_geodesicLine]; exact smul_mem_boundarySideSet_of_mem_autAxes hΓ hh hL₂
  · rw [← smul_range_geodesicLine, ← smul_range_geodesicLine]
    exact fun heq ↦ hne (MulAction.injective (β := Set ℍ) h heq)
  · intro g₁' g₂' hu' hL₁' hL₂' hne'
    rw [hfeet.1, hfeet.2, dist_smul]
    exact hmin g₁' g₂' hu' hL₁' hL₂' hne'

private lemma subset_convexHullLimitSet_minimalPerpFeetSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) : minimalPerpFeetSet Γ ⊆ convexHullLimitSet Γ := by
  rintro p hp
  obtain ⟨g₁, _, hu, hL₁, _, _, rfl, _⟩ := mem_minimalPerpFeetSet_iff.mp hp
  exact subset_convexHullLimitSet_of_mem_boundarySideSet hΓ hL₁
    (orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu))

private lemma discreteTopology_minimalPerpFeetSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) : DiscreteTopology (minimalPerpFeetSet Γ) := by
  classical
  refine discreteTopology_iff_isOpen_singleton.mpr fun ⟨p₀, hp₀⟩ ↦ ?_
  obtain ⟨g₁₀, g₂₀, hu₀, hL₁₀, hL₂₀, hne₀, _, hmin₀⟩ := mem_minimalPerpFeetSet_iff.mp hp₀
  let dmin : ℝ := dist (orthoInter (areOrthogonal_left_commonPerpendicular hu₀))
    (orthoInter (areOrthogonal_commonPerpendicular_right hu₀).symm)
  let B : Set ℍ := Metric.closedBall p₀ 1 ∩ minimalPerpFeetSet Γ
  let 𝒮₁ : Set (Set ℍ) := {L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall p₀ 1).Nonempty}
  let 𝒮₂ : Set (Set ℍ) :=
    {L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall p₀ (1 + dmin)).Nonempty}
  have hB_fin : B.Finite := by
    have hrep : ∀ p ∈ B, ∃ P : Set ℍ × Set ℍ, P ∈ 𝒮₁ ×ˢ 𝒮₂ ∧
        ∃ (g₁ g₂ : PSL(2, ℝ)) (hu : AreUltraparallel g₁ g₂),
          Set.range (geodesicLine g₁) = P.1 ∧ Set.range (geodesicLine g₂) = P.2 ∧
          p = orthoInter (areOrthogonal_left_commonPerpendicular hu) := by
      rintro p ⟨hp_ball, hp_mem⟩
      obtain ⟨g₁, g₂, hu, hL₁, hL₂, hne, rfl, hmin⟩ := mem_minimalPerpFeetSet_iff.mp hp_mem
      have hd_eq : dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
          (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) = dmin :=
        le_antisymm (hmin g₁₀ g₂₀ hu₀ hL₁₀ hL₂₀ hne₀) (hmin₀ g₁ g₂ hu hL₁ hL₂ hne)
      have hq_ball : orthoInter (areOrthogonal_commonPerpendicular_right hu).symm ∈
          Metric.closedBall p₀ (1 + dmin) := by
        rw [Metric.mem_closedBall] at hp_ball ⊢
        have htri := dist_triangle
          (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm)
          (orthoInter (areOrthogonal_left_commonPerpendicular hu)) p₀
        rw [dist_comm _ (orthoInter (areOrthogonal_left_commonPerpendicular hu)), hd_eq] at htri
        linarith
      exact ⟨(Set.range (geodesicLine g₁), Set.range (geodesicLine g₂)),
        ⟨⟨hL₁, ⟨_, orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu), hp_ball⟩⟩,
         ⟨hL₂, ⟨_, orthoInter_mem_left (areOrthogonal_commonPerpendicular_right hu).symm,
           hq_ball⟩⟩⟩,
        g₁, g₂, hu, rfl, rfl, rfl⟩
    let toPair : ℍ → Set ℍ × Set ℍ := fun p ↦ if hp : p ∈ B then (hrep p hp).choose else (∅, ∅)
    refine Set.Finite.of_finite_image (f := toPair)
      ((finite_boundarySideSet_inter_closedBall hΓ p₀ 1).prod
        (finite_boundarySideSet_inter_closedBall hΓ p₀ (1 + dmin)) |>.subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩; simp only [toPair]; split_ifs; exact (hrep p hp).choose_spec.1
    · intro p hp q hq heq
      simp only [toPair] at heq; split_ifs at heq
      obtain ⟨_, g₁, g₂, hu, h1, h2, rfl⟩ := (hrep p hp).choose_spec
      obtain ⟨_, g₁', g₂', hu', h1', h2', rfl⟩ := (hrep q hq).choose_spec
      exact (orthoInter_pair_eq_of_range_eq (h1.trans ((congrArg Prod.fst heq).trans h1'.symm))
        (h2.trans ((congrArg Prod.snd heq).trans h2'.symm)) hu hu').1
  let U : Set ℍ := Metric.ball p₀ 1 \ (B \ {p₀})
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff (hB_fin.subset Set.sdiff_subset).isClosed
  have hU_pre : (Subtype.val ⁻¹' U : Set (minimalPerpFeetSet Γ)) = {⟨p₀, hp₀⟩} := by
    ext ⟨p, hp⟩
    simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, Set.mem_singleton_iff,
      Subtype.ext_iff, U, B]
    refine ⟨fun ⟨hp_ball, hnot⟩ ↦ by_contra fun hne ↦
        hnot ⟨⟨Metric.mem_closedBall.mpr hp_ball.le, hp⟩, hne⟩,
      fun h ↦ h ▸ ⟨by rw [dist_self]; exact zero_lt_one, fun h' ↦ h'.2 rfl⟩⟩
  exact hU_pre ▸ isOpen_induced_iff.mpr ⟨U, hU_open, rfl⟩

private lemma exists_two_mem_minimalPerpFeetSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (hcc : IsConvexCocompact Γ) (h2 : IsSecondKind Γ) :
    ∃ p₁ p₂ : ℍ, p₁ ∈ minimalPerpFeetSet Γ ∧ p₂ ∈ minimalPerpFeetSet Γ ∧ p₁ ≠ p₂ := by
  classical
  have hinf := infinite_boundarySideSet_of_isSecondKind hΓ h2
  obtain ⟨L₀₁, hL₀₁⟩ := hinf.nonempty
  obtain ⟨L₀₂, hL₀₂, hL₀₂_ne⟩ := (hinf.sdiff (Set.finite_singleton L₀₁)).nonempty
  obtain ⟨_, g₀₁, _, _, hg₀₁⟩ := mem_boundarySideSet_iff.mp hL₀₁
  obtain ⟨_, g₀₂, _, _, hg₀₂⟩ := mem_boundarySideSet_iff.mp hL₀₂
  have hne₀ : Set.range (geodesicLine g₀₁) ≠ Set.range (geodesicLine g₀₂) := by
    rw [← hg₀₁, ← hg₀₂]; exact fun h ↦ hL₀₂_ne (Set.mem_singleton_iff.mpr h.symm)
  have hu₀ : AreUltraparallel g₀₁ g₀₂ :=
    areUltraparallel_of_mem_boundarySideSet hΓ (hg₀₁ ▸ hL₀₁) (hg₀₂ ▸ hL₀₂) hne₀
  let M₀ : ℝ := dist (orthoInter (areOrthogonal_left_commonPerpendicular hu₀))
    (orthoInter (areOrthogonal_commonPerpendicular_right hu₀).symm)
  obtain ⟨K, hK_comp, hK_cov⟩ := hcc.exists_compact_cover_convexHullLimitSet
  obtain ⟨R₀, _, hK_ball⟩ := hK_comp.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  let 𝒮₁ : Set (Set ℍ) :=
    {L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall UpperHalfPlane.I R₀).Nonempty}
  let 𝒮₂ : Set (Set ℍ) :=
    {L ∈ boundarySideSet Γ | (L ∩ Metric.closedBall UpperHalfPlane.I (R₀ + M₀)).Nonempty}
  let Pairs : Set (Set ℍ × Set ℍ) := {P | P.1 ∈ 𝒮₁ ∧ P.2 ∈ 𝒮₂ ∧ P.1 ≠ P.2}
  have hPairs_fin : Pairs.Finite :=
    ((finite_boundarySideSet_inter_closedBall hΓ UpperHalfPlane.I R₀).prod
      (finite_boundarySideSet_inter_closedBall hΓ UpperHalfPlane.I (R₀ + M₀))).subset
      fun _ hP ↦ ⟨hP.1, hP.2.1⟩
  let sideDist : Set ℍ × Set ℍ → ℝ := fun P ↦
    if h : ∃ (g₁ g₂ : PSL(2, ℝ)), AreUltraparallel g₁ g₂ ∧
        Set.range (geodesicLine g₁) = P.1 ∧ Set.range (geodesicLine g₂) = P.2 then
      dist (orthoInter (areOrthogonal_left_commonPerpendicular h.choose_spec.choose_spec.1))
        (orthoInter (areOrthogonal_commonPerpendicular_right h.choose_spec.choose_spec.1).symm)
    else 0
  have hsideDist : ∀ {P : Set ℍ × Set ℍ} {g₁ g₂ : PSL(2, ℝ)} (hu : AreUltraparallel g₁ g₂),
      Set.range (geodesicLine g₁) = P.1 → Set.range (geodesicLine g₂) = P.2 →
      sideDist P = dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) := by
    intro P g₁ g₂ hu h₁ h₂
    have hex : ∃ (a b : PSL(2, ℝ)), AreUltraparallel a b ∧
        Set.range (geodesicLine a) = P.1 ∧ Set.range (geodesicLine b) = P.2 :=
      ⟨g₁, g₂, hu, h₁, h₂⟩
    dsimp only [sideDist]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hua, ha₁, ha₂⟩ := hex.choose_spec.choose_spec
    have hfeet := orthoInter_pair_eq_of_range_eq (ha₁.trans h₁.symm) (ha₂.trans h₂.symm) hua hu
    rw [hfeet.1, hfeet.2]
  have hnorm : ∀ {g₁' g₂' : PSL(2, ℝ)} (hu' : AreUltraparallel g₁' g₂'),
      Set.range (geodesicLine g₁') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₂') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₁') ≠ Set.range (geodesicLine g₂') →
      dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm) ≤ M₀ →
      ∃ γ : Γ, ((γ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₁'),
        (γ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₂')) ∈ Pairs := by
    intro g₁' g₂' hu' hL₁' hL₂' hne' hd'
    have hp₁'_hull := subset_convexHullLimitSet_of_mem_boundarySideSet hΓ hL₁'
      (orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu'))
    obtain ⟨γ, k, hkK, hkeq⟩ := Set.mem_iUnion.mp (hK_cov hp₁'_hull)
    change (γ : PSL(2, ℝ)) • k = orthoInter (areOrthogonal_left_commonPerpendicular hu') at hkeq
    have hγ_inv : (γ : PSL(2, ℝ))⁻¹ ∈ autAxes Γ := le_autAxes Γ (Γ.inv_mem γ.property)
    have h1_ball : (γ : PSL(2, ℝ))⁻¹ • orthoInter (areOrthogonal_left_commonPerpendicular hu') ∈
        Metric.closedBall UpperHalfPlane.I R₀ := by
      rw [← hkeq, inv_smul_smul]; exact hK_ball hkK
    have h2_ball : (γ : PSL(2, ℝ))⁻¹ •
          orthoInter (areOrthogonal_commonPerpendicular_right hu').symm ∈
        Metric.closedBall UpperHalfPlane.I (R₀ + M₀) := by
      rw [Metric.mem_closedBall] at h1_ball ⊢
      have htri := dist_triangle ((γ : PSL(2, ℝ))⁻¹ •
          orthoInter (areOrthogonal_commonPerpendicular_right hu').symm)
        ((γ : PSL(2, ℝ))⁻¹ • orthoInter (areOrthogonal_left_commonPerpendicular hu'))
        UpperHalfPlane.I
      rw [dist_smul, dist_comm (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm)]
        at htri
      linarith
    refine ⟨γ, ⟨smul_mem_boundarySideSet_of_mem_autAxes hΓ hγ_inv hL₁',
      ⟨_, Set.smul_mem_smul_set
        (orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu')), h1_ball⟩⟩,
      ⟨smul_mem_boundarySideSet_of_mem_autAxes hΓ hγ_inv hL₂',
      ⟨_, Set.smul_mem_smul_set
        (orthoInter_mem_left (areOrthogonal_commonPerpendicular_right hu').symm), h2_ball⟩⟩,
      fun heq ↦ hne' (MulAction.injective (β := Set ℍ) (γ : PSL(2, ℝ))⁻¹ heq)⟩
  obtain ⟨γ₀, hγ₀⟩ := hnorm hu₀ (hg₀₁ ▸ hL₀₁) (hg₀₂ ▸ hL₀₂) hne₀ le_rfl
  obtain ⟨⟨L₁, L₂⟩, hP_mem, hP_min⟩ := Finset.exists_min_image hPairs_fin.toFinset sideDist
    ⟨_, hPairs_fin.mem_toFinset.mpr hγ₀⟩
  rw [hPairs_fin.mem_toFinset] at hP_mem
  obtain ⟨_, g₁, _, _, hg₁⟩ := mem_boundarySideSet_iff.mp hP_mem.1.1
  obtain ⟨_, g₂, _, _, hg₂⟩ := mem_boundarySideSet_iff.mp hP_mem.2.1.1
  have hL_ne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂) := by
    rw [← hg₁, ← hg₂]; exact hP_mem.2.2
  have hu : AreUltraparallel g₁ g₂ :=
    areUltraparallel_of_mem_boundarySideSet hΓ (hg₁ ▸ hP_mem.1.1) (hg₂ ▸ hP_mem.2.1.1) hL_ne
  have hM₀_le : sideDist (L₁, L₂) ≤ M₀ := by
    have hle := hP_min _ (hPairs_fin.mem_toFinset.mpr hγ₀)
    have hhu₀_tr := (areUltraparallel_mul_left (γ₀ : PSL(2, ℝ))⁻¹ g₀₁ g₀₂).mpr hu₀
    have hfeet₀ := orthoInter_pair_mul_left (γ₀ : PSL(2, ℝ))⁻¹ hu₀
    have hside_eq := hsideDist (P := ((γ₀ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₀₁),
        (γ₀ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₀₂)))
      hhu₀_tr (smul_range_geodesicLine _ _).symm (smul_range_geodesicLine _ _).symm
    rwa [hside_eq, hfeet₀.1, hfeet₀.2, dist_smul] at hle
  have hglobal : ∀ (g₁' g₂' : PSL(2, ℝ)) (hu' : AreUltraparallel g₁' g₂'),
      Set.range (geodesicLine g₁') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₂') ∈ boundarySideSet Γ →
      Set.range (geodesicLine g₁') ≠ Set.range (geodesicLine g₂') →
      dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ≤
      dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm) := by
    intro g₁' g₂' hu' hL₁' hL₂' hne'
    rw [← hsideDist hu hg₁.symm hg₂.symm]
    by_cases hd' : dist (orthoInter (areOrthogonal_left_commonPerpendicular hu'))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu').symm) ≤ M₀
    · obtain ⟨γ, hγP⟩ := hnorm hu' hL₁' hL₂' hne' hd'
      have hle := hP_min _ (hPairs_fin.mem_toFinset.mpr hγP)
      have hhu_tr := (areUltraparallel_mul_left (γ : PSL(2, ℝ))⁻¹ g₁' g₂').mpr hu'
      have hfeet := orthoInter_pair_mul_left (γ : PSL(2, ℝ))⁻¹ hu'
      have hside_eq := hsideDist (P := ((γ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₁'),
          (γ : PSL(2, ℝ))⁻¹ • Set.range (geodesicLine g₂')))
        hhu_tr (smul_range_geodesicLine _ _).symm (smul_range_geodesicLine _ _).symm
      rwa [hside_eq, hfeet.1, hfeet.2, dist_smul] at hle
    · exact hM₀_le.trans (le_of_not_ge hd')
  let p₁ : ℍ := orthoInter (areOrthogonal_left_commonPerpendicular hu)
  let p₂ : ℍ := orthoInter (areOrthogonal_commonPerpendicular_right hu).symm
  have hp₁ : p₁ ∈ minimalPerpFeetSet Γ :=
    mem_minimalPerpFeetSet_iff.mpr ⟨g₁, g₂, hu, hg₁ ▸ hP_mem.1.1, hg₂ ▸ hP_mem.2.1.1,
      hL_ne, rfl, hglobal⟩
  have hsymm1 : orthoInter (areOrthogonal_left_commonPerpendicular hu.symm) = p₂ :=
    orthoInter_eq_of_range_eq rfl (range_commonPerpendicular_comm hu) _ _
  have hsymm2 : orthoInter (areOrthogonal_commonPerpendicular_right hu.symm).symm = p₁ :=
    orthoInter_eq_of_range_eq rfl (range_commonPerpendicular_comm hu) _ _
  have hp₂ : p₂ ∈ minimalPerpFeetSet Γ := by
    refine mem_minimalPerpFeetSet_iff.mpr ⟨g₂, g₁, hu.symm, hg₂ ▸ hP_mem.2.1.1,
      hg₁ ▸ hP_mem.1.1, hL_ne.symm, hsymm1.symm, ?_⟩
    rw [hsymm1, hsymm2, dist_comm]; exact hglobal
  have hp_ne : p₁ ≠ p₂ := fun heq ↦
    Set.disjoint_left.mp ((areUltraparallel_iff_disjoint g₁ g₂).mp hu).1
      (orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu))
      (by dsimp only [p₁, p₂] at heq; rw [heq]
          exact orthoInter_mem_left (areOrthogonal_commonPerpendicular_right hu).symm)
  exact ⟨p₁, p₂, hp₁, hp₂, hp_ne⟩

/-- **Mess's Rigidity Theorem (automorphism discreteness and finite index)**: for any
non-elementary, convex-cocompact Fuchsian group `Γ ≤ PSL(2, ℝ)` of the second kind, `autAxes Γ`
is discrete in `PSL(2, ℝ)`, contains `Γ` with finite index, and is commensurable with `Γ`. -/
theorem mess_autAxes_discrete_and_finiteIndex {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    (hcc : IsConvexCocompact Γ) (h2 : IsSecondKind Γ) :
    DiscreteTopology (autAxes Γ) ∧ (Γ.subgroupOf (autAxes Γ)).FiniteIndex ∧
      Subgroup.Commensurable Γ (autAxes Γ) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := exists_two_mem_minimalPerpFeetSet hΓ hcc h2
  exact autAxes_discrete_and_finiteIndex_of_invariant_subset hΓ hcc
    (subset_convexHullLimitSet_minimalPerpFeetSet hΓ)
    (discreteTopology_minimalPerpFeetSet hΓ)
    (fun _ hh _ ⟨q, hq, hqe⟩ ↦ hqe ▸ smul_mem_minimalPerpFeetSet_of_mem_autAxes hΓ hh hq)
    hp₁ hp₂ hne

/-- **Mess's Rigidity Theorem (isoaxial commensurability)**: any two isoaxial, non-elementary,
convex-cocompact Fuchsian groups of the second kind are commensurable in `PSL(2, ℝ)`. -/
theorem mess_commensurable_of_isIsoaxial_of_isSecondKind {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (hΓ₁ : IsNonElementary Γ₁) (hcc₁ : IsConvexCocompact Γ₁) (h2₁ : IsSecondKind Γ₁)
    (hΓ₂ : IsNonElementary Γ₂) (hcc₂ : IsConvexCocompact Γ₂) (h2₂ : IsSecondKind Γ₂)
    (hiso : IsIsoaxial Γ₁ Γ₂) : Subgroup.Commensurable Γ₁ Γ₂ := by
  have h1 := (mess_autAxes_discrete_and_finiteIndex hΓ₁ hcc₁ h2₁).2.2
  have h2 := (mess_autAxes_discrete_and_finiteIndex hΓ₂ hcc₂ h2₂).2.2
  rw [autAxes_eq_of_isIsoaxial hiso] at h1
  exact h1.trans h2.symm

/-! ### 5. Sharpness Counterexample for Elementary Groups -/

private lemma isClosed_range_geodesicLine_one :
    IsClosed (Set.range (geodesicLine (1 : PSL(2, ℝ)))) := by
  rw [range_geodesicLine_one]
  exact isClosed_eq (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const

private lemma isGeodesicallyConvex_range_geodesicLine_one :
    Metric.IsGeodesicallyConvex (Set.range (geodesicLine (1 : PSL(2, ℝ)))) := by
  rw [Metric.isGeodesicallyConvex_iff]
  rintro γ x y hγ ⟨sx, rfl⟩ ⟨sy, rfl⟩ t ht
  have hγ_hyp := hγ.comp_isometry TauCeti.upperHalfPlaneToHypSpace1.isometry
  let σ : ℝ → ℍ := fun u ↦ geodesicLine 1 ((1 - u) * sx + u * sy)
  have hσ_seg : TauCeti.IsGeodesicSegment σ (geodesicLine 1 sx) (geodesicLine 1 sy) :=
    { source := by simp [σ], target := by simp [σ],
      dist_eq := fun u _ v _ ↦ by
        simp only [σ, dist_geodesicLine]
        rw [show (1 - u) * sx + u * sy - ((1 - v) * sx + v * sy) = (u - v) * (sy - sx) by ring,
          abs_mul, abs_sub_comm sy sx, mul_comm] }
  exact ⟨_, (TauCeti.upperHalfPlaneToHypSpace1.injective
    (hγ_hyp.eqOn (hσ_seg.comp_isometry TauCeti.upperHalfPlaneToHypSpace1.isometry) ht)).symm⟩

private lemma zpowers_dilation_properties {s : ℝ} (hs : 0 < s) :
    let d : PSL(2, ℝ) := (dilation s : PSL(2, ℝ))
    let Γ : Subgroup PSL(2, ℝ) := Subgroup.zpowers d
    DiscreteTopology Γ ∧ IsElementary Γ ∧ IsConvexCocompact Γ ∧ IsSecondKind Γ ∧
      axisSet Γ = {Set.range (geodesicLine (1 : PSL(2, ℝ)))} := by
  intro d Γ
  have hd_pow : ∀ n : ℤ, d ^ n = ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := fun n ↦ by
    dsimp only [d]; rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
  have hd_hyp : IsHyperbolic d := (isHyperbolic_def d).mpr ⟨1, s, hs, by simp [d]⟩
  have hdisc : DiscreteTopology Γ := by
    let V : Set PSL(2, ℝ) :=
      (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) ⁻¹' Metric.ball UpperHalfPlane.I s
    have hpre : (Subtype.val ⁻¹' V : Set Γ) = {1} := by
      ext ⟨g, hg⟩
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, Subtype.ext_iff,
        Subgroup.coe_one, V]
      refine ⟨fun hdist ↦ ?_, fun h1 ↦ by simp [h1, hs]⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      rw [hd_pow, UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.dist_dilation_smul_I,
        abs_mul, abs_of_pos hs] at hdist
      have hn0 : n = 0 := by_contra fun hne ↦ by
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith [mul_le_mul_of_nonneg_right h1 hs.le]
      subst hn0; simp
    exact discreteTopology_of_isOpen_singleton_one (hpre ▸ isOpen_induced_iff.mpr
      ⟨V, Metric.isOpen_ball.preimage (continuous_id.smul continuous_const), rfl⟩)
  have helem : IsElementary Γ := by
    rw [isElementary_def]
    refine Or.inr ⟨∞, (Set.finite_singleton (∞ : OnePoint ℝ)).subset fun _ ⟨⟨_, hg⟩, h⟩ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← h]; change (d ^ n : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞
    rw [hd_pow, dilation_smul_infty]
  have hlim : limitSet Γ = {((0 : ℝ) : OnePoint ℝ), ∞} := by
    refine subset_antisymm ?_ ?_
    · intro ξ hξ
      rw [mem_limitSet_iff] at hξ
      have horb : TopologicalSpace.cayleyEmbed '' MulAction.orbit Γ UpperHalfPlane.I ⊆
          Set.range ((↑) : ℝ → ℂ) := by
        rintro _ ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hdn : (d ^ n : PSL(2, ℝ)) • UpperHalfPlane.I = geodesicLine 1 ((n : ℝ) * s) := by
          rw [hd_pow, UpperHalfPlane.pslMk_smul, geodesicLine_one_eq_dilation_smul_I]
        change TopologicalSpace.cayleyEmbed ((d ^ n : PSL(2, ℝ)) • UpperHalfPlane.I) ∈ _
        rw [hdn, TopologicalSpace.cayleyEmbed_apply, TopologicalSpace.coe_cayleyBallHomeomorph,
          ← discCoordinate_I_eq, discCoordinate_I_geodesicLine_one]
        exact ⟨_, rfl⟩
      obtain ⟨x, hx⟩ := (Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.closure_eq ▸
        closure_mono horb) hξ
      have habs : |x| = 1 := by
        have hn := congrArg (fun z : ℂ ↦ ‖z‖) hx
        simp only [Complex.norm_real, Real.norm_eq_abs] at hn
        simpa [mem_sphere_zero_iff_norm.mp
            (TopologicalSpace.onePointCayleyEquiv ξ).property] using hn
      rcases sq_eq_one_iff.mp (by rw [← sq_abs x, habs, one_pow]) with rfl | rfl
      · exact Or.inr (TopologicalSpace.onePointCayleyEquiv.injective (Subtype.ext (by
          rw [← hx, TopologicalSpace.coe_onePointCayleyEquiv_infty, Complex.ofReal_one])))
      · exact Or.inl (TopologicalSpace.onePointCayleyEquiv.injective (Subtype.ext (by
          rw [← hx, TopologicalSpace.coe_onePointCayleyEquiv_zero, Complex.ofReal_neg,
            Complex.ofReal_one])))
    · intro ξ hξ; rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
      rcases hξ with rfl | rfl
      · rw [← one_smul PSL(2, ℝ) ((0 : ℝ) : OnePoint ℝ),
          ← repellingFixedPoint_eq_of_conj_dilation hs (g := d) (σ := 1) (by simp [d]) hd_hyp]
        exact repellingFixedPoint_mem_limitSet (Subgroup.mem_zpowers d) hd_hyp
      · rw [← one_smul PSL(2, ℝ) (∞ : OnePoint ℝ),
          ← attractingFixedPoint_eq_of_conj_dilation hs (g := d) (σ := 1) (by simp [d]) hd_hyp]
        exact attractingFixedPoint_mem_limitSet (Subgroup.mem_zpowers d) hd_hyp
  have h2 : IsSecondKind Γ := by
    rw [isSecondKind_iff]
    refine ⟨((1 : ℝ) : OnePoint ℝ), fun hmem ↦ ?_⟩
    rw [hlim, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · exact one_ne_zero (OnePoint.coe_eq_coe.mp h)
    · exact OnePoint.coe_ne_infty 1 h
  have hcc : IsConvexCocompact Γ := by
    have hsub₁ : Set.range (geodesicLine (1 : PSL(2, ℝ))) ⊆ convexHullLimitSet Γ :=
      range_geodesicLine_subset_convexHullLimitSet
        (by rw [one_smul, hlim]; exact Set.mem_insert _ _)
        (by rw [one_smul, hlim]; exact Set.mem_insert_of_mem _ rfl)
    refine isConvexCocompact_of_nonempty_convexHullLimitSet
      ⟨geodesicLine 1 0, hsub₁ ⟨0, rfl⟩⟩
      ⟨geodesicLine 1 '' Set.Icc 0 s,
        isCompact_Icc.image (isometry_geodesicLine 1).continuous, ?_⟩
    have hhull_sub : convexHullLimitSet Γ ⊆ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
      refine convexHullLimitSet_min isClosed_range_geodesicLine_one
        isGeodesicallyConvex_range_geodesicLine_one fun k hk0 hki ↦ ?_
      have hne : k • ((0 : ℝ) : OnePoint ℝ) ≠ k • (∞ : OnePoint ℝ) := fun h ↦
        OnePoint.coe_ne_infty 0 (MulAction.injective k h)
      rw [hlim, Set.mem_insert_iff, Set.mem_singleton_iff] at hk0 hki
      have hep : ({k • ((0 : ℝ) : OnePoint ℝ), k • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
          {(1 : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ), (1 : PSL(2, ℝ)) • (∞ : OnePoint ℝ)} := by
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_smul]
        rcases hk0 with h0 | h0 <;> rcases hki with hi | hi
        · exact absurd (h0.trans hi.symm) hne
        · rw [h0, hi]
        · rw [h0, hi]; exact or_comm
        · exact absurd (h0.trans hi.symm) hne
      exact (range_geodesicLine_eq_of_endpoints_eq hep).subset
    intro z hz; obtain ⟨t, rfl⟩ := hhull_sub hz; let n : ℤ := Int.floor (t / s)
    refine Set.mem_iUnion.mpr ⟨⟨d ^ n, Γ.zpow_mem (Subgroup.mem_zpowers d) n⟩,
      geodesicLine 1 (t - n * s), ⟨t - n * s,
      ⟨by have := (le_div_iff₀ hs).mp (Int.floor_le (t / s)); linarith,
       by have := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t / s)); linarith⟩, rfl⟩, ?_⟩
    change (d ^ n : PSL(2, ℝ)) • geodesicLine 1 (t - n * s) = geodesicLine 1 t
    rw [hd_pow, smul_geodesicLine, mul_one,
      ← one_mul ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)),
      geodesicLine_mul_dilation, add_sub_cancel]
  have hax : axisSet Γ = {Set.range (geodesicLine (1 : PSL(2, ℝ)))} := by
    ext L; rw [mem_axisSet_iff, Set.mem_singleton_iff]
    have hstab_pow : ∀ n : ℤ, (d ^ n : PSL(2, ℝ)) • Set.range (geodesicLine (1 : PSL(2, ℝ))) =
        Set.range (geodesicLine (1 : PSL(2, ℝ))) := fun n ↦ by
      rw [hd_pow, smul_range_geodesicLine, mul_one,
        ← one_mul ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)),
        range_geodesicLine_mul_dilation]
    refine ⟨?_, fun hL ↦ hL ▸ ⟨d, hd_hyp, Subgroup.mem_zpowers d, ?_⟩⟩
    · rintro ⟨g, hg_hyp, hg_mem, rfl⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
      exact (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hg_hyp (hstab_pow n)).symm
    · exact range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hd_hyp (by
        simpa using hstab_pow 1)
  exact ⟨hdisc, helem, hcc, h2, hax⟩

/-- **Sharpness counterexample**: `IsNonElementary` cannot be omitted from Mess's rigidity
theorem. There exist two elementary, discrete, convex-cocompact Fuchsian groups of the second kind
(`Subgroup.zpowers (dilation 1)` and `Subgroup.zpowers (dilation √2)`) that are isoaxial yet not
commensurable in `PSL(2, ℝ)`. -/
theorem exists_elementary_isIsoaxial_not_commensurable :
    ∃ Γ₁ Γ₂ : Subgroup PSL(2, ℝ),
      DiscreteTopology Γ₁ ∧ IsElementary Γ₁ ∧ IsConvexCocompact Γ₁ ∧ IsSecondKind Γ₁ ∧
      DiscreteTopology Γ₂ ∧ IsElementary Γ₂ ∧ IsConvexCocompact Γ₂ ∧ IsSecondKind Γ₂ ∧
      IsIsoaxial Γ₁ Γ₂ ∧ ¬ Subgroup.Commensurable Γ₁ Γ₂ := by
  let d₁ : PSL(2, ℝ) := (dilation 1 : PSL(2, ℝ))
  let d₂ : PSL(2, ℝ) := (dilation (Real.sqrt 2) : PSL(2, ℝ))
  let Γ₁ : Subgroup PSL(2, ℝ) := Subgroup.zpowers d₁
  let Γ₂ : Subgroup PSL(2, ℝ) := Subgroup.zpowers d₂
  obtain ⟨hdisc₁, helem₁, hcc₁, h2₁, hax₁⟩ := zpowers_dilation_properties zero_lt_one
  obtain ⟨hdisc₂, helem₂, hcc₂, h2₂, hax₂⟩ :=
    zpowers_dilation_properties (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hiso : IsIsoaxial Γ₁ Γ₂ := (isIsoaxial_def _ _).mpr (hax₁.trans hax₂.symm)
  have hnot : ¬ Subgroup.Commensurable Γ₁ Γ₂ := by
    intro hcomm
    have hfi : (Γ₂.subgroupOf Γ₁).FiniteIndex :=
      Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hcomm.2
    have hfin_quot : Finite (Γ₁ ⧸ Γ₂.subgroupOf Γ₁) := Subgroup.finite_quotient_of_finiteIndex
    let f : ℤ → (Γ₁ ⧸ Γ₂.subgroupOf Γ₁) := fun n ↦
      QuotientGroup.mk ⟨d₁ ^ n, Γ₁.zpow_mem (Subgroup.mem_zpowers d₁) n⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hmem : d₁ ^ (j - i) ∈ Γ₂ := by
      have hq := QuotientGroup.eq.mp heq
      rw [Subgroup.mem_subgroupOf] at hq; change (d₁ ^ i)⁻¹ * d₁ ^ j ∈ Γ₂ at hq
      rwa [← _root_.zpow_neg, ← _root_.zpow_add, add_comm, ← sub_eq_add_neg] at hq
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hexp : Real.exp ((j - i : ℤ) : ℝ) = Real.exp ((m : ℝ) * Real.sqrt 2) := by
      have hact := congrArg (fun g : PSL(2, ℝ) ↦ g • ((1 : ℝ) : OnePoint ℝ)) hm.symm
      dsimp only [d₁, d₂] at hact
      rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow,
        Matrix.SpecialLinearGroup.dilation_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
        mul_one, dilation_smul_coe, dilation_smul_coe, mul_one, mul_one,
        OnePoint.coe_eq_coe] at hact
      exact hact
    have hlin : ((j - i : ℤ) : ℝ) = Real.sqrt 2 * (m : ℝ) :=
      (Real.exp_injective hexp).trans (mul_comm _ _)
    have hm_ne : m ≠ 0 := by
      rintro rfl; simp only [Int.cast_zero, mul_zero, Int.cast_eq_zero] at hlin
      exact sub_ne_zero.mpr hij.symm hlin
    exact irrational_sqrt_two ⟨((j - i : ℤ) : ℚ) / (m : ℚ),
      by simpa using div_eq_of_eq_mul (Int.cast_ne_zero.mpr hm_ne) hlin⟩
  exact ⟨Γ₁, Γ₂, hdisc₁, helem₁, hcc₁, h2₁, hdisc₂, helem₂, hcc₂, h2₂, hiso, hnot⟩

end Fuchsian

end
