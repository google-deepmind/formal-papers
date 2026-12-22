module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Multiplicity-Weighted Degree of Proper Holomorphic Maps

This module develops the multiplicity-weighted mapping degree of proper holomorphic maps between
planar domains, proving finiteness of fibers, local constancy and global constancy of the
multiplicity-weighted fiber count, and the biholomorphism criterion for degree-one proper
holomorphic maps, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.Complex.multiplicityFiberCount`: the multiplicity-weighted fiber count
  `∑ᶠ (z : ℂ) (_ : z ∈ Ω ∧ f z = w), analyticOrderNatAt (fun ζ ↦ f ζ - w) z`.

## Main results

* `PaperLib.Analysis.Complex.finite_fiber_of_isProper`: fibers of a nonconstant proper
  holomorphic map are finite, and each fiber point has finite analytic vanishing order at least `1`.
* `PaperLib.Analysis.Complex.isLocallyConstant_multiplicityFiberCount`: the multiplicity-weighted
  fiber count of a nonconstant proper holomorphic map is locally constant on the target domain.
* `PaperLib.Analysis.Complex.multiplicityFiberCount_eq_of_isConnected`: on a connected open target,
  the multiplicity-weighted fiber count is constant.
* `PaperLib.Analysis.Complex.bijOn_of_multiplicityFiberCount_eq_one`: a nonconstant proper
  holomorphic map of degree `1` at one point is a bijection onto the connected target domain.
* `PaperLib.Analysis.Complex.differentiableOn_invFunOn_of_multiplicityFiberCount_eq_one`: its
  inverse `Function.invFunOn f Ω` is holomorphic on the target domain.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979, Chapter 4.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 10.
-/

namespace PaperLib.Analysis.Complex

open Filter Metric Set
open scoped Topology

public section

/-- The multiplicity-weighted fiber count of `f` over `w` in `Ω`, defined as the finite sum of the
analytic vanishing orders of `ζ ↦ f ζ - w` over all `z ∈ Ω` with `f z = w`. -/
@[expose]
noncomputable def multiplicityFiberCount (f : ℂ → ℂ) (Ω : Set ℂ) (w : ℂ) : ℕ :=
  ∑ᶠ (z : ℂ) (_ : z ∈ Ω ∧ f z = w), analyticOrderNatAt (fun ζ ↦ f ζ - w) z

private lemma exists_ne_value_of_nonconst {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂) (w : ℂ) :
    ∃ x ∈ Ω, f x ≠ w := by
  rcases hf_nonconst with ⟨z₁, hz₁, z₂, hz₂, hne⟩
  by_cases h : f z₁ = w
  · exact ⟨z₂, hz₂, fun h₂ ↦ hne (h.trans h₂.symm)⟩
  · exact ⟨z₁, hz₁, h⟩

/-- Every fiber of a nonconstant proper holomorphic map from a preconnected open set `Ω ⊆ ℂ` to
`E ⊆ ℂ` is finite, and at each fiber point `z` the analytic vanishing order of `ζ ↦ f ζ - w` is
finite and at least `1`. -/
theorem finite_fiber_of_isProper {f : ℂ → ℂ} {Ω E : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂)
    (hf_proper : ∀ K ⊆ E, IsCompact K → IsCompact (Ω ∩ f ⁻¹' K))
    {w : ℂ} (hw : w ∈ E) :
    {z ∈ Ω | f z = w}.Finite ∧
      ∀ z ∈ Ω, f z = w → 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - w) z := by
  have hF_compact : IsCompact (Ω ∩ f ⁻¹' {w}) :=
    hf_proper {w} (singleton_subset_iff.mpr hw) isCompact_singleton
  have hf_ana : AnalyticOnNhd ℂ f Ω := hf_diff.analyticOnNhd hΩ_open
  have hg_ana : AnalyticOnNhd ℂ (fun ζ ↦ f ζ - w) Ω := hf_ana.sub analyticOnNhd_const
  obtain ⟨x, hxΩ, hfx⟩ := exists_ne_value_of_nonconst hf_nonconst w
  have hgx : (fun ζ ↦ f ζ - w) x ≠ 0 := sub_ne_zero.mpr hfx
  refine ⟨?_, ?_⟩
  · have hfin := hg_ana.finite_setOf_mem_and_eq_zero_of_isCompact hΩ_pre hxΩ hgx hF_compact
      inter_subset_left
    refine hfin.subset ?_
    intro z hz
    exact ⟨⟨hz.1, hz.2⟩, sub_eq_zero.mpr hz.2⟩
  · intro z hzΩ hfz
    have hne_zero : analyticOrderAt (fun ζ ↦ f ζ - w) z ≠ 0 :=
      (hg_ana z hzΩ).analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr hfz)
    have hne_top : analyticOrderAt (fun ζ ↦ f ζ - w) z ≠ ⊤ := by
      intro htop
      have hev : (fun ζ ↦ f ζ - w) =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
      have hzero : EqOn (fun ζ ↦ f ζ - w) 0 Ω :=
        hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre hzΩ hev
      exact hgx (hzero hxΩ)
    exact ENat.toNat_pos hne_zero hne_top

private lemma finsum_ball_inter_fiber_eq_ball {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf_ana : AnalyticOnNhd ℂ f Ω) {z w : ℂ} {r : ℝ} (hsub : ball z r ⊆ Ω) :
    (∑ᶠ (ζ : ℂ) (_ : ζ ∈ ball z r ∩ {ξ | f ξ = w}),
        analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ) =
      ∑ᶠ (ζ : ℂ) (_ : ζ ∈ ball z r), analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ := by
  refine finsum_congr fun ζ ↦ ?_
  by_cases hζ : ζ ∈ ball z r
  · by_cases hfw : f ζ = w
    · have hmem : ζ ∈ ball z r ∩ {ξ | f ξ = w} := ⟨hζ, hfw⟩
      simp [hζ, hmem]
    · have hnotmem : ζ ∉ ball z r ∩ {ξ | f ξ = w} := fun h ↦ hfw h.2
      have hana : AnalyticAt ℂ (fun ξ ↦ f ξ - w) ζ :=
        (hf_ana ζ (hsub hζ)).sub analyticAt_const
      have hord : analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ = 0 := by
        have h0 : analyticOrderAt (fun ξ ↦ f ξ - w) ζ = 0 :=
          hana.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfw)
        simp [analyticOrderNatAt, h0]
      simp [hζ, hnotmem, hord]
  · have hnotmem : ζ ∉ ball z r ∩ {ξ | f ξ = w} := fun h ↦ hζ h.1
    simp [hζ, hnotmem]

private lemma exists_local_radius_and_delta {f : ℂ → ℂ} {Ω : Set ℂ} {F : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hf_ana : AnalyticOnNhd ℂ f Ω) (hF_fin : F.Finite)
    {w₀ x : ℂ} (hxΩ : x ∈ Ω) (hfx : f x ≠ w₀)
    {z : ℂ} (hzΩ : z ∈ Ω) (hfz : f z = w₀) :
    ∃ r > 0, ∃ δ > 0,
      closedBall z r ⊆ Ω ∧
      (∀ z' ∈ F, z' ≠ z → r ≤ ‖z - z'‖ / 3) ∧
      ∀ w : ℂ, ‖w - w₀‖ < δ →
        (∑ᶠ (ζ : ℂ) (_ : ζ ∈ ball z r), analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ) =
          analyticOrderNatAt (fun ξ ↦ f ξ - w₀) z := by
  have hg_ana : AnalyticOnNhd ℂ (fun ζ ↦ f ζ - w₀) Ω := hf_ana.sub analyticOnNhd_const
  have hev : ∀ᶠ ζ in 𝓝[≠] z, f ζ - w₀ ≠ 0 :=
    hg_ana.eventually_ne_zero_nhdsNE_of_preconnected hΩ_pre hxΩ (sub_ne_zero.mpr hfx) hzΩ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
  have hr₃_ex : ∃ r₃ > 0, ∀ z' ∈ F, z' ≠ z → r₃ ≤ ‖z - z'‖ / 3 := by
    classical
    let S := hF_fin.toFinset.erase z
    by_cases hS : S.Nonempty
    · let d := (S.image fun z' ↦ ‖z - z'‖).min' (hS.image _)
      have hd_pos : 0 < d := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z', hz', rfl⟩
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz').symm)
      refine ⟨d / 3, by positivity, fun z' hz'F hz'ne ↦ ?_⟩
      have hz'S : z' ∈ S := Finset.mem_erase.mpr ⟨hz'ne, hF_fin.mem_toFinset.mpr hz'F⟩
      have hle : d ≤ ‖z - z'‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz'S)
      linarith
    · refine ⟨1, zero_lt_one, fun z' hz'F hz'ne ↦ ?_⟩
      exfalso
      exact hS ⟨z', Finset.mem_erase.mpr ⟨hz'ne, hF_fin.mem_toFinset.mpr hz'F⟩⟩
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := hr₃_ex
  let r := min (r₁ / 2) (min (r₂ / 2) r₃)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (lt_min (half_pos hr₂_pos) hr₃_pos)
  have hr_le₁ : r ≤ r₁ / 2 := min_le_left _ _
  have hr_le₂ : r ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hcb_sub : closedBall z r ⊆ Ω := fun ζ hζ ↦
    hr₂ (lt_of_le_of_lt (mem_closedBall.mp hζ) (by linarith))
  have hcb_ne : ∀ ζ ∈ closedBall z r, ζ ≠ z → f ζ ≠ f z := by
    intro ζ hζ hζne
    have hball : ζ ∈ ball z r₁ := lt_of_le_of_lt (mem_closedBall.mp hζ) (by linarith)
    have hsub_ne : f ζ - w₀ ≠ 0 := hr₁ hball hζne
    rw [hfz]
    exact sub_ne_zero.mp hsub_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := TauCeti.localDegree hr_pos (hf_ana.mono hcb_sub) hcb_ne
  refine ⟨r, hr_pos, δ, hδ_pos, hcb_sub, fun z' hz'F hz'ne ↦ hr_le₃.trans (hr₃ z' hz'F hz'ne), ?_⟩
  intro w hw
  rw [← hfz] at hw ⊢
  exact hδ w hw

/-- The multiplicity-weighted fiber count of a nonconstant proper holomorphic map is locally
constant on the open target `E`. -/
theorem isLocallyConstant_multiplicityFiberCount {f : ℂ → ℂ} {Ω E : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω) (hE_open : IsOpen E)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂)
    (hf_proper : ∀ K ⊆ E, IsCompact K → IsCompact (Ω ∩ f ⁻¹' K))
    {w₀ : ℂ} (hw₀ : w₀ ∈ E) :
    ∀ᶠ w in 𝓝 w₀, multiplicityFiberCount f Ω w = multiplicityFiberCount f Ω w₀ := by
  classical
  have hF_fin : {z ∈ Ω | f z = w₀}.Finite :=
    (finite_fiber_of_isProper hΩ_open hΩ_pre hf_diff hf_nonconst hf_proper hw₀).1
  set F : Set ℂ := {z ∈ Ω | f z = w₀}
  have hf_ana : AnalyticOnNhd ℂ f Ω := hf_diff.analyticOnNhd hΩ_open
  obtain ⟨x, hxΩ, hfx⟩ := exists_ne_value_of_nonconst hf_nonconst w₀
  have hchoice : ∀ z : F, ∃ r > 0, ∃ δ > 0,
      closedBall (z : ℂ) r ⊆ Ω ∧
      (∀ z' ∈ F, z' ≠ z → r ≤ ‖(z : ℂ) - z'‖ / 3) ∧
      ∀ w : ℂ, ‖w - w₀‖ < δ →
        (∑ᶠ (ζ : ℂ) (_ : ζ ∈ ball (z : ℂ) r), analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ) =
          analyticOrderNatAt (fun ξ ↦ f ξ - w₀) z :=
    fun z ↦
      exists_local_radius_and_delta hΩ_open hΩ_pre hf_ana hF_fin hxΩ hfx z.property.1 z.property.2
  choose r hr_pos δ hδ_pos hcb_sub hr_sep hloc using hchoice
  let rFun : ℂ → ℝ := fun z ↦ if h : z ∈ F then r ⟨z, h⟩ else 0
  let δFun : ℂ → ℝ := fun z ↦ if h : z ∈ F then δ ⟨z, h⟩ else 1
  have hrFun : ∀ {z} (hz : z ∈ F), rFun z = r ⟨z, hz⟩ := fun hz ↦
    dite_eq_left_of_eq_true (eq_true hz)
  have hδFun : ∀ {z} (hz : z ∈ F), δFun z = δ ⟨z, hz⟩ := fun hz ↦
    dite_eq_left_of_eq_true (eq_true hz)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hE_open w₀ hw₀
  let η₀ : ℝ := ε₀ / 2
  have hη₀_pos : 0 < η₀ := half_pos hε₀_pos
  have hη₀_sub : closedBall w₀ η₀ ⊆ E := fun w hw ↦
    hε₀_sub (lt_of_le_of_lt (mem_closedBall.mp hw) (half_lt_self hε₀_pos))
  set C : Set ℂ := Ω ∩ f ⁻¹' closedBall w₀ η₀
  have hC_compact : IsCompact C := hf_proper _ hη₀_sub (isCompact_closedBall w₀ η₀)
  set U : Set ℂ := ⋃ z ∈ F, ball z (rFun z)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  set K₀ : Set ℂ := C \ U
  have hK₀_compact : IsCompact K₀ := hC_compact.diff hU_open
  have hK₀_sub : K₀ ⊆ Ω := sdiff_subset.trans inter_subset_left
  have hK₀_ne : ∀ ζ ∈ K₀, f ζ ≠ w₀ := by
    intro ζ hζ hfw
    have hζF : ζ ∈ F := ⟨hζ.1.1, hfw⟩
    have hζU : ζ ∈ U := mem_biUnion hζF (by
      rw [hrFun hζF, mem_ball, dist_self]
      exact hr_pos ⟨ζ, hζF⟩)
    exact hζ.2 hζU
  have hη₁_ex : ∃ η₁ > 0, η₁ ≤ η₀ ∧ ∀ ζ ∈ K₀, η₁ ≤ ‖f ζ - w₀‖ := by
    by_cases hne : K₀.Nonempty
    · have hcont : ContinuousOn (fun ζ ↦ ‖f ζ - w₀‖) K₀ :=
        ((hf_diff.continuousOn.mono hK₀_sub).sub continuousOn_const).norm
      obtain ⟨ζ₀, hζ₀K₀, hmin⟩ := hK₀_compact.exists_isMinOn hne hcont
      have hpos : 0 < ‖f ζ₀ - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hK₀_ne ζ₀ hζ₀K₀))
      refine ⟨min η₀ ‖f ζ₀ - w₀‖, lt_min hη₀_pos hpos, min_le_left _ _, fun ζ hζ ↦ ?_⟩
      exact (min_le_right _ _).trans (hmin hζ)
    · refine ⟨η₀, hη₀_pos, le_rfl, fun ζ hζ ↦ ?_⟩
      exact (hne ⟨ζ, hζ⟩).elim
  obtain ⟨η₁, hη₁_pos, hη₁_le, hη₁_bound⟩ := hη₁_ex
  have hδ_all_ex : ∃ δ₀ > 0, δ₀ ≤ η₁ ∧ ∀ z ∈ F, δ₀ ≤ δFun z := by
    by_cases hne : hF_fin.toFinset.Nonempty
    · let δmin := (hF_fin.toFinset.image δFun).min' (hne.image _)
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        have hzF : z ∈ F := hF_fin.mem_toFinset.mp hz
        rw [hδFun hzF]
        exact hδ_pos ⟨z, hzF⟩
      refine ⟨min η₁ δmin, lt_min hη₁_pos hδmin_pos, min_le_left _ _, fun z hzF ↦ ?_⟩
      exact (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hzF)))
    · refine ⟨η₁, hη₁_pos, le_rfl, fun z hzF ↦ ?_⟩
      exact (hne ⟨z, hF_fin.mem_toFinset.mpr hzF⟩).elim
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le_η₁, hδ₀_le_δ⟩ := hδ_all_ex
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ₀, hδ₀_pos, fun w hw_dist ↦ ?_⟩
  have hw_norm : ‖w - w₀‖ < δ₀ := by rwa [dist_eq_norm] at hw_dist
  have hw_cb : w ∈ closedBall w₀ η₀ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hwE : w ∈ E := hη₀_sub hw_cb
  have hFw_fin : {ζ ∈ Ω | f ζ = w}.Finite :=
    (finite_fiber_of_isProper hΩ_open hΩ_pre hf_diff hf_nonconst hf_proper hwE).1
  have hFw_eq : {ζ ∈ Ω | f ζ = w} = ⋃ z ∈ F, (ball z (rFun z) ∩ {ξ | f ξ = w}) := by
    ext ζ
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨hζΩ, hζw⟩
      have hζC : ζ ∈ C := ⟨hζΩ, by simpa [hζw] using hw_cb⟩
      have hζU : ζ ∈ U := by
        by_contra hnotU
        have hle : η₁ ≤ ‖f ζ - w₀‖ := hη₁_bound ζ ⟨hζC, hnotU⟩
        rw [hζw] at hle
        linarith
      rcases mem_iUnion₂.mp hζU with ⟨z, hzF, hζball⟩
      exact ⟨z, hzF, hζball, hζw⟩
    · rintro ⟨z, hzF, hζball, hζw⟩
      have hsub : ball z (rFun z) ⊆ Ω := by
        rw [hrFun hzF]
        exact ball_subset_closedBall.trans (hcb_sub ⟨z, hzF⟩)
      exact ⟨hsub hζball, hζw⟩
  have hdisj : F.PairwiseDisjoint fun z ↦ ball z (rFun z) ∩ {ξ | f ξ = w} := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ζ hζ₁ hζ₂
    have h1 : ‖ζ - z₁‖ < r ⟨z₁, hz₁⟩ := by
      have := hζ₁.1
      rwa [hrFun hz₁, mem_ball, dist_eq_norm] at this
    have h2 : ‖ζ - z₂‖ < r ⟨z₂, hz₂⟩ := by
      have := hζ₂.1
      rwa [hrFun hz₂, mem_ball, dist_eq_norm] at this
    have hr1 : r ⟨z₁, hz₁⟩ ≤ ‖z₁ - z₂‖ / 3 := hr_sep ⟨z₁, hz₁⟩ z₂ hz₂ hne.symm
    have hr2 : r ⟨z₂, hz₂⟩ ≤ ‖z₂ - z₁‖ / 3 := hr_sep ⟨z₂, hz₂⟩ z₁ hz₁ hne
    have hsymm : ‖z₂ - z₁‖ = ‖z₁ - z₂‖ := norm_sub_rev z₂ z₁
    have htri : ‖z₁ - z₂‖ ≤ ‖ζ - z₁‖ + ‖ζ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(ζ - z₂) - (ζ - z₁)‖ := by ring_nf
        _ ≤ ‖ζ - z₂‖ + ‖ζ - z₁‖ := norm_sub_le _ _
        _ = ‖ζ - z₁‖ + ‖ζ - z₂‖ := add_comm _ _
    have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  have hpart_fin : ∀ z ∈ F, (ball z (rFun z) ∩ {ξ | f ξ = w}).Finite := by
    intro z hzF
    refine hFw_fin.subset ?_
    rw [hFw_eq]
    exact subset_biUnion_of_mem (u := fun z ↦ ball z (rFun z) ∩ {ξ | f ξ = w}) hzF
  change (∑ᶠ (ζ : ℂ) (_ : ζ ∈ {ζ ∈ Ω | f ζ = w}), analyticOrderNatAt (fun ξ ↦ f ξ - w) ζ) =
    ∑ᶠ (z : ℂ) (_ : z ∈ F), analyticOrderNatAt (fun ξ ↦ f ξ - w₀) z
  rw [hFw_eq, finsum_mem_biUnion hdisj hF_fin hpart_fin]
  refine finsum_congr fun z ↦ ?_
  by_cases hzF : z ∈ F
  · simp only [hzF, finsum_true]
    have hsub : ball z (rFun z) ⊆ Ω := by
      rw [hrFun hzF]
      exact ball_subset_closedBall.trans (hcb_sub ⟨z, hzF⟩)
    rw [finsum_ball_inter_fiber_eq_ball hf_ana hsub, hrFun hzF]
    have hw_lt : ‖w - w₀‖ < δ ⟨z, hzF⟩ := by
      have hle := hδ₀_le_δ z hzF
      rw [hδFun hzF] at hle
      exact hw_norm.trans_le hle
    exact hloc ⟨z, hzF⟩ w hw_lt
  · simp [hzF]

/-- The multiplicity-weighted fiber count of a nonconstant proper holomorphic map is constant on
a connected open target domain `E`. -/
theorem multiplicityFiberCount_eq_of_isConnected {f : ℂ → ℂ} {Ω E : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hE_open : IsOpen E) (hE_conn : IsConnected E)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂)
    (hf_proper : ∀ K ⊆ E, IsCompact K → IsCompact (Ω ∩ f ⁻¹' K)) :
    ∀ w₁ ∈ E, ∀ w₂ ∈ E, multiplicityFiberCount f Ω w₁ = multiplicityFiberCount f Ω w₂ := by
  intro w₁ hw₁ w₂ hw₂
  set k := multiplicityFiberCount f Ω w₁
  set U := {w ∈ E | multiplicityFiberCount f Ω w = k}
  set V := {w ∈ E | multiplicityFiberCount f Ω w ≠ k}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hloc := isLocallyConstant_multiplicityFiberCount hΩ_open hΩ_pre hE_open hf_diff
      hf_nonconst hf_proper hw.1
    filter_upwards [hE_open.mem_nhds hw.1, hloc] with w' hw'E hEq
    exact ⟨hw'E, hEq.trans hw.2⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hloc := isLocallyConstant_multiplicityFiberCount hΩ_open hΩ_pre hE_open hf_diff
      hf_nonconst hf_proper hw.1
    filter_upwards [hE_open.mem_nhds hw.1, hloc] with w' hw'E hEq
    exact ⟨hw'E, by rw [hEq]; exact hw.2⟩
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.2
  have hsub : E ⊆ U ∪ V := fun w hw ↦ by
    by_cases h : multiplicityFiberCount f Ω w = k
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have hEU : (E ∩ U).Nonempty := ⟨w₁, hw₁, hw₁, rfl⟩
  have hsubU : E ⊆ U :=
    hE_conn.isPreconnected.subset_left_of_subset_union hU_open hV_open hdisj hsub hEU
  exact (hsubU hw₂).2.symm

/-- A nonconstant proper holomorphic map from a preconnected open set `Ω` to a connected open set
`E` whose multiplicity-weighted fiber count is `1` at a single target point `w₀ ∈ E` maps `Ω`
bijectively onto `E`. -/
theorem bijOn_of_multiplicityFiberCount_eq_one {f : ℂ → ℂ} {Ω E : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hE_open : IsOpen E) (hE_conn : IsConnected E)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_maps : MapsTo f Ω E)
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂)
    (hf_proper : ∀ K ⊆ E, IsCompact K → IsCompact (Ω ∩ f ⁻¹' K))
    {w₀ : ℂ} (hw₀ : w₀ ∈ E)
    (hdeg : multiplicityFiberCount f Ω w₀ = 1) :
    BijOn f Ω E := by
  have hdeg_all : ∀ w ∈ E, multiplicityFiberCount f Ω w = 1 := fun w hw ↦
    (multiplicityFiberCount_eq_of_isConnected hΩ_open hΩ_pre hE_open hE_conn hf_diff
      hf_nonconst hf_proper w hw w₀ hw₀).trans hdeg
  refine ⟨hf_maps, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    set w := f z₁
    have hwE : w ∈ E := hf_maps hz₁
    have ⟨hfin, hord⟩ := finite_fiber_of_isProper hΩ_open hΩ_pre hf_diff hf_nonconst hf_proper hwE
    have hsum : ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun ζ ↦ f ζ - w) z = 1 := by
      rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact hdeg_all w hwE
    by_contra hne
    have hz₁_mem : z₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz₁, rfl⟩
    have hz₂_mem : z₂ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz₂, hEq.symm⟩
    have hsub : ({z₁, z₂} : Finset ℂ) ⊆ hfin.toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle :
        analyticOrderNatAt (fun ζ ↦ f ζ - w) z₁ + analyticOrderNatAt (fun ζ ↦ f ζ - w) z₂ ≤
          ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun ζ ↦ f ζ - w) z := by
      calc analyticOrderNatAt (fun ζ ↦ f ζ - w) z₁ + analyticOrderNatAt (fun ζ ↦ f ζ - w) z₂
          = ∑ z ∈ ({z₁, z₂} : Finset ℂ), analyticOrderNatAt (fun ζ ↦ f ζ - w) z := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun ζ ↦ f ζ - w) z :=
              Finset.sum_le_sum_of_subset hsub
    have h1 : 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - w) z₁ := hord z₁ hz₁ rfl
    have h2 : 1 ≤ analyticOrderNatAt (fun ζ ↦ f ζ - w) z₂ := hord z₂ hz₂ hEq.symm
    omega
  · intro w hwE
    have ⟨hfin, _⟩ := finite_fiber_of_isProper hΩ_open hΩ_pre hf_diff hf_nonconst hf_proper hwE
    have hsum : ∑ z ∈ hfin.toFinset, analyticOrderNatAt (fun ζ ↦ f ζ - w) z = 1 := by
      rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact hdeg_all w hwE
    have hne : hfin.toFinset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      omega
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (hfin.mem_toFinset.mp hz).1, (hfin.mem_toFinset.mp hz).2⟩

/-- Under the hypotheses of `bijOn_of_multiplicityFiberCount_eq_one`, the inverse map
`Function.invFunOn f Ω` is complex differentiable on `E` and is a two-sided inverse to `f`
between `Ω` and `E`. -/
theorem differentiableOn_invFunOn_of_multiplicityFiberCount_eq_one {f : ℂ → ℂ} {Ω E : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hE_open : IsOpen E) (hE_conn : IsConnected E)
    (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_maps : MapsTo f Ω E)
    (hf_nonconst : ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, f z₁ ≠ f z₂)
    (hf_proper : ∀ K ⊆ E, IsCompact K → IsCompact (Ω ∩ f ⁻¹' K))
    {w₀ : ℂ} (hw₀ : w₀ ∈ E)
    (hdeg : multiplicityFiberCount f Ω w₀ = 1) :
    DifferentiableOn ℂ (Function.invFunOn f Ω) E ∧
      LeftInvOn (Function.invFunOn f Ω) f Ω ∧
      RightInvOn (Function.invFunOn f Ω) f E := by
  have hbij : BijOn f Ω E :=
    bijOn_of_multiplicityFiberCount_eq_one hΩ_open hΩ_pre hE_open hE_conn hf_diff hf_maps
      hf_nonconst hf_proper hw₀ hdeg
  refine ⟨?_, hbij.injOn.leftInvOn_invFunOn, hbij.surjOn.rightInvOn_invFunOn⟩
  rw [← hbij.image_eq]
  exact hf_diff.invFunOn hΩ_open hbij.injOn

end

end PaperLib.Analysis.Complex
