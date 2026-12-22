module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.BrouwerDegree.Prod
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Mawhin Finite-Dimensional Reduction Continuation Theorem

This module defines the range projection `FixedPoint.MawhinContinuation.rangeProj` for bounded
idempotent projections with finite-dimensional range and proves the infinite-dimensional Mawhin
continuation theorem `FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy` on
arbitrary bounded open sets of real normed spaces without completeness, convexity, or
projection-invariance assumptions, together with continuous-linear-equivalence and regular-value
determinant-sum corollaries and concrete positive and sharpness witnesses.

## Main declarations

- `FixedPoint.MawhinContinuation.rangeProj`, `FixedPoint.MawhinContinuation.rangeProj_def`,
  `FixedPoint.MawhinContinuation.rangeProj_apply`,
  `FixedPoint.MawhinContinuation.rangeProj_apply_val`,
  `FixedPoint.MawhinContinuation.rangeProj_coe`: codomain-restricted projection onto
  `LinearMap.range P.toLinearMap`.
- `FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy`: Mawhin continuation theorem
  on a bounded open set `Ω` in an arbitrary real normed space `E` for a compact homotopy
  `H : ℝ × E → E` avoiding fixed points on `[0, 1] × frontier Ω` with
  `H(0, closure Ω) ⊆ range P`.
- `FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_equiv`,
  `FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular`: ergonomic equivalence
  and regular-value determinant-sum formulations.
- `FixedPoint.MawhinContinuation.exists_witness_mawhinHomotopy_continuousMap`,
  `FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_zero_degree`,
  `FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_without_boundary`: positive
  infinite-dimensional witness on `C([0, 1], ℝ)` and sharpness counterexamples omitting nonzero
  degree or boundary non-vanishing.

## References

* Nolbert Morales, Edward A. Turner, *Generalized Quasispecies Model with Time Delays and
  Periodic Fluctuations in Replication*, arXiv:2508.12424 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace FixedPoint.MawhinContinuation

open Filter Metric Module Set TauCeti Topology

section RangeProjection

/-- The codomain-restricted continuous linear projection onto `LinearMap.range P.toLinearMap`
associated with a bounded idempotent linear operator `P : E →L[ℝ] E`. -/
@[expose]
def rangeProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) : E →L[ℝ] LinearMap.range P.toLinearMap :=
  P.codRestrict (LinearMap.range P.toLinearMap) fun x ↦ ⟨P x, hP x⟩

/-- Definitional equality expanding `rangeProj`. -/
lemma rangeProj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) :
    rangeProj P hP = P.codRestrict (LinearMap.range P.toLinearMap) fun x ↦ ⟨P x, hP x⟩ := rfl

/-- Applying `rangeProj` yields the element `⟨P x, ⟨x, rfl⟩⟩` in `LinearMap.range P.toLinearMap`. -/
lemma rangeProj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) (x : E) :
    rangeProj P hP x = ⟨P x, ⟨x, rfl⟩⟩ := rfl

/-- Coercing `rangeProj P hP x` back to `E` recovers `P x`. -/
@[simp, grind =]
lemma rangeProj_apply_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) (x : E) : (rangeProj P hP x : E) = P x := rfl

/-- `rangeProj P hP` acts as the identity on elements of `LinearMap.range P.toLinearMap`. -/
@[simp, grind =]
lemma rangeProj_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) (u : LinearMap.range P.toLinearMap) :
    rangeProj P hP u.val = u := by
  ext; rcases u.property with ⟨x, hx⟩; change P u.val = u.val; rw [← hx]; exact hP x

end RangeProjection

section MawhinContinuation

private lemma val_mem_closure_of_mem_closure_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y} (hg : Continuous g)
    {Ω : Set Y} {x : X} (hx : x ∈ closure (g ⁻¹' Ω)) :
    g x ∈ closure Ω :=
  closure_mono (image_preimage_subset g Ω)
    (image_closure_subset_closure_image hg ⟨x, hx, rfl⟩)

private lemma exists_pos_norm_sub_le_on_frontier_homotopy {E : Type*}
    [NormedAddCommGroup E] {Ω : Set E}
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, δ ≤ ‖x - H (t, x)‖ := by
  by_contra! hnot
  choose t ht x hx hlt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨tstar, htstar, φ, hφ, ht_lim⟩ := isCompact_Icc.tendsto_subseq ht
  let K : Set E := closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))
  have hmemK : ∀ n : ℕ, H (t (φ n), x (φ n)) ∈ K := fun n ↦
    subset_closure (mem_image_of_mem H ⟨ht (φ n), frontier_subset_closure (hx (φ n))⟩)
  obtain ⟨ystar, -, ψ, hψ, hH_lim⟩ := hH_comp.tendsto_subseq hmemK
  have hdiff_lim : Tendsto (fun k ↦ x (φ (ψ k)) - H (t (φ (ψ k)), x (φ (ψ k)))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hlt (φ (ψ k))).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop)
  have hx_lim : Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 ystar) := by
    have hsum := hdiff_lim.add hH_lim; rw [zero_add] at hsum
    exact hsum.congr fun k ↦ sub_add_cancel _ _
  have hystar_fr : ystar ∈ frontier Ω :=
    isClosed_frontier.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hx (φ (ψ k)))
  have hpair_lim : Tendsto (fun k ↦ (t (φ (ψ k)), x (φ (ψ k)))) atTop
      (𝓝[(Icc (0 : ℝ) 1 ×ˢ closure Ω)] (tstar, ystar)) :=
    tendsto_nhdsWithin_iff.2 ⟨(ht_lim.comp hψ.tendsto_atTop).prodMk_nhds hx_lim,
      Eventually.of_forall fun k ↦ ⟨ht (φ (ψ k)), frontier_subset_closure (hx (φ (ψ k)))⟩⟩
  have hH_cont_lim : Tendsto (fun k ↦ H (t (φ (ψ k)), x (φ (ψ k)))) atTop (𝓝 (H (tstar, ystar))) :=
    (hH_cont (tstar, ystar) ⟨htstar, frontier_subset_closure hystar_fr⟩).tendsto.comp hpair_lim
  exact hH_bd tstar htstar ystar hystar_fr (tendsto_nhds_unique hH_cont_lim hH_lim)

private lemma apply_eq_of_mem_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) {x : E} (hx : x ∈ LinearMap.range P.toLinearMap) :
    P x = x := by
  rcases hx with ⟨y, hy⟩
  have hy' : P y = x := hy
  rw [← hy', hP y]

private lemma exists_tube_around_zero_locus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    (hdeg : brouwerDegree
      (fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP (H (0, u.val)))
      (Subtype.val ⁻¹' Ω) 0 ≠ 0) :
    ∃ (V₀ : Set (LinearMap.range P.toLinearMap)) (r : ℝ),
      0 < r ∧ IsOpen V₀ ∧ Bornology.IsBounded V₀ ∧ V₀ ⊆ Subtype.val ⁻¹' Ω ∧
      (∀ u ∈ closure (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)),
        u - rangeProj P hP (H (0, u.val)) = 0 → u ∈ V₀) ∧
      (∀ (u : LinearMap.range P.toLinearMap) (w : E),
        u ∈ closure V₀ → ‖w‖ ≤ r → u.val + w ∈ Ω) := by
  let E₀ := LinearMap.range P.toLinearMap
  let U₀ : Set E₀ := Subtype.val ⁻¹' Ω
  let f₀ : E₀ → E₀ := fun u ↦ u - rangeProj P hP (H (0, u.val))
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg
  let Z : Set E₀ := {u : E₀ | u.val ∈ closure Ω ∧ u.val = H (0, u.val)}
  have hZ_sub_U₀ : Z ⊆ U₀ := by
    intro u hu
    have hnot_fr : u.val ∉ frontier Ω := fun hfr ↦ hH_bd 0 ⟨le_rfl, zero_le_one⟩ u.val hfr hu.2.symm
    rw [hΩ_open.frontier_eq] at hnot_fr
    by_contra huU₀
    exact hnot_fr ⟨hu.1, huU₀⟩
  have hu₀_Z : u₀ ∈ Z := by
    refine ⟨subset_closure hu₀_mem, ?_⟩
    have hval : (u₀ : E) = P (H (0, u₀.val)) := by
      have := congrArg Subtype.val (sub_eq_zero.1 hu₀_eq)
      simpa using this
    exact hval.trans (apply_eq_of_mem_range P hP (hH_zero_range u₀.val (subset_closure hu₀_mem)))
  have hZ_ne : Z.Nonempty := ⟨u₀, hu₀_Z⟩
  have hZ_bdd : Bornology.IsBounded Z := by
    obtain ⟨C, hC⟩ := hΩ_bdd.closure.subset_closedBall 0
    exact isBounded_iff_forall_norm_le.2 ⟨C, fun u hu ↦ mem_closedBall_zero_iff.1 (hC hu.1)⟩
  have hZ_closed : IsClosed Z := by
    have hdiff_cont :
        ContinuousOn (fun u : E₀ ↦ u.val - H (0, u.val)) (Subtype.val ⁻¹' closure Ω) :=
      continuous_subtypeVal.continuousOn.sub
        (hH_cont.comp (continuousOn_const.prodMk continuous_subtypeVal.continuousOn)
          fun u hu ↦ ⟨⟨le_rfl, zero_le_one⟩, hu⟩)
    have hZ_eq : Z = (Subtype.val ⁻¹' closure Ω : Set E₀) ∩
        (fun u : E₀ ↦ u.val - H (0, u.val)) ⁻¹' {0} := by ext u; simp [Z, sub_eq_zero]
    rw [hZ_eq]
    exact hdiff_cont.preimage_isClosed_of_isClosed
      (isClosed_closure.preimage continuous_subtypeVal) isClosed_singleton
  have hZ_comp : IsCompact Z := Metric.isCompact_of_isClosed_isBounded hZ_closed hZ_bdd
  have hball_exists : ∀ z : E₀, ∃ ρ : ℝ, 0 < ρ ∧ (z ∈ Z → Metric.ball z.val (2 * ρ) ⊆ Ω) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hΩ_open z.val (hZ_sub_U₀ hz)
      exact ⟨ρ / 2, half_pos hρ, fun _ ↦ by simpa [two_mul] using hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hz⟩
  choose ρ hρ_pos hρ_sub using hball_exists
  obtain ⟨t_set, ht_sub_Z, ht_fin, ht⟩ := hZ_comp.elim_finite_subcover_image
    (c := fun z : E₀ ↦ Metric.ball z (ρ z)) (fun _ _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion₂.2 ⟨z, hz, mem_ball_self (hρ_pos z)⟩
  let t : Finset E₀ := ht_fin.toFinset
  have ht_cov : Z ⊆ ⋃ i ∈ t, Metric.ball i (ρ i) := fun z hz ↦ by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨i, ht_fin.mem_toFinset.2 hi, hzi⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hz⟩ := hZ_ne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.1 (ht_cov hz)
    exact ⟨i, hi⟩
  let R : ℝ := t.inf' ht_ne ρ
  have hR_pos : 0 < R := (Finset.lt_inf'_iff ht_ne).2 fun i _ ↦ hρ_pos i
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  let V₀ : Set E₀ := ⋃ z ∈ Z, Metric.ball z r
  have hV₀_bdd : Bornology.IsBounded V₀ := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hZ_bdd
    refine isBounded_iff_forall_norm_le.2 ⟨C + r, fun u hu ↦ ?_⟩
    obtain ⟨z, hz, huz⟩ := mem_iUnion₂.1 hu
    have hd : ‖u - z‖ < r := by simpa [dist_eq_norm] using mem_ball.1 huz
    calc ‖u‖ = ‖(u - z) + z‖ := by abel_nf
      _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ C + r := by linarith [hC z hz]
  have hcl_V₀ : ∀ u ∈ closure V₀, ∃ z ∈ Z, dist u z ≤ r := by
    intro u hu
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hu
    have hzseq : ∀ k, ∃ z ∈ Z, dist (seq k) z < r := fun k ↦ by
      obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.1 (hseq_mem k)
      exact ⟨z, hz, mem_ball.1 hmem⟩
    choose zseq hzseq_mem hzseq_lt using hzseq
    obtain ⟨z, hzZ, φ, hφ, hz_lim⟩ := hZ_comp.tendsto_subseq hzseq_mem
    exact ⟨z, hzZ, le_of_tendsto ((hseq_lim.comp hφ.tendsto_atTop).dist hz_lim)
      (Eventually.of_forall fun k ↦ (hzseq_lt (φ k)).le)⟩
  have htube : ∀ (u : E₀) (w : E), u ∈ closure V₀ → ‖w‖ ≤ r → u.val + w ∈ Ω := by
    intro u w hu hw
    obtain ⟨z, hzZ, huz⟩ := hcl_V₀ u hu
    obtain ⟨i, hi_mem, hzi⟩ := mem_iUnion₂.1 (ht_cov hzZ)
    have hR_le : R ≤ ρ i := Finset.inf'_le ρ hi_mem
    have hdist : dist (u.val + w) i.val < 2 * ρ i := by
      calc dist (u.val + w) i.val ≤ dist (u.val + w) u.val + dist u.val i.val := dist_triangle _ _ _
        _ ≤ ‖w‖ + (dist u.val z.val + dist z.val i.val) := by
          rw [dist_eq_norm (u.val + w) u.val, add_sub_cancel_left]
          exact add_le_add le_rfl (dist_triangle _ _ _)
        _ ≤ r + (r + dist z i) := add_le_add hw (add_le_add huz le_rfl)
        _ < r + (r + ρ i) := by gcongr; exact mem_ball.1 hzi
        _ ≤ 2 / 3 * ρ i + ρ i := by dsimp only [r]; linarith
        _ < 2 * ρ i := by linarith [hρ_pos i]
    exact hρ_sub i (ht_sub_Z (ht_fin.mem_toFinset.1 hi_mem)) hdist
  refine ⟨V₀, r, hr_pos, isOpen_biUnion fun _ _ ↦ isOpen_ball, hV₀_bdd, fun u hu ↦ ?_,
    fun u hu hfu ↦ ?_, htube⟩
  · simpa using htube u 0 (subset_closure hu) (by simp [hr_pos.le])
  · have hu_cl : u.val ∈ closure Ω :=
      val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hu
    have hval : (u : E) = P (H (0, u.val)) := by
      have := congrArg Subtype.val (sub_eq_zero.1 hfu); simpa using this
    exact mem_iUnion₂.2 ⟨u, ⟨hu_cl,
      hval.trans (apply_eq_of_mem_range P hP (hH_zero_range u.val hu_cl))⟩, mem_ball_self hr_pos⟩

private lemma isBounded_preimage_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) :
    Bornology.IsBounded (Subtype.val ⁻¹' Ω : Set S) := by
  obtain ⟨C, hC⟩ := hΩ_bdd.subset_closedBall 0
  exact isBounded_iff_forall_norm_le.2 ⟨C, fun z hz ↦ mem_closedBall_zero_iff.1 (hC hz)⟩

private lemma continuousOn_sub_proj_H {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) {F : Submodule ℝ E} (hF_le : LinearMap.range P.toLinearMap ≤ F)
    {Ω : Set E} {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω)) :
    ContinuousOn (fun z : F ↦ z - ⟨P (H (0, z.val)), hF_le ⟨H (0, z.val), rfl⟩⟩)
      (closure (Subtype.val ⁻¹' Ω : Set F)) := by
  refine continuousOn_id.sub ?_
  have hH_sub : ContinuousOn (fun z : F ↦ P (H (0, z.val))) (closure (Subtype.val ⁻¹' Ω : Set F)) :=
    P.continuous.comp_continuousOn <|
      hH_cont.comp (continuousOn_const.prodMk continuous_subtypeVal.continuousOn) fun z hz ↦
        ⟨⟨le_rfl, zero_le_one⟩, val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hz⟩
  rw [continuousOn_iff_continuous_domRestrict] at hH_sub ⊢
  exact hH_sub.subtype_mk _

private lemma brouwerDegree_sub_range_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    {F : Submodule ℝ E} [FiniteDimensional ℝ F] (hF_le : LinearMap.range P.toLinearMap ≤ F)
    {V₀ : Set (LinearMap.range P.toLinearMap)} {r : ℝ} (hr : 0 < r)
    (hV₀_open : IsOpen V₀) (hV₀_bdd : Bornology.IsBounded V₀)
    (hV₀_sub : V₀ ⊆ Subtype.val ⁻¹' Ω)
    (hZ_V₀ : ∀ u ∈ closure (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)),
      u - rangeProj P hP (H (0, u.val)) = 0 → u ∈ V₀)
    (htube : ∀ (u : LinearMap.range P.toLinearMap) (w : E),
      u ∈ closure V₀ → ‖w‖ ≤ r → u.val + w ∈ Ω) :
    brouwerDegree (fun z : F ↦ z - ⟨P (H (0, z.val)), hF_le ⟨H (0, z.val), rfl⟩⟩)
        (Subtype.val ⁻¹' Ω) 0 =
      brouwerDegree (fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP (H (0, u.val)))
        (Subtype.val ⁻¹' Ω) 0 := by
  let E₀ := LinearMap.range P.toLinearMap
  let W : Submodule ℝ E := F ⊓ LinearMap.ker P.toLinearMap
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : W ≤ F))
      (Submodule.inclusion_injective _)
  let e : (E₀ × W) ≃L[ℝ] F :=
    { toFun := fun p ↦ ⟨p.1.val + p.2.val, F.add_mem (hF_le p.1.property) p.2.property.1⟩
      invFun := fun z ↦
        (rangeProj P hP z.val,
          ⟨z.val - P z.val, F.sub_mem z.property (hF_le ⟨z.val, rfl⟩),
            by simp [LinearMap.mem_ker, hP]⟩)
      map_add' := fun _ _ ↦ by ext; simp; abel
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun ⟨u, w⟩ ↦ by
        have hwP : P w.val = 0 := w.property.2
        have hsum : P (u.val + w.val) = u.val := by
          rw [map_add, hwP, add_zero, apply_eq_of_mem_range P hP u.property]
        ext <;> simp [hsum, hwP]
      right_inv := fun z ↦ by ext; simp
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_fst).add
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((rangeProj P hP).continuous.comp continuous_subtypeVal).prodMk
          ((continuous_subtypeVal.sub (P.continuous.comp continuous_subtypeVal)).subtype_mk _) }
  let U₀ : Set E₀ := Subtype.val ⁻¹' Ω
  let U_F : Set F := Subtype.val ⁻¹' Ω
  let f₀ : E₀ → E₀ := fun u ↦ u - rangeProj P hP (H (0, u.val))
  let f_F : F → F := fun z ↦ z - ⟨P (H (0, z.val)), hF_le ⟨H (0, z.val), rfl⟩⟩
  let D₀ : Set (E₀ × W) := V₀ ×ˢ Metric.ball (0 : W) r
  have hU_F_open : IsOpen U_F := hΩ_open.preimage continuous_subtypeVal
  have hD₀_open : IsOpen D₀ := hV₀_open.prod isOpen_ball
  have heD₀_sub : e '' D₀ ⊆ U_F := by
    rintro z ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact htube u w.val (subset_closure hu) (mem_ball_zero_iff.1 hw).le
  have hf_F_cont : ContinuousOn f_F (closure U_F) := continuousOn_sub_proj_H P hF_le hH_cont
  have hf_F_zeros : ∀ z ∈ closure U_F, f_F z = 0 → z ∈ e '' D₀ := by
    intro z hz hfz
    have hz_cl : z.val ∈ closure Ω :=
      val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hz
    have hval : z.val = P (H (0, z.val)) := by
      have := congrArg Subtype.val (sub_eq_zero.1 hfz)
      simpa [f_F] using this
    have hz_eq : z.val = H (0, z.val) :=
      hval.trans (apply_eq_of_mem_range P hP (hH_zero_range z.val hz_cl))
    have hz_nfr : z.val ∉ frontier Ω := fun hfr ↦ hH_bd 0 ⟨le_rfl, zero_le_one⟩ z.val hfr hz_eq.symm
    have hz_Ω : z.val ∈ Ω := by
      rw [hΩ_open.frontier_eq] at hz_nfr
      by_contra hnot
      exact hz_nfr ⟨hz_cl, hnot⟩
    let u : E₀ := rangeProj P hP z.val
    have hu_val : u.val = z.val := by
      change P z.val = z.val
      exact apply_eq_of_mem_range P hP (hz_eq ▸ hH_zero_range z.val hz_cl)
    have hu_zero : f₀ u = 0 := by
      apply Subtype.ext
      change u.val - P (H (0, u.val)) = 0
      rw [hu_val, ← hval]
      exact sub_self z.val
    refine ⟨(u, 0), ⟨hZ_V₀ u (subset_closure (by change u.val ∈ Ω; rwa [hu_val])) hu_zero,
      mem_ball_self hr⟩, Subtype.ext (by change u.val + (0 : E) = z.val; rw [add_zero, hu_val])⟩
  have hdeg1 : brouwerDegree f_F (e '' D₀) 0 = brouwerDegree f_F U_F 0 :=
    brouwerDegree_subset_of_zeros_subset (e.toHomeomorph.isOpen_image.2 hD₀_open) hU_F_open
      heD₀_sub (isBounded_preimage_val F hΩ_bdd) hf_F_cont hf_F_zeros
  let g_prod : E₀ × W → E₀ × W := fun p ↦ (p.1 - rangeProj P hP (H (0, p.1.val + p.2.val)), p.2)
  have hconj : e.symm ∘ f_F ∘ (e.symm).symm = g_prod := by
    ext1 ⟨u, w⟩
    have hsub : (e (e.symm (f_F (e (u, w)))) : E) = (e (g_prod (u, w)) : E) := by
      rw [e.apply_symm_apply]
      change (u.val + w.val) - P (H (0, u.val + w.val)) =
        (u.val - P (H (0, u.val + w.val))) + w.val
      abel
    exact e.injective (Subtype.ext hsub)
  have he_img : e.symm '' (e '' D₀) = D₀ := by ext p; simp
  have hdeg2 : brouwerDegree g_prod D₀ 0 = brouwerDegree f_F (e '' D₀) 0 := by
    have hc := brouwerDegree_conj_continuousLinearEquiv e.symm f_F (e '' D₀) 0
    rwa [map_zero, he_img, hconj] at hc
  let G : ℝ × (E₀ × W) → E₀ × W :=
    fun sp ↦ (sp.2.1 - rangeProj P hP (H (0, sp.2.1.val + (1 - sp.1) • sp.2.2.val)), sp.2.2)
  have hG_mem : ∀ sp ∈ Icc (0 : ℝ) 1 ×ˢ closure D₀,
      (0, sp.2.1.val + (1 - sp.1) • sp.2.2.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω := by
    rintro ⟨s, u, w⟩ ⟨hs, hcl⟩; rw [closure_prod_eq] at hcl
    have hwn : ‖(1 - s) • w.val‖ ≤ r := by
      have hw_le : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hcl.2)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans hw_le
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure (htube u ((1 - s) • w.val) hcl.1 hwn)⟩
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ closure D₀) := by
    have harg : Continuous (fun sp : ℝ × (E₀ × W) ↦
        ((0 : ℝ), sp.2.1.val + (1 - sp.1) • sp.2.2.val)) := continuous_const.prodMk <|
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).smul
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
    exact ((continuous_fst.comp continuous_snd).continuousOn.sub
      ((rangeProj P hP).continuous.comp_continuousOn
        (hH_cont.comp harg.continuousOn hG_mem))).prodMk
        (continuous_snd.comp continuous_snd).continuousOn
  have hG_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier D₀, G (s, p) ≠ 0 := by
    rintro s _ ⟨u, w⟩ hp hzero
    have hw0 : w = 0 := congrArg Prod.snd hzero; subst hw0
    have hfr_u : u ∈ frontier V₀ := by
      rw [frontier_prod_eq] at hp
      rcases hp with ⟨_, h0fr⟩ | ⟨hufr, _⟩
      · have h0fr' : (0 : W) ∈ frontier (Metric.ball (0 : W) r) := h0fr
        have hnot : (0 : W) ∉ interior (Metric.ball (0 : W) r) := h0fr'.2
        rw [isOpen_ball.interior_eq] at hnot; exact absurd (mem_ball_self hr) hnot
      · exact hufr
    have hu_Ω : u.val ∈ Ω := by simpa using htube u 0 hfr_u.1 (by simp [hr.le])
    have hu_zero : f₀ u = 0 := by have := congrArg Prod.fst hzero; simpa [G, f₀] using this
    exact hfr_u.2 (by rw [hV₀_open.interior_eq]; exact hZ_V₀ u (subset_closure hu_Ω) hu_zero)
  have hdeg3 : brouwerDegree g_prod D₀ 0 = brouwerDegree (Prod.map f₀ id) D₀ 0 := by
    have hhom := brouwerDegree_eq_of_homotopyOn hD₀_open (hV₀_bdd.prod isBounded_ball) hG_cont hG_ne
    have h0 : (fun p : E₀ × W ↦ G (0, p)) = g_prod := by ext p <;> simp [G, g_prod]
    have h1 : (fun p : E₀ × W ↦ G (1, p)) = Prod.map f₀ id := by ext p <;> simp [G, f₀, Prod.map]
    rwa [h0, h1] at hhom
  have hf₀_cont : ContinuousOn f₀ (closure U₀) := continuousOn_id.sub
    ((rangeProj P hP).continuous.comp_continuousOn <|
      hH_cont.comp (continuousOn_const.prodMk continuous_subtypeVal.continuousOn) fun u hu ↦
        ⟨⟨le_rfl, zero_le_one⟩, val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hu⟩)
  have hV₀_fr : (0 : E₀) ∉ f₀ '' frontier V₀ := fun ⟨u, hu, hfu⟩ ↦
    hu.2 (by rw [hV₀_open.interior_eq]; exact hZ_V₀ u (closure_mono hV₀_sub hu.1) hfu)
  have hdeg4 : brouwerDegree (Prod.map f₀ id) D₀ 0 = brouwerDegree f₀ V₀ 0 :=
    BrouwerDegree.Prod.brouwerDegree_prodMap_id hV₀_open hV₀_bdd hr
      (hf₀_cont.mono (closure_mono hV₀_sub)) hV₀_fr
  have hdeg5 : brouwerDegree f₀ V₀ 0 = brouwerDegree f₀ U₀ 0 :=
    brouwerDegree_subset_of_zeros_subset hV₀_open (hΩ_open.preimage continuous_subtypeVal)
      hV₀_sub (isBounded_preimage_val E₀ hΩ_bdd) hf₀_cont hZ_V₀
  rw [← hdeg1, ← hdeg2, hdeg3, hdeg4, hdeg5]

/-- **Mawhin Finite-Dimensional Reduction Continuation Theorem**: let `E` be an arbitrary real
normed space (no completeness or finite-dimensionality assumption on `E`), let `P : E →L[ℝ] E` be a
bounded idempotent linear projection (`P ∘ P = P`) with finite-dimensional range, and let
`Ω ⊆ E` be a bounded open set (no convexity or `P`-invariance assumption on `Ω`). Suppose
`H : ℝ × E → E` is continuous on `[0, 1] × closure Ω` with compact closure
`closure (H '' ([0, 1] × closure Ω))`, satisfies the boundary non-fixed-point condition
`H (t, x) ≠ x` for all `t ∈ [0, 1]` and `x ∈ frontier Ω`, and maps `{0} × closure Ω` into
`LinearMap.range P.toLinearMap`. If the finite-dimensional Brouwer degree
`brouwerDegree (fun u ↦ u - rangeProj P hP_idem (H (0, u.1))) (Subtype.val ⁻¹' Ω) 0 ≠ 0`, then
`H (1, ·)` has a fixed point `x ∈ Ω`. -/
theorem exists_fixedPt_of_mawhinHomotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP_idem : ∀ x, P (P x) = P x)
    [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    (hdeg : brouwerDegree
      (fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP_idem (H (0, u.val)))
      (Subtype.val ⁻¹' Ω) 0 ≠ 0) :
    ∃ x ∈ Ω, H (1, x) = x := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    exists_pos_norm_sub_le_on_frontier_homotopy hH_cont hH_comp hH_bd
  obtain ⟨V₀, r, hr_pos, hV₀_open, hV₀_bdd, hV₀_sub, hZ_V₀, htube⟩ :=
    exists_tube_around_zero_locus P hP_idem hΩ_open hΩ_bdd hH_cont hH_bd hH_zero_range hdeg
  let K : Set E := closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hH_comp
  have hex_approx : ∀ n : ℕ, ∃ x ∈ Ω, dist x (H (1, x)) ≤ min (δ / 2) (1 / ((n : ℝ) + 1)) := by
    classical
    intro n
    let ε : ℝ := min (δ / 2) (1 / ((n : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) Nat.one_div_pos_of_nat
    obtain ⟨s, ρ, hρ⟩ :=
      ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le
        ⟨(Subtype.val : K → E), continuous_subtypeVal⟩ hε_pos
    let T : Set E := Subtype.val '' (s : Set K)
    have hT_fin : T.Finite := s.finite_toSet.image _
    have : FiniteDimensional ℝ (Submodule.span ℝ T) := FiniteDimensional.span_of_finite ℝ hT_fin
    let F : Submodule ℝ E := LinearMap.range P.toLinearMap ⊔ Submodule.span ℝ T
    let Q : K → F := fun y ↦
      ⟨∑ᶠ k : s, ρ k y • ((k : K) : E), by
        simp only [finsum_eq_sum_of_fintype]
        exact F.sum_mem fun k _ ↦ F.smul_mem _ (Submodule.mem_sup_right
          (Submodule.subset_span ⟨k, k.property, rfl⟩))⟩
    have hQ_cont : Continuous Q := Continuous.subtype_mk (by
      simp only [finsum_eq_sum_of_fintype]; fun_prop) _
    let U_F : Set F := Subtype.val ⁻¹' Ω
    have hU_F_open : IsOpen U_F := hΩ_open.preimage continuous_subtypeVal
    have hfr_sub : ∀ z ∈ frontier U_F, z.val ∈ frontier Ω := fun z hz ↦
      ⟨val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hz.1, by
        rw [hΩ_open.interior_eq]; intro hzΩ
        exact hz.2 (by rw [hU_F_open.interior_eq]; exact hzΩ)⟩
    let f_F : F → F :=
      fun z ↦ z - ⟨P (H (0, z.val)), Submodule.mem_sup_left ⟨H (0, z.val), rfl⟩⟩
    let Q_H : ℝ × F → F := fun tz ↦
      if h : (tz.1, tz.2.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω then
        Q ⟨H (tz.1, tz.2.val), subset_closure (mem_image_of_mem H h)⟩
      else 0
    have hmem_prod : ∀ tz ∈ Icc (0 : ℝ) 1 ×ˢ closure U_F,
        (tz.1, tz.2.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω := fun ⟨_, z⟩ ⟨ht, hz⟩ ↦
      ⟨ht, val_mem_closure_of_mem_closure_preimage continuous_subtypeVal hz⟩
    have hQH_cont : ContinuousOn Q_H (Icc (0 : ℝ) 1 ×ˢ closure U_F) := by
      have hH_comp_sub : ContinuousOn (fun tz : ℝ × F ↦ H (tz.1, tz.2.val))
          (Icc (0 : ℝ) 1 ×ˢ closure U_F) := hH_cont.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn hmem_prod
      rw [continuousOn_iff_continuous_domRestrict] at hH_comp_sub ⊢
      have hQ_res : Continuous (fun p : ↥(Icc (0 : ℝ) 1 ×ˢ closure U_F) ↦
          Q ⟨H (p.val.1, p.val.2.val),
            subset_closure (mem_image_of_mem H (hmem_prod p.val p.property))⟩) :=
        hQ_cont.comp (hH_comp_sub.subtype_mk _)
      exact hQ_res.congr fun p ↦ by
        change _ = Q_H p.val; simp only [Q_H, hmem_prod p.val p.property, ↓reduceDIte]
    let G_F : ℝ × F → F := fun tz ↦ tz.2 - Q_H tz
    have hG_F_cont : ContinuousOn G_F (Icc (0 : ℝ) 1 ×ˢ closure U_F) :=
      continuousOn_snd.sub hQH_cont
    have hf_F_cont : ContinuousOn f_F (closure U_F) :=
      continuousOn_sub_proj_H P (le_sup_left : LinearMap.range P.toLinearMap ≤ F) hH_cont
    have hlt_rouche : ∀ z ∈ frontier U_F, ‖G_F (0, z) - f_F z‖ < ‖f_F z - 0‖ := by
      intro z hz
      have hz_fr : z.val ∈ frontier Ω := hfr_sub z hz
      have hz_mem : ((0 : ℝ), z.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω :=
        ⟨⟨le_rfl, zero_le_one⟩, frontier_subset_closure hz_fr⟩
      have hP_eq : P (H (0, z.val)) = H (0, z.val) :=
        apply_eq_of_mem_range P hP_idem (hH_zero_range z.val (frontier_subset_closure hz_fr))
      have hdiff_eq : (G_F (0, z) - f_F z : E) =
          H (0, z.val) - (Q ⟨H (0, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩ : E) := by
        have hQH_val : Q_H (0, z) =
            Q ⟨H (0, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩ := by
          dsimp only [Q_H]; exact dite_eq_left hz_mem
        change (z.val - (Q_H (0, z) : E)) - (z.val - P (H (0, z.val))) = _
        rw [hQH_val, hP_eq]; abel
      have hnorm_lhs : ‖G_F (0, z) - f_F z‖ ≤ ε := by
        change ‖(G_F (0, z) - f_F z : E)‖ ≤ ε; rw [hdiff_eq, ← dist_eq_norm, dist_comm]
        exact hρ ⟨H (0, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩
      have hnorm_rhs : δ ≤ ‖f_F z - 0‖ := by
        rw [sub_zero]; change δ ≤ ‖z.val - P (H (0, z.val))‖; rw [hP_eq]
        exact hδ_le 0 ⟨le_rfl, zero_le_one⟩ z.val hz_fr
      calc ‖G_F (0, z) - f_F z‖ ≤ ε := hnorm_lhs
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := half_lt_self hδ_pos
        _ ≤ ‖f_F z - 0‖ := hnorm_rhs
    have hdeg_rouche : brouwerDegree f_F U_F 0 = brouwerDegree (fun z ↦ G_F (0, z)) U_F 0 :=
      brouwerDegree_eq_of_norm_sub_lt hU_F_open (isBounded_preimage_val F hΩ_bdd) hf_F_cont
        (hG_F_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz ↦ ⟨⟨le_rfl, zero_le_one⟩, hz⟩) hlt_rouche
    have hG_F_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier U_F, G_F (t, z) ≠ 0 := by
      intro t ht z hz hzero
      have hz_fr : z.val ∈ frontier Ω := hfr_sub z hz
      have htz_mem : (t, z.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω := ⟨ht, frontier_subset_closure hz_fr⟩
      have hQH_val : Q_H (t, z) =
          Q ⟨H (t, z.val), subset_closure (mem_image_of_mem H htz_mem)⟩ := by
        dsimp only [Q_H]; exact dite_eq_left htz_mem
      have hz_eq : z.val = (Q ⟨H (t, z.val), subset_closure (mem_image_of_mem H htz_mem)⟩ : E) := by
        have hval := congrArg Subtype.val (sub_eq_zero.1 hzero)
        change z.val = (Q_H (t, z) : E) at hval; rwa [hQH_val] at hval
      have hdist : dist z.val (H (t, z.val)) ≤ ε := by
        nth_rw 1 [hz_eq]; exact hρ ⟨H (t, z.val), subset_closure (mem_image_of_mem H htz_mem)⟩
      have hle : δ ≤ ‖z.val - H (t, z.val)‖ := hδ_le t ht z.val hz_fr
      rw [← dist_eq_norm] at hle; linarith [hdist.trans (min_le_left (δ / 2) (1 / ((n : ℝ) + 1)))]
    have hdeg_hom : brouwerDegree (fun z ↦ G_F (0, z)) U_F 0 =
        brouwerDegree (fun z ↦ G_F (1, z)) U_F 0 :=
      brouwerDegree_eq_of_homotopyOn hU_F_open (isBounded_preimage_val F hΩ_bdd) hG_F_cont hG_F_bd
    have hdeg_F_ne : brouwerDegree f_F U_F 0 ≠ 0 := by
      rwa [brouwerDegree_sub_range_eq P hP_idem hΩ_open hΩ_bdd hH_cont hH_bd
        hH_zero_range (le_sup_left : LinearMap.range P.toLinearMap ≤ F) hr_pos hV₀_open
        hV₀_bdd hV₀_sub hZ_V₀ htube]
    have hdeg_one_ne : brouwerDegree (fun z ↦ G_F (1, z)) U_F 0 ≠ 0 := by
      rwa [← hdeg_hom, ← hdeg_rouche]
    obtain ⟨z, hzU, hz0⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_one_ne
    have hz_mem : ((1 : ℝ), z.val) ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω :=
      ⟨⟨zero_le_one, le_rfl⟩, subset_closure hzU⟩
    have hQH_val : Q_H (1, z) =
        Q ⟨H (1, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩ := by
      dsimp only [Q_H]; exact dite_eq_left hz_mem
    have hz_eq : z.val = (Q ⟨H (1, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩ : E) := by
      have hval := congrArg Subtype.val (sub_eq_zero.1 hz0)
      change z.val = (Q_H (1, z) : E) at hval; rwa [hQH_val] at hval
    refine ⟨z.val, hzU, ?_⟩
    nth_rw 1 [hz_eq]; exact hρ ⟨H (1, z.val), subset_closure (mem_image_of_mem H hz_mem)⟩
  choose x hx_mem hx_dist using hex_approx
  have hy_memK : ∀ n : ℕ, H (1, x n) ∈ K := fun n ↦
    subset_closure (mem_image_of_mem H ⟨⟨zero_le_one, le_rfl⟩, subset_closure (hx_mem n)⟩)
  obtain ⟨xstar, -, φ, hφ, hx_lim_H⟩ := hH_comp.tendsto_subseq hy_memK
  have hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xstar) := by
    refine hx_lim_H.congr_dist ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_comm _ _).trans_le ((hx_dist (φ k)).trans (min_le_right _ _))) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hxstar_cl : xstar ∈ closure Ω := isClosed_closure.mem_of_tendsto hx_lim
    (Eventually.of_forall fun k ↦ subset_closure (hx_mem (φ k)))
  have hpair_lim : Tendsto (fun k ↦ ((1 : ℝ), x (φ k))) atTop
      (𝓝[(Icc (0 : ℝ) 1 ×ˢ closure Ω)] ((1 : ℝ), xstar)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hx_lim,
      Eventually.of_forall fun k ↦ ⟨⟨zero_le_one, le_rfl⟩, subset_closure (hx_mem (φ k))⟩⟩
  have hH_cont_lim : Tendsto (fun k ↦ H (1, x (φ k))) atTop (𝓝 (H (1, xstar))) :=
    (hH_cont (1, xstar) ⟨⟨zero_le_one, le_rfl⟩, hxstar_cl⟩).tendsto.comp hpair_lim
  have hfix : H (1, xstar) = xstar := tendsto_nhds_unique hH_cont_lim hx_lim_H
  have hnfr : xstar ∉ frontier Ω := fun hfr ↦ hH_bd 1 ⟨zero_le_one, le_rfl⟩ xstar hfr hfix
  rw [hΩ_open.frontier_eq] at hnfr
  exact ⟨xstar, by by_contra hxnot; exact hnfr ⟨hxstar_cl, hxnot⟩, hfix⟩

/-- **Coordinate-equivalence form of the Mawhin continuation theorem**: given an explicit
continuous linear equivalence `e : F₀ ≃L[ℝ] LinearMap.range P.toLinearMap` (for example with
`F₀ = ℝ × ℝ` or `F₀ = EuclideanSpace ℝ (Fin d)`),
`FiniteDimensional ℝ (LinearMap.range P.toLinearMap)` is inferred automatically from
`[FiniteDimensional ℝ F₀]`, and it suffices that the transported Brouwer degree on
`{y : F₀ | (e y).1 ∈ Ω}` of `y ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).1)))` at `0` be
nonzero. -/
theorem exists_fixedPt_of_mawhinHomotopy_equiv {E F₀ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    (P : E →L[ℝ] E) (hP_idem : ∀ x, P (P x) = P x)
    (e : F₀ ≃L[ℝ] LinearMap.range P.toLinearMap)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    (hdeg : brouwerDegree (fun y : F₀ ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).val))))
      {y : F₀ | (e y).val ∈ Ω} 0 ≠ 0) :
    ∃ x ∈ Ω, H (1, x) = x := by
  have : FiniteDimensional ℝ (LinearMap.range P.toLinearMap) :=
    e.toLinearEquiv.finiteDimensional
  have himg : e '' {y : F₀ | (e y).val ∈ Ω} =
      (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)) := by
    ext u
    simp only [mem_image, Set.mem_ofPred_eq, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hu; exact ⟨e.symm u, by simpa using hu, e.apply_symm_apply u⟩
  have hconj : e ∘ (fun y : F₀ ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).val)))) ∘ e.symm =
      fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP_idem (H (0, u.val)) := by
    ext u
    simp [map_sub, e.apply_symm_apply]
  have hdeg' : brouwerDegree
      (fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP_idem (H (0, u.val)))
      (Subtype.val ⁻¹' Ω) 0 ≠ 0 := by
    have hc := brouwerDegree_conj_continuousLinearEquiv e
      (fun y : F₀ ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).val))))
      {y : F₀ | (e y).val ∈ Ω} 0
    rw [map_zero, himg, hconj] at hc
    rwa [hc]
  exact exists_fixedPt_of_mawhinHomotopy P hP_idem hΩ_open hΩ_bdd hH_cont hH_comp hH_bd
    hH_zero_range hdeg'

private lemma brouwerDegree_eq_sum_sign_det_of_mawhinRegular {E F₀ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    (P : E →L[ℝ] E) (hP_idem : ∀ x, P (P x) = P x)
    (e : F₀ ≃L[ℝ] LinearMap.range P.toLinearMap)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    {zeros : Finset F₀} {f₀' : F₀ → F₀ →L[ℝ] F₀}
    (hzeros : ∀ y : F₀, y ∈ zeros ↔
      (e y).val ∈ Ω ∧ y - e.symm (rangeProj P hP_idem (H (0, (e y).val))) = 0)
    (hf₀_deriv : ∀ y ∈ zeros,
      HasFDerivAt (fun z : F₀ ↦ z - e.symm (rangeProj P hP_idem (H (0, (e z).val)))) (f₀' y) y)
    (hf₀_det : ∀ y ∈ zeros, (f₀' y).det ≠ 0) :
    brouwerDegree (fun y : F₀ ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).val))))
        {y : F₀ | (e y).val ∈ Ω} 0 =
      ∑ y ∈ zeros, (SignType.sign (f₀' y).det : ℤ) ∧
    @brouwerDegree (LinearMap.range P.toLinearMap) _ _ e.toLinearEquiv.finiteDimensional
        (fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP_idem (H (0, u.val)))
        (Subtype.val ⁻¹' Ω) 0 =
      ∑ y ∈ zeros, (SignType.sign (f₀' y).det : ℤ) := by
  let U₀ : Set F₀ := {y : F₀ | (e y).val ∈ Ω}
  let f₀ : F₀ → F₀ := fun y ↦ y - e.symm (rangeProj P hP_idem (H (0, (e y).val)))
  have hval_e : Continuous (fun y : F₀ ↦ (e y).val) := continuous_subtypeVal.comp e.continuous
  have hU₀_open : IsOpen U₀ := hΩ_open.preimage hval_e
  have hU₀_bdd : Bornology.IsBounded U₀ := by
    obtain ⟨C, hC⟩ := hΩ_bdd.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.2
      ⟨‖(e.symm : LinearMap.range P.toLinearMap →L[ℝ] F₀)‖ * C, fun y hy ↦ ?_⟩
    calc ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : LinearMap.range P.toLinearMap →L[ℝ] F₀)‖ * ‖e y‖ :=
        (e.symm : LinearMap.range P.toLinearMap →L[ℝ] F₀).le_opNorm (e y)
      _ ≤ ‖(e.symm : LinearMap.range P.toLinearMap →L[ℝ] F₀)‖ * C :=
        mul_le_mul_of_nonneg_left
          (by change ‖(e y : E)‖ ≤ C; exact mem_closedBall_zero_iff.1 (hC hy))
          (norm_nonneg (e.symm : LinearMap.range P.toLinearMap →L[ℝ] F₀))
  have hf₀_cont : ContinuousOn f₀ (closure U₀) := continuousOn_id.sub
    (e.symm.continuous.comp_continuousOn <| (rangeProj P hP_idem).continuous.comp_continuousOn <|
      hH_cont.comp (continuousOn_const.prodMk hval_e.continuousOn) fun y hy ↦
        ⟨⟨le_rfl, zero_le_one⟩, val_mem_closure_of_mem_closure_preimage hval_e hy⟩)
  have hf₀_fr : (0 : F₀) ∉ f₀ '' frontier U₀ := by
    rintro ⟨y, hy, hfy⟩
    have hy_cl : (e y).val ∈ closure Ω := val_mem_closure_of_mem_closure_preimage hval_e hy.1
    have hy_not_int : y ∉ interior U₀ := hy.2
    rw [hU₀_open.interior_eq] at hy_not_int
    have heq : H (0, (e y).val) = (e y).val := by
      have hsub := congrArg (fun z : F₀ ↦ (e z).val) (sub_eq_zero.1 hfy)
      simpa [apply_eq_of_mem_range P hP_idem (hH_zero_range (e y).val hy_cl)] using hsub.symm
    exact hH_bd 0 ⟨le_rfl, zero_le_one⟩ (e y).val (hΩ_open.frontier_eq ▸ ⟨hy_cl, hy_not_int⟩) heq
  have hderiv' : ∀ y ∈ U₀, f₀ y = 0 → HasFDerivAt f₀ (f₀' y) y :=
    fun y hy hfy ↦ hf₀_deriv y ((hzeros y).2 ⟨hy, hfy⟩)
  have hdet' : ∀ y ∈ U₀, f₀ y = 0 → (f₀' y).det ≠ 0 :=
    fun y hy hfy ↦ hf₀_det y ((hzeros y).2 ⟨hy, hfy⟩)
  have hdeg_eq := brouwerDegree_eq_sum_sign_det hU₀_open hU₀_bdd hf₀_cont hf₀_fr hderiv' hdet'
  have hfin_eq :
      (finite_zeros_of_hasFDerivAt hU₀_open hU₀_bdd hf₀_cont hf₀_fr hderiv' hdet').toFinset =
        zeros := by ext y; rw [Finite.mem_toFinset, Set.mem_ofPred_eq, hzeros]; rfl
  have hdeg_F₀ : brouwerDegree f₀ U₀ 0 = ∑ y ∈ zeros, (SignType.sign (f₀' y).det : ℤ) :=
    hfin_eq ▸ hdeg_eq
  refine ⟨hdeg_F₀, ?_⟩
  have : FiniteDimensional ℝ (LinearMap.range P.toLinearMap) :=
    e.toLinearEquiv.finiteDimensional
  have himg : e '' U₀ = (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)) := by
    ext u
    simp only [U₀, mem_image, Set.mem_ofPred_eq, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hu; exact ⟨e.symm u, by simpa using hu, e.apply_symm_apply u⟩
  have hconj : e ∘ f₀ ∘ e.symm =
      fun u : LinearMap.range P.toLinearMap ↦ u - rangeProj P hP_idem (H (0, u.val)) := by
    ext u; simp [f₀, map_sub, e.apply_symm_apply]
  have hc := brouwerDegree_conj_continuousLinearEquiv e f₀ U₀ 0
  rw [map_zero, himg, hconj] at hc
  exact hc.trans hdeg_F₀

/-- **Regular-value determinant-sum form of the Mawhin continuation theorem**: given an explicit
continuous linear equivalence `e : F₀ ≃L[ℝ] LinearMap.range P.toLinearMap`, if the
finite-dimensional reduced map `f₀ y := y - e.symm (rangeProj P hP_idem (H (0, (e y).1)))` has a
finite zero set `zeros : Finset F₀` in `{y : F₀ | (e y).1 ∈ Ω}` at each of which `f₀` is Fréchet
differentiable with derivative `f₀' y` of nonzero determinant and
`∑ y ∈ zeros, (SignType.sign (f₀' y).det : ℤ) ≠ 0`, then `H (1, ·)` has a fixed point `x ∈ Ω`. -/
theorem exists_fixedPt_of_mawhinHomotopy_regular {E F₀ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    (P : E →L[ℝ] E) (hP_idem : ∀ x, P (P x) = P x)
    (e : F₀ ≃L[ℝ] LinearMap.range P.toLinearMap)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : ℝ × E → E} (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ x)
    (hH_zero_range : ∀ x ∈ closure Ω, H (0, x) ∈ LinearMap.range P.toLinearMap)
    {zeros : Finset F₀} {f₀' : F₀ → F₀ →L[ℝ] F₀}
    (hzeros : ∀ y : F₀, y ∈ zeros ↔
      (e y).val ∈ Ω ∧ y - e.symm (rangeProj P hP_idem (H (0, (e y).val))) = 0)
    (hf₀_deriv : ∀ y ∈ zeros,
      HasFDerivAt (fun z : F₀ ↦ z - e.symm (rangeProj P hP_idem (H (0, (e z).val)))) (f₀' y) y)
    (hf₀_det : ∀ y ∈ zeros, (f₀' y).det ≠ 0)
    (hsum : ∑ y ∈ zeros, (SignType.sign (f₀' y).det : ℤ) ≠ 0) :
    ∃ x ∈ Ω, H (1, x) = x := by
  have hdeg_eq := (brouwerDegree_eq_sum_sign_det_of_mawhinRegular P hP_idem e hΩ_open hΩ_bdd
    hH_cont hH_bd hH_zero_range hzeros hf₀_deriv hf₀_det).1
  exact exists_fixedPt_of_mawhinHomotopy_equiv P hP_idem e hΩ_open hΩ_bdd hH_cont hH_comp hH_bd
    hH_zero_range (hdeg_eq ▸ hsum)

end MawhinContinuation

section Witnesses

private lemma zero_eq_of_sum_pow_Icc : ∀ (m : ℕ) (c : Fin m → ℝ),
    (∀ t ∈ Icc (0 : ℝ) 1, ∑ i : Fin m, c i * t ^ (i : ℕ) = 0) → ∀ i, c i = 0
  | 0, _, _, i => Fin.elim0 i
  | m + 1, c, hc, i => by
    have hc0 : c 0 = 0 := by simpa [Fin.sum_univ_succ] using hc 0 (left_mem_Icc.2 zero_le_one)
    have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ j : Fin m, c j.succ * t ^ (j : ℕ) = 0 := by
      intro t ht
      have hsum := hc t (Ioo_subset_Icc_self ht)
      rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hsum
      have hfac : ∑ j : Fin m, c j.succ * t ^ (j.succ : ℕ) =
          t * ∑ j : Fin m, c j.succ * t ^ (j : ℕ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.val_succ, pow_succ']; ring
      exact (mul_eq_zero.1 (hfac ▸ hsum)).resolve_left ht.1.ne'
    have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, ∑ j : Fin m, c j.succ * t ^ (j : ℕ) = 0 := fun t ht ↦
      (isClosed_eq (by fun_prop : Continuous fun t : ℝ ↦ ∑ j : Fin m, c j.succ * t ^ (j : ℕ))
        continuous_zero).closure_subset_iff.2 hIoo ((closure_Ioo (zero_ne_one' ℝ)).symm ▸ ht)
    exact Fin.cases hc0 (zero_eq_of_sum_pow_Icc m (fun j ↦ c j.succ) hIcc) i

private lemma not_finiteDimensional_continuousMap_Icc :
    ¬ FiniteDimensional ℝ C(Icc (0 : ℝ) 1, ℝ) := by
  intro hfin
  let n := finrank ℝ C(Icc (0 : ℝ) 1, ℝ)
  let v : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) := fun i ↦ ⟨fun t ↦ (t.val : ℝ) ^ (i : ℕ), by fun_prop⟩
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun c hc i ↦
    zero_eq_of_sum_pow_Icc (n + 1) c (fun t ht ↦ by
      simpa [v] using congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨t, ht⟩) hc) i
  have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hle; omega

private noncomputable def constZeroProj :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ContinuousMap.const _ (f ⟨0, left_mem_Icc.2 zero_le_one⟩)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro s
      simpa using f.norm_coe_le_norm ⟨0, left_mem_Icc.2 zero_le_one⟩

private lemma constZeroProj_idem (f : C(Icc (0 : ℝ) 1, ℝ)) :
    constZeroProj (constZeroProj f) = constZeroProj f := by
  ext s
  rfl

private noncomputable def constZeroEquiv :
    ℝ ≃L[ℝ] LinearMap.range constZeroProj.toLinearMap :=
  { toFun := fun y ↦ ⟨ContinuousMap.const _ y, ⟨ContinuousMap.const _ y, by ext s; rfl⟩⟩
    invFun := fun u ↦ u.val ⟨0, left_mem_Icc.2 zero_le_one⟩
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp
    left_inv := fun _ ↦ rfl
    right_inv := fun u ↦ by
      rcases u.property with ⟨g, hg⟩
      ext s
      have h0 := congrArg (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦ q ⟨0, left_mem_Icc.2 zero_le_one⟩) hg
      have hs := congrArg (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦ q s) hg
      change g ⟨0, left_mem_Icc.2 zero_le_one⟩ = u.val ⟨0, left_mem_Icc.2 zero_le_one⟩ at h0
      change g ⟨0, left_mem_Icc.2 zero_le_one⟩ = u.val s at hs
      exact h0.symm.trans hs
    continuous_toFun := by
      let L : ℝ →ₗ[ℝ] LinearMap.range constZeroProj.toLinearMap :=
        { toFun := fun y ↦ ⟨ContinuousMap.const _ y, ⟨ContinuousMap.const _ y, by ext s; rfl⟩⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      exact L.continuous_of_finiteDimensional
    continuous_invFun :=
      (continuous_eval_const (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).comp
        continuous_subtypeVal }

private lemma constZeroEquiv_symm_rangeProj (f : C(Icc (0 : ℝ) 1, ℝ)) :
    constZeroEquiv.symm (rangeProj constZeroProj constZeroProj_idem f) =
      f ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
  rfl

private instance instFiniteDimensionalRangeConstZeroProj :
    FiniteDimensional ℝ (LinearMap.range constZeroProj.toLinearMap) :=
  constZeroEquiv.toLinearEquiv.finiteDimensional

private lemma isCompact_closure_const_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) {S : Set (ℝ × E)} {F : ℝ × E → ℝ × ℝ}
    (hS_bound : ∀ p ∈ S, F p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    IsCompact (closure ((fun p ↦ (F p).1 • a + (F p).2 • b) '' S)) := by
  let g : ℝ × ℝ → E := fun ab ↦ ab.1 • a + ab.2 • b
  have hcomp : IsCompact (g '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp.isClosed)
  rintro _ ⟨p, hp, rfl⟩; exact ⟨F p, hS_bound p hp, rfl⟩

private lemma isCompact_closure_const_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c0 : E) (a b : ℝ) {S : Set (ℝ × E)} {φ : ℝ × E → ℝ} (hS : ∀ p ∈ S, φ p ∈ Icc a b) :
    IsCompact (closure ((fun p ↦ φ p • c0) '' S)) := by
  have hcomp : IsCompact ((fun c : ℝ ↦ c • c0) '' Icc a b) :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp.isClosed)
  rintro _ ⟨p, hp, rfl⟩; exact ⟨φ p, hS p hp, rfl⟩

/-- **Positive infinite-dimensional witness**: on the genuinely infinite-dimensional Banach space
`E = C(Icc (0 : ℝ) 1, ℝ)` with the finite-rank projection `P f := const (f 0)` and open ball
`Ω = Metric.ball (0 : E) 2`, the nonlinear homotopy
`H (t, f) s := (1 / 2 - (f 0 - 1 / 2)^3 / 32) + t * s * (f 1 / 4 + 1 / 2)`
satisfies all hypotheses of `exists_fixedPt_of_mawhinHomotopy_regular` (with single regular zero
`1 / 2` in `ℝ ≃ range P` and reduced Brouwer degree `1 ≠ 0`) and admits a fixed point `f ∈ Ω`
of `H (1, ·)` that is non-constant (`f 0 ≠ f 1`). -/
theorem exists_witness_mawhinHomotopy_continuousMap :
    ¬ FiniteDimensional ℝ C(Icc (0 : ℝ) 1, ℝ) ∧
    ∃ (P : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) (hP : ∀ f, P (P f) = P f)
      (hP_fin : FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
      (e : ℝ ≃L[ℝ] LinearMap.range P.toLinearMap)
      (Ω : Set C(Icc (0 : ℝ) 1, ℝ)) (H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) ∧
      IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ f ∈ frontier Ω, H (t, f) ≠ f) ∧
      (∀ f ∈ closure Ω, H (0, f) ∈ LinearMap.range P.toLinearMap) ∧
      (∀ y : ℝ, y ∈ ({1 / 2} : Finset ℝ) ↔
        (e y).val ∈ Ω ∧ y - e.symm (rangeProj P hP (H (0, (e y).val))) = 0) ∧
      (∀ y ∈ ({1 / 2} : Finset ℝ),
        HasFDerivAt (fun z : ℝ ↦ z - e.symm (rangeProj P hP (H (0, (e z).val))))
          (ContinuousLinearMap.id ℝ ℝ) y) ∧
      (ContinuousLinearMap.id ℝ ℝ).det ≠ 0 ∧
      (∑ _y ∈ ({1 / 2} : Finset ℝ), (SignType.sign (ContinuousLinearMap.id ℝ ℝ).det : ℤ)) ≠ 0 ∧
      @brouwerDegree (LinearMap.range P.toLinearMap) _ _ hP_fin
        (fun u ↦ u - rangeProj P hP (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 1 ∧
      (∃ f ∈ Ω, H (1, f) = f ∧
        f ⟨0, left_mem_Icc.2 zero_le_one⟩ ≠ f ⟨1, right_mem_Icc.2 zero_le_one⟩) := by
  refine ⟨not_finiteDimensional_continuousMap_Icc, ?_⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let c0 : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let sId : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let Ω : Set C(Icc (0 : ℝ) 1, ℝ) := Metric.ball 0 2
  let α : ℝ × C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun p ↦ 1 / 2 - (p.2 t₀ - 1 / 2) ^ 3 / 32
  let β : ℝ × C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun p ↦ p.1 * (p.2 t₁ / 4 + 1 / 2)
  let H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun p ↦ α p • c0 + β p • sId
  have hH_cont : Continuous H := by
    have h0 : Continuous (fun p : ℝ × C(Icc (0 : ℝ) 1, ℝ) ↦ p.2 t₀) :=
      (continuous_eval_const t₀).comp continuous_snd
    have h1 : Continuous (fun p : ℝ × C(Icc (0 : ℝ) 1, ℝ) ↦ p.2 t₁) :=
      (continuous_eval_const t₁).comp continuous_snd
    exact ((by fun_prop : Continuous α).smul continuous_const).add
      ((by fun_prop : Continuous β).smul continuous_const)
  have hbound_coeff : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω, |α p| ≤ 253 / 256 ∧ |β p| ≤ 1 := by
    rintro ⟨t, f⟩ ⟨ht, hf⟩
    have hfn : ‖f‖ ≤ 2 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hf)
    have hf0 : |f t₀| ≤ 2 := (f.norm_coe_le_norm t₀).trans hfn
    have hf1 : |f t₁| ≤ 2 := (f.norm_coe_le_norm t₁).trans hfn
    have hpow : |f t₀ - 1 / 2| ^ 3 ≤ (5 / 2) ^ 3 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
      rw [abs_le] at hf0 ⊢; constructor <;> linarith
    have hdiv : |(f t₀ - 1 / 2) ^ 3 / 32| = |f t₀ - 1 / 2| ^ 3 / 32 := by
      rw [abs_div, abs_pow]; norm_num
    have hα : |α (t, f)| ≤ 253 / 256 := by
      calc |1 / 2 - (f t₀ - 1 / 2) ^ 3 / 32|
          ≤ |1 / 2| + |(f t₀ - 1 / 2) ^ 3 / 32| := abs_sub _ _
        _ ≤ 1 / 2 + (5 / 2) ^ 3 / 32 := by rw [hdiv]; norm_num at *; linarith
        _ = 253 / 256 := by norm_num
    have hβ : |β (t, f)| ≤ 1 := by
      have h1 : |f t₁ / 4 + 1 / 2| ≤ 1 := by rw [abs_le] at hf1 ⊢; constructor <;> linarith
      calc |t * (f t₁ / 4 + 1 / 2)| = t * |f t₁ / 4 + 1 / 2| := by
            rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * 1 := mul_le_mul ht.2 h1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact ⟨hα, hβ⟩
  have hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) := by
    refine isCompact_closure_const_image c0 sId (F := fun p ↦ (α p, β p)) fun p hp ↦ ?_
    obtain ⟨hα, hβ⟩ := hbound_coeff p hp
    exact ⟨⟨by linarith [abs_le.1 hα], by linarith [abs_le.1 hα]⟩, abs_le.1 hβ⟩
  have hH_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f ∈ frontier Ω, H (t, f) ≠ f := by
    intro t ht f hf hEq
    have hfs : ‖f‖ = 2 := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hf)
    obtain ⟨hα, hβ⟩ := hbound_coeff (t, f) ⟨ht, frontier_subset_closure hf⟩
    have hc0 : ‖c0‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp [c0]
    have hsId : ‖sId‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun s ↦ by
      simpa [sId, Real.norm_eq_abs, abs_of_nonneg s.property.1] using s.property.2
    have hH_le : ‖H (t, f)‖ ≤ 509 / 256 := by
      calc ‖α (t, f) • c0 + β (t, f) • sId‖
          ≤ ‖α (t, f) • c0‖ + ‖β (t, f) • sId‖ := norm_add_le _ _
        _ = |α (t, f)| * ‖c0‖ + |β (t, f)| * ‖sId‖ := by simp [norm_smul]
        _ ≤ 253 / 256 * 1 + 1 * 1 := by gcongr
        _ = 509 / 256 := by norm_num
    rw [hEq, hfs] at hH_le; norm_num at hH_le
  have hH_zero : ∀ f ∈ closure Ω, H (0, f) ∈ LinearMap.range constZeroProj.toLinearMap :=
    fun f _ ↦ ⟨H (0, f), by ext s; simp [constZeroProj, H, β, c0, sId]⟩
  have hred : ∀ z : ℝ, constZeroEquiv.symm (rangeProj constZeroProj constZeroProj_idem
      (H (0, (constZeroEquiv z).val))) = 1 / 2 - (z - 1 / 2) ^ 3 / 32 := fun z ↦ by
    rw [constZeroEquiv_symm_rangeProj]
    change α (0, (constZeroEquiv z).val) * 1 + β (0, (constZeroEquiv z).val) * 0 = _
    change (1 / 2 - (z - 1 / 2) ^ 3 / 32) * 1 + (0 * _) * 0 = _
    ring
  have hzeros : ∀ y : ℝ, y ∈ ({1 / 2} : Finset ℝ) ↔
      (constZeroEquiv y).val ∈ Ω ∧
        y - constZeroEquiv.symm (rangeProj constZeroProj constZeroProj_idem
          (H (0, (constZeroEquiv y).val))) = 0 := by
    intro y
    have hnorm_const : ‖ContinuousMap.const (Icc (0 : ℝ) 1) y‖ = |y| := le_antisymm
      ((ContinuousMap.norm_le _ (abs_nonneg y)).2 fun _ ↦ by simp)
      (by simpa using (ContinuousMap.const (Icc (0 : ℝ) 1) y).norm_coe_le_norm t₀)
    have hy_mem : (constZeroEquiv y).val ∈ Ω ↔ |y| < 2 := by
      change ‖ContinuousMap.const (Icc (0 : ℝ) 1) y‖ < 2 ↔ |y| < 2; rw [hnorm_const]
    rw [Finset.mem_singleton, hy_mem, hred y]
    refine ⟨by rintro rfl; norm_num, fun ⟨_, h0⟩ ↦ ?_⟩
    have hfac : y - (1 / 2 - (y - 1 / 2) ^ 3 / 32) =
        (y - 1 / 2) * (1 + (y - 1 / 2) ^ 2 / 32) := by ring
    rcases mul_eq_zero.1 (hfac ▸ h0) with hlin | hquad
    · linarith
    · nlinarith [sq_nonneg (y - 1 / 2)]
  have hf₀_deriv : ∀ y ∈ ({1 / 2} : Finset ℝ),
      HasFDerivAt (fun z : ℝ ↦ z - constZeroEquiv.symm (rangeProj constZeroProj constZeroProj_idem
        (H (0, (constZeroEquiv z).val)))) (ContinuousLinearMap.id ℝ ℝ) y := by
    intro y hy; rw [Finset.mem_singleton.1 hy]
    have hfun : (fun z : ℝ ↦ z - constZeroEquiv.symm (rangeProj constZeroProj constZeroProj_idem
        (H (0, (constZeroEquiv z).val)))) = fun z : ℝ ↦ z - (1 / 2 - (z - 1 / 2) ^ 3 / 32) :=
      funext fun z ↦ by rw [hred z]
    rw [hfun]
    have ht : Tendsto (fun z : ℝ ↦ ‖z - 1 / 2‖ ^ 2 / 32)
        (𝓝 (1 / 2)) (𝓝 (‖(1 / 2 : ℝ) - 1 / 2‖ ^ 2 / 32)) :=
      (((continuous_id.sub continuous_const).norm.pow 2).div_const 32).continuousAt
    rw [sub_self, norm_zero, sq, mul_zero, zero_div] at ht
    rw [hasFDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) ht
    have hdiff : (z - (1 / 2 - (z - 1 / 2) ^ 3 / 32)) -
        ((1 / 2 : ℝ) - (1 / 2 - (1 / 2 - 1 / 2) ^ 3 / 32)) -
        (ContinuousLinearMap.id ℝ ℝ) (z - 1 / 2) = (z - 1 / 2) ^ 3 / 32 := by simp
    rw [hdiff, norm_div, norm_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 32)]
    by_cases hz : z - 1 / 2 = 0
    · obtain rfl := sub_eq_zero.1 hz; norm_num
    · have hnz : ‖z - 1 / 2‖ ≠ 0 := norm_ne_zero_iff.2 hz
      have hp : ‖z - 1 / 2‖ ^ 3 = ‖z - 1 / 2‖ * ‖z - 1 / 2‖ ^ 2 := by ring
      rw [hp, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  have hdeg_one : brouwerDegree (fun u : LinearMap.range constZeroProj.toLinearMap ↦
      u - rangeProj constZeroProj constZeroProj_idem (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 1 := by
    have hreg := (brouwerDegree_eq_sum_sign_det_of_mawhinRegular constZeroProj constZeroProj_idem
      constZeroEquiv isOpen_ball isBounded_ball hH_cont.continuousOn hH_bd hH_zero hzeros
      hf₀_deriv (fun _ _ ↦ by simp)).2
    simpa using hreg
  obtain ⟨f, hfΩ, hf_fix⟩ := exists_fixedPt_of_mawhinHomotopy_regular constZeroProj
    constZeroProj_idem constZeroEquiv isOpen_ball isBounded_ball hH_cont.continuousOn hH_comp
    hH_bd hH_zero hzeros hf₀_deriv (fun _ _ ↦ by simp) (by simp)
  refine ⟨constZeroProj, constZeroProj_idem, inferInstance, constZeroEquiv, Ω, H, isOpen_ball,
    isBounded_ball, hH_cont.continuousOn, hH_comp, hH_bd, hH_zero, hzeros, hf₀_deriv,
    by simp, by simp, hdeg_one, f, hfΩ, hf_fix, fun heq ↦ ?_⟩
  have h1 := congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t₁) hf_fix
  have h0 := congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t₀) hf_fix
  change α (1, f) * 1 + β (1, f) * 1 = f t₁ at h1
  change α (1, f) * 1 + β (1, f) * 0 = f t₀ at h0
  have hft1 : |f t₁| < 2 := (f.norm_coe_le_norm t₁).trans_lt (mem_ball_zero_iff.1 hfΩ)
  have hft1_eq : f t₁ = -2 := by dsimp only [β] at h1 h0; linarith
  rw [hft1_eq] at hft1; norm_num at hft1

/-- **Sharpness counterexample (omitting nonzero Brouwer degree)**: on `C(Icc (0 : ℝ) 1, ℝ)` with
`P f := const (f 0)` and `Ω = Metric.ball 0 1`, the homotopy `H (t, f) := const (f 0 + 1 / 2)`
satisfies every hypothesis of `exists_fixedPt_of_mawhinHomotopy` except `hdeg ≠ 0` (the reduced
Brouwer degree is `0`), and `H (1, ·)` has no fixed point in `Ω`. -/
theorem exists_counterexample_mawhinHomotopy_zero_degree :
    ∃ (P : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) (hP : ∀ f, P (P f) = P f)
      (hP_fin : FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
      (Ω : Set C(Icc (0 : ℝ) 1, ℝ)) (H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)),
      Nontrivial (LinearMap.range P.toLinearMap) ∧ Ω.Nonempty ∧
      (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)).Nonempty ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) ∧
      IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ f ∈ frontier Ω, H (t, f) ≠ f) ∧
      (∀ f ∈ closure Ω, H (0, f) ∈ LinearMap.range P.toLinearMap) ∧
      @brouwerDegree (LinearMap.range P.toLinearMap) _ _ hP_fin
        (fun u ↦ u - rangeProj P hP (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 0 ∧
      ¬ ∃ f ∈ Ω, H (1, f) = f := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let c0 : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let Ω : Set C(Icc (0 : ℝ) 1, ℝ) := Metric.ball 0 1
  let φ : ℝ × C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun p ↦ p.2 t₀ + 1 / 2
  let H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun p ↦ φ p • c0
  have hφ : Continuous φ := ((continuous_eval_const t₀).comp continuous_snd).add continuous_const
  have hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) := by
    refine isCompact_closure_const_line c0 (-1 / 2) (3 / 2) fun ⟨_, f⟩ ⟨_, hf⟩ ↦ ?_
    have hf0 := abs_le.1 ((f.norm_coe_le_norm t₀).trans
      (mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hf)))
    dsimp only [φ]; exact ⟨by linarith, by linarith⟩
  have hne : ∀ t (f : C(Icc (0 : ℝ) 1, ℝ)), H (t, f) ≠ f := fun t f hEq ↦ by
    have := congrArg (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦ q t₀) hEq
    change (f t₀ + 1 / 2) * 1 = f t₀ at this; linarith
  have hdeg0 : brouwerDegree (fun u : LinearMap.range constZeroProj.toLinearMap ↦
      u - rangeProj constZeroProj constZeroProj_idem (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 0 := by
    refine brouwerDegree_eq_zero_of_forall_ne fun u _ h0 ↦ ?_
    have hval := congrArg Subtype.val (sub_eq_zero.1 h0)
    change u.val = constZeroProj (H (0, u.val)) at hval
    have hev := congrArg (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦ q t₀) hval
    change u.val t₀ = (u.val t₀ + 1 / 2) * 1 at hev; linarith
  have hnt : Nontrivial (LinearMap.range constZeroProj.toLinearMap) :=
    constZeroEquiv.injective.nontrivial
  have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hU_ne : (Subtype.val ⁻¹' Ω : Set (LinearMap.range constZeroProj.toLinearMap)).Nonempty :=
    ⟨0, by simp [Ω]⟩
  exact ⟨constZeroProj, constZeroProj_idem, instFiniteDimensionalRangeConstZeroProj, Ω, H,
    hnt, hΩ_ne, hU_ne, isOpen_ball, isBounded_ball,
    (hφ.smul continuous_const).continuousOn, hH_comp, fun t _ f _ ↦ hne t f,
    fun f _ ↦ ⟨H (0, f), by ext s; simp [constZeroProj, H, c0]⟩, hdeg0, fun ⟨f, _, hf⟩ ↦ hne 1 f hf⟩

/-- **Sharpness counterexample (omitting the boundary condition)**: on `C(Icc (0 : ℝ) 1, ℝ)` with
`P f := const (f 0)` and `Ω = Metric.ball 0 1`, the homotopy `H (t, f) := const (2 * t)` satisfies
every hypothesis of `exists_fixedPt_of_mawhinHomotopy` except `hH_bd` (its Brouwer degree at
`t = 0` is `1 ≠ 0`), yet `H (1, ·)` has no fixed point in `Ω`. -/
theorem exists_counterexample_mawhinHomotopy_without_boundary :
    ∃ (P : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) (hP : ∀ f, P (P f) = P f)
      (hP_fin : FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
      (Ω : Set C(Icc (0 : ℝ) 1, ℝ)) (H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)),
      Nontrivial (LinearMap.range P.toLinearMap) ∧ Ω.Nonempty ∧
      (Subtype.val ⁻¹' Ω : Set (LinearMap.range P.toLinearMap)).Nonempty ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) ∧
      IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) ∧
      (∀ f ∈ closure Ω, H (0, f) ∈ LinearMap.range P.toLinearMap) ∧
      @brouwerDegree (LinearMap.range P.toLinearMap) _ _ hP_fin
        (fun u ↦ u - rangeProj P hP (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 1 ∧
      ¬ ∃ f ∈ Ω, H (1, f) = f := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let c0 : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let Ω : Set C(Icc (0 : ℝ) 1, ℝ) := Metric.ball 0 1
  let φ : ℝ × C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun p ↦ 2 * p.1
  let H : ℝ × C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun p ↦ φ p • c0
  have hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) :=
    isCompact_closure_const_line c0 0 2 fun ⟨_, _⟩ ⟨ht, _⟩ ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdeg_one : brouwerDegree (fun u : LinearMap.range constZeroProj.toLinearMap ↦
      u - rangeProj constZeroProj constZeroProj_idem (H (0, u.val))) (Subtype.val ⁻¹' Ω) 0 = 1 := by
    have heq : (fun u : LinearMap.range constZeroProj.toLinearMap ↦
        u - rangeProj constZeroProj constZeroProj_idem (H (0, u.val))) = id := by
      ext u s; change u.val s - (2 * (0 : ℝ)) * 1 = u.val s; ring
    rw [heq, brouwerDegree_id_of_mem (isOpen_ball.preimage continuous_subtypeVal) (by simp [Ω])]
  have hnt : Nontrivial (LinearMap.range constZeroProj.toLinearMap) :=
    constZeroEquiv.injective.nontrivial
  have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hU_ne : (Subtype.val ⁻¹' Ω : Set (LinearMap.range constZeroProj.toLinearMap)).Nonempty :=
    ⟨0, by simp [Ω]⟩
  refine ⟨constZeroProj, constZeroProj_idem, instFiniteDimensionalRangeConstZeroProj, Ω, H,
    hnt, hΩ_ne, hU_ne, isOpen_ball, isBounded_ball,
    ((continuous_const.mul continuous_fst).smul continuous_const).continuousOn, hH_comp,
    fun f _ ↦ ⟨H (0, f), by ext s; simp [constZeroProj, H, c0]⟩, hdeg_one,
    fun ⟨f, hfΩ, hf_fix⟩ ↦ ?_⟩
  have h0 := congrArg (fun q : C(Icc (0 : ℝ) 1, ℝ) ↦ q t₀) hf_fix
  have hle : |f t₀| < 1 := (f.norm_coe_le_norm t₀).trans_lt (mem_ball_zero_iff.1 hfΩ)
  change (2 * (1 : ℝ)) * 1 = f t₀ at h0; rw [← h0] at hle; norm_num at hle

end Witnesses

end FixedPoint.MawhinContinuation

section CompatShims

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FixedPoint.MawhinContinuation.rangeProj`. -/
@[reducible] alias TauCeti.rangeProj := FixedPoint.MawhinContinuation.rangeProj

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FixedPoint.MawhinContinuation.rangeProj_def`. -/
alias TauCeti.rangeProj_def := FixedPoint.MawhinContinuation.rangeProj_def

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FixedPoint.MawhinContinuation.rangeProj_apply`. -/
alias TauCeti.rangeProj_apply := FixedPoint.MawhinContinuation.rangeProj_apply

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FixedPoint.MawhinContinuation.rangeProj_apply_val`. -/
alias TauCeti.rangeProj_apply_val := FixedPoint.MawhinContinuation.rangeProj_apply_val

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FixedPoint.MawhinContinuation.rangeProj_coe`. -/
alias TauCeti.rangeProj_coe := FixedPoint.MawhinContinuation.rangeProj_coe

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy`. -/
alias TauCeti.exists_fixedPt_of_mawhinHomotopy :=
  FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_equiv`. -/
alias TauCeti.exists_fixedPt_of_mawhinHomotopy_equiv :=
  FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_equiv

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular`. -/
alias TauCeti.exists_fixedPt_of_mawhinHomotopy_regular :=
  FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_witness_mawhinHomotopy_continuousMap`. -/
alias TauCeti.exists_witness_mawhinHomotopy_continuousMap :=
  FixedPoint.MawhinContinuation.exists_witness_mawhinHomotopy_continuousMap

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_zero_degree`. -/
alias TauCeti.exists_counterexample_mawhinHomotopy_zero_degree :=
  FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_zero_degree

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_without_boundary`. -/
alias TauCeti.exists_counterexample_mawhinHomotopy_without_boundary :=
  FixedPoint.MawhinContinuation.exists_counterexample_mawhinHomotopy_without_boundary

end CompatShims
