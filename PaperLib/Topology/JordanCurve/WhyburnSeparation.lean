/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.WhyburnDomain

import PaperLib.Topology.JordanCurve.GridSeparation
import TauCeti.Analysis.Complex.Conformal.ArcConstancy
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Path

/-!
# Whyburn's Planar Jordan Separation Theorem

Completes Whyburn's planar separation theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Building on `PlanarSeparation.exists_whyburnDomain`, we prove
Janiszewski's continuum boundary bumping principle, local connectedness of the dyadic-stratified
frontier `∂Ω`, and—via Carathéodory's boundary correspondence theorem and harmonic-conformal
boundary arc non-constancy—that `∂Ω` is a planar Jordan curve.

## Main results

- `PlanarSeparation.nonempty_connectedComponentIn_inter_frontier`: continuum boundary bumping in
  compact Hausdorff spaces.
- `PlanarSeparation.locallyConnectedSpace_of_dyadicStratification`: local connectedness of planar
  continua whose complement of a compact totally disconnected locus is locally dyadic-stratified.
- `PlanarSeparation.isJordanCurve_frontier_of_compl_closure_eq`: Torhorst–Carathéodory Jordan
  frontier criterion for bounded simply connected planar domains.
- `PlanarSeparation.exists_isJordanCurve_separates_of_totallyDisconnected_inter`: Whyburn's planar
  separation theorem for a compact set and a closed set with totally disconnected intersection.
- `PlanarSeparation.not_exists_isJordanCurve_separates_disjoint_circle_and_diameter`,
  `PlanarSeparation.exists_isJordanCurve_separates_circle_and_diameter`: non-disjointness
  necessity and boundary-crossing witness for the unit circle and a diameter segment.

## References

- G. T. Whyburn, *Topological Analysis*, Princeton University Press, 1964, Chapter II, Separation
  Theorem, p. 34, `doi:10.1515/9781400879335`.
- C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung des
  Inneren einer Jordanschen Kurve auf einen Kreis*, Math. Ann. **73** (1913), 305–320,
  `doi:10.1007/bf01456698`.
* Subhash Chandra, *Some topological properties and bi-Lipschitz equivalence of graph-directed
  attractors*, arXiv:2605.19097 (2026) (source licensed under CC BY 4.0).

## Tags

Jordan curve, Whyburn separation, planar topology, local connectedness,
Carathéodory boundary correspondence
-/

public section

namespace PlanarSeparation

open Bornology Complex Function Metric Set Topology TauCeti

private lemma isClosed_segment_complex (u v : ℂ) : IsClosed (segment ℝ u v) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- **Continuum boundary bumping**: in a Hausdorff space `X`, if `F ⊆ X` is compact and connected,
`U ⊆ X` is open with `(F \ closure U).Nonempty`, and `y ∈ F ∩ closure U`, then the connected
component of `y` in `F ∩ closure U` meets `frontier U`. -/
theorem nonempty_connectedComponentIn_inter_frontier {X : Type*} [TopologicalSpace X] [T2Space X]
    {F U : Set X} (hF_cpt : IsCompact F) (hF_conn : IsConnected F) (hU_open : IsOpen U)
    (hF_out : (F \ closure U).Nonempty) {y : X} (hy : y ∈ F ∩ closure U) :
    (connectedComponentIn (F ∩ closure U) y ∩ frontier U).Nonempty := by
  classical
  let K : Set X := F ∩ closure U
  have : CompactSpace K := isCompact_iff_compactSpace.mp (hF_cpt.inter_right isClosed_closure)
  by_contra hemp
  let y₀ : K := ⟨y, hy⟩
  have hcomp_sub_U : connectedComponent y₀ ⊆ Subtype.val ⁻¹' U := fun z hz ↦ by
    have hzK := connectedComponentIn_eq_image hy ▸ mem_image_of_mem Subtype.val hz
    exact by_contra fun hz_not_U ↦
      hemp ⟨(z : X), hzK, hU_open.frontier_eq ▸ ⟨z.property.2, hz_not_U⟩⟩
  obtain ⟨CK, hCK_clo, hcomp_CK, hCK_U⟩ := exists_isClopen_between_connectedComponent y₀
    (hU_open.preimage continuous_subtypeVal) hcomp_sub_U
  let C : Set X := Subtype.val '' CK
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hCK_clo.isOpen
  have hC_eq : C = F ∩ (V ∩ U) := Subset.antisymm
    (by
      rintro _ ⟨z, hzCK, rfl⟩
      exact ⟨z.property.1, mem_preimage.mp (hV_eq.symm ▸ hzCK), hCK_U hzCK⟩)
    fun x ⟨hxF, hxV, hxU⟩ ↦ ⟨⟨x, hxF, subset_closure hxU⟩, hV_eq ▸ hxV, rfl⟩
  obtain ⟨p₀, hp₀F, hp₀_not_cl⟩ := hF_out
  obtain ⟨x, _, hxC, hxnot⟩ := isPreconnected_closed_iff.mp hF_conn.isPreconnected C (V ∩ U)ᶜ
    (hCK_clo.isClosed.isCompact.image continuous_subtypeVal).isClosed
    (hV_open.inter hU_open).isClosed_compl
    (fun x hxF ↦ if hxVU : x ∈ V ∩ U then Or.inl (hC_eq ▸ ⟨hxF, hxVU⟩) else Or.inr hxVU)
    ⟨y, hy.1, ⟨y₀, hcomp_CK mem_connectedComponent, rfl⟩⟩
    ⟨p₀, hp₀F, fun h ↦ hp₀_not_cl (subset_closure h.2)⟩
  exact hxnot (hC_eq ▸ hxC).2

private lemma dyadic_ne_third_shifted (a i : ℤ) (m M : ℕ) :
    (a : ℝ) * (2⁻¹ : ℝ) ^ m ≠ ((i : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M := by
  intro heq
  have hp : ∀ n : ℕ, (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n = 1 := fun n ↦ by rw [← mul_pow]; norm_num
  have hreal : 3 * (a : ℝ) * (2 : ℝ) ^ M = (3 * (i : ℝ) + 1) * (2 : ℝ) ^ m := by
    calc 3 * (a : ℝ) * (2 : ℝ) ^ M
        = 3 * ((a : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ m * (2 : ℝ) ^ M := by
          linear_combination 3 * (a : ℝ) * (2 : ℝ) ^ M * (hp m).symm
      _ = (3 * (i : ℝ) + 1) * (2 : ℝ) ^ m := by
          rw [heq]; linear_combination (3 * (i : ℝ) + 1) * (2 : ℝ) ^ m * hp M
  have hint : 3 * (a * (2 : ℤ) ^ M) = 3 * (i * (2 : ℤ) ^ m) + (2 : ℤ) ^ m := by
    exact_mod_cast (show ((3 * (a * (2 : ℤ) ^ M) : ℤ) : ℝ) =
      ((3 * (i * (2 : ℤ) ^ m) + (2 : ℤ) ^ m : ℤ) : ℝ) by push_cast; linarith)
  have hmod : ∀ n : ℕ, (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := fun n ↦ by
    induction n with | zero => omega | succ _ _ => rw [pow_succ]; omega
  rcases hmod m with hm | hm <;> omega

private lemma cross_ray_eq_of_pos {x z e : ℂ}
    (he : e = 1 ∨ e = -1 ∨ e = Complex.I ∨ e = -Complex.I)
    (hcross : z.re = x.re ∨ z.im = x.im) (hpos : 0 < ((z - x) * star e).re) :
    z = x + (((z - x) * star e).re : ℂ) * e ∧ ‖z - x‖ = ((z - x) * star e).re := by
  have he_norm : ‖e‖ = 1 := by rcases he with rfl | rfl | rfl | rfl <;> simp
  suffices hzeq : z = x + (((z - x) * star e).re : ℂ) * e by
    have hsub : z - x = (((z - x) * star e).re : ℂ) * e := by linear_combination hzeq
    refine ⟨hzeq, ?_⟩
    conv_lhs => rw [hsub]
    rw [norm_mul, Complex.norm_real, he_norm, mul_one, Real.norm_of_nonneg hpos.le]
  rcases hcross with h | h <;> rcases he with rfl | rfl | rfl | rfl <;>
    first | (exfalso; simp [h] at hpos; done) | (apply Complex.ext <;> simp [h])

private lemma mem_connectedComponentIn_ray_nhd {F : Set ℂ} {x e : ℂ} {δ : ℝ}
    (hF_cpt : IsCompact F) (hF_conn : IsConnected F)
    (hF_out : (F \ closure (ball x δ)).Nonempty) (hδ_pos : 0 < δ)
    (hxF : x ∈ F) (hcross : ∀ w ∈ F ∩ closedBall x δ, w.re = x.re ∨ w.im = x.im)
    (he : e = 1 ∨ e = -1 ∨ e = Complex.I ∨ e = -Complex.I) :
    ∃ η > 0, ∀ t ∈ Ioo (0 : ℝ) η, x + (t : ℂ) * e ∈ F ∩ closedBall x δ →
      x + (t : ℂ) * e ∈ connectedComponentIn (F ∩ closedBall x δ) x := by
  let Kδ : Set ℂ := F ∩ closedBall x δ
  let C : Set ℂ := connectedComponentIn Kδ x
  have hxKδ : x ∈ Kδ := ⟨hxF, mem_closedBall_self hδ_pos.le⟩
  have hKδ_eq : F ∩ closure (ball x δ) = Kδ := by rw [closure_ball x hδ_pos.ne']
  have he_norm : ‖e‖ = 1 := by rcases he with rfl | rfl | rfl | rfl <;> simp
  let φ : ℂ → ℝ := fun z ↦ ((z - x) * star e).re
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_ray : ∀ r : ℝ, φ (x + (r : ℂ) * e) = r := fun r ↦ by
    dsimp only [φ]
    rcases he with rfl | rfl | rfl | rfl <;> simp
  let S : Set ℝ := {t ∈ Ioc (0 : ℝ) δ | x + (t : ℂ) * e ∈ Kδ ∧ x + (t : ℂ) * e ∉ C}
  have hseg_of_S : ∀ t ∈ S, ∀ s ∈ Icc t δ, x + (s : ℂ) * e ∈ Kδ := by
    intro t ⟨ht_ioc, hyK, hy_not_C⟩ s hs_icc
    let y : ℂ := x + (t : ℂ) * e
    let D : Set ℂ := connectedComponentIn Kδ y
    have hx_not_D : x ∉ D := fun hxD ↦ hy_not_C <| by
      dsimp only [C]
      rw [← connectedComponentIn_eq hxD]
      exact mem_connectedComponentIn hyK
    obtain ⟨w, hwD, hw_sph⟩ := by
      simpa [hKδ_eq, frontier_ball x hδ_pos.ne'] using
        nonempty_connectedComponentIn_inter_frontier hF_cpt hF_conn isOpen_ball hF_out
          (hKδ_eq.symm ▸ hyK)
    let P : Set ℂ := {z ∈ Kδ \ {x} | 0 < φ z}
    have hP_eq : P = {z ∈ Kδ \ {x} | z = x + (‖z - x‖ : ℂ) * e} := by
      ext z
      simp only [P, mem_sep_iff]
      refine ⟨fun ⟨hz, hpos⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hzeq⟩ ↦ ⟨hz, ?_⟩⟩
      · obtain ⟨hzeq, hnorm⟩ := cross_ray_eq_of_pos he (hcross z hz.1) hpos
        rwa [hnorm]
      · rw [hzeq, hφ_ray]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    have hD_sub : D ⊆ Kδ \ {x} := fun z hz ↦
      ⟨connectedComponentIn_subset Kδ y hz, fun h ↦ hx_not_D (h ▸ hz)⟩
    have hy_P : y ∈ P := ⟨⟨hyK, fun h ↦ ht_ioc.1.ne' (by
      have := congrArg (‖· - x‖) h
      simpa [y, norm_mul, he_norm, Real.norm_of_nonneg ht_ioc.1.le] using this)⟩,
      by simpa [y, hφ_ray] using ht_ioc.1⟩
    have hD_P : D ⊆ P := fun u huD ↦ by_contra fun hu_not_P ↦ by
      have hcov_D : D ⊆ {z : ℂ | 0 < φ z} ∪ {z : ℂ | z = x + (‖z - x‖ : ℂ) * e}ᶜ :=
        fun z hzD ↦ if h : 0 < φ z then Or.inl h else Or.inr fun heq ↦
          h (by have hzP : z ∈ P := hP_eq ▸ ⟨hD_sub hzD, heq⟩; exact hzP.2)
      obtain ⟨w', hw'D, hw'_pos, hw'_not_eq⟩ := isPreconnected_connectedComponentIn
        {z : ℂ | 0 < φ z} {z : ℂ | z = x + (‖z - x‖ : ℂ) * e}ᶜ
        (isOpen_lt continuous_const hφ_cont)
        (isClosed_eq continuous_id (by fun_prop)).isOpen_compl hcov_D
        ⟨y, mem_connectedComponentIn hyK, hy_P.2⟩
        ⟨u, huD, fun heq ↦ hu_not_P (hP_eq ▸ ⟨hD_sub huD, heq⟩)⟩
      have hw'P : w' ∈ P := ⟨hD_sub hw'D, hw'_pos⟩
      rw [hP_eq] at hw'P
      exact hw'_not_eq hw'P.2
    have hw_φ : φ w = δ := by
      have hwP : w ∈ P := hD_P hwD
      rw [hP_eq] at hwP
      have hnorm_δ : ‖w - x‖ = δ := by simpa [dist_eq_norm] using mem_sphere.mp hw_sph
      rw [hwP.2, hnorm_δ, hφ_ray]
    obtain ⟨z, hzD, rfl⟩ :=
      (isPreconnected_connectedComponentIn.image φ hφ_cont.continuousOn).Icc_subset
        ⟨y, mem_connectedComponentIn hyK, hφ_ray t⟩ ⟨w, hwD, hw_φ⟩ hs_icc
    exact (cross_ray_eq_of_pos he (hcross z (hD_sub hzD).1) (hD_P hzD).2).1 ▸ (hD_sub hzD).1
  have h0_not_cl : (0 : ℝ) ∉ closure S := fun h0cl ↦ by
    have hseg_all : (fun s : ℝ ↦ x + (s : ℂ) * e) '' Icc 0 δ ⊆ Kδ := by
      rintro _ ⟨s, ⟨hs0, hsδ⟩, rfl⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simpa using hxKδ
      · obtain ⟨t, ht_lt, htS⟩ := mem_closure_iff.mp h0cl (Iio s) isOpen_Iio hs_pos
        exact hseg_of_S t htS s ⟨ht_lt.le, hsδ⟩
    obtain ⟨t₀, _, ht₀S⟩ := mem_closure_iff.mp h0cl univ isOpen_univ (mem_univ 0)
    have hsub_C : (fun s : ℝ ↦ x + (s : ℂ) * e) '' Icc 0 δ ⊆ C :=
      ((convex_Icc (0 : ℝ) δ).isPreconnected.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, hδ_pos.le⟩, by simp⟩ hseg_all
    exact ht₀S.2.2 (hsub_C ⟨t₀, ⟨ht₀S.1.1.le, ht₀S.1.2⟩, rfl⟩)
  obtain ⟨η, hη_pos, hη_disj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0_not_cl
  refine ⟨min η δ, lt_min hη_pos hδ_pos, fun t ⟨ht0, ht_lt⟩ htK ↦ by_contra fun ht_notC ↦ ?_⟩
  have ht_η : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact ht_lt.trans_le (min_le_left _ _)
  exact hη_disj ht_η
    (subset_closure ⟨⟨ht0, (ht_lt.trans_le (min_le_right _ _)).le⟩, htK, ht_notC⟩)

private lemma exists_conn_nhd_off_inter {F K : Set ℂ} {m : ℕ → ℕ} {G : ℕ → Finset (Set ℂ)}
    (hF_cpt : IsCompact F) (hF_conn : IsConnected F)
    (hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p)
    (hstrat : ∀ z ∈ F \ K, ∃ r > 0, ∃ N : ℕ, F ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s)
    {x : ℂ} (hx : x ∈ F \ K) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C O : Set ℂ, C ⊆ F ∩ ball x r₀ ∧ IsPreconnected C ∧ IsOpen O ∧ x ∈ O ∧ F ∩ O ⊆ C := by
  classical
  -- Step 1: Isolate `x` from dyadic segments in the local stratification not passing through `x`.
  obtain ⟨r_st, hr_st, N, hN_cov⟩ := hstrat x hx
  let L : Finset (Set ℂ) := (Finset.range N).biUnion G
  have hL_prop : ∀ s ∈ L, IsClosed s ∧
      ((∀ u ∈ s, ∀ v ∈ s, u.re = v.re) ∨ (∀ u ∈ s, ∀ v ∈ s, u.im = v.im)) := fun s hs ↦ by
    obtain ⟨k, _, hsG⟩ := Finset.mem_biUnion.mp hs
    rcases hG_seg k s hsG with ⟨p, rfl | rfl⟩
    · exact ⟨dyadicHSeg_def (m k) p ▸ isClosed_segment_complex _ _,
        Or.inr fun u hu v hv ↦ (mem_dyadicHSeg_iff.mp hu).2.trans (mem_dyadicHSeg_iff.mp hv).2.symm⟩
    · exact ⟨dyadicVSeg_def (m k) p ▸ isClosed_segment_complex _ _,
        Or.inl fun u hu v hv ↦ (mem_dyadicVSeg_iff.mp hu).1.trans (mem_dyadicVSeg_iff.mp hv).1.symm⟩
  have hBad_cl : IsClosed (⋃ s ∈ L.filter (fun s ↦ x ∉ s), s) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
      fun s hs ↦ (hL_prop s (Finset.mem_filter.mp hs).1).1
  obtain ⟨r_bad, hr_bad, hbad_sub⟩ := Metric.isOpen_iff.mp hBad_cl.isOpen_compl x
    fun h ↦ let ⟨_, hs, hxs⟩ := mem_iUnion₂.mp h; (Finset.mem_filter.mp hs).2 hxs
  let δ : ℝ := min (min (r₀ / 2) (r_st / 2)) (r_bad / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr₀) (half_pos hr_st)) (half_pos hr_bad)
  have hcl_r₀ : closedBall x δ ⊆ ball x r₀ := closedBall_subset_ball
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀))
  by_cases hF_sub : F ⊆ closedBall x δ
  · exact ⟨F, univ, subset_inter subset_rfl (hF_sub.trans hcl_r₀),
      hF_conn.isPreconnected, isOpen_univ, mem_univ x, fun _ hw ↦ hw.1⟩
  have hF_out : (F \ closure (ball x δ)).Nonempty :=
    closure_ball x hδ_pos.ne' ▸ not_subset.mp hF_sub
  let Kδ : Set ℂ := F ∩ closedBall x δ
  have hcross : ∀ w ∈ Kδ, w.re = x.re ∨ w.im = x.im := fun w ⟨hwF, hwb⟩ ↦ by
    have hw_st : w ∈ ball x r_st := closedBall_subset_ball
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_st)) hwb
    have hw_bad : w ∈ ball x r_bad := closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hr_bad)) hwb
    obtain ⟨k, hkN, s, hsG, hws⟩ := by
      simpa only [mem_iUnion, exists_prop] using hN_cov ⟨hwF, hw_st⟩
    have hsL : s ∈ L := Finset.mem_biUnion.mpr ⟨k, hkN, hsG⟩
    have hxs : x ∈ s := by_contra fun hnot ↦ hbad_sub hw_bad
      (mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨hsL, hnot⟩, hws⟩)
    exact (hL_prop s hsL).2.imp (fun h ↦ h w hws x hxs) (fun h ↦ h w hws x hxs)
  -- Step 2: Obtain short axial neighborhoods inside `connectedComponentIn Kδ x` in all four rays.
  let C : Set ℂ := connectedComponentIn Kδ x
  have hxKδ : x ∈ Kδ := ⟨hx.1, mem_closedBall_self hδ_pos.le⟩
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    mem_connectedComponentIn_ray_nhd hF_cpt hF_conn hF_out hδ_pos hx.1 hcross (Or.inl rfl)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
    mem_connectedComponentIn_ray_nhd hF_cpt hF_conn hF_out hδ_pos hx.1 hcross (Or.inr (Or.inl rfl))
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := mem_connectedComponentIn_ray_nhd
    hF_cpt hF_conn hF_out hδ_pos hx.1 hcross (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨η₄, hη₄_pos, hη₄⟩ := mem_connectedComponentIn_ray_nhd
    hF_cpt hF_conn hF_out hδ_pos hx.1 hcross (Or.inr (Or.inr (Or.inr rfl)))
  -- Step 3: Intersect the four ray radii to enclose `F ∩ ball x η` inside `C`.
  let η : ℝ := min δ (min (min η₁ η₂) (min η₃ η₄))
  have hη_pos : 0 < η := lt_min hδ_pos (lt_min (lt_min hη₁_pos hη₂_pos) (lt_min hη₃_pos hη₄_pos))
  refine ⟨C, ball x η, (connectedComponentIn_subset Kδ x).trans (inter_subset_inter_right F hcl_r₀),
    isPreconnected_connectedComponentIn, isOpen_ball, mem_ball_self hη_pos, fun w ⟨hwF, hwb⟩ ↦ ?_⟩
  by_cases hwx : w = x
  · exact hwx ▸ mem_connectedComponentIn hxKδ
  have hwKδ : w ∈ Kδ := ⟨hwF, ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hwb)⟩
  have hw_lt : ‖w - x‖ < η := by simpa [dist_eq_norm] using mem_ball.mp hwb
  have happ : ∀ (t : ℝ) (e : ℂ) (ηe : ℝ), 0 < t → t ≤ ‖w - x‖ → η ≤ ηe →
      w = x + (t : ℂ) * e → (∀ s ∈ Ioo (0 : ℝ) ηe, x + (s : ℂ) * e ∈ Kδ → x + (s : ℂ) * e ∈ C) →
      w ∈ C := fun t e ηe ht0 htle hηle hweq hfn ↦
    hweq ▸ hfn t ⟨ht0, (htle.trans_lt hw_lt).trans_le hηle⟩ (hweq ▸ hwKδ)
  rcases hcross w hwKδ with hre | him
  · rcases lt_trichotomy w.im x.im with hlt | heq | hgt
    · exact happ (x.im - w.im) (-Complex.I) η₄ (sub_pos.mpr hlt)
        (by simpa [abs_of_neg (sub_neg.mpr hlt)] using Complex.abs_im_le_norm (w - x))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by apply Complex.ext <;> simp [hre]) hη₄
    · exact (hwx (Complex.ext hre heq)).elim
    · exact happ (w.im - x.im) Complex.I η₃ (sub_pos.mpr hgt)
        (by simpa [abs_of_pos (sub_pos.mpr hgt)] using Complex.abs_im_le_norm (w - x))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by apply Complex.ext <;> simp [hre]) hη₃
  · rcases lt_trichotomy w.re x.re with hlt | heq | hgt
    · exact happ (x.re - w.re) (-1) η₂ (sub_pos.mpr hlt)
        (by simpa [abs_of_neg (sub_neg.mpr hlt)] using Complex.abs_re_le_norm (w - x))
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by apply Complex.ext <;> simp [him]) hη₂
    · exact (hwx (Complex.ext heq him)).elim
    · exact happ (w.re - x.re) 1 η₁ (sub_pos.mpr hgt)
        (by simpa [abs_of_pos (sub_pos.mpr hgt)] using Complex.abs_re_le_norm (w - x))
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by apply Complex.ext <;> simp [him]) hη₁

private lemma finite_inter_dyadicStratification_nondyadic {F K Γ : Set ℂ} {m : ℕ → ℕ}
    {G : ℕ → Finset (Set ℂ)} (hF_cpt : IsCompact F) (hΓ_cl : IsClosed Γ)
    (hΓ_disj : Disjoint Γ K)
    (hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p)
    (hstrat : ∀ z ∈ F \ K, ∃ r > 0, ∃ N : ℕ, F ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s)
    {M : ℕ} {Ix Iy : Finset ℤ}
    (hΓ_coords : ∀ z ∈ Γ, (∃ i ∈ Ix, z.re = ((i : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M) ∨
      (∃ j ∈ Iy, z.im = ((j : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M)) :
    (F ∩ Γ).Finite := by
  classical
  have hex_z : ∀ z : ℂ, ∃ r > 0, ∃ N : ℕ,
      z ∈ F \ K → F ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s := fun z ↦
    if hz : z ∈ F \ K then let ⟨r, hr, N, hs⟩ := hstrat z hz; ⟨r, hr, N, fun _ ↦ hs⟩
    else ⟨1, zero_lt_one, 0, fun h ↦ (hz h).elim⟩
  choose r_z hr_z N_z hN_z using hex_z
  obtain ⟨pts, hpts_sub, hpts_fin, hpts_cov⟩ :=
    (hF_cpt.inter_right hΓ_cl).elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball (x := z) (ε := r_z z))
      fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (hr_z z)⟩
  let S_fin : Finset (Set ℂ) := (Finset.range (hpts_fin.toFinset.sup N_z + 1)).biUnion G
  have hcov_fin : F ∩ Γ ⊆ ⋃ s ∈ S_fin, (s ∩ Γ) := fun w ⟨hwF, hwΓ⟩ ↦ by
    obtain ⟨z, hz_pts, hw_b⟩ := mem_iUnion₂.mp (hpts_cov ⟨hwF, hwΓ⟩)
    have hz_diff : z ∈ F \ K :=
      ⟨(hpts_sub hz_pts).1, fun hzK ↦ disjoint_left.mp hΓ_disj (hpts_sub hz_pts).2 hzK⟩
    obtain ⟨k, hk_lt, s, hsG, hws⟩ := by
      simpa only [mem_iUnion, exists_prop] using hN_z z hz_diff ⟨hwF, hw_b⟩
    have hk_le := Finset.le_sup (f := N_z) (hpts_fin.mem_toFinset.mpr hz_pts)
    exact mem_iUnion₂.mpr ⟨s, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk_lt) (Nat.le_succ_of_le hk_le)), hsG⟩, hws, hwΓ⟩
  refine (S_fin.finite_toSet.biUnion fun s hs ↦ ?_).subset hcov_fin
  obtain ⟨k, _, hsG⟩ := Finset.mem_biUnion.mp hs
  rcases hG_seg k s hsG with ⟨p, rfl | rfl⟩
  · refine ((Ix.image fun i : ℤ ↦
        (⟨((i : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M, (p.2 : ℝ) * (2⁻¹ : ℝ) ^ m k⟩ : ℂ)).finite_toSet)
      |>.subset fun z ⟨hzs, hzΓ⟩ ↦ ?_
    have hzim := (mem_dyadicHSeg_iff.mp hzs).2
    rcases hΓ_coords z hzΓ with ⟨i, hi, hzre⟩ | ⟨j, _, hzim'⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, Complex.ext hzre.symm hzim.symm⟩)
    · exact (dyadic_ne_third_shifted p.2 j (m k) M (hzim.symm.trans hzim')).elim
  · refine ((Iy.image fun j : ℤ ↦
        (⟨(p.1 : ℝ) * (2⁻¹ : ℝ) ^ m k, ((j : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M⟩ : ℂ)).finite_toSet)
      |>.subset fun z ⟨hzs, hzΓ⟩ ↦ ?_
    have hzre := (mem_dyadicVSeg_iff.mp hzs).1
    rcases hΓ_coords z hzΓ with ⟨i, _, hzre'⟩ | ⟨j, hj, hzim⟩
    · exact (dyadic_ne_third_shifted p.1 i (m k) M (hzre.symm.trans hzre')).elim
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, Complex.ext hzre.symm hzim.symm⟩)

private lemma exists_conn_nhd_on_inter {F K : Set ℂ} {m : ℕ → ℕ} {G : ℕ → Finset (Set ℂ)}
    (hF_cpt : IsCompact F) (hF_conn : IsConnected F)
    (hK_cpt : IsCompact K) (hK_td : IsTotallyDisconnected K)
    (hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p)
    (hstrat : ∀ z ∈ F \ K, ∃ r > 0, ∃ N : ℕ, F ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s)
    {x : ℂ} (hxK : x ∈ K) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C O : Set ℂ, C ⊆ F ∩ ball x r₀ ∧ IsPreconnected C ∧ IsOpen O ∧ x ∈ O ∧ F ∩ O ⊆ C := by
  classical
  -- Step 1: Clopen-split `K` around `x` in `ball x (r₀ / 4)` and surround by a shifted grid `Γ`.
  have hr₄ : 0 < r₀ / 4 := by positivity
  have hcl_r₀ : closedBall x (r₀ / 4) ⊆ ball x r₀ := closedBall_subset_ball (by linarith)
  by_cases hF_sub : F ⊆ closedBall x (r₀ / 4)
  · exact ⟨F, univ, subset_inter subset_rfl (hF_sub.trans hcl_r₀),
      hF_conn.isPreconnected, isOpen_univ, mem_univ x, fun _ hw ↦ hw.1⟩
  obtain ⟨p₀, hp₀F, hp₀_out⟩ := not_subset.mp hF_sub
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : TotallyDisconnectedSpace K :=
    totallyDisconnectedSpace_subtype_iff.mpr fun t ht hpre ↦ hK_td t ht hpre
  let x₀ : K := ⟨x, hxK⟩
  obtain ⟨QK, hQK_clo, hcomp_QK, hQK_sub⟩ := exists_isClopen_between_connectedComponent x₀
    (isOpen_ball.preimage continuous_subtypeVal)
    (by rw [connectedComponent_eq_singleton x₀]; exact singleton_subset_iff.mpr (mem_ball_self hr₄))
  have hQK_ball : Subtype.val '' QK ⊆ ball x (r₀ / 4) := by
    rintro _ ⟨z, hzQ, rfl⟩; exact hQK_sub hzQ
  let K₁ : Set ℂ := Subtype.val '' QK
  let K₂ : Set ℂ := Subtype.val '' QKᶜ
  obtain ⟨Γ, M, Ix, Iy, hΓ_jord, hΓ_sep, hΓ_sub, hΓ_coords⟩ :=
    exists_isJordanCurve_separating_compact_of_open_nondyadic
      (hQK_clo.isClosed.isCompact.image continuous_subtypeVal)
      (isOpen_ball.sdiff (hQK_clo.compl.isClosed.isCompact.image continuous_subtypeVal).isClosed)
      (subset_sdiff.mpr ⟨hQK_ball,
        disjoint_image_of_injective Subtype.val_injective disjoint_compl_right⟩)
      ⟨x₀, hcomp_QK mem_connectedComponent, rfl⟩ (fun h ↦ hp₀_out (ball_subset_closedBall h.1))
  have hΓ_disj_K : Disjoint Γ K := by
    have hK₁₂ : K₁ ∪ K₂ = K := by
      rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
    rw [← hK₁₂, disjoint_union_right]
    exact ⟨disjoint_left.mpr fun z hz ↦ (hΓ_sub hz).2, disjoint_left.mpr fun z hz ↦ (hΓ_sub hz).1.2⟩
  have hfill_sub : filledHull Γ ⊆ closedBall x (r₀ / 4) := by
    have hcl_eq := filledHull_sphere x hr₄.le
    rw [← hcl_eq, ← subset_filledHull_iff, hcl_eq]
    exact fun z hz ↦ ball_subset_closedBall (hΓ_sub hz).1.1
  have hp₀_out_Γ : p₀ ∈ jordanOutside Γ := mem_jordanOutside_iff.mpr (mt (hfill_sub ·) hp₀_out)
  have hx_in_Γ : x ∈ jordanInside Γ := (jordanSeparates_iff.mp hΓ_sep).elim And.left fun h ↦
    (disjoint_left.mp (disjoint_jordanInside_jordanOutside Γ) h.2 hp₀_out_Γ).elim
  -- Step 2: Deduce finiteness of `F ∩ Γ` by comparing dyadic segments with `1/3`-shifted lines.
  have hFΓ_fin : (F ∩ Γ).Finite := finite_inter_dyadicStratification_nondyadic
    hF_cpt hΓ_jord.isClosed hΓ_disj_K hG_seg hstrat hΓ_coords
  -- Step 3: Remove the finitely many other boundary components from `jordanInside Γ`.
  let UΓ : Set ℂ := jordanInside Γ
  let KΓ : Set ℂ := F ∩ closure UΓ
  have hKΓ_cpt : IsCompact KΓ := hF_cpt.inter_right isClosed_closure
  have hp₀_not_clUΓ : p₀ ∉ closure UΓ :=
    hΓ_jord.closure_jordanInside ▸ mem_jordanOutside_iff.mp hp₀_out_Γ
  let C : Set ℂ := connectedComponentIn KΓ x
  let B_other : Set ℂ := ⋃ w ∈ (F ∩ Γ) \ C, connectedComponentIn KΓ w
  have hB_closed : IsClosed B_other := hFΓ_fin.sdiff.isClosed_biUnion fun w _ ↦
    if hw : w ∈ KΓ then by
      rw [connectedComponentIn_eq_image hw]
      have : CompactSpace KΓ := isCompact_iff_compactSpace.mp hKΓ_cpt
      exact (isClosed_connectedComponent.isCompact.image continuous_subtypeVal).isClosed
    else connectedComponentIn_eq_empty hw ▸ isClosed_empty
  have hx_not_B : x ∉ B_other := fun hxB ↦ by
    obtain ⟨w, hw_diff, hxw⟩ := mem_iUnion₂.mp hxB
    have hwKΓ : w ∈ KΓ :=
      ⟨hw_diff.1.1, hΓ_jord.closure_jordanInside ▸ subset_filledHull hw_diff.1.2⟩
    refine hw_diff.2 ?_
    dsimp only [C]
    rw [← connectedComponentIn_eq hxw]
    exact mem_connectedComponentIn hwKΓ
  refine ⟨C, UΓ \ B_other,
    (connectedComponentIn_subset KΓ x).trans
      (inter_subset_inter_right F (hΓ_jord.closure_jordanInside ▸ hfill_sub.trans hcl_r₀)),
    isPreconnected_connectedComponentIn, hΓ_jord.isOpen_jordanInside.sdiff hB_closed,
    ⟨hx_in_Γ, hx_not_B⟩, fun z ⟨hzF, hzU, hz_notB⟩ ↦ ?_⟩
  have hz_KΓ : z ∈ KΓ := ⟨hzF, subset_closure hzU⟩
  obtain ⟨w, hw_comp, hw_fr⟩ := nonempty_connectedComponentIn_inter_frontier hF_cpt hF_conn
    hΓ_jord.isOpen_jordanInside ⟨p₀, hp₀F, hp₀_not_clUΓ⟩ hz_KΓ
  rw [hΓ_jord.frontier_jordanInside] at hw_fr
  have hw_FΓ : w ∈ F ∩ Γ := ⟨(connectedComponentIn_subset KΓ z hw_comp).1, hw_fr⟩
  have hw_C : w ∈ C := by_contra fun hw_notC ↦ hz_notB (mem_iUnion₂.mpr
    ⟨w, ⟨hw_FΓ, hw_notC⟩, connectedComponentIn_eq hw_comp ▸ mem_connectedComponentIn hz_KΓ⟩)
  dsimp only [C] at hw_C ⊢
  rw [connectedComponentIn_eq hw_C, ← connectedComponentIn_eq hw_comp]
  exact mem_connectedComponentIn hz_KΓ

/-- **Local connectedness of dyadic-stratified planar continua**: if `F ⊆ ℂ` is compact and
connected, `K ⊆ ℂ` is compact and totally disconnected, and `F \ K` is locally contained in finite
unions of horizontal and vertical dyadic segments, then `F` is locally connected. -/
theorem locallyConnectedSpace_of_dyadicStratification {F K : Set ℂ} {m : ℕ → ℕ}
    {G : ℕ → Finset (Set ℂ)} (hF_cpt : IsCompact F) (hF_conn : IsConnected F)
    (hK_cpt : IsCompact K) (hK_td : IsTotallyDisconnected K)
    (hG_seg : ∀ k, ∀ s ∈ G k, ∃ p : ℤ × ℤ, s = dyadicHSeg (m k) p ∨ s = dyadicVSeg (m k) p)
    (hstrat : ∀ z ∈ F \ K, ∃ r > 0, ∃ N : ℕ, F ∩ ball z r ⊆ ⋃ k ∈ Finset.range N, ⋃ s ∈ G k, s) :
    LocallyConnectedSpace F := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x₀ U hU_nhds
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨C, O, hC_sub, hC_pre, hO_open, hxO, hFO_sub⟩ :
      ∃ C O : Set ℂ, C ⊆ F ∩ ball (x₀ : ℂ) r₀ ∧ IsPreconnected C ∧
        IsOpen O ∧ (x₀ : ℂ) ∈ O ∧ F ∩ O ⊆ C :=
    if hxK : (x₀ : ℂ) ∈ K then exists_conn_nhd_on_inter hF_cpt hF_conn hK_cpt hK_td hG_seg hstrat
      hxK hr₀
    else exists_conn_nhd_off_inter hF_cpt hF_conn hG_seg hstrat ⟨x₀.property, hxK⟩ hr₀
  refine ⟨Subtype.val ⁻¹' C,
    Filter.mem_of_superset ((hO_open.preimage continuous_subtypeVal).mem_nhds hxO)
      fun z hz ↦ hFO_sub ⟨z.property, hz⟩, ?_, fun z hz ↦ hr₀_sub (hC_sub hz).2⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set F) = C :=
    Subset.antisymm (image_preimage_subset _ _) fun y hy ↦ ⟨⟨y, (hC_sub hy).1⟩, hy, rfl⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
  exact hC_pre

private lemma normSq_combo_unit {ζ₁ ζ₂ : ℂ} (h₁ : ‖ζ₁‖ = 1) (h₂ : ‖ζ₂‖ = 1) (t : ℝ) :
    Complex.normSq ((1 - t) • ζ₁ + t • ζ₂) = 1 - t * (1 - t) * Complex.normSq (ζ₁ - ζ₂) := by
  have hsq₁ : ζ₁.re ^ 2 + ζ₁.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h₁
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, ← sq, ← sq] at this
  have hsq₂ : ζ₂.re ^ 2 + ζ₂.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h₂
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, ← sq, ← sq] at this
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, zero_mul, sub_zero, add_zero]
  linear_combination (1 - t) * hsq₁ + t * hsq₂

private lemma isPreconnected_image_halfDisk {f : ℂ → ℂ} {ζ₁ v : ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (σ : ℝ) :
    IsPreconnected (f '' {z ∈ ball (0 : ℂ) 1 | 0 < σ * ((z - ζ₁) / v).im}) := by
  have hconv : Convex ℝ {z ∈ ball (0 : ℂ) 1 | 0 < σ * ((z - ζ₁) / v).im} := by
    intro z₁ ⟨hb₁, hp₁⟩ z₂ ⟨hb₂, hp₂⟩ a b ha hb hab
    refine ⟨convex_ball (0 : ℂ) 1 hb₁ hb₂ ha hb hab, ?_⟩
    have hnum : a • z₁ + b • z₂ - ζ₁ = a • (z₁ - ζ₁) + b • (z₂ - ζ₁) := by
      calc a • z₁ + b • z₂ - ζ₁ = a • z₁ + b • z₂ - (a + b) • ζ₁ := by rw [hab, one_smul]
        _ = a • (z₁ - ζ₁) + b • (z₂ - ζ₁) := by module
    have him_eq : ((a • z₁ + b • z₂ - ζ₁) / v).im =
        a * ((z₁ - ζ₁) / v).im + b * ((z₂ - ζ₁) / v).im := by
      have hlin : (a • z₁ + b • z₂ - ζ₁) / v =
          (a : ℂ) * ((z₁ - ζ₁) / v) + (b : ℂ) * ((z₂ - ζ₁) / v) := by
        rw [hnum, Complex.real_smul, Complex.real_smul]
        ring
      rw [hlin]
      simp
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa [him_eq] using hp₂
    · rw [him_eq]
      nlinarith [mul_pos ha_pos hp₁, mul_nonneg hb hp₂.le]
  exact hconv.isPreconnected.image f (hf_diff.continuousOn.mono fun _ hz ↦ hz.1)

/-- **Torhorst–Carathéodory Jordan frontier theorem**: if `Ω ⊆ ℂ` is open, bounded, connected, and
simply connected with locally connected frontier `∂Ω`, `W = (closure Ω)ᶜ` is connected and
unbounded, and `Ω` is the connected component of `u₁ ∈ Ω` in `(closure W)ᶜ`, then `∂Ω` is a planar
Jordan curve. -/
theorem isJordanCurve_frontier_of_compl_closure_eq {Ω : Set ℂ} {u₁ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : IsBounded Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hu₁ : u₁ ∈ Ω)
    (hW_conn : IsConnected (closure Ω)ᶜ) (hW_unbdd : ¬ IsBounded (closure Ω)ᶜ)
    (hΩ_eq : Ω = connectedComponentIn (closure (closure Ω)ᶜ)ᶜ u₁)
    [LocallyConnectedSpace (frontier Ω)] :
    IsJordanCurve (frontier Ω) := by
  -- Step 1: Apply Carathéodory's theorem and reduce to injectivity of `f` on `sphere 0 1`.
  let W : Set ℂ := (closure Ω)ᶜ
  have hclWc_eq_int : (closure W)ᶜ = interior (closure Ω) := by rw [← interior_compl, compl_compl]
  have hΩ_eq_int : Ω = interior (closure Ω) := by
    conv_lhs => rw [hΩ_eq, hclWc_eq_int]
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      ((hΩ_conn.isPreconnected.subset_closure (interior_maximal subset_closure hΩ_open)
        interior_subset).subset_connectedComponentIn
        (interior_maximal subset_closure hΩ_open hu₁) subset_rfl)
  have hclW_eq : closure W = Ωᶜ := by rw [← compl_inj_iff, compl_compl, hclWc_eq_int, ← hΩ_eq_int]
  obtain ⟨f, hf_cont, hf_diff, hf_bij⟩ :=
    exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier hΩ_open hΩ_sc hΩ_bdd
  have hf_inj : InjOn f (ball 0 1) := hf_bij.injOn
  have hf_img : f '' ball 0 1 = Ω := hf_bij.image_eq
  have hf_fr : f '' sphere (0 : ℂ) 1 = frontier Ω := by
    simpa [frontier_ball (0 : ℂ) one_ne_zero, hf_img] using
      image_frontier_eq_frontier_image isOpen_ball isBounded_ball hf_diff hf_inj
        (by rwa [closure_ball (0 : ℂ) one_ne_zero]) (Set.eqOn_refl f _)
  suffices hfinj_sph : InjOn f (sphere (0 : ℂ) 1) by
    rw [← hf_fr]
    exact (isJordanCurve_sphere 0 zero_lt_one).image (hf_cont.mono sphere_subset_closedBall)
      hfinj_sph
  -- Step 2: Suppose `f ζ₁ = f ζ₂ = p` (`ζ₁ ≠ ζ₂`); form the Jordan loop `J = f '' [ζ₁, ζ₂]`.
  intro ζ₁ hζ₁ ζ₂ hζ₂ hf_eq
  by_contra hζ_ne
  let v : ℂ := ζ₂ - ζ₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ_ne)
  have hnorm_iff : ∀ t : ℝ, ((1 - t) • ζ₁ + t • ζ₂ ∈ ball (0 : ℂ) 1) ↔ t ∈ Ioo (0 : ℝ) 1 := by
    intro t
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      normSq_combo_unit (by simpa using hζ₁) (by simpa using hζ₂) t]
    have hmul : 0 < t * (1 - t) * Complex.normSq (ζ₁ - ζ₂) ↔ 0 < t * (1 - t) := by
      have hsymm : Complex.normSq (ζ₁ - ζ₂) = Complex.normSq v := by
        simpa [v, neg_sub] using Complex.normSq_neg v
      rw [hsymm]
      exact mul_pos_iff_of_pos_right (Complex.normSq_pos.mpr hv_ne)
    exact ⟨fun hlt ↦ by
      have hpos := hmul.mp (by linarith)
      exact ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ by linarith [hmul.mpr (mul_pos ht0 (sub_pos.mpr ht1))]⟩
  let p : ℂ := f ζ₁
  have hp_fr : p ∈ frontier Ω := hf_fr ▸ mem_image_of_mem f hζ₁
  have hp_not_Ω : p ∉ Ω := (hΩ_open.frontier_eq ▸ hp_fr).2
  let γ_map : unitInterval → ℂ := fun t ↦ f ((1 - (t : ℝ)) • ζ₁ + (t : ℝ) • ζ₂)
  let γ : Path p p :=
    { toFun := γ_map
      continuous_toFun := hf_cont.comp_continuous (by fun_prop) fun t ↦
        (convex_closedBall (0 : ℂ) 1) (sphere_subset_closedBall hζ₁) (sphere_subset_closedBall hζ₂)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      source' := by simp [γ_map, p]
      target' := by simpa [γ_map, p] using hf_eq.symm }
  let J : Set ℂ := range γ
  have hJ_eq : J = f '' segment ℝ ζ₁ ζ₂ := by
    ext w
    rw [segment_eq_image]
    exact ⟨by rintro ⟨t, rfl⟩; exact ⟨_, ⟨(t : ℝ), t.property, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩⟩
  have h_oo : ∀ u : unitInterval, ¬ (u = 0 ∨ u = 1) → (u : ℝ) ∈ Ioo (0 : ℝ) 1 := fun u hu ↦ by
    push Not at hu
    exact ⟨lt_of_le_of_ne u.property.1 (Subtype.coe_ne_coe.mpr hu.1.symm),
      lt_of_le_of_ne u.property.2 (Subtype.coe_ne_coe.mpr hu.2)⟩
  have h_end_p : ∀ u : unitInterval, u = 0 ∨ u = 1 → γ u = p := by
    rintro u (rfl | rfl); exacts [γ.source, γ.target]
  have h_mid_Ω : ∀ u : unitInterval, ¬ (u = 0 ∨ u = 1) → γ u ∈ Ω := fun u hu ↦
    hf_img ▸ mem_image_of_mem f ((hnorm_iff (u : ℝ)).mpr (h_oo u hu))
  have hJ_jord : IsJordanCurve J := by
    refine isJordanCurve_range_of_eq_or_eq_endpoints γ fun s t hst ↦ ?_
    by_cases hs01 : s = 0 ∨ s = 1
    · have ht01 : t = 0 ∨ t = 1 := by_contra fun ht ↦ hp_not_Ω (h_end_p s hs01 ▸ hst ▸ h_mid_Ω t ht)
      rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl <;> simp
    · have ht01 : ¬ (t = 0 ∨ t = 1) := fun ht ↦ hp_not_Ω (h_end_p t ht ▸ hst.symm ▸ h_mid_Ω s hs01)
      have hlin := hf_inj ((hnorm_iff _).mpr (h_oo s hs01)) ((hnorm_iff _).mpr (h_oo t ht01)) hst
      have hdiff : ((s : ℝ) - (t : ℝ)) • v = 0 := by
        calc ((s : ℝ) - (t : ℝ)) • (ζ₂ - ζ₁)
            = ((1 - (s : ℝ)) • ζ₁ + (s : ℝ) • ζ₂) - ((1 - (t : ℝ)) • ζ₁ + (t : ℝ) • ζ₂) := by module
          _ = 0 := sub_eq_zero.mpr hlin
      left
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hv_ne))
  have hJ_sub_Ωp : J ⊆ Ω ∪ {p} := by
    rintro _ ⟨t, rfl⟩
    exact if ht : t = 0 ∨ t = 1 then Or.inr (h_end_p t ht) else Or.inl (h_mid_Ω t ht)
  have hJ_sub_clΩ : J ⊆ closure Ω :=
    hJ_sub_Ωp.trans (union_subset subset_closure (singleton_subset_iff.mpr hp_fr.1))
  have hW_out : W ⊆ jordanOutside J := fun w hwW ↦ mem_jordanOutside_iff.mpr fun hw_fill ↦
    hW_unbdd ((mem_filledHull_iff.mp hw_fill).subset
      (hW_conn.isPreconnected.subset_connectedComponentIn hwW fun z hzW hzJ ↦ hzW (hJ_sub_clΩ hzJ)))
  have hin_sub_Ω : jordanInside J ⊆ Ω := by
    rw [← compl_subset_compl, ← hclW_eq, ← hJ_jord.closure_jordanOutside]
    exact closure_mono hW_out
  -- Step 3: Split `ball 0 1` into half-disks `H (±1)` and trap one in `jordanInside J`.
  let H : ℝ → Set ℂ := fun σ ↦ {z ∈ ball (0 : ℂ) 1 | 0 < σ * ((z - ζ₁) / v).im}
  have hline_seg : ∀ z ∈ ball (0 : ℂ) 1, ((z - ζ₁) / v).im = 0 → z ∈ segment ℝ ζ₁ ζ₂ := by
    intro z hz him0
    let t : ℝ := ((z - ζ₁) / v).re
    have hz_eq : z = (1 - t) • ζ₁ + t • ζ₂ := by
      have hmul : z - ζ₁ = (t : ℂ) * v := (div_eq_iff hv_ne).mp (Complex.ext rfl him0)
      calc z = ζ₁ + (z - ζ₁) := (add_sub_cancel ζ₁ z).symm
        _ = ζ₁ + t • (ζ₂ - ζ₁) := by rw [hmul, Complex.real_smul]
        _ = (1 - t) • ζ₁ + t • ζ₂ := by module
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := (hnorm_iff t).mp (hz_eq ▸ hz)
    rw [segment_eq_image]
    exact ⟨t, ⟨ht_oo.1.le, ht_oo.2.le⟩, hz_eq.symm⟩
  have hseg_im0 : ∀ z ∈ segment ℝ ζ₁ ζ₂, ((z - ζ₁) / v).im = 0 := by
    rw [segment_eq_image]
    rintro _ ⟨t, _, rfl⟩
    have h1 : (1 - t) • ζ₁ + t • ζ₂ - ζ₁ = t • v := by dsimp only [v]; module
    rw [h1, Complex.real_smul, mul_div_cancel_right₀ _ hv_ne, Complex.ofReal_im]
  have hH_disj_J : ∀ σ : ℝ, Disjoint (f '' H σ) J := fun σ ↦ by
    rw [disjoint_left]
    rintro w ⟨z, ⟨hz_b, hz_pos⟩, rfl⟩ hwJ
    rw [hJ_eq, segment_eq_image] at hwJ
    obtain ⟨_, ⟨t, ht_icc, rfl⟩, hfu⟩ := hwJ
    by_cases ht01 : t = 0 ∨ t = 1
    · have hfp : f ((1 - t) • ζ₁ + t • ζ₂) = p := by
        rcases ht01 with rfl | rfl; exacts [by simp [p], by simpa [p] using hf_eq.symm]
      exact hp_not_Ω (hfp ▸ hfu ▸ hf_img ▸ mem_image_of_mem f hz_b)
    · push Not at ht01
      have hu_b := (hnorm_iff t).mpr ⟨lt_of_le_of_ne ht_icc.1 ht01.1.symm,
        lt_of_le_of_ne ht_icc.2 ht01.2⟩
      rw [hf_inj hz_b hu_b hfu.symm,
        hseg_im0 _ (by rw [segment_eq_image]; exact ⟨t, ht_icc, rfl⟩), mul_zero] at hz_pos
      exact lt_irrefl 0 hz_pos
  have hH_in_or_out : ∀ σ : ℝ, f '' H σ ⊆ jordanInside J ∨ f '' H σ ⊆ jordanOutside J :=
    fun σ ↦ (isPreconnected_image_halfDisk hf_diff σ).subset_or_subset
      hJ_jord.isOpen_jordanInside hJ_jord.isOpen_jordanOutside
      (disjoint_jordanInside_jordanOutside J)
      (jordanInside_union_jordanOutside J ▸ (hH_disj_J σ).subset_compl_right)
  obtain ⟨σ, hσ_cases, hHσ_in⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ f '' H σ ⊆ jordanInside J := by
    rcases hH_in_or_out 1 with h1 | h1
    · exact ⟨1, Or.inl rfl, h1⟩
    · rcases hH_in_or_out (-1) with hm1 | hm1
      · exact ⟨-1, Or.inr rfl, hm1⟩
      · exfalso
        obtain ⟨w₀, hw₀_in⟩ := hJ_jord.jordanInside_nonempty
        obtain ⟨z₀, hz₀_b, rfl⟩ := hf_img ▸ hin_sub_Ω hw₀_in
        have him_ne : ((z₀ - ζ₁) / v).im ≠ 0 := fun h0 ↦
          disjoint_left.mp (disjoint_jordanInside_self J) hw₀_in
            (hJ_eq ▸ mem_image_of_mem f (hline_seg z₀ hz₀_b h0))
        exact disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hw₀_in
          ((lt_or_gt_of_ne him_ne).elim (fun hlt ↦ hm1 ⟨z₀, ⟨hz₀_b, by linarith⟩, rfl⟩)
            fun hgt ↦ h1 ⟨z₀, ⟨hz₀_b, by linarith⟩, rfl⟩)
  -- Step 4: Force `f` constant on `Vσ ∩ sphere 0 1`, contradicting arc non-constancy.
  have hσ_sq : σ * σ = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
  have hσ_norm : ‖(σ : ℂ)‖ = 1 := by rcases hσ_cases with rfl | rfl <;> simp
  let Vσ : Set ℂ := {z : ℂ | 0 < σ * ((z - ζ₁) / v).im}
  have hVσ_open : IsOpen Vσ := isOpen_lt continuous_const (by fun_prop)
  have hVσ_sph_ne : (Vσ ∩ sphere (0 : ℂ) 1).Nonempty := by
    let mid : ℂ := (1 - (1 / 2 : ℝ)) • ζ₁ + (1 / 2 : ℝ) • ζ₂
    have hmid_lt : ‖mid‖ < 1 := mem_ball_zero_iff.mp ((hnorm_iff (1 / 2)).mpr (by norm_num))
    let g : ℝ → ℂ := fun t ↦ mid + (t : ℂ) * ((σ : ℂ) * Complex.I * v)
    let T : ℝ := 2 / ‖v‖
    have hT_pos : 0 < T := div_pos two_pos (norm_pos_iff.mpr hv_ne)
    have hgT_gt : 1 ≤ ‖g T‖ := by
      have hnorm_term : ‖(T : ℂ) * ((σ : ℂ) * Complex.I * v)‖ = 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le,
          hσ_norm, Complex.norm_I, one_mul, one_mul, div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr hv_ne)]
      have htri2 := norm_sub_norm_le ((T : ℂ) * ((σ : ℂ) * Complex.I * v)) (-mid)
      have heq : (T : ℂ) * ((σ : ℂ) * Complex.I * v) - (-mid) = g T := by dsimp [g]; ring
      rw [heq, hnorm_term, norm_neg] at htri2
      linarith
    obtain ⟨t₀, ht₀_icc, ht₀_eq⟩ := intermediate_value_Icc hT_pos.le
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ ‖g t‖) (Icc 0 T))
      ⟨by simpa [g] using hmid_lt.le, hgT_gt⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_icc.1 fun h0 ↦ by
      subst h0
      simp only [g, Complex.ofReal_zero, zero_mul, add_zero] at ht₀_eq
      linarith
    refine ⟨g t₀, ?_, by simpa [mem_sphere_zero_iff_norm] using ht₀_eq⟩
    have hnum : g t₀ - ζ₁ = ((1 / 2 : ℂ) + ((t₀ * σ : ℝ) : ℂ) * Complex.I) * v := by
      dsimp only [g, mid, v]
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    change 0 < σ * ((g t₀ - ζ₁) / v).im
    rw [hnum, mul_div_cancel_right₀ _ hv_ne]
    have : (1 / 2 : ℂ).im = 0 := by norm_num
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, this, zero_add]
    nlinarith [hσ_sq, ht₀_pos]
  have heq_const : EqOn f (fun _ ↦ p) (Vσ ∩ sphere (0 : ℂ) 1) := fun ζ ⟨hζ_V, hζ_sph⟩ ↦ by
    have hζ_norm : ‖ζ‖ = 1 := by simpa using hζ_sph
    let rseq : ℕ → ℂ := fun n ↦ (1 - 1 / ((n : ℝ) + 1)) • ζ
    have hr_tend : Filter.Tendsto rseq Filter.atTop (𝓝 ζ) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := ζ))
      rwa [sub_zero, one_smul] at h1
    have hr_ball : ∀ n : ℕ, rseq n ∈ ball (0 : ℂ) 1 := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 1) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hn_pos.le)
      rw [mem_ball_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg h0]
      exact sub_lt_self 1 (div_pos one_pos hn_pos)
    have hfr_tend : Filter.Tendsto (f ∘ rseq) Filter.atTop (𝓝 (f ζ)) :=
      (hf_cont ζ (sphere_subset_closedBall hζ_sph)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rseq hr_tend
          (Filter.Eventually.of_forall fun n ↦ ball_subset_closedBall (hr_ball n)))
    have hfr_ev : ∀ᶠ n in Filter.atTop, (f ∘ rseq) n ∈ closure (jordanInside J) := by
      filter_upwards [hr_tend.eventually (hVσ_open.mem_nhds hζ_V)] with n hnV
      exact subset_closure (hHσ_in ⟨rseq n, ⟨hr_ball n, hnV⟩, rfl⟩)
    have hfζ_cl : f ζ ∈ closure (jordanInside J) := isClosed_closure.mem_of_tendsto hfr_tend hfr_ev
    rw [hJ_jord.closure_jordanInside, ← jordanInside_union_self J] at hfζ_cl
    have hfζ_not_Ω : f ζ ∉ Ω := (hΩ_open.frontier_eq ▸ (hf_fr ▸ mem_image_of_mem f hζ_sph)).2
    exact (hfζ_cl.elim (Or.inl ∘ (hin_sub_Ω ·)) (hJ_sub_Ωp ·)).resolve_left hfζ_not_Ω
  exact not_eqOn_const_inter_sphere_of_injOn zero_lt_one hVσ_open
    (hf_cont.mono inter_subset_right) hf_diff hf_inj hVσ_sph_ne p heq_const

/-- **Whyburn's Planar Separation Theorem** (Whyburn 1964, Ch. II, p. 34): if `V₁ ⊆ ℂ` is compact,
`V₂ ⊆ ℂ` is closed, and `V₁ ∩ V₂` is totally disconnected, then for any `v₁ ∈ V₁ \ V₂`,
`v₂ ∈ V₂ \ V₁`, and `ε > 0`, there exists a planar Jordan curve `γ ⊆ ℂ` separating `v₁` and `v₂`
such that `Disjoint γ ((V₁ \ V₂) ∪ (V₂ \ V₁))` and `γ ⊆ Metric.thickening ε V₁`. -/
theorem exists_isJordanCurve_separates_of_totallyDisconnected_inter {V₁ V₂ : Set ℂ}
    (hV₁ : IsCompact V₁) (hV₂ : IsClosed V₂) (hinter : IsTotallyDisconnected (V₁ ∩ V₂))
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ V₁ \ V₂) (hv₂ : v₂ ∈ V₂ \ V₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Set ℂ, IsJordanCurve γ ∧ JordanSeparates γ v₁ v₂ ∧
      Disjoint γ ((V₁ \ V₂) ∪ (V₂ \ V₁)) ∧ γ ⊆ thickening ε V₁ := by
  obtain ⟨Ω, W, u₁, u₂, m, G, hperm, hΩo, hΩc, hΩb, hΩsc, hu₁, _, hWc, hWu, hu₂,
    hWeq, hΩeq, hfrc, _, hfr_disj, hfr_thick, hG_seg, hstrat⟩ :=
    exists_whyburnDomain hV₁ hV₂ hinter hv₁ hv₂ hε
  have hfr_cpt : IsCompact (frontier Ω) := (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hΩb.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : LocallyConnectedSpace (frontier Ω) := locallyConnectedSpace_of_dyadicStratification
    hfr_cpt hfrc (hV₁.inter_right hV₂) hinter hG_seg fun z hz ↦
      let ⟨r, hr, N, _, hs⟩ := hstrat z hz; ⟨r, hr, N, hs⟩
  have hγ_jord : IsJordanCurve (frontier Ω) := isJordanCurve_frontier_of_compl_closure_eq
    hΩo hΩc hΩb hΩsc hu₁ (hWeq ▸ hWc) (hWeq ▸ hWu) (hWeq ▸ hΩeq)
  have hdom : IsJordanDomain Ω := ⟨hΩo, hΩc, hΩb, hγ_jord⟩
  have hu₂_out : u₂ ∈ jordanOutside (frontier Ω) := by
    rwa [jordanOutside_def, ← hγ_jord.closure_jordanInside, hdom.jordanInside_frontier, ← hWeq]
  have hsep_u : JordanSeparates (frontier Ω) u₁ u₂ :=
    jordanSeparates_iff.mpr (Or.inl ⟨hdom.jordanInside_frontier.symm ▸ hu₁, hu₂_out⟩)
  exact ⟨frontier Ω, hγ_jord,
    by rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hsep_u, hsep_u.symm],
    hfr_disj, hfr_thick.trans (thickening_mono (half_lt_self hε).le V₁)⟩

private lemma mem_seg_neg_one_three {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 3) :
    (x : ℂ) ∈ segment ℝ (-1 : ℂ) 3 := by
  rw [segment_eq_image]
  refine ⟨(x + 1) / 4, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- No Jordan curve disjoint from `sphere 0 1 ∪ segment ℝ (-1) 3` separates `Complex.I` and `0`
in `ℂ` (showing `exists_isJordanCurve_separates_of_disjoint` does not apply to this pair). -/
theorem not_exists_isJordanCurve_separates_disjoint_circle_and_diameter :
    ¬ ∃ γ : Set ℂ, IsJordanCurve γ ∧ JordanSeparates γ Complex.I 0 ∧
      Disjoint γ (sphere (0 : ℂ) 1 ∪ segment ℝ (-1 : ℂ) 3) := by
  rintro ⟨γ, _, hsep, hdisj⟩
  have hrk : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hunion_pre : IsPreconnected (sphere (0 : ℂ) 1 ∪ segment ℝ (-1 : ℂ) 3) :=
    (isConnected_sphere hrk (0 : ℂ) zero_le_one).isPreconnected.union'
      ⟨1, by simp, by simpa using mem_seg_neg_one_three (x := 1) (by norm_num) (by norm_num)⟩
      (convex_segment (-1 : ℂ) 3).isPreconnected
  have hI_mem : Complex.I ∈ sphere (0 : ℂ) 1 ∪ segment ℝ (-1 : ℂ) 3 := Or.inl (by simp)
  have h0_seg : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 3 := by
    simpa using mem_seg_neg_one_three (x := 0) (by norm_num) (by norm_num)
  exact hsep.connectedComponentIn_ne (connectedComponentIn_eq
    (hunion_pre.subset_connectedComponentIn hI_mem hdisj.symm.subset_compl_right (Or.inr h0_seg)))

/-- Concrete witness for `exists_isJordanCurve_separates_of_totallyDisconnected_inter` on
`V₁ = sphere 0 1` and `V₂ = segment ℝ (-1) 3` (which intersect in `{-1, 1}`). -/
theorem exists_isJordanCurve_separates_circle_and_diameter {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Set ℂ, IsJordanCurve γ ∧ JordanSeparates γ Complex.I 0 ∧
      Disjoint γ ((sphere (0 : ℂ) 1 \ segment ℝ (-1 : ℂ) 3) ∪
        (segment ℝ (-1 : ℂ) 3 \ sphere (0 : ℂ) 1)) ∧
      γ ⊆ thickening ε (sphere (0 : ℂ) 1) ∧ (γ ∩ {-1, 1}).Nonempty := by
  have hinter_eq : sphere (0 : ℂ) 1 ∩ segment ℝ (-1 : ℂ) 3 = {-1, 1} := by
    ext z
    simp only [mem_inter_iff, mem_sphere_zero_iff_norm, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hnorm, hz_seg⟩ ↦ ?_, by rintro (rfl | rfl); exacts [
      ⟨by simp, left_mem_segment ℝ (-1 : ℂ) 3⟩,
      ⟨by simp, by simpa using mem_seg_neg_one_three (x := 1) (by norm_num) (by norm_num)⟩]⟩
    rw [segment_eq_image] at hz_seg
    obtain ⟨t, _, htz⟩ := hz_seg
    dsimp only at htz
    subst htz
    have hz_im : ((1 - t) • (-1 : ℂ) + t • (3 : ℂ)).im = 0 := by
      rw [Complex.real_smul, Complex.real_smul]
      simp
    have hsq : ((1 - t) • (-1 : ℂ) + t • (3 : ℂ)).re ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_im] at h
      linarith
    exact (sq_eq_one_iff.mp hsq).symm.imp (fun hre ↦ Complex.ext hre (hz_im.trans (by simp)))
      fun hre ↦ Complex.ext hre (hz_im.trans (by simp))
  have hinter_td : IsTotallyDisconnected (sphere (0 : ℂ) 1 ∩ segment ℝ (-1 : ℂ) 3) := by
    rw [hinter_eq]
    intro t ht hpre x hx y hy
    have hnot_both : ¬ ((-1 : ℂ) ∈ t ∧ (1 : ℂ) ∈ t) := fun ⟨hm1, hp1⟩ ↦ by
      obtain ⟨z, hzt, hz0⟩ : (0 : ℝ) ∈ Complex.re '' t :=
        (hpre.image Complex.re Complex.continuous_re.continuousOn).Icc_subset
          (a := -1) (b := 1) ⟨-1, hm1, by simp⟩ ⟨1, hp1, by simp⟩ ⟨by norm_num, by norm_num⟩
      rcases ht hzt with rfl | rfl <;> simp at hz0
    rcases ht hx with rfl | rfl <;> rcases ht hy with rfl | rfl <;>
      first | rfl | exact (hnot_both ⟨hx, hy⟩).elim | exact (hnot_both ⟨hy, hx⟩).elim
  have hv₁ : Complex.I ∈ sphere (0 : ℂ) 1 \ segment ℝ (-1 : ℂ) 3 := ⟨by simp, fun hseg ↦ by
    rw [segment_eq_image] at hseg
    obtain ⟨t, _, ht_eq⟩ := hseg
    dsimp only at ht_eq
    have him := congrArg Complex.im ht_eq
    rw [Complex.real_smul, Complex.real_smul] at him
    simp at him⟩
  have hv₂ : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 3 \ sphere (0 : ℂ) 1 :=
    ⟨by simpa using mem_seg_neg_one_three (x := 0) (by norm_num) (by norm_num), by simp⟩
  obtain ⟨γ, hγ, hsep, hdisj, hthick⟩ := exists_isJordanCurve_separates_of_totallyDisconnected_inter
    (isCompact_sphere 0 1) (isClosed_segment_complex (-1) 3) hinter_td hv₁ hv₂ hε
  refine ⟨γ, hγ, hsep, hdisj, hthick, by_contra fun hemp ↦
    not_exists_isJordanCurve_separates_disjoint_circle_and_diameter ⟨γ, hγ, hsep,
      disjoint_left.mpr fun z hzγ hz_union ↦ ?_⟩⟩
  by_cases hz_inter : z ∈ sphere (0 : ℂ) 1 ∩ segment ℝ (-1 : ℂ) 3
  · rw [hinter_eq] at hz_inter; exact hemp ⟨z, hzγ, hz_inter⟩
  · exact disjoint_left.mp hdisj hzγ (hz_union.imp (fun h1 ↦ ⟨h1, fun h2 ↦ hz_inter ⟨h1, h2⟩⟩)
      fun h2 ↦ ⟨h2, fun h1 ↦ hz_inter ⟨h1, h2⟩⟩)

end PlanarSeparation
