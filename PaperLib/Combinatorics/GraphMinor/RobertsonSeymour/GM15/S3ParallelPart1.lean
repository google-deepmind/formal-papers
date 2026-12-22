/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Collar

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
# Graph Minors XV, (3.4): Parallel Paths Across a Region

This file gives the proof of **Graph Minors XV, (3.4)**, pages 122–123, in a chart of the closed
disc $\bar\Lambda$ in which the paths $P_1, \dots, P_{k-1}$ are vertical chords
(`theorem_3_4_of_chart`). Given a `Σ`-span `(H, η, T)` of order `θ`, a region `Λ` of `H` bounded by
a circuit containing distinct vertices `v₁, …, v_{2k}` in order such that `{v₁, …, v_{2k}}` is free
with respect to `T`, and the drawing `H' = H ∪ P₁ ∪ … ∪ P_{k-1}`, it shows that `H'` with the
induced tangle is a `Σ`-span of order `θ`, and that the regions `r₁, r₂ ⊆ Λ` of `H'` incident with
`v_k, v_{2k}` satisfy `d'(r₁, r₂) ≥ 2k - 6` and `d'(v_k, v_{2k}) ≥ 2k - 8`.
`GraphMinor/GM15/Section3Given.lean` gets such a chart for any such `H'`.

The proof follows Robertson and Seymour, *Graph Minors. XV. Giant Steps*, pages 122–123.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval

universe u v w

/-! ## 1. Tangle Metric Bounds Between Incident Regions, Vertices, and Edges -/

section MetricBounds

variable {S : Type w} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]

/-- If `d` is the metric of a respectful tangle `(H, θ, T)`, `r ∈ H.R`, `e ∈ H.E`, and
`e ⊆ closure r`, then `d r e ≤ 2` and `d e r ≤ 2`. -/
theorem hasTangleMetric_region_edge_le (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hd : HasTangleMetric H θ T d)
    {r e : Set S} (hr : r ∈ H.R) (he : e ∈ H.E) (her : e ⊆ closure r) :
    d r e ≤ 2 ∧ d e r ≤ 2 := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hhd := hd
  obtain ⟨hResp, K, ins, hK, hds, hdeq⟩ := hd
  have hP := hK.2.1
  obtain ⟨y, hy⟩ := he.1
  have hdisj : Disjoint e K.U := disjoint_left.mpr fun z hz hzK => by
    have hzV : z ∈ H.V := by
      have hV_eq : H.V = H.U ∩ K.U := hP.1.symm
      rw [hV_eq]
      exact ⟨(he.2.1 hz).1, hzK⟩
    exact (he.2.1 hz).2 hzV
  obtain ⟨r', hr', hyr'⟩ := exists_region_of_notMem (disjoint_left.mp hdisj hy)
  have her' : e ⊆ r' := subset_region hr' he.2.2.1.isConnected.isPreconnected hdisj hy hyr'
  obtain ⟨z, hzr', hzr⟩ := mem_closure_iff.mp (her hy) r' (region_isOpen hr') hyr'
  have hle : tangleMetric H K ins θ r e ≤ 2 :=
    GM14.tangleMetric_region_edge_le hS hResp hK hds hr he hr' her' ⟨z, hzr, hzr'⟩
  have hre : d r e ≤ 2 := by
    rw [hdeq r (Or.inr hr) e (Or.inl (Or.inr he))]
    exact hle
  have her_le : d e r ≤ 2 := by
    have hsymm := (gm15_theorem_9_1 H θ T d hS inferInstance hhd).2.2.2.1 e (Or.inl (Or.inr he)) r
        (Or.inr hr)
    omega
  exact ⟨hre, her_le⟩

/-- In the setup of XV (3.4), if `2 * (k - 1) ≤ d' e₁ e₂` where `e₁ ⊆ closure r₂`,
`e₂ ⊆ closure r₁`, `v_k ∈ closure r₁`, and `v_{2k} ∈ closure r₂`, then
`2 * k - 6 ≤ d' r₁ r₂` and `2 * k - 8 ≤ d' {v_k} {v_{2k}}` (Graph Minors XV, page 123). -/
theorem tangleMetric_bounds_of_parallel_paths (hS : IsClosedSurface S)
    {H' : Drawing S} {θ k : ℕ}
    {T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d' : Set S → Set S → ℕ}
    (hd' : HasTangleMetric H' θ T' d')
    {r₁ r₂ e₁ e₂ : Set S} {v₁ v₂ : S}
    (hr₁ : r₁ ∈ H'.R) (hr₂ : r₂ ∈ H'.R)
    (he₁ : e₁ ∈ H'.E) (he₂ : e₂ ∈ H'.E)
    (he₁_r₂ : e₁ ⊆ closure r₂) (he₂_r₁ : e₂ ⊆ closure r₁)
    (hv₁ : v₁ ∈ H'.V) (hv₂ : v₂ ∈ H'.V)
    (hv₁_r₁ : v₁ ∈ closure r₁) (hv₂_r₂ : v₂ ∈ closure r₂)
    (hdist : 2 * (k - 1) ≤ d' e₁ e₂) :
    2 * k - 6 ≤ d' r₁ r₂ ∧ 2 * k - 8 ≤ d' {v₁} {v₂} := by
  obtain ⟨_, _, _, hsymm, htri, hvr, _⟩ := gm15_theorem_9_1 H' θ T' d' hS inferInstance hd'
  have hr₁A : r₁ ∈ H'.A := Or.inr hr₁
  have hr₂A : r₂ ∈ H'.A := Or.inr hr₂
  have he₁A : e₁ ∈ H'.A := Or.inl (Or.inr he₁)
  have he₂A : e₂ ∈ H'.A := Or.inl (Or.inr he₂)
  have hv₁A : ({v₁} : Set S) ∈ H'.A := Or.inl (Or.inl ⟨v₁, hv₁, rfl⟩)
  have hv₂A : ({v₂} : Set S) ∈ H'.A := Or.inl (Or.inl ⟨v₂, hv₂, rfl⟩)
  have h_e₁_r₂ : d' e₁ r₂ ≤ 2 := (hasTangleMetric_region_edge_le hS hd' hr₂ he₁ he₁_r₂).2
  have h_r₁_e₂ : d' r₁ e₂ ≤ 2 := (hasTangleMetric_region_edge_le hS hd' hr₁ he₂ he₂_r₁).1
  have h_r₂_r₁ : d' r₂ r₁ = d' r₁ r₂ := hsymm r₂ hr₂A r₁ hr₁A
  have h_tri1 : d' e₁ e₂ ≤ d' e₁ r₂ + d' r₂ e₂ := htri e₁ he₁A r₂ hr₂A e₂ he₂A
  have h_tri2 : d' r₂ e₂ ≤ d' r₂ r₁ + d' r₁ e₂ := htri r₂ hr₂A r₁ hr₁A e₂ he₂A
  have h_r₁_r₂ : 2 * k - 6 ≤ d' r₁ r₂ := by omega
  have hE_ne : H'.E.Nonempty := ⟨e₁, he₁⟩
  have h_v₁_r₁ : d' {v₁} r₁ ≤ 1 := hvr hE_ne v₁ hv₁ r₁ hr₁ hv₁_r₁
  have h_r₁_v₁ : d' r₁ {v₁} = d' {v₁} r₁ := hsymm r₁ hr₁A {v₁} hv₁A
  have h_v₂_r₂ : d' {v₂} r₂ ≤ 1 := hvr hE_ne v₂ hv₂ r₂ hr₂ hv₂_r₂
  have h_tri3 : d' r₁ r₂ ≤ d' r₁ {v₁} + d' {v₁} r₂ := htri r₁ hr₁A {v₁} hv₁A r₂ hr₂A
  have h_tri4 : d' {v₁} r₂ ≤ d' {v₁} {v₂} + d' {v₂} r₂ := htri {v₁} hv₁A {v₂} hv₂A r₂ hr₂A
  refine ⟨h_r₁_r₂, by omega⟩

end MetricBounds

/-! ## 2. Disc Charts Matching a Prescribed Boundary Circle Homeomorphism -/

section DiscChartWithBd

variable {S : Type w} [TopologicalSpace S]

/-- Given a closed disc `Δ ⊆ S` and a boundary homeomorphism `p : Circle ≃ₜ discBd Δ`, there exists
a chart `IsChart Δ h g` such that `g w = (p w).1` for every `w : Circle`. -/
theorem exists_isChart_with_bd {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (p : Circle ≃ₜ discBd Δ) :
    ∃ h g, IsChart Δ h g ∧ ∀ w : Circle, g w = (p w).val := by
  obtain ⟨h', g', cD⟩ := hΔ.exists_isChart
  have hbdΔ : discBd Δ ⊆ Δ := Surface.discBd_subset Δ
  obtain ⟨r, hr⟩ := exists_homeomorph_image (cD.hc.mono hbdΔ)
    (cD.gc.mono (cD.image_subset hbdΔ)) (cD.gh.mono hbdΔ)
  obtain ⟨o, ho⟩ := exists_circle_sphere
  obtain ⟨h₀, k₀, m₀, hv₀⟩ := exists_bdMatch ((o.symm.trans p).trans r)
  rw [cD.bd] at m₀
  have hoS : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := ⟨o⟩
  obtain ⟨Ψ, hΨ, hΨi⟩ := exists_plane_homeomorph hoS hoS m₀
  rw [closedInner_sphere] at hΨi
  have hΨ_maps : MapsTo Ψ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    fun z hz => hΨi ▸ mem_image_of_mem Ψ hz
  have hΨsymm_maps : MapsTo Ψ.symm (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro w hw
    rw [← hΨi] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    simpa using hz
  have hh₀ : ∀ w : Circle, h₀ w = h' (p w).val := fun w => by
    have h1 := hv₀ (o w)
    rw [ho w] at h1
    rw [h1]
    simp [hr]
  let h : S → ℂ := fun x => Ψ.symm (h' x)
  let g : ℂ → S := fun z => g' (Ψ z)
  have hg_w : ∀ w : Circle, g w = (p w).val := fun w => by
    have hw : (w : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    change g' (Ψ w) = (p w).val
    rw [hΨ hw, hh₀ w, cD.gh (hbdΔ (p w).property)]
  have h_left : LeftInvOn h g (closedBall (0 : ℂ) 1) := fun z hz => by
    change Ψ.symm (h' (g' (Ψ z))) = z
    rw [cD.hg (hΨ_maps hz), Ψ.symm_apply_apply]
  have hg_sph : g '' sphere (0 : ℂ) 1 = discBd Δ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      let w : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
      exact hg_w w ▸ (p w).property
    · intro hx
      obtain ⟨w, hw⟩ := p.surjective ⟨x, hx⟩
      exact ⟨w, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w),
        (hg_w w).trans (congrArg Subtype.val hw)⟩
  refine ⟨h, g, ⟨Ψ.symm.continuous.comp_continuousOn cD.hc,
    cD.gc.comp Ψ.continuous.continuousOn hΨ_maps,
    hΨsymm_maps.comp cD.hm, cD.gm.comp hΨ_maps,
    fun x hx => by change g' (Ψ (Ψ.symm (h' x))) = x; rw [Ψ.apply_symm_apply, cD.gh hx],
    h_left, ?_⟩, hg_w⟩
  rw [← hg_sph, (h_left.mono sphere_subset_closedBall).image_image]

/-- For any chart `c : IsChart Δ h g`, `g '' ball (0 : ℂ) 1 = Δ \ discBd Δ`. -/
theorem IsChart.g_ball {Δ : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart Δ h g) :
    g '' ball (0 : ℂ) 1 = Δ \ discBd Δ := by
  have hball_eq : ball (0 : ℂ) 1 = closedBall (0 : ℂ) 1 \ sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_ball_zero_iff, mem_sdiff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm,
      lt_iff_le_and_ne]
  rw [hball_eq, c.g_sdiff Subset.rfl sphere_subset_closedBall, c.g_closedBall, c.g_sphere]

end DiscChartWithBd

/-! ## 3. Lifting `IsListedInOrderOn` Along a Fixed Circle Homeomorphism -/

section LiftOrder

variable {S : Type w} [TopologicalSpace S]

/-- If `Circle.exp x = Circle.exp y`, then `x - y = k * (2 * Real.pi)` for some `k : ℤ`. -/
theorem circle_exp_eq_iff_sub_eq_int_mul {x y : ℝ} :
    Circle.exp x = Circle.exp y ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hx : Circle.exp x = ee (x / (2 * Real.pi)) := by
    unfold ee
    rw [mul_div_cancel₀ _ hpi]
  have hy : Circle.exp y = ee (y / (2 * Real.pi)) := by
    unfold ee
    rw [mul_div_cancel₀ _ hpi]
  rw [hx, hy, ee_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg (· * (2 * Real.pi)) hk
    change (x / (2 * Real.pi)) * (2 * Real.pi) = (y / (2 * Real.pi) + k) * (2 * Real.pi) at this
    rw [div_mul_cancel₀ _ hpi, add_mul, div_mul_cancel₀ _ hpi] at this
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hx_eq : x = y + k * (2 * Real.pi) := by linarith
    rw [hx_eq, add_div, mul_div_cancel_right₀ _ hpi]

/-- Two angles in `[θ₀, θ₀ + 2π)` with the same `Circle.exp` are equal. -/
theorem eq_of_circle_exp_eq_of_mem_Ico {θ₀ x y : ℝ}
    (hx : x ∈ Ico θ₀ (θ₀ + 2 * Real.pi)) (hy : y ∈ Ico θ₀ (θ₀ + 2 * Real.pi))
    (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨k, hk⟩ := circle_exp_eq_iff_sub_eq_int_mul.mp h
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_gt : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [hx.1, hy.2]
  have hk_lt : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hx.2, hy.1]
  have hk1 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right hk_gt hpi.le
  have hk2 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hk_lt hpi.le
  have hk0 : k = 0 := by exact_mod_cast (by omega : -1 < k ∧ k < 1 → k = 0) ⟨by exact_mod_cast hk1,
      by exact_mod_cast hk2⟩
  subst hk0
  norm_num at hk
  linarith

/-- Given a fixed circle homeomorphism `g_circ : Circle ≃ₜ C` and a list `l : List S` with
`GM12.IsListedInOrderOn C l` whose elements at indices `0`, `1`, and `idx₂` (`1 < idx₂ < l.length`)
match `g_circ (Circle.exp θ₀)`, `g_circ (Circle.exp θ₁)`, `g_circ (Circle.exp θ₂)` with
`θ₀ < θ₁ < θ₂ < θ₀ + 2π`, there exists a strictly increasing sequence `Θ : ℕ → ℝ` with
`Θ 0 = θ₀`, `Θ i < θ₀ + 2π` for `i < l.length`, and `(g_circ (Circle.exp (Θ i))).1 = l[i]`. -/
theorem exists_increasing_angles_of_isListedInOrderOn
    {C : Set S} (g_circ : Circle ≃ₜ C) {l : List S}
    (hl_ord : GM12.IsListedInOrderOn C l)
    {θ₀ θ₁ θ₂ : ℝ} {idx₂ : ℕ}
    (hidx₁ : 1 < idx₂) (hidx₂ : idx₂ < l.length)
    (hθ₀₁ : θ₀ < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂_bd : θ₂ < θ₀ + 2 * Real.pi)
    (hl0 : (g_circ (Circle.exp θ₀)).val = l[0]'(by omega))
    (hl1 : (g_circ (Circle.exp θ₁)).val = l[1]'(by omega))
    (hl2 : (g_circ (Circle.exp θ₂)).val = l[idx₂]'hidx₂) :
    ∃ Θ : ℕ → ℝ,
      StrictMono Θ ∧
      Θ 0 = θ₀ ∧
      (∀ i < l.length, Θ i < θ₀ + 2 * Real.pi) ∧
      (∀ (i : ℕ) (hi : i < l.length), (g_circ (Circle.exp (Θ i))).val = l[i]'hi) ∧
      (∀ (i : ℕ) (hi : i < l.length) (θ : ℝ),
        θ ∈ Ico θ₀ (θ₀ + 2 * Real.pi) → (g_circ (Circle.exp θ)).val = l[i]'hi → Θ i = θ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨f_l, t_l, ht_l_mono, ht_l_bd, ht_l_val⟩ := hl_ord
  let h_rel : Circle ≃ₜ Circle := f_l.trans g_circ.symm
  have hh_rel_val : ∀ (i : ℕ) (hi : i < l.length),
      (g_circ (h_rel (Circle.exp (t_l i)))).val = l[i]'hi := by
    intro i hi
    change (g_circ (g_circ.symm (f_l (Circle.exp (t_l i))))).val = l[i]'hi
    rw [Homeomorph.apply_symm_apply]
    exact ht_l_val i hi
  have hh_rel_eq : ∀ (i : ℕ) (hi : i < l.length) (θ : ℝ),
      (g_circ (Circle.exp θ)).val = l[i]'hi → h_rel (Circle.exp (t_l i)) = Circle.exp θ := by
    intro i hi θ hθ
    apply g_circ.injective
    apply Subtype.ext
    rw [hh_rel_val i hi, hθ]
  let γ : C(unitInterval, Circle) :=
    ⟨fun u => h_rel (Circle.exp (t_l 0 + 2 * Real.pi * (u : ℝ))),
      h_rel.continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩
  have hγ0 : γ 0 = Circle.exp θ₀ := by
    change h_rel (Circle.exp (t_l 0 + 2 * Real.pi * 0)) = Circle.exp θ₀
    rw [mul_zero, add_zero]
    exact hh_rel_eq 0 (by omega) θ₀ hl0
  obtain ⟨Γ, hΓ_exp, hΓ0⟩ :=
    Circle.isCoveringMap_exp.exists_path_lifts γ θ₀ hγ0
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let m : ℝ → ℝ := fun u => Γ (P u) / (2 * Real.pi)
  have hm_cont : ContinuousOn m (Icc 0 1) :=
    ((Γ.continuous.comp continuous_projIcc).div_const _).continuousOn
  have hm_ee : ∀ u ∈ Icc (0 : ℝ) 1, ee (m u) = h_rel (Circle.exp (t_l 0 + 2 * Real.pi * u)) := by
    intro u hu
    unfold ee m
    rw [mul_div_cancel₀ _ (ne_of_gt hpi)]
    have h1 := congrFun hΓ_exp (P u)
    change Circle.exp (Γ (P u)) = h_rel (Circle.exp (t_l 0 +
        2 * Real.pi * (projIcc 0 1 zero_le_one u : ℝ))) at h1
    rw [projIcc_of_mem zero_le_one hu] at h1
    exact h1
  have hm_inj : InjOn (fun u => ee (m u)) (Ico 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp at heq
    rw [hm_ee u₁ ⟨hu₁.1, hu₁.2.le⟩, hm_ee u₂ ⟨hu₂.1, hu₂.2.le⟩] at heq
    have h_exp_eq := h_rel.injective heq
    have h_eq := eq_of_circle_exp_eq_of_mem_Ico (θ₀ := t_l 0)
      ⟨by nlinarith [hu₁.1], by nlinarith [hu₁.2]⟩
      ⟨by nlinarith [hu₂.1], by nlinarith [hu₂.2]⟩ h_exp_eq
    nlinarith
  let Γ_R : ℝ → ℝ := fun u => Γ (P u)
  have hΓ_R_cont : ContinuousOn Γ_R (Icc 0 1) :=
    (Γ.continuous.comp continuous_projIcc).continuousOn
  have hΓ_R_0 : Γ_R 0 = θ₀ := by
    have hP0 : P 0 = 0 := Subtype.ext (by simp [P])
    change Γ (P 0) = θ₀
    rw [hP0, hΓ0]
  have hΓ_R_exp : ∀ u ∈ Icc (0 : ℝ) 1,
      Circle.exp (Γ_R u) = h_rel (Circle.exp (t_l 0 + 2 * Real.pi * u)) := by
    intro u hu
    have h := hm_ee u hu
    unfold ee m at h
    rwa [mul_div_cancel₀ _ (ne_of_gt hpi)] at h
  have hΓ_R_inj_exp : InjOn (fun u => Circle.exp (Γ_R u)) (Ico 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    apply hm_inj hu₁ hu₂
    change Circle.exp (2 * Real.pi * (Γ_R u₁ / (2 * Real.pi))) =
      Circle.exp (2 * Real.pi * (Γ_R u₂ / (2 * Real.pi)))
    rw [mul_div_cancel₀ _ (ne_of_gt hpi), mul_div_cancel₀ _ (ne_of_gt hpi)]
    exact heq
  let u_idx : ℕ → ℝ := fun i => (t_l i - t_l 0) / (2 * Real.pi)
  have hu_idx_mono : StrictMono u_idx := by
    intro i j hij
    dsimp [u_idx]
    exact div_lt_div_of_pos_right (by linarith [ht_l_mono hij]) hpi
  have hu_idx_0 : u_idx 0 = 0 := by simp [u_idx]
  have hu_idx_mem : ∀ i < l.length, u_idx i ∈ Ico (0 : ℝ) 1 := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [← hu_idx_0]
      exact hu_idx_mono.monotone (Nat.zero_le i)
    · dsimp [u_idx]
      rw [div_lt_one hpi]
      linarith [ht_l_bd i hi]
  have hΓ_R_u_idx : ∀ (i : ℕ) (hi : i < l.length),
      Circle.exp (Γ_R (u_idx i)) = h_rel (Circle.exp (t_l i)) := by
    intro i hi
    have hu := hu_idx_mem i hi
    rw [hΓ_R_exp (u_idx i) ⟨hu.1, hu.2.le⟩]
    congr 2
    dsimp [u_idx]
    rw [mul_div_cancel₀ _ (ne_of_gt hpi), add_sub_cancel]
  rcases lift_mono_loop hm_cont hm_inj with hm_mono | hm_anti
  · have hΓ_mono : StrictMonoOn Γ_R (Icc 0 1) := by
      intro x hx y hy hxy
      have := hm_mono hx hy hxy
      dsimp [m] at this
      exact (div_lt_div_iff_of_pos_right hpi).mp this
    have hΓ_lt_two_pi : ∀ u ∈ Ico (0 : ℝ) 1, Γ_R u < θ₀ + 2 * Real.pi := by
      intro u hu
      by_contra hge
      push Not at hge
      have hu_pos : 0 < u := by
        rcases eq_or_lt_of_le hu.1 with rfl | hpos
        · rw [hΓ_R_0] at hge
          linarith
        · exact hpos
      obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc hu.1
        (hΓ_R_cont.mono (Icc_subset_Icc_right hu.2.le))
        ⟨by rw [hΓ_R_0]; linarith, hge⟩
      have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv_Icc.1, hv_Icc.2.trans_lt hu.2⟩
      have hv_exp : Circle.exp (Γ_R v) = Circle.exp (Γ_R 0) := by
        rw [hv_eq, hΓ_R_0, Circle.exp_add, Circle.exp_two_pi, mul_one]
      have hv0 : v = 0 := hΓ_R_inj_exp hv_Ico ⟨le_rfl, zero_lt_one⟩ hv_exp
      subst hv0
      rw [hΓ_R_0] at hv_eq
      linarith
    have hΓ_mem_Ico : ∀ u ∈ Ico (0 : ℝ) 1, Γ_R u ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := by
      intro u hu
      refine ⟨?_, hΓ_lt_two_pi u hu⟩
      rw [← hΓ_R_0]
      exact hΓ_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.le⟩ hu.1
    let Θ : ℕ → ℝ := fun i =>
      if i < l.length then Γ_R (u_idx i) else θ₀ + 2 * Real.pi + (i - l.length : ℕ)
    have hΘ_mono : StrictMono Θ := by
      intro i j hij
      dsimp [Θ]
      by_cases hj : j < l.length
      · have hi : i < l.length := hij.trans hj
        simp only [hi, hj, ↓reduceIte]
        have hui := hu_idx_mem i hi
        have huj := hu_idx_mem j hj
        exact hΓ_mono ⟨hui.1, hui.2.le⟩ ⟨huj.1, huj.2.le⟩ (hu_idx_mono hij)
      · by_cases hi : i < l.length
        · simp only [hi, hj, ↓reduceIte]
          have hlt := (hΓ_mem_Ico (u_idx i) (hu_idx_mem i hi)).2
          have hge : (0 : ℝ) ≤ (j - l.length : ℕ) := Nat.cast_nonneg _
          linarith
        · simp only [hi, hj, ↓reduceIte]
          have hsub : i - l.length < j - l.length := by omega
          have hcast : ((i - l.length : ℕ) : ℝ) < ((j - l.length : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hsub
          linarith
    have hΘ_0 : Θ 0 = θ₀ := by
      dsimp [Θ]
      have h0 : 0 < l.length := by omega
      simp only [h0, ↓reduceIte, hu_idx_0, hΓ_R_0]
    have hΘ_bd : ∀ i < l.length, Θ i < θ₀ + 2 * Real.pi := by
      intro i hi
      dsimp [Θ]
      simp only [hi, ↓reduceIte]
      exact (hΓ_mem_Ico (u_idx i) (hu_idx_mem i hi)).2
    have hΘ_val : ∀ (i : ℕ) (hi : i < l.length), (g_circ (Circle.exp (Θ i))).val = l[i]'hi := by
      intro i hi
      dsimp [Θ]
      simp only [hi, ↓reduceIte]
      rw [hΓ_R_u_idx i hi]
      exact hh_rel_val i hi
    refine ⟨Θ, hΘ_mono, hΘ_0, hΘ_bd, hΘ_val, ?_⟩
    intro i hi θ hθ hval
    have hΘ_mem : Θ i ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := by
      dsimp [Θ]
      simp only [hi, ↓reduceIte]
      exact hΓ_mem_Ico (u_idx i) (hu_idx_mem i hi)
    have h_exp : Circle.exp (Θ i) = Circle.exp θ := by
      apply g_circ.injective
      apply Subtype.ext
      rw [hΘ_val i hi, hval]
    exact eq_of_circle_exp_eq_of_mem_Ico hΘ_mem hθ h_exp
  · exfalso
    have hΓ_anti : StrictAntiOn Γ_R (Icc 0 1) := by
      intro x hx y hy hxy
      have := hm_anti hx hy hxy
      dsimp [m] at this
      exact (div_lt_div_iff_of_pos_right hpi).mp this
    have hΓ_gt_sub : ∀ u ∈ Ico (0 : ℝ) 1, θ₀ - 2 * Real.pi < Γ_R u := by
      intro u hu
      by_contra hle
      push Not at hle
      obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc' hu.1
        (hΓ_R_cont.mono (Icc_subset_Icc_right hu.2.le))
        ⟨hle, by rw [hΓ_R_0]; linarith⟩
      have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv_Icc.1, hv_Icc.2.trans_lt hu.2⟩
      have hv_exp : Circle.exp (Γ_R v) = Circle.exp (Γ_R 0) := by
        rw [hv_eq, hΓ_R_0, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg,
          Circle.exp_two_pi, inv_one, mul_one]
      have hv0 : v = 0 := hΓ_R_inj_exp hv_Ico ⟨le_rfl, zero_lt_one⟩ hv_exp
      subst hv0
      rw [hΓ_R_0] at hv_eq
      linarith
    have hΓ_mem_Ico : ∀ u ∈ Ioo (0 : ℝ) 1,
        Γ_R u ∈ Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + 2 * Real.pi) := by
      intro u hu
      refine ⟨(hΓ_gt_sub u ⟨hu.1.le, hu.2⟩).le, ?_⟩
      rw [sub_add_cancel, ← hΓ_R_0]
      exact hΓ_anti ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hu1_Ioo : u_idx 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu_idx_0 ▸ hu_idx_mono Nat.zero_lt_one, (hu_idx_mem 1 (by omega)).2⟩
    have hu2_Ioo : u_idx idx₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu_idx_0 ▸ hu_idx_mono (by omega), (hu_idx_mem idx₂ hidx₂).2⟩
    have hΓ_u1 : Γ_R (u_idx 1) = θ₁ - 2 * Real.pi := by
      apply eq_of_circle_exp_eq_of_mem_Ico (hΓ_mem_Ico (u_idx 1) hu1_Ioo)
        ⟨by linarith, by linarith⟩
      rw [hΓ_R_u_idx 1 (by omega), hh_rel_eq 1 (by omega) θ₁ hl1,
        sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_one]
    have hΓ_u2 : Γ_R (u_idx idx₂) = θ₂ - 2 * Real.pi := by
      apply eq_of_circle_exp_eq_of_mem_Ico (hΓ_mem_Ico (u_idx idx₂) hu2_Ioo)
        ⟨by linarith, by linarith⟩
      rw [hΓ_R_u_idx idx₂ hidx₂, hh_rel_eq idx₂ hidx₂ θ₂ hl2,
        sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_one]
    have hlt_anti : Γ_R (u_idx idx₂) < Γ_R (u_idx 1) :=
      hΓ_anti ⟨hu1_Ioo.1.le, hu1_Ioo.2.le⟩ ⟨hu2_Ioo.1.le, hu2_Ioo.2.le⟩ (hu_idx_mono hidx₁)
    linarith

end LiftOrder

/-! ## 4. Angles, Vertical Chords, and Open Caps in `closedBall (0 : ℂ) 1` -/

section PlaneChordsAndCaps

/-- Model angle `π * ((m + 1) / k)` for the `2k` vertices on `subBd Λ` in XV (3.4). -/
noncomputable def parallelModelAngle (k m : ℕ) : ℝ :=
  Real.pi * ((m + 1 : ℝ) / (k : ℝ))

theorem strictMono_parallelModelAngle {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (parallelModelAngle k) := by
  intro m₁ m₂ hm
  unfold parallelModelAngle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_lt : (m₁ + 1 : ℝ) < (m₂ + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hm 1
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hm_lt hk_pos) Real.pi_pos

theorem parallelModelAngle_lt_add_two_pi {k : ℕ} (hk : 1 ≤ k) :
    ∀ m < 2 * k, parallelModelAngle k m < parallelModelAngle k 0 + 2 * Real.pi := by
  intro m hm
  unfold parallelModelAngle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_le : (m + 1 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hm
  have hdiv : (m + 1 : ℝ) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr hm_le
  have h0 : (0 : ℝ) < Real.pi * ((0 + 1 : ℝ) / (k : ℝ)) := by positivity
  nlinarith [Real.pi_pos]

theorem parallelModelAngle_mem_Ioo_pi {k : ℕ} {j : ℕ} (hj : j < k - 1) :
    0 < parallelModelAngle k j ∧ parallelModelAngle k j < Real.pi := by
  have hk : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold parallelModelAngle
  refine ⟨by positivity, ?_⟩
  have hj_lt : (j + 1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : j + 1 < k)
  have hdiv : (j + 1 : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr hj_lt
  nlinarith [Real.pi_pos]

theorem parallelModelAngle_partner {k : ℕ} {j : ℕ} (hj : j < k - 1) :
    parallelModelAngle k (2 * k - 2 - j) = 2 * Real.pi - parallelModelAngle k j := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold parallelModelAngle
  have hcast : ((2 * k - 2 - j : ℕ) : ℝ) + 1 = 2 * (k : ℝ) - ((j : ℝ) + 1) := by
    have h1 : (2 * k - 2 - j) + 1 = 2 * k - (j + 1) := by omega
    have h1' : ((2 * k - 2 - j : ℕ) : ℝ) + 1 = ((2 * k - (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2 : j + 1 ≤ 2 * k := by omega
    rw [h1', Nat.cast_sub h2]
    push_cast
    ring
  rw [hcast, sub_div, mul_div_cancel_right₀ 2 hk_ne, mul_sub]
  ring

theorem parallelModelAngle_k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    parallelModelAngle k (k - 1) = Real.pi := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold parallelModelAngle
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hcast, div_self hk_ne, mul_one]

theorem parallelModelAngle_two_k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    parallelModelAngle k (2 * k - 1) = 2 * Real.pi := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold parallelModelAngle
  have hcast : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)
  rw [hcast, mul_div_cancel_right₀ 2 hk_ne]
  ring

/-- Horizontal coordinate `x_j = cos(π(j+1)/k)` of the `j`-th vertical chord. -/
noncomputable def parallelX (k : ℕ) (j : Fin (k - 1)) : ℝ :=
  Real.cos (parallelModelAngle k j.val)

/-- Vertical half-height `y_j = sin(π(j+1)/k)` of the `j`-th vertical chord. -/
noncomputable def parallelY (k : ℕ) (j : Fin (k - 1)) : ℝ :=
  Real.sin (parallelModelAngle k j.val)

theorem parallelY_pos {k : ℕ} (j : Fin (k - 1)) : 0 < parallelY k j := by
  obtain ⟨h0, hpi⟩ := parallelModelAngle_mem_Ioo_pi j.isLt
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

theorem parallelX_sq_add_parallelY_sq {k : ℕ} (j : Fin (k - 1)) :
    parallelX k j ^ 2 + parallelY k j ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (parallelModelAngle k j.val)

theorem parallelX_mem_Ioo {k : ℕ} (j : Fin (k - 1)) :
    -1 < parallelX k j ∧ parallelX k j < 1 := by
  have hy : 0 < parallelY k j := parallelY_pos j
  have hsq : parallelX k j ^ 2 < 1 := by
    nlinarith [parallelX_sq_add_parallelY_sq j]
  exact ⟨by nlinarith, by nlinarith⟩

theorem strictAnti_parallelX {k : ℕ} (hk : 1 ≤ k) :
    StrictAnti (parallelX k) := by
  intro j₁ j₂ hj
  obtain ⟨h0₁, hpi₁⟩ := parallelModelAngle_mem_Ioo_pi j₁.isLt
  obtain ⟨h0₂, hpi₂⟩ := parallelModelAngle_mem_Ioo_pi j₂.isLt
  exact Real.strictAntiOn_cos ⟨h0₁.le, hpi₁.le⟩ ⟨h0₂.le, hpi₂.le⟩
    (strictMono_parallelModelAngle hk hj)

theorem circle_exp_coe_eq_mk (θ : ℝ) :
    (Circle.exp θ : ℂ) = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem circle_exp_parallelModelAngle_top {k : ℕ} (j : Fin (k - 1)) :
    (Circle.exp (parallelModelAngle k j.val) : ℂ) = ⟨parallelX k j, parallelY k j⟩ :=
  circle_exp_coe_eq_mk (parallelModelAngle k j.val)

theorem circle_exp_parallelModelAngle_bot {k : ℕ} (j : Fin (k - 1)) :
    (Circle.exp (parallelModelAngle k (2 * k - 2 - j.val)) : ℂ) =
      ⟨parallelX k j, -parallelY k j⟩ := by
  rw [parallelModelAngle_partner j.isLt, circle_exp_coe_eq_mk]
  unfold parallelX parallelY
  have hsub : 2 * Real.pi - parallelModelAngle k j.val =
      -(parallelModelAngle k j.val - 2 * Real.pi) := by ring
  congr 1
  · rw [hsub, Real.cos_neg, Real.cos_sub_two_pi]
  · rw [hsub, Real.sin_neg, Real.sin_sub_two_pi]

theorem circle_exp_parallelModelAngle_k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (Circle.exp (parallelModelAngle k (k - 1)) : ℂ) = ⟨-1, 0⟩ := by
  rw [parallelModelAngle_k_sub_one hk, circle_exp_coe_eq_mk, Real.cos_pi, Real.sin_pi]

theorem circle_exp_parallelModelAngle_two_k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (Circle.exp (parallelModelAngle k (2 * k - 1)) : ℂ) = ⟨1, 0⟩ := by
  rw [parallelModelAngle_two_k_sub_one hk, circle_exp_coe_eq_mk, Real.cos_two_pi, Real.sin_two_pi]

theorem mem_closedBall_unit_iff (z : ℂ) :
    z ∈ closedBall (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  have h1 : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

theorem mem_ball_unit_iff (z : ℂ) :
    z ∈ ball (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  rw [mem_ball_zero_iff]
  have h1 : ‖z‖ < 1 ↔ ‖z‖ ^ 2 < 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

theorem mem_sphere_unit_iff (z : ℂ) :
    z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 := by
    constructor
    · intro h; rw [h]; ring
    · intro h; nlinarith [norm_nonneg z]
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- Vertical chord `{z ∈ closedBall 0 1 | z.re = r}` in the closed unit disc of `ℂ`. -/
def vertChord (r : ℝ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | z.re = r}

/-- Linear parametrization `t ↦ ⟨r, (1 - 2t)y⟩` of `vertChord r` from `⟨r, y⟩` to `⟨r, -y⟩`. -/
def vertChordMap (r y : ℝ) (t : unitInterval) : ℂ :=
  ⟨r, (1 - 2 * (t : ℝ)) * y⟩

theorem continuous_vertChordMap (r y : ℝ) : Continuous (vertChordMap r y) := by
  have h_eq : vertChordMap r y = fun t : unitInterval => (r : ℂ) +
      (((1 - 2 * (t : ℝ)) * y : ℝ) : ℂ) * Complex.I := by
    ext t
    apply Complex.ext <;> simp [vertChordMap]
  rw [h_eq]
  fun_prop

theorem injective_vertChordMap {r y : ℝ} (hy : 0 < y) :
    Function.Injective (vertChordMap r y) := by
  intro t₁ t₂ h
  have him : (vertChordMap r y t₁).im = (vertChordMap r y t₂).im := congrArg Complex.im h
  dsimp [vertChordMap] at him
  apply Subtype.ext
  nlinarith

theorem range_vertChordMap {r y : ℝ} (hry : r ^ 2 + y ^ 2 = 1) (hy : 0 < y) :
    range (vertChordMap r y) = vertChord r := by
  ext z
  simp only [mem_range, vertChord, mem_ofPred_eq, mem_closedBall_unit_iff]
  constructor
  · rintro ⟨t, rfl⟩
    dsimp [vertChordMap]
    refine ⟨?_, rfl⟩
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have h_abs : (1 - 2 * (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · rintro ⟨h_le, rfl⟩
    have him_sq : z.im ^ 2 ≤ y ^ 2 := by linarith
    have him_bounds : -y ≤ z.im ∧ z.im ≤ y := by
      constructor <;> nlinarith
    let s : ℝ := (1 - z.im / y) / 2
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      dsimp [s]
      have h1 : -1 ≤ z.im / y := (le_div_iff₀ hy).mpr (by linarith)
      have h2 : z.im / y ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    apply Complex.ext
    · rfl
    · dsimp [vertChordMap, s]
      have hy_ne : y ≠ 0 := ne_of_gt hy
      field_simp
      ring

theorem vertChord_inter_sphere {r y : ℝ} (hry : r ^ 2 + y ^ 2 = 1) :
    vertChord r ∩ sphere (0 : ℂ) 1 = {⟨r, y⟩, ⟨r, -y⟩} := by
  ext z
  simp only [mem_inter_iff, vertChord, mem_ofPred_eq, mem_closedBall_unit_iff,
    mem_sphere_unit_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, rfl⟩, h_eq⟩
    have him_sq : z.im ^ 2 = y ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left; exact Complex.ext rfl him
    · right; exact Complex.ext rfl him
  · rintro (rfl | rfl)
    · exact ⟨⟨by linarith, rfl⟩, by linarith⟩
    · exact ⟨⟨by linarith, rfl⟩, by linarith⟩

theorem vertChord_disjoint {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
    Disjoint (vertChord r₁) (vertChord r₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ => hne (hz₁.2.symm.trans hz₂.2)

/-- Image of `vertChord r` under a disc chart `c : IsChart Δ h g` is a line with ends
`g ⟨r, y⟩` and `g ⟨r, -y⟩` meeting `discBd Δ` only at its ends. -/
theorem isLineWithEnds_image_vertChord {S : Type w} [TopologicalSpace S] [T2Space S]
    {Δ : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart Δ h g)
    {r y : ℝ} (hry : r ^ 2 + y ^ 2 = 1) (hy : 0 < y) :
    IsLineWithEnds (g '' vertChord r) (g ⟨r, y⟩) (g ⟨r, -y⟩) ∧
      g '' vertChord r ⊆ Δ ∧
      (g '' vertChord r) ∩ discBd Δ = {g ⟨r, y⟩, g ⟨r, -y⟩} := by
  have hsub_cb : vertChord r ⊆ closedBall (0 : ℂ) 1 := fun _ hz => hz.1
  have hmap_cb : ∀ t : unitInterval, vertChordMap r y t ∈ closedBall (0 : ℂ) 1 := by
    intro t
    apply hsub_cb
    rw [← range_vertChordMap hry hy]
    exact ⟨t, rfl⟩
  let γ : unitInterval → S := fun t => g (vertChordMap r y t)
  have hγ_cont : Continuous γ :=
    c.gc.comp_continuous (continuous_vertChordMap r y) hmap_cb
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ heq
    exact injective_vertChordMap hy (c.injOn (hmap_cb t₁) (hmap_cb t₂) heq)
  have hγ_range : range γ = g '' vertChord r := by
    rw [← range_vertChordMap hry hy, ← range_comp]
    rfl
  have hγ0 : γ 0 = g ⟨r, y⟩ := by
    change g (vertChordMap r y 0) = g ⟨r, y⟩
    congr 1
    apply Complex.ext <;> simp [vertChordMap]
  have hγ1 : γ 1 = g ⟨r, -y⟩ := by
    change g (vertChordMap r y 1) = g ⟨r, -y⟩
    congr 1
    apply Complex.ext <;> simp [vertChordMap]
    ring
  have hLine : IsLineWithEnds (g '' vertChord r) (g ⟨r, y⟩) (g ⟨r, -y⟩) := by
    rw [← hγ_range, ← hγ0, ← hγ1]
    exact GM11.isLine_range hγ_cont hγ_inj
  have hinter : (g '' vertChord r) ∩ discBd Δ = {g ⟨r, y⟩, g ⟨r, -y⟩} := by
    rw [← c.g_sphere, ← c.g_inter hsub_cb sphere_subset_closedBall,
      vertChord_inter_sphere hry, image_pair]
  exact ⟨hLine, c.g_subset hsub_cb, hinter⟩

/-! ## 5. Open and Closed Caps, Boundary O-Arcs, and Pinched Vertical Homeomorphism -/

/-- If `C : Drawing S` has `C.U = range a ∪ range b` for two arcs `a, b : unitInterval → S` with
common
endpoints meeting only at `{0, 1}`, then `IsOArc C.U`, and for any `s₁ < s₂ < s₃ < s₄` in
`unitInterval`, `OccurInCircuitOrder C (a s₁) (a s₂) (a s₃) (a s₄)`. -/
theorem oArc_and_occurInCircuitOrder_of_two_arcs {S : Type w} [TopologicalSpace S] [T2Space S]
    {a b : unitInterval → S} (ha : IsArcMap a) (hb : IsArcMap b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    IsOArc (range a ∪ range b) ∧
      ∀ {C : Drawing S}, C.U = range a ∪ range b →
        ∀ {s₁ s₂ s₃ s₄ : unitInterval},
        s₁ < s₂ → s₂ < s₃ → s₃ < s₄ →
        OccurInCircuitOrder C (a s₁) (a s₂) (a s₃) (a s₄) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtypeVal
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g_loop : Circle → S := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtypeVal
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h_eq | h_eq
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h_eq]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h_eq]
      norm_num
  have hg_cont : Continuous g_loop := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h_eq | h_eq
    · simp only [h_eq, h0]
    · simp only [h_eq, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h_im1 h_im2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h_im1 h_im2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left; have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h; linarith
      · right; have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h; linarith
    rcases hre1 with h_eq | h_eq <;> rw [h_eq] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h_im1 h_im2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h_im2.ne
    · exact absurd (him0 (Or.inr h3)) h_im2.ne
  have hg_inj : Function.Injective g_loop := by
    intro w w' h
    simp only [g_loop] at h
    split_ifs at h with h_im1 h_im2 h_im2
    · exact hsame (ha.2 h) h_im1 h_im2
    · exact (hmixed h_im1 (not_le.mp h_im2) h).elim
    · exact (hmixed h_im2 (not_le.mp h_im1) h.symm).elim
    · exact hsameneg (hb.2 h) (not_le.mp h_im1) (not_le.mp h_im2)
  have hg_range : range g_loop = range a ∪ range b := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      simp only [g_loop]
      split_ifs
      · exact Or.inl ⟨τ w, rfl⟩
      · exact Or.inr ⟨τ w, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · have ht : |(1 - 2 * (t : ℝ))| ≤ 1 :=
          abs_le.mpr ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
        let y := Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2)
        have hy : 0 ≤ y := Real.sqrt_nonneg _
        have hsq' : (1 - 2 * (t : ℝ)) ^ 2 + y ^ 2 = 1 := by
          have : 0 ≤ 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith [t.property.1, t.property.2]
          rw [Real.sq_sqrt this]; ring
        let w : Circle := ⟨⟨1 - 2 * (t : ℝ), y⟩, by
          change (⟨1 - 2 * (t : ℝ), y⟩ : ℂ) ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_unit_iff]
          exact hsq'⟩
        have hτw : τ w = t := by apply Subtype.ext; change (1 - (1 - 2 * (t : ℝ))) / 2 = t; ring
        refine ⟨w, ?_⟩
        change (if 0 ≤ y then a (τ w) else b (τ w)) = a t
        split_ifs
        rw [hτw]
      · by_cases ht01 : t = 0 ∨ t = 1
        · rcases ht01 with rfl | rfl
          · refine ⟨1, ?_⟩
            have hτ1 : τ 1 = 0 := by apply Subtype.ext; simp [τ]
            have him1 : (0 : ℝ) ≤ ((1 : Circle) : ℂ).im := by simp
            change (if 0 ≤ ((1 : Circle) : ℂ).im then a (τ 1) else b (τ 1)) = b 0
            split_ifs
            rw [hτ1, h0]
          · refine ⟨-1, ?_⟩
            have hτ1 : τ (-1) = 1 := by apply Subtype.ext; simp [τ]
            have him1 : (0 : ℝ) ≤ ((-1 : Circle) : ℂ).im := by simp
            change (if 0 ≤ ((-1 : Circle) : ℂ).im then a (τ (-1)) else b (τ (-1))) = b 1
            split_ifs
            rw [hτ1, h1]
        · push Not at ht01
          have ht0 : 0 < (t : ℝ) :=
              lt_of_le_of_ne t.property.1 (fun h => ht01.1 (Subtype.ext h.symm))
          have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht01.2 (Subtype.ext h))
          have hpos : 0 < 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith
          let y := -Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2)
          have hy : y < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hpos)
          have hsq' : (1 - 2 * (t : ℝ)) ^ 2 + y ^ 2 = 1 := by
            dsimp [y]; rw [neg_sq, Real.sq_sqrt hpos.le]; ring
          let w : Circle := ⟨⟨1 - 2 * (t : ℝ), y⟩, by
            change (⟨1 - 2 * (t : ℝ), y⟩ : ℂ) ∈ sphere (0 : ℂ) 1
            rw [mem_sphere_unit_iff]
            exact hsq'⟩
          have hτw : τ w = t := by apply Subtype.ext; change (1 - (1 - 2 * (t : ℝ))) / 2 = t; ring
          refine ⟨w, ?_⟩
          change (if 0 ≤ y then a (τ w) else b (τ w)) = b t
          split_ifs with h_if
          · exact (not_le.mpr hy h_if).elim
          · rw [hτw]
  have hEmb : IsEmbedding g_loop := hg_cont.isClosedEmbedding hg_inj |>.isEmbedding
  have hOArc : IsOArc (range a ∪ range b) :=
    ⟨hEmb.toHomeomorph.trans (Homeomorph.setCongr hg_range)⟩
  refine ⟨hOArc, fun {C} hCU {s₁ s₂ s₃ s₄} hs12 hs23 hs34 => ?_⟩
  let φ : Circle ≃ₜ C.U :=
    hEmb.toHomeomorph.trans (Homeomorph.setCongr (hg_range.trans hCU.symm))
  have hφ_coe : ∀ w : Circle, (φ w).val = g_loop w := fun _ => rfl
  let ang : unitInterval → ℝ := fun s => Real.arccos (1 - 2 * (s : ℝ))
  have hang_mem_Icc : ∀ s : unitInterval, 1 - 2 * (s : ℝ) ∈ Icc (-1 : ℝ) 1 := fun s =>
    ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
  have hang_bounds : ∀ s : unitInterval, 0 ≤ ang s ∧ ang s ≤ Real.pi := fun s =>
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hang_mono : StrictMono ang := by
    intro u₁ u₂ hu
    have hlt : 1 - 2 * (u₂ : ℝ) < 1 - 2 * (u₁ : ℝ) := by
      have : (u₁ : ℝ) < (u₂ : ℝ) := hu
      linarith
    exact Real.strictAntiOn_arccos (hang_mem_Icc u₂) (hang_mem_Icc u₁) hlt
  have hφ_ang : ∀ s : unitInterval, (φ (Circle.exp (ang s))).val = a s := by
    intro s
    rw [hφ_coe]
    change (if 0 ≤ (Circle.exp (ang s) : ℂ).im then a (τ (Circle.exp (ang s)))
      else b (τ (Circle.exp (ang s)))) = a s
    have him_nonneg : 0 ≤ (Circle.exp (ang s) : ℂ).im := by
      rw [circle_exp_coe_eq_mk]
      exact Real.sin_nonneg_of_mem_Icc (hang_bounds s)
    split_ifs
    congr 1
    apply Subtype.ext
    change (1 - (Circle.exp (ang s) : ℂ).re) / 2 = (s : ℝ)
    rw [circle_exp_coe_eq_mk]
    dsimp [ang]
    rw [Real.cos_arccos (hang_mem_Icc s).1 (hang_mem_Icc s).2]
    ring
  refine ⟨φ, ang s₁, ang s₂, ang s₃, ang s₄, (hang_bounds s₁).1,
    hang_mono hs12, hang_mono hs23, hang_mono hs34, ?_,
    hφ_ang s₁, hφ_ang s₂, hφ_ang s₃, hφ_ang s₄⟩
  linarith [(hang_bounds s₄).2, Real.pi_pos]

/-- Left open cap `{z ∈ ball 0 1 | z.re < r}` in the unit disc. -/
def leftOpenCap (r : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | z.re < r}

/-- Right open cap `{z ∈ ball 0 1 | r < z.re}` in the unit disc. -/
def rightOpenCap (r : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | r < z.re}

/-- Left closed cap `{z ∈ closedBall 0 1 | z.re ≤ r}` in the unit disc. -/
def leftClosedCap (r : ℝ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | z.re ≤ r}

/-- Right closed cap `{z ∈ closedBall 0 1 | r ≤ z.re}` in the unit disc. -/
def rightClosedCap (r : ℝ) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | r ≤ z.re}

/-- Left circular boundary arc `{z ∈ sphere 0 1 | z.re ≤ r}`. -/
def leftSphereArc (r : ℝ) : Set ℂ :=
  {z ∈ sphere (0 : ℂ) 1 | z.re ≤ r}

/-- Right circular boundary arc `{z ∈ sphere 0 1 | r ≤ z.re}`. -/
def rightSphereArc (r : ℝ) : Set ℂ :=
  {z ∈ sphere (0 : ℂ) 1 | r ≤ z.re}

theorem isOpen_leftOpenCap (r : ℝ) : IsOpen (leftOpenCap r) :=
  isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)

theorem isOpen_rightOpenCap (r : ℝ) : IsOpen (rightOpenCap r) :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)

theorem isClosed_leftClosedCap (r : ℝ) : IsClosed (leftClosedCap r) :=
  isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)

theorem isClosed_rightClosedCap (r : ℝ) : IsClosed (rightClosedCap r) :=
  isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)

theorem convex_leftOpenCap (r : ℝ) : Convex ℝ (leftOpenCap r) :=
  (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt r)

theorem convex_rightOpenCap (r : ℝ) : Convex ℝ (rightOpenCap r) :=
  (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_gt r)

theorem convex_leftClosedCap (r : ℝ) : Convex ℝ (leftClosedCap r) :=
  (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_re_le r)

theorem convex_rightClosedCap (r : ℝ) : Convex ℝ (rightClosedCap r) :=
  (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_re_ge r)

theorem leftOpenCap_nonempty {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    (leftOpenCap r).Nonempty := by
  refine ⟨⟨(r - 1) / 2, 0⟩, ?_, by dsimp; linarith⟩
  rw [mem_ball_unit_iff]
  dsimp
  nlinarith

theorem rightOpenCap_nonempty {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    (rightOpenCap r).Nonempty := by
  refine ⟨⟨(r + 1) / 2, 0⟩, ?_, by dsimp; linarith⟩
  rw [mem_ball_unit_iff]
  dsimp
  nlinarith

theorem closure_leftOpenCap {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    closure (leftOpenCap r) = leftClosedCap r := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_leftClosedCap r)) ?_
  · intro z hz
    exact ⟨ball_subset_closedBall hz.1, hz.2.le⟩
  · intro z hz
    let z₀ : ℂ := ⟨(r - 1) / 2, 0⟩
    have hz₀ : z₀ ∈ leftOpenCap r := by
      refine ⟨?_, by dsimp [z₀]; linarith⟩
      rw [mem_ball_unit_iff]; dsimp [z₀]; nlinarith
    rw [_root_.mem_closure_iff]
    intro U hU hzU
    have hcont : Continuous (fun t : ℝ => (1 - t) • z + t • z₀) := by fun_prop
    have h0 : (1 - (0 : ℝ)) • z + (0 : ℝ) • z₀ ∈ U := by simpa using hzU
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) 0 h0
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : t ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨(1 - t) • z + t • z₀, hδU ht_ball, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.1
      calc ‖(1 - t) • z + t • z₀‖
          ≤ ‖(1 - t) • z‖ + ‖t • z₀‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * ‖z₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht_pos.le]
        _ < (1 - t) * 1 + t * 1 := by nlinarith
        _ = 1 := by ring
    · show ((1 - t) • z + t • z₀).re < r
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hz_re : z.re ≤ r := hz.2
      have hz₀_re : z₀.re < r := hz₀.2
      nlinarith

theorem closure_rightOpenCap {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    closure (rightOpenCap r) = rightClosedCap r := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_rightClosedCap r)) ?_
  · intro z hz
    exact ⟨ball_subset_closedBall hz.1, hz.2.le⟩
  · intro z hz
    let z₀ : ℂ := ⟨(r + 1) / 2, 0⟩
    have hz₀ : z₀ ∈ rightOpenCap r := by
      refine ⟨?_, by dsimp [z₀]; linarith⟩
      rw [mem_ball_unit_iff]; dsimp [z₀]; nlinarith
    rw [_root_.mem_closure_iff]
    intro U hU hzU
    have hcont : Continuous (fun t : ℝ => (1 - t) • z + t • z₀) := by fun_prop
    have h0 : (1 - (0 : ℝ)) • z + (0 : ℝ) • z₀ ∈ U := by simpa using hzU
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) 0 h0
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : t ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨(1 - t) • z + t • z₀, hδU ht_ball, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.1
      calc ‖(1 - t) • z + t • z₀‖
          ≤ ‖(1 - t) • z‖ + ‖t • z₀‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * ‖z₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht_pos.le]
        _ < (1 - t) * 1 + t * 1 := by nlinarith
        _ = 1 := by ring
    · show r < ((1 - t) • z + t • z₀).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hz_re : r ≤ z.re := hz.2
      have hz₀_re : r < z₀.re := hz₀.2
      nlinarith

theorem leftClosedCap_sdiff_leftOpenCap (r : ℝ) :
    leftClosedCap r \ leftOpenCap r = leftSphereArc r ∪ vertChord r := by
  ext z
  simp only [leftClosedCap, leftOpenCap, leftSphereArc, vertChord, mem_sdiff, mem_union,
    mem_ofPred_eq, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases h_eq1 : ‖z‖ = 1
    · exact Or.inl ⟨h_eq1, h2⟩
    · have hlt1 : ‖z‖ < 1 := lt_of_le_of_ne h1 h_eq1
      have h_ge : r ≤ z.re := not_lt.mp (fun hlt => hnot ⟨hlt1, hlt⟩)
      exact Or.inr ⟨h1, le_antisymm h2 h_ge⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
    · exact ⟨⟨h1.le, h2⟩, fun ⟨hlt, _⟩ => hlt.ne h1⟩
    · exact ⟨⟨h1, le_rfl⟩, fun ⟨_, hlt⟩ => hlt.ne rfl⟩

theorem rightClosedCap_sdiff_rightOpenCap (r : ℝ) :
    rightClosedCap r \ rightOpenCap r = rightSphereArc r ∪ vertChord r := by
  ext z
  simp only [rightClosedCap, rightOpenCap, rightSphereArc, vertChord, mem_sdiff, mem_union,
    mem_ofPred_eq, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases h_eq1 : ‖z‖ = 1
    · exact Or.inl ⟨h_eq1, h2⟩
    · have hlt1 : ‖z‖ < 1 := lt_of_le_of_ne h1 h_eq1
      have h_le : z.re ≤ r := not_lt.mp (fun hlt => hnot ⟨hlt1, hlt⟩)
      exact Or.inr ⟨h1, le_antisymm h_le h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
    · exact ⟨⟨h1.le, h2⟩, fun ⟨hlt, _⟩ => hlt.ne h1⟩
    · exact ⟨⟨h1, le_rfl⟩, fun ⟨_, hlt⟩ => hlt.ne rfl⟩

/-- Angular parametrization of the left circular arc `leftSphereArc (cos θ₀)` for `θ₀ ∈ (0, π)`. -/
noncomputable def leftSphereArcMap (θ₀ : ℝ) (s : unitInterval) : ℂ :=
  (Circle.exp (θ₀ + (2 * Real.pi - 2 * θ₀) * (s : ℝ)) : ℂ)

/-- Angular parametrization of the right circular arc `rightSphereArc (cos θ₀)` for `θ₀ ∈ (0,
π)`. -/
noncomputable def rightSphereArcMap (θ₀ : ℝ) (s : unitInterval) : ℂ :=
  (Circle.exp ((2 * Real.pi - θ₀) + 2 * θ₀ * (s : ℝ)) : ℂ)

theorem isArcMap_leftSphereArcMap {θ₀ : ℝ} (h0 : 0 < θ₀) (hpi : θ₀ < Real.pi) :
    IsArcMap (leftSphereArcMap θ₀) := by
  refine ⟨?_, ?_⟩
  · unfold leftSphereArcMap
    exact continuous_subtypeVal.comp (Circle.exp.continuous.comp (by fun_prop))
  · intro s₁ s₂ h
    have h_exp : Circle.exp (θ₀ + (2 * Real.pi - 2 * θ₀) * (s₁ : ℝ)) =
        Circle.exp (θ₀ + (2 * Real.pi - 2 * θ₀) * (s₂ : ℝ)) :=
      Subtype.ext h
    have hs1 : θ₀ + (2 * Real.pi - 2 * θ₀) * (s₁ : ℝ) ∈ Ico θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨by nlinarith [s₁.property.1], by nlinarith [s₁.property.2]⟩
    have hs2 : θ₀ + (2 * Real.pi - 2 * θ₀) * (s₂ : ℝ) ∈ Ico θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨by nlinarith [s₂.property.1], by nlinarith [s₂.property.2]⟩
    have heq := eq_of_circle_exp_eq_of_mem_Ico hs1 hs2 h_exp
    apply Subtype.ext
    nlinarith

theorem isArcMap_rightSphereArcMap {θ₀ : ℝ} (h0 : 0 < θ₀) (hpi : θ₀ < Real.pi) :
    IsArcMap (rightSphereArcMap θ₀) := by
  refine ⟨?_, ?_⟩
  · unfold rightSphereArcMap
    exact continuous_subtypeVal.comp (Circle.exp.continuous.comp (by fun_prop))
  · intro s₁ s₂ h
    have h_exp : Circle.exp ((2 * Real.pi - θ₀) + 2 * θ₀ * (s₁ : ℝ)) =
        Circle.exp ((2 * Real.pi - θ₀) + 2 * θ₀ * (s₂ : ℝ)) :=
      Subtype.ext h
    have hs1 : (2 * Real.pi - θ₀) + 2 * θ₀ * (s₁ : ℝ) ∈
        Ico (2 * Real.pi - θ₀) ((2 * Real.pi - θ₀) + 2 * Real.pi) :=
      ⟨by nlinarith [s₁.property.1], by nlinarith [s₁.property.2]⟩
    have hs2 : (2 * Real.pi - θ₀) + 2 * θ₀ * (s₂ : ℝ) ∈
        Ico (2 * Real.pi - θ₀) ((2 * Real.pi - θ₀) + 2 * Real.pi) :=
      ⟨by nlinarith [s₂.property.1], by nlinarith [s₂.property.2]⟩
    have heq := eq_of_circle_exp_eq_of_mem_Ico hs1 hs2 h_exp
    apply Subtype.ext
    nlinarith

theorem range_leftSphereArcMap {θ₀ : ℝ} (h0 : 0 < θ₀) (hpi : θ₀ < Real.pi) :
    range (leftSphereArcMap θ₀) = leftSphereArc (Real.cos θ₀) := by
  ext z
  simp only [mem_range, leftSphereArc, mem_ofPred_eq]
  constructor
  · rintro ⟨s, rfl⟩
    unfold leftSphereArcMap
    refine ⟨mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _), ?_⟩
    rw [circle_exp_coe_eq_mk]
    dsimp
    let θ := θ₀ + (2 * Real.pi - 2 * θ₀) * (s : ℝ)
    have hθ_lo : θ₀ ≤ θ := by dsimp [θ]; nlinarith [s.property.1]
    have hθ_hi : θ ≤ 2 * Real.pi - θ₀ := by dsimp [θ]; nlinarith [s.property.2]
    rcases le_total θ Real.pi with hle | hge
    · exact Real.strictAntiOn_cos.antitoneOn ⟨h0.le, hpi.le⟩ ⟨h0.le.trans hθ_lo, hle⟩ hθ_lo
    · have hsub : 2 * Real.pi - θ = -(θ - 2 * Real.pi) := by ring
      have hcos : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [hsub, Real.cos_neg, Real.cos_sub_two_pi]
      rw [hcos]
      exact Real.strictAntiOn_cos.antitoneOn ⟨h0.le, hpi.le⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  · rintro ⟨hz_sph, hz_re⟩
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := (mem_sphere_unit_iff z).mp hz_sph
    have hre_Icc : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    let α := Real.arccos z.re
    have hα_lo : θ₀ ≤ α := by
      have h1 : Real.arccos (Real.cos θ₀) ≤ Real.arccos z.re :=
        Real.strictAntiOn_arccos.antitoneOn hre_Icc ⟨(Real.neg_one_le_cos θ₀), (Real.cos_le_one θ₀)⟩
            hz_re
      rwa [Real.arccos_cos h0.le hpi.le] at h1
    have hα_hi : α ≤ Real.pi := Real.arccos_le_pi z.re
    have hcos_α : Real.cos α = z.re := Real.cos_arccos hre_Icc.1 hre_Icc.2
    have hsin_α : Real.sin α = Real.sqrt (1 - z.re ^ 2) := Real.sin_arccos z.re
    have h_im_abs : z.im ^ 2 = Real.sin α ^ 2 := by
      rw [hsin_α, Real.sq_sqrt (by nlinarith)]; linarith
    let θ := if 0 ≤ z.im then α else 2 * Real.pi - α
    have hθ_bounds : θ₀ ≤ θ ∧ θ ≤ 2 * Real.pi - θ₀ := by
      dsimp [θ]; split_ifs <;> constructor <;> linarith
    have hexp_θ : (Circle.exp θ : ℂ) = z := by
      rw [circle_exp_coe_eq_mk]
      apply Complex.ext
      · dsimp [θ]
        split_ifs
        · exact hcos_α
        · have hsub : 2 * Real.pi - α = -(α - 2 * Real.pi) := by ring
          rw [hsub, Real.cos_neg, Real.cos_sub_two_pi, hcos_α]
      · dsimp [θ]
        split_ifs with him
        · have hsin_nonneg : 0 ≤ Real.sin α := by rw [hsin_α]; exact Real.sqrt_nonneg _
          nlinarith [sq_nonneg (z.im - Real.sin α)]
        · push Not at him
          have hsub : 2 * Real.pi - α = -(α - 2 * Real.pi) := by ring
          rw [hsub, Real.sin_neg, Real.sin_sub_two_pi]
          have hsin_nonneg : 0 ≤ Real.sin α := by rw [hsin_α]; exact Real.sqrt_nonneg _
          nlinarith [sq_nonneg (z.im + Real.sin α)]
    let s : ℝ := (θ - θ₀) / (2 * Real.pi - 2 * θ₀)
    have hden_pos : 0 < 2 * Real.pi - 2 * θ₀ := by linarith
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      dsimp [s]
      exact ⟨div_nonneg (by linarith) hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    change (Circle.exp (θ₀ + (2 * Real.pi - 2 * θ₀) * s) : ℂ) = z
    have h_eq : θ₀ + (2 * Real.pi - 2 * θ₀) * s = θ := by
      dsimp [s]
      rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)]
      ring
    rw [h_eq, hexp_θ]

theorem range_rightSphereArcMap {θ₀ : ℝ} (h0 : 0 < θ₀) (hpi : θ₀ < Real.pi) :
    range (rightSphereArcMap θ₀) = rightSphereArc (Real.cos θ₀) := by
  ext z
  simp only [mem_range, rightSphereArc, mem_ofPred_eq]
  constructor
  · rintro ⟨s, rfl⟩
    unfold rightSphereArcMap
    refine ⟨mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _), ?_⟩
    rw [circle_exp_coe_eq_mk]
    dsimp
    let θ := (2 * Real.pi - θ₀) + 2 * θ₀ * (s : ℝ)
    have hθ_lo : 2 * Real.pi - θ₀ ≤ θ := by dsimp [θ]; nlinarith [s.property.1]
    have hθ_hi : θ ≤ 2 * Real.pi + θ₀ := by dsimp [θ]; nlinarith [s.property.2]
    rcases le_total θ (2 * Real.pi) with hle | hge
    · have hsub : 2 * Real.pi - θ = -(θ - 2 * Real.pi) := by ring
      have hcos : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [hsub, Real.cos_neg, Real.cos_sub_two_pi]
      rw [hcos]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨h0.le, hpi.le⟩ (by linarith)
    · have hcos : Real.cos θ = Real.cos (θ - 2 * Real.pi) := Real.cos_sub_two_pi θ |>.symm
      rw [hcos]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨h0.le, hpi.le⟩ (by linarith)
  · rintro ⟨hz_sph, hz_re⟩
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := (mem_sphere_unit_iff z).mp hz_sph
    have hre_Icc : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    let α := Real.arccos z.re
    have hα_lo : 0 ≤ α := Real.arccos_nonneg z.re
    have hα_hi : α ≤ θ₀ := by
      have h1 : Real.arccos z.re ≤ Real.arccos (Real.cos θ₀) :=
        Real.strictAntiOn_arccos.antitoneOn ⟨Real.neg_one_le_cos θ₀, Real.cos_le_one θ₀⟩ hre_Icc
            hz_re
      rwa [Real.arccos_cos h0.le hpi.le] at h1
    have hcos_α : Real.cos α = z.re := Real.cos_arccos hre_Icc.1 hre_Icc.2
    have hsin_α : Real.sin α = Real.sqrt (1 - z.re ^ 2) := Real.sin_arccos z.re
    have h_im_abs : z.im ^ 2 = Real.sin α ^ 2 := by
      rw [hsin_α, Real.sq_sqrt (by nlinarith)]; linarith
    let θ := if 0 ≤ z.im then 2 * Real.pi + α else 2 * Real.pi - α
    have hθ_bounds : 2 * Real.pi - θ₀ ≤ θ ∧ θ ≤ 2 * Real.pi + θ₀ := by
      dsimp [θ]; split_ifs <;> constructor <;> linarith
    have hexp_θ : (Circle.exp θ : ℂ) = z := by
      rw [circle_exp_coe_eq_mk]
      apply Complex.ext
      · dsimp [θ]
        split_ifs
        · have hsub : 2 * Real.pi + α - 2 * Real.pi = α := by ring
          rw [← Real.cos_sub_two_pi (2 * Real.pi + α), hsub, hcos_α]
        · have hsub : 2 * Real.pi - α = -(α - 2 * Real.pi) := by ring
          rw [hsub, Real.cos_neg, Real.cos_sub_two_pi, hcos_α]
      · dsimp [θ]
        split_ifs with him
        · have hsub : 2 * Real.pi + α - 2 * Real.pi = α := by ring
          rw [← Real.sin_sub_two_pi (2 * Real.pi + α), hsub]
          have hsin_nonneg : 0 ≤ Real.sin α := by rw [hsin_α]; exact Real.sqrt_nonneg _
          nlinarith [sq_nonneg (z.im - Real.sin α)]
        · push Not at him
          have hsub : 2 * Real.pi - α = -(α - 2 * Real.pi) := by ring
          rw [hsub, Real.sin_neg, Real.sin_sub_two_pi]
          have hsin_nonneg : 0 ≤ Real.sin α := by rw [hsin_α]; exact Real.sqrt_nonneg _
          nlinarith [sq_nonneg (z.im + Real.sin α)]
    let s : ℝ := (θ - (2 * Real.pi - θ₀)) / (2 * θ₀)
    have hden_pos : 0 < 2 * θ₀ := by linarith
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      dsimp [s]
      exact ⟨div_nonneg (by linarith) hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    change (Circle.exp ((2 * Real.pi - θ₀) + 2 * θ₀ * s) : ℂ) = z
    have h_eq : (2 * Real.pi - θ₀) + 2 * θ₀ * s = θ := by
      dsimp [s]
      rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)]
      ring
    rw [h_eq, hexp_θ]

/-- Vertical pinching scale `s_k(r) = 1 - min (1/2) (∏ j : Fin (k - 1), (r - parallelX k j)^2)`. -/
noncomputable def vertPinchScale (k : ℕ) (r : ℝ) : ℝ :=
  1 - min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2)

theorem continuous_vertPinchScale (k : ℕ) : Continuous (vertPinchScale k) := by
  unfold vertPinchScale
  fun_prop

theorem vertPinchScale_bounds (k : ℕ) (r : ℝ) :
    1 / 2 ≤ vertPinchScale k r ∧ vertPinchScale k r ≤ 1 := by
  unfold vertPinchScale
  have hprod : 0 ≤ ∏ j : Fin (k - 1), (r - parallelX k j) ^ 2 :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hmin_ge : 0 ≤ min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) :=
    le_min (by norm_num) hprod
  have hmin_le : min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) ≤ 1 / 2 :=
    min_le_left _ _
  exact ⟨by linarith, by linarith⟩

theorem vertPinchScale_pos (k : ℕ) (r : ℝ) : 0 < vertPinchScale k r := by
  linarith [(vertPinchScale_bounds k r).1]

theorem vertPinchScale_eq_one_iff (k : ℕ) (r : ℝ) :
    vertPinchScale k r = 1 ↔ ∃ j : Fin (k - 1), r = parallelX k j := by
  unfold vertPinchScale
  have hsub : 1 - min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) = 1 ↔
      min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub]
  have hmin0 : min (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) = 0 ↔
      ∏ j : Fin (k - 1), (r - parallelX k j) ^ 2 = 0 := by
    constructor
    · intro h
      rcases min_choice (1 / 2 : ℝ) (∏ j : Fin (k - 1), (r - parallelX k j) ^ 2) with h1 | h2
      · linarith
      · linarith
    · intro h
      rw [h, min_eq_right (by norm_num)]
  rw [hmin0, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Horizontal clamp-averaging map `(r + max a (min b r)) / 2` for `a ≤ b`. -/
noncomputable def pinchRe (a b r : ℝ) : ℝ :=
  (r + max a (min b r)) / 2

/-- Inverse of `pinchRe a b`: `2 * y - max a (min b y)`. -/
noncomputable def pinchReInv (a b y : ℝ) : ℝ :=
  2 * y - max a (min b y)

theorem continuous_pinchRe (a b : ℝ) : Continuous (pinchRe a b) := by
  unfold pinchRe; fun_prop

theorem continuous_pinchReInv (a b : ℝ) : Continuous (pinchReInv a b) := by
  unfold pinchReInv; fun_prop

theorem pinchReInv_pinchRe {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    pinchReInv a b (pinchRe a b r) = r := by
  unfold pinchRe pinchReInv
  rcases le_total r b with hrb | hbr
  · rw [min_eq_right hrb]
    rcases le_total a r with har | hra
    · rw [max_eq_right har, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left hra, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · rw [min_eq_left hbr, max_eq_right hab, min_eq_left (by linarith), max_eq_right hab]
    ring

theorem pinchRe_pinchReInv {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    pinchRe a b (pinchReInv a b y) = y := by
  unfold pinchRe pinchReInv
  rcases le_total y b with hyb | hby
  · rw [min_eq_right hyb]
    rcases le_total a y with hay | hya
    · rw [max_eq_right hay, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left hya, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · rw [min_eq_left hby, max_eq_right hab, min_eq_left (by linarith), max_eq_right hab]
    ring

theorem pinchRe_of_mem_Icc {a b r : ℝ} (hr : r ∈ Icc a b) :
    pinchRe a b r = r := by
  unfold pinchRe
  rw [min_eq_right hr.2, max_eq_right hr.1]
  ring

theorem pinchRe_sq_le {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (r : ℝ) :
    (pinchRe a b r) ^ 2 ≤ r ^ 2 := by
  unfold pinchRe
  have hab : a ≤ b := ha.trans hb
  rcases le_total r b with hrb | hbr
  · rw [min_eq_right hrb]
    rcases le_total a r with har | hra
    · rw [max_eq_right har]; nlinarith
    · rw [max_eq_left hra]; nlinarith
  · rw [min_eq_left hbr, max_eq_right hab]; nlinarith

theorem pinchRe_mem_Ioo_of_mem_Icc {a b r : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1)
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    pinchRe a b r ∈ Ioo (-1 : ℝ) 1 := by
  unfold pinchRe
  have hcl_lo : a ≤ max a (min b r) := le_max_left _ _
  have hcl_hi : max a (min b r) ≤ b := max_le hab (min_le_left _ _)
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

end PlaneChordsAndCaps
end PaperLib.GraphMinor.GM15
end
