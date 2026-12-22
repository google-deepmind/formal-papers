/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Existence

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Alexandrov Dirichlet Problem on Arbitrary Convex Domains for Convex-Extendable Boundary Data

Let `E` be a nontrivial finite-dimensional real inner product space with Borel σ-algebra and
Lebesgue measure `volume`, and let `Ω ⊆ E` be a nonempty bounded open convex domain (without
`HasStrictSupportingHyperplanes Ω`). When `φ : E → ℝ` agrees on `frontier Ω` with a convex
function `w` continuous on `closure Ω` (e.g. `φ = 0`), this module establishes:

1. **Dirichlet convex envelope**: boundary upper semicontinuity, attainment, continuity on
   `closure Ω`, and zero Monge–Ampère measure of `boundaryConvexEnvelope Ω φ`.
2. **Uniform boundary collar control**: oscillation bounds near `frontier Ω` under `MA_u(Ω) ≤ M`.
3. **Existence, canonical witness, and source stability**: gauge–quadratic strictly convex
   exhaustion `{x | gauge U (x - q₀) + δ_k ‖x - q₀‖² < 1}` with datum `boundaryConvexEnvelope Ω φ`
   yields a decreasing sequence converging locally uniformly by Dini's theorem, proving existence
   for finite `ν`, zero-boundary specialization, `alexandrovDirichletSol` specification, and
   uniform source stability on `closure Ω`.
4. **Unit-square witnesses**: positive existence and negative sharpness on `(0, 1)² ⊆ ℝ²`.

## Main declarations

* `AlexandrovDirichlet.eventually_boundaryConvexEnvelope_lt_of_mem_frontier`,
  `AlexandrovDirichlet.eqOn_boundaryConvexEnvelope_of_exists_convexOn`,
  `AlexandrovDirichlet.continuousOn_boundaryConvexEnvelope_of_exists_convexOn`,
  `AlexandrovDirichlet.mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero_of_exists_convexOn`
* `AlexandrovDirichlet.exists_nhds_barrier_of_mongeAmpereMeasure_le_of_convexOn`
* `AlexandrovDirichlet.exists_isAlexandrovDirichletSolution_of_convexOn`,
  `AlexandrovDirichlet.alexandrovDirichletSol_spec_of_convexOn`,
  `AlexandrovDirichlet.tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source_of_convexOn`
* `AlexandrovDirichlet.witness_unitSquare_fin2_alexandrovDirichletSolution_of_convexOn`,
  `AlexandrovDirichlet.witness_unitSquare_fin2_not_exists_convexOn_extension`

## References

* Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces*,
  arXiv:2610.12165 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal NNReal CompactlySupported InnerProductSpace Pointwise

namespace AlexandrovDirichlet

/-! ### 1. Dirichlet Convex Envelope without Strict Supporting Hyperplanes -/

section EnvelopeWithoutStrict
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

private lemma boundaryConvexEnvelope_le_of_mem_frontier {Ω : Set E} (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) {z : E}
    (hz : z ∈ frontier Ω) : boundaryConvexEnvelope Ω φ z ≤ φ z := by
  obtain ⟨zmin, _, hzmin⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_isMinOn
    (nonempty_frontier_iff.2 ⟨hne, fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩) hφ
  rw [boundaryConvexEnvelope_apply]
  refine csSup_le ⟨φ zmin, 0, φ zmin, fun w hw ↦ by simpa using isMinOn_iff.1 hzmin w hw,
    by simp⟩ ?_
  rintro _ ⟨p, c, hpc, rfl⟩; exact hpc z hz

/-- **Boundary upper semicontinuity of `boundaryConvexEnvelope`.** For any nonempty bounded open
convex domain `Ω ⊆ E`, any `φ : E → ℝ` continuous on `frontier Ω`, and every `x₀ ∈ frontier Ω`,
`boundaryConvexEnvelope Ω φ y < φ x₀ + ε` eventually as `y → x₀` within `closure Ω`. -/
theorem eventually_boundaryConvexEnvelope_lt_of_mem_frontier
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[closure Ω] x₀, boundaryConvexEnvelope Ω φ y < φ x₀ + ε := by
  let q₀ : E := hne.some; have hq₀ : q₀ ∈ Ω := hne.some_mem
  let U : Set E := {v : E | q₀ + v ∈ Ω}
  have hpre : U = (Homeomorph.addLeft q₀) ⁻¹' Ω := rfl
  have hUc : Convex ℝ U := (show U = (-q₀) +ᵥ Ω by
    ext v; simp [U, mem_vadd_set_iff_neg_vadd_mem, neg_neg]) ▸ hΩc.vadd (-q₀)
  have hU_nhds : U ∈ 𝓝 (0 : E) :=
    (hΩo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa [U] using hq₀)
  let g : E → ℝ := gauge U
  have hg_x₀ : g (x₀ - q₀) = 1 := by
    rw [gauge_eq_one_iff_mem_frontier hUc hU_nhds, hpre,
      ← (Homeomorph.addLeft q₀).preimage_frontier]; simpa using hx₀
  have hg_tend : Tendsto (fun y : E ↦ g (y - q₀)) (𝓝 x₀) (𝓝 1) := hg_x₀ ▸
    ((continuous_gauge hUc hU_nhds).comp (continuous_id.sub continuous_const)).tendsto x₀
  let z : E → E := fun y ↦ q₀ + (g (y - q₀))⁻¹ • (y - q₀)
  have hz_tend : Tendsto z (𝓝 x₀) (𝓝 x₀) := by
    simpa only [z, inv_one, one_smul, add_sub_cancel] using
      ((hg_tend.inv₀ one_ne_zero).smul ((continuous_sub_right q₀).tendsto x₀)).const_add q₀
  have hz_mem_fr : ∀ᶠ y in 𝓝[closure Ω] x₀, y ∈ closure Ω ∧ 0 < g (y - q₀) ∧ z y ∈ frontier Ω := by
    filter_upwards [eventually_mem_nhdsWithin,
      (hg_tend.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds one_pos)] with y hy hgy
    refine ⟨hy, hgy, ?_⟩
    have hgz : g (z y - q₀) = 1 := by
      dsimp only [g, z]; rw [add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.2 hgy.le),
        smul_eq_mul, inv_mul_cancel₀ hgy.ne']
    have hmem : z y - q₀ ∈ frontier U := (gauge_eq_one_iff_mem_frontier hUc hU_nhds).1 hgz
    rw [hpre, ← (Homeomorph.addLeft q₀).preimage_frontier] at hmem; simpa using hmem
  have hφz : Tendsto (fun y ↦ φ (z y)) (𝓝[closure Ω] x₀) (𝓝 (φ x₀)) :=
    (hφ x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hz_tend.mono_left nhdsWithin_le_nhds, hz_mem_fr.mono fun _ h ↦ h.2.2⟩)
  set h := boundaryConvexEnvelope Ω φ
  have hhconv := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hbound_tend : Tendsto (fun y ↦ (1 - g (y - q₀)) * h q₀ + g (y - q₀) * φ (z y))
      (𝓝[closure Ω] x₀) (𝓝 (φ x₀)) := by
    have hg_w := hg_tend.mono_left (nhdsWithin_le_nhds (s := closure Ω))
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hg_w).mul
      (tendsto_const_nhds (x := h q₀))).add (hg_w.mul hφz)
  filter_upwards [hz_mem_fr, hbound_tend.eventually
    (gt_mem_nhds (lt_add_of_pos_right (φ x₀) hε))] with y ⟨hycl, hgy, hzfr⟩ hlt
  have hgy_le : g (y - q₀) ≤ 1 := by
    rw [gauge_le_one_iff_mem_closure hUc hU_nhds, hpre, ← (Homeomorph.addLeft q₀).preimage_closure]
    simpa using hycl
  have hy_eq : (1 - g (y - q₀)) • q₀ + g (y - q₀) • z y = y := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ hgy.ne', one_smul]; module
  have hconv_y : h y ≤ (1 - g (y - q₀)) * h q₀ + g (y - q₀) * h (z y) := by
    simpa only [hy_eq, smul_eq_mul] using hhconv.2 (subset_closure hq₀)
      (frontier_subset_closure hzfr) (sub_nonneg.2 hgy_le) hgy.le (by ring)
  exact (hconv_y.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (boundaryConvexEnvelope_le_of_mem_frontier hb hne hφ hzfr) hgy.le) _)).trans_lt hlt

/-- **Boundary attainment of `boundaryConvexEnvelope` for convex-extendable data.** If `φ` extends
to a continuous convex function `w` on `closure Ω`, then `boundaryConvexEnvelope Ω φ = φ` on
`frontier Ω`, without requiring `HasStrictSupportingHyperplanes Ω`. -/
theorem eqOn_boundaryConvexEnvelope_of_exists_convexOn {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ : E → ℝ}
    (hw : ∃ w : E → ℝ, ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
      EqOn w φ (frontier Ω)) : EqOn (boundaryConvexEnvelope Ω φ) φ (frontier Ω) := by
  obtain ⟨w, hwc, hwcont, hwfr⟩ := hw
  have hφ : ContinuousOn φ (frontier Ω) :=
    (hwcont.mono frontier_subset_closure).congr fun z hz ↦ (hwfr hz).symm
  intro x hx; refine le_antisymm (boundaryConvexEnvelope_le_of_mem_frontier hb hne hφ hx) ?_
  rw [← hwfr hx]; exact le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hwc hwcont
    (fun z hz ↦ (hwfr hz).le) (frontier_subset_closure hx)

/-- **Continuity up to the boundary of `boundaryConvexEnvelope` for convex-extendable data.**
If `φ` agrees on `frontier Ω` with a continuous convex function `w` on `closure Ω`, then
`boundaryConvexEnvelope Ω φ` is continuous on `closure Ω`. -/
theorem continuousOn_boundaryConvexEnvelope_of_exists_convexOn {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ : E → ℝ}
    (hw : ∃ w : E → ℝ, ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
      EqOn w φ (frontier Ω)) : ContinuousOn (boundaryConvexEnvelope Ω φ) (closure Ω) := by
  obtain ⟨w, hwc, hwcont, hwfr⟩ := hw
  have hφ : ContinuousOn φ (frontier Ω) :=
    (hwcont.mono frontier_subset_closure).congr fun z hz ↦ (hwfr hz).symm
  have hcont_int := ((convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ).subset subset_closure
    hΩc).continuousOn hΩo
  have hhfr := eqOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne ⟨w, hwc, hwcont, hwfr⟩
  intro x hx; by_cases hxΩ : x ∈ Ω
  · exact (hcont_int.continuousAt (hΩo.mem_nhds hxΩ)).continuousWithinAt
  · have hxfr : x ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩
    rw [ContinuousWithinAt, hhfr hxfr, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_boundaryConvexEnvelope_lt_of_mem_frontier hΩo hΩc hb hne hφ hxfr hε,
      (hwcont x hx).eventually (lt_mem_nhds (show φ x - ε < w x by rw [hwfr hxfr]; linarith))]
      with y hycl hy_up hy_lo
    have hw_le := le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hwc hwcont
      (fun z hz ↦ (hwfr hz).le) hycl
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Zero Monge–Ampère measure of `boundaryConvexEnvelope` for convex-extendable data.**
If `Ω ⊆ E` (`[Nontrivial E]`) is a nonempty bounded open convex domain and `φ` extends to a
continuous convex function on `closure Ω`, then `boundaryConvexEnvelope Ω φ` (extended by `⊤` off
`Ω`) has zero Aleksandrov Monge–Ampère measure on `E`. -/
theorem mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero_of_exists_convexOn
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ : E → ℝ} (hw : ∃ w : E → ℝ,
      ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧ EqOn w φ (frontier Ω)) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (boundaryConvexEnvelope Ω φ x : EReal) else ⊤) = 0 := by
  classical
  obtain ⟨w₀, hw₀c, hw₀cont, hw₀fr⟩ := hw
  have hφ : ContinuousOn φ (frontier Ω) :=
    (hw₀cont.mono frontier_subset_closure).congr fun z hz ↦ (hw₀fr hz).symm
  set h := boundaryConvexEnvelope Ω φ
  set f : E → EReal := fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤
  have hhconv := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hhcont := continuousOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne
    ⟨w₀, hw₀c, hw₀cont, hw₀fr⟩
  have hhfr := eqOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne
    ⟨w₀, hw₀c, hw₀cont, hw₀fr⟩
  suffices hΩzero : mongeAmpereMeasure (volume : Measure E) f Ω = 0 by
    refine le_antisymm (Measure.le_iff.2 fun s _ ↦ ?_) (Measure.zero_le _)
    have hcompl : mongeAmpereMeasure (volume : Measure E) f Ωᶜ = 0 := by
      simpa [f, setOf_ite_ne_top, hΩo.interior_eq] using
        mongeAmpereMeasure_compl_interior (μ := (volume : Measure E)) (f := f)
    have huniv : s ⊆ Ω ∪ Ωᶜ := by rw [union_compl_self]; exact subset_univ s
    simpa [hΩzero, hcompl] using (measure_mono huniv).trans
      (measure_union_le (μ := mongeAmpereMeasure volume f) Ω Ωᶜ)
  by_contra hne0
  rw [mongeAmpereMeasure_ite_apply volume hΩo (hhconv.subset subset_closure hΩc)
    AbsolutelyContinuous.rfl hΩo.measurableSet, inter_self] at hne0
  let hBar : E → EReal := fun x ↦ if x ∈ closure Ω then (h x : EReal) else ⊤
  let Z : Set E := {p | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    p ∈ subdifferential (innerₗ E) hBar x₁ ∧ p ∈ subdifferential (innerₗ E) hBar x₂}
  have hnot_sub : ¬ (⋃ x ∈ Ω, {p : E | ∀ x' ∈ Ω, h x + ⟪x' - x, p⟫_ℝ ≤ h x'}) ⊆ Z := fun hsub ↦
    hne0 (measure_mono_null hsub (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume hBar))
  obtain ⟨p, hpU, hpZ⟩ := not_subset.mp hnot_sub; obtain ⟨x₀, hx₀, hp⟩ := mem_iUnion₂.mp hpU
  have hp_cl : ∀ y ∈ closure Ω, h x₀ + ⟪y - x₀, p⟫_ℝ ≤ h y :=
    fun y hy ↦ le_on_closure hp (by fun_prop) hhcont hy
  have hp_hBar : p ∈ subdifferential (innerₗ E) hBar x₀ :=
    (mem_subdifferential_ite_iff (innerₗ E) (subset_closure hx₀)).mpr fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hp_cl y hy
  have hstrict_fr : ∀ y ∈ frontier Ω, 0 < h y - (h x₀ + ⟪y - x₀, p⟫_ℝ) := fun y hy ↦ by
    refine (sub_nonneg.mpr (hp_cl y (frontier_subset_closure hy))).lt_of_ne' fun heq0 ↦ hpZ ?_
    refine ⟨x₀, y, fun hxy ↦ (hΩo.frontier_eq ▸ hy).2 (hxy ▸ hx₀), hp_hBar,
      (mem_subdifferential_ite_iff (innerₗ E) (frontier_subset_closure hy)).mpr fun z hz ↦ ?_⟩
    simp only [innerₗ_apply_apply]
    have hlin : ⟪z - x₀, p⟫_ℝ = ⟪y - x₀, p⟫_ℝ + ⟪z - y, p⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith [hp_cl z hz]
  have hgap_cont : ContinuousOn (fun y : E ↦ h y - (h x₀ + ⟪y - x₀, p⟫_ℝ)) (frontier Ω) :=
    (hhcont.mono frontier_subset_closure).sub (by fun_prop)
  obtain ⟨y₀, hy₀, hmin⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_isMinOn
    (nonempty_frontier_iff.mpr ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩) hgap_cont
  set ε : ℝ := (h y₀ - (h x₀ + ⟪y₀ - x₀, p⟫_ℝ)) / 2
  have hε : 0 < ε := half_pos (hstrict_fr y₀ hy₀)
  let ℓ : E → ℝ := fun y ↦ h x₀ + ⟪y - x₀, p⟫_ℝ + ε
  have hℓ_conv : ConvexOn ℝ (closure Ω) ℓ :=
    (((innerSL ℝ p).toLinearMap.convexOn hΩc.closure).add_const (h x₀ - ⟪p, x₀⟫_ℝ + ε)).congr
      fun y _ ↦ by
        simp only [ℓ, Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_left]; rw [real_inner_comm p y, real_inner_comm p x₀]; ring
  have hw_fr : ∀ y ∈ frontier Ω, max (h y) (ℓ y) ≤ φ y := fun y hy ↦ by
    have hm := isMinOn_iff.mp hmin y hy
    rw [max_eq_left (show ℓ y ≤ h y by dsimp only [ℓ, ε]; linarith [hstrict_fr y₀ hy₀])]
    exact (hhfr hy).le
  have hle := le_boundaryConvexEnvelope hΩo hΩc hb hne hφ (hhconv.sup hℓ_conv)
    (hhcont.sup (by fun_prop)) hw_fr (subset_closure hx₀)
  have hwx₀ : h x₀ + ε ≤ max (h x₀) (ℓ x₀) :=
    (show h x₀ + ε = ℓ x₀ by simp [ℓ]).symm ▸ le_max_right _ _
  change max (h x₀) (ℓ x₀) ≤ h x₀ at hle; linarith

end EnvelopeWithoutStrict

/-! ### 2. Uniform Boundary Collar Control and Limit Extensions -/

section CollarAndCompactness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_lower_affine_of_convexOn_frontier {Ω : Set E} {w : E → ℝ}
    (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω)) {φ : E → ℝ}
    (hwfr : EqOn w φ (frontier Ω)) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p_lo : E) (c_lo : ℝ),
      (∀ z ∈ closure Ω, ⟪p_lo, z⟫_ℝ + c_lo ≤ w z) ∧ ⟪p_lo, x₀⟫_ℝ + c_lo = φ x₀ - ε := by
  obtain ⟨l, c_lo, hlc_le, hlc_eq⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (s := closure Ω)
    (φ := w) (frontier_subset_closure hx₀) (show w x₀ - ε < w x₀ by linarith)
    isClosed_closure hwcont.lowerSemicontinuousOn hwc
  let p_lo : E := (InnerProductSpace.toDual ℝ E).symm l
  refine ⟨p_lo, c_lo, fun z hz ↦ ?_, ?_⟩
  · have h1 := hlc_le ⟨z, hz⟩
    simp only [Pi.add_apply, Set.domRestrict_apply, Function.comp_apply, RCLike.re_to_real,
      Function.const_apply] at h1
    rw [show ⟪p_lo, z⟫_ℝ = l z from InnerProductSpace.toDual_symm_apply]; exact h1
  · simp only [RCLike.re_to_real] at hlc_eq
    rw [show ⟪p_lo, x₀⟫_ℝ = l x₀ from InnerProductSpace.toDual_symm_apply, hlc_eq, hwfr hx₀]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma sub_affine_pow_le_of_mongeAmpereMeasure_le_bound {Ω U : Set E}
    [DecidablePred (· ∈ U)] (hUo : IsOpen U) (hUc : Convex ℝ U) (hU_sub : U ⊆ Ω)
    (hb : IsBounded Ω) {M : ℝ≥0∞} (hMfin : M ≠ ⊤) {u : E → ℝ} (huc : ConvexOn ℝ (closure U) u)
    (hucont : ContinuousOn u (closure U)) (hMA : mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) U ≤ M) {p : E} {c : ℝ}
    (hfr : ∀ z ∈ frontier U, ⟪p, z⟫_ℝ + c ≤ u z) {y : E} (hy : y ∈ U) {D : ℝ}
    (hD : infDist y Uᶜ ≤ D) : (max 0 (⟪p, y⟫_ℝ + c - u y)) ^ finrank ℝ E ≤ (2 ^ (finrank ℝ E + 1) *
      diam Ω ^ (finrank ℝ E - 1) * M.toReal / ((volume : Measure E) (ball 0 1)).toReal) * D := by
  set v : E → ℝ := fun z ↦ u z - (⟪p, z⟫_ℝ + c)
  rcases le_or_gt 0 (v y) with hvy0 | hvy0
  · rw [max_eq_left (by dsimp only [v] at hvy0; linarith), zero_pow (finrank_pos.ne')]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
      (pow_nonneg diam_nonneg _)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
      (infDist_nonneg.trans hD)
  have hv_conv : ConvexOn ℝ U v :=
    (huc.subset subset_closure hUc).sub (((innerSL ℝ p).toLinearMap.concaveOn hUc).add_const c)
  have hMA_v : mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ U then (v z : EReal) else ⊤) =
      mongeAmpereMeasure (volume : Measure E) (fun z ↦ if z ∈ U then (u z : EReal) else ⊤) := by
    have hfn : (fun z ↦ if z ∈ U then (v z : EReal) else ⊤) = fun z ↦ if z ∈ U then
        ((u z + (-(innerSL ℝ p).toLinearMap) z + -c : ℝ) : EReal) else ⊤ := by
      ext z; split_ifs
      · congr 1; simp only [v, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]; ring
      · rfl
    rw [hfn, mongeAmpereMeasure_ite_add_linearMap (volume : Measure E) u
      (-(innerSL ℝ p).toLinearMap) (-c)]
  have hAMP := (ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure (volume : Measure E)
    hUo (hb.subset hU_sub) hv_conv (hucont.sub (by fun_prop))
    (fun z hz ↦ by dsimp only [v]; linarith [hfr z hz]) hy).trans
    (mul_le_mul_of_nonneg_left (hMA_v ▸ hMA) zero_le)
  have hreal := ENNReal.toReal_mono (by finiteness : (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) *
    ENNReal.ofReal (diam U ^ (finrank ℝ E - 1) * infDist y Uᶜ) * M ≠ ⊤) hAMP
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _) infDist_nonneg),
    ← le_div_iff₀ (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_ne_top)] at hreal
  rw [max_eq_right (by dsimp only [v] at hvy0; linarith)]
  have hdiam_le : diam U ≤ diam Ω := diam_mono hU_sub hb
  have hinf_nn : 0 ≤ infDist y Uᶜ := infDist_nonneg
  calc (⟪p, y⟫_ℝ + c - u y) ^ finrank ℝ E = (-v y) ^ finrank ℝ E := by dsimp only [v]; ring_nf
    _ ≤ (2 ^ (finrank ℝ E + 1) * diam U ^ (finrank ℝ E - 1) * M.toReal /
          ((volume : Measure E) (ball 0 1)).toReal) * infDist y Uᶜ := by convert hreal using 1; ring
    _ ≤ _ := by gcongr

private lemma affine_sub_lt_of_mongeAmpereMeasure_le_ball {Ω U : Set E}
    [DecidablePred (· ∈ U)] (hUo : IsOpen U) (hUc : Convex ℝ U) (hU_sub : U ⊆ Ω)
    (hb : IsBounded Ω) {M : ℝ≥0∞} (hMfin : M ≠ ⊤) {u : E → ℝ} (huc : ConvexOn ℝ (closure U) u)
    (hucont : ContinuousOn u (closure U)) (hMA : mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ U then (u x : EReal) else ⊤) U ≤ M) {p : E} {c : ℝ}
    (hfr : ∀ z ∈ frontier U, ⟪p, z⟫_ℝ + c ≤ u z) {x₀ y : E} (hx₀ : x₀ ∈ Ωᶜ) (hy : y ∈ U)
    {η : ℝ} (hη : 0 < η) (hdist : dist y x₀ < η ^ finrank ℝ E / (2 ^ (finrank ℝ E + 1) *
      diam Ω ^ (finrank ℝ E - 1) * M.toReal / ((volume : Measure E) (ball 0 1)).toReal + 1)) :
    ⟪p, y⟫_ℝ + c - u y < η := by
  set C : ℝ := 2 ^ (finrank ℝ E + 1) * diam Ω ^ (finrank ℝ E - 1) * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal
  have hC0 : 0 ≤ C := by positivity
  have hpow := sub_affine_pow_le_of_mongeAmpereMeasure_le_bound hUo hUc hU_sub hb hMfin huc hucont
    hMA hfr hy ((infDist_le_infDist_of_subset (compl_subset_compl.2 hU_sub) (nonempty_compl.2
      fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb))).trans (infDist_le_dist_of_mem hx₀))
  have hpow_lt : (max 0 (⟪p, y⟫_ℝ + c - u y)) ^ finrank ℝ E < η ^ finrank ℝ E := calc
    _ ≤ C * dist y x₀ := hpow
    _ ≤ (C + 1) * dist y x₀ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (C + 1) * (η ^ finrank ℝ E / (C + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = η ^ finrank ℝ E := mul_div_cancel₀ _ (by positivity)
  by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hη.le (hge.trans (le_max_right _ _)) _) hpow_lt

/-- **Uniform boundary collar control without strict supporting hyperplanes.** Let `Ω ⊆ E`
(`[Nontrivial E]`) be a nonempty bounded open convex domain, and suppose `φ` agrees on
`frontier Ω` with a convex function `w` continuous on `closure Ω`. Given `M < ⊤`, `x₀ ∈ frontier Ω`,
and `ε > 0`, there is `δ > 0` such that every convex `u` continuous on `closure Ω` with
`u = φ` on `frontier Ω` and `MA_u(Ω) ≤ M` satisfies `φ x₀ - 2 * ε ≤ u y ≤ φ x₀ + 2 * ε` for all
`y ∈ closure Ω` with `dist y x₀ < δ`. -/
theorem exists_nhds_barrier_of_mongeAmpereMeasure_le_of_convexOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {φ w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w)
    (hwcont : ContinuousOn w (closure Ω)) (hwfr : EqOn w φ (frontier Ω)) {M : ℝ≥0∞}
    (hMfin : M ≠ ⊤) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u φ (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ y ∈ closure Ω, dist y x₀ < δ → φ x₀ - 2 * ε ≤ u y ∧ u y ≤ φ x₀ + 2 * ε := by
  have hφ : ContinuousOn φ (frontier Ω) :=
    (hwcont.mono frontier_subset_closure).congr fun z hz ↦ (hwfr hz).symm
  have hhcont := continuousOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne
    ⟨w, hwc, hwcont, hwfr⟩
  have hhfr := eqOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne ⟨w, hwc, hwcont, hwfr⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.1
    (hhcont x₀ (frontier_subset_closure hx₀)) ε hε
  obtain ⟨p_lo, c_lo, hlo_cl, hlo_x₀⟩ :=
    exists_lower_affine_of_convexOn_frontier hwc hwcont hwfr hx₀ hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1
    ((show Continuous (fun y : E ↦ ⟪p_lo, y⟫_ℝ + c_lo) by fun_prop).continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  set δ₃ : ℝ := (ε / 2) ^ finrank ℝ E / (2 ^ (finrank ℝ E + 1) * diam Ω ^ (finrank ℝ E - 1) *
    M.toReal / ((volume : Measure E) (ball 0 1)).toReal + 1)
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) (by positivity),
    fun {u} huc hucont hufr hMA y hy hdist ↦ ⟨?_, ?_⟩⟩
  · have hlo_y := (abs_lt.1 (Real.dist_eq _ _ ▸
      hball₁ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))))).1
    rw [hlo_x₀] at hlo_y
    by_cases hyΩ : y ∈ Ω
    · have hlt := affine_sub_lt_of_mongeAmpereMeasure_le_ball hΩo hΩc Subset.rfl hb hMfin huc
        hucont hMA (fun z hz ↦ by
          rw [hufr hz, ← hwfr hz]; exact hlo_cl z (frontier_subset_closure hz))
        (hΩo.frontier_eq ▸ hx₀).2 hyΩ (half_pos hε) (hdist.trans_le (min_le_right _ _)); linarith
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      rw [hufr hyfr, ← hwfr hyfr]; linarith [hlo_cl y (frontier_subset_closure hyfr)]
  · have h1 := le_boundaryConvexEnvelope hΩo hΩc hb hne hφ huc hucont (fun z hz ↦ (hufr hz).le) hy
    have h2 := (abs_lt.1 (Real.dist_eq _ _ ▸
      hball₂ hy (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))))).2
    rw [hhfr hx₀] at h2; linarith

private lemma exists_abs_le_of_mongeAmpereMeasure_le_local {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ : E → ℝ}
    (hφ : ContinuousOn φ (frontier Ω)) {M : ℝ≥0∞} (hMfin : M ≠ ⊤) :
    ∃ B : ℝ, ∀ {u : E → ℝ}, ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) →
      EqOn u φ (frontier Ω) →
      mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ω ≤ M →
      ∀ z ∈ Ω, |u z| ≤ B := by
  have hfrne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩
  have hKfr := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨zmin, _, hzmin⟩ := hKfr.exists_isMinOn hfrne hφ
  obtain ⟨zmax, _, hzmax⟩ := hKfr.exists_isMaxOn hfrne hφ
  set K : ℝ := (2 ^ (finrank ℝ E + 1) * diam Ω ^ (finrank ℝ E - 1) * M.toReal /
    ((volume : Measure E) (ball 0 1)).toReal * diam Ω + 1) ^ ((finrank ℝ E : ℝ)⁻¹)
  refine ⟨max |φ zmax| (|φ zmin| + K), fun {u} huc hucont hufr hMA z hz ↦ ?_⟩
  have hupper : u z ≤ φ zmax := (le_boundaryConvexEnvelope hΩo hΩc hb hne hφ huc hucont
    (fun w hw ↦ (hufr hw).le) (subset_closure hz)).trans <| by
      simpa using boundaryConvexEnvelope_le_affine hΩo hΩc hb hne hφ (p := 0) (c := φ zmax)
        (fun w hw ↦ by simp [isMaxOn_iff.1 hzmax w hw]) (subset_closure hz)
  have hinf_diam : infDist z Ωᶜ ≤ diam Ω := by
    obtain ⟨w₀, hw₀⟩ := hfrne
    calc infDist z Ωᶜ ≤ dist z w₀ := infDist_le_dist_of_mem (hΩo.frontier_eq ▸ hw₀).2
      _ ≤ diam (closure Ω) := dist_le_diam_of_mem hb.closure (subset_closure hz)
          (frontier_subset_closure hw₀)
      _ = diam Ω := diam_closure Ω
  have hpow := sub_affine_pow_le_of_mongeAmpereMeasure_le_bound hΩo hΩc Subset.rfl hb hMfin huc
    hucont hMA (p := 0) (c := φ zmin) (fun w hw ↦ by simp [hufr hw, isMinOn_iff.1 hzmin w hw])
    hz hinf_diam
  simp only [inner_zero_left, zero_add] at hpow
  have hsub : φ zmin - u z ≤ K := (le_max_right 0 _).trans <|
    (Real.pow_rpow_inv_natCast (le_max_left _ _) finrank_pos.ne').symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg (le_max_left _ _) _)
        (hpow.trans (le_add_of_le_of_nonneg (by ring_nf; rfl) zero_le_one)) (by positivity))
  exact abs_le.2 ⟨by linarith [neg_abs_le (φ zmin), le_max_right (|φ zmax|) (|φ zmin| + K)],
    by linarith [le_abs_self (φ zmax), le_max_left (|φ zmax|) (|φ zmin| + K)]⟩

private lemma tendstoUniformlyOn_closure_of_tendstoLocallyUniformlyOn_convex
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {φ w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w)
    (hwcont : ContinuousOn w (closure Ω)) (hwfr : EqOn w φ (frontier Ω)) {M : ℝ≥0∞}
    (hMfin : M ≠ ⊤) {us : ℕ → E → ℝ} {u : E → ℝ} (hconv : ∀ k, ConvexOn ℝ (closure Ω) (us k))
    (hcont : ∀ k, ContinuousOn (us k) (closure Ω)) (hfr : ∀ k, EqOn (us k) φ (frontier Ω))
    (hMA : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_fr : EqOn u φ (frontier Ω))
    (hloc : TendstoLocallyUniformlyOn us u atTop Ω) :
    TendstoUniformlyOn us u atTop (closure Ω) := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hbar_x : ∀ x ∈ frontier Ω, ∃ r > 0,
      (∀ k, ∀ y ∈ closure Ω, dist y x < r → |us k y - φ x| ≤ ε / 3) ∧
      (∀ y ∈ closure Ω, dist y x < r → |u y - φ x| ≤ ε / 3) := fun x hx ↦ by
    obtain ⟨δ₁, hδ₁, hbar⟩ := exists_nhds_barrier_of_mongeAmpereMeasure_le_of_convexOn hΩo hΩc hb
      hne hwc hwcont hwfr hMfin hx (ε := ε / 6) (by positivity)
    obtain ⟨δ₂, hδ₂, hu_osc⟩ := Metric.continuousWithinAt_iff.1
      (hu_cont x (frontier_subset_closure hx)) (ε / 3) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k y hy hdist ↦ ?_, fun y hy hdist ↦ ?_⟩
    · have hb' := hbar (hconv k) (hcont k) (hfr k) (hMA k) y hy (hdist.trans_le (min_le_left _ _))
      rw [abs_le]; constructor <;> linarith
    · have hu' := hu_osc hy (hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, hu_fr hx] at hu'; exact hu'.le
  choose r hr_pos hbar_us hbar_u using hbar_x
  obtain ⟨t, ht_sub, -, ht_cov⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).elim_finite_subcover_image
    (c := fun x ↦ ball x (if hx : x ∈ frontier Ω then r x hx else 1)) (fun _ _ ↦ isOpen_ball)
    fun x hx ↦ mem_biUnion hx (by simp only [hx, dite_true]; exact mem_ball_self (hr_pos x hx))
  set U : Set E := ⋃ x ∈ t, ball x (if hx : x ∈ frontier Ω then r x hx else 1)
  have hKc : IsCompact (closure Ω \ U) := hb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_ball)) sdiff_subset
  have hKΩ : closure Ω \ U ⊆ Ω := fun z hz ↦ by
    by_contra hzΩ; exact hz.2 (ht_cov (hΩo.frontier_eq.symm ▸ ⟨hz.1, hzΩ⟩))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩo).1 hloc _ hKΩ hKc) ε hε)
  refine eventually_atTop.2 ⟨N₀, fun k hk y hy ↦ ?_⟩
  by_cases hyU : y ∈ U
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 hyU; have hxfr : x ∈ frontier Ω := ht_sub hxt
    simp only [hxfr, dite_true, mem_ball] at hyx
    have h1 := hbar_us x hxfr k y hy hyx; have h2 := hbar_u x hxfr y hy hyx
    have htri : |u y - us k y| ≤ |u y - φ x| + |us k y - φ x| := by
      rw [show u y - us k y = (u y - φ x) - (us k y - φ x) by ring]; exact abs_sub _ _
    rw [Real.dist_eq]; linarith
  · exact hN₀ k hk y ⟨hy, hyU⟩

end CollarAndCompactness

/-! ### 3. Strictly Convex Gauge–Quadratic Exhaustion -/

section StrictlyConvexExhaustion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def strictGaugeSubdomain (Ω : Set E) (q₀ : E) (δ : ℝ) : Set E :=
  {x : E | gauge {v : E | q₀ + v ∈ Ω} (x - q₀) + δ * ‖x - q₀‖ ^ 2 < 1}

private lemma shiftedDomain_props {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {q₀ : E} (hq₀ : q₀ ∈ Ω) :
    let U : Set E := {v : E | q₀ + v ∈ Ω}; Convex ℝ U ∧ IsOpen U ∧ U ∈ 𝓝 (0 : E) := by
  let U : Set E := {v : E | q₀ + v ∈ Ω}
  have hU_vadd : U = (-q₀) +ᵥ Ω := by ext v; simp [U, mem_vadd_set_iff_neg_vadd_mem, neg_neg]
  have hUc : Convex ℝ U := by rw [hU_vadd]; exact hΩc.vadd (-q₀)
  have hUo : IsOpen U := hΩo.preimage (continuous_const.add continuous_id)
  exact ⟨hUc, hUo, hUo.mem_nhds (by simpa [U] using hq₀)⟩

variable [FiniteDimensional ℝ E]

private lemma strictGaugeSubdomain_props {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) {q₀ : E} (hq₀ : q₀ ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    let S := strictGaugeSubdomain Ω q₀ δ
    IsOpen S ∧ Convex ℝ S ∧ q₀ ∈ S ∧ closure S ⊆ Ω ∧ IsBounded S ∧
      HasStrictSupportingHyperplanes S := by
  let U : Set E := {v : E | q₀ + v ∈ Ω}
  obtain ⟨hUc, _, hU_nhds⟩ := shiftedDomain_props hΩo hΩc hq₀
  have hg_conv : ConvexOn ℝ univ (gauge U) := ⟨convex_univ, fun x _ y _ a b ha hb' _ ↦
    (gauge_add_le hUc (absorbent_nhds_zero hU_nhds) _ _).trans_eq (by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb', smul_eq_mul, smul_eq_mul])⟩
  have hshift : ∀ (x₀ y₀ : E) (r s : ℝ), r + s = 1 →
      (r • x₀ + s • y₀) - q₀ = r • (x₀ - q₀) + s • (y₀ - q₀) := fun x₀ y₀ r s hrs ↦ by
    calc r • x₀ + s • y₀ - q₀ = r • x₀ + s • y₀ - (r + s) • q₀ := by rw [hrs, one_smul]
      _ = r • (x₀ - q₀) + s • (y₀ - q₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x - q₀‖ ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb' hab ↦ by
      dsimp only; rw [hshift x y a b hab]
      exact ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).2
        (mem_univ _) (mem_univ _) ha hb' hab⟩
  let F : E → ℝ := fun x ↦ gauge U (x - q₀) + δ * ‖x - q₀‖ ^ 2
  have hF_conv : ConvexOn ℝ univ F := ConvexOn.add
    ⟨convex_univ, fun x _ y _ a b ha hb' hab ↦ by
      dsimp only; rw [hshift x y a b hab]; exact hg_conv.2 (mem_univ _) (mem_univ _) ha hb' hab⟩
    ((hsq.smul hδ.le).congr fun _ _ ↦ rfl)
  have hF_cont : Continuous F :=
    ((continuous_gauge hUc hU_nhds).comp (continuous_id.sub continuous_const)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let S : Set E := strictGaugeSubdomain Ω q₀ δ
  have hSo : IsOpen S := (show S = F ⁻¹' Iio 1 from rfl) ▸ isOpen_Iio.preimage hF_cont
  have hSc : Convex ℝ S := by
    simpa only [S, strictGaugeSubdomain, U, F, mem_ofPred_eq, mem_univ, true_and] using
      hF_conv.convex_lt 1
  have hcl_le : ∀ x ∈ closure S, F x ≤ 1 := fun x hx ↦ closure_minimal
    (fun _ hz ↦ (show F _ < 1 from hz).le) (isClosed_le hF_cont continuous_const) hx
  have hcl_sub : closure S ⊆ Ω := fun x hx ↦ by
    have hFx := hcl_le x hx; rcases eq_or_ne x q₀ with rfl | hne
    · exact hq₀
    · have hpos : 0 < δ * ‖x - q₀‖ ^ 2 :=
        mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
      simpa [U] using (interior_subset ((gauge_lt_one_iff_mem_interior hUc hU_nhds).1
        (by dsimp only [F] at hFx; linarith)) : x - q₀ ∈ U)
  refine ⟨hSo, hSc, by simp [strictGaugeSubdomain], hcl_sub,
    hb.subset (subset_closure.trans hcl_sub), ?_⟩
  rw [hasStrictSupportingHyperplanes_iff]; intro x hx
  have hx_eq : F x = 1 :=
    le_antisymm (hcl_le x (frontier_subset_closure hx)) (not_lt.1 (hSo.frontier_eq ▸ hx).2)
  obtain ⟨p_g, hp_g⟩ := hg_conv.exists_forall_add_inner_le isOpen_univ (mem_univ (x - q₀))
  refine ⟨p_g + (2 * δ) • (x - q₀), fun y hy hyx ↦ ?_⟩
  have hy_le : F y ≤ 1 := hcl_le y hy
  have hpos : 0 < δ * ‖y - x‖ ^ 2 :=
    mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)))
  have hid : ‖y - q₀‖ ^ 2 = ‖x - q₀‖ ^ 2 + 2 * ⟪x - q₀, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show y - q₀ = (x - q₀) + (y - x) by abel, norm_add_sq_real]
  have hid' : δ * ‖y - q₀‖ ^ 2 =
      δ * ‖x - q₀‖ ^ 2 + 2 * δ * ⟪x - q₀, y - x⟫_ℝ + δ * ‖y - x‖ ^ 2 := by
    linear_combination δ * hid
  have hpg_y := hp_g (y - q₀) (mem_univ _); rw [show y - q₀ - (x - q₀) = y - x by abel] at hpg_y
  have hinner : ⟪p_g + (2 * δ) • (x - q₀), y - x⟫_ℝ =
      ⟪y - x, p_g⟫_ℝ + 2 * δ * ⟪x - q₀, y - x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm p_g (y - x)]
  dsimp only [F] at hx_eq hy_le; linarith

private lemma strictGaugeSubdomain_exhaustion {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) {q₀ : E} (hq₀ : q₀ ∈ Ω) :
    let S : ℕ → Set E := fun k ↦ strictGaugeSubdomain Ω q₀ (1 / ((k : ℝ) + 1))
    Monotone S ∧ (∀ m n, m < n → closure (S m) ⊆ S n) ∧ ⋃ k, S k = Ω := by
  let S : ℕ → Set E := fun k ↦ strictGaugeSubdomain Ω q₀ (1 / ((k : ℝ) + 1))
  let U : Set E := {v : E | q₀ + v ∈ Ω}
  obtain ⟨hUc, hUo, hU_nhds⟩ := shiftedDomain_props hΩo hΩc hq₀
  have hmono : Monotone S := fun m n hmn x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_right
      (by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)) (sq_nonneg ‖x - q₀‖)
    change gauge _ _ + _ < 1 at hx ⊢; linarith
  have hcl_sub : ∀ m n, m < n → closure (S m) ⊆ S n := fun m n hmn x hx ↦ by
    have hF_cont : Continuous (fun y : E ↦ gauge U (y - q₀) + 1 / ((m : ℝ) + 1) * ‖y - q₀‖ ^ 2) :=
      ((continuous_gauge hUc hU_nhds).comp (continuous_id.sub continuous_const)).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hle : gauge U (x - q₀) + 1 / ((m : ℝ) + 1) * ‖x - q₀‖ ^ 2 ≤ 1 := closure_minimal
      (fun _ hz ↦ (show gauge U _ + _ < 1 from hz).le) (isClosed_le hF_cont continuous_const) hx
    rcases eq_or_ne x q₀ with rfl | hne
    · exact (strictGaugeSubdomain_props hΩo hΩc hb hq₀ (by positivity)).2.2.1
    · have hlt_inv : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        exact_mod_cast Nat.add_lt_add_right hmn 1
      have hmul_lt := mul_lt_mul_of_pos_right hlt_inv
        (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
      change gauge U (x - q₀) + 1 / ((n : ℝ) + 1) * ‖x - q₀‖ ^ 2 < 1; linarith
  refine ⟨hmono, hcl_sub, Subset.antisymm (iUnion_subset fun k ↦ subset_closure.trans
    (strictGaugeSubdomain_props hΩo hΩc hb hq₀ (by positivity)).2.2.2.1) fun x hx ↦ ?_⟩
  have hg_lt : gauge U (x - q₀) < 1 := by
    rw [gauge_lt_one_iff_mem_interior hUc hU_nhds, hUo.interior_eq]; simpa [U] using hx
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x - q₀‖ ^ 2 / (1 - gauge U (x - q₀)))
  have h1g : 0 < 1 - gauge U (x - q₀) := sub_pos.2 hg_lt
  have hlt : 1 / ((k : ℝ) + 1) * ‖x - q₀‖ ^ 2 < 1 - gauge U (x - q₀) := by
    have hk' : ‖x - q₀‖ ^ 2 / (1 - gauge U (x - q₀)) < (k : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ h1g] at hk'; rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith
  exact mem_iUnion.2 ⟨k, show gauge U (x - q₀) + 1 / ((k : ℝ) + 1) * ‖x - q₀‖ ^ 2 < 1 by linarith⟩

end StrictlyConvexExhaustion

/-! ### 4. Existence, Canonical Witness, and Source-Perturbation Stability -/

section ExistenceAndStability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_ite_of_boundary_osc {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) {φ u₀ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) (hu₀_conv : ConvexOn ℝ Ω u₀)
    (hosc : ∀ x₀ ∈ frontier Ω, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Ω, dist y x₀ < δ →
      φ x₀ - ε < u₀ y ∧ u₀ y < φ x₀ + ε) :
    ContinuousOn (fun z ↦ if z ∈ Ω then u₀ z else φ z) (closure Ω) := by
  let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else φ z
  have hu_eq : EqOn u u₀ Ω := fun z hz ↦ by simp [u, hz]
  have hu_fr : EqOn u φ (frontier Ω) := fun z hz ↦ by simp [u, (hΩo.frontier_eq ▸ hz).2]
  have hu_int : ContinuousOn u Ω := (hu₀_conv.congr hu_eq.symm).continuousOn hΩo
  intro x₀ hx₀; by_cases hx₀Ω : x₀ ∈ Ω
  · exact (hu_int.continuousAt (hΩo.mem_nhds hx₀Ω)).continuousWithinAt
  · have hx₀fr : x₀ ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx₀, hx₀Ω⟩
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hbar⟩ := hosc x₀ hx₀fr ε hε
    obtain ⟨δ₂, hδ₂, hφ_osc⟩ := Metric.continuousWithinAt_iff.1 (hφ x₀ hx₀fr) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
    change dist (u y) (u x₀) < ε; rw [Real.dist_eq, hu_fr hx₀fr]; by_cases hyΩ : y ∈ Ω
    · have hb' := hbar y hyΩ (hdist.trans_le (min_le_left _ _))
      rw [hu_eq hyΩ, abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      rw [hu_fr hyfr]
      simpa only [Real.dist_eq] using hφ_osc hyfr (hdist.trans_le (min_le_right _ _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
private lemma integral_restrict_eq_of_tsupport {U : Set E} {μ : Measure E} {ψ : C_c(E, ℝ)}
    (h : tsupport ψ ⊆ U) : ∫ z, ψ z ∂μ.restrict U = ∫ z, ψ z ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦
    by_contra fun h0 ↦ hz (h (subset_tsupport ψ h0))

omit [Nontrivial E] in
private lemma mongeAmpereMeasure_ite_eq_of_forall_integral_eq
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {ν : Measure E} (hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤)
    {u : E → ℝ} (hu_conv : ConvexOn ℝ (closure Ω) u)
    (heq : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) = ∫ z, ψ z ∂(ν.restrict Ω)) :
    mongeAmpereMeasure (volume : Measure E) (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      ν.restrict Ω := by
  have hMA_compl : mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) Ωᶜ = 0 := by
    simpa [setOf_ite_ne_top, hΩo.interior_eq] using mongeAmpereMeasure_compl_interior
      (volume : Measure E) (f := fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤)
  exact measure_eq_of_forall_integral_eq_on hΩo (fun K hKc _ ↦ mongeAmpereMeasure_lt_top volume
    (convexOn_iff_convex_epigraph_ite.1 (hu_conv.subset subset_closure hΩc)) ite_ne_bot
    AbsolutelyContinuous.rfl hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])) hfin_ν hMA_compl
    (by rw [Measure.restrict_apply hΩo.measurableSet.compl, compl_inter_self, measure_empty]) heq

/-- **Existence for the unweighted Alexandrov Dirichlet problem with convex-extendable data.**
For any nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`), any finite Borel measure
`ν` on `Ω` (`ν Ω < ⊤`), and any boundary datum `φ` agreeing on `frontier Ω` with a convex function
`w` continuous on `closure Ω`, there exists an unweighted Alexandrov Dirichlet solution `u`. -/
theorem exists_isAlexandrovDirichletSolution_of_convexOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {ν : Measure E} (hνfin : ν Ω < ⊤) {φ w : E → ℝ}
    (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    (hwfr : EqOn w φ (frontier Ω)) : ∃ u : E → ℝ, IsAlexandrovDirichletSolution Ω ν φ u := by
  classical
  let q₀ : E := hne.some
  let S : ℕ → Set E := fun k ↦ strictGaugeSubdomain Ω q₀ (1 / ((k : ℝ) + 1))
  have hS_props (k : ℕ) :=
    strictGaugeSubdomain_props hΩo hΩc hb hne.some_mem (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  obtain ⟨hSmono, hScl_sub, hS_union⟩ := strictGaugeSubdomain_exhaustion hΩo hΩc hb hne.some_mem
  have hSk_sub (k : ℕ) : S k ⊆ Ω := subset_closure.trans (hS_props k).2.2.2.1
  have hφ : ContinuousOn φ (frontier Ω) :=
    (hwcont.mono frontier_subset_closure).congr fun z hz ↦ (hwfr hz).symm
  set h : E → ℝ := boundaryConvexEnvelope Ω φ
  have hhconv := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hhcont := continuousOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne
    ⟨w, hwc, hwcont, hwfr⟩
  have hhfr := eqOn_boundaryConvexEnvelope_of_exists_convexOn hΩo hΩc hb hne ⟨w, hwc, hwcont, hwfr⟩
  have hMA_h0 := mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero_of_exists_convexOn
    hΩo hΩc hb hne ⟨w, hwc, hwcont, hwfr⟩
  choose uk huk using fun k ↦ exists_isAlexandrovDirichletSolution (hS_props k).1
    (hS_props k).2.1 (hS_props k).2.2.2.2.1 ⟨q₀, (hS_props k).2.2.1⟩ (hS_props k).2.2.2.2.2
    ((measure_mono (hSk_sub k)).trans_lt hνfin)
    (hhcont.mono (frontier_subset_closure.trans ((hS_props k).2.2.2.1.trans subset_closure)))
  have hsol_k (k : ℕ) := isAlexandrovDirichletSolution_iff.1 (huk k)
  have hMA_le (k : ℕ) : mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ S k then (uk k z : EReal) else ⊤) (S k) ≤ ν Ω := by
    rw [(hsol_k k).2.2.2, Measure.restrict_apply (hS_props k).1.measurableSet, inter_self]
    exact measure_mono (hSk_sub k)
  have huk_le_h : ∀ k, ∀ x ∈ S k, uk k x ≤ h x := fun k x hx ↦ by
    have hMA_h_Sk : mongeAmpereMeasure (volume : Measure E)
        (fun z ↦ if z ∈ S k then (h z : EReal) else ⊤) = 0 := by
      rw [mongeAmpereMeasure_ite_eq_restrict volume (hS_props k).1 (hS_props k).2.1
        (hSk_sub k) (hhconv.subset subset_closure hΩc), hMA_h0,
        Measure.restrict_zero]
    exact le_of_mongeAmpereMeasure_le_of_le_frontier volume (hS_props k).1
      (hS_props k).2.2.2.2.1 (hhconv.subset ((hSk_sub k).trans subset_closure) (hS_props k).2.1)
      ((hsol_k k).1.subset subset_closure (hS_props k).2.1)
      (hhcont.mono ((hS_props k).2.2.2.1.trans subset_closure)) (hsol_k k).2.1
      (by rw [hMA_h_Sk]; exact Measure.zero_le _) (fun z hz ↦ ((hsol_k k).2.2.1 hz).le) hx
  have huk_anti : ∀ m n, m ≤ n → ∀ x ∈ S m, uk n x ≤ uk m x := fun m n hmn x hx ↦ by
    rcases hmn.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hMA_eq : mongeAmpereMeasure (volume : Measure E)
          (fun z ↦ if z ∈ S m then (uk n z : EReal) else ⊤) =
          mongeAmpereMeasure (volume : Measure E)
            (fun z ↦ if z ∈ S m then (uk m z : EReal) else ⊤) := by
        rw [mongeAmpereMeasure_ite_eq_restrict volume (hS_props m).1
          (hS_props m).2.1 (hSmono hmn) ((hsol_k n).1.subset subset_closure (hS_props n).2.1),
          (hsol_k n).2.2.2,
          Measure.restrict_restrict_of_subset (hSmono hmn), ← (hsol_k m).2.2.2]
      exact le_of_mongeAmpereMeasure_le_of_le_frontier volume (hS_props m).1
        (hS_props m).2.2.2.2.1 ((hsol_k m).1.subset subset_closure (hS_props m).2.1)
        ((hsol_k n).1.subset ((hSmono hmn).trans subset_closure) (hS_props m).2.1) (hsol_k m).2.1
        ((hsol_k n).2.1.mono ((hScl_sub m n hlt).trans subset_closure)) hMA_eq.ge (fun z hz ↦ by
          rw [(hsol_k m).2.2.1 hz]
          exact huk_le_h n z (hScl_sub m n hlt (frontier_subset_closure hz))) hx
  obtain ⟨M_h, hMh⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hhcont
  let K_low : ℝ := (2 ^ (finrank ℝ E + 1) * diam Ω ^ (finrank ℝ E - 1) * (ν Ω).toReal /
    ((volume : Measure E) (ball 0 1)).toReal * diam Ω + 1) ^ ((finrank ℝ E : ℝ)⁻¹)
  have huk_low : ∀ k, ∀ x ∈ S k, -(M_h + K_low) ≤ uk k x := fun k x hx ↦ by
    have hsub := sub_affine_pow_le_of_mongeAmpereMeasure_le_bound (hS_props k).1 (hS_props k).2.1
      (hSk_sub k) hb hνfin.ne (hsol_k k).1 (hsol_k k).2.1 (hMA_le k) (p := 0) (c := -M_h)
      (fun z hz ↦ by
        simp only [inner_zero_left, zero_add, (hsol_k k).2.2.1 hz]
        have h1 := (abs_le.1 (by simpa only [Real.norm_eq_abs] using
          (hMh z (subset_closure ((hS_props k).2.2.2.1 (frontier_subset_closure hz)))))).1
        linarith) hx (D := diam Ω) (by
          obtain ⟨w₀, hw₀⟩ := nonempty_frontier_iff.2 ⟨⟨q₀, (hS_props k).2.2.1⟩,
            fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ (hS_props k).2.2.2.2.1)⟩
          calc infDist x (S k)ᶜ ≤ dist x w₀ :=
                infDist_le_dist_of_mem ((hS_props k).1.frontier_eq ▸ hw₀).2
            _ ≤ diam (closure Ω) := dist_le_diam_of_mem hb.closure (subset_closure (hSk_sub k hx))
                (subset_closure ((hS_props k).2.2.2.1 (frontier_subset_closure hw₀)))
            _ = diam Ω := diam_closure Ω)
    simp only [inner_zero_left, zero_add] at hsub
    have hle_K : max 0 (-M_h - uk k x) ≤ K_low := (Real.pow_rpow_inv_natCast (le_max_left _ _)
      finrank_pos.ne').symm.trans_le (Real.rpow_le_rpow (pow_nonneg (le_max_left _ _) _)
        (hsub.trans (le_add_of_le_of_nonneg (by ring_nf; rfl) zero_le_one)) (by positivity))
    linarith [le_max_right 0 (-M_h - uk k x)]
  let u₀ : E → ℝ := fun x ↦ limUnder atTop (fun k ↦ uk k x)
  have hu₀_lim : ∀ x ∈ Ω, Tendsto (fun k ↦ uk k x) atTop (𝓝 (u₀ x)) := fun x hx ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hS_union.symm ▸ hx)
    have ht_full := (tendsto_add_atTop_iff_nat m (f := fun k ↦ uk k x)).1 (tendsto_atTop_ciInf
      (f := fun j ↦ uk (j + m) x) (fun a b hab ↦ huk_anti (a + m) (b + m)
        (Nat.add_le_add_right hab m) x (hSmono (Nat.le_add_left m a) hm)) ⟨-(M_h + K_low), by
        rintro _ ⟨j, rfl⟩; exact huk_low (j + m) x (hSmono (Nat.le_add_left m j) hm)⟩)
    simpa only [u₀, ht_full.limUnder_eq] using ht_full
  have hu₀_conv : ConvexOn ℝ Ω u₀ := ⟨hΩc, fun x hx y hy a b ha hb hab ↦ by
    obtain ⟨m₁, hm₁⟩ := mem_iUnion.1 (hS_union.symm ▸ hx)
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.1 (hS_union.symm ▸ hy)
    exact le_of_tendsto_of_tendsto (hu₀_lim _ (hΩc hx hy ha hb hab))
      ((tendsto_const_nhds.mul (hu₀_lim x hx)).add (tendsto_const_nhds.mul (hu₀_lim y hy)))
      (eventually_atTop.2 ⟨max m₁ m₂, fun k hk ↦ (hsol_k k).1.2
        (subset_closure (hSmono ((le_max_left m₁ m₂).trans hk) hm₁))
        (subset_closure (hSmono ((le_max_right m₁ m₂).trans hk) hm₂)) ha hb hab⟩)⟩
  let u : E → ℝ := fun z ↦ if z ∈ Ω then u₀ z else φ z
  have hu_eq_u₀ : EqOn u u₀ Ω := fun z hz ↦ by simp [u, hz]
  have hu_fr : EqOn u φ (frontier Ω) := fun z hz ↦ by simp [u, (hΩo.frontier_eq ▸ hz).2]
  have hu_cont : ContinuousOn u (closure Ω) :=
    continuousOn_ite_of_boundary_osc hΩo hφ hu₀_conv fun x₀ hx₀fr ε hε ↦ by
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.1
        (hhcont x₀ (frontier_subset_closure hx₀fr)) (ε / 2) (half_pos hε)
      obtain ⟨p_lo, c_lo, hlo_cl, hlo_x₀⟩ :=
        exists_lower_affine_of_convexOn_frontier hwc hwcont hwfr hx₀fr (ε := ε / 3) (by positivity)
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1
        ((show Continuous (fun y : E ↦ ⟪p_lo, y⟫_ℝ + c_lo) by fun_prop).continuousAt (x := x₀))
        (ε / 4) (by positivity)
      set δ₃ : ℝ := (ε / 4) ^ finrank ℝ E / (2 ^ (finrank ℝ E + 1) *
        diam Ω ^ (finrank ℝ E - 1) * (ν Ω).toReal / ((volume : Measure E) (ball 0 1)).toReal + 1)
      refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) (by positivity), fun y hyΩ hdist ↦ ?_⟩
      have hh_y : h y < φ x₀ + ε / 2 := by
        have h1 := (abs_lt.1 (Real.dist_eq _ _ ▸ hball₂ (subset_closure hyΩ)
          (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))))).2
        rw [hhfr hx₀fr] at h1; linarith
      have hlo_y : φ x₀ - 2 * ε / 3 < ⟪p_lo, y⟫_ℝ + c_lo := by
        have h1 := (abs_lt.1 (Real.dist_eq _ _ ▸
          hball₁ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))))).1
        rw [hlo_x₀] at h1; linarith
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hS_union.symm ▸ hyΩ)
      have hu_hi := le_of_tendsto (hu₀_lim y hyΩ)
        (eventually_atTop.2 ⟨m, fun j hj ↦ huk_le_h j y (hSmono hj hm)⟩)
      have hu_lo : φ x₀ - 11 * ε / 12 ≤ u₀ y := ge_of_tendsto (hu₀_lim y hyΩ) <|
        eventually_atTop.2 ⟨m, fun j hj ↦ by
          have hlt := affine_sub_lt_of_mongeAmpereMeasure_le_ball (hS_props j).1
            (hS_props j).2.1 (hSk_sub j) hb hνfin.ne (hsol_k j).1 (hsol_k j).2.1
            (hMA_le j) (fun z hz ↦ by
              rw [(hsol_k j).2.2.1 hz]
              have hzcl := subset_closure ((hS_props j).2.2.2.1 (frontier_subset_closure hz))
              exact (hlo_cl z hzcl).trans (le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hwc
                hwcont (fun v hv ↦ (hwfr hv).le) hzcl)) (hΩo.frontier_eq ▸ hx₀fr).2
            (hSmono hj hm) (by positivity) (hdist.trans_le (min_le_right _ _)); linarith⟩
      exact ⟨by linarith, by linarith⟩
  have hu_conv : ConvexOn ℝ (closure Ω) u :=
    (hu₀_conv.congr hu_eq_u₀.symm).closure_of_continuousOn hu_cont
  have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤ := fun K hKc _ ↦ by
    rw [Measure.restrict_apply hKc.measurableSet]
    exact (measure_mono inter_subset_right).trans_lt hνfin
  refine ⟨u, isAlexandrovDirichletSolution_iff.2 ⟨hu_conv, hu_cont, hu_fr,
    mongeAmpereMeasure_ite_eq_of_forall_integral_eq hΩo hΩc hfin_ν hu_conv fun ψ hψΩ ↦ ?_⟩⟩
  obtain ⟨t, ht⟩ := ψ.hasCompactSupport.elim_finite_subcover S (fun k ↦ (hS_props k).1)
    (hS_union.symm ▸ hψΩ)
  set m := t.sup id
  have hψS : tsupport ψ ⊆ S m := fun z hz ↦ by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz); exact hSmono (Finset.le_sup hi) hzi
  have hloc_m : TendstoLocallyUniformlyOn (fun j ↦ uk (j + m)) u atTop (S m) :=
    Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto
      (fun j ↦ (hsol_k (j + m)).2.1.mono ((hSmono (Nat.le_add_left m j)).trans subset_closure))
      (fun x hx a b hab ↦ huk_anti (a + m) (b + m) (Nat.add_le_add_right hab m) x
        (hSmono (Nat.le_add_left m a) hx))
      (hu_cont.mono ((hSk_sub m).trans subset_closure)) (fun x hx ↦
        (hu_eq_u₀ (hSk_sub m hx) ▸ hu₀_lim x (hSk_sub m hx)).comp (tendsto_add_atTop_nat m))
  have hlim_lhs := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn (hS_props m).1
    (fun j ↦ ((hsol_k (j + m)).1.subset subset_closure (hS_props (j + m)).2.1).subset
      (hSmono (Nat.le_add_left m j)) (hS_props m).2.1) hloc_m ψ hψS
  rw [show (fun j ↦ ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ S m then (uk (j + m) x : EReal) else ⊤)) = fun _ ↦ ∫ z, ψ z ∂ν from
    funext fun j ↦ by
      rw [mongeAmpereMeasure_ite_eq_restrict volume (hS_props m).1
        (hS_props m).2.1 (hSmono (Nat.le_add_left m j))
        ((hsol_k (j + m)).1.subset subset_closure (hS_props (j + m)).2.1),
        (hsol_k (j + m)).2.2.2, Measure.restrict_restrict_of_subset (hSmono (Nat.le_add_left m j))]
      exact integral_restrict_eq_of_tsupport hψS] at hlim_lhs
  have hu_rest : ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ S m then (u x : EReal) else ⊤) =
      ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_eq_restrict volume (hS_props m).1 (hS_props m).2.1
      (hSk_sub m) (hu_conv.subset subset_closure hΩc)]
    exact integral_restrict_eq_of_tsupport hψS
  rw [hu_rest] at hlim_lhs; rw [integral_restrict_eq_of_tsupport hψΩ]
  exact (tendsto_const_nhds_iff.1 hlim_lhs).symm

/-- **Specification of `alexandrovDirichletSol` for convex-extendable boundary data.**
On any nonempty bounded open convex domain `Ω ⊆ E` (`[Nontrivial E]`), for a finite Borel measure
`ν` on `Ω` and boundary datum `φ` extending to a continuous convex function `w` on `closure Ω`,
`alexandrovDirichletSol Ω ν φ` satisfies `IsAlexandrovDirichletSolution Ω ν φ`. -/
theorem alexandrovDirichletSol_spec_of_convexOn {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {ν : Measure E} (hνfin : ν Ω < ⊤) {φ w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w)
    (hwcont : ContinuousOn w (closure Ω)) (hwfr : EqOn w φ (frontier Ω)) :
    IsAlexandrovDirichletSolution Ω ν φ (alexandrovDirichletSol Ω ν φ) := by
  have hex := exists_isAlexandrovDirichletSolution_of_convexOn hΩo hΩc hb hne hνfin hwc hwcont hwfr
  classical
  rw [alexandrovDirichletSol_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

/-- **Source-perturbation stability without strict supporting hyperplanes.** Let `Ω ⊆ E`
(`[Nontrivial E]`) be a nonempty bounded open convex domain and `φ` agree on `frontier Ω` with a
continuous convex function `w` on `closure Ω`. If `(ν_k)` has uniformly bounded mass on `Ω` and
converges vaguely to `ν` on `Ω`, and `u_k` and `u` solve the unweighted Alexandrov Dirichlet
problem for `(ν_k, φ)` and `(ν, φ)`, then `u_k → u` uniformly on `closure Ω`. -/
theorem tendstoUniformlyOn_of_isAlexandrovDirichletSolution_source_of_convexOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {φ w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w)
    (hwcont : ContinuousOn w (closure Ω)) (hwfr : EqOn w φ (frontier Ω))
    {νs : ℕ → Measure E} {ν : Measure E} {M : ℝ≥0∞} (hMfin : M ≠ ⊤) (hmass : ∀ k, νs k Ω ≤ M)
    (hvague : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun k ↦ ∫ x, ψ x ∂νs k) atTop (𝓝 (∫ x, ψ x ∂ν)))
    {us : ℕ → E → ℝ} {u : E → ℝ} (hus : ∀ k, IsAlexandrovDirichletSolution Ω (νs k) φ (us k))
    (hu : IsAlexandrovDirichletSolution Ω ν φ u) : TendstoUniformlyOn us u atTop (closure Ω) := by
  have hk (k : ℕ) := isAlexandrovDirichletSolution_iff.1 (hus k)
  have hu' := isAlexandrovDirichletSolution_iff.1 hu
  have hφ := (hwcont.mono frontier_subset_closure).congr fun z hz ↦ (hwfr hz).symm
  have hMA_le : ∀ k, mongeAmpereMeasure (volume : Measure E)
      (fun z ↦ if z ∈ Ω then (us k z : EReal) else ⊤) Ω ≤ M := fun k ↦ by
    rw [(hk k).2.2.2, Measure.restrict_apply hΩo.measurableSet, inter_self]; exact hmass k
  obtain ⟨B, hB⟩ := exists_abs_le_of_mongeAmpereMeasure_le_local hΩo hΩc hb hne hφ hMfin
  by_contra hnot; rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_strict : ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ n, ∃ y ∈ closure Ω, ε ≤ dist (u y) (us (sub n) y) := by
    choose f hf_ge hf_bad using fun m : ℕ ↦ Filter.frequently_atTop.1 hfreq m
    let sub : ℕ → ℕ := Nat.rec (f 0) fun _ prev ↦ f (prev + 1)
    refine ⟨sub, strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hf_ge (sub n + 1)), ?_⟩
    intro n; cases n with | zero => exact hf_bad 0 | succ n => exact hf_bad (sub n + 1)
  obtain ⟨sub, hsub_mono, hsub_bad⟩ := hex_strict
  obtain ⟨sub₂, v₀, hsub₂_mono, hv₀_conv, hloc⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_convexOn_bdd hΩo
      (fun n ↦ (hk (sub n)).1.subset subset_closure hΩc)
      (fun n z hz ↦ hB (hk (sub n)).1 (hk (sub n)).2.1 (hk (sub n)).2.2.1 (hMA_le (sub n)) z hz)
  set idx : ℕ → ℕ := sub ∘ sub₂; have hidx_mono : StrictMono idx := hsub_mono.comp hsub₂_mono
  let v : E → ℝ := fun z ↦ if z ∈ Ω then v₀ z else φ z
  have hv_eq_v₀ : EqOn v v₀ Ω := fun z hz ↦ by simp [v, hz]
  have hv_fr : EqOn v φ (frontier Ω) := fun z hz ↦ by simp [v, (hΩo.frontier_eq ▸ hz).2]
  have hv_cont : ContinuousOn v (closure Ω) :=
    continuousOn_ite_of_boundary_osc hΩo hφ hv₀_conv fun x₀ hx₀fr η hη ↦ by
      obtain ⟨δ, hδ, hbar⟩ := exists_nhds_barrier_of_mongeAmpereMeasure_le_of_convexOn hΩo hΩc hb
        hne hwc hwcont hwfr hMfin hx₀fr (ε := η / 3) (by positivity)
      refine ⟨δ, hδ, fun y hyΩ hdist ↦ ?_⟩
      have hlim := hloc.tendsto_at hyΩ
      have hlo := ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hbar (hk (idx n)).1
        (hk (idx n)).2.1 (hk (idx n)).2.2.1 (hMA_le (idx n)) y (subset_closure hyΩ) hdist).1)
      have hhi := le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hbar (hk (idx n)).1
        (hk (idx n)).2.1 (hk (idx n)).2.2.1 (hMA_le (idx n)) y (subset_closure hyΩ) hdist).2)
      exact ⟨by linarith, by linarith⟩
  have hv_conv : ConvexOn ℝ (closure Ω) v :=
    (hv₀_conv.congr hv_eq_v₀.symm).closure_of_continuousOn hv_cont
  have hloc_v := hloc.congr_right hv_eq_v₀.symm
  have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤ := fun K hKc _ ↦ by
    rw [← hu'.2.2.2]; exact mongeAmpereMeasure_lt_top volume
      (convexOn_iff_convex_epigraph_ite.1 (hu'.1.subset subset_closure hΩc))
      ite_ne_bot AbsolutelyContinuous.rfl hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
  have hv_sol : IsAlexandrovDirichletSolution Ω ν φ v :=
    isAlexandrovDirichletSolution_iff.2 ⟨hv_conv, hv_cont, hv_fr,
      mongeAmpereMeasure_ite_eq_of_forall_integral_eq hΩo hΩc hfin_ν hv_conv fun ψ hψΩ ↦ by
        have hlim_lhs := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn hΩo
          (fun n ↦ (hk (idx n)).1.subset subset_closure hΩc) hloc_v ψ hψΩ
        rw [show (fun n ↦ ∫ z, ψ z ∂mongeAmpereMeasure (volume : Measure E)
            (fun w ↦ if w ∈ Ω then (us (idx n) w : EReal) else ⊤)) =
          fun n ↦ ∫ z, ψ z ∂νs (idx n) from funext fun n ↦ by
            rw [(hk (idx n)).2.2.2]; exact integral_restrict_eq_of_tsupport hψΩ] at hlim_lhs
        rw [integral_restrict_eq_of_tsupport hψΩ]
        exact tendsto_nhds_unique hlim_lhs ((hvague ψ hψΩ).comp hidx_mono.tendsto_atTop)⟩
  have hv_eq_u := eqOn_of_isAlexandrovDirichletSolution hΩo hΩc hb hv_sol hu
  have hunif_u := tendstoUniformlyOn_closure_of_tendstoLocallyUniformlyOn_convex hΩo hΩc hb hne
    hwc hwcont hwfr hMfin (fun n ↦ (hk (idx n)).1) (fun n ↦ (hk (idx n)).2.1)
    (fun n ↦ (hk (idx n)).2.2.1) (fun n ↦ hMA_le (idx n)) hu'.2.1 hu'.2.2.1
    (hloc_v.congr_right fun z hz ↦ hv_eq_u (subset_closure hz))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif_u ε hε)
  obtain ⟨y, hy, hbad⟩ := hsub_bad (sub₂ N₀); exact (not_lt_of_ge hbad) (hN₀ N₀ le_rfl y hy)
end ExistenceAndStability

/-! ### 5. Non-Vacuity and Sharpness Witnesses on the Open Unit Square -/

section Witnesses
private lemma unitSquare_fin2_props :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsBounded Ω ∧ Ω.Nonempty := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
  have hΩ_eq : Ω = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x; simp [Ω]
  refine ⟨?_, ?_, ?_, ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num⟩⟩
  · change IsOpen Ω; rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  · change Convex ℝ Ω; rw [hΩ_eq]; exact convex_iInter fun i ↦
      (convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj i).toLinearMap
  · rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    have hterm : ∀ i : Fin 2, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
      have hxi := hx i; rw [Real.norm_eq_abs, sq_abs]; nlinarith [hxi.1, hxi.2]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by norm_num)

/-- Positive non-vacuity witness: on the open unit square `Ω = (0, 1)² ⊆ EuclideanSpace ℝ (Fin 2)`
(which fails `HasStrictSupportingHyperplanes`), the zero-boundary unweighted Monge–Ampère
Dirichlet problem with Lebesgue source `volume` admits the canonical solution
`alexandrovDirichletSol Ω volume 0`, which is strictly negative somewhere in `Ω`. -/
theorem witness_unitSquare_fin2_alexandrovDirichletSolution_of_convexOn
    [DecidablePred (· ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1})] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
    ¬ HasStrictSupportingHyperplanes Ω ∧
      IsAlexandrovDirichletSolution Ω volume 0 (alexandrovDirichletSol Ω volume 0) ∧
      ∃ x ∈ Ω, alexandrovDirichletSol Ω volume 0 x < 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
  obtain ⟨hΩo, hΩc, hb, hne⟩ := unitSquare_fin2_props
  have hsol := alexandrovDirichletSol_spec_of_convexOn hΩo hΩc hb hne
    (hb.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (convexOn_const (0 : ℝ) hΩc.closure) continuousOn_const fun _ _ ↦ rfl
  refine ⟨witness_not_hasStrictSupportingHyperplanes_unitSquare_fin2, hsol, ?_⟩
  obtain ⟨hconv, hcont, hfr, hMA⟩ := isAlexandrovDirichletSolution_iff.1 hsol
  by_contra hnot; push Not at hnot
  have hu_zero : EqOn (alexandrovDirichletSol Ω volume 0) 0 Ω := fun x hx ↦ le_antisymm
    (le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      hΩo hb (convexOn_const 0 hΩc) (hconv.subset subset_closure hΩc) continuousOn_const hcont
      (by rw [mongeAmpereMeasure_ite_const (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0]
          exact Measure.zero_le _) (fun z hz ↦ (hfr hz).le) hx) (hnot x hx)
  have hMA0 : mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ if x ∈ Ω then (alexandrovDirichletSol Ω volume 0 x : EReal) else ⊤) = 0 := by
    rw [show (fun x ↦ if x ∈ Ω then (alexandrovDirichletSol Ω volume 0 x : EReal) else ⊤) =
        fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤ from
      funext fun x ↦ by split_ifs with hx <;> [simp [hu_zero hx]; rfl],
      mongeAmpereMeasure_ite_const (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0]
  dsimp only [Ω] at hMA0
  rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl] at hMA0; rw [hMA0] at hMA
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Ω) hMA.symm
  rw [Measure.restrict_apply hΩo.measurableSet, inter_self] at h1
  exact (hΩo.measure_pos volume hne).ne' h1

/-- Negative sharpness witness: on the open unit square `Ω = (0, 1)² ⊆ EuclideanSpace ℝ (Fin 2)`,
the continuous boundary datum `φ(x) = -(x 0 - 1 / 2) ^ 2` admits no unweighted Alexandrov Dirichlet
solution for `ν = 0` (`witness_not_exists_alexandrovDirichletSolution_unitSquare_fin2`), and hence
admits no continuous convex extension to `closure Ω`. -/
theorem witness_unitSquare_fin2_not_exists_convexOn_extension
    [DecidablePred (· ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1})] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 - 1 / 2) ^ 2
    ContinuousOn φ (frontier Ω) ∧ (¬ ∃ u, IsAlexandrovDirichletSolution Ω 0 φ u) ∧
      ¬ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
        ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧ EqOn w φ (frontier Ω) := by
  obtain ⟨hΩo, hΩc, hb, hne⟩ := unitSquare_fin2_props
  have hsol := witness_not_exists_alexandrovDirichletSolution_unitSquare_fin2
  refine ⟨hsol.1, hsol.2, fun ⟨w, hwc, hwcont, hwfr⟩ ↦ hsol.2
    (exists_isAlexandrovDirichletSolution_of_convexOn hΩo hΩc hb hne (by simp) hwc hwcont hwfr)⟩
end Witnesses
end AlexandrovDirichlet
end
