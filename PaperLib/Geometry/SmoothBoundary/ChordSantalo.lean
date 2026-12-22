module

public import PaperLib.Geometry.SmoothBoundary.Santalo

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Chord Lengths and the Liouville–Santaló Kinematic Formula

Standard Lean axioms integral-geometric chord theory on smooth bounded domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), building on `PaperLib.Geometry.SmoothBoundary.Santalo`:

1. **Directed open-ray chord length (`chordLength`)**:
   first-exit forward chord length `chordLength Ω (x, σ)` of an open domain `Ω`, positivity on
   interior points and on the inward unit-sphere bundle `inwardSphereBundle Ω`, frontier exit
   characterization, shift identity `chordLength Ω (x + t • σ, σ) = chordLength Ω (x, σ) - t` along
   interior rays, lower semicontinuity on `Ω ×ˢ univ`, and unconditional Borel measurability via
   an `F_{σδ}` compact-interval tube representation.
2. **Liouville–Santaló kinematic formula (`santalo_direction_lintegral`, `santalo_integral`)**:
   grazing-ray tube nullity (`volume_grazingTube_eq_zero`), directional ray-chart decomposition,
   `ℝ≥0∞` Tonelli pushforward (`santalo_lintegral_of_measurable`,
   `map_rayParamMap_inwardBundleMeasure`), Banach-space integrability transfer
   (`santalo_integrable_iff`), Bochner Fubini kinematic formula (`santalo_integral`), and the
   Crofton–Santaló volume identities (`santalo_volume_eq_integral_chordLength`,
   `santalo_volume_eq_integral_chordLength_three`).

## Main declarations

* `TauCeti.PDE.chordLength`, `TauCeti.PDE.chordLength_def`, `TauCeti.PDE.chordLength_nonneg`,
  `TauCeti.PDE.chordLength_empty`, `TauCeti.PDE.chordLength_of_zero_dir`,
  `TauCeti.PDE.chordLength_of_notMem_closure`.
* `TauCeti.PDE.mem_domain_of_lt_chordLength`, `TauCeti.PDE.chordLength_le_of_notMem`,
  `TauCeti.PDE.chordLength_pos_of_mem_open`, `TauCeti.PDE.chordLength_pos_of_inwardSphereBundle`,
  `TauCeti.PDE.exit_mem_frontier_of_chordLength_pos`, `TauCeti.PDE.chordLength_le_diam_closure`,
  `TauCeti.PDE.chordLength_shift`.
* `TauCeti.PDE.lowerSemicontinuousOn_chordLength`, `TauCeti.PDE.measurable_chordLength`.
* `TauCeti.PDE.volume_grazingTube_eq_zero`, `TauCeti.PDE.santalo_direction_lintegral`,
  `TauCeti.PDE.santalo_lintegral_of_measurable`,
  `TauCeti.PDE.map_rayParamMap_inwardBundleMeasure`, `TauCeti.PDE.santalo_integrable_iff`,
  `TauCeti.PDE.santalo_integral`, `TauCeti.PDE.santalo_volume_eq_integral_chordLength`,
  `TauCeti.PDE.santalo_volume_eq_integral_chordLength_three`.

## References

* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press (2004).
* O. Chodosh, I. Ruohoniemi, *On minimizers in the liquid drop model*, §4 and Appendix A.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Bornology Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff Matrix

namespace TauCeti.PDE

/-! ### Open-Ray Forward Chord Length and Borel Measurability -/

section ChordLength

variable {n : ℕ}

/-- **Forward open chord length** `chordLength Ω (x, σ)` of `Ω ⊆ EuclideanSpace ℝ (Fin n)` from
`x` in direction `σ`: supremum of `t ≥ 0` such that `x + s • σ ∈ Ω` for all `s ∈ (0, t)`
(defaulting to `0` when `σ = 0` or `x ∉ closure Ω`). -/
def chordLength (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ Ω}}

/-- Definitional unfolding of `chordLength`. -/
theorem chordLength_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chordLength Ω u = sSup {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ Ω}} := by
  rw [chordLength]

/-- `chordLength Ω u` is always nonnegative. -/
theorem chordLength_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : 0 ≤ chordLength Ω u := by
  rw [chordLength_def]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1

private lemma bddAbove_chordSet {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu2 : u.2 ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ Ω}} := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball u.1
  have hnorm_pos : 0 < ‖u.2‖ := norm_pos_iff.mpr hu2
  refine ⟨max 0 (2 * (|R| + 1) / ‖u.2‖), fun t ht ↦ ?_⟩
  by_contra! hgt
  have ht_pos : 0 < t := (le_max_left 0 _).trans_lt hgt
  have hdist : ‖(t / 2) • u.2‖ < R := by
    simpa [dist_eq_norm] using hR (ht.2 ⟨half_pos ht_pos, half_lt_self ht_pos⟩)
  rw [norm_smul, Real.norm_of_nonneg (half_pos ht_pos).le] at hdist
  have hmul := (div_lt_iff₀ hnorm_pos).mp ((le_max_right 0 _).trans_lt hgt)
  linarith [le_abs_self R]

/-- Along the zero direction `σ = 0`, `chordLength Ω (x, 0) = 0`. -/
@[simp, grind =]
theorem chordLength_of_zero_dir (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : chordLength Ω (x, 0) = 0 := by
  rw [chordLength_def]
  by_cases hx : x ∈ Ω
  · refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    have hmem : max M 0 + 1 ∈ {t : ℝ | 0 ≤ t ∧
        Set.Ioo (0 : ℝ) t ⊆ {s : ℝ | x + s • (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω}} :=
      ⟨by positivity, fun _ _ ↦ by simpa using hx⟩
    linarith [hM hmem, le_max_left M 0]
  · have hsub : {t : ℝ | 0 ≤ t ∧
        Set.Ioo (0 : ℝ) t ⊆ {s : ℝ | x + s • (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω}} = {0} := by
      ext t
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨ht0, hsub⟩ ↦ le_antisymm (by_contra fun h ↦ ?_) ht0, fun h ↦ by subst h; simp⟩
      exact hx (by simpa using hsub ⟨half_pos (lt_of_not_ge h), half_lt_self (lt_of_not_ge h)⟩)
    rw [hsub, csSup_singleton]

/-- If `u.1 ∉ closure Ω`, then `chordLength Ω u = 0`. -/
theorem chordLength_of_notMem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hx : u.1 ∉ closure Ω) :
    chordLength Ω u = 0 := by
  by_cases hu2 : u.2 = 0
  · rw [← Prod.eta u, hu2, chordLength_of_zero_dir]
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl u.1 hx
    have hnorm_pos : 0 < ‖u.2‖ := norm_pos_iff.mpr hu2
    rw [chordLength_def]
    have hsub : {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ Ω}} = {0} := by
      ext t
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨ht0, hsub⟩ ↦ le_antisymm (by_contra fun h ↦ ?_) ht0, fun h ↦ by subst h; simp⟩
      have ht_pos : 0 < t := lt_of_not_ge h
      have hs_pos : 0 < min (t / 2) (r / (2 * ‖u.2‖)) :=
        lt_min (half_pos ht_pos) (div_pos hr (mul_pos two_pos hnorm_pos))
      have hdist : dist (u.1 + min (t / 2) (r / (2 * ‖u.2‖)) • u.2) u.1 < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hle := mul_le_mul_of_nonneg_right (min_le_right (t / 2) (r / (2 * ‖u.2‖))) hnorm_pos.le
        have hmul : r / (2 * ‖u.2‖) * ‖u.2‖ = r / 2 := by
          have hne := hnorm_pos.ne'
          field_simp
        linarith
      exact hball hdist (subset_closure
        (hsub ⟨hs_pos, (min_le_left _ _).trans_lt (half_lt_self ht_pos)⟩))
    rw [hsub, csSup_singleton]

/-- Negative/base witness: the empty domain has zero chord length everywhere. -/
@[simp, grind =]
theorem chordLength_empty (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    chordLength (∅ : Set (EuclideanSpace ℝ (Fin n))) u = 0 :=
  chordLength_of_notMem_closure (by simp)

/-- Every `s ∈ (0, chordLength Ω u)` satisfies `u.1 + s • u.2 ∈ Ω` when `Ω` is bounded. -/
theorem mem_domain_of_lt_chordLength {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs0 : 0 < s) (hst : s < chordLength Ω u) : u.1 + s • u.2 ∈ Ω := by
  have hu2 : u.2 ≠ 0 := fun h0 ↦ by
    rw [← Prod.eta u, h0, chordLength_of_zero_dir] at hst
    linarith
  rw [chordLength_def] at hst
  obtain ⟨t, ht_mem, hst'⟩ :=
    (lt_csSup_iff (bddAbove_chordSet hΩ_bdd hu2) ⟨0, le_rfl, by simp⟩).mp hst
  exact ht_mem.2 ⟨hs0, hst'⟩

/-- If `u.1 + t • u.2 ∉ Ω` for `t > 0` and `Ω` is bounded, then `chordLength Ω u ≤ t`. -/
theorem chordLength_le_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht0 : 0 < t) (hnot : u.1 + t • u.2 ∉ Ω) : chordLength Ω u ≤ t := by
  by_contra! hlt
  exact hnot (mem_domain_of_lt_chordLength hΩ_bdd ht0 hlt)

/-- Positive witness: if `x ∈ Ω` (`Ω` open and bounded) and `σ ≠ 0`, then
`0 < chordLength Ω (x, σ)`. -/
theorem chordLength_pos_of_mem_open {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {x σ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hσ : σ ≠ 0) :
    0 < chordLength Ω (x, σ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  have hnorm : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  have ht_pos : 0 < r / ‖σ‖ := div_pos hr hnorm
  rw [chordLength_def]
  refine lt_of_lt_of_le ht_pos
    (le_csSup (bddAbove_chordSet hΩ_bdd hσ) ⟨ht_pos.le, fun s hs ↦ hball ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
  exact (lt_div_iff₀ hnorm).mp hs.2

private lemma hasDerivAt_ray_defining {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (x σ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ ρ (x + s • σ)) ⟪σ, gradient ρ x⟫_ℝ 0 := by
  have hf : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • σ) := by
    rw [zero_smul, add_zero]
    exact (hρ_cd.differentiable (by simp) x).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • σ) σ (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add x
  have hfd : fderiv ℝ ρ x σ = ⟪σ, gradient ρ x⟫_ℝ := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L σ)
      (hasGradientAt_iff_hasFDerivAt.mp (hρ_cd.differentiable (by simp) x).hasGradientAt).fderiv
  exact hfd ▸ hf.comp_hasDerivAt (0 : ℝ) hlin

private lemma inner_gradient_nonneg_of_ray_nonneg {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) {x σ : EuclideanSpace ℝ (Fin n)} (hx0 : ρ x = 0)
    {δ : ℝ} (hδ : 0 < δ) (hnn : ∀ s ∈ Set.Ioo 0 δ, 0 ≤ ρ (x + s • σ)) :
    0 ≤ ⟪σ, gradient ρ x⟫_ℝ := by
  refine ge_of_tendsto (hasDerivAt_ray_defining hρ_cd x σ).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  change 0 ≤ s⁻¹ • (ρ (x + (0 + s) • σ) - ρ (x + (0 : ℝ) • σ))
  simp only [zero_add, zero_smul, add_zero, hx0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hnn s hs)

/-- At any inward-pointing `(x, σ) ∈ inwardSphereBundle Ω` of a smooth bounded domain (`n ≥ 2`),
`0 < chordLength Ω (x, σ)`. -/
theorem chordLength_pos_of_inwardSphereBundle (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hu : u ∈ inwardSphereBundle Ω) :
    0 < chordLength Ω u := by
  rw [mem_inwardSphereBundle_iff] at hu
  have hu2_ne : u.2 ≠ 0 := by
    intro h0
    have hnorm : ‖u.2‖ = 1 := by simpa using hu.2.1
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨ρ, hρ_cd, -, hρ_zero, hρ_neg_ext, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hgrad_eq : gradient ρ u.1 = inwardUnitNormal Ω u.1 :=
    (inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hu.1).symm
  have hderiv : HasDerivAt (fun s : ℝ ↦ ρ (u.1 + s • u.2)) ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ 0 :=
    hgrad_eq ▸ hasDerivAt_ray_defining hρ_cd u.1 u.2
  have hev := eventually_nhdsWithin_iff.mp
    (hderiv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hu.2.2))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  rw [chordLength_def]
  refine lt_of_lt_of_le hδ_pos (le_csSup (bddAbove_chordSet hΩ.isBounded hu2_ne)
    ⟨hδ_pos.le, fun s hs ↦ ?_⟩)
  have hsl : 0 < s⁻¹ • (ρ (u.1 + (0 + s) • u.2) - ρ (u.1 + (0 : ℝ) • u.2)) :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2) hs.1
  simp only [zero_add, zero_smul, add_zero, hρ_zero u.1 hu.1, sub_zero, smul_eq_mul] at hsl
  have hρs_pos : 0 < ρ (u.1 + s • u.2) := pos_of_mul_pos_right hsl (inv_nonneg.mpr hs.1.le)
  by_contra hnot
  by_cases hcl : u.1 + s • u.2 ∈ closure Ω
  · exact absurd (hρ_zero _ ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩) hρs_pos.ne'
  · linarith [hρ_neg_ext _ hcl]

/-- First exit point `u.1 + chordLength Ω u • u.2` lies on `frontier Ω` whenever `Ω` is open and
bounded and `0 < chordLength Ω u`. -/
theorem exit_mem_frontier_of_chordLength_pos {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hpos : 0 < chordLength Ω u) :
    u.1 + chordLength Ω u • u.2 ∈ frontier Ω := by
  have hu2 : u.2 ≠ 0 := fun h0 ↦ by
    rw [← Prod.eta u, h0, chordLength_of_zero_dir] at hpos
    linarith
  have hnorm : 0 < ‖u.2‖ := norm_pos_iff.mpr hu2
  have hcl : u.1 + chordLength Ω u • u.2 ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (chordLength Ω u / 2) (ε / (2 * ‖u.2‖))
    have hδ_pos : 0 < δ := lt_min (half_pos hpos) (div_pos hε (mul_pos two_pos hnorm))
    have hδ_lt : δ < chordLength Ω u := (min_le_left _ _).trans_lt (half_lt_self hpos)
    refine ⟨u.1 + (chordLength Ω u - δ) • u.2,
      mem_domain_of_lt_chordLength hΩ_bdd (sub_pos.mpr hδ_lt) (sub_lt_self _ hδ_pos), ?_⟩
    rw [dist_eq_norm,
      show u.1 + chordLength Ω u • u.2 - (u.1 + (chordLength Ω u - δ) • u.2) = δ • u.2 by
        rw [sub_smul]; abel,
      norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hle := mul_le_mul_of_nonneg_right (min_le_right (chordLength Ω u / 2) (ε / (2 * ‖u.2‖)))
      hnorm.le
    have hmul : ε / (2 * ‖u.2‖) * ‖u.2‖ = ε / 2 := by
      have hne := hnorm.ne'
      field_simp
    change δ * ‖u.2‖ < ε
    dsimp only [δ]
    linarith
  refine ⟨hcl, ?_⟩
  rw [hΩ_open.interior_eq]
  intro hmem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open _ hmem
  have hδ : 0 < r / (2 * ‖u.2‖) := div_pos hr (mul_pos two_pos hnorm)
  have hmem_ext : chordLength Ω u + r / (2 * ‖u.2‖) ∈
      {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | u.1 + s • u.2 ∈ Ω}} := by
    refine ⟨by linarith, fun s hs ↦ ?_⟩
    rcases lt_trichotomy s (chordLength Ω u) with hsl | rfl | hls
    · exact mem_domain_of_lt_chordLength hΩ_bdd hs.1 hsl
    · exact hmem
    · refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm,
        show u.1 + s • u.2 - (u.1 + chordLength Ω u • u.2) = (s - chordLength Ω u) • u.2 by
          rw [sub_smul]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hls.le)]
      have hlt_mul := mul_lt_mul_of_pos_right
        (by linarith [hs.2] : s - chordLength Ω u < r / (2 * ‖u.2‖)) hnorm
      have hmul : r / (2 * ‖u.2‖) * ‖u.2‖ = r / 2 := by
        have hne := hnorm.ne'
        field_simp
      linarith
  have hle : chordLength Ω u + r / (2 * ‖u.2‖) ≤ chordLength Ω u := by
    rw [chordLength_def]
    exact le_csSup (bddAbove_chordSet hΩ_bdd hu2) hmem_ext
  linarith

/-- For unit direction `‖u.2‖ = 1` and `u.1 ∈ closure Ω`, `chordLength Ω u ≤ diam (closure Ω)`. -/
theorem chordLength_le_diam_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hu1 : u.1 ∈ closure Ω) (hu2 : ‖u.2‖ = 1) : chordLength Ω u ≤ Metric.diam (closure Ω) := by
  by_cases hpos : 0 < chordLength Ω u
  · have hex := (exit_mem_frontier_of_chordLength_pos hΩ_open hΩ_bdd hpos).1
    have hd := Metric.dist_le_diam_of_mem hΩ_bdd.closure hu1 hex
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu2, mul_one,
      Real.norm_of_nonneg hpos.le] at hd
  · linarith [chordLength_nonneg Ω u, Metric.diam_nonneg (s := closure Ω)]

/-- **Shift identity along an open chord**: for `t ∈ (0, chordLength Ω (x, σ))`,
`chordLength Ω (x + t • σ, σ) = chordLength Ω (x, σ) - t`. -/
theorem chordLength_shift {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) {x σ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht0 : 0 < t) (htL : t < chordLength Ω (x, σ)) :
    chordLength Ω (x + t • σ, σ) = chordLength Ω (x, σ) - t := by
  have hσ : σ ≠ 0 := fun h0 ↦ by
    rw [h0, chordLength_of_zero_dir] at htL
    linarith
  refine le_antisymm ?_ ?_
  · refine chordLength_le_of_notMem hΩ_bdd (sub_pos.mpr htL) ?_
    rw [add_assoc, ← add_smul, add_sub_cancel]
    have hex := (exit_mem_frontier_of_chordLength_pos hΩ_open hΩ_bdd (ht0.trans htL)).2
    rwa [hΩ_open.interior_eq] at hex
  · have hsub : Set.Ioo (0 : ℝ) (chordLength Ω (x, σ) - t) ⊆
        {s | (x + t • σ) + s • σ ∈ Ω} := fun s hs ↦ by
      have hts : t + s < chordLength Ω (x, σ) := by linarith [hs.2]
      change (x + t • σ) + s • σ ∈ Ω
      rw [add_assoc, ← add_smul]
      exact mem_domain_of_lt_chordLength hΩ_bdd (by linarith [hs.1]) hts
    nth_rw 1 [chordLength_def]
    exact le_csSup (bddAbove_chordSet hΩ_bdd hσ) ⟨(sub_pos.mpr htL).le, hsub⟩

private lemma isOpen_compact_interval_tube {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (a b : ℝ) :
    IsOpen {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ∀ s ∈ Set.Icc a b, u.1 + s • u.2 ∈ Ω} := by
  rw [Metric.isOpen_iff]
  intro u hu
  rcases le_or_gt a b with hab | hba
  · have hcont : Continuous
        (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          p.1.1 + p.2 • p.1.2) :=
      continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)
    have hloc : ∀ s : ℝ, ∃ r > 0, s ∈ Set.Icc a b →
        ∀ u' ∈ Metric.ball u r, ∀ s' ∈ Metric.ball s r, u'.1 + s' • u'.2 ∈ Ω := fun s ↦ by
      by_cases hs : s ∈ Set.Icc a b
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hcont) (u, s) (hu s hs)
        refine ⟨δ, hδ, fun _ u' hu' s' hs' ↦ ?_⟩
        exact @hball (u', s') (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu' hs')
      · exact ⟨1, one_pos, fun h ↦ absurd h hs⟩
    choose r hr_pos hr using hloc
    obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun s ↦ Metric.ball s (r s))
      fun s _ ↦ Metric.ball_mem_nhds s (hr_pos s)
    obtain ⟨s₀, hs₀t, hs₀_min⟩ := t.exists_min_image r
      (let ⟨s, hst, _⟩ := mem_iUnion₂.mp (ht_cov (left_mem_Icc.mpr hab)); ⟨s, hst⟩)
    refine ⟨r s₀, hr_pos s₀, fun u' hu' s hs ↦ ?_⟩
    obtain ⟨s₁, hs₁t, hs_ball⟩ := mem_iUnion₂.mp (ht_cov hs)
    exact hr s₁ (ht_sub s₁ hs₁t) u' (Metric.ball_subset_ball (hs₀_min s₁ hs₁t) hu') s hs_ball
  · exact ⟨1, one_pos, fun _ _ s hs ↦ absurd (hs.1.trans hs.2) (not_le_of_gt hba)⟩

/-- On the interior phase domain `Ω ×ˢ Set.univ`, `chordLength Ω` is lower semicontinuous for every
open bounded set `Ω`. -/
theorem lowerSemicontinuousOn_chordLength {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) :
    LowerSemicontinuousOn (chordLength Ω) (Ω ×ˢ Set.univ) := by
  intro u hu y hy
  rcases lt_or_ge y 0 with hy_neg | hy_nn
  · exact Eventually.of_forall fun u' ↦ hy_neg.trans_le (chordLength_nonneg Ω u')
  · have hu2 : u.2 ≠ 0 := fun h0 ↦ by
      rw [← Prod.eta u, h0, chordLength_of_zero_dir] at hy
      linarith
    have hm_pos : 0 < (y + chordLength Ω u) / 2 := by linarith
    have hm_lt : (y + chordLength Ω u) / 2 < chordLength Ω u := by linarith
    have htube : u ∈ {u' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ s ∈ Set.Icc 0 ((y + chordLength Ω u) / 2), u'.1 + s • u'.2 ∈ Ω} := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hu.1
      · exact mem_domain_of_lt_chordLength hΩ_bdd hs_pos (hs.2.trans_lt hm_lt)
    have hopen : IsOpen ({u' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | u'.2 ≠ 0} ∩
        {u' | ∀ s ∈ Set.Icc 0 ((y + chordLength Ω u) / 2), u'.1 + s • u'.2 ∈ Ω}) :=
      (isClosed_eq continuous_snd continuous_const).isOpen_compl.inter
        (isOpen_compact_interval_tube hΩ_open 0 _)
    refine nhdsWithin_le_nhds (Filter.Eventually.mono (hopen.mem_nhds ⟨hu2, htube⟩) ?_)
    rintro u' ⟨hu'2, hu't⟩
    have hm_le : (y + chordLength Ω u) / 2 ≤ chordLength Ω u' := by
      rw [chordLength_def]
      exact le_csSup (bddAbove_chordSet hΩ_bdd hu'2)
        ⟨hm_pos.le, fun s hs ↦ hu't s ⟨hs.1.le, hs.2.le⟩⟩
    linarith

/-- **Unconditional Borel measurability of `chordLength Ω`** for every open bounded set
`Ω ⊆ EuclideanSpace ℝ (Fin n)`: each upper level set `{u | c < chordLength Ω u}` (`c ≥ 0`) is an
`F_{σδ}` Borel set. -/
theorem measurable_chordLength {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) : Measurable (chordLength Ω) := by
  refine measurable_of_Ioi fun c ↦ ?_
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · convert MeasurableSet.univ
    ext u
    simp [hc_neg.trans_le (chordLength_nonneg Ω u)]
  · let T : ℕ → ℝ := fun m ↦ c + 1 / ((m : ℝ) + 1)
    have hT_pos : ∀ m, 0 < T m := fun _ ↦ add_pos_of_nonneg_of_pos hc_nn (by positivity)
    have heq : chordLength Ω ⁻¹' Set.Ioi c =
        {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | u.2 ≠ 0} ∩
          ⋃ m : ℕ, ⋂ k : ℕ,
            {u | ∀ s ∈ Set.Icc (T m / ((k : ℝ) + 3)) (T m - T m / ((k : ℝ) + 3)),
              u.1 + s • u.2 ∈ Ω} := by
      ext u
      simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter]
      refine ⟨fun hlt ↦ ?_, fun ⟨hu2, m, hm⟩ ↦ ?_⟩
      · have hu2 : u.2 ≠ 0 := fun h0 ↦ by
          rw [← Prod.eta u, h0, chordLength_of_zero_dir] at hlt
          linarith
        obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨hu2, m, fun k s hs ↦ mem_domain_of_lt_chordLength hΩ_bdd ?_ ?_⟩
        · exact (div_pos (hT_pos m) (by positivity : (0 : ℝ) < (k : ℝ) + 3)).trans_le hs.1
        · have hdiv_pos : 0 < T m / ((k : ℝ) + 3) := div_pos (hT_pos m) (by positivity)
          have hTm : T m < chordLength Ω u := by dsimp [T]; linarith
          linarith [hs.2]
      · have hsub_Ioo : Set.Ioo (0 : ℝ) (T m) ⊆ {s | u.1 + s • u.2 ∈ Ω} := fun s hs ↦ by
          have hδ_pos : 0 < min s (T m - s) := lt_min hs.1 (sub_pos.mpr hs.2)
          obtain ⟨k, hk⟩ := exists_nat_gt (T m / min s (T m - s))
          have hdiv : T m / ((k : ℝ) + 3) < min s (T m - s) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)).mpr
              (((div_lt_iff₀ hδ_pos).mp
                (by linarith : T m / min s (T m - s) < (k : ℝ) + 3)).trans_eq (mul_comm _ _))
          exact hm k s ⟨(hdiv.trans_le (min_le_left _ _)).le,
            by linarith [hdiv.trans_le (min_le_right s (T m - s))]⟩
        have hle : T m ≤ chordLength Ω u := by
          rw [chordLength_def]
          exact le_csSup (bddAbove_chordSet hΩ_bdd hu2) ⟨(hT_pos m).le, hsub_Ioo⟩
        have hcT : c < T m := lt_add_of_pos_right c (by positivity)
        linarith
    rw [heq]
    exact (isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet.inter <|
      MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun k ↦
        (isOpen_compact_interval_tube hΩ_open _ _).measurableSet

end ChordLength

/-! ### Grazing-Tube Nullity and the Liouville–Santaló Kinematic Formula -/

section SantaloFormula

variable {n : ℕ}

private def chartRayMap (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (v w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  WithLp.toLp 2 (g w.snd + w.fst • v.fst, w.snd + w.fst • v.snd)

private lemma chartRayMap_eq_normalGraph_add (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (v w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    chartRayMap g v w = TauCeti.normalGraphEmbedding g w.snd + w.fst • v := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [chartRayMap]

private def graphJacobianWeight (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  v.fst - fderiv ℝ g y v.snd

private lemma graphJacobianWeight_eq_inner_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    (σ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : TauCeti.normalGraphEmbedding g y ∈ normalCylinder a b) :
    graphJacobianWeight g (e.linear σ) y =
      Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) *
        ⟪σ, inwardUnitNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))⟫_ℝ := by
  have hnorm_eq := linear_inwardUnitNormal_eq_graphNormal hn hΩ hg_cd hmem_Ω hmem_fr hy
  have hip : ⟪σ, inwardUnitNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))⟫_ℝ =
      ⟪e.linearIsometryEquiv σ,
        e.linear (inwardUnitNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y)))⟫_ℝ :=
    (e.linearIsometryEquiv.inner_map_map _ _).symm
  have hfd_grad : fderiv ℝ g y (e.linear σ).snd = ⟪gradient g y, (e.linear σ).snd⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ ↦ L (e.linear σ).snd)
      (hasGradientAt_iff_hasFDerivAt.mp (hg_cd.differentiable (by simp) y).hasGradientAt).fderiv
  have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hip, hnorm_eq, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
  change (e.linear σ).fst - fderiv ℝ g y (e.linear σ).snd = _
  rw [hfd_grad, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, inner_neg_right, real_inner_comm]
  change (e.linearIsometryEquiv σ).ofLp.1 - ⟪gradient g y, (e.linearIsometryEquiv σ).ofLp.2⟫_ℝ = _
  ring

private lemma hasFDerivAt_chartRayMap {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (v w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    HasFDerivAt (chartRayMap g v)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).symm
        |>.toContinuousLinearMap.comp
          ((((fderiv ℝ g w.snd).comp (WithLp.sndL 2 ℝ ℝ _)) +
            (WithLp.fstL 2 ℝ ℝ _).smulRight v.fst).prod
            (WithLp.sndL 2 ℝ ℝ _ + (WithLp.fstL 2 ℝ ℝ _).smulRight v.snd))) w := by
  unfold chartRayMap
  have h1 := ((hg_cd.differentiable (by simp) w.snd).hasFDerivAt.comp w
    ((WithLp.sndL 2 ℝ ℝ _).hasFDerivAt (x := w))).add
    (((WithLp.fstL 2 ℝ ℝ _).hasFDerivAt (x := w)).smul_const v.fst)
  have h2 := ((WithLp.sndL 2 ℝ ℝ _).hasFDerivAt (x := w)).add
    (((WithLp.fstL 2 ℝ ℝ _).hasFDerivAt (x := w)).smul_const v.snd)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.hasFDerivAt.comp w (h1.prodMk h2)

private lemma det_fderiv_chartRayMap (hn : 2 ≤ n) {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (v w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    (fderiv ℝ (chartRayMap g v) w).det = graphJacobianWeight g v w.snd := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let W := WithLp 2 (ℝ × E')
  let Dg : E' →L[ℝ] ℝ := fderiv ℝ g w.snd
  rw [(hasFDerivAt_chartRayMap hg_cd v w).fderiv]
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  let L_prod : (ℝ × E') →ₗ[ℝ] (ℝ × E') :=
    ((((Dg.comp (ContinuousLinearMap.snd ℝ ℝ E')) +
      (ContinuousLinearMap.fst ℝ ℝ E').smulRight v.fst).prod
      (ContinuousLinearMap.snd ℝ ℝ E' + (ContinuousLinearMap.fst ℝ ℝ E').smulRight v.snd) :
        (ℝ × E') →L[ℝ] (ℝ × E')) : (ℝ × E') →ₗ[ℝ] (ℝ × E'))
  have hconj : (((P.symm.toContinuousLinearMap.comp
      ((((Dg.comp (WithLp.sndL 2 ℝ ℝ E')) + (WithLp.fstL 2 ℝ ℝ E').smulRight v.fst).prod
        (WithLp.sndL 2 ℝ ℝ E' + (WithLp.fstL 2 ℝ ℝ E').smulRight v.snd)) :
          W →L[ℝ] (ℝ × E')) : W →L[ℝ] W) : W →ₗ[ℝ] W)) =
      (P.symm.toLinearEquiv : (ℝ × E') →ₗ[ℝ] W) ∘ₗ L_prod ∘ₗ
        (P.symm.toLinearEquiv.symm : W →ₗ[ℝ] (ℝ × E')) := by ext z; rfl
  change LinearMap.det (((P.symm.toContinuousLinearMap.comp _) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
    v.fst - Dg v.snd
  rw [hconj, LinearMap.det_conj]
  let A : (ℝ × E') →ₗ[ℝ] (ℝ × E') :=
    { toFun := fun p ↦ (p.1 + Dg p.2, p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]; ring) rfl }
  let c : ℝ := v.fst - Dg v.snd
  let B : (ℝ × E') →ₗ[ℝ] (ℝ × E') :=
    { toFun := fun p ↦ (p.1 * c, p.2 + p.1 • v.snd)
      map_add' := fun _ _ ↦ Prod.ext (by simp [add_mul]) (by simp [add_smul]; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [mul_assoc]) (by simp [mul_smul]) }
  have hAB : L_prod = A.comp B := LinearMap.ext fun p ↦ by
    refine Prod.ext ?_ rfl
    change Dg p.2 + p.1 * v.fst = p.1 * c + Dg (p.2 + p.1 • v.snd)
    simp only [c, map_add, map_smul, smul_eq_mul]
    ring
  rw [hAB, LinearMap.det_comp]
  let e_idx : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  let b : Module.Basis (Fin n) ℝ (ℝ × E') :=
    ((Module.Basis.singleton (Fin 1) ℝ).prod
      (EuclideanSpace.basisFun (Fin (n - 1)) ℝ).toBasis).reindex e_idx
  have he0 : e_idx.symm ⟨0, by omega⟩ = Sum.inl 0 := by
    apply e_idx.injective
    ext
    simp [e_idx]
  have hek : ∀ i : Fin n, i.val ≠ 0 →
      e_idx.symm i = Sum.inr ⟨i.val - 1, by omega⟩ := fun i hi0 ↦ by
    apply e_idx.injective
    rw [e_idx.apply_symm_apply]
    ext
    simp [e_idx]
    omega
  have hb0 : b ⟨0, by omega⟩ = ((1 : ℝ), 0) := by
    simp [b, Module.Basis.reindex_apply, he0, Module.Basis.prod_apply]
  have hbj : ∀ k : Fin (n - 1),
      b (e_idx (Sum.inr k)) = ((0 : ℝ), EuclideanSpace.single k 1) := fun k ↦ by
    simp [b, Module.Basis.reindex_apply, Module.Basis.prod_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hrepr0 : ∀ p : ℝ × E', b.repr p ⟨0, by omega⟩ = p.1 := fun p ↦ by
    simp [b, he0]
  have hreprk : ∀ (p : ℝ × E') (i : Fin n) (hi0 : i.val ≠ 0),
      b.repr p i = p.2 ⟨i.val - 1, by omega⟩ := fun p i hi0 ↦ by
    simp [b, hek i hi0,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hdetA : LinearMap.det A = 1 := by
    rw [← LinearMap.det_toMatrix b]
    have htri : (LinearMap.toMatrix b b A).BlockTriangular id := fun i j hij ↦ by
      have hi0 : i.val ≠ 0 := by change j < i at hij; omega
      rw [LinearMap.toMatrix_apply, hreprk _ i hi0]
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hb0]
        simp [A]
      · let k : Fin (n - 1) := ⟨j.val - 1, by omega⟩
        have hj_eq : j = e_idx (Sum.inr k) := by
          rw [← e_idx.apply_symm_apply j, hek j hj0]
        have hik : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [k] at hv
          change j < i at hij
          omega
        rw [hj_eq, hbj k]
        simp [A, hik]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hrepr0, hb0]
      simp [A]
    · let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hi_eq : i = e_idx (Sum.inr k) := by
        rw [← e_idx.apply_symm_apply i, hek i hi0]
      rw [hreprk _ i hi0]
      change (A (b i)).2 k = 1
      rw [hi_eq, hbj k]
      simp [A]
  have hdetB : LinearMap.det B = c := by
    rw [← LinearMap.det_toMatrix b, ← Matrix.det_transpose]
    let M := (LinearMap.toMatrix b b B)ᵀ
    have htri : M.BlockTriangular id := fun i j hij ↦ by
      have hi0 : i.val ≠ 0 := by change j < i at hij; omega
      change LinearMap.toMatrix b b B j i = 0
      rw [LinearMap.toMatrix_apply]
      let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hi_eq : i = e_idx (Sum.inr k) := by rw [← e_idx.apply_symm_apply i, hek i hi0]
      rw [hi_eq, hbj k]
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hrepr0]
        simp [B]
      · have hjk : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [k] at hv
          change j < i at hij
          omega
        rw [hreprk _ j hj0]
        simp [B, hjk]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = c := by
      change LinearMap.toMatrix b b B ⟨0, by omega⟩ ⟨0, by omega⟩ = c
      rw [LinearMap.toMatrix_apply, hrepr0, hb0]
      simp [B]
    have hdiag_pos : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → M i i = 1 := fun i hi ↦ by
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hi_eq : i = e_idx (Sum.inr k) := by
        rw [← e_idx.apply_symm_apply i, hek i hi0]
      change LinearMap.toMatrix b b B i i = 1
      rw [LinearMap.toMatrix_apply, hreprk _ i hi0]
      change (B (b i)).2 k = 1
      rw [hi_eq, hbj k]
      simp [B]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)), hdiag0,
      Finset.prod_eq_one fun i hi ↦ hdiag_pos i (Finset.ne_of_mem_erase hi), mul_one]
  rw [hdetA, hdetB, one_mul]

private lemma exists_finite_boundaryChartCover (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (k : ℕ) (e : Fin k → EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (g : Fin k → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : Fin k → ℝ),
      (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j, ∀ z ∈ normalCylinder (a j) (b j),
        (e j).symm z ∈ Ω ↔ g j (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
      (∀ j, ∀ z ∈ normalCylinder (a j) (b j),
        (e j).symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g j (WithLp.ofLp z).2) ∧
      frontier Ω ⊆ ⋃ j : Fin k, (e j).symm '' normalCylinder (a j) (b j) := by
  classical
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hchart_at : ∀ x₀ ∈ frontier Ω,
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
        (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
        x₀ ∈ e.symm '' normalCylinder a b ∧ ContDiff ℝ ∞ g ∧
        (∀ z ∈ normalCylinder a b, e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
        (∀ z ∈ normalCylinder a b,
          e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) := fun x₀ hx₀ ↦ by
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, -, -, hmem_Ω, hmem_fr, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    exact ⟨e, g, a, b, ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩,
      hg_cd, hmem_Ω, hmem_fr⟩
  choose e g a b hx_cyl hg_cd hmem_Ω hmem_fr using hchart_at
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier Ω ↦ (e x.val x.property).symm '' normalCylinder (a x.val x.property)
        (b x.val x.property))
    (fun x ↦ (e x.val x.property).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_cyl x hx⟩)
  let idx : Fin t.card ≃ t := (Finset.equivFin t).symm
  refine ⟨t.card, fun j ↦ e (idx j).val.val (idx j).val.property, fun j ↦ g (idx j).val.val
      (idx j).val.property,
    fun j ↦ a (idx j).val.val (idx j).val.property, fun j ↦ b (idx j).val.val (idx j).val.property,
    fun j ↦ hg_cd _ _, fun j ↦ hmem_Ω _ _, fun j ↦ hmem_fr _ _, fun x hx ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨idx.symm ⟨p, hpt⟩, by simpa [idx.apply_symm_apply] using hxp⟩

/-- **Grazing-tube nullity**: for any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) and any direction
`σ : EuclideanSpace ℝ (Fin n)`, the grazing tube
`{w ∈ ℝⁿ | ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ}` has
`n`-dimensional Lebesgue measure zero. -/
theorem volume_grazingTube_eq_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    (σ : EuclideanSpace ℝ (Fin n)) :
    volume {w : EuclideanSpace ℝ (Fin n) |
      ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ} = 0 := by
  classical
  obtain ⟨k, e, g, a, b, hg_cd, hmem_Ω, hmem_fr, hcov_fr⟩ :=
    exists_finite_boundaryChartCover hn hΩ
  have hcov : {w : EuclideanSpace ℝ (Fin n) |
      ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ} ⊆
      ⋃ j : Fin k, (e j).symm '' (chartRayMap (g j) ((e j).linear σ) ''
        {w | graphJacobianWeight (g j) ((e j).linear σ) w.snd = 0}) := by
    rintro w ⟨x, hx_fr, s, horth, rfl⟩
    obtain ⟨j, z, hz_cyl, rfl⟩ := mem_iUnion.mp (hcov_fr hx_fr)
    have hfst : z.fst = g j z.snd := (hmem_fr j z hz_cyl).mp hx_fr
    have hz_ng : TauCeti.normalGraphEmbedding (g j) z.snd = z :=
      WithLp.ofLp_injective 2 (Prod.ext (by simpa using hfst.symm) (by simp))
    have hy_cyl : TauCeti.normalGraphEmbedding (g j) z.snd ∈ normalCylinder (a j) (b j) := by
      rwa [hz_ng]
    refine mem_iUnion.mpr ⟨j, chartRayMap (g j) ((e j).linear σ) (WithLp.toLp 2 (s, z.snd)),
      ⟨WithLp.toLp 2 (s, z.snd), ?_, rfl⟩, ?_⟩
    · change graphJacobianWeight (g j) ((e j).linear σ) z.snd = 0
      rw [graphJacobianWeight_eq_inner_inwardUnitNormal hn hΩ (hg_cd j) (hmem_Ω j) (hmem_fr j)
        σ hy_cyl, hz_ng, horth, mul_zero]
    · rw [chartRayMap_eq_normalGraph_add, WithLp.toLp_fst, WithLp.toLp_snd, hz_ng]
      apply (e j).injective
      have hm := (e j).map_vadd ((e j).symm z) (s • σ)
      simp only [vadd_eq_add, AffineIsometryEquiv.apply_symm_apply, map_smul] at hm
      rw [AffineIsometryEquiv.apply_symm_apply]
      simpa [add_comm] using hm.symm
  have hfinW : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun j ↦ ?_)
  have hB0 : volume (chartRayMap (g j) ((e j).linear σ) ''
      {w | graphJacobianWeight (g j) ((e j).linear σ) w.snd = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun w _ ↦ (hasFDerivAt_chartRayMap (hg_cd j) ((e j).linear σ) w).hasFDerivWithinAt)
      (fun w (hw : graphJacobianWeight _ _ w.snd = 0) ↦ by
        rw [← (hasFDerivAt_chartRayMap (hg_cd j) ((e j).linear σ) w).fderiv,
          det_fderiv_chartRayMap hn (hg_cd j)]
        exact hw)
  have hvolW : (μHE[n] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) = volume :=
    (congrArg (fun d ↦ (μHE[d] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))))
      hfinW.symm).trans InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hvolRn : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume :=
    (congrArg (fun d ↦ (μHE[d] : Measure (EuclideanSpace ℝ (Fin n))))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm).trans
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [← hvolRn, (e j).symm.isometry.euclideanHausdorffMeasure_image, hvolW]
  exact hB0

private lemma injOn_boundary_ray {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (σ : EuclideanSpace ℝ (Fin n))
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (ht₁ : t₁ ∈ Set.Ioo 0 (chordLength Ω (x₁, σ)))
    (ht₂ : t₂ ∈ Set.Ioo 0 (chordLength Ω (x₂, σ)))
    (heq : x₁ + t₁ • σ = x₂ + t₂ • σ) : x₁ = x₂ ∧ t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hx₁_eq : x₁ = x₂ + (t₂ - t₁) • σ := by
      calc x₁ = (x₁ + t₁ • σ) - t₁ • σ := by abel
        _ = (x₂ + t₂ • σ) - t₁ • σ := by rw [heq]
        _ = x₂ + (t₂ - t₁) • σ := by rw [sub_smul]; abel
    exact (hΩ_open.interior_eq ▸ hx₁.2) (hx₁_eq ▸ mem_domain_of_lt_chordLength hΩ_bdd
      (sub_pos.mpr hlt) (by linarith [ht₁.1, ht₂.2]))
  · exact ⟨add_right_cancel heq, rfl⟩
  · exfalso
    have hx₂_eq : x₂ = x₁ + (t₁ - t₂) • σ := by
      calc x₂ = (x₂ + t₂ • σ) - t₂ • σ := by abel
        _ = (x₁ + t₁ • σ) - t₂ • σ := by rw [heq]
        _ = x₁ + (t₁ - t₂) • σ := by rw [sub_smul]; abel
    exact (hΩ_open.interior_eq ▸ hx₂.2) (hx₂_eq ▸ mem_domain_of_lt_chordLength hΩ_bdd
      (sub_pos.mpr hgt) (by linarith [ht₂.1, ht₁.2]))

private lemma exists_inward_entry_of_mem_sdiff_grazing (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : ‖σ‖ = 1) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω)
    (hng : z ∉ {w | ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ}) :
    ∃ x ∈ frontier Ω, 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ ∧
      ∃ t ∈ Set.Ioo 0 (chordLength Ω (x, σ)), z = x + t • σ := by
  have hnegσ_ne : (-σ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0
    have hnorm : ‖(-σ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp [hσ]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  let t₀ := chordLength Ω (z, -σ)
  have ht₀_pos : 0 < t₀ := chordLength_pos_of_mem_open hΩ.isOpen hΩ.isBounded hz hnegσ_ne
  let x := z + t₀ • (-σ)
  have hx_fr : x ∈ frontier Ω := exit_mem_frontier_of_chordLength_pos hΩ.isOpen hΩ.isBounded ht₀_pos
  have hz_eq : z = x + t₀ • σ := by simp [x, smul_neg]
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen z hz
  have ht₀_lt : t₀ < chordLength Ω (x, σ) := by
    have hσ_ne : σ ≠ 0 := by intro h0; rw [h0, norm_zero] at hσ; norm_num at hσ
    have hmem : t₀ + r / 2 ∈ {t : ℝ | 0 ≤ t ∧ Set.Ioo (0 : ℝ) t ⊆ {s | x + s • σ ∈ Ω}} := by
      refine ⟨by linarith, fun s hs ↦ ?_⟩
      change x + s • σ ∈ Ω
      rcases lt_or_ge s t₀ with hlt | hge
      · rw [show x + s • σ = z + (t₀ - s) • (-σ) by simp [x, sub_smul, smul_neg]; abel]
        exact mem_domain_of_lt_chordLength hΩ.isBounded (sub_pos.mpr hlt) (by linarith [hs.1])
      · refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, hz_eq,
          show x + s • σ - (x + t₀ • σ) = (s - t₀) • σ by rw [sub_smul]; abel,
          norm_smul, hσ, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
        linarith [hs.2]
    have hle : t₀ + r / 2 ≤ chordLength Ω (x, σ) := by
      rw [chordLength_def]
      exact le_csSup (bddAbove_chordSet hΩ.isBounded hσ_ne) hmem
    linarith
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hnn : 0 ≤ ⟪σ, inwardUnitNormal Ω x⟫_ℝ := by
    rw [inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx_fr]
    exact inner_gradient_nonneg_of_ray_nonneg hρ_cd (hρ_zero x hx_fr) ht₀_pos fun s hs ↦
      (hρ_pos _ (mem_domain_of_lt_chordLength hΩ.isBounded hs.1 (hs.2.trans ht₀_lt))).le
  exact ⟨x, hx_fr, lt_of_le_of_ne hnn (fun h0 ↦ hng ⟨x, hx_fr, t₀, h0.symm, hz_eq⟩),
    t₀, ⟨ht₀_pos, ht₀_lt⟩, hz_eq⟩

/-- **Directional Santaló formula (`ℝ≥0∞` Lebesgue integral)**: for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), unit vector `σ ∈ S^{n-1}`, and measurable `f : ℝⁿ → ℝ≥0∞`,
`∫⁻ z in Ω, f z = ∫⁻ x in {x | 0 < ⟪σ, ν_Ω(x)⟫_ℝ}, ⟪σ, ν_Ω(x)⟫_ℝ *
  ∫⁻ t in Ioo 0 (chordLength Ω (x, σ)), f (x + t • σ)`. -/
theorem santalo_direction_lintegral (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : ‖σ‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Ω, f z ∂volume =
      ∫⁻ x in {x | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ},
        ENNReal.ofReal ⟪σ, inwardUnitNormal Ω x⟫_ℝ *
          (∫⁻ t in Set.Ioo 0 (chordLength Ω (x, σ)), f (x + t • σ) ∂volume)
        ∂(surfaceMeasure Ω) := by
  classical
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let W := WithLp 2 (ℝ × E')
  have hfinE' : finrank ℝ E' = n - 1 := finrank_euclideanSpace_fin
  obtain ⟨k, e, g, a, b, hg_cd, hmem_Ω, hmem_fr, hcov_fr⟩ :=
    exists_finite_boundaryChartCover hn hΩ
  let C_raw : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    if hm : m < k then frontier Ω ∩ ((e ⟨m, hm⟩).symm '' normalCylinder (a ⟨m, hm⟩) (b ⟨m, hm⟩))
    else ∅
  have hm_raw : ∀ m, MeasurableSet (C_raw m) := fun m ↦ by
    dsimp only [C_raw]
    split_ifs with hm
    · exact isClosed_frontier.measurableSet.inter
        (((e ⟨m, hm⟩).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _)).measurableSet)
    · exact MeasurableSet.empty
  let S : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ disjointed C_raw j.val
  have hm_S : ∀ j, MeasurableSet (S j) := fun j ↦ MeasurableSet.disjointed hm_raw j.val
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦
    disjoint_disjointed C_raw (Fin.val_ne_of_ne hij)
  have hS_sub : ∀ j : Fin k, S j ⊆ frontier Ω ∩ ((e j).symm '' normalCylinder (a j) (b j)) :=
    fun j x hx ↦ by simpa [C_raw, j.isLt] using disjointed_subset C_raw j.val hx
  have hS_union : (⋃ j : Fin k, S j) = frontier Ω := by
    have hraw_eq : (⋃ m : ℕ, C_raw m) = frontier Ω := by
      ext x
      simp only [mem_iUnion, C_raw]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hx ↦ ?_⟩
      · split_ifs at hm
        · exact hm.1
        · exact False.elim hm
      · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov_fr hx)
        exact ⟨j.val, by simp [j.isLt, hx, hxj]⟩
    refine Eq.trans ?_ (iUnion_disjointed.trans hraw_eq)
    ext x
    simp only [mem_iUnion, S]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, hj⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    by_cases hmk : m < k
    · exact ⟨⟨m, hmk⟩, hm⟩
    · exfalso
      have hsub := disjointed_subset C_raw m hm
      simp [C_raw, hmk] at hsub
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ}
  have hm_Hpos : MeasurableSet Hpos :=
    measurableSet_lt measurable_const
      ((continuous_const.inner continuous_id).measurable.comp (measurable_inwardUnitNormal hn hΩ))
  let Φ : Fin k → E' → EuclideanSpace ℝ (Fin n) := fun j y ↦
    (e j).symm (TauCeti.normalGraphEmbedding (g j) y)
  have hΦ_cont : ∀ j, Continuous (Φ j) := fun j ↦
    (e j).symm.continuous.comp (continuous_iff_continuousAt.mpr fun y ↦
      ((hg_cd j).differentiable (by simp) y).hasFDerivAt.normalGraphEmbedding.continuousAt)
  let B_j : Fin k → Set E' := fun j ↦ Φ j ⁻¹' (S j ∩ Hpos)
  have hm_Bj : ∀ j, MeasurableSet (B_j j) := fun j ↦
    ((hm_S j).inter hm_Hpos).preimage (hΦ_cont j).measurable
  have hBj_cyl : ∀ (j : Fin k) {y : E'}, y ∈ B_j j →
      TauCeti.normalGraphEmbedding (g j) y ∈ normalCylinder (a j) (b j) := fun j y hy ↦ by
    obtain ⟨_, z, hz_cyl, hz_eq⟩ := hS_sub j hy.1
    rwa [(e j).symm.injective hz_eq] at hz_cyl
  have hΦ_img : ∀ j : Fin k, Φ j '' B_j j = S j ∩ Hpos := fun j ↦ by
    ext x
    simp only [mem_image, B_j, mem_preimage]
    refine ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun ⟨hxS, hxH⟩ ↦ ?_⟩
    obtain ⟨hx_fr, z, hz_cyl, rfl⟩ := hS_sub j hxS
    have hfst : z.fst = g j z.snd := (hmem_fr j z hz_cyl).mp hx_fr
    have hz_eq : Φ j z.snd = (e j).symm z := by
      dsimp only [Φ]
      congr 1
      exact WithLp.ofLp_injective 2 (Prod.ext (by simpa using hfst.symm) (by simp))
    exact ⟨z.snd, by rwa [hz_eq], hz_eq⟩
  let W_j : Fin k → Set W := fun j ↦
    {w : W | w.snd ∈ B_j j ∧ 0 < w.fst ∧ w.fst < chordLength Ω (Φ j w.snd, σ)}
  have hm_Wj : ∀ j, MeasurableSet (W_j j) := fun j ↦ by
    have hm_cl : Measurable (fun w : W ↦ chordLength Ω (Φ j w.snd, σ)) :=
      (measurable_chordLength hΩ.isOpen hΩ.isBounded).comp
        (((hΦ_cont j).comp (WithLp.continuous_snd 2 ℝ E')).measurable.prodMk measurable_const)
    exact ((hm_Bj j).preimage (WithLp.continuous_snd 2 ℝ E').measurable).inter
      ((measurableSet_lt measurable_const (WithLp.continuous_fst 2 ℝ E').measurable).inter
        (measurableSet_lt (WithLp.continuous_fst 2 ℝ E').measurable hm_cl))
  let ψ_j : Fin k → W → EuclideanSpace ℝ (Fin n) := fun j w ↦
    (e j).symm (chartRayMap (g j) ((e j).linear σ) w)
  have hψ_apply : ∀ j w, ψ_j j w = Φ j w.snd + w.fst • σ := fun j w ↦ by
    dsimp only [ψ_j, Φ]
    rw [chartRayMap_eq_normalGraph_add]
    apply (e j).injective
    have hm := (e j).map_vadd ((e j).symm (TauCeti.normalGraphEmbedding (g j) w.snd)) (w.fst • σ)
    simp only [vadd_eq_add, AffineIsometryEquiv.apply_symm_apply, map_smul] at hm
    simpa [add_comm] using hm.symm
  have hψ_inj : ∀ j, InjOn (ψ_j j) (W_j j) := fun j w₁ hw₁ w₂ hw₂ heq ↦ by
    rw [hψ_apply, hψ_apply] at heq
    obtain ⟨hΦ_eq, hfst_eq⟩ := injOn_boundary_ray hΩ.isOpen hΩ.isBounded σ
      (hS_sub j hw₁.1.1).1 (hS_sub j hw₂.1.1).1 ⟨hw₁.2.1, hw₁.2.2⟩ ⟨hw₂.2.1, hw₂.2.2⟩ heq
    exact WithLp.ofLp_injective 2 (Prod.ext hfst_eq
      (TauCeti.injective_normalGraphEmbedding _ ((e j).symm.injective hΦ_eq)))
  have hchart_inj : ∀ j, InjOn (chartRayMap (g j) ((e j).linear σ)) (W_j j) :=
    fun j _ hw₁ _ hw₂ heq ↦ hψ_inj j hw₁ hw₂ (congrArg (e j).symm heq)
  have hm_img : ∀ j, MeasurableSet (ψ_j j '' W_j j) := fun j ↦ by
    rw [show ψ_j j '' W_j j = (e j).symm '' (chartRayMap (g j) ((e j).linear σ) '' W_j j) by
      rw [← image_image]]
    exact (e j).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      (measurable_image_of_fderivWithin (hm_Wj j)
        (fun w _ ↦ (hasFDerivAt_chartRayMap (hg_cd j) _ w).hasFDerivWithinAt) (hchart_inj j))
  have hdisj_img : Pairwise (Disjoint on fun j ↦ ψ_j j '' W_j j) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    rw [hψ_apply, hψ_apply] at heq
    obtain ⟨hΦ_eq, _⟩ := injOn_boundary_ray hΩ.isOpen hΩ.isBounded σ
      (hS_sub j hw₂.1.1).1 (hS_sub i hw₁.1.1).1 ⟨hw₂.2.1, hw₂.2.2⟩ ⟨hw₁.2.1, hw₁.2.2⟩ heq
    exact Set.disjoint_left.mp (hS_disj hij) hw₁.1.1 (hΦ_eq ▸ hw₂.1.1)
  have himg_sub_Ω : ∀ j, ψ_j j '' W_j j ⊆ Ω := by
    rintro j _ ⟨w, hw, rfl⟩
    rw [hψ_apply]
    exact mem_domain_of_lt_chordLength hΩ.isBounded hw.2.1 hw.2.2
  let G_σ := {w : EuclideanSpace ℝ (Fin n) |
    ∃ x ∈ frontier Ω, ∃ s : ℝ, ⟪σ, inwardUnitNormal Ω x⟫_ℝ = 0 ∧ w = x + s • σ}
  have hsdiff_sub : Ω \ G_σ ⊆ ⋃ j : Fin k, ψ_j j '' W_j j := by
    rintro z ⟨hzΩ, hzG⟩
    obtain ⟨x, hx_fr, hx_pos, t, ht, rfl⟩ :=
      exists_inward_entry_of_mem_sdiff_grazing hn hΩ hσ hzΩ hzG
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hS_union.symm ▸ hx_fr)
    obtain ⟨y, hyB, rfl⟩ : x ∈ Φ j '' B_j j := by rw [hΦ_img j]; exact ⟨hxj, hx_pos⟩
    exact mem_iUnion.mpr ⟨j, ⟨WithLp.toLp 2 (t, y), ⟨hyB, ht.1, ht.2⟩, by simp [hψ_apply]⟩⟩
  have hae_union : (⋃ j : Fin k, ψ_j j '' W_j j) =ᵐ[volume] Ω := by
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset himg_sub_Ω), measure_empty], ?_⟩
    exact measure_mono_null (fun z ⟨hzΩ, hznot⟩ ↦
      by_contra fun hzG ↦ hznot (hsdiff_sub ⟨hzΩ, hzG⟩)) (volume_grazingTube_eq_zero hn hΩ σ)
  have hlhs : ∫⁻ z in Ω, f z ∂volume = ∑ j : Fin k, ∫⁻ z in ψ_j j '' W_j j, f z ∂volume := by
    have hunion_fin : (⋃ j : Fin k, ψ_j j '' W_j j) =
        ⋃ j ∈ (Finset.univ : Finset (Fin k)), ψ_j j '' W_j j := by simp
    rw [← setLIntegral_congr hae_union, hunion_fin,
      lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj_img hij) (fun j _ ↦ hm_img j)]
  have hfinW : finrank ℝ W = n := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self, hfinE']
    omega
  have hvolW : (μHE[n] : Measure W) = volume :=
    (congrArg (fun d ↦ (μHE[d] : Measure W)) hfinW.symm).trans
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hvolRn : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume :=
    (congrArg (fun d ↦ (μHE[d] : Measure (EuclideanSpace ℝ (Fin n))))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm).trans
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hpiece : ∀ j : Fin k, ∫⁻ z in ψ_j j '' W_j j, f z ∂volume =
      ∫⁻ x in S j ∩ Hpos,
        ENNReal.ofReal ⟪σ, inwardUnitNormal Ω x⟫_ℝ *
          (∫⁻ t in Set.Ioo 0 (chordLength Ω (x, σ)), f (x + t • σ) ∂volume)
        ∂(surfaceMeasure Ω) := fun j ↦ by
    let vj := (e j).linear σ
    have hmp_symm : MeasurePreserving (e j).symm volume volume := by
      rw [← hvolW, ← hvolRn]
      exact (e j).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hstep1 : ∫⁻ z in ψ_j j '' W_j j, f z ∂volume =
        ∫⁻ w in W_j j, ENNReal.ofReal (graphJacobianWeight (g j) vj w.snd) *
          f (Φ j w.snd + w.fst • σ) ∂volume := by
      have himg_eq : ψ_j j '' W_j j = (e j).symm '' (chartRayMap (g j) vj '' W_j j) := by
        rw [← image_image]
      rw [himg_eq, ← hmp_symm.setLIntegral_comp_emb
        (e j).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding,
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hm_Wj j)
          (fun w _ ↦ (hasFDerivAt_chartRayMap (hg_cd j) vj w).hasFDerivWithinAt) (hchart_inj j)]
      refine setLIntegral_congr_fun (hm_Wj j) fun w hw ↦ ?_
      rw [← (hasFDerivAt_chartRayMap (hg_cd j) vj w).fderiv,
        det_fderiv_chartRayMap hn (hg_cd j) vj w]
      have hpos_jac : 0 ≤ graphJacobianWeight (g j) vj w.snd := by
        rw [graphJacobianWeight_eq_inner_inwardUnitNormal hn hΩ (hg_cd j) (hmem_Ω j) (hmem_fr j)
          σ (hBj_cyl j hw.1)]
        exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hw.1.2)
      rw [abs_of_nonneg hpos_jac]
      exact congrArg _ (congrArg f (hψ_apply j w))
    let G_prod : ℝ × E' → ℝ≥0∞ :=
      {p : ℝ × E' | p.2 ∈ B_j j ∧ 0 < p.1 ∧ p.1 < chordLength Ω (Φ j p.2, σ)}.indicator
        (fun p ↦ ENNReal.ofReal (graphJacobianWeight (g j) vj p.2) * f (Φ j p.2 + p.1 • σ))
    have hm_set_prod : MeasurableSet
        {p : ℝ × E' | p.2 ∈ B_j j ∧ 0 < p.1 ∧ p.1 < chordLength Ω (Φ j p.2, σ)} := by
      have hm_cl : Measurable (fun p : ℝ × E' ↦ chordLength Ω (Φ j p.2, σ)) :=
        (measurable_chordLength hΩ.isOpen hΩ.isBounded).comp
          (((hΦ_cont j).comp continuous_snd).measurable.prodMk measurable_const)
      exact ((hm_Bj j).preimage measurable_snd).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst hm_cl))
    have hm_jac : Measurable (fun y : E' ↦ ENNReal.ofReal (graphJacobianWeight (g j) vj y)) :=
      ENNReal.measurable_ofReal.comp
        (continuous_const.sub (((hg_cd j).continuous_fderiv (by simp)).clm_apply
          continuous_const)).measurable
    have hm_G : Measurable G_prod :=
      ((hm_jac.comp measurable_snd).mul
        (hf.comp (((hΦ_cont j).comp continuous_snd).add
          (continuous_fst.smul continuous_const)).measurable)).indicator hm_set_prod
    have hstep2 : ∫⁻ w in W_j j, ENNReal.ofReal (graphJacobianWeight (g j) vj w.snd) *
          f (Φ j w.snd + w.fst • σ) ∂volume =
        ∫⁻ y in B_j j, ENNReal.ofReal (graphJacobianWeight (g j) vj y) *
          (∫⁻ t in Set.Ioo 0 (chordLength Ω (Φ j y, σ)),
            f (Φ j y + t • σ) ∂volume) ∂volume := by
      rw [← lintegral_indicator (hm_Wj j),
        ← (WithLp.volume_preserving_toLp ℝ E').lintegral_comp_emb
          (WithLp.homeomorphProd 2 ℝ E').symm.isClosedEmbedding.measurableEmbedding]
      have hcomp_eq : (fun p : ℝ × E' ↦
          (W_j j).indicator (fun w ↦ ENNReal.ofReal (graphJacobianWeight (g j) vj w.snd) *
            f (Φ j w.snd + w.fst • σ)) (WithLp.toLp 2 p)) = G_prod := by
        ext ⟨t, y⟩
        by_cases hmem : y ∈ B_j j ∧ 0 < t ∧ t < chordLength Ω (Φ j y, σ) <;>
          simp [W_j, G_prod, hmem]
      rw [hcomp_eq, Measure.volume_eq_prod, lintegral_prod_symm _ hm_G.aemeasurable,
        ← lintegral_indicator (hm_Bj j)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B_j j
      · simp only [hy, indicator_of_mem]
        have hslice : (fun t : ℝ ↦ G_prod (t, y)) =
            (Set.Ioo 0 (chordLength Ω (Φ j y, σ))).indicator
              (fun t ↦ ENNReal.ofReal (graphJacobianWeight (g j) vj y) * f (Φ j y + t • σ)) := by
          ext t
          by_cases ht : 0 < t ∧ t < chordLength Ω (Φ j y, σ) <;>
            simp [G_prod, hy, Set.mem_Ioo, ht]
        have hm_ray : Measurable (fun a : ℝ ↦ f (Φ j y + a • σ)) :=
          hf.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
        rw [hslice, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hm_ray]
      · simp only [hy, not_false_eq_true, indicator_of_notMem]
        have hslice0 : ∀ t : ℝ, G_prod (t, y) = 0 := fun t ↦ by simp [G_prod, hy]
        simp [hslice0]
    have hstep3 : ∫⁻ y in B_j j, ENNReal.ofReal (graphJacobianWeight (g j) vj y) *
          (∫⁻ t in Set.Ioo 0 (chordLength Ω (Φ j y, σ)),
            f (Φ j y + t • σ) ∂volume) ∂volume =
        ∫⁻ x in S j ∩ Hpos, ENNReal.ofReal ⟪σ, inwardUnitNormal Ω x⟫_ℝ *
          (∫⁻ t in Set.Ioo 0 (chordLength Ω (x, σ)), f (x + t • σ) ∂volume)
          ∂(surfaceMeasure Ω) := by
      rw [surfaceMeasure_def, Measure.restrict_restrict ((hm_S j).inter hm_Hpos),
        inter_eq_left.mpr (fun x (hx : x ∈ S j ∩ Hpos) ↦ (hS_sub j hx.1).1), ← hΦ_img j]
      have himg_split : Φ j '' B_j j =
          (e j).symm '' (TauCeti.normalGraphEmbedding (g j) '' B_j j) := by
        rw [← image_image]
      have hmp_surf : MeasurePreserving (e j).symm μHE[n - 1] μHE[n - 1] :=
        (e j).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
      have hμE' : (μHE[n - 1] : Measure W) = μHE[finrank ℝ E'] := by rw [hfinE']
      rw [himg_split, ← hmp_surf.setLIntegral_comp_emb
        (e j).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding, hμE',
        TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
          (hm_Bj j) (fun y _ ↦ (hg_cd j).differentiable (by simp) y)]
      refine setLIntegral_congr_fun (hm_Bj j) fun y hy ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← graphJacobianWeight_eq_inner_inwardUnitNormal hn hΩ (hg_cd j) (hmem_Ω j) (hmem_fr j)
          σ (hBj_cyl j hy)]
    rw [hstep1, hstep2, hstep3]
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hpiece j,
    ← lintegral_biUnion_finset
      (fun i _ j _ hij ↦ (hS_disj hij).mono inter_subset_left inter_subset_left)
      (fun j _ ↦ (hm_S j).inter hm_Hpos)]
  have hunion_H : (⋃ j ∈ (Finset.univ : Finset (Fin k)), S j ∩ Hpos) = frontier Ω ∩ Hpos := by
    simp only [Finset.mem_univ, iUnion_true]
    rw [← iUnion_inter, hS_union]
  have hinter : (frontier Ω ∩ Hpos) ∩ frontier Ω = Hpos ∩ frontier Ω := by
    ext x
    simp [and_comm]
  rw [hunion_H, surfaceMeasure_def,
    Measure.restrict_restrict (isClosed_frontier.measurableSet.inter hm_Hpos),
    Measure.restrict_restrict hm_Hpos, hinter]

private def rayParamMap (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (p.1.1 + p.2 • p.1.2, p.1.2)

private lemma continuous_rayParamMap : Continuous (rayParamMap (n := n)) :=
  (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)).prodMk continuous_fst.snd

private lemma measurableSet_rayParamDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) :
    MeasurableSet {p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ |
      p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)} :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_chordLength hΩ_open hΩ_bdd).comp measurable_fst))

private lemma measurable_chordRayIndicator {α : Type*} [MeasurableSpace α] [Zero α]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → α} (hg : Measurable g) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
      (Set.Ioo 0 (chordLength Ω p.1)).indicator (fun t ↦ g (p.1.1 + t • p.1.2, p.1.2)) p.2) := by
  have heq : (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
      (Set.Ioo 0 (chordLength Ω p.1)).indicator (fun t ↦ g (p.1.1 + t • p.1.2, p.1.2)) p.2) =
      {p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ |
        p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}.indicator (g ∘ rayParamMap) := by
    ext ⟨u, t⟩
    by_cases ht : t ∈ Set.Ioo 0 (chordLength Ω u)
    · rw [indicator_of_mem ht, indicator_of_mem (by exact ht)]; rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (by exact ht)]
  rw [heq]
  exact (hg.comp continuous_rayParamMap.measurable).indicator
    (measurableSet_rayParamDomain hΩ_open hΩ_bdd)

/-- **Global Santaló kinematic formula (`ℝ≥0∞` Lebesgue integral)**: for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) and measurable `F : ℝⁿ × ℝⁿ → ℝ≥0∞`,
`∫⁻ z in Ω, ∫⁻ σ, F (z, σ) ∂(unitSphereMeasure n) =
  ∫⁻ u, ∫⁻ t in Ioo 0 (chordLength Ω u), F (u.1 + t • u.2, u.2) ∂(inwardBundleMeasure Ω)`. -/
theorem santalo_lintegral_of_measurable (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in Ω, ∫⁻ σ, F (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫⁻ u, (∫⁻ t in Set.Ioo 0 (chordLength Ω u), F (u.1 + t • u.2, u.2) ∂volume)
        ∂(inwardBundleMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
  have hdir : ∀ᵐ σ ∂(unitSphereMeasure n),
      ∫⁻ z in Ω, F (z, σ) ∂volume =
        ∫⁻ x in {x | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ},
          ENNReal.ofReal ⟪σ, inwardUnitNormal Ω x⟫_ℝ *
            (∫⁻ t in Set.Ioo 0 (chordLength Ω (x, σ)), F (x + t • σ, σ) ∂volume)
          ∂(surfaceMeasure Ω) := by
    filter_upwards [ae_unitSphereMeasure_norm_eq_one n] with σ hσ
    exact santalo_direction_lintegral hn hΩ hσ (hF.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_congr_ae hdir, lintegral_inwardBundleMeasure hn hΩ,
    ← lintegral_indicator (measurableSet_inwardSphereBundle hn hΩ)]
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (inwardSphereBundle Ω).indicator fun u ↦ ENNReal.ofReal ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ *
      ∫⁻ t in Set.Ioo 0 (chordLength Ω u), F (u.1 + t • u.2, u.2) ∂volume
  have hm_int : Measurable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ t in Set.Ioo 0 (chordLength Ω u), F (u.1 + t • u.2, u.2) ∂volume) := by
    rw [show (fun u ↦ ∫⁻ t in Set.Ioo 0 (chordLength Ω u), F (u.1 + t • u.2, u.2) ∂volume) =
        fun u ↦ ∫⁻ t, (Set.Ioo 0 (chordLength Ω u)).indicator
          (fun t ↦ F (u.1 + t • u.2, u.2)) t ∂volume from
      funext fun _ ↦ (lintegral_indicator measurableSet_Ioo _).symm]
    exact (measurable_chordRayIndicator hΩ.isOpen hΩ.isBounded hF).lintegral_prod_right'
  have hm_G : Measurable G :=
    ((ENNReal.measurable_ofReal.comp (measurable_inner_inwardUnitNormal hn hΩ)).mul
      hm_int).indicator (measurableSet_inwardSphereBundle hn hΩ)
  change (∫⁻ σ, _ ∂(unitSphereMeasure n)) =
    ∫⁻ u, G u ∂((surfaceMeasure Ω).prod (unitSphereMeasure n))
  rw [lintegral_prod_symm _ hm_G.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_unitSphereMeasure_mem_sphere n] with σ hσ_sph
  have hm_Hσ : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ} :=
    measurableSet_lt measurable_const
      ((continuous_const.inner continuous_id).measurable.comp (measurable_inwardUnitNormal hn hΩ))
  rw [← lintegral_indicator hm_Hσ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx_fr
  by_cases hpos : 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ
  · have hu : (x, σ) ∈ inwardSphereBundle Ω := mem_inwardSphereBundle_iff.mpr ⟨hx_fr, hσ_sph, hpos⟩
    dsimp only [G]
    rw [indicator_of_mem (by exact hpos), indicator_of_mem hu]
  · have hu : (x, σ) ∉ inwardSphereBundle Ω := fun hm ↦ hpos (mem_inwardSphereBundle_iff.mp hm).2.2
    dsimp only [G]
    rw [indicator_of_notMem (by exact hpos), indicator_of_notMem hu]

/-- **Measure-pushforward form of Santaló's formula**: pushing forward
`((inwardBundleMeasure Ω).prod volume).restrict {p | p.2 ∈ Ioo 0 (chordLength Ω p.1)}` along
`((x, σ), t) ↦ (x + t • σ, σ)` yields `(volume.restrict Ω).prod (unitSphereMeasure n)`. -/
theorem map_rayParamMap_inwardBundleMeasure (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    Measure.map (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        (p.1.1 + p.2 • p.1.2, p.1.2))
      (((inwardBundleMeasure Ω).prod volume).restrict
        {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := by
  have : IsFiniteMeasure (inwardBundleMeasure Ω) := isFiniteMeasure_inwardBundleMeasure hn hΩ
  have hm_dom := measurableSet_rayParamDomain hΩ.isOpen hΩ.isBounded
  refine Measure.ext fun S hS ↦ ?_
  let indS : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := S.indicator 1
  have hm_indS : Measurable indS := measurable_const.indicator hS
  have hlhs : Measure.map rayParamMap (((inwardBundleMeasure Ω).prod volume).restrict
        {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}) S =
      ∫⁻ u, (∫⁻ t in Set.Ioo 0 (chordLength Ω u), indS (u.1 + t • u.2, u.2) ∂volume)
        ∂(inwardBundleMeasure Ω) := by
    rw [Measure.map_apply continuous_rayParamMap.measurable hS,
      Measure.restrict_apply (hS.preimage continuous_rayParamMap.measurable),
      ← lintegral_indicator_one ((hS.preimage continuous_rayParamMap.measurable).inter hm_dom)]
    let F_ray : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ≥0∞ :=
      fun p ↦ (Set.Ioo 0 (chordLength Ω p.1)).indicator
        (fun t ↦ indS (p.1.1 + t • p.1.2, p.1.2)) p.2
    have hind_eq : ((rayParamMap ⁻¹' S ∩ {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}).indicator
        (1 : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) → ℝ≥0∞)) = F_ray := by
      ext ⟨u, t⟩
      by_cases ht : t ∈ Set.Ioo 0 (chordLength Ω u)
      · by_cases hmem : rayParamMap (u, t) ∈ S
        · have hboth : (u, t) ∈ rayParamMap ⁻¹' S ∩ {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)} :=
            ⟨hmem, ht⟩
          rw [indicator_of_mem hboth]
          dsimp only [F_ray, indS]
          dsimp only [rayParamMap] at hmem
          rw [indicator_of_mem ht, indicator_of_mem hmem]
          rfl
        · have hnot : (u, t) ∉ rayParamMap ⁻¹' S ∩ {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)} :=
            fun h ↦ hmem h.1
          rw [indicator_of_notMem hnot]
          dsimp only [F_ray, indS]
          dsimp only [rayParamMap] at hmem
          rw [indicator_of_mem ht, indicator_of_notMem hmem]
      · have hnot : (u, t) ∉ rayParamMap ⁻¹' S ∩ {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)} :=
          fun h ↦ ht h.2
        rw [indicator_of_notMem hnot]
        dsimp only [F_ray]
        rw [indicator_of_notMem ht]
    rw [hind_eq, lintegral_prod F_ray
      (measurable_chordRayIndicator hΩ.isOpen hΩ.isBounded hm_indS).aemeasurable]
    exact lintegral_congr fun u ↦ by
      dsimp only [F_ray]
      exact lintegral_indicator measurableSet_Ioo _
  have hrhs : ((volume.restrict Ω).prod (unitSphereMeasure n)) S =
      ∫⁻ z in Ω, ∫⁻ σ, indS (z, σ) ∂(unitSphereMeasure n) ∂volume := by
    rw [← lintegral_indicator_one hS]
    exact lintegral_prod indS hm_indS.aemeasurable
  change Measure.map rayParamMap _ S = _
  rw [hlhs, hrhs]
  exact (santalo_lintegral_of_measurable hn hΩ hm_indS).symm

/-- **Santaló integrability transfer**: for any Banach-space-valued `g : ℝⁿ × ℝⁿ → F` on a smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), `g` is integrable on
`(volume.restrict Ω).prod (unitSphereMeasure n)` if and only if its ray indicator is jointly
integrable on `(inwardBundleMeasure Ω).prod volume`. -/
theorem santalo_integrable_iff {F : Type*} [NormedAddCommGroup F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g ((volume.restrict Ω).prod (unitSphereMeasure n))) :
    Integrable g ((volume.restrict Ω).prod (unitSphereMeasure n)) ↔
      Integrable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        (Set.Ioo 0 (chordLength Ω p.1)).indicator (fun t ↦ g (p.1.1 + t • p.1.2, p.1.2)) p.2)
        ((inwardBundleMeasure Ω).prod volume) := by
  have hm_dom := measurableSet_rayParamDomain hΩ.isOpen hΩ.isBounded
  have hmap : Measure.map rayParamMap (((inwardBundleMeasure Ω).prod volume).restrict
      {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := map_rayParamMap_inwardBundleMeasure hn hΩ
  rw [← hmap] at hg ⊢
  rw [integrable_map_measure hg continuous_rayParamMap.aemeasurable]
  change IntegrableOn (g ∘ rayParamMap) _ _ ↔ _
  rw [← integrable_indicator_iff hm_dom]
  refine integrable_congr (Eventually.of_forall fun ⟨u, t⟩ ↦ ?_)
  dsimp only [Function.comp_def, rayParamMap]
  by_cases ht : t ∈ Set.Ioo 0 (chordLength Ω u)
  · rw [indicator_of_mem (by exact ht), indicator_of_mem ht]
  · rw [indicator_of_notMem (by exact ht), indicator_of_notMem ht]

/-- **Global Santaló kinematic formula (Bochner integral)**: for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`) and normed-space-valued `g : ℝⁿ × ℝⁿ → F` integrable on
`(volume.restrict Ω).prod (unitSphereMeasure n)`, the volume–sphere integral of `g` equals its
iterated chord integral against `inwardBundleMeasure Ω`. -/
theorem santalo_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hg : Integrable g ((volume.restrict Ω).prod (unitSphereMeasure n))) :
    ∫ z in Ω, ∫ σ, g (z, σ) ∂(unitSphereMeasure n) ∂volume =
      ∫ u, (∫ t in Set.Ioo 0 (chordLength Ω u), g (u.1 + t • u.2, u.2) ∂volume)
        ∂(inwardBundleMeasure Ω) := by
  have : IsFiniteMeasure (inwardBundleMeasure Ω) := isFiniteMeasure_inwardBundleMeasure hn hΩ
  have hm_dom := measurableSet_rayParamDomain hΩ.isOpen hΩ.isBounded
  have hmap : Measure.map rayParamMap (((inwardBundleMeasure Ω).prod volume).restrict
      {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}) =
      (volume.restrict Ω).prod (unitSphereMeasure n) := map_rayParamMap_inwardBundleMeasure hn hΩ
  have hh_int := (santalo_integrable_iff hn hΩ hg.aestronglyMeasurable).mp hg
  have hasm_map : AEStronglyMeasurable g
      (Measure.map rayParamMap (((inwardBundleMeasure Ω).prod volume).restrict
        {p | p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)})) := by rw [hmap]; exact hg.aestronglyMeasurable
  rw [← integral_prod _ hg, ← hmap, integral_map continuous_rayParamMap.aemeasurable hasm_map,
    ← integral_indicator hm_dom]
  have hind_eq : ({p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ |
      p.2 ∈ Set.Ioo 0 (chordLength Ω p.1)}.indicator (fun p ↦ g (rayParamMap p))) =
      fun p ↦ (Set.Ioo 0 (chordLength Ω p.1)).indicator
        (fun t ↦ g (p.1.1 + t • p.1.2, p.1.2)) p.2 := by
    ext ⟨u, t⟩
    by_cases ht : t ∈ Set.Ioo 0 (chordLength Ω u)
    · rw [indicator_of_mem (by exact ht), indicator_of_mem ht]; rfl
    · rw [indicator_of_notMem (by exact ht), indicator_of_notMem ht]
  rw [hind_eq, integral_prod _ hh_int]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only
    exact integral_indicator measurableSet_Ioo)

/-- **Crofton–Santaló chord-length volume identity**: for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`),
`∫ u, chordLength Ω u ∂(inwardBundleMeasure Ω) = |S^{n-1}| * volume.real Ω`. -/
theorem santalo_volume_eq_integral_chordLength (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∫ u, chordLength Ω u ∂(inwardBundleMeasure Ω) =
      (unitSphereMeasure n).real Set.univ * volume.real Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  have h1 := santalo_integral hn hΩ (integrable_const (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  have hlhs : (volume.restrict Ω).real Set.univ * (unitSphereMeasure n).real Set.univ =
      (unitSphereMeasure n).real Set.univ * volume.real Ω := by
    rw [mul_comm]
    simp [Measure.real]
  have hrhs : ∫ u, (volume.restrict (Set.Ioo (0 : ℝ) (chordLength Ω u))).real Set.univ
        ∂(inwardBundleMeasure Ω) =
      ∫ u, chordLength Ω u ∂(inwardBundleMeasure Ω) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Measure.real]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (chordLength_nonneg Ω u)]
  linarith [h1, hlhs, hrhs]

/-- In dimension `3`, `∫ u, chordLength Ω u ∂(inwardBundleMeasure Ω) = 4 π * volume.real Ω`. -/
theorem santalo_volume_eq_integral_chordLength_three
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∫ u, chordLength Ω u ∂(inwardBundleMeasure Ω) = 4 * Real.pi * volume.real Ω := by
  rw [santalo_volume_eq_integral_chordLength (by decide) hΩ, unitSphereMeasure_real_three_univ]

end SantaloFormula

end TauCeti.PDE
