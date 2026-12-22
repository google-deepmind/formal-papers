/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.FractionalSpace
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Uniform Measure Density and Dyadic Averages on Bounded Lipschitz Domains

Geometric and measure-theoretic estimates on bounded Lipschitz domains
$\Omega \subseteq \mathbb{R}^{n+1}$ supporting fractional Musielak--Sobolev embeddings under
standard Lean axioms:

1. **Uniform Ahlfors lower measure density**:
   `PaperLib.MeasureTheory.exists_ball_measure_density_of_isLipschitzDomain_of_isBounded` proves
   that every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^{n+1}$ satisfies a uniform ball
   density bound $c \, \mathcal{L}^{n+1}(B(x, r)) \le \mathcal{L}^{n+1}(B(x, r) \cap \Omega)$ for
   all $x \in \Omega$ and $0 < r \le R_0$ with $\mathcal{L}^{n+1}(B(0, R_0)) \le 1$.
2. **Almost-everywhere Lebesgue differentiation on ball intersections
**:
   `PaperLib.MeasureTheory.ae_tendsto_setAverage_ball_inter_of_measure_density` proves a.e.\
   convergence of dyadic averages $\fint_{B(x, 2^{-k} R_0) \cap \Omega} u \, dy \to u(x)$.
3. **Dyadic telescoping and fractional oscillation bounds
**:
   `PaperLib.MeasureTheory.abs_le_of_tendsto_dyadic_averages` and
   `PaperLib.MeasureTheory.abs_setAverage_sub_setAverage_le_lintegral_fracDiffQuot`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

namespace PaperLib.MeasureTheory

open Filter Function _root_.MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

/-! ### 1. Uniform Ahlfors lower measure density on bounded Lipschitz domains -/

private lemma exists_radius_volume_ball_le_one (n : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) ≤ 1 := by
  let V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hV_lt : V < ∞ := measure_ball_lt_top
  let r₀ : ℝ := (V.toReal + 1)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.2 (by positivity)
  have hr₀_le_one : r₀ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    linarith [ENNReal.toReal_nonneg (a := V)]
  refine ⟨r₀, hr₀_pos, ?_⟩
  rw [Measure.addHaar_ball_of_pos volume _ hr₀_pos, finrank_euclideanSpace_fin]
  have hpow_le : r₀ ^ (n + 1) ≤ r₀ := pow_le_of_le_one hr₀_pos.le hr₀_le_one (Nat.succ_ne_zero n)
  calc
    ENNReal.ofReal (r₀ ^ (n + 1)) * V
        ≤ ENNReal.ofReal r₀ * ENNReal.ofReal V.toReal := by
          rw [ENNReal.ofReal_toReal hV_lt.ne]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow_le) V
    _ = ENNReal.ofReal (r₀ * V.toReal) :=
          (ENNReal.ofReal_mul hr₀_pos.le).symm
    _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hden : 0 < V.toReal + 1 := by positivity
          rw [inv_mul_le_iff₀ hden]
          linarith
    _ = 1 := ENNReal.ofReal_one

private lemma norm_fst_le_withLp {E : Type*} [NormedAddCommGroup E] (z : WithLp 2 (ℝ × E)) :
    |z.fst| ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg ‖z.snd‖]

private lemma norm_snd_le_withLp {E : Type*} [NormedAddCommGroup E] (z : WithLp 2 (ℝ × E)) :
    ‖z.snd‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg ‖z.fst‖]

private lemma ball_subset_ball_inter_of_isLipschitzChart
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} {h r_c : ℝ}
    (hc : Set.IsLipschitzChart Ω e γ K h r_c) (hep : e p = 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxΩ : x ∈ Ω)
    (hxp : x ∈ Metric.ball p (min h r_c / 4))
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ min h r_c / 4) :
    ∃ z : EuclideanSpace ℝ (Fin (n + 1)),
      Metric.ball z (r / (4 * ((K : ℝ) + 1))) ⊆ Metric.ball x r ∩ Ω := by
  let δ : ℝ := min h r_c / 4
  have hδ_pos : 0 < δ := by
    have : 0 < min h r_c := lt_min hc.height_pos hc.radius_pos
    positivity
  let ρ : ℝ := r / (4 * ((K : ℝ) + 1))
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hρ_pos : 0 < ρ := div_pos hr_pos (by positivity)
  have hK1_mul_ρ : ((K : ℝ) + 1) * ρ = r / 4 := by
    dsimp only [ρ]
    field_simp [hK1_pos.ne']
  have hρ_le : ρ ≤ r / 4 := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [K.coe_nonneg]
    calc
      ρ = 1 * ρ := (one_mul ρ).symm
      _ ≤ ((K : ℝ) + 1) * ρ := mul_le_mul_of_nonneg_right h1 hρ_pos.le
      _ = r / 4 := hK1_mul_ρ
  have hex_norm : ‖e x‖ < δ := by
    rw [Metric.mem_ball] at hxp
    simpa [dist_eq_norm, hep] using (e.isometry.dist_eq x p).trans_lt hxp
  have hex_cyl : e x ∈ TauCeti.normalCylinder h r_c := by
    rw [TauCeti.mem_normalCylinder]
    have hδ_lt : δ < min h r_c := by
      dsimp only [δ]
      linarith [lt_min hc.height_pos hc.radius_pos]
    have h1 : |(e x).fst| < h := (norm_fst_le_withLp (e x)).trans_lt
      (hex_norm.trans (hδ_lt.trans_le (min_le_left h r_c)))
    have h2 : ‖(e x).snd‖ < r_c := (norm_snd_le_withLp (e x)).trans_lt
      (hex_norm.trans (hδ_lt.trans_le (min_le_right h r_c)))
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2, h2⟩
  have hx_graph : γ (e x).snd < (e x).fst := (hc.mem_iff hex_cyl).1 hxΩ
  let z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 ((e x).fst + r / 2, (e x).snd)
  refine ⟨e.symm z₀, fun y hy ↦ ?_⟩
  have hy_ball : e y ∈ Metric.ball z₀ ρ := by
    rw [Metric.mem_ball] at hy ⊢
    simpa [e.apply_symm_apply] using (e.isometry.dist_eq y (e.symm z₀)).trans_lt hy
  have hw_sub : ‖e y - z₀‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hz₀_sub : ‖z₀ - e x‖ = r / 2 := by
    have hdiff : z₀ - e x = WithLp.toLp 2 (r / 2, (0 : EuclideanSpace ℝ (Fin n))) := by
      apply WithLp.ofLp_injective
      ext <;> simp [z₀]
    rw [hdiff, WithLp.prod_norm_eq_of_L2]
    change √(‖r / 2‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) = r / 2
    rw [Real.norm_eq_abs, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (abs_nonneg _), abs_of_pos (half_pos hr_pos)]
  have hey_dist : ‖e y - e x‖ < r := by
    calc
      ‖e y - e x‖ = ‖(e y - z₀) + (z₀ - e x)‖ := by abel_nf
      _ ≤ ‖e y - z₀‖ + ‖z₀ - e x‖ := norm_add_le _ _
      _ < ρ + r / 2 := by rw [hz₀_sub]; linarith
      _ ≤ r / 4 + r / 2 := by linarith
      _ < r := by linarith
  have hy_in_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, ← e.isometry.dist_eq y x, dist_eq_norm]
    exact hey_dist
  have hr_le_δ : r ≤ δ := hr_le
  have hey_norm : ‖e y‖ < min h r_c := by
    calc
      ‖e y‖ = ‖(e y - e x) + e x‖ := by abel_nf
      _ ≤ ‖e y - e x‖ + ‖e x‖ := norm_add_le _ _
      _ < r + δ := add_lt_add hey_dist hex_norm
      _ ≤ δ + δ := by linarith
      _ < min h r_c := by dsimp only [δ]; linarith [lt_min hc.height_pos hc.radius_pos]
  have hey_cyl : e y ∈ TauCeti.normalCylinder h r_c := by
    rw [TauCeti.mem_normalCylinder]
    have h1 : |(e y).fst| < h :=
      (norm_fst_le_withLp (e y)).trans_lt (hey_norm.trans_le (min_le_left h r_c))
    have h2 : ‖(e y).snd‖ < r_c :=
      (norm_snd_le_withLp (e y)).trans_lt (hey_norm.trans_le (min_le_right h r_c))
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2, h2⟩
  have hfst_diff : |(e y).fst - z₀.fst| < ρ := by
    simpa [WithLp.ofLp_sub] using (norm_fst_le_withLp (e y - z₀)).trans_lt hw_sub
  have hsnd_diff : ‖(e y).snd - (e x).snd‖ < ρ := by
    simpa [z₀, WithLp.ofLp_sub] using (norm_snd_le_withLp (e y - z₀)).trans_lt hw_sub
  have hγ_le : γ (e y).snd - γ (e x).snd ≤ (K : ℝ) * ρ := by
    have hlip := hc.lipschitzWith.dist_le_mul (e y).snd (e x).snd
    rw [Real.dist_eq, dist_eq_norm] at hlip
    calc
      γ (e y).snd - γ (e x).snd ≤ |γ (e y).snd - γ (e x).snd| := le_abs_self _
      _ ≤ (K : ℝ) * ‖(e y).snd - (e x).snd‖ := hlip
      _ ≤ (K : ℝ) * ρ := mul_le_mul_of_nonneg_left hsnd_diff.le K.coe_nonneg
  have hy_graph : γ (e y).snd < (e y).fst := by
    have hfst_gt : (e x).fst + r / 2 - ρ < (e y).fst := by
      have h1 := (abs_lt.1 hfst_diff).1
      have hz₀_fst : z₀.fst = (e x).fst + r / 2 := rfl
      linarith
    linarith [hK1_mul_ρ]
  exact ⟨hy_in_ball, (hc.mem_iff hey_cyl).2 hy_graph⟩

/-- Every bounded Lipschitz domain `Ω ⊆ ℝ^{n+1}` satisfies a uniform Ahlfors lower ball density
estimate up to a positive scale `R₀` with `volume (ball 0 R₀) ≤ 1`. -/
theorem exists_ball_measure_density_of_isLipschitzDomain_of_isBounded
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) :
    ∃ R₀ c : ℝ, 0 < R₀ ∧ 0 < c ∧ c ≤ 1 ∧
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ≤ 1 ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ R₀ →
        ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω) := by
  obtain ⟨r_unit, hr_unit_pos, hr_unit_vol⟩ := exists_radius_volume_ball_le_one n
  have hfr_comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  have hchart : ∀ p : frontier Ω,
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
        (γ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0) (h r_c : ℝ),
        Set.IsLipschitzChart Ω e γ K h r_c ∧ e p.val = 0 := by
    intro p
    obtain ⟨e, γ, K, h, r_c, hc, hmem⟩ :=
      (Set.isLipschitzDomain_iff_exists_mem_normalCylinder.1 hΩ_lip) p.val p.property
    obtain ⟨e', γ', h', r_c', hc', he'⟩ := hc.exists_isLipschitzChart_eq_zero hmem
    exact ⟨e', γ', K, h', r_c', hc', he'⟩
  choose e γ K h r_c hc hep using hchart
  let δ : frontier Ω → ℝ := fun p ↦ min (h p) (r_c p) / 4
  have hδ_pos : ∀ p : frontier Ω, 0 < δ p := fun p ↦ by
    have : 0 < min (h p) (r_c p) := lt_min (hc p).height_pos (hc p).radius_pos
    positivity
  obtain ⟨F, hF⟩ := hfr_comp.elim_finite_subcover
    (fun p : frontier Ω ↦ Metric.ball p.val (δ p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := ⋃ p ∈ F, Metric.ball p.val (δ p)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let Kset : Set (EuclideanSpace ℝ (Fin (n + 1))) := closure Ω \ U
  have hKset_comp : IsCompact Kset := hΩ_bdd.isCompact_closure.diff hU_open
  have hKset_sub : Kset ⊆ Ω := by
    intro x ⟨hxcl, hxU⟩
    have hx_nfr : x ∉ frontier Ω := fun hfr ↦ hxU (hF hfr)
    have hx_int : x ∈ interior Ω := by
      rw [frontier] at hx_nfr
      by_contra hni
      exact hx_nfr ⟨hxcl, hni⟩
    exact interior_subset hx_int
  obtain ⟨δ_int, hδ_int_pos, hδ_int_sub⟩ :=
    hKset_comp.exists_thickening_subset_open hΩ_lip.isOpen hKset_sub
  let Kmax : ℝ≥0 := F.sup K
  let c : ℝ := (1 / (4 * ((Kmax : ℝ) + 1))) ^ (n + 1)
  have hKmax1_pos : (0 : ℝ) < (Kmax : ℝ) + 1 := by positivity
  have hc_pos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith [Kmax.coe_nonneg]
  have hδ_bdry : ∃ δ_bdry : ℝ, 0 < δ_bdry ∧ ∀ p ∈ F, δ_bdry ≤ δ p := by
    by_cases hne : F.Nonempty
    · exact ⟨F.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun p _ ↦ hδ_pos p,
        fun p hp ↦ Finset.inf'_le δ hp⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨δ_bdry, hδ_bdry_pos, hδ_bdry_le⟩ := hδ_bdry
  let R₀ : ℝ := min r_unit (min δ_int δ_bdry)
  have hR₀_pos : 0 < R₀ := lt_min hr_unit_pos (lt_min hδ_int_pos hδ_bdry_pos)
  have hR₀_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ≤ 1 :=
    (measure_mono (Metric.ball_subset_ball (min_le_left _ _))).trans hr_unit_vol
  refine ⟨R₀, c, hR₀_pos, hc_pos, hc_le_one, hR₀_vol, fun x hxΩ r hr_pos hr_le ↦ ?_⟩
  by_cases hxU : x ∈ U
  · obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.1 hxU
    have hr_le_δ : r ≤ δ p :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hδ_bdry_le p hpF)))
    obtain ⟨z, hz_sub⟩ :=
      ball_subset_ball_inter_of_isLipschitzChart (hc p) (hep p) hxΩ hxp hr_pos hr_le_δ
    have hK_le : (K p : ℝ) ≤ (Kmax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := K) hpF
    have hρ_le : r / (4 * ((Kmax : ℝ) + 1)) ≤ r / (4 * ((K p : ℝ) + 1)) := by
      refine div_le_div_of_nonneg_left hr_pos.le (by positivity) ?_
      linarith
    have hball_sub : Metric.ball z (r / (4 * ((Kmax : ℝ) + 1))) ⊆ Metric.ball x r ∩ Ω :=
      (Metric.ball_subset_ball hρ_le).trans hz_sub
    have hρ_pos : 0 < r / (4 * ((Kmax : ℝ) + 1)) := div_pos hr_pos (by positivity)
    have hvol_eq : volume (Metric.ball z (r / (4 * ((Kmax : ℝ) + 1)))) =
        ENNReal.ofReal c * volume (Metric.ball x r) := by
      rw [Measure.addHaar_ball_of_pos volume z hρ_pos, Measure.addHaar_ball_of_pos volume x hr_pos,
        finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
      congr 2
      dsimp only [c]
      rw [← mul_pow]
      congr 1
      ring
    rw [← hvol_eq]
    exact measure_mono hball_sub
  · have hxK : x ∈ Kset := ⟨subset_closure hxΩ, hxU⟩
    have hball_sub : Metric.ball x r ⊆ Metric.ball x r ∩ Ω := by
      intro y hy
      refine ⟨hy, hδ_int_sub ?_⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨x, hxK, ?_⟩
      have hr_le_int : r ≤ δ_int := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (Metric.mem_ball.1 hy).trans_le hr_le_int
    calc
      ENNReal.ofReal c * volume (Metric.ball x r)
          ≤ 1 * volume (Metric.ball x r) := by
            refine mul_le_mul_left ?_ _
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc_le_one
      _ = volume (Metric.ball x r) := one_mul _
      _ ≤ volume (Metric.ball x r ∩ Ω) := measure_mono hball_sub

/-! ### 2. Almost-everywhere Lebesgue differentiation on ball intersections -/

/-- Almost-everywhere convergence of ball-intersection averages `⨍_{B(x, 2^{-k} R₀) ∩ Ω} u`
to `u x` under a uniform lower ball density condition on a measurable set `Ω`. -/
theorem ae_tendsto_setAverage_ball_inter_of_measure_density
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    {R₀ c : ℝ} (hR₀ : 0 < R₀) (hc : 0 < c)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      ENNReal.ofReal c * volume (Metric.ball x r) ≤ volume (Metric.ball x r ∩ Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun k : ℕ ↦ ⨍ y in Metric.ball x ((2 : ℝ)⁻¹ ^ k * R₀) ∩ Ω, u y ∂volume)
        atTop (𝓝 (u x)) := by
  by_cases hd : d = 0
  · subst hd
    filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
    have hconst : ∀ k : ℕ,
        (⨍ y in Metric.ball x ((2 : ℝ)⁻¹ ^ k * R₀) ∩ Ω, u y ∂volume) = u x := by
      intro k
      have hrk_pos : 0 < (2 : ℝ)⁻¹ ^ k * R₀ := by positivity
      have hball_univ : Metric.ball x ((2 : ℝ)⁻¹ ^ k * R₀) = Set.univ := by
        ext y
        simp only [Metric.mem_ball, Set.mem_univ, iff_true, Subsingleton.elim y x, dist_self]
        exact hrk_pos
      have hΩ_univ : Ω = Set.univ := by
        ext y
        simp only [Set.mem_univ, Subsingleton.elim y x, hxΩ]
      have hE_univ : Metric.ball x ((2 : ℝ)⁻¹ ^ k * R₀) ∩ Ω = Set.univ := by
        rw [hball_univ, hΩ_univ, Set.univ_inter]
      have hfun : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 0))), u y = u x :=
        fun y _ ↦ congrArg u (Subsingleton.elim y x)
      have hvol_pos : (0 : ℝ≥0∞) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
        rw [← hball_univ]
        exact Metric.measure_ball_pos volume x hrk_pos
      have hvol_lt : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) < ∞ := by
        rw [← hball_univ]
        exact measure_ball_lt_top
      rw [hE_univ, setAverage_congr_fun MeasurableSet.univ (Eventually.of_forall hfun)]
      exact setAverage_const hvol_pos.ne' hvol_lt.ne (u x)
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, fun h ↦ ?_⟩⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h
      simp at h0
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator u
    have hu₀ : Integrable u₀ volume := (integrable_indicator_iff hΩ_meas).2 hu
    have hdiff_vol :=
      IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hu₀.locallyIntegrable
    have hdiff_res : ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, ‖u₀ y - u₀ x‖ ∂volume)
          (𝓝[>] 0) (𝓝 0) :=
      ae_restrict_of_ae hdiff_vol
    filter_upwards [ae_restrict_mem hΩ_meas, hdiff_res] with x hxΩ hdiff
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k * R₀
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp only [r]; positivity
    have hr_le : ∀ k : ℕ, r k ≤ R₀ := fun k ↦ by
      dsimp only [r]
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hr_tend : Tendsto r atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hr_pos⟩
      have hgeo : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [r] using hgeo.mul_const R₀
    have havg_zero : Tendsto (fun k : ℕ ↦
        ⨍ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume) atTop (𝓝 0) :=
      hdiff.comp hr_tend
    have hbound : ∀ k : ℕ,
        |⨍ y in Metric.ball x (r k) ∩ Ω, u y ∂volume - u x| ≤
          c⁻¹ * ⨍ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume := by
      intro k
      let E : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x (r k) ∩ Ω
      have hB_pos : 0 < volume (Metric.ball x (r k)) := Metric.measure_ball_pos volume x (hr_pos k)
      have hB_lt : volume (Metric.ball x (r k)) < ∞ := measure_ball_lt_top
      have hCB_eq : volume (Metric.closedBall x (r k)) = volume (Metric.ball x (r k)) :=
        Measure.addHaar_closedBall_eq_addHaar_ball volume x (r k)
      have hE_dens : ENNReal.ofReal c * volume (Metric.ball x (r k)) ≤ volume E :=
        hdens x hxΩ (r k) (hr_pos k) (hr_le k)
      have hE_pos : 0 < volume E :=
        (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hB_pos.ne').trans_le hE_dens
      have hE_lt : volume E < ∞ := (measure_mono inter_subset_left).trans_lt hB_lt
      have hE_real_pos : 0 < volume.real E := ENNReal.toReal_pos hE_pos.ne' hE_lt.ne
      have hB_real_pos : 0 < volume.real (Metric.ball x (r k)) :=
        ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
      have hreal_dens : c * volume.real (Metric.closedBall x (r k)) ≤ volume.real E := by
        rw [Measure.real, hCB_eq]
        have hle := ENNReal.toReal_mono hE_lt.ne hE_dens
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hle
        exact hle
      have huE : IntegrableOn u E volume := IntegrableOn.mono_set hu inter_subset_right
      have hsub_eq : (⨍ y in E, u y ∂volume) - u x =
          (volume.real E)⁻¹ * ∫ y in E, (u y - u x) ∂volume := by
        rw [setAverage_eq, smul_eq_mul,
          integral_sub huE (integrableOn_const (C := u x) (hs := hE_lt.ne)),
          setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hE_real_pos.ne']
      have habs_le : |⨍ y in E, u y ∂volume - u x| ≤
          (volume.real E)⁻¹ * ∫ y in E, |u y - u x| ∂volume := by
        rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.2 hE_real_pos)]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.2 hE_real_pos).le
      have hint_eq : ∫ y in E, |u y - u x| ∂volume =
          ∫ y in E, ‖u₀ y - u₀ x‖ ∂volume := by
        refine setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.inter hΩ_meas) ?_
        intro y hy
        simp only [u₀, Set.indicator_of_mem hy.2, Set.indicator_of_mem hxΩ, Real.norm_eq_abs]
      have hint_le : ∫ y in E, ‖u₀ y - u₀ x‖ ∂volume ≤
          ∫ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume := by
        have hsub : E ⊆ Metric.closedBall x (r k) :=
          inter_subset_left.trans Metric.ball_subset_closedBall
        have hint_cb : IntegrableOn (fun y ↦ ‖u₀ y - u₀ x‖) (Metric.closedBall x (r k)) volume :=
          ((hu₀.integrableOn).sub
            (integrableOn_const (C := u₀ x) (hs := by rw [hCB_eq]; exact hB_lt.ne))).norm
        exact setIntegral_mono_set hint_cb
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hsub)
      have hinv_le : (volume.real E)⁻¹ ≤ c⁻¹ * (volume.real (Metric.closedBall x (r k)))⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos hc (by rwa [Measure.real, hCB_eq])) hreal_dens
      have hcb_nn : 0 ≤ ∫ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume :=
        integral_nonneg fun _ ↦ norm_nonneg _
      calc
        |⨍ y in E, u y ∂volume - u x|
            ≤ (volume.real E)⁻¹ * ∫ y in E, |u y - u x| ∂volume := habs_le
        _ = (volume.real E)⁻¹ * ∫ y in E, ‖u₀ y - u₀ x‖ ∂volume := by rw [hint_eq]
        _ ≤ (volume.real E)⁻¹ * ∫ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume :=
              mul_le_mul_of_nonneg_left hint_le (inv_pos.2 hE_real_pos).le
        _ ≤ (c⁻¹ * (volume.real (Metric.closedBall x (r k)))⁻¹) *
              ∫ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume :=
              mul_le_mul_of_nonneg_right hinv_le hcb_nn
        _ = c⁻¹ * ⨍ y in Metric.closedBall x (r k), ‖u₀ y - u₀ x‖ ∂volume := by
              rw [setAverage_eq, smul_eq_mul, mul_assoc]
    have hnorm_tend : Tendsto (fun k : ℕ ↦
        |⨍ y in Metric.ball x (r k) ∩ Ω, u y ∂volume - u x|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hbound (by simpa using havg_zero.const_mul c⁻¹)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hnorm_tend

/-! ### 3. Dyadic telescoping bound -/

/-- If a real sequence `a` converges to `L` and its initial value plus telescoping variations are
uniformly bounded by `B`, then `|L| ≤ B`. -/
theorem abs_le_of_tendsto_dyadic_averages
    {a : ℕ → ℝ} {L B : ℝ} (htend : Tendsto a atTop (𝓝 L))
    (hsum : ∀ N : ℕ, |a 0| + ∑ k ∈ Finset.range N, |a (k + 1) - a k| ≤ B) :
    |L| ≤ B := by
  have hbound : ∀ N : ℕ, |a N| ≤ B := by
    intro N
    have htele : |a N| ≤ |a 0| + ∑ k ∈ Finset.range N, |a (k + 1) - a k| := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have htri : |a (n + 1)| ≤ |a n| + |a (n + 1) - a n| := by
          simpa [add_sub_cancel] using abs_add_le (a n) (a (n + 1) - a n)
        linarith
    exact htele.trans (hsum N)
  exact le_of_tendsto htend.abs (Eventually.of_forall hbound)

/-! ### 4. Oscillation of consecutive dyadic averages via fractional difference quotients -/

/-- `ℝ≥0∞` control of the oscillation `|⨍_{B(x, r/2) ∩ Ω} u - ⨍_{B(x, r) ∩ Ω} u|` by the double
Lebesgue integral of `|fracDiffQuot s u|` over `(B(x, r) ∩ Ω)²`. -/
theorem abs_setAverage_sub_setAverage_le_lintegral_fracDiffQuot
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IntegrableOn u (Metric.ball x r ∩ Ω) volume)
    (hE1 : 0 < volume (Metric.ball x (r / 2) ∩ Ω))
    (hE2_fin : volume (Metric.ball x r ∩ Ω) < ∞) :
    ENNReal.ofReal |⨍ y in Metric.ball x (r / 2) ∩ Ω, u y ∂volume -
        ⨍ z in Metric.ball x r ∩ Ω, u z ∂volume| ≤
      ENNReal.ofReal ((2 * r) ^ s) *
        (volume (Metric.ball x (r / 2) ∩ Ω) * volume (Metric.ball x r ∩ Ω))⁻¹ *
        ∫⁻ p in (Metric.ball x r ∩ Ω) ×ˢ (Metric.ball x r ∩ Ω),
          ENNReal.ofReal |fracDiffQuot s u p| ∂(volume.prod volume) := by
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x (r / 2) ∩ Ω
  let E₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r ∩ Ω
  have hsub : E₁ ⊆ E₂ :=
    inter_subset_inter_left Ω (Metric.ball_subset_ball (by linarith))
  have hE1_fin : volume E₁ < ∞ := (measure_mono hsub).trans_lt hE2_fin
  have hE2_pos : 0 < volume E₂ := hE1.trans_le (measure_mono hsub)
  have hm₁_pos : 0 < volume.real E₁ := ENNReal.toReal_pos hE1.ne' hE1_fin.ne
  have hm₂_pos : 0 < volume.real E₂ := ENNReal.toReal_pos hE2_pos.ne' hE2_fin.ne
  have hu₁ : IntegrableOn u E₁ volume := hu.mono_set hsub
  have hdiff_eq : (⨍ y in E₁, u y ∂volume) - ⨍ z in E₂, u z ∂volume =
      (volume.real E₁ * volume.real E₂)⁻¹ *
        ∫ y in E₁, (∫ z in E₂, (u y - u z) ∂volume) ∂volume := by
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        u y - ⨍ z in E₂, u z ∂volume =
          (volume.real E₂)⁻¹ * ∫ z in E₂, (u y - u z) ∂volume := by
      intro y
      rw [setAverage_eq, smul_eq_mul,
        integral_sub (integrableOn_const (C := u y) (hs := hE2_fin.ne)) hu,
        setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm₂_pos.ne']
    have houter : (⨍ y in E₁, u y ∂volume) - ⨍ z in E₂, u z ∂volume =
        (volume.real E₁)⁻¹ * ∫ y in E₁, (u y - ⨍ z in E₂, u z ∂volume) ∂volume := by
      rw [setAverage_eq, smul_eq_mul,
        integral_sub hu₁ (integrableOn_const (C := ⨍ z in E₂, u z ∂volume) (hs := hE1_fin.ne)),
        setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm₁_pos.ne']
    rw [houter]
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, ← mul_inv]
  have h_inv_eq : ENNReal.ofReal (volume.real E₁ * volume.real E₂)⁻¹ =
      (volume E₁ * volume E₂)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (mul_pos hm₁_pos hm₂_pos),
      ENNReal.ofReal_mul hm₁_pos.le, Measure.real, Measure.real,
      ENNReal.ofReal_toReal hE1_fin.ne, ENNReal.ofReal_toReal hE2_fin.ne]
  have h_lhs_le : ENNReal.ofReal |⨍ y in E₁, u y ∂volume - ⨍ z in E₂, u z ∂volume| ≤
      (volume E₁ * volume E₂)⁻¹ *
        ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |u y - u z| ∂volume) ∂volume := by
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hm₁_pos hm₂_pos)),
      ENNReal.ofReal_mul (inv_pos.2 (mul_pos hm₁_pos hm₂_pos)).le, h_inv_eq]
    refine mul_le_mul_right ?_ _
    calc
      ENNReal.ofReal |∫ y in E₁, (∫ z in E₂, (u y - u z) ∂volume) ∂volume|
          = ‖∫ y in E₁, (∫ z in E₂, (u y - u z) ∂volume) ∂volume‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ∫⁻ y in E₁, ‖∫ z in E₂, (u y - u z) ∂volume‖ₑ ∂volume :=
            eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y in E₁, (∫⁻ z in E₂, ‖u y - u z‖ₑ ∂volume) ∂volume :=
            lintegral_mono fun y ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y in E₁, (∫⁻ z in E₂, ENNReal.ofReal |u y - u z| ∂volume) ∂volume := by
            simp_rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |u y - u z| ∂volume) ∂volume :=
            lintegral_mono_set hsub
  have h_ptwise : ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      ENNReal.ofReal |u y - u z| ≤
        ENNReal.ofReal ((2 * r) ^ s) * ENNReal.ofReal |fracDiffQuot s u (y, z)| := by
    intro y hy z hz
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) s)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hyz : y = z
    · subst hyz
      rw [sub_self, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) s) (abs_nonneg _)
    · have hnorm_pos : 0 < ‖y - z‖ := norm_sub_pos_iff.2 hyz
      have hnorm_lt : ‖y - z‖ < 2 * r := by
        rw [Metric.mem_ball] at hy hz
        calc
          ‖y - z‖ = dist y z := (dist_eq_norm y z).symm
          _ ≤ dist y x + dist x z := dist_triangle y x z
          _ = dist y x + dist z x := by rw [dist_comm x z]
          _ < r + r := add_lt_add hy hz
          _ = 2 * r := by ring
      have hpow_pos : 0 < ‖y - z‖ ^ s := Real.rpow_pos_of_pos hnorm_pos s
      have hpow_le : ‖y - z‖ ^ s ≤ (2 * r) ^ s :=
        Real.rpow_le_rpow hnorm_pos.le hnorm_lt.le hs.le
      rw [fracDiffQuot_def, abs_div, abs_of_pos hpow_pos]
      calc
        |u y - u z| = ‖y - z‖ ^ s * (|u y - u z| / ‖y - z‖ ^ s) :=
              (mul_div_cancel₀ _ hpow_pos.ne').symm
        _ ≤ (2 * r) ^ s * (|u y - u z| / ‖y - z‖ ^ s) :=
              mul_le_mul_of_nonneg_right hpow_le (div_nonneg (abs_nonneg _) hpow_pos.le)
  have hae_ball : ∀ᵐ y ∂(volume.restrict E₂), y ∈ Metric.ball x r :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  have h_double_le :
      ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |u y - u z| ∂volume) ∂volume ≤
        ENNReal.ofReal ((2 * r) ^ s) *
          ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |fracDiffQuot s u (y, z)| ∂volume) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hae_ball.mono fun y hy ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hae_ball.mono fun z hz ↦ h_ptwise y hy z hz)
  have h_aem : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal |fracDiffQuot s u p|) ((volume.prod volume).restrict (E₂ ×ˢ E₂)) := by
    rw [← Measure.prod_restrict]
    let μ₀ := (volume.restrict E₂).prod (volume.restrict E₂)
    have hu1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u p.1) μ₀ := hu.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
    have hu2 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u p.2) μ₀ := hu.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
    have hk : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (‖p.1 - p.2‖ ^ s)⁻¹) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const s).inv
    have hfq : AEStronglyMeasurable (fracDiffQuot s u) μ₀ := by
      have heq : fracDiffQuot s u = fun p ↦ (u p.1 - u p.2) * (‖p.1 - p.2‖ ^ s)⁻¹ := by
        ext p; simp [fracDiffQuot_def, div_eq_mul_inv]
      rw [heq]
      exact (hu1.sub hu2).mul hk.aestronglyMeasurable
    exact (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable
      hfq.aemeasurable
  have h_tonelli :
      ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |fracDiffQuot s u (y, z)| ∂volume) ∂volume =
        ∫⁻ p in E₂ ×ˢ E₂, ENNReal.ofReal |fracDiffQuot s u p| ∂(volume.prod volume) :=
    (setLIntegral_prod _ h_aem).symm
  calc
    ENNReal.ofReal |⨍ y in E₁, u y ∂volume - ⨍ z in E₂, u z ∂volume|
        ≤ (volume E₁ * volume E₂)⁻¹ *
            ∫⁻ y in E₂, (∫⁻ z in E₂, ENNReal.ofReal |u y - u z| ∂volume) ∂volume := h_lhs_le
    _ ≤ (volume E₁ * volume E₂)⁻¹ *
          (ENNReal.ofReal ((2 * r) ^ s) *
            ∫⁻ p in E₂ ×ˢ E₂, ENNReal.ofReal |fracDiffQuot s u p| ∂(volume.prod volume)) := by
          rw [← h_tonelli]
          exact mul_le_mul_right h_double_le _
    _ = ENNReal.ofReal ((2 * r) ^ s) * (volume E₁ * volume E₂)⁻¹ *
          ∫⁻ p in E₂ ×ˢ E₂, ENNReal.ofReal |fracDiffQuot s u p| ∂(volume.prod volume) := by
          ring

end
end

end PaperLib.MeasureTheory
