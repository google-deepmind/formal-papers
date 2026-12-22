/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.UniformHyperbolic.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Laowang--Panyanak's Lemma and the CAT(0) Schu Lemma

This module proves Laowang--Panyanak's generalization of Schu's lemma for uniformly convex conical
geodesic bicombings whose modulus of convexity $\eta(r, \varepsilon)$ is monotone nondecreasing in
$r > 0$ (`PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le`, along with a
guarded real `limsup` version
`PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le_real`), deduces the
$\mathrm{CAT}(0)$ Schu lemma on `TauCeti.IsCATZeroSpace` using `TauCeti.catZeroGeodesic`
(`PaperLib.Metric.tendsto_dist_zero_of_catZeroGeodesic_limsup_le`) and the uniformly convex normed
space Schu lemma (`PaperLib.Metric.tendsto_dist_zero_of_limsup_le_of_uniformConvexSpace`), and
establishes sharpness counterexamples showing that $\lim$ cannot be weakened to $\limsup$ and
uniform convexity cannot be dropped. All results are proved unconditionally under standard Lean
axioms.

## Main results

* `PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le`,
  `PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le_real`:
  Laowang--Panyanak's lemma for uniformly convex conical geodesic bicombings with monotone-in-$r$
  modulus (`EReal` and guarded real `limsup` forms).
* `PaperLib.Metric.tendsto_dist_zero_of_catZeroGeodesic_limsup_le`,
  `PaperLib.Metric.tendsto_dist_zero_of_catZeroGeodesic_limsup_le_real`: the $\mathrm{CAT}(0)$
  Schu lemma along `TauCeti.catZeroGeodesic`.
* `PaperLib.Metric.tendsto_dist_zero_of_limsup_le_of_uniformConvexSpace`: classical Schu lemma in
  uniformly convex real normed spaces.
* `PaperLib.Metric.not_tendsto_dist_zero_of_limsup_eq_real`,
  `PaperLib.Metric.not_tendsto_dist_zero_of_limsup_eq_catZero`,
  `PaperLib.Metric.not_tendsto_dist_zero_of_withLp_one_prod_real`: sharpness counterexamples
  showing that weakening $\lim$ to $\limsup$ or dropping uniform convexity invalidates the
  conclusion.

## References

* J. Schu, *Weak and strong convergence to fixed points of asymptotically nonexpansive mappings*,
  Bull. Austral. Math. Soc. **43** (1991), no. 1, 153–159, `doi:10.1017/S0004972700028884`.
* W. Laowang and B. Panyanak, *Approximating fixed points of nonexpansive nonself mappings in
  CAT(0) spaces*, Fixed Point Theory Appl. **2010** (2010), Art. ID 367274,
  `doi:10.1155/2010/367274`.
* D. Descombes and U. Lang, *Convex geodesic bicombings and hyperbolicity*, Geom. Dedicata
  **177** (2015), 367–384, `doi:10.1007/s10711-014-9994-y`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften, vol. 319, Springer, 1999, `doi:10.1007/978-3-662-12494-9`.
* M. Bačák, *Convex Analysis and Optimization in Hadamard Spaces*, De Gruyter Series in Nonlinear
  Analysis and Applications, De Gruyter, 2014, `doi:10.1515/9783110361629`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics, vol. 28, Cambridge University Press, 1990, `doi:10.1017/CBO9780511526152`.
* R. I. Bot, C. Zalinescu, *On a variant of Schu's lemma*, arXiv:2406.16378 (2024) (source
  licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

/-! ### 1. Private Filter and Limsup Helpers -/

section Helpers

private lemma ereal_limsup_le_of_real_limsup_le {u : ℕ → ℝ} {r : ℝ}
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop u) (hu : Filter.limsup u atTop ≤ r) :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (r : EReal) := by
  refine (limsup_le_iff).2 fun y hy ↦ ?_
  by_cases hy_top : y = ⊤
  · subst hy_top; exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · have hy_bot : y ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe r).trans hy)
    lift y to ℝ using ⟨hy_top, hy_bot⟩
    have hrs : r < y := EReal.coe_lt_coe_iff.1 hy
    exact (eventually_lt_of_limsup_lt (hu.trans_lt hrs) hu_bdd).mono fun _ h ↦
      EReal.coe_lt_coe_iff.2 h

private lemma eventually_dist_le_of_ereal_limsup_le {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {x : X} {r r' : ℝ}
    (hu : Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (r : EReal))
    (hrr' : r < r') :
    ∀ᶠ n in atTop, dist (u n) x ≤ r' := by
  have hlt : (r : EReal) < (r' : EReal) := EReal.coe_lt_coe_iff.2 hrr'
  exact (eventually_lt_of_limsup_lt (hu.trans_lt hlt)).mono fun _ hn ↦
    (EReal.coe_lt_coe_iff.1 hn).le

end Helpers

/-! ### 2. Laowang--Panyanak's Lemma for Uniformly Convex Conical Bicombings -/

namespace ConicalBicombing

section SchuLemma

variable {X : Type*} [MetricSpace X]

/-- **Laowang--Panyanak's lemma**: if `σ` is a uniformly convex conical geodesic bicombing on a
metric space `X` with modulus `η` that is monotone nondecreasing in `r > 0` for each
`ε ∈ (0, 2]`, `t n ∈ [b, c] ⊆ (0, 1)`, `limsup dist (u n) x ≤ r`, `limsup dist (v n) x ≤ r`,
and `dist (σ (u n) (v n) (t n)) x → r`, then `dist (u n) (v n) → 0`. -/
theorem tendsto_dist_zero_of_monotone_limsup_le (σ : _root_.Metric.ConicalBicombing X)
    {η : ℝ → ℝ → ℝ} (hη : σ.IsUniformlyConvexWith η)
    (hmono : ∀ ε ∈ Ioc (0 : ℝ) 2, MonotoneOn (fun r ↦ η r ε) (Ioi 0))
    {x : X} {b c r : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {u v : ℕ → X}
    (hu : Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (r : EReal))
    (hv : Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (r : EReal))
    (hm : Tendsto (fun n ↦ dist (σ (u n) (v n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  -- Step 1: Handle the degenerate radius `r = 0` via the triangle inequality.
  rcases hr.eq_or_lt with rfl | hr0
  · refine _root_.Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hlt : (0 : EReal) < ((ε / 2 : ℝ) : EReal) := EReal.coe_pos.2 (half_pos hε)
    have hu_ev := eventually_lt_of_limsup_lt (hu.trans_lt hlt)
    have hv_ev := eventually_lt_of_limsup_lt (hv.trans_lt hlt)
    filter_upwards [hu_ev, hv_ev] with n hun hvn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hu' : dist (u n) x < ε / 2 := EReal.coe_lt_coe_iff.1 hun
    have hv' : dist (v n) x < ε / 2 := EReal.coe_lt_coe_iff.1 hvn
    have htri := dist_triangle (u n) x (v n)
    rw [dist_comm x (v n)] at htri
    linarith
  -- Step 2: For `r > 0`, assume non-convergence and pick separation parameters `ε₀` and `r'`.
  · by_contra hnot
    rw [_root_.Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨d, hd, hfreq⟩ := hnot
    have hfreq_dist : ∃ᶠ n in atTop, d ≤ dist (u n) (v n) := hfreq.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
    set d₀ : ℝ := min d r
    have hd₀_pos : 0 < d₀ := lt_min hd hr0
    have hd₀_le_r : d₀ ≤ r := min_le_right d r
    have hd₀_le_d : d₀ ≤ d := min_le_left d r
    set ε₀ : ℝ := d₀ / (2 * r)
    have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 2 :=
      ⟨div_pos hd₀_pos (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩
    have hc_pos : 0 < c := lt_of_lt_of_le hb hbc
    have hb_lt : b < 1 := lt_of_le_of_lt hbc hc
    set α : ℝ := b * (1 - c)
    have hα_pos : 0 < α := mul_pos hb (sub_pos.2 hc)
    have hα_le (n : ℕ) : α ≤ min (t n) (1 - t n) := by
      refine le_min ?_ ?_
      · calc b * (1 - c) ≤ b * 1 := mul_le_mul_of_nonneg_left (by linarith [hc_pos]) hb.le
          _ = b := mul_one b
          _ ≤ t n := (ht n).1
      · calc b * (1 - c) ≤ 1 * (1 - c) :=
            mul_le_mul_of_nonneg_right hb_lt.le (sub_pos.2 hc).le
          _ = 1 - c := one_mul _
          _ ≤ 1 - t n := sub_le_sub_left (ht n).2 1
    set η₀ : ℝ := η r ε₀
    have hη₀_pos : 0 < η₀ := hη.pos hr0 hε₀
    set κ : ℝ := 2 * α * η₀
    have hκ_pos : 0 < κ := by positivity
    set m : ℝ := max (1 - κ) (1 / 2 : ℝ)
    have hm_ge : 1 - κ ≤ m := le_max_left _ _
    have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hm_lt : m < 1 := max_lt (by linarith) (by norm_num)
    set δ : ℝ := min r (r * (1 - m) / (2 * m))
    have hδ_pos : 0 < δ := lt_min hr0 (div_pos (mul_pos hr0 (sub_pos.2 hm_lt)) (by positivity))
    have hδ_le_r : δ ≤ r := min_le_left _ _
    set r' : ℝ := r + δ
    have hr'_pos : 0 < r' := by positivity
    have hr'_lt : (1 - κ) * r' < r := by
      have h1 : (1 - κ) * r' ≤ m * r' := mul_le_mul_of_nonneg_right hm_ge hr'_pos.le
      have hδ_le2 : δ ≤ r * (1 - m) / (2 * m) := min_le_right _ _
      have h2 : m * δ ≤ r * (1 - m) / 2 := by
        calc m * δ ≤ m * (r * (1 - m) / (2 * m)) := mul_le_mul_of_nonneg_left hδ_le2 hm_pos.le
          _ = r * (1 - m) / 2 := by field_simp [hm_pos.ne']
      have h3 : m * r + r * (1 - m) / 2 < r := by nlinarith
      dsimp only [r'] at h1 ⊢
      linarith
    -- Step 3: Extract an index violating the general convex-combination modulus bound.
    have hu_ev : ∀ᶠ n in atTop, dist (u n) x ≤ r' :=
      eventually_dist_le_of_ereal_limsup_le hu (by linarith)
    have hv_ev : ∀ᶠ n in atTop, dist (v n) x ≤ r' :=
      eventually_dist_le_of_ereal_limsup_le hv (by linarith)
    have hm_ev : ∀ᶠ n in atTop, (1 - κ) * r' < dist (σ (u n) (v n) (t n)) x :=
      (tendsto_order.1 hm).1 _ hr'_lt
    obtain ⟨n, hdn, hun, hvn, hmn⟩ :=
      (hfreq_dist.and_eventually (hu_ev.and (hv_ev.and hm_ev))).exists
    have htn01 : t n ∈ Icc (0 : ℝ) 1 := ⟨hb.le.trans (ht n).1, (ht n).2.trans hc.le⟩
    have hsep : r' * ε₀ ≤ dist (u n) (v n) := by
      calc r' * ε₀ ≤ (2 * r) * (d₀ / (2 * r)) := by
            refine mul_le_mul_of_nonneg_right (by linarith [hδ_le_r]) ?_
            exact hε₀.1.le
        _ = d₀ := by field_simp [hr0.ne']
        _ ≤ dist (u n) (v n) := hd₀_le_d.trans hdn
    have hdist_uc := σ.dist_apply_le_of_isUniformlyConvexWith hη hr'_pos hε₀ hun hvn hsep htn01
    have hη_mono : η₀ ≤ η r' ε₀ := hmono ε₀ hε₀ hr0 hr'_pos (by linarith)
    have hκ_le : κ ≤ 2 * min (t n) (1 - t n) * η r' ε₀ := by
      have h1 : 2 * α ≤ 2 * min (t n) (1 - t n) := by linarith [hα_le n]
      exact mul_le_mul h1 hη_mono hη₀_pos.le (by linarith [hα_pos])
    have hbound : (1 - 2 * min (t n) (1 - t n) * η r' ε₀) * r' ≤ (1 - κ) * r' :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hκ_le 1) hr'_pos.le
    linarith

/-- Guarded real-valued `Filter.limsup` version of Laowang--Panyanak's lemma requiring explicit
`IsBoundedUnder (· ≤ ·)` hypotheses to avoid Mathlib's totalized `sInf ∅ = 0` default. -/
theorem tendsto_dist_zero_of_monotone_limsup_le_real (σ : _root_.Metric.ConicalBicombing X)
    {η : ℝ → ℝ → ℝ} (hη : σ.IsUniformlyConvexWith η)
    (hmono : ∀ ε ∈ Ioc (0 : ℝ) 2, MonotoneOn (fun r ↦ η r ε) (Ioi 0))
    {x : X} {b c r : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {u v : ℕ → X}
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (u n) x))
    (hv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (v n) x))
    (hu : Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ r)
    (hv : Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ r)
    (hm : Tendsto (fun n ↦ dist (σ (u n) (v n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  tendsto_dist_zero_of_monotone_limsup_le σ hη hmono hb hbc hc hr ht
    (ereal_limsup_le_of_real_limsup_le hu_bdd hu)
    (ereal_limsup_le_of_real_limsup_le hv_bdd hv) hm

end SchuLemma

end ConicalBicombing

/-! ### 3. The CAT(0) Schu Lemma and Uniformly Convex Normed Space Specialization -/

section Specializations

/-- **The $\mathrm{CAT}(0)$ Schu lemma** along canonical geodesic segments `TauCeti.catZeroGeodesic`
in any $\mathrm{CAT}(0)$ metric space. -/
theorem tendsto_dist_zero_of_catZeroGeodesic_limsup_le
    {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {x : X} {b c r : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {u v : ℕ → X}
    (hu : Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (r : EReal))
    (hv : Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (r : EReal))
    (hm : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le
    (_root_.Metric.ConicalBicombing.ofCATZeroSpace X)
    (_root_.Metric.ConicalBicombing.isUniformlyConvexWith_ofCATZeroSpace X)
    (fun _ _ ↦ monotoneOn_const) hb hbc hc hr ht hu hv hm

/-- Guarded real-`limsup` version of the $\mathrm{CAT}(0)$ Schu lemma. -/
theorem tendsto_dist_zero_of_catZeroGeodesic_limsup_le_real
    {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {x : X} {b c r : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {u v : ℕ → X}
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (u n) x))
    (hv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (v n) x))
    (hu : Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ r)
    (hv : Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ r)
    (hm : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le_real
    (_root_.Metric.ConicalBicombing.ofCATZeroSpace X)
    (_root_.Metric.ConicalBicombing.isUniformlyConvexWith_ofCATZeroSpace X)
    (fun _ _ ↦ monotoneOn_const) hb hbc hc hr ht hu_bdd hv_bdd hu hv hm

/-- Classical Schu lemma in a uniformly convex real normed space. -/
theorem tendsto_dist_zero_of_limsup_le_of_uniformConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {x : E} {b c r : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {u v : ℕ → E}
    (hu : Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (r : EReal))
    (hv : Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (r : EReal))
    (hm : Tendsto (fun n ↦ dist ((1 - t n) • u n + t n • v n) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
  ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le
    (_root_.Metric.ConicalBicombing.ofNormedSpace E)
    (_root_.Metric.ConicalBicombing.isUniformlyConvexWith_ofNormedSpace E)
    (fun _ _ ↦ monotoneOn_const) hb hbc hc hr ht hu hv hm

/-! ### 4. Concrete Positive Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma not_tendsto_of_frequently_ge {f : ℕ → ℝ} (c : ℝ) (hc : 0 < c)
    (hnonneg : ∀ n, 0 ≤ f n) (hfreq : ∃ᶠ n in atTop, c ≤ f n) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro ht
  rw [_root_.Metric.tendsto_nhds] at ht
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (ht c hc)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)] at hn2
  linarith

private lemma not_exists_tendsto_of_two_le_dist_even_odd {X : Type*} [MetricSpace X]
    {u : ℕ → X} (hsep : ∀ N, 2 ≤ dist (u (2 * N)) (u (2 * N + 1))) :
    ¬ ∃ l, Tendsto u atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := _root_.Metric.cauchySeq_iff.1 hl.cauchySeq 1 zero_lt_one
  have hd := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  linarith [hsep N]

private lemma tendsto_one_sub_one_div_two_mul_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ by push_cast; field_simp; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

private def hyperboloidUnitVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma hyperboloidUnitVec_mem_tangent :
    ((0 : ℝ), hyperboloidUnitVec) ∈
      TauCeti.Hyperboloid.tangent
        (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid := by
  rw [TauCeti.Hyperboloid.mem_tangent, HyperboloidSpace.snd_origin,
    HyperboloidSpace.fst_origin]
  simp

private lemma hyperboloidUnitVec_lorentz :
    TauCeti.lorentzForm ((0 : ℝ), hyperboloidUnitVec) ((0 : ℝ), hyperboloidUnitVec) = 1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [hyperboloidUnitVec]

private def hyperboloidUnitLine :
    ℝ → HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
  HyperboloidSpace.geodesicLine HyperboloidSpace.origin
    ⟨(0, hyperboloidUnitVec), hyperboloidUnitVec_mem_tangent⟩ hyperboloidUnitVec_lorentz

private lemma dist_hyperboloidUnitLine (s₁ s₂ : ℝ) :
    dist (hyperboloidUnitLine s₁) (hyperboloidUnitLine s₂) = |s₁ - s₂| :=
  HyperboloidSpace.dist_geodesicLine _ _ hyperboloidUnitVec_lorentz s₁ s₂

private lemma dist_hyperboloidUnitLine_origin (s : ℝ) :
    dist (hyperboloidUnitLine s) HyperboloidSpace.origin = |s| := by
  have h0 : (HyperboloidSpace.origin :
      HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) = hyperboloidUnitLine 0 :=
    (HyperboloidSpace.geodesicLine_zero _ _ hyperboloidUnitVec_lorentz).symm
  rw [h0, dist_hyperboloidUnitLine, sub_zero]

private lemma catZeroGeodesic_hyperboloidUnitLine {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.catZeroGeodesic (hyperboloidUnitLine a) (hyperboloidUnitLine b) t =
      hyperboloidUnitLine ((1 - t) * a + t * b) := by
  have hseg : TauCeti.IsGeodesicSegment (fun s ↦ hyperboloidUnitLine ((1 - s) * a + s * b))
      (hyperboloidUnitLine a) (hyperboloidUnitLine b) := by
    refine ⟨by simp, by simp, fun s _ s' _ ↦ ?_⟩
    rw [dist_hyperboloidUnitLine, dist_hyperboloidUnitLine]
    have hlin : (1 - s) * a + s * b - ((1 - s') * a + s' * b) = (s - s') * (b - a) := by ring
    rw [hlin, abs_mul, abs_sub_comm a b]
  exact (hseg.eq_catZeroGeodesic ht).symm

/-- Positive witness on the hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`:
a pair of non-convergent oscillating sequences satisfying the hypotheses of the $\mathrm{CAT}(0)$
Schu lemma, whose mutual distances converge to `0`. -/
private theorem schu_witness_hyperboloidSpace_fin_two :
    ∃ (x : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))
      (u v : ℕ → HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))
      (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      (¬ ∃ l, Tendsto u atTop (𝓝 l)) ∧
      Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  let H := HyperboloidSpace (EuclideanSpace ℝ (Fin 2))
  let o : H := HyperboloidSpace.origin
  let γ : ℝ → H := hyperboloidUnitLine
  let u : ℕ → H := fun n ↦ γ ((-1 : ℝ) ^ n)
  let v : ℕ → H := fun n ↦ γ ((-1 : ℝ) ^ n * (1 - 1 / ((n : ℝ) + 2)))
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have hu_le : Filter.limsup (fun n ↦ (dist (u n) o : EReal)) atTop ≤ (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    have hdu : dist (u n) o = 1 := by
      dsimp only [u, γ, o]
      rw [dist_hyperboloidUnitLine_origin]
      simp
    simp [hdu]
  have hv_le : Filter.limsup (fun n ↦ (dist (v n) o : EReal)) atTop ≤ (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    have h1n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdv : dist (v n) o ≤ 1 := by
      rw [show v n = γ ((-1 : ℝ) ^ n * (1 - 1 / ((n : ℝ) + 2))) from rfl,
        dist_hyperboloidUnitLine_origin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg]
      · linarith [div_pos one_pos h1n]
      · have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one h1n).2 (by linarith)
        linarith
    exact EReal.coe_le_coe_iff.2 hdv
  have hmid (n : ℕ) :
      TauCeti.catZeroGeodesic (u n) (v n) (t n) =
        γ ((-1 : ℝ) ^ n * (1 - 1 / (2 * ((n : ℝ) + 2)))) := by
    refine (catZeroGeodesic_hyperboloidUnitLine ⟨by norm_num, by norm_num⟩).trans ?_
    congr 1
    dsimp only [t]
    field_simp; ring
  have hm : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) o) atTop (𝓝 1) := by
    have heq : (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) o) =
        fun n : ℕ ↦ 1 - 1 / (2 * ((n : ℝ) + 2)) := by
      ext n
      rw [hmid n, dist_hyperboloidUnitLine_origin, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg]
      have h1n : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
      have : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 := (div_le_one h1n).2 (by linarith)
      linarith
    rw [heq]
    exact tendsto_one_sub_one_div_two_mul_add_two
  have hnonconv : ¬ ∃ l, Tendsto u atTop (𝓝 l) :=
    not_exists_tendsto_of_two_le_dist_even_odd fun N ↦ by
      dsimp only [u, γ]
      rw [dist_hyperboloidUnitLine, pow_succ, pow_mul]
      norm_num
  have hlim : Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
    tendsto_dist_zero_of_catZeroGeodesic_limsup_le (b := 1 / 2) (c := 1 / 2) (r := 1)
      (by norm_num) le_rfl (by norm_num) zero_le_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) hu_le hv_le hm
  exact ⟨o, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hnonconv, hu_le, hv_le, hm, hlim⟩

/-- Positive witness on `ℝ`: non-convergent oscillating sequences satisfying the hypotheses of
Schu's lemma whose mutual distances tend to `0`. -/
private theorem schu_witness_real :
    ∃ (x : ℝ) (u v : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      (¬ ∃ l, Tendsto u atTop (𝓝 l)) ∧
      Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Tendsto (fun n ↦ dist ((1 - t n) * u n + t n * v n) x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  let v : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (1 - 1 / ((n : ℝ) + 2))
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have hu_le : Filter.limsup (fun n ↦ (dist (u n) (0 : ℝ) : EReal)) atTop ≤ (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    simp [u]
  have hv_le : Filter.limsup (fun n ↦ (dist (v n) (0 : ℝ) : EReal)) atTop ≤ (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    have h1n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdv : dist (v n) (0 : ℝ) ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg]
      · linarith [div_pos one_pos h1n]
      · have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one h1n).2 (by linarith)
        linarith
    exact EReal.coe_le_coe_iff.2 hdv
  have hm : Tendsto (fun n ↦ dist ((1 - t n) * u n + t n * v n) (0 : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n ↦ dist ((1 - t n) * u n + t n * v n) (0 : ℝ)) =
        fun n : ℕ ↦ 1 - 1 / (2 * ((n : ℝ) + 2)) := by
      ext n
      have hcomb : (1 - t n) * u n + t n * v n =
          (-1 : ℝ) ^ n * (1 - 1 / (2 * ((n : ℝ) + 2))) := by
        dsimp only [t, u, v]; field_simp; ring
      rw [Real.dist_eq, sub_zero, hcomb, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg]
      have h1n : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
      have : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 := (div_le_one h1n).2 (by linarith)
      linarith
    rw [heq]
    exact tendsto_one_sub_one_div_two_mul_add_two
  have hnonconv : ¬ ∃ l, Tendsto u atTop (𝓝 l) :=
    not_exists_tendsto_of_two_le_dist_even_odd fun N ↦ by
      dsimp only [u]
      rw [Real.dist_eq, pow_succ, pow_mul]
      norm_num
  have hlim : Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
    tendsto_dist_zero_of_limsup_le_of_uniformConvexSpace (b := 1 / 2) (c := 1 / 2) (r := 1)
      (by norm_num) le_rfl (by norm_num) zero_le_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) hu_le hv_le
      (by simpa [t, smul_eq_mul] using hm)
  exact ⟨0, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hnonconv, hu_le, hv_le, hm, hlim⟩

/-- Sharpness counterexample on `ℝ`: weakening `Tendsto ... (𝓝 r)` to `limsup ... = r`
invalidates Schu's lemma. -/
theorem not_tendsto_dist_zero_of_limsup_eq_real :
    ∃ (x : ℝ) (u v : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist ((1 - t n) * u n + t n * v n) x : EReal)) atTop = (1 : EReal) ∧
      ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun _ ↦ 1
  let v : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have hu_eq : Filter.limsup (fun n ↦ (dist (u n) (0 : ℝ) : EReal)) atTop = (1 : EReal) := by
    simp [u]
  have hv_eq : Filter.limsup (fun n ↦ (dist (v n) (0 : ℝ) : EReal)) atTop = (1 : EReal) := by
    have hconst : (fun n ↦ (dist (v n) (0 : ℝ) : EReal)) = fun _ ↦ (1 : EReal) := by
      ext n; simp [v]
    rw [hconst, limsup_const]
  have hm_eq : Filter.limsup (fun n ↦ (dist ((1 - t n) * u n + t n * v n) (0 : ℝ) : EReal)) atTop =
      (1 : EReal) := by
    refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_))
      (le_limsup_of_frequently_le' (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, ?_⟩))
    · rw [← EReal.coe_one, EReal.coe_le_coe_iff, Real.dist_eq, sub_zero, abs_le]
      have hpow : |(-1 : ℝ) ^ n| ≤ 1 := by simp
      obtain ⟨h1, h2⟩ := abs_le.1 hpow
      dsimp only [t, u, v]
      constructor <;> linarith
    · simp only [t, u, v, pow_mul, neg_one_sq, one_pow, Real.dist_eq]
      norm_num
  have hnot : ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
    refine not_tendsto_of_frequently_ge 1 zero_lt_one (fun _ ↦ dist_nonneg) ?_
    refine frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩
    dsimp only [u, v]
    rw [Real.dist_eq, pow_succ, pow_mul]
    norm_num
  exact ⟨0, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hu_eq, hv_eq, hm_eq, hnot⟩

/-- Sharpness counterexample on a non-flat $\mathrm{CAT}(0)$ space
(`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`): weakening `Tendsto ... (𝓝 r)` to
`limsup ... = r` along `TauCeti.catZeroGeodesic` invalidates the $\mathrm{CAT}(0)$ Schu lemma. -/
theorem not_tendsto_dist_zero_of_limsup_eq_catZero :
    ∃ (X : Type) (_ : MetricSpace X) (_ : TauCeti.IsCATZeroSpace X)
      (x : X) (u v : ℕ → X) (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦
        (dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) x : EReal)) atTop = (1 : EReal) ∧
      ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  let H := HyperboloidSpace (EuclideanSpace ℝ (Fin 2))
  let o : H := HyperboloidSpace.origin
  let γ : ℝ → H := hyperboloidUnitLine
  let u : ℕ → H := fun _ ↦ γ 1
  let v : ℕ → H := fun n ↦ γ ((-1 : ℝ) ^ n)
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have hu_eq : Filter.limsup (fun n ↦ (dist (u n) o : EReal)) atTop = (1 : EReal) := by
    have hconst : (fun n ↦ (dist (u n) o : EReal)) = fun _ ↦ (1 : EReal) := by
      ext n
      dsimp only [u, γ, o]
      rw [dist_hyperboloidUnitLine_origin]
      simp
    rw [hconst, limsup_const]
  have hv_eq : Filter.limsup (fun n ↦ (dist (v n) o : EReal)) atTop = (1 : EReal) := by
    have hconst : (fun n ↦ (dist (v n) o : EReal)) = fun _ ↦ (1 : EReal) := by
      ext n
      dsimp only [v, γ, o]
      rw [dist_hyperboloidUnitLine_origin]
      simp
    rw [hconst, limsup_const]
  have hmid (n : ℕ) :
      TauCeti.catZeroGeodesic (u n) (v n) (t n) = γ ((1 + (-1 : ℝ) ^ n) / 2) := by
    refine (catZeroGeodesic_hyperboloidUnitLine ⟨by norm_num, by norm_num⟩).trans ?_
    congr 1
    dsimp only [t]
    ring
  have hm_eq : Filter.limsup (fun n ↦
      (dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) o : EReal)) atTop = (1 : EReal) := by
    refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_))
      (le_limsup_of_frequently_le' (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, ?_⟩))
    · rw [hmid n, dist_hyperboloidUnitLine_origin, ← EReal.coe_one, EReal.coe_le_coe_iff, abs_le]
      have hpow : |(-1 : ℝ) ^ n| ≤ 1 := by simp
      obtain ⟨h1, h2⟩ := abs_le.1 hpow
      constructor <;> linarith
    · rw [hmid (2 * N), dist_hyperboloidUnitLine_origin]
      simp [pow_mul]
  have hnot : ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
    refine not_tendsto_of_frequently_ge 1 zero_lt_one (fun _ ↦ dist_nonneg) ?_
    refine frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩
    dsimp only [u, v, γ]
    rw [dist_hyperboloidUnitLine, pow_succ, pow_mul]
    norm_num
  exact ⟨H, inferInstance, inferInstance, o, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hu_eq, hv_eq,
    hm_eq, hnot⟩

/-- Sharpness counterexample on `WithLp 1 (ℝ × ℝ)`: dropping uniform convexity of the conical
bicombing invalidates Laowang--Panyanak's lemma even for constant sequences. -/
theorem not_tendsto_dist_zero_of_withLp_one_prod_real :
    ∃ (x : WithLp 1 (ℝ × ℝ)) (u v : ℕ → WithLp 1 (ℝ × ℝ)) (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (1 : EReal) ∧
      Tendsto (fun n ↦ dist (_root_.Metric.ConicalBicombing.ofNormedSpace (WithLp 1 (ℝ × ℝ))
        (u n) (v n) (t n)) x) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  have hd1 (a b : WithLp 1 (ℝ × ℝ)) : dist a b = |a.fst - b.fst| + |a.snd - b.snd| := by
    simpa [Real.dist_eq] using WithLp.prod_dist_eq_add (p := 1) (by norm_num) a b
  let u : ℕ → WithLp 1 (ℝ × ℝ) := fun _ ↦ WithLp.toLp 1 (1, 0)
  let v : ℕ → WithLp 1 (ℝ × ℝ) := fun _ ↦ WithLp.toLp 1 (0, 1)
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have hu_le : Filter.limsup (fun n ↦ (dist (u n) (0 : WithLp 1 (ℝ × ℝ)) : EReal)) atTop ≤
      (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ ?_)
    rw [← EReal.coe_one, EReal.coe_le_coe_iff, hd1]; simp [u]
  have hv_le : Filter.limsup (fun n ↦ (dist (v n) (0 : WithLp 1 (ℝ × ℝ)) : EReal)) atTop ≤
      (1 : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ ?_)
    rw [← EReal.coe_one, EReal.coe_le_coe_iff, hd1]; simp [v]
  have hm : Tendsto (fun n ↦ dist (_root_.Metric.ConicalBicombing.ofNormedSpace
      (WithLp 1 (ℝ × ℝ)) (u n) (v n) (t n)) 0) atTop (𝓝 1) := by
    have heq : (fun n ↦ dist (_root_.Metric.ConicalBicombing.ofNormedSpace (WithLp 1 (ℝ × ℝ))
        (u n) (v n) (t n)) 0) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [_root_.Metric.ConicalBicombing.ofNormedSpace_apply, hd1]
      simp only [u, v, t, smul_eq_mul, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst,
        WithLp.zero_fst, sub_zero, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd,
        WithLp.zero_snd]
      norm_num
    rw [heq]
    exact tendsto_const_nhds
  have hnot : ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
    refine not_tendsto_of_frequently_ge 1 zero_lt_one (fun _ ↦ dist_nonneg) ?_
    exact frequently_atTop.2 fun N ↦ ⟨N, le_rfl, by rw [hd1]; simp [u, v]⟩
  exact ⟨0, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hu_le, hv_le, hm, hnot⟩

/-- Sharpness counterexample for the real-valued `Filter.limsup` guard: omitting
`IsBoundedUnder (· ≤ ·)` allows `Filter.limsup = sInf ∅ = 0` on unbounded sequences on `ℝ`,
invalidating the real-`limsup` version of Schu's lemma. -/
private theorem not_tendsto_dist_zero_without_isBoundedUnder_real :
    ∃ (x : ℝ) (u v : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ n, t n ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      Filter.limsup (fun n ↦ dist (u n) x) atTop ≤ 0 ∧
      Filter.limsup (fun n ↦ dist (v n) x) atTop ≤ 0 ∧
      Tendsto (fun n ↦ dist ((1 - t n) * u n + t n * v n) x) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ)
  let v : ℕ → ℝ := fun n ↦ -(n : ℝ)
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  have h_unbdd : ∀ {f : ℕ → ℝ}, (∀ n, f n = (n : ℝ)) →
      Filter.limsup f atTop ≤ 0 := fun {f} hf ↦ by
    have hempty : {a : ℝ | ∀ᶠ n in atTop, f n ≤ a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, eventually_atTop,
        not_exists]
      intro N hN
      obtain ⟨k, hk⟩ := exists_nat_gt a
      have h1 := hN (max N k) (le_max_left _ _)
      have h2 : a < f (max N k) := by
        rw [hf]; exact hk.trans_le (Nat.cast_le.2 (le_max_right _ _))
      linarith
    rw [Filter.limsup_eq, hempty, Real.sInf_empty]
  have hu_le : Filter.limsup (fun n ↦ dist (u n) (0 : ℝ)) atTop ≤ 0 :=
    h_unbdd fun n ↦ by simp [u]
  have hv_le : Filter.limsup (fun n ↦ dist (v n) (0 : ℝ)) atTop ≤ 0 :=
    h_unbdd fun n ↦ by simp [v]
  have hm : Tendsto (fun n ↦ dist ((1 - t n) * u n + t n * v n) (0 : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n ↦ dist ((1 - t n) * u n + t n * v n) (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext n
      dsimp only [t, u, v]
      rw [Real.dist_eq, sub_zero]
      ring_nf
      exact abs_zero
    rw [heq]
    exact tendsto_const_nhds
  have hnot : ¬ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
    refine not_tendsto_of_frequently_ge 1 zero_lt_one (fun _ ↦ dist_nonneg) ?_
    refine frequently_atTop.2 fun N ↦ ⟨N + 1, Nat.le_succ N, ?_⟩
    rw [Real.dist_eq]
    have h2 : (u (N + 1) - v (N + 1)) = 2 * ((N + 1 : ℕ) : ℝ) := by
      dsimp only [u, v]; push_cast; ring
    rw [h2, abs_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    linarith
  exact ⟨0, u, v, t, fun _ ↦ ⟨le_rfl, le_rfl⟩, hu_le, hv_le, hm, hnot⟩

end WitnessesAndSharpness

end Specializations

end PaperLib.Metric
