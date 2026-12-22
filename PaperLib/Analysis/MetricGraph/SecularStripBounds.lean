module

public import PaperLib.Analysis.MetricGraph.SecularDeterminant
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.BorelCaratheodory

/-!
# Blaschke Zero-Count, Vertical Strip Bounds, and Real-Zero Summability

Establishes the uniform Blaschke factorization, local zero-count band bound, vertical-line strip
bounds, and `1 / (1 + r ^ 2)` summability of real zeros for `MetricGraph.secularDet` and
`MetricGraph.logSecular` on connected compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Finite order and symmetry**: `MetricGraph.analyticOrderAt_secularDet_ne_top` and
   `MetricGraph.analyticOrderNatAt_secularDet_neg`.
2. **Uniform Blaschke zero-count and vertical-line strip bounds**:
   `MetricGraph.secularDet_zero_count_band_le` and `MetricGraph.norm_logSecular_strip_bound_exists`.
3. **Real-axis zero sum convergence and countability**:
   `MetricGraph.summable_analyticOrderNatAt_secularDet_inv_sq` and
   `MetricGraph.countable_secularDet_pos_zeros`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `MetricGraph.analyticOrderAt_secularDet_ne_top`
- `MetricGraph.secularDet_zero_count_band_le`
- `MetricGraph.norm_logSecular_strip_bound_exists`
- `MetricGraph.analyticOrderNatAt_secularDet_neg`
- `MetricGraph.summable_analyticOrderNatAt_secularDet_inv_sq`
- `MetricGraph.countable_secularDet_pos_zeros`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Topology

section BlaschkeAndStripBound

variable {V BEdge : Type*}

private lemma inv_canonicalFactor_eq_div (c s z : ℂ) :
    (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ =
      5 * (z - s) / (25 - starRingEnd ℂ (s - c) * (z - c)) := by
  rw [Complex.canonicalFactor_apply, inv_div]
  have h5 : ((5 : ℝ) : ℂ) = 5 := by norm_num
  rw [h5]
  congr 1 <;> ring

private lemma blaschkeDenom_ne_zero {c s z : ℂ} (hs : s ∈ Metric.closedBall c 4)
    (hz : z ∈ Metric.ball c 6) : 25 - starRingEnd ℂ (s - c) * (z - c) ≠ 0 := by
  have hs_le : ‖s - c‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hz_lt : ‖z - c‖ < 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hlt : ‖starRingEnd ℂ (s - c) * (z - c)‖ < 25 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (z - c)]
  intro h0
  rw [← sub_eq_zero.mp h0] at hlt
  norm_num at hlt

private lemma analyticAt_inv_canonicalFactor {c s z : ℂ} (hs : s ∈ Metric.closedBall c 4)
    (hz : z ∈ Metric.ball c 6) :
    AnalyticAt ℂ (fun w ↦ (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹) z := by
  have hfun : (fun w ↦ (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹) =
      fun w ↦ 5 * (w - s) / (25 - starRingEnd ℂ (s - c) * (w - c)) := by
    funext w
    exact inv_canonicalFactor_eq_div c s w
  rw [hfun]
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
    (blaschkeDenom_ne_zero hs hz)

private lemma inv_canonicalFactor_ne_zero {c s z : ℂ} (hs : s ∈ Metric.closedBall c 4)
    (hz : z ∈ Metric.ball c 6) (hne : z ≠ s) :
    (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ≠ 0 := by
  rw [inv_canonicalFactor_eq_div]
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)) (blaschkeDenom_ne_zero hs hz)

private lemma inv_canonicalFactor_at_center (c s : ℂ) :
    (Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ = (c - s) / 5 := by
  rw [inv_canonicalFactor_eq_div]
  simp only [sub_self, mul_zero, sub_zero]
  ring

private lemma norm_inv_canonicalFactor_sphere {c s z : ℂ} (hs : s ∈ Metric.closedBall c 4)
    (hz : z ∈ Metric.sphere c 5) :
    ‖(Complex.canonicalFactor 5 (s - c) (z - c))⁻¹‖ = 1 := by
  rw [norm_inv, Complex.norm_canonicalFactor_eval_circle_eq_one, inv_one]
  · have hs_le : ‖s - c‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  · simpa [Metric.mem_sphere, dist_eq_norm] using hz

private lemma analyticOrderAt_inv_canonicalFactor_self {c s : ℂ}
    (hs : s ∈ Metric.closedBall c 4) :
    analyticOrderAt (fun w ↦ (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹) s = 1 := by
  let d : ℂ → ℂ := fun w ↦ 25 - starRingEnd ℂ (s - c) * (w - c)
  have hd_an : AnalyticAt ℂ d s :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hd_ne : d s ≠ 0 := blaschkeDenom_ne_zero hs (Metric.closedBall_subset_ball (by norm_num) hs)
  have hg_an : AnalyticAt ℂ (fun w ↦ (5 : ℂ) / d w) s := analyticAt_const.div hd_an hd_ne
  have hfun : (fun w ↦ (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹) =
      (fun w ↦ w - s) * (fun w ↦ (5 : ℂ) / d w) := by
    funext w
    rw [inv_canonicalFactor_eq_div]
    simp only [d, Pi.mul_apply]
    ring
  rw [hfun, analyticOrderAt_mul (by fun_prop) hg_an, show analyticOrderAt (fun w : ℂ ↦ w - s) s =
    1 by simp, hg_an.analyticOrderAt_eq_zero.mpr (div_ne_zero (by norm_num) hd_ne), add_zero]

/-- On any connected finite nonempty metric graph, `G.secularDet` has finite analytic vanishing
order at every `z : ℂ`. -/
theorem analyticOrderAt_secularDet_ne_top [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (z : ℂ) :
    analyticOrderAt G.secularDet z ≠ ⊤ :=
  G.analyticOnNhd_secularDet.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ Complex.I) (Set.mem_univ z)
    (by simp [(G.analyticAt_secularDet Complex.I).analyticOrderAt_eq_zero.mpr
      (G.secularDet_ne_zero_of_im_pos hG (by simp))])

private lemma blaschkeProd_analytic_and_factor [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (x₀ : ℝ) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, z ∈ S ↔ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 4 ∧ G.secularDet z = 0) ∧
      AnalyticOnNhd ℂ g (Metric.ball ((x₀ : ℂ) + 2 * Complex.I) 6) ∧
      (∀ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 4, g z ≠ 0) ∧
      (∀ z ∈ Metric.ball ((x₀ : ℂ) + 2 * Complex.I) 6,
        G.secularDet z = g z * ∏ s ∈ S,
          (Complex.canonicalFactor 5 (s - ((x₀ : ℂ) + 2 * Complex.I))
              (z - ((x₀ : ℂ) + 2 * Complex.I)))⁻¹ ^
            analyticOrderNatAt G.secularDet s) := by
  classical
  let c : ℂ := (x₀ : ℂ) + 2 * Complex.I
  have hc_ne : G.secularDet c ≠ 0 := G.secularDet_ne_zero_of_im_pos hG (by simp [c])
  obtain ⟨S₀, hS₀, _⟩ :=
    (G.analyticOnNhd_secularDet.mono (Set.subset_univ (Metric.closedBall c 6)))
      |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        (Metric.mem_closedBall_self (by norm_num)) hc_ne
  let S : Finset ℂ := S₀.filter (fun z ↦ z ∈ Metric.closedBall c 4)
  have hS_iff : ∀ z, z ∈ S ↔ z ∈ Metric.closedBall c 4 ∧ G.secularDet z = 0 := fun z ↦ by
    simp only [S, Finset.mem_filter, hS₀]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨Metric.closedBall_subset_ball (by norm_num) h.1,
      h.2⟩, h.1⟩⟩
  have hS_cb : ∀ s ∈ S, s ∈ Metric.closedBall c 4 := fun s hs ↦ ((hS_iff s).mp hs).1
  let B : ℂ → ℂ := ∏ s ∈ S, fun z ↦
    (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^ analyticOrderNatAt G.secularDet s
  have hB_apply : ∀ z, B z =
      ∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^
        analyticOrderNatAt G.secularDet s := fun z ↦ by
    simp only [B, Finset.prod_apply]
  have hB_an : AnalyticOnNhd ℂ B (Metric.ball c 6) := fun z hz ↦
    Finset.analyticAt_prod S fun s hs ↦
      (analyticAt_inv_canonicalFactor (hS_cb s hs) hz).pow (analyticOrderNatAt G.secularDet s)
  have hB_ne_of_notMem : ∀ z ∈ Metric.ball c 6, z ∉ S → B z ≠ 0 := fun z hz hzS ↦ by
    rw [hB_apply]
    exact Finset.prod_ne_zero_iff.mpr fun s hs ↦
      pow_ne_zero _ (inv_canonicalFactor_ne_zero (hS_cb s hs) hz fun h ↦ hzS (h ▸ hs))
  have hB_ord_mem : ∀ s ∈ S, analyticOrderAt B s = (analyticOrderNatAt G.secularDet s : ℕ∞) := by
    intro s hs
    have hs_ball : s ∈ Metric.ball c 6 := Metric.closedBall_subset_ball (by norm_num) (hS_cb s hs)
    let bPow : ℂ → ℂ := fun w ↦
      (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹ ^ analyticOrderNatAt G.secularDet s
    let bRem : ℂ → ℂ := ∏ t ∈ S.erase s, fun w ↦
      (Complex.canonicalFactor 5 (t - c) (w - c))⁻¹ ^ analyticOrderNatAt G.secularDet t
    have hsplit : B = bPow * bRem := by
      funext w; simp only [B, bPow, bRem, Pi.mul_apply, Finset.prod_apply]
      exact (Finset.mul_prod_erase S _ hs).symm
    have hpow_an : AnalyticAt ℂ bPow s :=
      (analyticAt_inv_canonicalFactor (hS_cb s hs) hs_ball).pow _
    have hrem_an : AnalyticAt ℂ bRem s := Finset.analyticAt_prod (S.erase s) fun t ht ↦
      (analyticAt_inv_canonicalFactor (hS_cb t (Finset.mem_of_mem_erase ht)) hs_ball).pow _
    have hrem_ne : bRem s ≠ 0 := by
      simp only [bRem, Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr fun t ht ↦ pow_ne_zero _
        (inv_canonicalFactor_ne_zero (hS_cb t (Finset.mem_of_mem_erase ht)) hs_ball
          (Finset.ne_of_mem_erase ht).symm)
    rw [hsplit, analyticOrderAt_mul hpow_an hrem_an, hrem_an.analyticOrderAt_eq_zero.mpr hrem_ne,
      add_zero,
      show bPow = (fun w ↦ (Complex.canonicalFactor 5 (s - c) (w - c))⁻¹) ^
        analyticOrderNatAt G.secularDet s from rfl,
      analyticOrderAt_pow (analyticAt_inv_canonicalFactor (hS_cb s hs) hs_ball),
      analyticOrderAt_inv_canonicalFactor_self (hS_cb s hs)]
    simp
  let U : Set ℂ := Metric.ball c 6
  let q : ℂ → ℂ := fun z ↦ G.secularDet z / B z
  let g : ℂ → ℂ := toMeromorphicNFOn q U
  have hqm : MeromorphicOn q U :=
    (G.analyticOnNhd_secularDet.mono (Set.subset_univ _)).meromorphicOn.div hB_an.meromorphicOn
  have hgnf : MeromorphicNFOn g U := meromorphicNFOn_toMeromorphicNFOn q U
  have hg_an : AnalyticOnNhd ℂ g U := by
    intro z hz
    refine (hgnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz,
      fun_meromorphicOrderAt_div (G.analyticAt_secularDet z).meromorphicAt
        (hB_an z hz).meromorphicAt]
    by_cases hzS : z ∈ S
    · have h1 : meromorphicOrderAt G.secularDet z =
          (analyticOrderNatAt G.secularDet z : WithTop ℤ) := by
        rw [(G.analyticAt_secularDet z).meromorphicOrderAt_eq,
          ← Nat.cast_analyticOrderNatAt (analyticOrderAt_secularDet_ne_top hG z)]; rfl
      have h2 : meromorphicOrderAt B z = (analyticOrderNatAt G.secularDet z : WithTop ℤ) := by
        rw [(hB_an z hz).meromorphicOrderAt_eq, hB_ord_mem z hzS]; rfl
      rw [h1, h2]; simp
    · have hB0 : meromorphicOrderAt B z = 0 := by
        rw [(hB_an z hz).meromorphicOrderAt_eq,
          (hB_an z hz).analyticOrderAt_eq_zero.mpr (hB_ne_of_notMem z hz hzS)]; rfl
      rw [hB0, sub_zero, (G.analyticAt_secularDet z).meromorphicOrderAt_eq]; simp
  have hg_ne : ∀ z ∈ Metric.closedBall c 4, g z ≠ 0 := by
    intro z hz
    have hzU : z ∈ U := Metric.closedBall_subset_ball (by norm_num) hz
    by_cases hzS : z ∈ S
    · refine (hgnf hzU).meromorphicOrderAt_eq_zero_iff.mp ?_
      rw [meromorphicOrderAt_toMeromorphicNFOn hqm hzU,
        fun_meromorphicOrderAt_div (G.analyticAt_secularDet z).meromorphicAt
          (hB_an z hzU).meromorphicAt]
      have h1 : meromorphicOrderAt G.secularDet z =
          (analyticOrderNatAt G.secularDet z : WithTop ℤ) := by
        rw [(G.analyticAt_secularDet z).meromorphicOrderAt_eq,
          ← Nat.cast_analyticOrderNatAt (analyticOrderAt_secularDet_ne_top hG z)]; rfl
      have h2 : meromorphicOrderAt B z = (analyticOrderNatAt G.secularDet z : WithTop ℤ) := by
        rw [(hB_an z hzU).meromorphicOrderAt_eq, hB_ord_mem z hzS]; rfl
      rw [h1, h2]; simp
    · have hdet_ne : G.secularDet z ≠ 0 := fun h0 ↦ hzS ((hS_iff z).mpr ⟨hz, h0⟩)
      have hB_ne : B z ≠ 0 := hB_ne_of_notMem z hzU hzS
      have hgq : g z = q z := (((hg_an z hzU).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((G.analyticAt_secularDet z).div (hB_an z hzU) hB_ne).continuousAt).mp
          (hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hzU)).eq_of_nhds
      rw [hgq]
      exact div_ne_zero hdet_ne hB_ne
  have hfac : ∀ z ∈ U, G.secularDet z =
      g z * ∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^
        analyticOrderNatAt G.secularDet s := by
    intro z hz
    have hcU : c ∈ U := Metric.mem_ball_self (by norm_num)
    have hBc : B c ≠ 0 := hB_ne_of_notMem c hcU (fun hcS ↦ hc_ne ((hS_iff c).mp hcS).2)
    have hB_an_ne_top : analyticOrderAt B z ≠ ⊤ :=
      hB_an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c 6).isPreconnected hcU hz
        (by simp [(hB_an c hcU).analyticOrderAt_eq_zero.mpr hBc])
    have hB_ord_ne_top : meromorphicOrderAt B z ≠ ⊤ := by
      rw [(hB_an z hz).meromorphicOrderAt_eq]
      lift analyticOrderAt B z to ℕ using hB_an_ne_top with n
      simp
    have hB_ev : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hB_an z hz).meromorphicAt).mp
        hB_ord_ne_top
    have hev : G.secularDet =ᶠ[𝓝[≠] z] fun w ↦ g w * B w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hB_ev] with w hgw hBw
      have hgw' : g w = G.secularDet w / B w := hgw
      rw [hgw', div_mul_cancel₀ _ hBw]
    have heq := (((G.analyticAt_secularDet z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hg_an z hz).mul (hB_an z hz)).continuousAt).mp hev).eq_of_nhds
    rwa [← hB_apply z]
  exact ⟨S, g, hS_iff, hg_an, hg_ne, hfac⟩

private lemma blaschke_uniform_bounds [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ (N₀ : ℕ) (δ₂ M₇ : ℝ), 0 < δ₂ ∧ δ₂ ≤ M₇ ∧
      ∀ x₀ : ℝ, ∃ (S : Finset ℂ) (g : ℂ → ℂ),
        (∀ z, z ∈ S ↔ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 4 ∧
          G.secularDet z = 0) ∧
        (∑ z ∈ S, analyticOrderNatAt G.secularDet z) ≤ N₀ ∧
        AnalyticOnNhd ℂ g (Metric.ball ((x₀ : ℂ) + 2 * Complex.I) 6) ∧
        (∀ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 4, g z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 5, ‖g z‖ ≤ M₇) ∧
        δ₂ ≤ ‖g ((x₀ : ℂ) + 2 * Complex.I)‖ ∧
        (∀ z ∈ Metric.ball ((x₀ : ℂ) + 2 * Complex.I) 6,
          G.secularDet z = g z * ∏ s ∈ S,
            (Complex.canonicalFactor 5 (s - ((x₀ : ℂ) + 2 * Complex.I))
                (z - ((x₀ : ℂ) + 2 * Complex.I)))⁻¹ ^
              analyticOrderNatAt G.secularDet s) := by
  obtain ⟨M₇_raw, _, hM₇⟩ := G.norm_secularDet_le_of_abs_im_le 7
  obtain ⟨δ₂, hδ₂, hδ₂_ge⟩ := G.norm_secularDet_ge_of_im_ge hG zero_lt_two
  let M₇ : ℝ := max M₇_raw δ₂
  have hδ₂_M₇ : δ₂ ≤ M₇ := le_max_right _ _
  have htend : Tendsto (fun n : ℕ ↦ M₇ * (4 / 5 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
    simpa [Function.comp_def, mul_zero] using (h0.comp (tendsto_add_atTop_nat 1)).const_mul M₇
  obtain ⟨N₀, hN₀_lt⟩ := (htend.eventually (gt_mem_nhds hδ₂)).exists
  refine ⟨N₀, δ₂, M₇, hδ₂, hδ₂_M₇, fun x₀ ↦ ?_⟩
  let c : ℂ := (x₀ : ℂ) + 2 * Complex.I
  obtain ⟨S, g, hS_iff, hg_an, hg_ne, hfac⟩ := blaschkeProd_analytic_and_factor hG x₀
  have hS_cb : ∀ s ∈ S, s ∈ Metric.closedBall c 4 := fun s hs ↦ ((hS_iff s).mp hs).1
  have hg_cb5 : ∀ z ∈ Metric.closedBall c 5, ‖g z‖ ≤ M₇ := by
    have hdiff : DiffContOnCl ℂ g (Metric.ball c 5) :=
      ⟨(hg_an.mono (Metric.ball_subset_ball (by norm_num))).differentiableOn, by
        rw [closure_ball c (by norm_num)]
        exact (hg_an.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn⟩
    have hfront : ∀ z ∈ frontier (Metric.ball c 5), ‖g z‖ ≤ M₇ := by
      intro z hz
      have hz_sph : z ∈ Metric.sphere c 5 := Metric.frontier_ball_subset_sphere hz
      have hz_ball6 : z ∈ Metric.ball c 6 :=
        Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)) hz_sph
      have hz_im : |z.im| ≤ 7 := by
        have hz_dist : ‖z - c‖ = 5 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
        have him : |z.im - c.im| ≤ 5 := by
          calc |z.im - c.im| = |(z - c).im| := by simp
            _ ≤ ‖z - c‖ := Complex.abs_im_le_norm (z - c)
            _ = 5 := hz_dist
        have hcim : c.im = 2 := by simp [c]
        rw [hcim] at him
        exact abs_le.mpr ⟨by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩
      have hB_norm :
          ‖∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^
            analyticOrderNatAt G.secularDet s‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun s hs ↦ by
          rw [norm_pow, norm_inv_canonicalFactor_sphere (hS_cb s hs) hz_sph, one_pow]
      have hdet_norm := congrArg norm (hfac z hz_ball6)
      rw [norm_mul, hB_norm, mul_one] at hdet_norm
      rw [← hdet_norm]
      exact (hM₇ z hz_im).trans (le_max_left _ _)
    intro z hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront
      (by rwa [closure_ball c (by norm_num)])
  have hB_at_c :
      ‖∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ ^
          analyticOrderNatAt G.secularDet s‖ ≤
        (4 / 5 : ℝ) ^ (∑ z ∈ S, analyticOrderNatAt G.secularDet z) := by
    rw [norm_prod]
    calc ∏ s ∈ S,
            ‖(Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ ^
              analyticOrderNatAt G.secularDet s‖
        ≤ ∏ s ∈ S, (4 / 5 : ℝ) ^ analyticOrderNatAt G.secularDet s := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s hs ↦ ?_
          rw [norm_pow, inv_canonicalFactor_at_center, norm_div, show ‖(5 : ℂ)‖ = 5 by norm_num]
          have hsc : ‖c - s‖ ≤ 4 := by
            rw [norm_sub_rev]
            simpa [Metric.mem_closedBall, dist_eq_norm] using hS_cb s hs
          exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num)) (by linarith) _
      _ = (4 / 5 : ℝ) ^ (∑ z ∈ S, analyticOrderNatAt G.secularDet z) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hc_ge : δ₂ ≤ ‖g c‖ := by
    have hdet_ge : δ₂ ≤ ‖G.secularDet c‖ := hδ₂_ge c (by simp [c])
    have hdet_eq := hfac c (Metric.mem_ball_self (by norm_num))
    have hB_le :
        ‖∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ ^
          analyticOrderNatAt G.secularDet s‖ ≤ 1 :=
      hB_at_c.trans (pow_le_one₀ (by norm_num) (by norm_num))
    calc δ₂ ≤ ‖G.secularDet c‖ := hdet_ge
      _ = ‖g c‖ *
            ‖∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ ^
              analyticOrderNatAt G.secularDet s‖ := by
          rw [hdet_eq, norm_mul]
      _ ≤ ‖g c‖ := mul_le_of_le_one_right (norm_nonneg _) hB_le
  have hsum_le : (∑ z ∈ S, analyticOrderNatAt G.secularDet z) ≤ N₀ := by
    by_contra hlt
    push Not at hlt
    have hdet_ge : δ₂ ≤ ‖G.secularDet c‖ := hδ₂_ge c (by simp [c])
    have hdet_eq := hfac c (Metric.mem_ball_self (by norm_num))
    have hgc_le : ‖g c‖ ≤ M₇ := hg_cb5 c (Metric.mem_closedBall_self (by norm_num))
    have hpow_le : (4 / 5 : ℝ) ^ (∑ z ∈ S, analyticOrderNatAt G.secularDet z) ≤
        (4 / 5 : ℝ) ^ (N₀ + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    have hchain : δ₂ ≤ M₇ * (4 / 5 : ℝ) ^ (N₀ + 1) := by
      calc δ₂ ≤ ‖G.secularDet c‖ := hdet_ge
        _ = ‖g c‖ *
              ‖∏ s ∈ S, (Complex.canonicalFactor 5 (s - c) (c - c))⁻¹ ^
                analyticOrderNatAt G.secularDet s‖ := by
            rw [hdet_eq, norm_mul]
        _ ≤ M₇ * (4 / 5 : ℝ) ^ (∑ z ∈ S, analyticOrderNatAt G.secularDet z) :=
            mul_le_mul hgc_le hB_at_c (norm_nonneg _) (hδ₂.le.trans hδ₂_M₇)
        _ ≤ M₇ * (4 / 5 : ℝ) ^ (N₀ + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (hδ₂.le.trans hδ₂_M₇)
    linarith
  exact ⟨S, g, hS_iff, hsum_le, hg_an, hg_ne, hg_cb5, hc_ge, hfac⟩

/-- Uniform Blaschke bound on the total zero multiplicity of `G.secularDet` inside every
unit-shifted closed disk `Metric.closedBall (x₀ + 2 * I) 4`. -/
theorem secularDet_zero_count_band_le [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ N₀ : ℕ, ∀ x₀ : ℝ, ∃ S : Finset ℂ,
      (∀ z ∈ Metric.closedBall ((x₀ : ℂ) + 2 * Complex.I) 4, G.secularDet z = 0 → z ∈ S) ∧
        (∑ z ∈ S, analyticOrderNatAt G.secularDet z) ≤ N₀ := by
  obtain ⟨N₀, _, _, _, _, h⟩ := blaschke_uniform_bounds hG
  refine ⟨N₀, fun x₀ ↦ ?_⟩
  obtain ⟨S, _, hS_iff, hsum_le, _, _, _, _, _⟩ := h x₀
  exact ⟨S, fun z hz h0 ↦ (hS_iff z).mpr ⟨hz, h0⟩, hsum_le⟩

private lemma norm_logDeriv_inv_canonicalFactor_le {c s w : ℂ} (hs : s ∈ Metric.closedBall c 4)
    (hw : w ∈ Metric.closedBall c (7 / 2)) (hne : w ≠ s) :
    ‖logDeriv (fun z ↦ (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹) w‖ ≤ ‖w - s‖⁻¹ + 1 := by
  have hw_ball6 : w ∈ Metric.ball c 6 := Metric.closedBall_subset_ball (by norm_num) hw
  have hden_ne : 25 - starRingEnd ℂ (s - c) * (w - c) ≠ 0 := blaschkeDenom_ne_zero hs hw_ball6
  let num : ℂ → ℂ := fun z ↦ 5 * (z - s)
  let den : ℂ → ℂ := fun z ↦ 25 - starRingEnd ℂ (s - c) * (z - c)
  have hnum_diff : HasDerivAt num 5 w := by
    simpa [num] using ((hasDerivAt_id w).sub_const s).const_mul (5 : ℂ)
  have hden_diff : HasDerivAt den (-starRingEnd ℂ (s - c)) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ (s - c) * (z - c)) (starRingEnd ℂ (s - c)) w :=
      by simpa using ((hasDerivAt_id w).sub_const c).const_mul (starRingEnd ℂ (s - c))
    simpa [den] using h1.const_sub (25 : ℂ)
  have hnum_ne : num w ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have hfun : (fun z ↦ (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹) = num / den := by
    funext z; exact inv_canonicalFactor_eq_div c s z
  rw [hfun, logDeriv_div w hnum_ne hden_ne hnum_diff.differentiableAt hden_diff.differentiableAt,
    logDeriv_apply, logDeriv_apply, hnum_diff.deriv, hden_diff.deriv]
  have hsimp : (5 : ℂ) / num w - -starRingEnd ℂ (s - c) / den w =
      (w - s)⁻¹ + starRingEnd ℂ (s - c) / den w := by
    dsimp [num]; field_simp [sub_ne_zero.mpr hne, hden_ne]; ring
  rw [hsimp]
  have hs_le : ‖s - c‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hw_le : ‖w - c‖ ≤ 7 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hmul_le : ‖starRingEnd ℂ (s - c) * (w - c)‖ ≤ 14 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul hs_le hw_le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hden_ge : 11 ≤ ‖den w‖ := by
    have hrev := norm_add_le (den w) (starRingEnd ℂ (s - c) * (w - c))
    rw [show den w + starRingEnd ℂ (s - c) * (w - c) = 25 by dsimp [den]; ring,
      show ‖(25 : ℂ)‖ = 25 by norm_num] at hrev
    linarith
  have hterm_le : ‖starRingEnd ℂ (s - c) / den w‖ ≤ 1 := by
    rw [norm_div, Complex.norm_conj]
    exact div_le_one_of_le₀ (hs_le.trans (by linarith)) (norm_nonneg _)
  calc ‖(w - s)⁻¹ + starRingEnd ℂ (s - c) / den w‖
      ≤ ‖(w - s)⁻¹‖ + ‖starRingEnd ℂ (s - c) / den w‖ := norm_add_le _ _
    _ ≤ ‖w - s‖⁻¹ + 1 := by rw [norm_inv]; linarith

private lemma exists_pigeonhole_x (S : Finset ℂ) (N₀ : ℕ) (hcard : S.card ≤ N₀) (x₀ : ℝ) :
    ∃ x ∈ Set.Icc x₀ (x₀ + 1), ∀ s ∈ S, (1 : ℝ) / (2 * (N₀ + 1 : ℝ)) ≤ |x - s.re| := by
  let p : Fin (N₀ + 1) → ℝ := fun j ↦ x₀ + (2 * (j : ℝ) + 1) / (2 * (N₀ + 1 : ℝ))
  have hp_mem : ∀ j : Fin (N₀ + 1), p j ∈ Set.Icc x₀ (x₀ + 1) := fun j ↦ by
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj_le : (j : ℝ) ≤ N₀ := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hden : (0 : ℝ) < 2 * (N₀ + 1 : ℝ) := by positivity
    exact ⟨by dsimp [p]; linarith [div_nonneg (by linarith : 0 ≤ 2 * (j : ℝ) + 1) hden.le],
      by dsimp [p]; linarith [(div_le_one hden).mpr (by linarith : 2 * (j : ℝ) + 1 ≤ _)]⟩
  have hp_sep : ∀ j k : Fin (N₀ + 1), j ≠ k → (1 : ℝ) / (N₀ + 1 : ℝ) ≤ |p j - p k| := by
    intro j k hjk
    have hjk_val : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
    have hdiff : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      rcases lt_or_gt_of_ne hjk_val with hlt | hgt
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hden : (0 : ℝ) < (N₀ + 1 : ℝ) := by positivity
    have heq : |p j - p k| = |(j : ℝ) - k| / (N₀ + 1 : ℝ) := by
      rw [show p j - p k = ((j : ℝ) - k) / (N₀ + 1 : ℝ) by
        dsimp [p]; field_simp [hden.ne']; ring, abs_div, abs_of_pos hden]
    rw [heq]
    exact div_le_div_of_nonneg_right hdiff hden.le
  by_contra hnone
  push Not at hnone
  choose f hfS hflt using fun j ↦ hnone (p j) (hp_mem j)
  have hf_inj : Function.Injective (fun j : Fin (N₀ + 1) ↦ (⟨f j, hfS j⟩ : S)) := by
    intro j k hjk
    have heq : f j = f k := congrArg Subtype.val hjk
    by_contra hne
    have hsep := hp_sep j k hne
    have htri : |p j - p k| ≤ |p j - (f j).re| + |p k - (f k).re| := by
      calc |p j - p k| = |(p j - (f j).re) - (p k - (f k).re)| := by rw [heq]; ring_nf
        _ ≤ |p j - (f j).re| + |p k - (f k).re| := abs_sub _ _
    have h1 := hflt j; have h2 := hflt k
    have hden : (0 : ℝ) < (N₀ + 1 : ℝ) := by positivity
    have hsum : (1 : ℝ) / (2 * (N₀ + 1 : ℝ)) + 1 / (2 * (N₀ + 1 : ℝ)) = 1 / (N₀ + 1 : ℝ) := by
      field_simp [hden.ne']; ring
    linarith
  have hle := Fintype.card_le_of_injective _ hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

/-- Uniform vertical-line strip bound on `G.logSecular`: there exists `C ≥ 0` such that every
unit horizontal interval `[x₀, x₀ + 1]` contains an abscissa `x` on whose vertical line
`x + y * I` `G.secularDet` never vanishes and `‖G.logSecular (x + y * I)‖ ≤ C` for all
`y : ℝ`. -/
theorem norm_logSecular_strip_bound_exists [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ : ℝ, ∃ x : ℝ, x ∈ Set.Icc x₀ (x₀ + 1) ∧
      (∀ y : ℝ, G.secularDet ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) ∧
        (∀ y : ℝ, ‖G.logSecular ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C) := by
  obtain ⟨N₀, δ₂, M₇, hδ₂, hδ₂_M₇, hblaschke⟩ := blaschke_uniform_bounds hG
  obtain ⟨C₁, hC₁, hlog_im⟩ := G.norm_logSecular_le_of_im_ge hG zero_lt_one
  let C_g : ℝ := 120 * Real.log (M₇ / δ₂)
  let C_strip : ℝ := G.totalLen + C_g + (N₀ : ℝ) * (2 * (N₀ + 1 : ℝ) + 1)
  refine ⟨max C₁ C_strip, le_max_of_le_left hC₁, fun x₀ ↦ ?_⟩
  let c : ℂ := (x₀ : ℂ) + 2 * Complex.I
  obtain ⟨S, g, hS_iff, hsum_le, hg_an, hg_ne, hg_cb5, hgc_ge, hfac⟩ := hblaschke x₀
  have hS_cb : ∀ s ∈ S, s ∈ Metric.closedBall c 4 := fun s hs ↦ ((hS_iff s).mp hs).1
  have hS_card : S.card ≤ N₀ := by
    refine le_trans ?_ hsum_le
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun s hs ↦ Nat.pos_of_ne_zero fun hord0 ↦ ?_
    have hat : analyticOrderAt G.secularDet s = 0 := by
      rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_secularDet_ne_top hG s), hord0]; rfl
    exact ((G.analyticAt_secularDet s).analyticOrderAt_eq_zero.mp hat) ((hS_iff s).mp hs).2
  obtain ⟨x, hx_mem, hx_sep⟩ := exists_pigeonhole_x S N₀ hS_card x₀
  have hg_logDeriv : ∀ w ∈ Metric.closedBall c (7 / 2), ‖logDeriv g w‖ ≤ C_g := by
    intro w hw
    have hw_le : ‖w - c‖ ≤ 7 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hdg : DifferentiableOn ℂ g (Metric.ball c 4) :=
      (hg_an.mono (Metric.ball_subset_ball (by norm_num))).differentiableOn
    have hg0 : ∀ u ∈ Metric.ball c 4, g u ≠ 0 := fun u hu ↦
      hg_ne u (Metric.ball_subset_closedBall hu)
    have hM : ∀ u ∈ Metric.ball c 4, ‖g u‖ ≤ (M₇ / δ₂) * ‖g c‖ := fun u hu ↦ by
      have hu5 : u ∈ Metric.closedBall c 5 :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num))) hu
      have h1 : ‖g u‖ ≤ M₇ := hg_cb5 u hu5
      have h2 : M₇ = (M₇ / δ₂) * δ₂ := (div_mul_cancel₀ M₇ hδ₂.ne').symm
      calc ‖g u‖ ≤ (M₇ / δ₂) * δ₂ := h2 ▸ h1
        _ ≤ (M₇ / δ₂) * ‖g c‖ :=
          mul_le_mul_of_nonneg_left hgc_ge (div_nonneg (hδ₂.le.trans hδ₂_M₇) hδ₂.le)
    have hbound := Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul hdg hg0 hM
      (lt_of_le_of_lt hw_le (by norm_num))
    have hlog_nn : 0 ≤ Real.log (M₇ / δ₂) := Real.log_nonneg ((one_le_div hδ₂).mpr hδ₂_M₇)
    have hcoef : 4 * (4 + ‖w - c‖) / (4 - ‖w - c‖) ^ 2 ≤ 120 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoef hlog_nn)
  refine ⟨x, hx_mem, fun y ↦ ?_, fun y ↦ ?_⟩
  · by_cases hy : y = 0
    · subst hy; intro h0
      have hw_cb : ((x : ℂ) + (0 : ℂ) * Complex.I) ∈ Metric.closedBall c 4 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : ((x : ℂ) + (0 : ℂ) * Complex.I) - c =
            ((x - x₀ : ℝ) : ℂ) - 2 * Complex.I := by dsimp [c]; push_cast; ring
        have hxx0 : |x - x₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
        calc ‖((x : ℂ) + (0 : ℂ) * Complex.I) - c‖
            ≤ ‖((x - x₀ : ℝ) : ℂ)‖ + ‖2 * Complex.I‖ := by rw [hdiff]; exact norm_sub_le _ _
          _ = |x - x₀| + 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I]; norm_num
          _ ≤ 4 := by linarith
      have hsep := hx_sep _ ((hS_iff _).mpr ⟨hw_cb, h0⟩)
      rw [show ((x : ℂ) + (0 : ℂ) * Complex.I).re = x by simp, sub_self, abs_zero] at hsep
      linarith [show (0 : ℝ) < 1 / (2 * (N₀ + 1 : ℝ)) by positivity]
    · exact G.secularDet_ne_zero_of_im_ne_zero hG (by simpa using hy)
  · by_cases hy1 : 1 ≤ |y|
    · rcases le_abs.mp hy1 with hy_pos | hy_neg
      · exact (hlog_im _ (by simpa using hy_pos)).trans (le_max_left _ _)
      · have him_ne : ((x : ℂ) + (y : ℂ) * Complex.I).im ≠ 0 := by simp; linarith
        have hneg_eq := G.logSecular_neg_of_im_ne_zero hG him_ne
        rw [show ‖G.logSecular ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
            ‖G.logSecular (-((x : ℂ) + (y : ℂ) * Complex.I))‖ by rw [hneg_eq, norm_neg]]
        exact (hlog_im _ (by simp; linarith)).trans (le_max_left _ _)
    · push Not at hy1
      let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hw_cb35 : w ∈ Metric.closedBall c (7 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hxx0 : |x - x₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
        have hy_abs : |y - 2| ≤ 3 :=
          abs_le.mpr ⟨by linarith [(abs_lt.mp hy1).1], by linarith [(abs_lt.mp hy1).2]⟩
        have hsq : ‖w - c‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            show (w - c).re = x - x₀ by simp [w, c], show (w - c).im = y - 2 by simp [w, c],
            ← sq, ← sq, ← sq_abs (x - x₀), ← sq_abs (y - 2)]
          nlinarith [abs_nonneg (x - x₀), abs_nonneg (y - 2)]
        exact le_of_sq_le_sq hsq (by norm_num)
      have hw_ball6 : w ∈ Metric.ball c 6 := Metric.closedBall_subset_ball (by norm_num) hw_cb35
      have hw_cb4 : w ∈ Metric.closedBall c 4 :=
        Metric.closedBall_subset_closedBall (by norm_num) hw_cb35
      have hw_not_mem : w ∉ S := fun hwS ↦ by
        have hsep := hx_sep w hwS
        rw [show w.re = x by simp [w], sub_self, abs_zero] at hsep
        linarith [show (0 : ℝ) < 1 / (2 * (N₀ + 1 : ℝ)) by positivity]
      let B : ℂ → ℂ := ∏ s ∈ S, fun z ↦
        (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^ analyticOrderNatAt G.secularDet s
      have hev_eq : G.secularDet =ᶠ[𝓝 w] fun z ↦ g z * B z := by
        filter_upwards [isOpen_ball.mem_nhds hw_ball6] with z hz
        simpa only [B, Finset.prod_apply] using hfac z hz
      have hB_ne : B w ≠ 0 := by
        simp only [B, Finset.prod_apply]
        exact Finset.prod_ne_zero_iff.mpr fun s hs ↦ pow_ne_zero _
          (inv_canonicalFactor_ne_zero (hS_cb s hs) hw_ball6 fun h ↦ hw_not_mem (h ▸ hs))
      have hlog_mul : logDeriv G.secularDet w = logDeriv g w + logDeriv B w := by
        rw [(logDeriv_congr_nhds hev_eq).eq_of_nhds]
        exact logDeriv_fun_mul w (hg_ne w hw_cb4) hB_ne (hg_an w hw_ball6).differentiableAt
          (Finset.analyticAt_prod S fun s hs ↦
            (analyticAt_inv_canonicalFactor (hS_cb s hs) hw_ball6).pow _).differentiableAt
      have hlog_B : logDeriv B w =
          ∑ s ∈ S, (analyticOrderNatAt G.secularDet s : ℂ) *
            logDeriv (fun z ↦ (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹) w := by
        have hB_eq : B =
            ∏ s ∈ S, fun z ↦
              (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹ ^
                analyticOrderNatAt G.secularDet s := rfl
        rw [hB_eq, logDeriv_prod]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          exact logDeriv_fun_pow
            (analyticAt_inv_canonicalFactor (hS_cb s hs) hw_ball6).differentiableAt _
        · exact fun s hs ↦ pow_ne_zero _
            (inv_canonicalFactor_ne_zero (hS_cb s hs) hw_ball6 fun h ↦ hw_not_mem (h ▸ hs))
        · exact fun s hs ↦
            ((analyticAt_inv_canonicalFactor (hS_cb s hs) hw_ball6).pow _).differentiableAt
      have hlog_B_norm : ‖logDeriv B w‖ ≤ (N₀ : ℝ) * (2 * (N₀ + 1 : ℝ) + 1) := by
        rw [hlog_B]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ s ∈ S, ‖(analyticOrderNatAt G.secularDet s : ℂ) *
                logDeriv (fun z ↦ (Complex.canonicalFactor 5 (s - c) (z - c))⁻¹) w‖
            ≤ ∑ s ∈ S, (analyticOrderNatAt G.secularDet s : ℝ) * (2 * (N₀ + 1 : ℝ) + 1) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              rw [norm_mul, Complex.norm_natCast]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hne : w ≠ s := fun h ↦ hw_not_mem (h ▸ hs)
              have hbf_le := norm_logDeriv_inv_canonicalFactor_le (hS_cb s hs) hw_cb35 hne
              have hre_le : (1 : ℝ) / (2 * (N₀ + 1 : ℝ)) ≤ ‖w - s‖ :=
                (hx_sep s hs).trans ((show (w - s).re = x - s.re by simp [w]) ▸
                  Complex.abs_re_le_norm (w - s))
              have hinv_le : ‖w - s‖⁻¹ ≤ 2 * (N₀ + 1 : ℝ) := by
                rw [inv_le_comm₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)]
                simpa [one_div] using hre_le
              linarith
          _ = (∑ s ∈ S, (analyticOrderNatAt G.secularDet s : ℝ)) * (2 * (N₀ + 1 : ℝ) + 1) := by
              rw [Finset.sum_mul]
          _ ≤ (N₀ : ℝ) * (2 * (N₀ + 1 : ℝ) + 1) := by gcongr; exact_mod_cast hsum_le
      have hlogSec_norm : ‖G.logSecular w‖ ≤ C_strip := by
        rw [G.logSecular_def w]
        calc ‖(G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet w‖
            ≤ ‖(G.totalLen : ℂ)‖ + ‖Complex.I * logDeriv G.secularDet w‖ := norm_add_le _ _
          _ = G.totalLen + ‖logDeriv G.secularDet w‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg G.totalLen_nonneg, norm_mul,
                Complex.norm_I, one_mul]
          _ ≤ G.totalLen + (‖logDeriv g w‖ + ‖logDeriv B w‖) := by
              rw [hlog_mul]; gcongr; exact norm_add_le _ _
          _ ≤ G.totalLen + (C_g + (N₀ : ℝ) * (2 * (N₀ + 1 : ℝ) + 1)) := by
              gcongr; exact hg_logDeriv w hw_cb35
          _ = C_strip := by dsimp [C_strip]; ring
      exact hlogSec_norm.trans (le_max_right _ _)

end BlaschkeAndStripBound

section ZeroSummability

variable {V BEdge : Type*}

/-- Symmetry of the analytic vanishing order of `G.secularDet` under `z ↦ -z`. -/
theorem analyticOrderNatAt_secularDet_neg [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (z : ℂ) :
    analyticOrderNatAt G.secularDet (-z) = analyticOrderNatAt G.secularDet z := by
  let φ : ℂ → ℂ := fun w ↦
    G.scatteringMatrix.det * Complex.exp (-2 * Complex.I * w * (G.totalLen : ℂ))
  have hfun : (fun w : ℂ ↦ G.secularDet (-w)) = φ * G.secularDet := by
    funext w
    simp only [φ, Pi.mul_apply]
    rw [G.secularDet_neg hG w]
  have hφ_an : AnalyticAt ℂ φ z := by fun_prop
  have hφ_ne : φ z ≠ 0 :=
    mul_ne_zero (det_scatteringMatrix_ne_zero hG) (Complex.exp_ne_zero _)
  have hcomp :
      analyticOrderAt (fun w : ℂ ↦ G.secularDet (-w)) z = analyticOrderAt G.secularDet (-z) := by
    have h1 := AnalyticAt.analyticOrderAt_comp (G.analyticAt_secularDet (-z))
      (analyticAt_id.neg : AnalyticAt ℂ (fun w : ℂ ↦ -w) z)
    have hlin : analyticOrderAt (fun w : ℂ ↦ -w - (-z)) z = 1 := by
      have hneg : (fun w : ℂ ↦ -w - (-z)) = -(fun w : ℂ ↦ w - z) := by
        funext w
        simp only [Pi.neg_apply]
        ring
      rw [hneg, analyticOrderAt_neg]
      simp
    rw [Function.comp_def] at h1
    rw [h1, hlin, mul_one]
  have hord : analyticOrderAt G.secularDet (-z) = analyticOrderAt G.secularDet z := by
    rw [← hcomp, hfun, analyticOrderAt_mul hφ_an (G.analyticAt_secularDet z),
      hφ_an.analyticOrderAt_eq_zero.mpr hφ_ne, zero_add]
  simp [analyticOrderNatAt, hord]

private lemma summable_inv_one_add_nat_sq :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) := by
  have hpow : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hzero : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hpow.add hzero)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    simp only [hn.ne', ↓reduceIte, add_zero, one_div]
    exact inv_anti₀ (by positivity) (by linarith)

private lemma secularDet_real_zero_mem_closedBall (_G : MetricGraph V BEdge Empty) (n : ℕ)
    {r : ℝ} (hr0 : (n : ℝ) ≤ r) (hr1 : r ≤ (n : ℝ) + 1) :
    (r : ℂ) ∈ Metric.closedBall ((n : ℂ) + 2 * Complex.I) 4 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖(r : ℂ) - ((n : ℂ) + 2 * Complex.I)‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, add_re, natCast_re, mul_re, re_ofNat, I_re, mul_zero,
      im_ofNat, I_im, mul_one, sub_zero, add_zero, sub_im, ofReal_im, add_im, natCast_im,
      mul_im, zero_add, zero_sub]
    nlinarith
  exact le_of_sq_le_sq hsq (by norm_num)

/-- The sequence `(analyticOrderNatAt G.secularDet r) / (1 + r ^ 2)` is summable over all
positive real zeros `r > 0` of `G.secularDet`. -/
theorem summable_analyticOrderNatAt_secularDet_inv_sq [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    Summable (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
      (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (1 + r.val ^ 2)⁻¹) := by
  classical
  obtain ⟨N₀, hband⟩ := secularDet_zero_count_band_le hG
  let f : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } → ℝ := fun r ↦
    (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (1 + r.val ^ 2)⁻¹
  refine summable_of_sum_le (fun _ ↦ by positivity)
    (c := (N₀ : ℝ) * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹) fun F ↦ ?_
  let M : ℕ := F.sup (fun r ↦ ⌊r.val⌋₊)
  have hF_part : ∑ r ∈ F, f r =
      ∑ n ∈ Finset.range (M + 1), ∑ r ∈ F.filter (fun r ↦ ⌊r.val⌋₊ = n), f r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.range (M + 1))
      (g := fun r ↦ ⌊r.val⌋₊)]
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun r ↦ ⌊r.val⌋₊) hr))
  rw [hF_part]
  have hn_le : ∀ n ∈ Finset.range (M + 1),
      ∑ r ∈ F.filter (fun r ↦ ⌊r.val⌋₊ = n), f r ≤ (N₀ : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ := by
    intro n _
    obtain ⟨S, hS_mem, hS_sum⟩ := hband (n : ℝ)
    let Fn := F.filter (fun r ↦ ⌊r.val⌋₊ = n)
    have hFn_inv : ∀ r ∈ Fn, (1 + r.val ^ 2)⁻¹ ≤ (1 + (n : ℝ) ^ 2)⁻¹ := by
      intro r hr
      have hnr : (n : ℝ) ≤ r.val := (Finset.mem_filter.mp hr).2 ▸ Nat.floor_le r.property.1.le
      refine inv_anti₀ (by positivity) ?_
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hFn_sub : Fn.image (fun r ↦ (r.val : ℂ)) ⊆ S := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
      have hfl : ⌊r.val⌋₊ = n := (Finset.mem_filter.mp hr).2
      have hnr : (n : ℝ) ≤ r.val := hfl ▸ Nat.floor_le r.property.1.le
      have hr1 : r.val < (n : ℝ) + 1 := by simpa [hfl] using Nat.lt_floor_add_one r.val
      exact hS_mem _ (secularDet_real_zero_mem_closedBall G n hnr hr1.le) r.property.2
    have hinj : Function.Injective
        (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦ (r.val : ℂ)) :=
      fun _ _ hab ↦ Subtype.ext (Complex.ofReal_injective hab)
    have hsum_ord :
        (∑ r ∈ Fn, (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ)) ≤ (N₀ : ℝ) := by
      calc ∑ r ∈ Fn, (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ)
          = ∑ z ∈ Fn.image (fun r ↦ (r.val : ℂ)), (analyticOrderNatAt G.secularDet z : ℝ) := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        _ ≤ ∑ z ∈ S, (analyticOrderNatAt G.secularDet z : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hFn_sub (fun _ _ _ ↦ by positivity)
        _ ≤ (N₀ : ℝ) := by exact_mod_cast hS_sum
    calc ∑ r ∈ Fn, f r
        ≤ ∑ r ∈ Fn, (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hFn_inv r hr) (by positivity)
      _ = (∑ r ∈ Fn, (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ)) * (1 + (n : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_mul]
      _ ≤ (N₀ : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hsum_ord (by positivity)
  calc ∑ n ∈ Finset.range (M + 1), ∑ r ∈ F.filter (fun r ↦ ⌊r.val⌋₊ = n), f r
      ≤ ∑ n ∈ Finset.range (M + 1), (N₀ : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hn_le
    _ = (N₀ : ℝ) * ∑ n ∈ Finset.range (M + 1), (1 + (n : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (N₀ : ℝ) * ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (summable_inv_one_add_nat_sq.sum_le_tsum _ fun _ _ ↦ by positivity)
          (Nat.cast_nonneg N₀)

/-- Countability of the subtype of positive real zeros of `G.secularDet`. -/
theorem countable_secularDet_pos_zeros [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    Countable { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } := by
  have hsum := summable_analyticOrderNatAt_secularDet_inv_sq hG
  have hsupp : Function.support (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
      (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (1 + r.val ^ 2)⁻¹) = Set.univ := by
    ext r
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, mul_eq_zero,
      Nat.cast_eq_zero, inv_eq_zero, not_or]
    refine ⟨?_, by positivity⟩
    intro hord
    have hat : analyticOrderAt G.secularDet (r.val : ℂ) = 0 := by
      rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_secularDet_ne_top hG _), hord]
      rfl
    exact ((G.analyticAt_secularDet _).analyticOrderAt_eq_zero.mp hat) r.property.2
  have hc := hsum.countable_support
  rw [hsupp] at hc
  exact Set.countable_univ_iff.mp hc

end ZeroSummability

end MetricGraph
