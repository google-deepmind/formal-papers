module

public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Uniform.Rpow

/-!
# Uniform Convexity Characterizations, Schu's Lemma, and Xu's Inequality

This module develops foundational tools on uniformly convex real normed spaces for fixed-point
iteration and nonexpansive-mapping theory:

- **Clarkson midpoint characterization**: `uniformConvexSpace_iff_exists_midpoint_lt` characterizes
  `UniformConvexSpace E` via strict midpoint contraction on separated pairs in the closed unit ball
  over separations $\varepsilon \in (0, 2]$, and `exists_forall_closed_ball_combo_le_one_sub_Icc`
  gives a uniform-in-interval closed-ball bound for $(1 - q) u + q v$ across $q \in [p, r] \subset
  (0, 1)$.
- **Schu's lemma (1991)**: `tendsto_norm_sub_zero_of_uniformConvexSpace` and
  `tendsto_sub_zero_of_uniformConvexSpace` show that if $(q_n)$ lies in a compact subinterval
  $[p, r] \subset (0, 1)$, $(s_n)$ and $(t_n)$ are eventually bounded above with
  $\limsup \|s_n\| \le g$ and $\limsup \|t_n\| \le g$, and $\|q_n s_n + (1 - q_n) t_n\| \to g$,
  then $\|s_n - t_n\| \to 0$. Explicit sharpness witnesses establish that the `IsBoundedUnder`
  limsup guards, the uniform subinterval $[p, r] \subset (0, 1)$, and uniform convexity cannot be
  dropped.
- **Xu's inequality (1991)**: defines `xuWeight` ($W_p(t) = t (1 - t)^p + t^p (1 - t)$) with full
  API and establishes `uniformConvexSpace_iff_exists_convex_strictMono_rpow` (in both directions),
  `UniformConvexSpace.exists_convex_strictMono_rpow`, and
  `tendsto_zero_of_tendsto_strictMonoOn_zero`, alongside a quadratic base-case witness on
  $\mathbb{R}$ and a sharpness counterexample on `Fin 2 → ℝ`.

## Main declarations

- `uniformConvexSpace_iff_exists_midpoint_lt`, `exists_forall_closed_ball_combo_le_one_sub_Icc`
- `tendsto_norm_sub_zero_of_uniformConvexSpace`, `tendsto_sub_zero_of_uniformConvexSpace`,
  `not_tendsto_norm_sub_zero_without_isBoundedUnder`,
  `not_tendsto_norm_sub_zero_without_uniform_Icc`, `not_tendsto_norm_sub_zero_pi_fin_two`
- `xuWeight`, `xuWeight_def`, `xuWeight_symm`, `xuWeight_nonneg`, `xuWeight_pos`, `xuWeight_two`,
  `xuWeight_zero_right`, `xuWeight_one_right`, `xuWeight_half`, `xuWeight_ge_of_mem_Icc`,
  `xuWeight_le_two_mul_min`, `tendsto_zero_of_tendsto_strictMonoOn_zero`,
  `UniformConvexSpace.exists_convex_strictMono_rpow`,
  `uniformConvexSpace_iff_exists_convex_strictMono_rpow`, `xuInequality_real_sq`,
  `exists_convex_strictMono_rpow_real_two`, `not_exists_convex_strictMono_rpow_pi_fin_two`

## Source correspondence

- Clarkson (1936), *Uniformly convex spaces*: `uniformConvexSpace_iff_exists_midpoint_lt`,
  `exists_forall_closed_ball_combo_le_one_sub_Icc` (complementing
  `PaperLib.Analysis.FixedPoint.BrowderGohdeKirk`).
- Schu (1991), *Weak and strong convergence to fixed points of asymptotically nonexpansive
  mappings*: `tendsto_norm_sub_zero_of_uniformConvexSpace`,
  `tendsto_sub_zero_of_uniformConvexSpace`.
- Xu (1991), *Inequalities in Banach spaces with applications*: `xuWeight`,
  `UniformConvexSpace.exists_convex_strictMono_rpow`,
  `uniformConvexSpace_iff_exists_convex_strictMono_rpow`.

## References

* Nida Izhar Mallick, Izhar Uddin, *A simpler and more efficient fixed point iterative scheme*,
  arXiv:2601.05731 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

section ClarksonMidpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Clarkson's midpoint characterization of uniform convexity**: a real normed space $E$ is
uniformly convex if and only if for every $\varepsilon \in (0, 2]$, there exists $\delta > 0$ such
that $\|s\| \le 1$, $\|t\| \le 1$, and $\varepsilon \le \|s - t\|$ imply
$\|\frac{1}{2}(s + t)\| < 1 - \delta$. -/
theorem uniformConvexSpace_iff_exists_midpoint_lt :
    UniformConvexSpace E ↔
      ∀ ε ∈ Ioc (0 : ℝ) 2, ∃ δ > 0,
        ∀ ⦃s t : E⦄, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → ε ≤ ‖s - t‖ → ‖(2 : ℝ)⁻¹ • (s + t)‖ < 1 - δ := by
  constructor
  · intro _ ε hε
    obtain ⟨δ₀, hδ₀, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε.1
    refine ⟨δ₀ / 4, by positivity, fun s t hs ht hst ↦ ?_⟩
    rw [norm_smul_of_nonneg (by positivity)]
    linarith [huc hs ht hst]
  · intro hmid
    refine ⟨fun ε hε ↦ ?_⟩
    by_cases hε2 : ε ≤ 2
    · obtain ⟨δ, hδ, h⟩ := hmid ε ⟨hε, hε2⟩
      refine ⟨2 * δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
      have hlt := h hx.le hy.le hxy
      rw [norm_smul_of_nonneg (by positivity)] at hlt
      linarith
    · refine ⟨1, one_pos, fun x hx y hy hxy ↦ ?_⟩
      exfalso
      exact hε2 (hxy.trans ((norm_sub_le x y).trans (by linarith)))

/-- Uniform-in-interval closed-ball convex-combination estimate in a uniformly convex real normed
space $E$: for every $p > 0$, $r < 1$, and $\varepsilon > 0$, there exists $\delta \in (0, 1)$
such that $\|(1 - q) u + q v\| \le 1 - \delta$ for all $q \in [p, r]$ and all $u, v \in E$ with
$\|u\| \le 1$, $\|v\| \le 1$, and $\varepsilon \le \|u - v\|$. -/
theorem exists_forall_closed_ball_combo_le_one_sub_Icc [UniformConvexSpace E]
    {p r : ℝ} (hp : 0 < p) (hr : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃q : ℝ⦄, q ∈ Icc p r →
        ∀ ⦃u v : E⦄, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ → ‖(1 - q) • u + q • v‖ ≤ 1 - δ := by
  obtain ⟨δ₀, hδ₀, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  set δ : ℝ := min (1 / 2) (min p (1 - r) * δ₀)
  have hδ_pos : 0 < δ := lt_min (by positivity) (mul_pos (lt_min hp (sub_pos.mpr hr)) hδ₀)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_mul : δ ≤ min p (1 - r) * δ₀ := min_le_right _ _
  refine ⟨δ, ⟨hδ_pos, hδ_lt_one⟩, fun q hq u v hu hv huv ↦ ?_⟩
  have hsum : ‖u + v‖ ≤ 2 - δ₀ := huc hu hv huv
  have hq0 : 0 < q := hp.trans_le hq.1
  have hq1 : q < 1 := hq.2.trans_lt hr
  rcases le_total q (1 / 2) with hq_half | hq_half
  · rw [show (1 - q) • u + q • v = (1 - 2 * q) • u + q • (u + v) by
      rw [smul_add, ← add_assoc, ← add_smul]; congr 2; ring]
    have hq_min : min p (1 - r) * δ₀ ≤ q * δ₀ :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hq.1) hδ₀.le
    calc ‖(1 - 2 * q) • u + q • (u + v)‖
        ≤ ‖(1 - 2 * q) • u‖ + ‖q • (u + v)‖ := norm_add_le _ _
      _ = (1 - 2 * q) * ‖u‖ + q * ‖u + v‖ := by
          rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg hq0.le]
      _ ≤ (1 - 2 * q) * 1 + q * (2 - δ₀) := by gcongr; linarith
      _ = 1 - q * δ₀ := by ring
      _ ≤ 1 - δ := by linarith
  · rw [show (1 - q) • u + q • v = (1 - q) • (u + v) + (2 * q - 1) • v by
      rw [smul_add, add_assoc, ← add_smul]; congr 2; ring]
    have h1q_min : min p (1 - r) * δ₀ ≤ (1 - q) * δ₀ :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith [hq.2])) hδ₀.le
    calc ‖(1 - q) • (u + v) + (2 * q - 1) • v‖
        ≤ ‖(1 - q) • (u + v)‖ + ‖(2 * q - 1) • v‖ := norm_add_le _ _
      _ = (1 - q) * ‖u + v‖ + (2 * q - 1) * ‖v‖ := by
          rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg (by linarith)]
      _ ≤ (1 - q) * (2 - δ₀) + (2 * q - 1) * 1 := by gcongr; linarith
      _ = 1 - (1 - q) * δ₀ := by ring
      _ ≤ 1 - δ := by linarith

end ClarksonMidpoint

section SchusLemma

/-- **Schu's Lemma (1991, norm form)**: in a uniformly convex real normed space $E$, if
$(q_n)_{n \in \mathbb{N}}$ takes values in $[p, r] \subset (0, 1)$, $(s_n)$ and $(t_n)$ have
bounded-above norm tails with $\limsup \|s_n\| \le g$ and $\limsup \|t_n\| \le g$ ($g \ge 0$), and
$\|q_n s_n + (1 - q_n) t_n\| \to g$, then $\|s_n - t_n\| \to 0$. -/
theorem tendsto_norm_sub_zero_of_uniformConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {q : ℕ → ℝ} {p r : ℝ} (hp : 0 < p) (hr : r < 1) (hq : ∀ n, q n ∈ Icc p r)
    {s t : ℕ → E}
    (hs_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖s n‖))
    (ht_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖t n‖))
    {g : ℝ} (hg : 0 ≤ g)
    (hs : limsup (fun n ↦ ‖s n‖) atTop ≤ g)
    (ht : limsup (fun n ↦ ‖t n‖) atTop ≤ g)
    (hlim : Tendsto (fun n ↦ ‖q n • s n + (1 - q n) • t n‖) atTop (𝓝 g)) :
    Tendsto (fun n ↦ ‖s n - t n‖) atTop (𝓝 0) := by
  rcases hg.eq_or_lt with rfl | hg_pos
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hs_ev := eventually_lt_add_pos_of_limsup_le hs_bdd hs (half_pos hε)
    have ht_ev := eventually_lt_add_pos_of_limsup_le ht_bdd ht (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_ev.and ht_ev)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsn := (hN n hn).1
    have htn := (hN n hn).2
    calc ‖s n - t n‖ ≤ ‖s n‖ + ‖t n‖ := norm_sub_le _ _
      _ < (0 + ε / 2) + (0 + ε / 2) := add_lt_add hsn htn
      _ = ε := by ring
  · rw [Metric.tendsto_atTop]
    by_contra! hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    obtain ⟨δ, ⟨hδ0, hδ1⟩, huc⟩ := exists_forall_closed_ball_combo_le_one_sub_Icc (E := E) hp hr
      (div_pos hε₀ (by positivity : 0 < 2 * g))
    set η : ℝ := min g (g * δ / 2)
    have hη_pos : 0 < η := lt_min hg_pos (by positivity)
    set R : ℝ := g + η
    have hR_pos : 0 < R := by linarith
    have hR_le : R ≤ 2 * g := by dsimp [R, η]; linarith [min_le_left g (g * δ / 2)]
    have hR_mul_lt : R * (1 - δ) < g := by
      have hη_le : η ≤ g * δ / 2 := min_le_right _ _
      have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
      nlinarith
    have hs_ev := eventually_lt_add_pos_of_limsup_le hs_bdd hs hη_pos
    have ht_ev := eventually_lt_add_pos_of_limsup_le ht_bdd ht hη_pos
    have hlim_ev := hlim.eventually (eventually_gt_nhds hR_mul_lt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_ev.and (ht_ev.and hlim_ev))
    obtain ⟨n, hnN, hn_sep⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn_sep
    obtain ⟨hsn, htn, hcn⟩ := hN n hnN
    set u : E := R⁻¹ • t n
    set v : E := R⁻¹ • s n
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      exact htn.le
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
      exact hsn.le
    have huv : ε₀ / (2 * g) ≤ ‖u - v‖ := by
      rw [show u - v = R⁻¹ • (t n - s n) by dsimp [u, v]; rw [← smul_sub],
        norm_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_sub_rev (t n) (s n)]
      calc ε₀ / (2 * g) ≤ ε₀ / R := div_le_div_of_nonneg_left hε₀.le hR_pos hR_le
        _ = R⁻¹ * ε₀ := by ring
        _ ≤ R⁻¹ * ‖s n - t n‖ := by gcongr
    have hcombo := huc (hq n) hu hv huv
    have hrew : q n • s n + (1 - q n) • t n = R • ((1 - q n) • u + q n • v) := by
      dsimp [u, v]
      rw [smul_add, smul_comm R (1 - q n), smul_comm R (q n), smul_inv_smul₀ hR_pos.ne',
        smul_inv_smul₀ hR_pos.ne', add_comm]
    have hbound : ‖q n • s n + (1 - q n) • t n‖ ≤ R * (1 - δ) := by
      rw [hrew, norm_smul_of_nonneg hR_pos.le]
      exact mul_le_mul_of_nonneg_left hcombo hR_pos.le
    linarith

/-- **Schu's Lemma (1991, vector difference form)**: under the hypotheses of
`tendsto_norm_sub_zero_of_uniformConvexSpace`, `s n - t n → 0` strongly in $E$. -/
theorem tendsto_sub_zero_of_uniformConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {q : ℕ → ℝ} {p r : ℝ} (hp : 0 < p) (hr : r < 1) (hq : ∀ n, q n ∈ Icc p r)
    {s t : ℕ → E}
    (hs_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖s n‖))
    (ht_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖t n‖))
    {g : ℝ} (hg : 0 ≤ g)
    (hs : limsup (fun n ↦ ‖s n‖) atTop ≤ g)
    (ht : limsup (fun n ↦ ‖t n‖) atTop ≤ g)
    (hlim : Tendsto (fun n ↦ ‖q n • s n + (1 - q n) • t n‖) atTop (𝓝 g)) :
    Tendsto (fun n ↦ s n - t n) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_sub_zero_of_uniformConvexSpace hp hr hq hs_bdd ht_bdd hg hs ht hlim)

/-- Sharpness witness for `tendsto_norm_sub_zero_of_uniformConvexSpace`: on $\mathbb{R}$, without
the `IsBoundedUnder (· ≤ ·)` guards on `Filter.limsup`, Mathlib's totalized `limsup` defaults to
`0` on unbounded-above sequences (`s n = n`, `t n = -n`), so every other hypothesis of Schu's lemma
holds with `q n = 1 / 2` and `g = 0` while `‖s n - t n‖ = 2 * n` diverges. -/
theorem not_tendsto_norm_sub_zero_without_isBoundedUnder :
    ∃ (q : ℕ → ℝ) (p r : ℝ) (s t : ℕ → ℝ) (g : ℝ),
      0 < p ∧ r < 1 ∧ (∀ n, q n ∈ Icc p r) ∧ 0 ≤ g ∧
      limsup (fun n ↦ ‖s n‖) atTop ≤ g ∧
      limsup (fun n ↦ ‖t n‖) atTop ≤ g ∧
      Tendsto (fun n ↦ ‖q n • s n + (1 - q n) • t n‖) atTop (𝓝 g) ∧
      ¬ Tendsto (fun n ↦ ‖s n - t n‖) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 1 / 2, 1 / 2, 1 / 2, fun n ↦ (n : ℝ), fun n ↦ -(n : ℝ), 0,
    by norm_num, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩, le_rfl, ?_, ?_, ?_, ?_⟩
  · have hemp : {a : ℝ | ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)‖ ≤ a} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, eventually_atTop, mem_empty_iff_false, iff_false, not_exists,
        not_forall, not_le]
      intro N
      obtain ⟨k, hk⟩ := exists_nat_gt (max a (N : ℝ))
      refine ⟨k, ?_, ?_⟩
      · exact_mod_cast (le_max_right a (N : ℝ)).trans hk.le
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
        exact (le_max_left a (N : ℝ)).trans_lt hk
    rw [limsup_eq, hemp, Real.sInf_empty]
  · have hemp : {a : ℝ | ∀ᶠ n : ℕ in atTop, ‖-(n : ℝ)‖ ≤ a} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, eventually_atTop, mem_empty_iff_false, iff_false, not_exists,
        not_forall, not_le]
      intro N
      obtain ⟨k, hk⟩ := exists_nat_gt (max a (N : ℝ))
      refine ⟨k, ?_, ?_⟩
      · exact_mod_cast (le_max_right a (N : ℝ)).trans hk.le
      · rw [norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg k)]
        exact (le_max_left a (N : ℝ)).trans_lt hk
    rw [limsup_eq, hemp, Real.sInf_empty]
  · have hzero : (fun n : ℕ ↦ ‖(1 / 2 : ℝ) • (n : ℝ) + (1 - 1 / 2 : ℝ) • -(n : ℝ)‖) = 0 := by
      ext n; simp [smul_eq_mul]; ring
    rw [hzero]
    exact tendsto_const_nhds
  · intro h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 one_pos
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      show ((N + 1 : ℕ) : ℝ) - -((N + 1 : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) by ring,
      abs_of_nonneg (by positivity)] at h1
    have : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
    linarith

/-- Sharpness witness showing that `0 < q n < 1` without a uniform compact subinterval
`Icc p r ⊂ (0, 1)` does not suffice for Schu's lemma, even on $\mathbb{R}$ with bounded sequences:
with `q n = 1 / (n + 2)`, `s n = 1`, `t n = -1`, and `g = 1`, `‖q n • s n + (1 - q n) • t n‖ → 1`
while `‖s n - t n‖ = 2` for all `n`. -/
theorem not_tendsto_norm_sub_zero_without_uniform_Icc :
    ∃ (q : ℕ → ℝ) (s t : ℕ → ℝ) (g : ℝ),
      (∀ n, q n ∈ Ioo (0 : ℝ) 1) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖s n‖) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖t n‖) ∧
      0 ≤ g ∧
      limsup (fun n ↦ ‖s n‖) atTop ≤ g ∧
      limsup (fun n ↦ ‖t n‖) atTop ≤ g ∧
      Tendsto (fun n ↦ ‖q n • s n + (1 - q n) • t n‖) atTop (𝓝 g) ∧
      ¬ Tendsto (fun n ↦ ‖s n - t n‖) atTop (𝓝 0) := by
  refine ⟨fun n ↦ 1 / ((n : ℝ) + 2), fun _ ↦ 1, fun _ ↦ -1, 1,
    fun n ↦ ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩,
    isBoundedUnder_of ⟨1, fun _ ↦ by norm_num⟩,
    isBoundedUnder_of ⟨1, fun _ ↦ by norm_num⟩,
    zero_le_one,
    by simp [limsup_const],
    by simp [limsup_const],
    ?_, ?_⟩
  · have hq0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp [one_div]; ring
    have hcombo : (fun n : ℕ ↦ ‖(1 / ((n : ℝ) + 2)) • (1 : ℝ) +
        (1 - 1 / ((n : ℝ) + 2)) • (-1 : ℝ)‖) =
        fun n : ℕ ↦ ‖2 * (1 / ((n : ℝ) + 2)) - 1‖ := by
      ext n; congr 1; simp only [smul_eq_mul]; ring
    rw [hcombo]
    have ht : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 2)) - 1) atTop (𝓝 (2 * 0 - 1)) :=
      (hq0.const_mul 2).sub_const 1
    simpa [norm_neg] using ht.norm
  · intro h0
    have h2 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
      simp [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] at h0
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    norm_num at this

private lemma pi_fin_two_corner_norms :
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖(2 : ℝ)⁻¹ • (u + v)‖ = 1 ∧ ‖u - v‖ = 2 := by
  intro u v
  have hu : ‖u‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [u])
    (by simpa [u] using norm_le_pi_norm u 0)
  have hv : ‖v‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [v])
    (by simpa [v] using norm_le_pi_norm v 0)
  have hmid : ‖(2 : ℝ)⁻¹ • (u + v)‖ = 1 := by
    have heq : (2 : ℝ)⁻¹ • (u + v) = ![1, 0] := by
      ext i; fin_cases i <;> norm_num [u, v]
    rw [heq]
    exact le_antisymm
      (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hdiff : ‖u - v‖ = 2 := by
    have heq : u - v = ![0, 2] := by
      ext i; fin_cases i <;> norm_num [u, v]
    rw [heq]
    exact le_antisymm
      (by rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![0, 2] : Fin 2 → ℝ) 1)
  exact ⟨hu, hv, hmid, hdiff⟩

/-- Sharpness witness showing that `UniformConvexSpace` cannot be dropped in Schu's lemma, even
in finite-dimensional reflexive spaces: on `Fin 2 → ℝ` with the supremum norm, `s n = ![1, 1]`,
`t n = ![1, -1]`, and `q n = 1 / 2` satisfy all boundedness, `limsup`, and combination-limit
hypotheses at `g = 1`, yet `‖s n - t n‖ = 2`. -/
theorem not_tendsto_norm_sub_zero_pi_fin_two :
    ∃ (q : ℕ → ℝ) (p r : ℝ) (s t : ℕ → Fin 2 → ℝ) (g : ℝ),
      0 < p ∧ r < 1 ∧ (∀ n, q n ∈ Icc p r) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖s n‖) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖t n‖) ∧
      0 ≤ g ∧
      limsup (fun n ↦ ‖s n‖) atTop ≤ g ∧
      limsup (fun n ↦ ‖t n‖) atTop ≤ g ∧
      Tendsto (fun n ↦ ‖q n • s n + (1 - q n) • t n‖) atTop (𝓝 g) ∧
      ¬ Tendsto (fun n ↦ ‖s n - t n‖) atTop (𝓝 0) := by
  obtain ⟨hu, hv, hmid, hdiff⟩ := pi_fin_two_corner_norms
  refine ⟨fun _ ↦ 1 / 2, 1 / 2, 1 / 2, fun _ ↦ ![1, 1], fun _ ↦ ![1, -1], 1,
    by norm_num, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    isBoundedUnder_of ⟨1, fun _ ↦ hu.le⟩,
    isBoundedUnder_of ⟨1, fun _ ↦ hv.le⟩,
    zero_le_one,
    by simp [hu, limsup_const],
    by simp [hv, limsup_const],
    ?_, ?_⟩
  · have hconst : (fun _ : ℕ ↦ ‖(1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) +
        (1 - 1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ)‖) = fun _ ↦ 1 := by
      ext _
      rw [show (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) +
          (1 - 1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) =
          (2 : ℝ)⁻¹ • ((![1, 1] : Fin 2 → ℝ) + ![1, -1]) by
        rw [smul_add, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num],
        hmid]
    rw [hconst]
    exact tendsto_const_nhds
  · intro h0
    have h2 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
      simpa only [hdiff] using h0
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    norm_num at this

end SchusLemma

section XuInequality

/-- Xu's weight function $W_p(t) = t (1 - t)^p + t^p (1 - t)$ appearing in Xu's $p$-uniform
convexity inequality. -/
noncomputable def xuWeight (p t : ℝ) : ℝ := t * (1 - t) ^ p + t ^ p * (1 - t)

/-- Definitional equality for `xuWeight`. -/
theorem xuWeight_def (p t : ℝ) : xuWeight p t = t * (1 - t) ^ p + t ^ p * (1 - t) := rfl

/-- Symmetry of `xuWeight` under $t \mapsto 1 - t$. -/
theorem xuWeight_symm (p t : ℝ) : xuWeight p (1 - t) = xuWeight p t := by
  simp only [xuWeight_def, sub_sub_cancel]
  ring

/-- `xuWeight p t` is nonnegative for every $t \in [0, 1]$ and any exponent $p \in \mathbb{R}$. -/
theorem xuWeight_nonneg (p : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ xuWeight p t := by
  rw [xuWeight_def]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  exact add_nonneg (mul_nonneg ht.1 (Real.rpow_nonneg h1t p))
    (mul_nonneg (Real.rpow_nonneg ht.1 p) h1t)

/-- `xuWeight p t` is strictly positive for every $t \in (0, 1)$ and every exponent
$p \in \mathbb{R}$. -/
theorem xuWeight_pos (p : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < xuWeight p t := by
  rw [xuWeight_def]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  exact add_pos (mul_pos ht.1 (Real.rpow_pos_of_pos h1t p))
    (mul_pos (Real.rpow_pos_of_pos ht.1 p) h1t)

/-- At exponent $p = 2$, `xuWeight 2 t` simplifies to $t (1 - t)$. -/
@[simp, grind =]
theorem xuWeight_two (t : ℝ) : xuWeight 2 t = t * (1 - t) := by
  rw [xuWeight_def, Real.rpow_two, Real.rpow_two]
  ring

/-- At $t = 0$ with $p \ne 0$, `xuWeight p 0 = 0`. -/
@[simp]
theorem xuWeight_zero_right {p : ℝ} (hp : p ≠ 0) : xuWeight p 0 = 0 := by
  simp [xuWeight_def, Real.zero_rpow hp]

/-- At $t = 1$ with $p \ne 0$, `xuWeight p 1 = 0`. -/
@[simp]
theorem xuWeight_one_right {p : ℝ} (hp : p ≠ 0) : xuWeight p 1 = 0 := by
  simp [xuWeight_def, Real.zero_rpow hp]

/-- At the midpoint $t = 1 / 2$, `xuWeight p (1 / 2) = (2 : ℝ) ^ (-p)`. -/
theorem xuWeight_half (p : ℝ) : xuWeight p (1 / 2) = (2 : ℝ) ^ (-p) := by
  rw [xuWeight_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div,
    Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  ring

/-- Lower bound on `xuWeight p t` for $p \ge 1$ and $t \in [0, 1]$:
$2^{1 - p} \min(t, 1 - t) \le W_p(t)$. -/
theorem xuWeight_ge_of_mem_Icc {p t : ℝ} (hp : 1 ≤ p) (ht : t ∈ Icc (0 : ℝ) 1) :
    (2 : ℝ) ^ (1 - p) * min t (1 - t) ≤ xuWeight p t := by
  have half_convex : ∀ s ∈ Icc (0 : ℝ) 1, (2 : ℝ) ^ (1 - p) ≤ (1 - s) ^ p + s ^ p := by
    intro s hs
    have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (sub_nonneg.mpr hs.2)) (mem_Ici.mpr hs.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hmid : (1 / 2 : ℝ) * (1 - s) + 1 / 2 * s = 1 / 2 := by ring
    rw [hmid, one_div, Real.inv_rpow zero_le_two] at hconv
    have h2p : (2 : ℝ) ^ (1 - p) = 2 * ((2 : ℝ) ^ p)⁻¹ := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv]
    linarith
  rcases le_total t (1 - t) with ht_half | ht_half
  · rw [min_eq_left ht_half, xuWeight_def]
    have hrewrite : t * (1 - t) ^ p + t ^ p * (1 - t) =
        t * ((1 - t) ^ p + t ^ p) + (1 - 2 * t) * t ^ p := by ring
    have hrem : 0 ≤ (1 - 2 * t) * t ^ p :=
      mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 p)
    have hsum := mul_le_mul_of_nonneg_left (half_convex t ht) ht.1
    linarith
  · rw [min_eq_right ht_half, ← xuWeight_symm]
    rw [xuWeight_def, sub_sub_cancel]
    set u : ℝ := 1 - t
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have hrewrite : u * (1 - u) ^ p + u ^ p * (1 - u) =
        u * ((1 - u) ^ p + u ^ p) + (1 - 2 * u) * u ^ p := by ring
    have hrem : 0 ≤ (1 - 2 * u) * u ^ p :=
      mul_nonneg (by dsimp [u]; linarith) (Real.rpow_nonneg hu.1 p)
    have hsum := mul_le_mul_of_nonneg_left (half_convex u hu) hu.1
    have hut : 1 - u = t := by dsimp [u]; ring
    rw [hut] at hrewrite hsum
    linarith

/-- Upper bound on `xuWeight p t` for $p \ge 1$ and $t \in [0, 1]$:
$W_p(t) \le 2 \min(t, 1 - t)$. -/
theorem xuWeight_le_two_mul_min {p t : ℝ} (hp : 1 ≤ p) (ht : t ∈ Icc (0 : ℝ) 1) :
    xuWeight p t ≤ 2 * min t (1 - t) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have bound_half : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → u ≤ 1 - u → xuWeight p u ≤ 2 * u := by
    intro u hu hu_le
    rw [xuWeight_def]
    have h1u_le : (1 - u) ^ p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hu.2) (by linarith [hu.1]) hp0
    have hup_le : u ^ p ≤ u := by
      calc u ^ p ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hu.1 hu.2 zero_le_one hp
        _ = u := Real.rpow_one u
    have ht1 : u * (1 - u) ^ p ≤ u := mul_le_of_le_one_right hu.1 h1u_le
    have ht2 : u ^ p * (1 - u) ≤ u := by
      calc u ^ p * (1 - u) ≤ u * (1 - u) := mul_le_mul_of_nonneg_right hup_le (sub_nonneg.mpr hu.2)
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hu.1
        _ = u := mul_one u
    linarith
  rcases le_total t (1 - t) with ht_le | ht_le
  · rw [min_eq_left ht_le]; exact bound_half t ht ht_le
  · rw [min_eq_right ht_le, ← xuWeight_symm]
    exact bound_half (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ (by linarith)

/-- If $g : \mathbb{R} \to \mathbb{R}$ is strictly increasing on $[0, \infty)$ with $g(0) = 0$ and
$x_a \ge 0$ satisfies $g(x_a) \to 0$ along a filter $l$, then $x_a \to 0$ along $l$. -/
theorem tendsto_zero_of_tendsto_strictMonoOn_zero {α : Type*} {l : Filter α} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Ici 0)) (hg0 : g 0 = 0) {x : α → ℝ}
    (hx_nonneg : ∀ a, 0 ≤ x a) (hx_tend : Tendsto (g ∘ x) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hgε : 0 < g ε := by
    rw [← hg0]
    exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε.le) hε
  filter_upwards [hx_tend.eventually (eventually_lt_nhds hgε)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg a)]
  by_contra! hge
  have := hg_mono.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr (hx_nonneg a)) hge
  exact (not_le_of_gt ha) this

private lemma xu_midpoint_deficit_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p r c : ℝ} (hp : 1 < p) (hr : 0 < r) (hc : 0 < c) :
    ∃ M > 0, ∀ ⦃a b : E⦄, a ∈ closedBall 0 r → b ∈ closedBall 0 r → c ≤ ‖a - b‖ →
      M ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hη : 0 < c ^ p / (2 * r ^ p) := div_pos (Real.rpow_pos_of_pos hc p)
    (mul_pos two_pos (Real.rpow_pos_of_pos hr p))
  obtain ⟨δ, hδ, huc⟩ := TauCeti.exists_forall_norm_add_rpow_le (E := E) hp hη
  refine ⟨δ * (2 : ℝ) ^ (-p) * c ^ p, by positivity, fun a b ha hb hab ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at ha hb
  have hap : ‖a‖ ^ p ≤ r ^ p := Real.rpow_le_rpow (norm_nonneg a) ha hp0.le
  have hbp : ‖b‖ ^ p ≤ r ^ p := Real.rpow_le_rpow (norm_nonneg b) hb hp0.le
  have hsep : c ^ p / (2 * r ^ p) * (‖a‖ ^ p + ‖b‖ ^ p) ≤ ‖a - b‖ ^ p := by
    calc c ^ p / (2 * r ^ p) * (‖a‖ ^ p + ‖b‖ ^ p)
        ≤ c ^ p / (2 * r ^ p) * (2 * r ^ p) := by gcongr; linarith
      _ = c ^ p := div_mul_cancel₀ _ (by positivity)
      _ ≤ ‖a - b‖ ^ p := Real.rpow_le_rpow hc.le hab hp0.le
  have hadd := huc a b hsep
  have h2pow : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p - 1) = 1 / 2 := by
    rw [← Real.rpow_add two_pos, show -p + (p - 1) = -(1 : ℝ) by ring, Real.rpow_neg two_pos.le,
      Real.rpow_one, one_div]
  have hmid : ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ p ≤ (1 - δ) * ((‖a‖ ^ p + ‖b‖ ^ p) / 2) := by
    rw [norm_smul_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    calc (2 : ℝ) ^ (-p) * ‖a + b‖ ^ p
        ≤ (2 : ℝ) ^ (-p) * ((1 - δ) * (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = (1 - δ) * (((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p - 1)) * (‖a‖ ^ p + ‖b‖ ^ p)) := by ring
      _ = (1 - δ) * ((‖a‖ ^ p + ‖b‖ ^ p) / 2) := by rw [h2pow]; ring
  have hdiff : ‖a - b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
    have hmean : ∀ x y : E, ‖x + y‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := fun x y ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hp0.le).trans
        (by exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖₊ ‖y‖₊ hp.le)
    simpa [sub_eq_add_neg] using hmean a (-b)
  have hdiff2 : (2 : ℝ) ^ (-p) * ‖a - b‖ ^ p ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 := by
    calc (2 : ℝ) ^ (-p) * ‖a - b‖ ^ p
        ≤ (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p - 1)) * (‖a‖ ^ p + ‖b‖ ^ p) := by ring
      _ = (‖a‖ ^ p + ‖b‖ ^ p) / 2 := by rw [h2pow]; ring
  have hcp : c ^ p ≤ ‖a - b‖ ^ p := Real.rpow_le_rpow hc.le hab hp0.le
  calc δ * (2 : ℝ) ^ (-p) * c ^ p
      ≤ δ * ((2 : ℝ) ^ (-p) * ‖a - b‖ ^ p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcp (by positivity)) hδ.le
    _ ≤ δ * ((‖a‖ ^ p + ‖b‖ ^ p) / 2) := mul_le_mul_of_nonneg_left hdiff2 hδ.le
    _ = (‖a‖ ^ p + ‖b‖ ^ p) / 2 - (1 - δ) * ((‖a‖ ^ p + ‖b‖ ^ p) / 2) := by ring
    _ ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ p := by linarith

private noncomputable def xuHingeSeries (coeff : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n)

private lemma xuHingeSeries_zero {coeff : ℕ → ℝ} : xuHingeSeries coeff 0 = 0 := by
  have hterm : ∀ n : ℕ, coeff n * max 0 ((0 : ℝ) - (2 : ℝ)⁻¹ ^ n) = 0 := fun n ↦ by
    have : (0 : ℝ) - (2 : ℝ)⁻¹ ^ n ≤ 0 := sub_nonpos.mpr (by positivity)
    rw [max_eq_left this, mul_zero]
  simp_rw [xuHingeSeries, hterm, tsum_zero]

private lemma xuHingeSeries_summable {coeff : ℕ → ℝ} (hpos : ∀ n, 0 ≤ coeff n)
    (hsum : Summable coeff) (u : ℝ) :
    Summable (fun n : ℕ ↦ coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hpos n) (le_max_left _ _)) (fun n ↦ ?_)
    (hsum.mul_right (max 0 u))
  have hmax : max 0 (u - (2 : ℝ)⁻¹ ^ n) ≤ max 0 u :=
    max_le_max le_rfl (sub_le_self u (by positivity))
  exact mul_le_mul_of_nonneg_left hmax (hpos n)

private lemma continuousOn_xuHingeSeries {coeff : ℕ → ℝ} (hpos : ∀ n, 0 ≤ coeff n)
    (hsum : Summable coeff) : ContinuousOn (xuHingeSeries coeff) (Ici 0) := by
  intro x _
  have hcont : ContinuousOn (xuHingeSeries coeff) (Iio (x + 1)) := by
    refine continuousOn_tsum (fun n ↦ Continuous.continuousOn (by fun_prop))
      (hsum.mul_right (max 0 (x + 1))) (fun n y hy ↦ ?_)
    have hy_nonneg : 0 ≤ coeff n * max 0 (y - (2 : ℝ)⁻¹ ^ n) :=
      mul_nonneg (hpos n) (le_max_left _ _)
    rw [Real.norm_of_nonneg hy_nonneg]
    have hmax : max 0 (y - (2 : ℝ)⁻¹ ^ n) ≤ max 0 (x + 1) :=
      max_le_max le_rfl (by linarith [mem_Iio.mp hy, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity])
    exact mul_le_mul_of_nonneg_left hmax (hpos n)
  exact (hcont.continuousAt (isOpen_Iio.mem_nhds (mem_Iio.mpr (lt_add_one x)))).continuousWithinAt

private lemma strictMonoOn_xuHingeSeries {coeff : ℕ → ℝ} (hpos : ∀ n, 0 < coeff n)
    (hsum : Summable coeff) : StrictMonoOn (xuHingeSeries coeff) (Ici 0) := by
  intro u hu v hv huv
  have hv_pos : 0 < v := (mem_Ici.mp hu).trans_lt huv
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (htend.eventually (eventually_lt_nhds hv_pos)).exists
  have hle : ∀ n : ℕ, coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n) ≤
      coeff n * max 0 (v - (2 : ℝ)⁻¹ ^ n) := fun n ↦
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right huv.le _)) (hpos n).le
  have hlt : coeff N * max 0 (u - (2 : ℝ)⁻¹ ^ N) < coeff N * max 0 (v - (2 : ℝ)⁻¹ ^ N) := by
    refine mul_lt_mul_of_pos_left ?_ (hpos N)
    rw [max_eq_right (sub_pos.mpr hN).le]
    exact max_lt (sub_pos.mpr hN) (sub_lt_sub_right huv _)
  exact (xuHingeSeries_summable (fun n ↦ (hpos n).le) hsum u).tsum_lt_tsum hle hlt
    (xuHingeSeries_summable (fun n ↦ (hpos n).le) hsum v)

private lemma convexOn_xuHingeSeries {coeff : ℕ → ℝ} (hpos : ∀ n, 0 ≤ coeff n)
    (hsum : Summable coeff) : ConvexOn ℝ (Ici 0) (xuHingeSeries coeff) := by
  refine ⟨convex_Ici 0, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hterm : ∀ n : ℕ, coeff n * max 0 (a * u + b * v - (2 : ℝ)⁻¹ ^ n) ≤
      a * (coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n)) +
        b * (coeff n * max 0 (v - (2 : ℝ)⁻¹ ^ n)) := fun n ↦ by
    have h1 : a * u + b * v - (2 : ℝ)⁻¹ ^ n =
        a * (u - (2 : ℝ)⁻¹ ^ n) + b * (v - (2 : ℝ)⁻¹ ^ n) := by
      calc a * u + b * v - (2 : ℝ)⁻¹ ^ n
          = a * u + b * v - (a + b) * (2 : ℝ)⁻¹ ^ n := by rw [hab, one_mul]
        _ = a * (u - (2 : ℝ)⁻¹ ^ n) + b * (v - (2 : ℝ)⁻¹ ^ n) := by ring
    have hmax : max 0 (a * u + b * v - (2 : ℝ)⁻¹ ^ n) ≤
        a * max 0 (u - (2 : ℝ)⁻¹ ^ n) + b * max 0 (v - (2 : ℝ)⁻¹ ^ n) := by
      refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
        (mul_nonneg hb (le_max_left _ _))) ?_
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    calc coeff n * max 0 (a * u + b * v - (2 : ℝ)⁻¹ ^ n)
        ≤ coeff n * (a * max 0 (u - (2 : ℝ)⁻¹ ^ n) +
            b * max 0 (v - (2 : ℝ)⁻¹ ^ n)) := mul_le_mul_of_nonneg_left hmax (hpos n)
      _ = a * (coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n)) +
            b * (coeff n * max 0 (v - (2 : ℝ)⁻¹ ^ n)) := by ring
  have hsu := xuHingeSeries_summable hpos hsum u
  have hsv := xuHingeSeries_summable hpos hsum v
  have hsuv := xuHingeSeries_summable hpos hsum (a * u + b * v)
  calc xuHingeSeries coeff (a * u + b * v)
      ≤ ∑' n : ℕ, (a * (coeff n * max 0 (u - (2 : ℝ)⁻¹ ^ n)) +
          b * (coeff n * max 0 (v - (2 : ℝ)⁻¹ ^ n))) :=
        hsuv.tsum_le_tsum hterm ((hsu.mul_left a).add (hsv.mul_left b))
    _ = a * xuHingeSeries coeff u + b * xuHingeSeries coeff v := by
        rw [(hsu.mul_left a).tsum_add (hsv.mul_left b), tsum_mul_left, tsum_mul_left]
        rfl

private lemma concave_midpoint_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) (s t : E) {t_coeff : ℝ} (ht : t_coeff ∈ Icc (0 : ℝ) 1) :
    2 * min t_coeff (1 - t_coeff) *
        ((‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p) ≤
      t_coeff * ‖s‖ ^ p + (1 - t_coeff) * ‖t‖ ^ p - ‖t_coeff • s + (1 - t_coeff) • t‖ ^ p := by
  let F : ℝ → ℝ := fun lam ↦ lam * ‖s‖ ^ p + (1 - lam) * ‖t‖ ^ p - ‖lam • s + (1 - lam) • t‖ ^ p
  have hF_conc : ConcaveOn ℝ univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm_conv := (TauCeti.convexOn_norm_rpow (E := E) hp).2
      (mem_univ (x • s + (1 - x) • t)) (mem_univ (y • s + (1 - y) • t)) ha hb hab
    have h1ab : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
        _ = a * (1 - x) + b * (1 - y) := by ring
    have hvec : (a * x + b * y) • s + (1 - (a * x + b * y)) • t =
        a • (x • s + (1 - x) • t) + b • (y • s + (1 - y) • t) := by
      rw [h1ab, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul]
      abel
    have hlin : (a * x + b * y) * ‖s‖ ^ p + (1 - (a * x + b * y)) * ‖t‖ ^ p =
        a * (x * ‖s‖ ^ p + (1 - x) * ‖t‖ ^ p) + b * (y * ‖s‖ ^ p + (1 - y) * ‖t‖ ^ p) := by
      rw [h1ab]; ring
    simp only [smul_eq_mul, F] at hnorm_conv ⊢
    rw [hvec, hlin]
    linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  have hFhalf : F (1 / 2) = (‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p := by
    dsimp [F]
    rw [show (1 / 2 : ℝ) • s + (1 - 1 / 2 : ℝ) • t = (2 : ℝ)⁻¹ • (s + t) by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add]]
    ring
  calc 2 * min t_coeff (1 - t_coeff) * ((‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p)
      = 2 * min t_coeff (1 - t_coeff) * F (1 / 2) := by rw [hFhalf]
    _ ≤ F t_coeff := by
        rcases le_total t_coeff (1 / 2) with hle | hle
        · rw [min_eq_left (by linarith : t_coeff ≤ 1 - t_coeff)]
          have hcomb := hF_conc.2 (mem_univ 0) (mem_univ (1 / 2))
            (by linarith : 0 ≤ 1 - 2 * t_coeff) (by linarith [ht.1] : 0 ≤ 2 * t_coeff) (by ring)
          simp only [smul_eq_mul, hF0, mul_zero, zero_add] at hcomb
          rwa [show 2 * t_coeff * (1 / 2) = t_coeff by ring] at hcomb
        · rw [min_eq_right (by linarith : 1 - t_coeff ≤ t_coeff)]
          have hcomb := hF_conc.2 (mem_univ (1 / 2)) (mem_univ 1)
            (by linarith [ht.2] : 0 ≤ 2 * (1 - t_coeff)) (by linarith : 0 ≤ 2 * t_coeff - 1)
            (by ring)
          simp only [smul_eq_mul, hF1, mul_zero, add_zero] at hcomb
          rwa [show 2 * (1 - t_coeff) * (1 / 2) + (2 * t_coeff - 1) * 1 = t_coeff by ring] at hcomb

namespace UniformConvexSpace

/-- **Xu's Inequality (1991)**: in a uniformly convex real normed space $E$, for every exponent
$p > 1$ and radius $r > 0$, there exists a continuous, strictly increasing, convex function
$g : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $g(0) = 0$ such that
$\|t s + (1 - t) u\|^p \le t \|s\|^p + (1 - t) \|u\|^p - W_p(t) g(\|s - u\|)$ for all
$s, u \in \overline{B}_r(0)$ and $t \in [0, 1]$. -/
theorem exists_convex_strictMono_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ StrictMonoOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧
      g 0 = 0 ∧
      ∀ ⦃s t : E⦄, s ∈ closedBall 0 r → t ∈ closedBall 0 r →
        ∀ ⦃t_coeff : ℝ⦄, t_coeff ∈ Icc 0 1 →
          ‖t_coeff • s + (1 - t_coeff) • t‖ ^ p ≤
            t_coeff * ‖s‖ ^ p + (1 - t_coeff) * ‖t‖ ^ p - xuWeight p t_coeff * g ‖s - t‖ := by
  have hex : ∀ n : ℕ, ∃ M > 0, ∀ ⦃a b : E⦄, a ∈ closedBall 0 r → b ∈ closedBall 0 r →
      (2 : ℝ)⁻¹ ^ n ≤ ‖a - b‖ →
      M ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ p :=
    fun n ↦ xu_midpoint_deficit_pos (E := E) hp hr (by positivity)
  choose M hM_pos hM_bound using hex
  let B : ℕ → ℝ := fun n ↦
    (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ M
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n ↦
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hM_pos k
  have hB_le : ∀ n : ℕ, B n ≤ M n := fun n ↦
    Finset.inf'_le M (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hB_anti : Antitone B := fun m n hmn ↦
    Finset.le_inf' _ _ fun k hk ↦
      Finset.inf'_le M (Finset.range_mono (Nat.add_le_add_right hmn 1) hk)
  let coeff : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (B n) / (2 * r)
  have hcoeff_pos : ∀ n : ℕ, 0 < coeff n := fun n ↦
    div_pos (mul_pos (by positivity) (lt_min one_pos (hB_pos n))) (by positivity)
  have hcoeff_le : ∀ n : ℕ, coeff n ≤ (1 / (2 * r)) / 2 / 2 ^ n := fun n ↦ by
    dsimp [coeff]
    have hmin : min 1 (B n) ≤ 1 := min_le_left 1 (B n)
    have h2 : (2 : ℝ)⁻¹ ^ (n + 1) = (1 / 2) / 2 ^ n := by
      rw [pow_succ', one_div, inv_pow, div_eq_mul_inv]
    calc (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (B n) / (2 * r)
        ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 / (2 * r) := by gcongr
      _ = (1 / (2 * r)) / 2 / 2 ^ n := by rw [mul_one, h2]; ring
  have hcoeff_sum : Summable coeff :=
    Summable.of_nonneg_of_le (fun n ↦ (hcoeff_pos n).le) hcoeff_le
      (summable_geometric_two' (1 / (2 * r)))
  let g : ℝ → ℝ := xuHingeSeries coeff
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_xuHingeSeries (fun n ↦ (hcoeff_pos n).le) hcoeff_sum
  have hg_mono : StrictMonoOn g (Ici 0) := strictMonoOn_xuHingeSeries hcoeff_pos hcoeff_sum
  have hg_conv : ConvexOn ℝ (Ici 0) g :=
    convexOn_xuHingeSeries (fun n ↦ (hcoeff_pos n).le) hcoeff_sum
  have hg0 : g 0 = 0 := xuHingeSeries_zero
  refine ⟨g, hg_cont, hg_mono, hg_conv, hg0, fun s t hs ht t_coeff ht_coeff ↦ ?_⟩
  have hg_mid : g ‖s - t‖ ≤ (‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p := by
    have hmid_nn : 0 ≤ (‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p := by
      have hconv := (TauCeti.convexOn_norm_rpow (E := E) hp.le).2 (mem_univ s) (mem_univ t)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • t = (2 : ℝ)⁻¹ • (s + t) by
        rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
    rcases (norm_nonneg (s - t)).eq_or_lt with hu0 | hu_pos
    · rw [← hu0, hg0]; exact hmid_nn
    · have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hexN : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < ‖s - t‖ :=
        (htend.eventually (eventually_lt_nhds hu_pos)).exists
      classical
      let N₀ : ℕ := Nat.find hexN
      have hN₀ : (2 : ℝ)⁻¹ ^ N₀ < ‖s - t‖ := Nat.find_spec hexN
      have hMN₀ : M N₀ ≤ (‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p :=
        hM_bound N₀ hs ht hN₀.le
      have hst_le : ‖s - t‖ ≤ 2 * r := by
        rw [mem_closedBall_zero_iff] at hs ht
        exact (norm_sub_le s t).trans (by linarith)
      have hterm_le : ∀ n : ℕ,
          coeff n * max 0 (‖s - t‖ - (2 : ℝ)⁻¹ ^ n) ≤ M N₀ / 2 / 2 ^ n := fun n ↦ by
        have hpow : (2 : ℝ)⁻¹ ^ (n + 1) = (1 : ℝ) / 2 / 2 ^ n := by
          rw [pow_succ', one_div, inv_pow, div_eq_mul_inv]
        by_cases hn : N₀ ≤ n
        · have hBn : min 1 (B n) ≤ M N₀ :=
            (min_le_right 1 (B n)).trans ((hB_anti hn).trans (hB_le N₀))
          have hmax_le : max 0 (‖s - t‖ - (2 : ℝ)⁻¹ ^ n) ≤ 2 * r :=
            max_le (by positivity) (by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity])
          calc coeff n * max 0 (‖s - t‖ - (2 : ℝ)⁻¹ ^ n)
              ≤ ((2 : ℝ)⁻¹ ^ (n + 1) * M N₀ / (2 * r)) * (2 * r) := by
                dsimp [coeff]
                refine mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hBn (by positivity)) (by positivity))
                  hmax_le (le_max_left _ _) ?_
                exact div_nonneg (mul_nonneg (by positivity) (hM_pos N₀).le) (by positivity)
            _ = M N₀ / 2 / 2 ^ n := by
                rw [div_mul_cancel₀ _ (by positivity), hpow]; ring
        · have hcut : ‖s - t‖ ≤ (2 : ℝ)⁻¹ ^ n :=
            le_of_not_gt (Nat.find_min hexN (lt_of_not_ge hn))
          rw [max_eq_left (sub_nonpos.mpr hcut), mul_zero]
          exact div_nonneg (div_nonneg (hM_pos N₀).le two_pos.le) (by positivity)
      exact ((xuHingeSeries_summable (fun n ↦ (hcoeff_pos n).le) hcoeff_sum ‖s - t‖).tsum_le_tsum
        hterm_le (summable_geometric_two' (M N₀))).trans_eq
        (tsum_geometric_two' (M N₀)) |>.trans hMN₀
  have hxu_le := xuWeight_le_two_mul_min hp.le ht_coeff
  have hxu_nn : 0 ≤ xuWeight p t_coeff := xuWeight_nonneg p ht_coeff
  have hg_nn : 0 ≤ g ‖s - t‖ := by
    rw [← hg0]
    exact hg_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
  have hconc := concave_midpoint_lift (E := E) hp.le s t ht_coeff
  have hprod : xuWeight p t_coeff * g ‖s - t‖ ≤
      2 * min t_coeff (1 - t_coeff) * ((‖s‖ ^ p + ‖t‖ ^ p) / 2 - ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p) :=
    mul_le_mul hxu_le hg_mid hg_nn
      (mul_nonneg two_pos.le (le_min ht_coeff.1 (sub_nonneg.mpr ht_coeff.2)))
  linarith

end UniformConvexSpace

/-- **Xu's Uniform Convexity Characterization (1991)**: for any exponent $p > 1$ and radius
$r > 0$, a real normed space $E$ is uniformly convex if and only if there exists a continuous,
strictly increasing, convex function $g : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with
$g(0) = 0$ satisfying Xu's inequality
$\|t s + (1 - t) u\|^p \le t \|s\|^p + (1 - t) \|u\|^p - W_p(t) g(\|s - u\|)$
for all $s, u \in \overline{B}_r(0)$ and $t \in [0, 1]$. -/
theorem uniformConvexSpace_iff_exists_convex_strictMono_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    UniformConvexSpace E ↔
      ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ StrictMonoOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧
        g 0 = 0 ∧
        ∀ ⦃s t : E⦄, s ∈ closedBall 0 r → t ∈ closedBall 0 r →
          ∀ ⦃t_coeff : ℝ⦄, t_coeff ∈ Icc 0 1 →
            ‖t_coeff • s + (1 - t_coeff) • t‖ ^ p ≤
              t_coeff * ‖s‖ ^ p + (1 - t_coeff) * ‖t‖ ^ p -
                xuWeight p t_coeff * g ‖s - t‖ := by
  constructor
  · intro _
    exact UniformConvexSpace.exists_convex_strictMono_rpow hp hr
  · rintro ⟨g, _, hg_mono, _, hg0, hg_ineq⟩
    have hp0 : 0 < p := zero_lt_one.trans hp
    refine uniformConvexSpace_iff_exists_midpoint_lt.mpr fun ε hε ↦ ?_
    have hrε_pos : 0 < r * ε := mul_pos hr hε.1
    have hg_pos : 0 < g (r * ε) := by
      rw [← hg0]
      exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hrε_pos.le) hrε_pos
    set c : ℝ := min (1 / 2) ((2 : ℝ) ^ (-p) * g (r * ε) / r ^ p)
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    have hc_lt_one : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hc_le : c ≤ (2 : ℝ) ^ (-p) * g (r * ε) / r ^ p := min_le_right _ _
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
    have hpow_lt : (1 - c) ^ p⁻¹ < 1 := Real.rpow_lt_one h1c_pos.le (by linarith) (inv_pos.mpr hp0)
    set δ : ℝ := (1 - (1 - c) ^ p⁻¹) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, hδ_pos, fun s t hs ht hst ↦ ?_⟩
    have hrs : r • s ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hs
    have hrt : r • t ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le ht
    have hineq := hg_ineq hrs hrt (t_coeff := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hrst : r * ε ≤ ‖r • s - r • t‖ := by
      rw [← smul_sub, norm_smul_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left hst hr.le
    have hg_lb : g (r * ε) ≤ g ‖r • s - r • t‖ :=
      hg_mono.monotoneOn (mem_Ici.mpr hrε_pos.le) (mem_Ici.mpr (norm_nonneg _)) hrst
    have hmid_vec : (1 / 2 : ℝ) • (r • s) + (1 - 1 / 2 : ℝ) • (r • t) =
        r • ((2 : ℝ)⁻¹ • (s + t)) := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        smul_add, smul_comm (2 : ℝ)⁻¹ r s, smul_comm (2 : ℝ)⁻¹ r t, ← smul_add]
    have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
    have hlhs : ‖(1 / 2 : ℝ) • (r • s) + (1 - 1 / 2 : ℝ) • (r • t)‖ ^ p =
        r ^ p * ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p := by
      rw [hmid_vec, norm_smul_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
    have hrhs_lin : (1 / 2 : ℝ) * ‖r • s‖ ^ p + (1 - 1 / 2 : ℝ) * ‖r • t‖ ^ p ≤ r ^ p := by
      rw [norm_smul_of_nonneg hr.le, norm_smul_of_nonneg hr.le]
      have hs_le : (r * ‖s‖) ^ p ≤ r ^ p :=
        Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_right hr.le hs) hp0.le
      have ht_le : (r * ‖t‖) ^ p ≤ r ^ p :=
        Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_right hr.le ht) hp0.le
      linarith
    have hxu_half : xuWeight p (1 / 2) = (2 : ℝ) ^ (-p) := xuWeight_half p
    have hpow_le : ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p ≤ 1 - c := by
      rw [hlhs, hxu_half] at hineq
      have h1 : r ^ p * ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p ≤ r ^ p - (2 : ℝ) ^ (-p) * g (r * ε) := by
        have hmul : (2 : ℝ) ^ (-p) * g (r * ε) ≤ (2 : ℝ) ^ (-p) * g ‖r • s - r • t‖ :=
          mul_le_mul_of_nonneg_left hg_lb (by positivity)
        linarith
      have h2 : r ^ p * ‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p ≤ r ^ p * (1 - c) := by
        have hcg : r ^ p * c ≤ (2 : ℝ) ^ (-p) * g (r * ε) := by
          calc r ^ p * c ≤ r ^ p * ((2 : ℝ) ^ (-p) * g (r * ε) / r ^ p) :=
                mul_le_mul_of_nonneg_left hc_le hrp_pos.le
            _ = (2 : ℝ) ^ (-p) * g (r * ε) := mul_div_cancel₀ _ hrp_pos.ne'
        linarith
      exact le_of_mul_le_mul_left h2 hrp_pos
    have hnorm_le : ‖(2 : ℝ)⁻¹ • (s + t)‖ ≤ (1 - c) ^ p⁻¹ := by
      calc ‖(2 : ℝ)⁻¹ • (s + t)‖ = (‖(2 : ℝ)⁻¹ • (s + t)‖ ^ p) ^ p⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg _) hp0.ne').symm
        _ ≤ (1 - c) ^ p⁻¹ := Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr hp0.le)
    dsimp [δ]
    linarith

/-- Exact quadratic Xu identity on $\mathbb{R}$ for $p = 2$:
$|t s + (1 - t) u|^2 = t |s|^2 + (1 - t) |u|^2 - W_2(t) |s - u|^2$ for all
$s, u, t \in \mathbb{R}$. -/
theorem xuInequality_real_sq (s t t_coeff : ℝ) :
    ‖t_coeff • s + (1 - t_coeff) • t‖ ^ (2 : ℝ) =
      t_coeff * ‖s‖ ^ (2 : ℝ) + (1 - t_coeff) * ‖t‖ ^ (2 : ℝ) -
        xuWeight 2 t_coeff * (‖s - t‖ ^ 2) := by
  rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, xuWeight_two]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- Concrete base-case witness verifying Xu's inequality on $\mathbb{R}$ at $p = 2$ with
$g(u) = u^2$ for every radius $r > 0$. -/
theorem exists_convex_strictMono_rpow_real_two (r : ℝ) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ StrictMonoOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧
      g 0 = 0 ∧
      ∀ ⦃s t : ℝ⦄, s ∈ closedBall 0 r → t ∈ closedBall 0 r →
        ∀ ⦃t_coeff : ℝ⦄, t_coeff ∈ Icc 0 1 →
          ‖t_coeff • s + (1 - t_coeff) • t‖ ^ (2 : ℝ) ≤
            t_coeff * ‖s‖ ^ (2 : ℝ) + (1 - t_coeff) * ‖t‖ ^ (2 : ℝ) -
              xuWeight 2 t_coeff * g ‖s - t‖ := by
  refine ⟨fun u ↦ u ^ 2, (continuous_pow 2).continuousOn, fun x hx y hy hxy ↦ ?_,
    convexOn_pow 2, by norm_num, fun {s t} _ _ {t_coeff} _ ↦
      le_of_eq (xuInequality_real_sq s t t_coeff)⟩
  exact pow_lt_pow_left₀ hxy (mem_Ici.mp hx) two_ne_zero

/-- Sharpness witness showing that Xu's inequality fails on `Fin 2 → ℝ` (with the supremum norm)
for every exponent $p > 1$ and every radius $r > 0$. -/
theorem not_exists_convex_strictMono_rpow_pi_fin_two {p r : ℝ} (hr : 0 < r) :
    ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ StrictMonoOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧
        g 0 = 0 ∧
        ∀ ⦃s t : Fin 2 → ℝ⦄, s ∈ closedBall 0 r → t ∈ closedBall 0 r →
          ∀ ⦃t_coeff : ℝ⦄, t_coeff ∈ Icc 0 1 →
            ‖t_coeff • s + (1 - t_coeff) • t‖ ^ p ≤
              t_coeff * ‖s‖ ^ p + (1 - t_coeff) * ‖t‖ ^ p -
                xuWeight p t_coeff * g ‖s - t‖ := by
  rintro ⟨g, _, hg_mono, _, hg0, hg_ineq⟩
  obtain ⟨hu, hv, hmid, hdiff⟩ := pi_fin_two_corner_norms
  set s : Fin 2 → ℝ := r • ![1, 1]
  set t : Fin 2 → ℝ := r • ![1, -1]
  have hs : s ∈ closedBall (0 : Fin 2 → ℝ) r := by
    rw [mem_closedBall_zero_iff, show ‖s‖ = r by rw [norm_smul_of_nonneg hr.le, hu, mul_one]]
  have ht : t ∈ closedBall (0 : Fin 2 → ℝ) r := by
    rw [mem_closedBall_zero_iff, show ‖t‖ = r by rw [norm_smul_of_nonneg hr.le, hv, mul_one]]
  have hineq := hg_ineq hs ht (t_coeff := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid_norm : ‖(1 / 2 : ℝ) • s + (1 - 1 / 2 : ℝ) • t‖ = r := by
    have hvec : (1 / 2 : ℝ) • s + (1 - 1 / 2 : ℝ) • t =
        r • ((2 : ℝ)⁻¹ • ((![1, 1] : Fin 2 → ℝ) + ![1, -1])) := by
      dsimp [s, t]
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        smul_add, smul_comm (2 : ℝ)⁻¹ r, smul_comm (2 : ℝ)⁻¹ r, ← smul_add]
    rw [hvec, norm_smul_of_nonneg hr.le, hmid, mul_one]
  have hdiff_norm : ‖s - t‖ = 2 * r := by
    rw [show s - t = r • ((![1, 1] : Fin 2 → ℝ) - ![1, -1]) by dsimp [s, t]; rw [smul_sub],
      norm_smul_of_nonneg hr.le, hdiff, mul_comm]
  have hs_norm : ‖s‖ = r := by
    rw [show s = r • ![1, 1] from rfl, norm_smul_of_nonneg hr.le, hu, mul_one]
  have ht_norm : ‖t‖ = r := by
    rw [show t = r • ![1, -1] from rfl, norm_smul_of_nonneg hr.le, hv, mul_one]
  rw [hmid_norm, hs_norm, ht_norm, hdiff_norm, xuWeight_half] at hineq
  have hg_pos : 0 < g (2 * r) := by
    rw [← hg0]
    exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity)) (by positivity)
  have hw_pos : 0 < (2 : ℝ) ^ (-p) := by positivity
  linarith [mul_pos hw_pos hg_pos]

end XuInequality
