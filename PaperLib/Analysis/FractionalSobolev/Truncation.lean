module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import TauCeti.MeasureTheory.Function.Lp.Order

import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Positive-Part Level Truncations and Fractional Dirichlet Monotonicity

For nonnegative level thresholds `0 ≤ c`, this module develops the shifted positive-part level
truncation `(u - c)_+ = max (u - c) 0` on `L^p`, `L^2` (via `MeasureTheory.Lp.posPartAbove`),
and the real fractional Sobolev Hilbert space `PaperLib.RealFracSobolev E s` (`0 < s < 1`):

1. **Pointwise real inequalities**:
   nonnegativity, modulus contraction (`0 ≤ c`, together with sharpness for `c < 0`), `1`-Lipschitz
   continuity, monotonicity
   `(max (a - c) 0 - max (b - c) 0)² ≤ (a - b)(max (a - c) 0 - max (b - c) 0)`,
   square splitting `((a - b) - ((a - c)_+ - (b - c)_+))² + ((a - c)_+ - (b - c)_+)² ≤ (a - b)²`,
   quadratic Markov domination `(a - c)_+ ≤ a² / c` (`0 < c`), multiplicative coercivity, and
   relative level-shift stability `|(a - c)_+ - (a - d)_+| ≤ (|c - d| / min c d) |a|` (`0 < c, d`).
2. **Measure-agnostic `L^p` and `L^2` level truncation (`MeasureTheory.Lp.posPartAbove`)**:
   `eLpNorm` and `MemLp` stability for arbitrary `p : ℝ≥0∞` and measures `μ`, `1`-Lipschitz norm
   contraction, tower composition `((f - c)_+ - d)_+ = (f - (c + d))_+`, joint Lipschitz stability
   and continuity in `(f, c)` for `0 < c, d`, `L^1` integrability and Markov bound
   `∫ (f - c)_+ dμ ≤ ‖f‖² / c` (`0 < c`) on `L^2(μ)`, and `L^2(μ)` inner product coercivity
   `0 ≤ ‖(f - c)_+‖² ≤ ⟪f, (f - c)_+⟫_ℝ`.
3. **Fractional Sobolev level truncation (`posPartSub`) and Dirichlet form monotonicity**:
   Gagliardo difference-quotient subadditivity `G_s(f - (f - c)_+) + G_s((f - c)_+) ≤ G_s(f)`,
   closure of `RealFracSobolev E s` (`0 < s < 1`) under `posPartSub`, seminorm splitting
   `[u - v]_{H^s}² + [v]_{H^s}² ≤ [u]_{H^s}²`, and polarization coercivity
   `0 ≤ [v]_{H^s}² ≤ B_s(u, v)` and `0 ≤ ‖v‖_{H^s}² ≤ ⟪u, v⟫_{H^s}` for `v = u.posPartSub`.
4. **Strict seminorm positivity and domain-authentic witnesses**:
   strict positive definiteness `fracSeminormSq u = 0 ↔ u = 0` for `[Nontrivial E]` and `0 ≤ s`,
   a concrete smooth bump witness on `EuclideanSpace ℝ (Fin 1)` at `s = 1 / 2` with `c > 0`,
   `v ≠ 0`, `v ≠ u`, and `0 < fracDirichletForm u v`, and failure of `MemLp` for `x ↦ max (0 - c) 0`
   whenever `c < 0` on nontrivial Euclidean spaces.

## Main declarations

* `TauCeti.RealFracSobolev.sub_posPart_sub_sq_add_sq_le`,
  `TauCeti.RealFracSobolev.posPart_sub_le_sq_div`,
  `TauCeti.RealFracSobolev.abs_posPart_sub_level_sub_le`:
  pointwise square-splitting, quadratic Markov, and relative level-shift inequalities.
* `TauCeti.RealFracSobolev.eLpNorm_posPart_sub_le`, `MeasureTheory.MemLp.posPart_sub`,
  `TauCeti.RealFracSobolev.norm_posPartAbove_sub_le`,
  `TauCeti.RealFracSobolev.continuousOn_posPartAbove_of_pos`,
  `TauCeti.RealFracSobolev.integral_posPartAbove_le`,
  `TauCeti.RealFracSobolev.inner_posPartAbove_nonneg`:
  `L^p` and `L^2` joint stability, Markov `L^1` bound, and coercivity for `Lp.posPartAbove`.
* `TauCeti.RealFracSobolev.posPartSub`, `TauCeti.RealFracSobolev.toLp_posPartSub`,
  `TauCeti.RealFracSobolev.fracSeminormSq_sub_posPartSub_add_le`,
  `TauCeti.RealFracSobolev.fracSeminormSq_posPartSub_le_fracDirichletForm`,
  `TauCeti.RealFracSobolev.fracDirichletForm_posPartSub_nonneg`,
  `TauCeti.RealFracSobolev.norm_posPartSub_le`:
  fractional Sobolev level truncation and nonlocal Dirichlet form monotonicity (`0 < s < 1`).
* `TauCeti.RealFracSobolev.fracSeminormSq_eq_zero_iff`,
  `TauCeti.RealFracSobolev.exists_posPartSub_pos_fracDirichletForm`,
  `TauCeti.RealFracSobolev.not_memLp_posPart_sub_zero_oneDim`:
  strict seminorm positivity and positive/negative witnesses on Euclidean spaces.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### 1. Pointwise Real Inequalities for Shifted Positive Parts -/

section RealInequalities

/-- The shifted positive part `max (a - c) 0` is nonnegative for all `c, a : ℝ`. -/
theorem posPart_sub_nonneg (c a : ℝ) : 0 ≤ max (a - c) 0 :=
  le_max_right _ _

/-- For `0 ≤ c`, the shifted positive part `max (a - c) 0` has absolute value at most `|a|`. -/
theorem posPart_sub_le_abs {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : |max (a - c) 0| ≤ |a| := by
  rw [abs_of_nonneg (posPart_sub_nonneg c a)]
  exact max_le ((sub_le_self a hc).trans (le_abs_self a)) (abs_nonneg a)

/-- Sharpness of `0 ≤ c` in `posPart_sub_le_abs`: for every `c < 0`, there exists `a : ℝ`
(namely `a = 0`) with `|a| < |max (a - c) 0|`. -/
theorem exists_gt_abs_posPart_sub_of_neg {c : ℝ} (hc : c < 0) :
    ∃ a : ℝ, |a| < |max (a - c) 0| :=
  ⟨0, by simp [max_eq_left (by linarith : 0 ≤ -c), abs_of_pos (neg_pos.mpr hc), hc]⟩

/-- `1`-Lipschitz contraction of the shifted positive part `a ↦ max (a - c) 0`. -/
theorem abs_posPart_sub_sub_le (c a b : ℝ) :
    |max (a - c) 0 - max (b - c) 0| ≤ |a - b| := by
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (a - c) (b - c) 0

/-- Monotone `1`-Lipschitz coercivity for `a ↦ max (a - c) 0`:
`(max (a - c) 0 - max (b - c) 0)² ≤ (a - b) * (max (a - c) 0 - max (b - c) 0)`. -/
theorem sq_posPart_sub_sub_le_mul (c a b : ℝ) :
    (max (a - c) 0 - max (b - c) 0) ^ 2 ≤ (a - b) * (max (a - c) 0 - max (b - c) 0) := by
  have hlip := abs_posPart_sub_sub_le c a b
  rcases le_total b a with hba | hab
  · have hmono : 0 ≤ max (a - c) 0 - max (b - c) 0 :=
      sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hba c))
    rw [abs_of_nonneg hmono, abs_of_nonneg (sub_nonneg.mpr hba)] at hlip
    nlinarith
  · have hmono : max (a - c) 0 - max (b - c) 0 ≤ 0 :=
      sub_nonpos.mpr (max_le_max_right 0 (sub_le_sub_right hab c))
    rw [abs_of_nonpos hmono, abs_of_nonpos (sub_nonpos.mpr hab)] at hlip
    nlinarith

/-- Orthogonal-type square splitting for `a ↦ max (a - c) 0`:
`((a - b) - (max (a - c) 0 - max (b - c) 0))² + (max (a - c) 0 - max (b - c) 0)² ≤ (a - b)²`. -/
theorem sub_posPart_sub_sq_add_sq_le (c a b : ℝ) :
    ((a - b) - (max (a - c) 0 - max (b - c) 0)) ^ 2 +
      (max (a - c) 0 - max (b - c) 0) ^ 2 ≤ (a - b) ^ 2 := by
  nlinarith [sq_posPart_sub_sub_le_mul c a b]

/-- Quadratic Markov domination: for `0 < c` and every `a : ℝ`, `max (a - c) 0 ≤ a² / c`. -/
theorem posPart_sub_le_sq_div {c : ℝ} (hc : 0 < c) (a : ℝ) :
    max (a - c) 0 ≤ a ^ 2 / c := by
  refine max_le ((le_div_iff₀ hc).mpr ?_) (div_nonneg (sq_nonneg a) hc.le)
  nlinarith [sq_nonneg (a - c / 2), sq_nonneg c]

/-- Algebraic identity `(a - c) * max (a - c) 0 = (max (a - c) 0)²`. -/
theorem sub_mul_posPart_sub_eq_sq (c a : ℝ) :
    (a - c) * max (a - c) 0 = max (a - c) 0 ^ 2 := by
  rcases le_total (a - c) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h, sq]

/-- Pointwise multiplicative coercivity: for `0 ≤ c` and every `a : ℝ`,
`max (a - c) 0 ^ 2 ≤ a * max (a - c) 0`. -/
theorem posPart_sub_sq_le_mul {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    max (a - c) 0 ^ 2 ≤ a * max (a - c) 0 := by
  have hnn : 0 ≤ c * max (a - c) 0 := mul_nonneg hc (posPart_sub_nonneg c a)
  linarith [sub_mul_posPart_sub_eq_sq c a]

/-- For `0 ≤ c` and every `a : ℝ`, `0 ≤ a * max (a - c) 0`. -/
theorem mul_posPart_sub_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    0 ≤ a * max (a - c) 0 :=
  (sq_nonneg _).trans (posPart_sub_sq_le_mul hc a)

/-- Relative level-shift Lipschitz bound: for `0 < c`, `0 < d`, and every `a : ℝ`,
`|max (a - c) 0 - max (a - d) 0| ≤ (|c - d| / min c d) * |a|`. -/
theorem abs_posPart_sub_level_sub_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (a : ℝ) :
    |max (a - c) 0 - max (a - d) 0| ≤ |c - d| / min c d * |a| := by
  have hm : 0 < min c d := lt_min hc hd
  rcases le_or_gt a (min c d) with ha | ha
  · have hac : a - c ≤ 0 := sub_nonpos.mpr (ha.trans (min_le_left c d))
    have had : a - d ≤ 0 := sub_nonpos.mpr (ha.trans (min_le_right c d))
    rw [max_eq_right hac, max_eq_right had, sub_self, abs_zero]
    positivity
  · have hma : min c d ≤ |a| := ha.le.trans (le_abs_self a)
    have h1 : (1 : ℝ) ≤ |a| / min c d := (one_le_div hm).mpr hma
    have hlip : |max (a - c) 0 - max (a - d) 0| ≤ |c - d| := by
      have hdiff : (a - c) - (a - d) = -(c - d) := by ring
      simpa only [hdiff, abs_neg] using abs_max_sub_max_le_abs (a - c) (a - d) 0
    calc |max (a - c) 0 - max (a - d) 0|
        ≤ |c - d| * 1 := by linarith
      _ ≤ |c - d| * (|a| / min c d) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |c - d| / min c d * |a| := by ring

end RealInequalities

/-! ### 2. `L^p` and `L^2` Positive-Part Level Truncations -/

section LpTruncation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `eLpNorm` contraction for `x ↦ max (f x - c) 0` at any nonnegative level `0 ≤ c`, exponent
`p : ℝ≥0∞`, and measure `μ`. -/
theorem eLpNorm_posPart_sub_le {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ max (f x - c) 0) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hmeas : AEStronglyMeasurable (fun x ↦ max (f x - c) 0) μ :=
      ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hf
    exact eLpNorm_mono hmeas fun x ↦ by
      simpa only [Real.norm_eq_abs] using posPart_sub_le_abs hc (f x)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- Shifted positive-part truncation at level `0 ≤ c` preserves `MemLp f p μ` for any `p : ℝ≥0∞`
and any measure `μ`. -/
theorem _root_.MeasureTheory.MemLp.posPart_sub {p : ℝ≥0∞} {f : α → ℝ} (hf : MemLp f p μ)
    {c : ℝ} (hc : 0 ≤ c) : MemLp (fun x ↦ max (f x - c) 0) p μ :=
  (TauCeti.lipschitzWith_max_sub_const_zero c).comp_memLp
    (max_eq_right (sub_nonpos.mpr hc) : max ((0 : ℝ) - c) 0 = 0) hf

@[simp, grind =]
theorem posPartAbove_zero_apply {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) :
    Lp.posPartAbove hc (0 : Lp ℝ p μ) = 0 :=
  (Lp.posPartAbove_eq_zero_iff hc).mpr ((Lp.coeFn_zero ℝ p μ).mono fun _ hx ↦ hx.symm ▸ hc)

/-- Tower composition law for nonnegative level truncations:
`Lp.posPartAbove hd (Lp.posPartAbove hc f) = Lp.posPartAbove (add_nonneg hc hd) f`. -/
theorem posPartAbove_posPartAbove {p : ℝ≥0∞} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (f : Lp ℝ p μ) :
    Lp.posPartAbove hd (Lp.posPartAbove hc f) = Lp.posPartAbove (add_nonneg hc hd) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_posPartAbove hd (Lp.posPartAbove hc f), Lp.coeFn_posPartAbove hc f,
    Lp.coeFn_posPartAbove (add_nonneg hc hd) f] with x h1 h2 h3
  rw [h1, h2, h3]
  rcases le_total (f x - c) 0 with hfc | hfc
  · rw [max_eq_right hfc, zero_sub, max_eq_right (neg_nonpos.mpr hd),
      max_eq_right (by linarith : f x - (c + d) ≤ 0)]
  · rw [max_eq_left hfc, sub_sub]

/-- `1`-Lipschitz bound `‖Lp.posPartAbove hc f - Lp.posPartAbove hc g‖ ≤ ‖f - g‖` at a fixed level
`0 ≤ c`. -/
theorem norm_posPartAbove_sub_posPartAbove_le {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (f g : Lp ℝ p μ) :
    ‖Lp.posPartAbove hc f - Lp.posPartAbove hc g‖ ≤ ‖f - g‖ := by
  simpa only [one_mul] using
    (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (f := Lp.posPartAbove hc f - Lp.posPartAbove hc g)
      (g := f - g) (by
        filter_upwards [Lp.coeFn_sub (Lp.posPartAbove hc f) (Lp.posPartAbove hc g),
          Lp.coeFn_sub f g, Lp.coeFn_posPartAbove hc f, Lp.coeFn_posPartAbove hc g]
          with x h1 h2 hf hg
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply, hf, hg, Real.norm_eq_abs, Real.norm_eq_abs,
          one_mul]
        exact abs_posPart_sub_sub_le c (f x) (g x)))

/-- `Lp.posPartAbove hc` is `1`-Lipschitz on `Lp ℝ p μ` when `1 ≤ p`. -/
theorem lipschitzWith_posPartAbove {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith 1 (Lp.posPartAbove hc : Lp ℝ p μ → Lp ℝ p μ) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      norm_posPartAbove_sub_posPartAbove_le hc f g

/-- Relative level-shift stability in `Lp ℝ p μ` for `0 < c` and `0 < d`:
`‖Lp.posPartAbove hc.le g - Lp.posPartAbove hd.le g‖ ≤ (|c - d| / min c d) * ‖g‖`. -/
theorem norm_posPartAbove_level_sub_le {p : ℝ≥0∞} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (g : Lp ℝ p μ) :
    ‖Lp.posPartAbove hc.le g - Lp.posPartAbove hd.le g‖ ≤ |c - d| / min c d * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (Lp.posPartAbove hc.le g) (Lp.posPartAbove hd.le g),
    Lp.coeFn_posPartAbove hc.le g, Lp.coeFn_posPartAbove hd.le g] with x hsub hc_ae hd_ae
  rw [hsub, Pi.sub_apply, hc_ae, hd_ae, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_posPart_sub_level_sub_le hc hd (g x)

/-- **Joint Lipschitz stability of `Lp.posPartAbove` in `(f, c)`** for `1 ≤ p`, `0 < c`, and
`0 < d`:
`‖Lp.posPartAbove hc.le f - Lp.posPartAbove hd.le g‖ ≤ ‖f - g‖ + (|c - d| / min c d) * ‖g‖`. -/
theorem norm_posPartAbove_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (f g : Lp ℝ p μ) :
    ‖Lp.posPartAbove hc.le f - Lp.posPartAbove hd.le g‖ ≤
      ‖f - g‖ + |c - d| / min c d * ‖g‖ := by
  calc ‖Lp.posPartAbove hc.le f - Lp.posPartAbove hd.le g‖
      = ‖(Lp.posPartAbove hc.le f - Lp.posPartAbove hc.le g) +
          (Lp.posPartAbove hc.le g - Lp.posPartAbove hd.le g)‖ := by congr 1; abel
    _ ≤ ‖Lp.posPartAbove hc.le f - Lp.posPartAbove hc.le g‖ +
          ‖Lp.posPartAbove hc.le g - Lp.posPartAbove hd.le g‖ := norm_add_le _ _
    _ ≤ ‖f - g‖ + |c - d| / min c d * ‖g‖ :=
        add_le_add (norm_posPartAbove_sub_posPartAbove_le hc.le f g)
          (norm_posPartAbove_level_sub_le hc hd g)

/-- Joint continuity on a set `S` for time-dependent level truncations `t ↦ (w(t) - r(t))_+`
whenever `w : T → Lp ℝ p μ` and `r : T → ℝ` are continuous on `S` and `0 < r t` on `S`. -/
theorem continuousOn_posPartAbove_of_pos {T : Type*} [TopologicalSpace T] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Set T} {w : T → Lp ℝ p μ} {r : T → ℝ} (hr_nn : ∀ t, 0 ≤ r t)
    (hr_pos : ∀ t ∈ S, 0 < r t) (hw : ContinuousOn w S) (hr : ContinuousOn r S) :
    ContinuousOn (fun t ↦ Lp.posPartAbove (hr_nn t) (w t)) S := by
  intro t₀ ht₀
  have hr₀ : 0 < r t₀ := hr_pos t₀ ht₀
  have hev : ∀ᶠ t in 𝓝[S] t₀, r t₀ / 2 < r t :=
    (hr t₀ ht₀).eventually (Ioi_mem_nhds (half_lt_self hr₀))
  have hlim : Tendsto (fun t ↦ ‖w t - w t₀‖ + |r t - r t₀| / (r t₀ / 2) * ‖w t₀‖) (𝓝[S] t₀)
      (𝓝 0) := by
    have hw0 : Tendsto (fun t ↦ ‖w t - w t₀‖) (𝓝[S] t₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hw t₀ ht₀)
    have hr0 : Tendsto (fun t ↦ |r t - r t₀| / (r t₀ / 2) * ‖w t₀‖) (𝓝[S] t₀) (𝓝 0) := by
      simpa only [Real.norm_eq_abs, zero_div, zero_mul] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp (hr t₀ ht₀)).div_const (r t₀ / 2)).mul_const ‖w t₀‖
    simpa only [add_zero] using hw0.add hr0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [hev] with t ht
  have hrt : 0 < r t := (half_pos hr₀).trans ht
  have hmin : r t₀ / 2 ≤ min (r t) (r t₀) := le_min ht.le (half_le_self hr₀.le)
  calc ‖Lp.posPartAbove (hr_nn t) (w t) - Lp.posPartAbove (hr_nn t₀) (w t₀)‖
      ≤ ‖w t - w t₀‖ + |r t - r t₀| / min (r t) (r t₀) * ‖w t₀‖ :=
        norm_posPartAbove_sub_le hrt hr₀ (w t) (w t₀)
    _ ≤ ‖w t - w t₀‖ + |r t - r t₀| / (r t₀ / 2) * ‖w t₀‖ := by gcongr

/-- Global joint continuity of `t ↦ (w(t) - r(t))_+` into `Lp ℝ p μ` for continuous `w`,
continuous `r`, and strictly positive threshold `0 < r t`. -/
theorem continuous_posPartAbove_of_pos {T : Type*} [TopologicalSpace T] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {w : T → Lp ℝ p μ} {r : T → ℝ} (hr_pos : ∀ t, 0 < r t)
    (hw : Continuous w) (hr : Continuous r) :
    Continuous (fun t ↦ Lp.posPartAbove (hr_pos t).le (w t)) := by
  rw [← continuousOn_univ]
  exact continuousOn_posPartAbove_of_pos (fun t ↦ (hr_pos t).le) (fun t _ ↦ hr_pos t)
    hw.continuousOn hr.continuousOn

/-- For `0 < c` and `f : Lp ℝ 2 μ`, the level truncation `Lp.posPartAbove hc.le f` is
`μ`-integrable (even when `μ` has infinite total measure). -/
theorem integrable_posPartAbove {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 μ) :
    Integrable (Lp.posPartAbove hc.le f) μ := by
  refine ((Lp.memLp f).integrable_sq.div_const c).mono' (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_posPartAbove hc.le f] with x hx
  rw [hx, Real.norm_of_nonneg (posPart_sub_nonneg c (f x))]
  exact posPart_sub_le_sq_div hc (f x)

/-- Markov `L¹`--`L²` bound: for `0 < c` and `f : Lp ℝ 2 μ`,
`∫ x, Lp.posPartAbove hc.le f x ∂μ ≤ ‖f‖ ^ 2 / c`. -/
theorem integral_posPartAbove_le {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 μ) :
    ∫ x, Lp.posPartAbove hc.le f x ∂μ ≤ ‖f‖ ^ 2 / c := by
  have hsq : ∫ x, f x ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  calc ∫ x, Lp.posPartAbove hc.le f x ∂μ
      ≤ ∫ x, f x ^ 2 / c ∂μ := by
        refine integral_mono_ae (integrable_posPartAbove hc f)
          ((Lp.memLp f).integrable_sq.div_const c) ?_
        filter_upwards [Lp.coeFn_posPartAbove hc.le f] with x hx
        exact hx ▸ posPart_sub_le_sq_div hc (f x)
    _ = (∫ x, f x ^ 2 ∂μ) / c := integral_div c _
    _ = ‖f‖ ^ 2 / c := by rw [hsq]

/-- `L²` inner product coercivity: for `0 ≤ c` and `f : Lp ℝ 2 μ`,
`‖Lp.posPartAbove hc f‖ ^ 2 ≤ ⟪f, Lp.posPartAbove hc f⟫_ℝ`. -/
theorem norm_posPartAbove_sq_le_inner {c : ℝ} (hc : 0 ≤ c) (f : Lp ℝ 2 μ) :
    ‖Lp.posPartAbove hc f‖ ^ 2 ≤ ⟪f, Lp.posPartAbove hc f⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner (Lp.posPartAbove hc f) (Lp.posPartAbove hc f))
    (L2.integrable_inner f (Lp.posPartAbove hc f)) ?_
  filter_upwards [Lp.coeFn_posPartAbove hc f] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  simpa only [sq, mul_comm (f x)] using posPart_sub_sq_le_mul hc (f x)

/-- `L²` inner product nonnegativity: for `0 ≤ c` and `f : Lp ℝ 2 μ`,
`0 ≤ ⟪f, Lp.posPartAbove hc f⟫_ℝ`. -/
theorem inner_posPartAbove_nonneg {c : ℝ} (hc : 0 ≤ c) (f : Lp ℝ 2 μ) :
    0 ≤ ⟪f, Lp.posPartAbove hc f⟫_ℝ :=
  (sq_nonneg _).trans (norm_posPartAbove_sq_le_inner hc f)

end LpTruncation

/-! ### 3. Fractional Sobolev Level Truncations and Dirichlet Form Monotonicity -/

section FracSobolevTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polarization identity for the homogeneous fractional seminorm squared:
`fracSeminormSq (u - v) = fracSeminormSq u - 2 * fracDirichletForm u v + fracSeminormSq v`. -/
theorem fracSeminormSq_sub {s : ℝ} (u v : RealFracSobolev E s) :
    fracSeminormSq (u - v) = fracSeminormSq u - 2 * fracDirichletForm u v + fracSeminormSq v := by
  rw [fracSeminormSq_def, fracDirichletForm_sub_left, fracDirichletForm_sub_right,
    fracDirichletForm_sub_right, fracDirichletForm_symm v u, ← fracSeminormSq_def,
    ← fracSeminormSq_def]
  ring

private theorem measurable_lintegral_enorm_sub_sq (w : Lp ℝ 2 (volume : Measure E)) :
    Measurable fun h : E ↦ ∫⁻ x : E, ‖w (x + h) - w x‖ₑ ^ 2 := by
  have heq : (fun h : E ↦ ∫⁻ x : E, ‖w (x + h) - w x‖ₑ ^ 2) =
      fun h : E ↦ ‖(volume : Measure E).translateLp 2 h w - w‖ₑ ^ 2 := by
    ext h
    have hmeas_diff : AEStronglyMeasurable (fun x : E ↦ w (x + h) - w x) volume :=
      ((Lp.aestronglyMeasurable w).comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving).sub
        (Lp.aestronglyMeasurable w)
    rw [Measure.enorm_translateLp_sub h w,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_diff]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [heq]
  exact (((Measure.continuous_translateLp ENNReal.ofNat_ne_top w).sub
    continuous_const).eNorm.measurable.pow_const 2)

private theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

/-- **Gagliardo joint subadditivity under level truncation**: for every `s : ℝ`, `0 ≤ c`, and
`f ∈ L²(E; ℝ)`,
`gagliardoLIntegral s (f - Lp.posPartAbove hc f) + gagliardoLIntegral s (Lp.posPartAbove hc f) ≤
gagliardoLIntegral s f`. -/
theorem gagliardoLIntegral_sub_posPartAbove_add_le (s : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s (f - Lp.posPartAbove hc f) + gagliardoLIntegral s (Lp.posPartAbove hc f) ≤
      gagliardoLIntegral s f := by
  set v : Lp ℝ 2 (volume : Measure E) := Lp.posPartAbove hc f
  rw [gagliardoLIntegral_def, gagliardoLIntegral_def, gagliardoLIntegral_def]
  have hm_outer : Measurable fun h : E ↦
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖(f - v) (x + h) - (f - v) x‖ₑ ^ 2 :=
    (by fun_prop : Measurable fun h : E ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))).mul
      (measurable_lintegral_enorm_sub_sq (f - v))
  rw [← lintegral_add_left hm_outer]
  refine lintegral_mono fun h ↦ ?_
  rw [← mul_add]
  have hm_inner : AEMeasurable (fun x : E ↦ ‖(f - v) (x + h) - (f - v) x‖ₑ ^ 2) volume :=
    ((((Lp.aestronglyMeasurable (f - v)).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume h).quasiMeasurePreserving).sub
      (Lp.aestronglyMeasurable (f - v))).eNorm.pow_const 2)
  have hinner : (∫⁻ x : E, ‖(f - v) (x + h) - (f - v) x‖ₑ ^ 2) +
      (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2) ≤ ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2 := by
    rw [← lintegral_add_left' hm_inner]
    refine lintegral_mono_ae ?_
    filter_upwards [Lp.coeFn_sub f v,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub f v),
      Lp.coeFn_posPartAbove hc f,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_posPartAbove hc f)] with x hsub hsub_h hv hv_h
    simp only [Function.comp_apply] at hsub_h hv_h
    rw [hsub_h, hsub, Pi.sub_apply, Pi.sub_apply, hv_h, hv,
      show (f (x + h) - max (f (x + h) - c) 0) - (f x - max (f x - c) 0) =
        (f (x + h) - f x) - (max (f (x + h) - c) 0 - max (f x - c) 0) by ring]
    have hsq_enorm : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
    rw [hsq_enorm, hsq_enorm, hsq_enorm, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sub_posPart_sub_sq_add_sq_le c (f (x + h)) (f x))
  gcongr

/-- Gagliardo contraction under level truncation: for every `s : ℝ`, `0 ≤ c`, and `f ∈ L²(E; ℝ)`,
`gagliardoLIntegral s (Lp.posPartAbove hc f) ≤ gagliardoLIntegral s f`. -/
theorem gagliardoLIntegral_posPartAbove_le (s : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s (Lp.posPartAbove hc f) ≤ gagliardoLIntegral s f :=
  le_add_self.trans (gagliardoLIntegral_sub_posPartAbove_add_le s hc f)

private theorem mem_sobolev_posPartAbove {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (Lp.posPartAbove hc u.toLp))) := by
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp (Lp.posPartAbove hc u.toLp))
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow hs₀.ne']
    rw [hzero]
    exact MemLp.zero
  · have hle_gag := gagliardoLIntegral_posPartAbove_le s hc u.toLp
    rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ (Lp.posPartAbove hc u.toLp),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hle_gag
    have hle_four :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal (fracSeminormSq u) :=
      ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
        (gagliardoConst_ne_top hs₀ hs₁) hle_gag
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle_four.trans_lt ENNReal.ofReal_lt_top).ne

/-- Positive-part level truncation `(u - c)_+` in `RealFracSobolev E s` for `0 < s < 1` and
`0 ≤ c`. -/
def posPartSub {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) : RealFracSobolev E s :=
  ⟨Lp.posPartAbove hc u.toLp, mem_sobolev_posPartAbove hs₀ hs₁ hc u⟩

@[simp, grind =]
theorem toLp_posPartSub {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    (posPartSub hs₀ hs₁ hc u).toLp = Lp.posPartAbove hc u.toLp := by
  rfl

@[simp, grind =]
theorem posPartSub_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c) :
    posPartSub hs₀ hs₁ hc (0 : RealFracSobolev E s) = 0 :=
  RealFracSobolev.ext (by simp)

/-- The `L²` representative of `u.posPartSub hs₀ hs₁ hc` agrees almost everywhere with
`x ↦ max (u.toLp x - c) 0`. -/
theorem posPartSub_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    (posPartSub hs₀ hs₁ hc u).toLp =ᵐ[volume] fun x : E ↦ max (u.toLp x - c) 0 :=
  Lp.coeFn_posPartAbove hc u.toLp

/-- `u.posPartSub hs₀ hs₁ hc` is nonnegative almost everywhere. -/
theorem posPartSub_nonneg_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    ∀ᵐ x ∂volume, 0 ≤ posPartSub hs₀ hs₁ hc u x :=
  (Lp.coeFn_posPartAbove hc u.toLp).mono fun _ hx ↦ hx ▸ posPart_sub_nonneg c _

/-- `L²` norm contraction for `RealFracSobolev.posPartSub`:
`‖(u.posPartSub hs₀ hs₁ hc).toLp‖ ≤ ‖u.toLp‖`. -/
theorem norm_toLp_posPartSub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    ‖(posPartSub hs₀ hs₁ hc u).toLp‖ ≤ ‖u.toLp‖ :=
  Lp.norm_posPartAbove_le hc u.toLp

/-- Essential upper bound characterization in `RealFracSobolev E s`:
`u.posPartSub hs₀ hs₁ hc = 0 ↔ ∀ᵐ x ∂volume, u.toLp x ≤ c`. -/
theorem posPartSub_eq_zero_iff_ae_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    posPartSub hs₀ hs₁ hc u = 0 ↔ ∀ᵐ x ∂volume, u.toLp x ≤ c := by
  rw [← toLp_injective.eq_iff, toLp_posPartSub, toLp_zero]
  exact Lp.posPartAbove_eq_zero_iff hc

/-- If `u` vanishes almost everywhere outside `Ω`, then `u.posPartSub hs₀ hs₁ hc` also vanishes
almost everywhere outside `Ω`. -/
theorem posPartSub_eq_zero_ae_of_eq_zero_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ}
    (hc : 0 ≤ c) {u : RealFracSobolev E s} {Ω : Set E}
    (hu : ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0) :
    ∀ᵐ x ∂volume, x ∉ Ω → (posPartSub hs₀ hs₁ hc u).toLp x = 0 := by
  filter_upwards [posPartSub_toLp_ae hs₀ hs₁ hc u, hu] with x htrunc hx hxΩ
  rw [htrunc, hx hxΩ, zero_sub, max_eq_right (neg_nonpos.mpr hc)]

/-- **Fractional seminorm splitting under level truncation**: for `0 < s < 1`, `0 ≤ c`, and
`u : RealFracSobolev E s`,
`fracSeminormSq (u - u.posPartSub hs₀ hs₁ hc) + fracSeminormSq (u.posPartSub hs₀ hs₁ hc) ≤
fracSeminormSq u`. -/
theorem fracSeminormSq_sub_posPartSub_add_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ}
    (hc : 0 ≤ c) (u : RealFracSobolev E s) :
    fracSeminormSq (u - posPartSub hs₀ hs₁ hc u) + fracSeminormSq (posPartSub hs₀ hs₁ hc u) ≤
      fracSeminormSq u := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ w : RealFracSobolev E s, fracSeminormSq w = 0 := fun w ↦ by
      rw [fracSeminormSq_eq_integral hs₀.le]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    rw [hzero, hzero, hzero, add_zero]
  · set v := posPartSub hs₀ hs₁ hc u
    have hle_gag : gagliardoLIntegral s (u - v).toLp + gagliardoLIntegral s v.toLp ≤
        gagliardoLIntegral s u.toLp := by
      simpa only [v, toLp_sub, toLp_posPartSub] using
        gagliardoLIntegral_sub_posPartAbove_add_le s hc u.toLp
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (u - v),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ v,
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u, ← mul_add,
      ← ENNReal.ofReal_add (fracSeminormSq_nonneg _) (fracSeminormSq_nonneg _)] at hle_gag
    have hof := ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
      (gagliardoConst_ne_top hs₀ hs₁) hle_gag
    exact (ENNReal.ofReal_le_ofReal_iff (fracSeminormSq_nonneg u)).mp hof

/-- Fractional seminorm contraction under level truncation (`0 < s < 1`, `0 ≤ c`):
`fracSeminormSq (u.posPartSub hs₀ hs₁ hc) ≤ fracSeminormSq u`. -/
theorem fracSeminormSq_posPartSub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    fracSeminormSq (posPartSub hs₀ hs₁ hc u) ≤ fracSeminormSq u := by
  linarith [fracSeminormSq_sub_posPartSub_add_le hs₀ hs₁ hc u,
    fracSeminormSq_nonneg (u - posPartSub hs₀ hs₁ hc u)]

/-- Full `H^s` norm contraction under level truncation (`0 < s < 1`, `0 ≤ c`):
`‖u.posPartSub hs₀ hs₁ hc‖ ≤ ‖u‖`. -/
theorem norm_posPartSub_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    ‖posPartSub hs₀ hs₁ hc u‖ ≤ ‖u‖ := by
  have hlp : ‖(posPartSub hs₀ hs₁ hc u).toLp‖ ^ 2 ≤ ‖u.toLp‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_posPartSub_le hs₀ hs₁ hc u) 2
  have hsq : ‖posPartSub hs₀ hs₁ hc u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    linarith [fracSeminormSq_posPartSub_le hs₀ hs₁ hc u]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- **Fractional Dirichlet form coercivity on level truncations**: for `0 < s < 1`, `0 ≤ c`, and
`u : RealFracSobolev E s`,
`fracSeminormSq (u.posPartSub hs₀ hs₁ hc) ≤ fracDirichletForm u (u.posPartSub hs₀ hs₁ hc)`. -/
theorem fracSeminormSq_posPartSub_le_fracDirichletForm {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {c : ℝ} (hc : 0 ≤ c) (u : RealFracSobolev E s) :
    fracSeminormSq (posPartSub hs₀ hs₁ hc u) ≤
      fracDirichletForm u (posPartSub hs₀ hs₁ hc u) := by
  have hsplit := fracSeminormSq_sub_posPartSub_add_le hs₀ hs₁ hc u
  rw [fracSeminormSq_sub] at hsplit
  linarith

/-- Nonnegativity of the fractional Dirichlet bilinear form tested against `u.posPartSub`
(`0 < s < 1`, `0 ≤ c`): `0 ≤ fracDirichletForm u (u.posPartSub hs₀ hs₁ hc)`. -/
theorem fracDirichletForm_posPartSub_nonneg {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ}
    (hc : 0 ≤ c) (u : RealFracSobolev E s) :
    0 ≤ fracDirichletForm u (posPartSub hs₀ hs₁ hc u) :=
  (fracSeminormSq_nonneg _).trans (fracSeminormSq_posPartSub_le_fracDirichletForm hs₀ hs₁ hc u)

/-- Full `H^s` inner product coercivity on level truncations (`0 < s < 1`, `0 ≤ c`):
`‖u.posPartSub hs₀ hs₁ hc‖ ^ 2 ≤ ⟪u, u.posPartSub hs₀ hs₁ hc⟫_ℝ`. -/
theorem norm_posPartSub_sq_le_inner {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    ‖posPartSub hs₀ hs₁ hc u‖ ^ 2 ≤ ⟪u, posPartSub hs₀ hs₁ hc u⟫_ℝ := by
  rw [norm_sq_eq, inner_def, toLp_posPartSub]
  exact add_le_add (fracSeminormSq_posPartSub_le_fracDirichletForm hs₀ hs₁ hc u)
    (norm_posPartAbove_sq_le_inner hc u.toLp)

/-- Full `H^s` inner product nonnegativity on level truncations (`0 < s < 1`, `0 ≤ c`):
`0 ≤ ⟪u, u.posPartSub hs₀ hs₁ hc⟫_ℝ`. -/
theorem inner_posPartSub_nonneg {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {c : ℝ} (hc : 0 ≤ c)
    (u : RealFracSobolev E s) :
    0 ≤ ⟪u, posPartSub hs₀ hs₁ hc u⟫_ℝ :=
  (sq_nonneg _).trans (norm_posPartSub_sq_le_inner hs₀ hs₁ hc u)

end FracSobolevTruncation

/-! ### 4. Strict Seminorm Positivity and Domain-Authentic Witnesses -/

section StrictPositivityAndGeneralSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On any nontrivial finite-dimensional real inner product space `E` and for any `0 ≤ s`,
`fracSeminormSq u = 0` holds if and only if `u = 0` (including the critical case `2s = dim E`). -/
theorem fracSeminormSq_eq_zero_iff [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    (u : RealFracSobolev E s) :
    fracSeminormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ fracSeminormSq_zero⟩
  have hw0 : u.weightedFourier = 0 := by
    rw [fracSeminormSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have hξ_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp
  have hf_ae : u.fourierLp =ᵐ[volume] 0 := by
    filter_upwards [weightedFourier_ae hs u,
      hw0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E), hξ_ne] with ξ hwf hz hne
    have hrpow : ((2 * π * ‖ξ‖) ^ s : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hne)) s).ne'
    have hsmul : ((2 * π * ‖ξ‖) ^ s : ℝ) • u.fourierLp ξ = 0 := hwf.symm.trans hz
    exact (smul_eq_zero.mp hsmul).resolve_left hrpow
  have hf0 : u.fourierLp = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hf_ae
  have hlp0 : u.toLp = 0 := norm_eq_zero.mp ((norm_fourierLp u).symm.trans (by simp [hf0]))
  exact toLp_injective (hlp0.trans toLp_zero.symm)

/-- On any nontrivial finite-dimensional real inner product space `E` and for any `0 ≤ s`,
`0 < fracSeminormSq u` holds if and only if `u ≠ 0`. -/
theorem fracSeminormSq_pos_iff [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    (u : RealFracSobolev E s) :
    0 < fracSeminormSq u ↔ u ≠ 0 := by
  refine ⟨fun hpos hu0 ↦ by simp [hu0] at hpos, fun hne ↦ ?_⟩
  exact lt_of_le_of_ne (fracSeminormSq_nonneg u)
    (Ne.symm ((fracSeminormSq_eq_zero_iff hs u).not.mpr hne))

/-- **Hypothesis-sharpness witness (`c < 0`)**: on any nontrivial finite-dimensional real inner
product space `E`, for every finite exponent `p` (`p ≠ ∞`) and every negative level `c < 0`, the
shifted positive part of the zero function `x ↦ max (0 - c) 0` does **not** belong to
`MemLp _ p volume`. -/
theorem not_memLp_posPart_sub_zero_of_neg [Nontrivial E] {p : ℝ≥0∞} (hp : p ≠ ∞)
    {c : ℝ} (hc : c < 0) :
    ¬ MemLp (fun _ : E ↦ max ((0 : ℝ) - c) 0) p volume := by
  rw [memLp_const_iff hp]
  push Not
  refine ⟨?_, ?_⟩
  · rw [zero_sub, max_eq_left (by linarith : 0 ≤ -c)]
    linarith
  · simp

end StrictPositivityAndGeneralSharpness

section OneDimWitnesses

/-- **Concrete positive witness on `EuclideanSpace ℝ (Fin 1)` at `s = 1 / 2`**: there exist a
smooth compactly supported element `u : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) (1 / 2)` and a
strictly positive level `c > 0` such that `v = u.posPartSub ...` is nonzero, strictly distinct
from `u`, and satisfies `0 < fracSeminormSq v` and `0 < fracDirichletForm u v`. -/
theorem exists_posPartSub_pos_fracDirichletForm :
    ∃ (u : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) (1 / 2)) (c : ℝ) (hc : 0 < c),
      posPartSub (by norm_num) (by norm_num) hc.le u ≠ 0 ∧
      posPartSub (by norm_num) (by norm_num) hc.le u ≠ u ∧
      0 < fracSeminormSq (posPartSub (by norm_num) (by norm_num) hc.le u) ∧
      0 < fracDirichletForm u (posPartSub (by norm_num) (by norm_num) hc.le u) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let u : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
    ofCompactSupport b.contDiff b.hasCompactSupport
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hs₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hs₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let v := posPartSub hs₀ hs₁ hc.le u
  have hu_ae : u.toLp =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hv_ae : v.toLp =ᵐ[volume] fun x ↦ max (b x - 1 / 2) 0 := by
    filter_upwards [posPartSub_toLp_ae hs₀ hs₁ hc.le u, hu_ae] with x hvx hux
    rw [hvx, hux]
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    have hv0_lp : v.toLp = 0 := by rw [hv0, toLp_zero]
    have hv0_ae : v.toLp =ᵐ[volume] 0 := Lp.eq_zero_iff_ae_eq_zero.mp hv0_lp
    have hnull : ∀ᵐ x ∂volume, x ∉ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      filter_upwards [hv_ae, hv0_ae] with x hvx hz hx
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
      rw [Pi.zero_apply] at hz
      rw [hvx, hb1] at hz
      norm_num at hz
    have hmeas0 : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one).ne' hmeas0
  have hv_neu : v ≠ u := by
    intro hvu
    have hv_eq : v.toLp =ᵐ[volume] u.toLp := by rw [hvu]
    have hnull : ∀ᵐ x ∂volume, x ∉ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      filter_upwards [hv_ae, hu_ae, hv_eq] with x hvx hux heq hx
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
      rw [hvx, hux, hb1] at heq
      norm_num at heq
    have hmeas0 : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one).ne' hmeas0
  have hsem_pos : 0 < fracSeminormSq v :=
    (fracSeminormSq_pos_iff hs₀.le v).mpr hv_ne0
  have hdir_pos : 0 < fracDirichletForm u v :=
    hsem_pos.trans_le (fracSeminormSq_posPartSub_le_fracDirichletForm hs₀ hs₁ hc.le u)
  exact ⟨u, 1 / 2, hc, hv_ne0, hv_neu, hsem_pos, hdir_pos⟩

/-- **Concrete negative / sharpness witness on `EuclideanSpace ℝ (Fin 1)`**: for any `c < 0`,
`x ↦ max (0 - c) 0` does **not** belong to `MemLp _ 2 volume`. -/
theorem not_memLp_posPart_sub_zero_oneDim {c : ℝ} (hc : c < 0) :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ max ((0 : ℝ) - c) 0) 2 volume :=
  not_memLp_posPart_sub_zero_of_neg ENNReal.ofNat_ne_top hc

end OneDimWitnesses

end TauCeti.RealFracSobolev
