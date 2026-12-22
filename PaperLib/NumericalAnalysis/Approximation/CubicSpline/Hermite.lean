module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.HermiteBasis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Order.Interval.Subdivision

/-!
# Global Piecewise Cubic Hermite Interpolation, Monotonicity, and $C^2$ Gluing

Global piecewise cubic Hermite interpolation on strictly increasing real subdivisions
`x₀ < x₁ < ⋯ < x_{N+1}` together with the Fritsch--Carlson single-panel monotonicity
characterization, proved under standard Lean axioms:

1. **Fritsch--Carlson monotonicity characterization**: quadratic-discriminant criterion for
   `MonotoneOn` and `AntitoneOn` of `hermitePoly`, midpoint enclosure and endpoint-derivative
   bounds, sign compatibility with the secant slope, zero-secant equivalence, sufficient
   `[0, 3 m]²` box and sum criteria, and a strictly increasing cube witness with vanishing left
   derivative.
2. **Global piecewise cubic Hermite interpolant and $C^2$ gluing**: panel polynomials
   `panelHermitePoly`, global curve `piecewiseHermite`, cellwise polynomial agreement, global
   `C¹(ℝ)` smoothness, nodal value and derivative interpolation, piecewise-to-global monotonicity,
   and four-way `List.TFAE` equivalence characterizing `C²` regularity via interior
   second-derivative matching and the tridiagonal slope system.
3. **Cellwise bridges, linearity, uniqueness, and $C^1$ sharpness**: identification of
   `panelHermitePoly` and `piecewiseHermite` with `hermiteCellPoly` and `hermiteCell` across every
   cell and both outer half-lines, linearity in `(f, d)`, global cubic reproduction, uniqueness
   among `ContDiffOn ℝ 1` cellwise-cubic functions on `[x 0, x (Fin.last (N + 1))]`, and an
   explicit two-cell witness showing `C¹(ℝ)` regularity does not imply `C²` without slope coupling.

## Main definitions

* `PaperLib.CubicSpline.panelHermitePoly`: panel cubic Hermite polynomial on
  `[x k.castSucc, x k.succ]`.
* `PaperLib.CubicSpline.piecewiseHermite`: global piecewise cubic Hermite interpolant on `ℝ`.

## Main results

* `PaperLib.CubicSpline.monotoneOn_eval_hermitePoly_iff`,
  `PaperLib.CubicSpline.antitoneOn_eval_hermitePoly_iff`,
  `PaperLib.CubicSpline.le_midpoint_le_of_monotoneOn`,
  `PaperLib.CubicSpline.mul_secant_nonneg_of_monotoneOn_or_antitoneOn`,
  `PaperLib.CubicSpline.abs_sub_le_four_mul_abs_secant_of_monotoneOn_or_antitoneOn`,
  `PaperLib.CubicSpline.monotoneOn_or_antitoneOn_iff_zero_of_eq`,
  `PaperLib.CubicSpline.monotoneOn_eval_hermitePoly_of_le_three_mul`,
  `PaperLib.CubicSpline.monotoneOn_eval_hermitePoly_of_add_le_three_mul`,
  `PaperLib.CubicSpline.strictMonoOn_cube_zero_deriv_left`
* `PaperLib.CubicSpline.piecewiseHermite_eq_eval_panelHermitePoly`,
  `PaperLib.CubicSpline.piecewiseHermite_eq_of_panelHermitePoly_eq`,
  `PaperLib.CubicSpline.piecewiseHermite_apply_knot`,
  `PaperLib.CubicSpline.contDiff_one_piecewiseHermite`,
  `PaperLib.CubicSpline.deriv_piecewiseHermite_apply_knot`,
  `PaperLib.CubicSpline.monotoneOn_piecewiseHermite_iff`,
  `PaperLib.CubicSpline.second_deriv_eq_iff_tridiag_eq`,
  `PaperLib.CubicSpline.contDiffOn_two_piecewiseHermite_iff_second_deriv_eq`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseHermite_iff_contDiffOn`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseHermite_iff_tridiag_eq`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseHermite_tfae`
* `PaperLib.CubicSpline.panelHermitePoly_eq_hermiteCellPoly`,
  `PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_ge_last`,
  `PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_le_one`,
  `PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_mem_Icc`,
  `PaperLib.CubicSpline.piecewiseHermite_node`,
  `PaperLib.CubicSpline.differentiable_piecewiseHermite`,
  `PaperLib.CubicSpline.deriv_piecewiseHermite_node`,
  `PaperLib.CubicSpline.hasDerivAt_piecewiseHermite_node`,
  `PaperLib.CubicSpline.deriv_piecewiseHermite_of_mem_Icc`,
  `PaperLib.CubicSpline.piecewiseHermite_add`,
  `PaperLib.CubicSpline.piecewiseHermite_smul`,
  `PaperLib.CubicSpline.eval_eq_piecewiseHermite_of_natDegree_le_three`,
  `PaperLib.CubicSpline.eqOn_piecewiseHermite_of_contDiffOn_one`,
  `PaperLib.CubicSpline.not_contDiffAt_two_piecewiseHermite_twoCell`,
  `PaperLib.CubicSpline.exists_piecewiseHermite_not_contDiffAt_two`

## References

* C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences 27, Springer, New York,
  1978, doi:10.1007/978-1-4612-6333-3.
* J. H. Ahlberg, E. N. Nilson, and J. L. Walsh, *The Theory of Splines and Their Applications*,
  Mathematics in Science and Engineering 38, Academic Press, New York, 1967,
  doi:10.1016/s0076-5392(08)x6115-6.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  doi:10.1017/cbo9781139171502.
* F. N. Fritsch and R. E. Carlson, *Monotone piecewise cubic interpolation*, SIAM J. Numer. Anal.
  17 (1980), no. 2, 238--246, doi:10.1137/0717021.
* Antonio Baeza, Dionisio F. Yáñez, *A note on some bounds between cubic spline interpolants
  depending on the boundary conditions: Application to a monotonicity property*,
  arXiv:2402.01324 (2024) (source licensed under CC BY 4.0).

## Tags

piecewise cubic Hermite interpolation, Fritsch-Carlson monotonicity, cubic splines, C2 gluing
-/

public section

open Polynomial Set
open scoped Polynomial Topology

namespace PaperLib.CubicSpline

/-! ### 1. Fritsch--Carlson Monotonicity Characterization -/

section FritschCarlson

private lemma quad_nonneg_on_Icc_zero_one_iff (A B C : ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A * t ^ 2 + B * t + C) ↔
      0 ≤ C ∧ 0 ≤ A + B + C ∧ (B < 0 → 0 < 2 * A + B → B ^ 2 ≤ 4 * A * C) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 ⟨le_rfl, zero_le_one⟩, by simpa using h 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro hB hAB
    have hA : 0 < A := by linarith
    set t := -B / (2 * A)
    have hval := h t ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    rw [show A * t ^ 2 + B * t + C = (4 * A * C - B ^ 2) / (4 * A) by
      dsimp only [t]; field_simp [hA.ne']; ring] at hval
    have hmul := mul_nonneg hval (show 0 ≤ 4 * A by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at hmul
    linarith
  · rintro ⟨hC, h1, hdisc⟩ t ⟨ht0, ht1⟩
    by_cases hA : A ≤ 0
    · have : A * t ^ 2 + B * t + C =
          (1 - t) * C + t * (A + B + C) - A * (t * (1 - t)) := by ring
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    · push Not at hA
      by_cases hB : 0 ≤ B
      · nlinarith [sq_nonneg t]
      · push Not at hB
        by_cases hAB : 2 * A + B ≤ 0
        · have : A * t ^ 2 + B * t + C =
              A * (1 - t) ^ 2 - (2 * A + B) * (1 - t) + (A + B + C) := by ring
          nlinarith [sq_nonneg (1 - t)]
        · push Not at hAB
          have hbd := hdisc hB hAB
          have : 4 * A * (A * t ^ 2 + B * t + C) =
              (2 * A * t + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
          nlinarith [sq_nonneg (2 * A * t + B)]

private lemma monotoneOn_eval_iff_deriv_nonneg {a b : ℝ} (hab : a < b) (P : ℝ[X]) :
    MonotoneOn (fun x ↦ P.eval x) (Set.Icc a b) ↔
      ∀ x ∈ Set.Icc a b, 0 ≤ P.derivative.eval x := by
  constructor
  · intro hmono x hx
    have hIoo : ∀ y ∈ Set.Ioo a b, 0 ≤ P.derivative.eval y := fun y hy ↦ by
      refine ge_of_tendsto (P.hasDerivAt y).tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy.2)] with t ht
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr
        (hmono ⟨hy.1.le, hy.2.le⟩ ⟨by linarith [hy.1, ht.1], by linarith [ht.2]⟩
          (by linarith [ht.1])))
    exact (isClosed_Ici.preimage P.derivative.continuous).closure_subset_iff.mpr hIoo
      (by rwa [closure_Ioo hab.ne])
  · intro hderiv
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) P.continuous.continuousOn
      P.differentiable.differentiableOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(P.hasDerivAt x).deriv]
    exact hderiv x ⟨hx.1.le, hx.2.le⟩

/-- Fritsch--Carlson necessary and sufficient quadratic-discriminant criterion for a single-panel
cubic Hermite polynomial to be monotone nondecreasing on `[a, b]`, for `a < b`. -/
theorem monotoneOn_eval_hermitePoly_iff {a b : ℝ} (hab : a < b) (fa fb da db : ℝ) :
    MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ↔
      0 ≤ da ∧ 0 ≤ db ∧
        (3 * ((fb - fa) / (b - a)) < 2 * da + db →
          3 * ((fb - fa) / (b - a)) < da + 2 * db →
          da ^ 2 + da * db + db ^ 2 - 6 * ((fb - fa) / (b - a)) * (da + db) +
            9 * ((fb - fa) / (b - a)) ^ 2 ≤ 0) := by
  set m := (fb - fa) / (b - a)
  set A := 3 * (da + db - 2 * m)
  set B := 2 * (3 * m - 2 * da - db)
  set C := da
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hreparam : (∀ x ∈ Set.Icc a b, 0 ≤ (hermitePoly a b fa fb da db).derivative.eval x) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A * t ^ 2 + B * t + C := by
    refine ⟨fun h t ht ↦ ?_, fun h x hx ↦ ?_⟩
    · simpa only [eval_derivative_hermitePoly_cardinal hab.ne] using
        h (a + t * (b - a)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · set t := (x - a) / (b - a)
      rw [show x = a + t * (b - a) by dsimp only [t]; field_simp [hpos.ne']; ring,
        eval_derivative_hermitePoly_cardinal hab.ne]
      exact h t ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
  rw [monotoneOn_eval_iff_deriv_nonneg hab, hreparam, quad_nonneg_on_Icc_zero_one_iff,
    show A + B + C = db by dsimp only [A, B, C]; ring,
    show (B < 0 ↔ 3 * m < 2 * da + db) by dsimp only [B]; constructor <;> intro h <;> linarith,
    show (0 < 2 * A + B ↔ 3 * m < da + 2 * db) by
      dsimp only [A, B]; constructor <;> intro h <;> linarith]
  have : B ^ 2 - 4 * A * C =
      4 * (da ^ 2 + da * db + db ^ 2 - 6 * m * (da + db) + 9 * m ^ 2) := by
    dsimp only [A, B, C]; ring
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Dual Fritsch--Carlson necessary and sufficient quadratic-discriminant criterion for a
single-panel cubic Hermite polynomial to be monotone nonincreasing on `[a, b]`, for `a < b`. -/
theorem antitoneOn_eval_hermitePoly_iff {a b : ℝ} (hab : a < b) (fa fb da db : ℝ) :
    AntitoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ↔
      da ≤ 0 ∧ db ≤ 0 ∧
        (2 * da + db < 3 * ((fb - fa) / (b - a)) →
          da + 2 * db < 3 * ((fb - fa) / (b - a)) →
          da ^ 2 + da * db + db ^ 2 - 6 * ((fb - fa) / (b - a)) * (da + db) +
            9 * ((fb - fa) / (b - a)) ^ 2 ≤ 0) := by
  have hanti : AntitoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ↔
      MonotoneOn (fun x ↦ (hermitePoly a b (-fa) (-fb) (-da) (-db)).eval x) (Set.Icc a b) := by
    rw [show (fun x ↦ (hermitePoly a b (-fa) (-fb) (-da) (-db)).eval x) =
      fun x ↦ -(hermitePoly a b fa fb da db).eval x from funext fun x ↦ by
        rw [hermitePoly_neg, eval_neg]]
    exact ⟨fun h x hx y hy hxy ↦ neg_le_neg (h hx hy hxy),
      fun h x hx y hy hxy ↦ le_of_neg_le_neg (h hx hy hxy)⟩
  rw [hanti, monotoneOn_eval_hermitePoly_iff hab,
    show (-fb - -fa) / (b - a) = -((fb - fa) / (b - a)) by ring,
    show (-da) ^ 2 + -da * -db + (-db) ^ 2 - 6 * -((fb - fa) / (b - a)) * (-da + -db) +
      9 * (-((fb - fa) / (b - a))) ^ 2 =
      da ^ 2 + da * db + db ^ 2 - 6 * ((fb - fa) / (b - a)) * (da + db) +
        9 * ((fb - fa) / (b - a)) ^ 2 by ring]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith [h1], by linarith [h2],
        fun ha hb ↦ h3 (by linarith) (by linarith)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith [h1], by linarith [h2],
        fun ha hb ↦ h3 (by linarith) (by linarith)⟩⟩

/-- Midpoint enclosure and endpoint-derivative difference bounds for a monotone nondecreasing
cubic Hermite polynomial on `[a, b]`, for `a < b`. -/
theorem le_midpoint_le_of_monotoneOn {a b : ℝ} (hab : a < b) {fa fb da db : ℝ}
    (hmono : MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b)) :
    fa ≤ (hermitePoly a b fa fb da db).eval ((a + b) / 2) ∧
      (hermitePoly a b fa fb da db).eval ((a + b) / 2) ≤ fb ∧
      da - db ≤ 4 * ((fb - fa) / (b - a)) ∧ db - da ≤ 4 * ((fb - fa) / (b - a)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hmid_mem : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hle1 : fa ≤ (hermitePoly a b fa fb da db).eval ((a + b) / 2) := by
    simpa [eval_hermitePoly_left] using hmono (left_mem_Icc.mpr hab.le) hmid_mem (by linarith)
  have hle2 : (hermitePoly a b fa fb da db).eval ((a + b) / 2) ≤ fb := by
    simpa [eval_hermitePoly_right hab.ne] using
      hmono hmid_mem (right_mem_Icc.mpr hab.le) (by linarith)
  have hmid_eq := eval_hermitePoly_midpoint hab.ne fa fb da db
  have h1 : db - da ≤ 4 * ((fb - fa) / (b - a)) := by
    rw [hmid_eq] at hle1
    have : db - da ≤ 4 * (fb - fa) / (b - a) := (le_div_iff₀' hpos).mpr (by linarith)
    linarith [show 4 * (fb - fa) / (b - a) = 4 * ((fb - fa) / (b - a)) by ring]
  have h2 : da - db ≤ 4 * ((fb - fa) / (b - a)) := by
    rw [hmid_eq] at hle2
    have : da - db ≤ 4 * (fb - fa) / (b - a) := (le_div_iff₀' hpos).mpr (by linarith)
    linarith [show 4 * (fb - fa) / (b - a) = 4 * ((fb - fa) / (b - a)) by ring]
  exact ⟨hle1, hle2, h2, h1⟩

/-- Sign compatibility of endpoint derivatives with the secant slope for any monotone (nondecreasing
or nonincreasing) cubic Hermite polynomial on `[a, b]`, for `a < b`. -/
theorem mul_secant_nonneg_of_monotoneOn_or_antitoneOn {a b : ℝ} (hab : a < b) {fa fb da db : ℝ}
    (hmono : MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ∨
      AntitoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b)) :
    0 ≤ da * ((fb - fa) / (b - a)) ∧ 0 ≤ db * ((fb - fa) / (b - a)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rcases hmono with hm | ha
  · have hfab : fa ≤ fb := by
      simpa [eval_hermitePoly_left, eval_hermitePoly_right hab.ne] using
        hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    have hm_nn : 0 ≤ (fb - fa) / (b - a) := div_nonneg (sub_nonneg.mpr hfab) hpos.le
    obtain ⟨hda, hdb, _⟩ := (monotoneOn_eval_hermitePoly_iff hab fa fb da db).mp hm
    exact ⟨mul_nonneg hda hm_nn, mul_nonneg hdb hm_nn⟩
  · have hfab : fb ≤ fa := by
      simpa [eval_hermitePoly_left, eval_hermitePoly_right hab.ne] using
        ha (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    have hm_np : (fb - fa) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfab) hpos.le
    obtain ⟨hda, hdb, _⟩ := (antitoneOn_eval_hermitePoly_iff hab fa fb da db).mp ha
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hda hm_np, mul_nonneg_of_nonpos_of_nonpos hdb hm_np⟩

/-- Endpoint derivative difference bound `|da - db| ≤ 4 * |m|` for any monotone (nondecreasing or
nonincreasing) cubic Hermite polynomial on `[a, b]`, for `a < b`. -/
theorem abs_sub_le_four_mul_abs_secant_of_monotoneOn_or_antitoneOn {a b : ℝ} (hab : a < b)
    {fa fb da db : ℝ}
    (hmono : MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ∨
      AntitoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b)) :
    |da - db| ≤ 4 * |(fb - fa) / (b - a)| := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rcases hmono with hm | ha
  · have hfab : fa ≤ fb := by
      simpa [eval_hermitePoly_left, eval_hermitePoly_right hab.ne] using
        hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    obtain ⟨_, _, h1, h2⟩ := le_midpoint_le_of_monotoneOn hab hm
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hfab) hpos.le), abs_le]
    exact ⟨by linarith, h1⟩
  · have hmono_neg : MonotoneOn (fun x ↦ (hermitePoly a b (-fa) (-fb) (-da) (-db)).eval x)
        (Set.Icc a b) := fun x hx y hy hxy ↦ by
      simp only [hermitePoly_neg, eval_neg]
      exact neg_le_neg (ha hx hy hxy)
    have hfab : fb ≤ fa := by
      simpa [eval_hermitePoly_left, eval_hermitePoly_right hab.ne] using
        ha (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    obtain ⟨_, _, h1, h2⟩ := le_midpoint_le_of_monotoneOn hab hmono_neg
    rw [show (-fb - -fa) / (b - a) = -((fb - fa) / (b - a)) by ring] at h1 h2
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfab) hpos.le), abs_le]
    exact ⟨by linarith, by linarith⟩

/-- When `fa = fb` (zero secant slope), a cubic Hermite polynomial is monotone on `[a, b]`
(`a < b`) if and only if both endpoint derivatives vanish. -/
theorem monotoneOn_or_antitoneOn_iff_zero_of_eq {a b : ℝ} (hab : a < b) {fa fb da db : ℝ}
    (hfab : fa = fb) :
    (MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) ∨
      AntitoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b)) ↔
      da = 0 ∧ db = 0 := by
  subst hfab
  have hzero_of_nonneg : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      (0 < 2 * u + v → 0 < u + 2 * v → u ^ 2 + u * v + v ^ 2 ≤ 0) → u = 0 ∧ v = 0 := by
    intro u v hu hv hd
    by_contra hne
    have hpos : 0 < u + v := by
      rcases eq_or_lt_of_le hu with rfl | h1
      · rcases eq_or_lt_of_le hv with rfl | h2
        · exact False.elim (hne ⟨rfl, rfl⟩)
        · linarith
      · linarith
    have hle := hd (by linarith) (by linarith)
    have : u ^ 2 + u * v + v ^ 2 = (u + v / 2) ^ 2 + 3 / 4 * v ^ 2 := by ring
    nlinarith [sq_nonneg (u + v / 2), sq_nonneg v]
  constructor
  · rintro (hm | ha)
    · obtain ⟨hda, hdb, hd⟩ := (monotoneOn_eval_hermitePoly_iff hab fa fa da db).mp hm
      simp only [sub_self, zero_div, mul_zero, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero] at hd
      exact hzero_of_nonneg hda hdb hd
    · obtain ⟨hda, hdb, hd⟩ := (antitoneOn_eval_hermitePoly_iff hab fa fa da db).mp ha
      simp only [sub_self, zero_div, mul_zero, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero] at hd
      obtain ⟨h1, h2⟩ := hzero_of_nonneg (neg_nonneg.mpr hda) (neg_nonneg.mpr hdb) fun p1 p2 ↦ by
        simpa using hd (by linarith) (by linarith)
      exact ⟨neg_eq_zero.mp h1, neg_eq_zero.mp h2⟩
  · rintro ⟨rfl, rfl⟩
    left
    rw [hermitePoly_const]
    intro x _ y _ _
    simp

/-- Sufficient `[0, 3 m]^2` box criterion for monotonicity of `PaperLib.CubicSpline.hermitePoly`
on `[a, b]`, for `a < b`. -/
theorem monotoneOn_eval_hermitePoly_of_le_three_mul {a b : ℝ} (hab : a < b) {fa fb da db : ℝ}
    (hda0 : 0 ≤ da) (hda : da ≤ 3 * ((fb - fa) / (b - a)))
    (hdb0 : 0 ≤ db) (hdb : db ≤ 3 * ((fb - fa) / (b - a))) :
    MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) := by
  rw [monotoneOn_eval_hermitePoly_iff hab]
  refine ⟨hda0, hdb0, fun h1 h2 ↦ ?_⟩
  set m := (fb - fa) / (b - a)
  have : 2 * (da ^ 2 + da * db + db ^ 2 - 6 * m * (da + db) + 9 * m ^ 2) =
      (2 * da + db - 3 * m) * (da - 3 * m) + (da + 2 * db - 3 * m) * (db - 3 * m) := by ring
  nlinarith

/-- Sufficient sum criterion (`0 ≤ da`, `0 ≤ db`, `da + db ≤ 3 m`) for monotonicity of
`PaperLib.CubicSpline.hermitePoly` on `[a, b]`, for `a < b`. -/
theorem monotoneOn_eval_hermitePoly_of_add_le_three_mul {a b : ℝ} (hab : a < b) {fa fb da db : ℝ}
    (hda0 : 0 ≤ da) (hdb0 : 0 ≤ db) (hsum : da + db ≤ 3 * ((fb - fa) / (b - a))) :
    MonotoneOn (fun x ↦ (hermitePoly a b fa fb da db).eval x) (Set.Icc a b) :=
  monotoneOn_eval_hermitePoly_of_le_three_mul hab hda0 (by linarith) hdb0 (by linarith)

/-- Witness showing that a strictly increasing cubic Hermite interpolant with positive secant slope
can have a vanishing endpoint derivative: `hermitePoly 0 1 0 1 0 3 = X ^ 3` is strictly increasing
on `[0, 1]`. -/
theorem strictMonoOn_cube_zero_deriv_left :
    hermitePoly 0 1 0 1 0 3 = X ^ 3 ∧
      StrictMonoOn (fun x ↦ (hermitePoly 0 1 0 1 0 3).eval x) (Set.Icc 0 1) := by
  have hpoly : hermitePoly 0 1 0 1 0 3 = X ^ 3 := by
    simp only [hermitePoly_def, sub_zero, div_one, zero_add, mul_one, one_pow, map_zero, map_one]
    norm_num
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  simpa only [eval_pow, eval_X] using
    ((by decide : Odd 3).strictMono_pow (R := ℝ)).strictMonoOn (Set.Icc 0 1)

end FritschCarlson

/-! ### 2. Global Piecewise Cubic Hermite Interpolant and $C^2$ Gluing -/

section PiecewiseHermite

/-- The cubic Hermite polynomial on panel `k` (`[x k.castSucc, x k.succ]`) determined by nodal
coordinates `x`, values `f`, and first-derivative parameters `d`. -/
noncomputable def panelHermitePoly {N : ℕ} (x f d : Fin (N + 2) → ℝ) (k : Fin (N + 1)) : ℝ[X] :=
  hermitePoly (x k.castSucc) (x k.succ) (f k.castSucc) (f k.succ) (d k.castSucc) (d k.succ)

/-- Definitional expansion of `PaperLib.CubicSpline.panelHermitePoly`. -/
theorem panelHermitePoly_def {N : ℕ} (x f d : Fin (N + 2) → ℝ) (k : Fin (N + 1)) :
    panelHermitePoly x f d k =
      hermitePoly (x k.castSucc) (x k.succ) (f k.castSucc) (f k.succ)
        (d k.castSucc) (d k.succ) := by
  rfl

private noncomputable def piecewiseGlue {N : ℕ} (x : Fin (N + 2) → ℝ)
    (p : Fin (N + 1) → ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if t ≤ x 0 then p 0 t
    else if h : ∃ k : Fin (N + 1), t ∈ Set.Ioc (x k.castSucc) (x k.succ) then p h.choose t
    else p (Fin.last N) t

/-- The global piecewise cubic Hermite interpolant `S(x, f, d) : ℝ → ℝ`, extending the first panel
polynomial on `(-∞, x 0]`, taking `(panelHermitePoly x f d k).eval` on each half-open cell
`(x k.castSucc, x k.succ]`, and extending the last panel polynomial on
`(x (Fin.last (N + 1)), ∞)`. -/
noncomputable def piecewiseHermite {N : ℕ} (x f d : Fin (N + 2) → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if t ≤ x 0 then (panelHermitePoly x f d 0).eval t
    else if h : ∃ k : Fin (N + 1), t ∈ Set.Ioc (x k.castSucc) (x k.succ) then
      (panelHermitePoly x f d h.choose).eval t
    else (panelHermitePoly x f d (Fin.last N)).eval t

/-- Expansion of `PaperLib.CubicSpline.piecewiseHermite` on the three domain regions `(-∞, x 0]`,
`(x 0, x (Fin.last (N + 1))]`, and `(x (Fin.last (N + 1)), ∞)`. -/
theorem piecewiseHermite_def {N : ℕ} (x f d : Fin (N + 2) → ℝ) (t : ℝ) :
    (t ≤ x 0 → piecewiseHermite x f d t = (panelHermitePoly x f d 0).eval t) ∧
      (∀ h : ¬ t ≤ x 0 ∧ ∃ k : Fin (N + 1), t ∈ Set.Ioc (x k.castSucc) (x k.succ),
        piecewiseHermite x f d t = (panelHermitePoly x f d h.2.choose).eval t) ∧
      (¬ t ≤ x 0 → (¬ ∃ k : Fin (N + 1), t ∈ Set.Ioc (x k.castSucc) (x k.succ)) →
        piecewiseHermite x f d t = (panelHermitePoly x f d (Fin.last N)).eval t) := by
  classical
  unfold piecewiseHermite
  refine ⟨fun h ↦ ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), fun ⟨h0, hex⟩ ↦ ?_,
    fun h0 hnex ↦ ?_⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), dite_eq_left_of_eq_true (eq_true hex)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), dite_eq_right_of_eq_false (eq_false hnex)]

private lemma piecewiseHermite_eq_glue {N : ℕ} (x f d : Fin (N + 2) → ℝ) :
    piecewiseHermite x f d = piecewiseGlue x (fun k u ↦ (panelHermitePoly x f d k).eval u) := rfl

private lemma piecewiseGlue_eq_of_mem_Ioc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (p : Fin (N + 1) → ℝ → ℝ) {k : Fin (N + 1)} {t : ℝ}
    (ht : t ∈ Set.Ioc (x k.castSucc) (x k.succ)) : piecewiseGlue x p t = p k t := by
  classical
  unfold piecewiseGlue
  have hgt0 : ¬ t ≤ x 0 := not_le.mpr ((hx.monotone (Fin.zero_le _)).trans_lt ht.1)
  have hex : ∃ j : Fin (N + 1), t ∈ Set.Ioc (x j.castSucc) (x j.succ) := ⟨k, ht⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ (hgt0 h).elim), dite_eq_left_of_eq_true (eq_true hex)]
  have hchoose : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.mp
      (Order.pairwiseDisjoint_Ioc_castSucc_succ hx.monotone trivial trivial hne) hex.choose_spec ht
  rw [hchoose]

private lemma piecewiseGlue_eq_of_le_zero {N : ℕ} {x : Fin (N + 2) → ℝ}
    (p : Fin (N + 1) → ℝ → ℝ) {t : ℝ} (ht : t ≤ x 0) : piecewiseGlue x p t = p 0 t := by
  classical
  unfold piecewiseGlue
  exact ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)

private lemma piecewiseGlue_eq_of_gt_last {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (p : Fin (N + 1) → ℝ → ℝ) {t : ℝ} (ht : x (Fin.last (N + 1)) < t) :
    piecewiseGlue x p t = p (Fin.last N) t := by
  classical
  unfold piecewiseGlue
  have hgt0 : ¬ t ≤ x 0 := not_le.mpr ((hx.monotone (Fin.zero_le _)).trans_lt ht)
  have hnex : ¬ ∃ k : Fin (N + 1), t ∈ Set.Ioc (x k.castSucc) (x k.succ) := fun ⟨k, hk⟩ ↦
    not_le.mpr ht (hk.2.trans (hx.monotone (Fin.le_last _)))
  rw [ite_eq_right_iff.mpr (fun h ↦ (hgt0 h).elim), dite_eq_right_of_eq_false (eq_false hnex)]

private lemma piecewiseGlue_eq_on_Icc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    piecewiseGlue x p t = p k t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · refine Fin.cases (piecewiseGlue_eq_of_le_zero p le_rfl) (fun r ↦ ?_) k
    have hmem : x r.succ.castSucc ∈ Set.Ioc (x r.castSucc.castSucc) (x r.castSucc.succ) :=
      ⟨hx r.castSucc.castSucc_lt_succ, le_rfl⟩
    rw [piecewiseGlue_eq_of_mem_Ioc hx p hmem, hmatch r]
  · exact piecewiseGlue_eq_of_mem_Ioc hx p ⟨hlt, ht.2⟩

private lemma piecewiseGlue_eq_on_Iic_one {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    {t : ℝ} (ht : t ≤ x (0 : Fin (N + 1)).succ) : piecewiseGlue x p t = p 0 t :=
  (le_or_gt t (x 0)).elim (piecewiseGlue_eq_of_le_zero p)
    (fun hgt ↦ piecewiseGlue_eq_on_Icc hx hmatch 0 ⟨hgt.le, ht⟩)

private lemma piecewiseGlue_eq_on_Ici_penult {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    {t : ℝ} (ht : x (Fin.last N).castSucc ≤ t) : piecewiseGlue x p t = p (Fin.last N) t :=
  (le_or_gt t (x (Fin.last (N + 1)))).elim
    (fun hle ↦ piecewiseGlue_eq_on_Icc hx hmatch (Fin.last N) ⟨ht, by simpa using hle⟩)
    (piecewiseGlue_eq_of_gt_last hx p)

private lemma piecewiseGlue_local_cases {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    (t : ℝ) :
    (∃ k : Fin (N + 1), piecewiseGlue x p =ᶠ[𝓝 t] p k ∧
      ∀ q : Fin (N + 1) → ℝ → ℝ,
        (∀ r : Fin N, q r.castSucc (x r.succ.castSucc) = q r.succ (x r.succ.castSucc)) →
        piecewiseGlue x q t = q k t) ∨
    (∃ r : Fin N, t = x r.succ.castSucc ∧
      piecewiseGlue x p =ᶠ[𝓝[≤] t] p r.castSucc ∧
      piecewiseGlue x p =ᶠ[𝓝[≥] t] p r.succ) := by
  by_cases hlt1 : t < x (0 : Fin (N + 1)).succ
  · left
    refine ⟨0, ?_, fun q hq ↦ piecewiseGlue_eq_on_Iic_one hx hq hlt1.le⟩
    filter_upwards [Iio_mem_nhds hlt1] with u hu
    exact piecewiseGlue_eq_on_Iic_one hx hmatch hu.le
  · push Not at hlt1
    by_cases hgtN : x (Fin.last N).castSucc < t
    · left
      refine ⟨Fin.last N, ?_, fun q hq ↦ piecewiseGlue_eq_on_Ici_penult hx hq hgtN.le⟩
      filter_upwards [Ioi_mem_nhds hgtN] with u hu
      exact piecewiseGlue_eq_on_Ici_penult hx hmatch hu.le
    · push Not at hgtN
      have hsub : Order.IsIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
        Order.isIntervalSubdivision_iff.mpr ⟨hx.monotone, rfl, rfl⟩
      obtain ⟨k, hk, _⟩ := hsub.existsUnique_mem_Ioc
        ⟨(hx (0 : Fin (N + 1)).castSucc_lt_succ).trans_le hlt1,
          hgtN.trans (hx (Fin.last N).castSucc_lt_succ).le⟩
      rcases lt_or_eq_of_le hk.2 with hlt | heq
      · left
        refine ⟨k, ?_, fun q hq ↦ piecewiseGlue_eq_on_Icc hx hq k ⟨hk.1.le, hlt.le⟩⟩
        filter_upwards [Ioo_mem_nhds hk.1 hlt] with u hu
        exact piecewiseGlue_eq_on_Icc hx hmatch k ⟨hu.1.le, hu.2.le⟩
      · right
        have hk_lt : k.val < N := by
          by_contra hge
          have hklast : k = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
          linarith [show x (Fin.last N).castSucc < t by rw [← hklast]; exact hk.1]
        let r : Fin N := ⟨k.val, hk_lt⟩
        have ht_eq : t = x r.succ.castSucc := heq.trans (congrArg x (Fin.ext (by simp [r])))
        refine ⟨r, ht_eq, ?_, ?_⟩
        · filter_upwards [ht_eq.symm ▸ Icc_mem_nhdsLE (hx r.castSucc.castSucc_lt_succ)] with u hu
          exact piecewiseGlue_eq_on_Icc hx hmatch r.castSucc ⟨hu.1, ht_eq ▸ hu.2⟩
        · filter_upwards [ht_eq.symm ▸ Icc_mem_nhdsGE (hx r.succ.castSucc_lt_succ)] with u hu
          exact piecewiseGlue_eq_on_Icc hx hmatch r.succ ⟨ht_eq ▸ hu.1, hu.2⟩

private lemma piecewiseGlue_hasDerivAt {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p p' : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    (hmatch' : ∀ r : Fin N, p' r.castSucc (x r.succ.castSucc) = p' r.succ (x r.succ.castSucc))
    (hderiv : ∀ k t, HasDerivAt (p k) (p' k t) t) (t : ℝ) :
    HasDerivAt (piecewiseGlue x p) (piecewiseGlue x p' t) t := by
  rcases piecewiseGlue_local_cases hx hmatch t with ⟨k, hEq, hval⟩ | ⟨r, rfl, hL, hR⟩
  · rw [hval p' hmatch']
    exact (hderiv k t).congr_of_eventuallyEq hEq
  · have hmL : x r.succ.castSucc ∈ Set.Icc (x r.castSucc.castSucc) (x r.castSucc.succ) :=
      ⟨(hx r.castSucc.castSucc_lt_succ).le, le_rfl⟩
    have hmR : x r.succ.castSucc ∈ Set.Icc (x r.succ.castSucc) (x r.succ.succ) :=
      ⟨le_rfl, (hx r.succ.castSucc_lt_succ).le⟩
    have hdL : HasDerivWithinAt (piecewiseGlue x p) (piecewiseGlue x p' (x r.succ.castSucc))
        (Set.Iic (x r.succ.castSucc)) (x r.succ.castSucc) := by
      rw [piecewiseGlue_eq_on_Icc hx hmatch' r.castSucc hmL]
      exact (hderiv r.castSucc _).hasDerivWithinAt.congr_of_eventuallyEq hL
        (piecewiseGlue_eq_on_Icc hx hmatch r.castSucc hmL)
    have hdR : HasDerivWithinAt (piecewiseGlue x p) (piecewiseGlue x p' (x r.succ.castSucc))
        (Set.Ici (x r.succ.castSucc)) (x r.succ.castSucc) := by
      rw [piecewiseGlue_eq_on_Icc hx hmatch' r.succ hmR]
      exact (hderiv r.succ _).hasDerivWithinAt.congr_of_eventuallyEq hR
        (piecewiseGlue_eq_on_Icc hx hmatch r.succ hmR)
    have hunion := hdL.union hdR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma piecewiseGlue_continuous {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {p : Fin (N + 1) → ℝ → ℝ}
    (hmatch : ∀ r : Fin N, p r.castSucc (x r.succ.castSucc) = p r.succ (x r.succ.castSucc))
    (hcont : ∀ k, Continuous (p k)) : Continuous (piecewiseGlue x p) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases piecewiseGlue_local_cases hx hmatch t with ⟨k, hEq, _⟩ | ⟨r, rfl, hL, hR⟩
  · exact (hcont k).continuousAt.congr hEq.symm
  · have hmL : x r.succ.castSucc ∈ Set.Icc (x r.castSucc.castSucc) (x r.castSucc.succ) :=
      ⟨(hx r.castSucc.castSucc_lt_succ).le, le_rfl⟩
    have hmR : x r.succ.castSucc ∈ Set.Icc (x r.succ.castSucc) (x r.succ.succ) :=
      ⟨le_rfl, (hx r.succ.castSucc_lt_succ).le⟩
    have hunion := ((hcont r.castSucc).continuousWithinAt.congr_of_eventuallyEq hL
      (piecewiseGlue_eq_on_Icc hx hmatch r.castSucc hmL)).union
      ((hcont r.succ).continuousWithinAt.congr_of_eventuallyEq hR
        (piecewiseGlue_eq_on_Icc hx hmatch r.succ hmR))
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion

private lemma panel_eval_match {N : ℕ} {x : Fin (N + 2) → ℝ} (f d : Fin (N + 2) → ℝ)
    (hx : StrictMono x) (r : Fin N) :
    (panelHermitePoly x f d r.castSucc).eval (x r.succ.castSucc) =
      (panelHermitePoly x f d r.succ).eval (x r.succ.castSucc) := by
  change (panelHermitePoly x f d r.castSucc).eval (x r.castSucc.succ) = _
  rw [panelHermitePoly_def, panelHermitePoly_def,
    eval_hermitePoly_right (hx r.castSucc.castSucc_lt_succ).ne, eval_hermitePoly_left]
  rfl

private lemma panel_deriv_match {N : ℕ} {x : Fin (N + 2) → ℝ} (f d : Fin (N + 2) → ℝ)
    (hx : StrictMono x) (r : Fin N) :
    (panelHermitePoly x f d r.castSucc).derivative.eval (x r.succ.castSucc) =
      (panelHermitePoly x f d r.succ).derivative.eval (x r.succ.castSucc) := by
  change (panelHermitePoly x f d r.castSucc).derivative.eval (x r.castSucc.succ) = _
  rw [panelHermitePoly_def, panelHermitePoly_def,
    eval_derivative_hermitePoly_right (hx r.castSucc.castSucc_lt_succ).ne,
    eval_derivative_hermitePoly_left]
  rfl

/-- On every closed panel `[x k.castSucc, x k.succ]`, `PaperLib.CubicSpline.piecewiseHermite`
agrees with the panel polynomial `PaperLib.CubicSpline.panelHermitePoly x f d k`. -/
theorem piecewiseHermite_eq_eval_panelHermitePoly {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    piecewiseHermite x f d t = (panelHermitePoly x f d k).eval t := by
  rw [piecewiseHermite_eq_glue]
  exact piecewiseGlue_eq_on_Icc hx (panel_eval_match f d hx) k ht

/-- If every panel polynomial equals a fixed polynomial `Q`, then
`PaperLib.CubicSpline.piecewiseHermite` coincides with `Q.eval` on all of `ℝ`. -/
theorem piecewiseHermite_eq_of_panelHermitePoly_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    {Q : ℝ[X]} (hQ : ∀ k : Fin (N + 1), panelHermitePoly x f d k = Q) (t : ℝ) :
    piecewiseHermite x f d t = Q.eval t := by
  classical
  unfold piecewiseHermite
  split_ifs with h1 h2
  · rw [hQ 0]
  · rw [hQ h2.choose]
  · rw [hQ (Fin.last N)]

/-- Nodal value interpolation: `PaperLib.CubicSpline.piecewiseHermite x f d (x i) = f i` at every
knot `x i` of a strictly increasing knot vector `x`. -/
theorem piecewiseHermite_apply_knot {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 2)) : piecewiseHermite x f d (x i) = f i := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [← Fin.succ_last, piecewiseHermite_eq_eval_panelHermitePoly hx (Fin.last N)
      ⟨(hx (Fin.last N).castSucc_lt_succ).le, le_rfl⟩, panelHermitePoly_def]
    exact eval_hermitePoly_right (hx (Fin.last N).castSucc_lt_succ).ne ..
  · rw [piecewiseHermite_eq_eval_panelHermitePoly hx k ⟨le_rfl, (hx k.castSucc_lt_succ).le⟩,
      panelHermitePoly_def, eval_hermitePoly_left]

private lemma deriv_piecewiseHermite_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    deriv (piecewiseHermite x f d) =
      piecewiseGlue x (fun k u ↦ (panelHermitePoly x f d k).derivative.eval u) := by
  ext t
  rw [piecewiseHermite_eq_glue]
  exact (piecewiseGlue_hasDerivAt hx (panel_eval_match f d hx) (panel_deriv_match f d hx)
    (fun k u ↦ (panelHermitePoly x f d k).hasDerivAt u) t).deriv

/-- Global `C^1(ℝ)` regularity of `PaperLib.CubicSpline.piecewiseHermite` for any strictly
increasing knot vector `x`. -/
theorem contDiff_one_piecewiseHermite {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    ContDiff ℝ 1 (piecewiseHermite x f d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [piecewiseHermite_eq_glue]
    exact (piecewiseGlue_hasDerivAt hx (panel_eval_match f d hx) (panel_deriv_match f d hx)
      (fun k u ↦ (panelHermitePoly x f d k).hasDerivAt u) t).differentiableAt
  · rw [deriv_piecewiseHermite_eq hx]
    exact piecewiseGlue_continuous hx (panel_deriv_match f d hx)
      (fun k ↦ (panelHermitePoly x f d k).derivative.continuous)

/-- Nodal first-derivative interpolation: `deriv (piecewiseHermite x f d) (x i) = d i` at every
knot `x i` of a strictly increasing knot vector `x`. -/
theorem deriv_piecewiseHermite_apply_knot {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 2)) : deriv (piecewiseHermite x f d) (x i) = d i := by
  rw [deriv_piecewiseHermite_eq hx]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [← Fin.succ_last, piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) (Fin.last N)
      ⟨(hx (Fin.last N).castSucc_lt_succ).le, le_rfl⟩, panelHermitePoly_def]
    exact eval_derivative_hermitePoly_right (hx (Fin.last N).castSucc_lt_succ).ne ..
  · rw [piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) k
      ⟨le_rfl, (hx k.castSucc_lt_succ).le⟩, panelHermitePoly_def, eval_derivative_hermitePoly_left]

/-- Piecewise-to-global monotonicity characterization: `PaperLib.CubicSpline.piecewiseHermite` is
monotone nondecreasing on `[x 0, x (Fin.last (N + 1))]` if and only if each panel polynomial is
monotone nondecreasing on its closed panel `[x k.castSucc, x k.succ]`. -/
theorem monotoneOn_piecewiseHermite_iff {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    MonotoneOn (piecewiseHermite x f d) (Set.Icc (x 0) (x (Fin.last (N + 1)))) ↔
      ∀ k : Fin (N + 1),
        MonotoneOn (fun t ↦ (panelHermitePoly x f d k).eval t)
          (Set.Icc (x k.castSucc) (x k.succ)) := by
  constructor
  · intro hmono k u hu v hv huv
    have hsub := Set.Icc_subset_Icc (hx.monotone (Fin.zero_le k.castSucc))
      (hx.monotone (Fin.le_last k.succ))
    dsimp only
    rw [← piecewiseHermite_eq_eval_panelHermitePoly hx k hu,
      ← piecewiseHermite_eq_eval_panelHermitePoly hx k hv]
    exact hmono (hsub hu) (hsub hv) huv
  · intro hk u hu v hv huv
    have hf_mono : Monotone f := Fin.monotone_iff_le_succ.mpr fun j ↦ by
      have hle := hk j ⟨le_rfl, (hx j.castSucc_lt_succ).le⟩ ⟨(hx j.castSucc_lt_succ).le, le_rfl⟩
        (hx j.castSucc_lt_succ).le
      dsimp only at hle
      rwa [panelHermitePoly_def, eval_hermitePoly_left,
        eval_hermitePoly_right (hx j.castSucc_lt_succ).ne] at hle
    have hsub : Order.IsIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
      Order.isIntervalSubdivision_iff.mpr ⟨hx.monotone, rfl, rfl⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at hu hv
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    rw [piecewiseHermite_eq_eval_panelHermitePoly hx i hi,
      piecewiseHermite_eq_eval_panelHermitePoly hx j hj]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle_idx : i.succ ≤ j.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        rw [Fin.lt_def] at hij
        omega
      have h1 : (panelHermitePoly x f d i).eval u ≤ f i.succ := by
        have := hk i hi ⟨(hx i.castSucc_lt_succ).le, le_rfl⟩ hi.2
        dsimp only at this
        rwa [panelHermitePoly_def, eval_hermitePoly_right (hx i.castSucc_lt_succ).ne] at this
      have h2 : f j.castSucc ≤ (panelHermitePoly x f d j).eval v := by
        have := hk j ⟨le_rfl, (hx j.castSucc_lt_succ).le⟩ hj hj.1
        dsimp only at this
        rwa [panelHermitePoly_def, eval_hermitePoly_left] at this
      exact (h1.trans (hf_mono hle_idx)).trans h2
    · exact hk i hi hj huv
    · have hle_idx : j.succ ≤ i.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        rw [Fin.lt_def] at hji
        omega
      obtain rfl : u = v := le_antisymm huv ((hj.2.trans (hx.monotone hle_idx)).trans hi.1)
      rw [← piecewiseHermite_eq_eval_panelHermitePoly hx i hi,
        ← piecewiseHermite_eq_eval_panelHermitePoly hx j hj]

/-- Equivalence between interior-knot second-derivative continuity and the tridiagonal slope
equation for interior knot `r`. -/
theorem second_deriv_eq_iff_tridiag_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (r : Fin N) :
    (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.succ.castSucc) =
      (panelHermitePoly x f d r.succ).derivative.derivative.eval (x r.succ.castSucc) ↔
      let hL := x r.succ.castSucc - x r.castSucc.castSucc
      let hR := x r.succ.succ - x r.succ.castSucc
      let mL := (f r.succ.castSucc - f r.castSucc.castSucc) / hL
      let mR := (f r.succ.succ - f r.succ.castSucc) / hR
      let lam := hR / (hL + hR)
      let mu := hL / (hL + hR)
      lam * d r.castSucc.castSucc + 2 * d r.succ.castSucc + mu * d r.succ.succ =
        3 * (lam * mL + mu * mR) := by
  have hL_pos : 0 < x r.succ.castSucc - x r.castSucc.castSucc :=
    sub_pos.mpr (hx r.castSucc.castSucc_lt_succ)
  have hR_pos : 0 < x r.succ.succ - x r.succ.castSucc := sub_pos.mpr (hx r.succ.castSucc_lt_succ)
  have hS_pos := add_pos hL_pos hR_pos
  have hLHS : (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.succ.castSucc) =
      (4 * d r.succ.castSucc + 2 * d r.castSucc.castSucc -
        6 * ((f r.succ.castSucc - f r.castSucc.castSucc) /
          (x r.succ.castSucc - x r.castSucc.castSucc))) /
        (x r.succ.castSucc - x r.castSucc.castSucc) := by
    change (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.castSucc.succ) = _
    rw [panelHermitePoly_def,
      eval_derivative_derivative_hermitePoly_right (hx r.castSucc.castSucc_lt_succ).ne]
    rfl
  rw [hLHS, panelHermitePoly_def,
    eval_derivative_derivative_hermitePoly_left (hx r.succ.castSucc_lt_succ).ne]
  set hL := x r.succ.castSucc - x r.castSucc.castSucc
  set hR := x r.succ.succ - x r.succ.castSucc
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hmul := congrArg (fun z ↦ z * (hL * hR / (2 * (hL + hR)))) heq
    field_simp [hL_pos.ne', hR_pos.ne', hS_pos.ne'] at hmul ⊢
    linarith
  · field_simp [hL_pos.ne', hR_pos.ne', hS_pos.ne'] at heq ⊢
    linarith

private lemma contDiff_two_of_second_deriv_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x)
    (hmatch2 : ∀ r : Fin N,
      (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.succ.castSucc) =
        (panelHermitePoly x f d r.succ).derivative.derivative.eval (x r.succ.castSucc)) :
    ContDiff ℝ 2 (piecewiseHermite x f d) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨(contDiff_one_piecewiseHermite hx).differentiable (by decide), by simp, ?_⟩
  rw [deriv_piecewiseHermite_eq hx, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (piecewiseGlue_hasDerivAt hx (panel_deriv_match f d hx) hmatch2
    (fun k u ↦ (panelHermitePoly x f d k).derivative.hasDerivAt u) t).differentiableAt, ?_⟩
  rw [show deriv (piecewiseGlue x (fun k u ↦ (panelHermitePoly x f d k).derivative.eval u)) =
    piecewiseGlue x (fun k u ↦ (panelHermitePoly x f d k).derivative.derivative.eval u) from
      funext fun t ↦ (piecewiseGlue_hasDerivAt hx (panel_deriv_match f d hx) hmatch2
        (fun k u ↦ (panelHermitePoly x f d k).derivative.hasDerivAt u) t).deriv]
  exact piecewiseGlue_continuous hx hmatch2
    (fun k ↦ (panelHermitePoly x f d k).derivative.derivative.continuous)

/-- Characterization of `C^2` regularity on `[x 0, x (Fin.last (N + 1))]` by interior-knot
matching of panel second derivatives. -/
theorem contDiffOn_two_piecewiseHermite_iff_second_deriv_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) :
    ContDiffOn ℝ 2 (piecewiseHermite x f d) (Set.Icc (x 0) (x (Fin.last (N + 1)))) ↔
      ∀ r : Fin N,
        (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.succ.castSucc) =
          (panelHermitePoly x f d r.succ).derivative.derivative.eval (x r.succ.castSucc) := by
  refine ⟨fun hS r ↦ ?_, fun hmatch2 ↦ (contDiff_two_of_second_deriv_eq hx hmatch2).contDiffOn⟩
  set t₀ := x r.succ.castSucc
  have ht₀_lo : x 0 < t₀ :=
    (hx.monotone (Fin.zero_le r.castSucc.castSucc)).trans_lt (hx r.castSucc.castSucc_lt_succ)
  have ht₀_hi : t₀ < x (Fin.last (N + 1)) :=
    (hx r.succ.castSucc_lt_succ).trans_le (hx.monotone (Fin.le_last r.succ.succ))
  have hS_open : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) (piecewiseHermite x f d)
      (Set.Ioo (x 0) (x (Fin.last (N + 1)))) := hS.mono Set.Ioo_subset_Icc_self
  have hcd1 : ContDiffOn ℝ 1 (deriv (piecewiseHermite x f d))
      (Set.Ioo (x 0) (x (Fin.last (N + 1)))) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hS_open |>.2.2
  have hv_at : HasDerivAt (deriv (piecewiseHermite x f d))
      (deriv (deriv (piecewiseHermite x f d)) t₀) t₀ :=
    (hcd1.differentiableOn (by decide)).differentiableAt (Ioo_mem_nhds ht₀_lo ht₀_hi) |>.hasDerivAt
  have hdL : HasDerivWithinAt (deriv (piecewiseHermite x f d))
      ((panelHermitePoly x f d r.castSucc).derivative.derivative.eval t₀) (Set.Iic t₀) t₀ := by
    refine ((panelHermitePoly x f d r.castSucc).derivative.hasDerivAt t₀).hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ ?_
    · rw [deriv_piecewiseHermite_eq hx]
      filter_upwards [Icc_mem_nhdsLE (hx r.castSucc.castSucc_lt_succ)] with u hu
      exact piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) r.castSucc hu
    · rw [deriv_piecewiseHermite_eq hx]
      exact piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) r.castSucc
        ⟨(hx r.castSucc.castSucc_lt_succ).le, le_rfl⟩
  have hdR : HasDerivWithinAt (deriv (piecewiseHermite x f d))
      ((panelHermitePoly x f d r.succ).derivative.derivative.eval t₀) (Set.Ici t₀) t₀ := by
    refine ((panelHermitePoly x f d r.succ).derivative.hasDerivAt t₀).hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ ?_
    · rw [deriv_piecewiseHermite_eq hx]
      filter_upwards [Icc_mem_nhdsGE (hx r.succ.castSucc_lt_succ)] with u hu
      exact piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) r.succ hu
    · rw [deriv_piecewiseHermite_eq hx]
      exact piecewiseGlue_eq_on_Icc hx (panel_deriv_match f d hx) r.succ
        ⟨le_rfl, (hx r.succ.castSucc_lt_succ).le⟩
  rw [← hdL.derivWithin (uniqueDiffWithinAt_Iic t₀),
    hv_at.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t₀),
    ← hv_at.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t₀),
    hdR.derivWithin (uniqueDiffWithinAt_Ici t₀)]

/-- Global `C^2(ℝ)` regularity of `PaperLib.CubicSpline.piecewiseHermite` is equivalent to `C^2`
regularity on the compact knot hull `[x 0, x (Fin.last (N + 1))]`. -/
theorem contDiff_two_piecewiseHermite_iff_contDiffOn {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) :
    ContDiff ℝ 2 (piecewiseHermite x f d) ↔
      ContDiffOn ℝ 2 (piecewiseHermite x f d) (Set.Icc (x 0) (x (Fin.last (N + 1)))) :=
  ⟨ContDiff.contDiffOn, fun hS ↦
    contDiff_two_of_second_deriv_eq hx
      ((contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx).mp hS)⟩

/-- Global `C^2(ℝ)` regularity of `PaperLib.CubicSpline.piecewiseHermite` is equivalent to the
tridiagonal slope system at all interior knots. -/
theorem contDiff_two_piecewiseHermite_iff_tridiag_eq {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) :
    ContDiff ℝ 2 (piecewiseHermite x f d) ↔
      ∀ r : Fin N,
        let hL := x r.succ.castSucc - x r.castSucc.castSucc
        let hR := x r.succ.succ - x r.succ.castSucc
        let mL := (f r.succ.castSucc - f r.castSucc.castSucc) / hL
        let mR := (f r.succ.succ - f r.succ.castSucc) / hR
        let lam := hR / (hL + hR)
        let mu := hL / (hL + hR)
        lam * d r.castSucc.castSucc + 2 * d r.succ.castSucc + mu * d r.succ.succ =
          3 * (lam * mL + mu * mR) := by
  rw [contDiff_two_piecewiseHermite_iff_contDiffOn hx,
    contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx]
  exact forall_congr' fun r ↦ second_deriv_eq_iff_tridiag_eq hx r

/-- Four-way equivalence characterizing `C^2` regularity of `PaperLib.CubicSpline.piecewiseHermite`:
global `C^2(ℝ)`, `C^2` on `[x 0, x (Fin.last (N + 1))]`, interior-knot second-derivative matching,
and the tridiagonal slope system. -/
theorem contDiff_two_piecewiseHermite_tfae {N : ℕ} {x f d : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    List.TFAE [
      ContDiff ℝ 2 (piecewiseHermite x f d),
      ContDiffOn ℝ 2 (piecewiseHermite x f d) (Set.Icc (x 0) (x (Fin.last (N + 1)))),
      ∀ r : Fin N,
        (panelHermitePoly x f d r.castSucc).derivative.derivative.eval (x r.succ.castSucc) =
          (panelHermitePoly x f d r.succ).derivative.derivative.eval (x r.succ.castSucc),
      ∀ r : Fin N,
        let hL := x r.succ.castSucc - x r.castSucc.castSucc
        let hR := x r.succ.succ - x r.succ.castSucc
        let mL := (f r.succ.castSucc - f r.castSucc.castSucc) / hL
        let mR := (f r.succ.succ - f r.succ.castSucc) / hR
        let lam := hR / (hL + hR)
        let mu := hL / (hL + hR)
        lam * d r.castSucc.castSucc + 2 * d r.succ.castSucc + mu * d r.succ.succ =
          3 * (lam * mL + mu * mR)
    ] := by
  tfae_have 1 ↔ 2 := contDiff_two_piecewiseHermite_iff_contDiffOn hx
  tfae_have 2 ↔ 3 := contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx
  tfae_have 3 ↔ 4 := forall_congr' fun r ↦ second_deriv_eq_iff_tridiag_eq hx r
  tfae_finish

end PiecewiseHermite

/-! ### 3. Cellwise Bridges, Linearity, Uniqueness, and $C^1$ Sharpness -/

section CellwiseBridges

private lemma not_differentiableAt_of_derivWithin_ne {f : ℝ → ℝ} {x a b : ℝ}
    (hleft : HasDerivWithinAt f a (Iic x) x)
    (hright : HasDerivWithinAt f b (Ici x) x) (hne : a ≠ b) :
    ¬ DifferentiableAt ℝ f x := by
  intro hf
  have hd := hf.hasDerivAt
  have ha : deriv f x = a :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic x))
  have hb : deriv f x = b :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici x))
  exact hne (ha.symm.trans hb)

/-- For `x k.castSucc ≠ x k.succ`, `panelHermitePoly x f d k` agrees with `hermiteCellPoly` on
cell `k`. -/
theorem panelHermitePoly_eq_hermiteCellPoly {N : ℕ} (x f d : Fin (N + 2) → ℝ)
    {k : Fin (N + 1)} (hk : x k.castSucc ≠ x k.succ) :
    panelHermitePoly x f d k =
      hermiteCellPoly (x k.castSucc) (x k.succ) (f k.castSucc) (f k.succ)
        (d k.castSucc) (d k.succ) := by
  rw [panelHermitePoly_def]
  exact (hermiteCellPoly_eq_hermitePoly hk _ _ _ _).symm

/-- On `[x (Fin.last N).castSucc, +∞)`, `piecewiseHermite` coincides with the last cell cubic
`Fin.last N`. -/
theorem piecewiseHermite_eq_hermiteCell_of_ge_last {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ) {t : ℝ}
    (ht : x (Fin.last N).castSucc ≤ t) :
    piecewiseHermite x f d t =
      hermiteCell (x (Fin.last N).castSucc) (x (Fin.last N).succ)
        (f (Fin.last N).castSucc) (f (Fin.last N).succ)
        (d (Fin.last N).castSucc) (d (Fin.last N).succ) t := by
  have hne : x (Fin.last N).castSucc ≠ x (Fin.last N).succ := (hx Fin.castSucc_lt_succ).ne
  rw [hermiteCell_eq_eval_hermitePoly hne]
  rcases le_or_gt t (x (Fin.last (N + 1))) with hle | hgt
  · rw [piecewiseHermite_eq_eval_panelHermitePoly hx (Fin.last N) ⟨ht, by simpa using hle⟩,
      panelHermitePoly_def]
  · have hnot0 : ¬ t ≤ x 0 := not_le.mpr ((hx.monotone (Fin.zero_le _)).trans_lt hgt)
    have hnotk : ¬ ∃ k : Fin (N + 1), t ∈ Ioc (x k.castSucc) (x k.succ) := by
      rintro ⟨k, hk⟩
      exact not_le.mpr hgt (hk.2.trans (hx.monotone (Fin.le_last _)))
    rw [(piecewiseHermite_def x f d t).2.2 hnot0 hnotk, panelHermitePoly_def]

/-- On `(-∞, x 1]`, `piecewiseHermite` coincides with the first cell cubic `0`. -/
theorem piecewiseHermite_eq_hermiteCell_of_le_one {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ) {t : ℝ} (ht : t ≤ x 1) :
    piecewiseHermite x f d t = hermiteCell (x 0) (x 1) (f 0) (f 1) (d 0) (d 1) t := by
  have hne : x (0 : Fin (N + 2)) ≠ x 1 := (hx (Fin.zero_lt_one : (0 : Fin (N + 2)) < 1)).ne
  rw [hermiteCell_eq_eval_hermitePoly hne]
  rcases le_or_gt t (x 0) with hle0 | hgt0
  · rw [(piecewiseHermite_def x f d t).1 hle0, panelHermitePoly_def]
    rfl
  · rw [piecewiseHermite_eq_eval_panelHermitePoly hx 0 ⟨hgt0.le, ht⟩, panelHermitePoly_def]
    rfl

/-- Cellwise representation: on every cell `[x j.castSucc, x j.succ]` (`j : Fin (N + 1)`),
`piecewiseHermite` coincides with the `j`-th local cubic `hermiteCell`. -/
theorem piecewiseHermite_eq_hermiteCell_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ) (j : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Icc (x j.castSucc) (x j.succ)) :
    piecewiseHermite x f d t =
      hermiteCell (x j.castSucc) (x j.succ) (f j.castSucc) (f j.succ)
        (d j.castSucc) (d j.succ) t := by
  rw [piecewiseHermite_eq_eval_panelHermitePoly hx j ht, panelHermitePoly_def,
    hermiteCell_eq_eval_hermitePoly (hx Fin.castSucc_lt_succ).ne]

/-- Nodal value interpolation `piecewiseHermite x f d (x i) = f i` at every breakpoint `i`. -/
@[simp] theorem piecewiseHermite_node {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    piecewiseHermite x f d (x i) = f i :=
  piecewiseHermite_apply_knot hx i

/-- Global differentiability of `piecewiseHermite` on `ℝ`. -/
theorem differentiable_piecewiseHermite {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) : Differentiable ℝ (piecewiseHermite x f d) :=
  (contDiff_one_piecewiseHermite hx).differentiable one_ne_zero

/-- Nodal derivative evaluation `deriv (piecewiseHermite x f d) (x i) = d i` at every node `i`. -/
@[simp] theorem deriv_piecewiseHermite_node {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    deriv (piecewiseHermite x f d) (x i) = d i :=
  deriv_piecewiseHermite_apply_knot hx i

/-- Pointwise `HasDerivAt` at every breakpoint `x i` with slope `d i`. -/
theorem hasDerivAt_piecewiseHermite_node {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    HasDerivAt (piecewiseHermite x f d) (d i) (x i) := by
  rw [← deriv_piecewiseHermite_node hx f d i]
  exact (differentiable_piecewiseHermite hx f d (x i)).hasDerivAt

/-- Cellwise first-derivative formula: on every cell `[x j.castSucc, x j.succ]`,
`deriv (piecewiseHermite x f d)` coincides with the derivative of the `j`-th local `hermiteCell`. -/
theorem deriv_piecewiseHermite_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) (j : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Icc (x j.castSucc) (x j.succ)) :
    deriv (piecewiseHermite x f d) t =
      deriv (hermiteCell (x j.castSucc) (x j.succ) (f j.castSucc) (f j.succ)
        (d j.castSucc) (d j.succ)) t := by
  have hud : UniqueDiffWithinAt ℝ (Icc (x j.castSucc) (x j.succ)) t :=
    uniqueDiffOn_Icc (hx Fin.castSucc_lt_succ) t ht
  have h1 := ((differentiable_piecewiseHermite hx f d t).hasDerivAt).hasDerivWithinAt
    (s := Icc (x j.castSucc) (x j.succ))
  have h2 := ((contDiff_hermiteCell (x j.castSucc) (x j.succ) (f j.castSucc) (f j.succ)
      (d j.castSucc) (d j.succ)).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (s := Icc (x j.castSucc) (x j.succ))
  have hcongr := h2.congr
    (fun s hs ↦ piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f d j hs)
    (piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f d j ht)
  exact (h1.derivWithin hud).symm.trans (hcongr.derivWithin hud)

/-- Additivity of `piecewiseHermite` in `(f, d)`. -/
theorem piecewiseHermite_add {N : ℕ} (x f₁ d₁ f₂ d₂ : Fin (N + 2) → ℝ) (t : ℝ) :
    piecewiseHermite x (f₁ + f₂) (d₁ + d₂) t =
      piecewiseHermite x f₁ d₁ t + piecewiseHermite x f₂ d₂ t := by
  classical
  have hpanel (k : Fin (N + 1)) :
      (panelHermitePoly x (f₁ + f₂) (d₁ + d₂) k).eval t =
        (panelHermitePoly x f₁ d₁ k).eval t + (panelHermitePoly x f₂ d₂ k).eval t := by
    simp only [panelHermitePoly_def, hermitePoly_def, Pi.add_apply, eval_add, eval_mul,
      eval_pow, eval_sub, eval_C, eval_X, div_eq_mul_inv]
    ring
  by_cases h0 : t ≤ x 0
  · rw [(piecewiseHermite_def x (f₁ + f₂) (d₁ + d₂) t).1 h0,
      (piecewiseHermite_def x f₁ d₁ t).1 h0, (piecewiseHermite_def x f₂ d₂ t).1 h0, hpanel 0]
  · by_cases hex : ∃ k : Fin (N + 1), t ∈ Ioc (x k.castSucc) (x k.succ)
    · rw [(piecewiseHermite_def x (f₁ + f₂) (d₁ + d₂) t).2.1 ⟨h0, hex⟩,
        (piecewiseHermite_def x f₁ d₁ t).2.1 ⟨h0, hex⟩,
        (piecewiseHermite_def x f₂ d₂ t).2.1 ⟨h0, hex⟩, hpanel hex.choose]
    · rw [(piecewiseHermite_def x (f₁ + f₂) (d₁ + d₂) t).2.2 h0 hex,
        (piecewiseHermite_def x f₁ d₁ t).2.2 h0 hex,
        (piecewiseHermite_def x f₂ d₂ t).2.2 h0 hex, hpanel (Fin.last N)]

/-- Scalar homogeneity of `piecewiseHermite` in `(f, d)`. -/
theorem piecewiseHermite_smul {N : ℕ} (x : Fin (N + 2) → ℝ) (c : ℝ)
    (f d : Fin (N + 2) → ℝ) (t : ℝ) :
    piecewiseHermite x (c • f) (c • d) t = c * piecewiseHermite x f d t := by
  classical
  have hpanel (k : Fin (N + 1)) :
      (panelHermitePoly x (c • f) (c • d) k).eval t =
        c * (panelHermitePoly x f d k).eval t := by
    simp only [panelHermitePoly_def, hermitePoly_def, Pi.smul_apply, smul_eq_mul,
      eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, div_eq_mul_inv]
    ring
  by_cases h0 : t ≤ x 0
  · rw [(piecewiseHermite_def x (c • f) (c • d) t).1 h0,
      (piecewiseHermite_def x f d t).1 h0, hpanel 0]
  · by_cases hex : ∃ k : Fin (N + 1), t ∈ Ioc (x k.castSucc) (x k.succ)
    · rw [(piecewiseHermite_def x (c • f) (c • d) t).2.1 ⟨h0, hex⟩,
        (piecewiseHermite_def x f d t).2.1 ⟨h0, hex⟩, hpanel hex.choose]
    · rw [(piecewiseHermite_def x (c • f) (c • d) t).2.2 h0 hex,
        (piecewiseHermite_def x f d t).2.2 h0 hex, hpanel (Fin.last N)]

/-- Exact global reproduction of polynomials of `natDegree ≤ 3` by `piecewiseHermite`. -/
theorem eval_eq_piecewiseHermite_of_natDegree_le_three {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (t : ℝ) :
    p.eval t = piecewiseHermite x (fun i ↦ p.eval (x i))
      (fun i ↦ p.derivative.eval (x i)) t := by
  refine (piecewiseHermite_eq_of_panelHermitePoly_eq ?_ t).symm
  intro k
  rw [panelHermitePoly_def]
  exact hermitePoly_of_natDegree_le_three (hx Fin.castSucc_lt_succ).ne hp

private lemma exists_mem_cell_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : Monotone x)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last (N + 1)))) :
    ∃ j : Fin (N + 1), t ∈ Icc (x j.castSucc) (x j.succ) := by
  induction N with
  | zero => exact ⟨0, ht⟩
  | succ N ih =>
    let jLast : Fin (N + 2) := Fin.last (N + 1)
    by_cases hlt : t ≤ x jLast.castSucc
    · obtain ⟨k, hk⟩ := ih (hx.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
        ⟨show (x ∘ Fin.castSucc) 0 ≤ t from ht.1, hlt⟩
      exact ⟨k.castSucc, hk⟩
    · push Not at hlt
      exact ⟨jLast, hlt.le, ht.2⟩

/-- **Uniqueness of $C^1$ cellwise-cubic functions on `[x 0, x (Fin.last (N + 1))]`**: any
function `g` that is `ContDiffOn ℝ 1` on `[x 0, x (Fin.last (N + 1))]`, coincides on each cell
`[x j.castSucc, x j.succ]` with a polynomial of `natDegree ≤ 3`, and has nodal values `f` and
relative derivatives `d` agrees with `piecewiseHermite x f d` on `[x 0, x (Fin.last (N + 1))]`. -/
theorem eqOn_piecewiseHermite_of_contDiffOn_one {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (x 0) (x (Fin.last (N + 1)))))
    (hpoly : ∀ j : Fin (N + 1), ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
      EqOn g (fun t ↦ p.eval t) (Icc (x j.castSucc) (x j.succ)))
    (hval : ∀ i : Fin (N + 2), g (x i) = f i)
    (hderiv : ∀ i : Fin (N + 2),
      derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))) (x i) = d i) :
    EqOn g (piecewiseHermite x f d) (Icc (x 0) (x (Fin.last (N + 1)))) := by
  let I := Icc (x 0) (x (Fin.last (N + 1)))
  have hdiffI : DifferentiableOn ℝ g I := hg.differentiableOn_one
  intro t ht
  obtain ⟨j, htj⟩ := exists_mem_cell_of_mem_Icc hx.monotone ht
  obtain ⟨p, hpdeg, hpeq⟩ := hpoly j
  let Ij := Icc (x j.castSucc) (x j.succ)
  have hlt_j : x j.castSucc < x j.succ := hx Fin.castSucc_lt_succ
  have hsub : Ij ⊆ I := Icc_subset_Icc (hx.monotone (Fin.zero_le _))
    (hx.monotone (Fin.le_last _))
  have hp_deriv_node : ∀ i : Fin (N + 2), x i ∈ Ij → p.derivative.eval (x i) = d i := by
    intro i hi
    have hg_I := (hdiffI (x i) (hsub hi)).hasDerivWithinAt
    have hg_Ij : HasDerivWithinAt g (d i) Ij (x i) := by
      rw [← hderiv i]
      exact hg_I.mono hsub
    have hp_g : HasDerivWithinAt g (p.derivative.eval (x i)) Ij (x i) :=
      ((p.hasDerivAt (x i)).hasDerivWithinAt).congr hpeq (hpeq hi)
    exact (hp_g.derivWithin (uniqueDiffOn_Icc hlt_j (x i) hi)).symm.trans
      (hg_Ij.derivWithin (uniqueDiffOn_Icc hlt_j (x i) hi))
  have hpa : p.eval (x j.castSucc) = f j.castSucc :=
    (hpeq ⟨le_rfl, hlt_j.le⟩).symm.trans (hval j.castSucc)
  have hpb : p.eval (x j.succ) = f j.succ :=
    (hpeq ⟨hlt_j.le, le_rfl⟩).symm.trans (hval j.succ)
  have hpda := hp_deriv_node j.castSucc ⟨le_rfl, hlt_j.le⟩
  have hpdb := hp_deriv_node j.succ ⟨hlt_j.le, le_rfl⟩
  exact (hpeq htj).trans ((eval_eq_hermiteCell_of_natDegree_le_three hlt_j.ne hpdeg t).trans
    (by rw [hpa, hpb, hpda, hpdb, ← piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f d j htj]))

/-- The two-cell `piecewiseHermite` on `![0, 1, 2]` with values `![0, 0, 1]` and zero slopes
`![0, 0, 0]` is globally `ContDiff ℝ 1` yet fails `ContDiffAt ℝ 2` at the interior breakpoint `1`
(left second derivative `0`, right second derivative `6`). -/
theorem not_contDiffAt_two_piecewiseHermite_twoCell :
    StrictMono (![0, 1, 2] : Fin 3 → ℝ) ∧
      ContDiff ℝ 1 (piecewiseHermite ![0, 1, 2] ![0, 0, 1] ![0, 0, 0]) ∧
      ¬ ContDiffAt ℝ 2 (piecewiseHermite ![0, 1, 2] ![0, 0, 1] ![0, 0, 0]) 1 := by
  have hx : StrictMono (![0, 1, 2] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  let S := piecewiseHermite (![0, 1, 2] : Fin 3 → ℝ) ![0, 0, 1] ![0, 0, 0]
  refine ⟨hx, contDiff_one_piecewiseHermite hx, fun h2 ↦ ?_⟩
  have hdS : DifferentiableAt ℝ (deriv S) 1 :=
    (h2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 : deriv S 1 = 0 := deriv_piecewiseHermite_node hx ![0, 0, 1] ![0, 0, 0] 1
  have hleft : HasDerivWithinAt (deriv S) 0 (Iic 1) 1 := by
    refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hd1
    filter_upwards [Icc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have h0 := deriv_piecewiseHermite_of_mem_Icc hx ![0, 0, 1] ![0, 0, 0] 0 (by simpa using hs)
    simpa [S, deriv_hermiteCell] using h0
  have hright : HasDerivWithinAt (deriv S) 6 (Ici 1) 1 := by
    have hC1 : HasDerivAt (deriv (hermiteCell 1 2 0 1 0 0)) 6 1 :=
      (hasDerivAt_deriv_hermiteCell 1 2 0 1 0 0 1).congr_deriv (by norm_num)
    refine hC1.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (hd1.trans (deriv_hermiteCell_left (by norm_num) 0 1 0 0).symm)
    filter_upwards [Icc_mem_nhdsGE (one_lt_two : (1 : ℝ) < 2)] with s hs
    simpa [S] using deriv_piecewiseHermite_of_mem_Icc hx ![0, 0, 1] ![0, 0, 0] 1
      (by simpa using hs)
  exact not_differentiableAt_of_derivWithin_ne hleft hright (by norm_num) hdS

/-- Existential witness that global `piecewiseHermite` is `ContDiff ℝ 1` on `ℝ` without being
`ContDiffAt ℝ 2` at an interior breakpoint unless slopes are coupled. -/
theorem exists_piecewiseHermite_not_contDiffAt_two :
    ∃ (x f d : Fin 3 → ℝ), StrictMono x ∧
      ContDiff ℝ 1 (piecewiseHermite x f d) ∧
      ¬ ContDiffAt ℝ 2 (piecewiseHermite x f d) (x 1) := by
  obtain ⟨hx, hc1, hnotc2⟩ := not_contDiffAt_two_piecewiseHermite_twoCell
  exact ⟨![0, 1, 2], ![0, 0, 1], ![0, 0, 0], hx, hc1, hnotc2⟩

end CellwiseBridges

end PaperLib.CubicSpline
