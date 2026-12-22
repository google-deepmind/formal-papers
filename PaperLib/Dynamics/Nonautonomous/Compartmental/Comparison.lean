module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Affine Comparison and Dissipative Recurrences

This module develops the discrete-time comparison theory, closed-form geometric evaluations,
asymptotic bounds, and hypothesis-sharpness counterexamples for scalar affine recurrences and
dissipative one-step inequalities on `ℕ → ℝ`:

1. **Scalar affine iterates**: `PaperLib.Dynamics.Compartmental.affineIterate c b x₀` defines the
   canonical orbit of `x (t + 1) = c * x t + b` starting at `x 0 = x₀`, together with its
   recursive unfolding API (`affineIterate_def`, `affineIterate_zero`, `affineIterate_succ`) and
   nonnegativity preservation (`affineIterate_nonneg`).
2. **Closed forms and contractive equilibrium convergence**: for `c ≠ 1`, `affine_fixedPoint_iff`,
   `affineIterate_one_step_eq_self_iff`, and `affineIterate_fixedPoint` characterize the unique
   fixed point `b / (1 - c)`, while `affineIterate_eq_geom`, `affineIterate_eq_centered`, and
   `abs_affineIterate_sub_fixedPoint` give the geometric and centered closed forms and fixed-point
   distance formula; at the unit-root boundary `c = 1`, `affineIterate_one` gives linear drift
   `x₀ + t * b`; and for `|c| < 1`, `tendsto_affineIterate_atTop` establishes convergence to
   `b / (1 - c)`.
3. **Discrete affine comparison and nonnegativity**: `le_affineIterate_of_step_le` and
   `affineIterate_le_of_le_step` compare arbitrary sequences satisfying one-step affine upper or
   lower inequalities against `affineIterate` when `0 ≤ c`, while `nonneg_of_step_nonneg` proves
   forward nonnegativity for nonautonomous nonnegative affine lower bounds.
4. **Dissipative `1 - lam` recurrences (`0 < lam ≤ 1`)**: for sequences satisfying
   `x (t + 1) ≤ (1 - lam) * x t + b` with `0 < lam ≤ 1`, `dissipative_pow_mem_Icc` keeps
   `(1 - lam) ^ t ∈ [0, 1]`, and we establish the transient geometric envelope
   `dissipative_geom_bound`, forward-invariant ceiling `dissipative_le_of_le`, uniform ceiling
   `dissipative_le_max`, supremum sharpness `sSup_range_affineIterate_dissipative`, nonnegative
   additive bound `dissipative_le_add_div`, upper and metric boundedness
   (`bddAbove_range_of_dissipative_step`, `isBounded_range_of_dissipative_step_of_bddBelow`,
   `isBounded_range_of_dissipative_step_of_nonneg`), eventual `ε`-absorption
   `dissipative_eventually_le` into `(-∞, b / lam + ε]`, and cascade ceiling and boundedness
   propagation (`dissipative_cascade_le_max`, `dissipative_cascade_bddAbove`,
   `dissipative_cascade_isBounded`).
5. **Sharpness counterexamples**: at `c = 1` (`lam = 0`) with `0 < b`, the orbit is strictly
   increasing (`strictMono_affineIterate_one_of_pos`), diverges to `+∞`
   (`tendsto_affineIterate_one_atTop_of_pos`), and is unbounded above
   (`not_bddAbove_range_affineIterate_one_of_pos`); for `1 < lam` and `0 < x₀`, a single unforced
   step drops below zero (`affineIterate_neg_step_of_gt_one`), while
   `abs_affineIterate_zero_forcing_of_gt_one` and
   `tendsto_abs_affineIterate_zero_forcing_atTop_of_gt_two` give the exact geometric magnitude
   formula and exponential divergence to `+∞` when `2 < lam`.

## Main declarations

- `PaperLib.Dynamics.Compartmental.affineIterate`,
  `PaperLib.Dynamics.Compartmental.affineIterate_def`,
  `PaperLib.Dynamics.Compartmental.affineIterate_zero`,
  `PaperLib.Dynamics.Compartmental.affineIterate_succ`,
  `PaperLib.Dynamics.Compartmental.affineIterate_nonneg`: scalar affine recurrence orbit and
  basic API.
- `PaperLib.Dynamics.Compartmental.affine_fixedPoint_iff`,
  `PaperLib.Dynamics.Compartmental.affineIterate_one_step_eq_self_iff`,
  `PaperLib.Dynamics.Compartmental.affineIterate_fixedPoint`,
  `PaperLib.Dynamics.Compartmental.affineIterate_eq_geom`,
  `PaperLib.Dynamics.Compartmental.affineIterate_eq_centered`,
  `PaperLib.Dynamics.Compartmental.affineIterate_one`,
  `PaperLib.Dynamics.Compartmental.abs_affineIterate_sub_fixedPoint`,
  `PaperLib.Dynamics.Compartmental.tendsto_affineIterate_atTop`: fixed-point characterization,
  geometric, centered, and linear closed forms, fixed-point distance formula, and contractive
  convergence.
- `PaperLib.Dynamics.Compartmental.le_affineIterate_of_step_le`,
  `PaperLib.Dynamics.Compartmental.affineIterate_le_of_le_step`,
  `PaperLib.Dynamics.Compartmental.nonneg_of_step_nonneg`: discrete affine upper/lower comparison
  and nonautonomous nonnegativity preservation.
- `PaperLib.Dynamics.Compartmental.dissipative_pow_mem_Icc`,
  `PaperLib.Dynamics.Compartmental.dissipative_geom_bound`,
  `PaperLib.Dynamics.Compartmental.dissipative_le_of_le`,
  `PaperLib.Dynamics.Compartmental.dissipative_le_max`,
  `PaperLib.Dynamics.Compartmental.sSup_range_affineIterate_dissipative`,
  `PaperLib.Dynamics.Compartmental.dissipative_le_add_div`,
  `PaperLib.Dynamics.Compartmental.bddAbove_range_of_dissipative_step`,
  `PaperLib.Dynamics.Compartmental.isBounded_range_of_dissipative_step_of_bddBelow`,
  `PaperLib.Dynamics.Compartmental.isBounded_range_of_dissipative_step_of_nonneg`,
  `PaperLib.Dynamics.Compartmental.dissipative_eventually_le`,
  `PaperLib.Dynamics.Compartmental.dissipative_cascade_le_max`,
  `PaperLib.Dynamics.Compartmental.dissipative_cascade_bddAbove`,
  `PaperLib.Dynamics.Compartmental.dissipative_cascade_isBounded`: transient, uniform,
  supremum-sharp, asymptotic, metric-boundedness, and cascade bounds for dissipative `1 - lam`
  recurrences with `0 < lam ≤ 1`.
- `PaperLib.Dynamics.Compartmental.strictMono_affineIterate_one_of_pos`,
  `PaperLib.Dynamics.Compartmental.tendsto_affineIterate_one_atTop_of_pos`,
  `PaperLib.Dynamics.Compartmental.not_bddAbove_range_affineIterate_one_of_pos`,
  `PaperLib.Dynamics.Compartmental.affineIterate_neg_step_of_gt_one`,
  `PaperLib.Dynamics.Compartmental.abs_affineIterate_zero_forcing_of_gt_one`,
  `PaperLib.Dynamics.Compartmental.tendsto_abs_affineIterate_zero_forcing_atTop_of_gt_two`:
  boundary sharpness witnesses at `c = 1` (`lam = 0`), `1 < lam`, and `2 < lam`.

## References

- F. Brauer and C. Castillo-Chavez, *Mathematical Models in Population Biology and Epidemiology*,
  2nd ed., Texts in Applied Mathematics 40, Springer, New York, 2012,
  DOI `10.1007/978-1-4614-1686-9`, ISBN `978-1-4614-1685-2`.
- J. A. Jacquez and C. P. Simon, *Qualitative Theory of Compartmental Systems*, SIAM Review,
  1993, DOI `10.1137/1035003`.
- H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs 41, AMS, 2008 (orig. 1995),
  DOI `10.1090/surv/041`, ISBN `978-0-8218-4487-8`.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer-Verlag, New York, 2001, DOI `10.1007/978-1-4613-0003-8`,
  ISBN `978-0-387-95116-4`.
* Oluwatosin Babasola, Olayemi Adeyemi, Ron Buckmire, Daozhou Gao, Maila Hallare, et al., *A
  Discrete-Time Model of the Academic Pipeline in Mathematical Sciences with Constrained Hiring
  in the United States*, arXiv:2602.12188 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.Compartmental

/-! ### Scalar Affine Iterates -/

/-- The discrete-time scalar affine orbit `ℕ → ℝ` with multiplier `c`, constant forcing `b`, and
initial value `x₀`, defined recursively by `0 ↦ x₀` and `t + 1 ↦ c * x t + b`. -/
def affineIterate (c b x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => c * affineIterate c b x₀ t + b

/-- Recursive defining equation for `PaperLib.Dynamics.Compartmental.affineIterate`. -/
theorem affineIterate_def (c b x₀ : ℝ) :
    affineIterate c b x₀ = fun
      | 0 => x₀
      | t + 1 => c * affineIterate c b x₀ t + b := by
  ext (_ | t) <;> rfl

/-- Initial value of `PaperLib.Dynamics.Compartmental.affineIterate` at `t = 0`. -/
@[simp, grind =]
theorem affineIterate_zero (c b x₀ : ℝ) : affineIterate c b x₀ 0 = x₀ := by rfl

/-- One-step recurrence equation for `PaperLib.Dynamics.Compartmental.affineIterate` at
`t + 1`. -/
@[simp, grind =]
theorem affineIterate_succ (c b x₀ : ℝ) (t : ℕ) :
    affineIterate c b x₀ (t + 1) = c * affineIterate c b x₀ t + b := by rfl

/-- Nonnegativity preservation for `PaperLib.Dynamics.Compartmental.affineIterate` under `0 ≤ c`,
`0 ≤ b`, and `0 ≤ x₀`. -/
theorem affineIterate_nonneg {c b x₀ : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hx₀ : 0 ≤ x₀) (t : ℕ) :
    0 ≤ affineIterate c b x₀ t := by
  induction t with
  | zero => exact hx₀
  | succ t ih => exact add_nonneg (mul_nonneg hc ih) hb

/-! ### Closed Forms and Equilibrium Convergence -/

/-- Fixed-point characterization for the scalar affine map `x ↦ c * x + b` when `c ≠ 1`:
`c * x + b = x` holds if and only if `x = b / (1 - c)`. -/
theorem affine_fixedPoint_iff {c : ℝ} (hc : c ≠ 1) (b x : ℝ) :
    c * x + b = x ↔ x = b / (1 - c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [eq_div_iff h1c]
  constructor <;> intro h <;> linarith

/-- One-step fixed-point characterization for `PaperLib.Dynamics.Compartmental.affineIterate`
when `c ≠ 1`: `affineIterate c b x 1 = x` holds if and only if `x = b / (1 - c)`. -/
theorem affineIterate_one_step_eq_self_iff {c : ℝ} (hc : c ≠ 1) (b x : ℝ) :
    affineIterate c b x 1 = x ↔ x = b / (1 - c) := by
  rw [affineIterate_succ, affineIterate_zero]
  exact affine_fixedPoint_iff hc b x

/-- Stationarity of `PaperLib.Dynamics.Compartmental.affineIterate` at the fixed point
`b / (1 - c)` when `c ≠ 1`: `affineIterate c b (b / (1 - c)) t = b / (1 - c)` for all `t`. -/
theorem affineIterate_fixedPoint {c : ℝ} (hc : c ≠ 1) (b : ℝ) (t : ℕ) :
    affineIterate c b (b / (1 - c)) t = b / (1 - c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [affineIterate_succ, ih]
    exact (affine_fixedPoint_iff hc b (b / (1 - c))).mpr rfl

/-- Closed-form geometric evaluation of `PaperLib.Dynamics.Compartmental.affineIterate` when
`c ≠ 1`: `affineIterate c b x₀ t = c ^ t * x₀ + b * (1 - c ^ t) / (1 - c)`. -/
theorem affineIterate_eq_geom {c : ℝ} (hc : c ≠ 1) (b x₀ : ℝ) (t : ℕ) :
    affineIterate c b x₀ t = c ^ t * x₀ + b * (1 - c ^ t) / (1 - c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [affineIterate_succ, ih]
    field_simp [h1c]
    ring

/-- Centered closed-form representation of `PaperLib.Dynamics.Compartmental.affineIterate` around
the fixed point `b / (1 - c)` when `c ≠ 1`:
`affineIterate c b x₀ t = b / (1 - c) + c ^ t * (x₀ - b / (1 - c))`. -/
theorem affineIterate_eq_centered {c : ℝ} (hc : c ≠ 1) (b x₀ : ℝ) (t : ℕ) :
    affineIterate c b x₀ t = b / (1 - c) + c ^ t * (x₀ - b / (1 - c)) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [affineIterate_eq_geom hc b x₀ t]
  field_simp [h1c]
  ring

/-- Exact distance to the fixed point `b / (1 - c)` along
`PaperLib.Dynamics.Compartmental.affineIterate` when `c ≠ 1`:
`|affineIterate c b x₀ t - b / (1 - c)| = |c| ^ t * |x₀ - b / (1 - c)|`. -/
theorem abs_affineIterate_sub_fixedPoint {c : ℝ} (hc : c ≠ 1) (b x₀ : ℝ) (t : ℕ) :
    |affineIterate c b x₀ t - b / (1 - c)| = |c| ^ t * |x₀ - b / (1 - c)| := by
  rw [affineIterate_eq_centered hc b x₀ t, add_sub_cancel_left, abs_mul, abs_pow]

/-- At unit multiplier `c = 1`, `PaperLib.Dynamics.Compartmental.affineIterate 1 b x₀ t` grows
linearly as `x₀ + t * b`. -/
@[simp]
theorem affineIterate_one (b x₀ : ℝ) (t : ℕ) :
    affineIterate 1 b x₀ t = x₀ + (t : ℝ) * b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [affineIterate_succ, ih]
    push_cast
    ring

/-- When `|c| < 1`, `PaperLib.Dynamics.Compartmental.affineIterate c b x₀` converges as `t → ∞`
to the unique affine equilibrium `b / (1 - c)`. -/
theorem tendsto_affineIterate_atTop {c : ℝ} (hc : |c| < 1) (b x₀ : ℝ) :
    Filter.Tendsto (affineIterate c b x₀) Filter.atTop (nhds (b / (1 - c))) := by
  have hc_ne : c ≠ 1 := (abs_lt.mp hc).2.ne
  have hpow : Filter.Tendsto (fun t : ℕ ↦ c ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hc
  have hlim : Filter.Tendsto (fun t : ℕ ↦ c ^ t * x₀ + b * (1 - c ^ t) / (1 - c))
      Filter.atTop (nhds (b / (1 - c))) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ c ^ t * x₀) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hpow.mul_const x₀
    have h2 : Filter.Tendsto (fun t : ℕ ↦ b * (1 - c ^ t) / (1 - c))
        Filter.atTop (nhds (b / (1 - c))) := by
      simpa only [sub_zero, mul_one] using ((hpow.const_sub 1).const_mul b).div_const (1 - c)
    simpa only [zero_add] using h1.add h2
  exact hlim.congr fun t ↦ (affineIterate_eq_geom hc_ne b x₀ t).symm

/-! ### Discrete Affine Comparison and Nonnegativity -/

/-- Upper discrete affine comparison: if `0 ≤ c`, `x 0 ≤ x₀`, and `x (t + 1) ≤ c * x t + b` for
all `t`, then `x t ≤ affineIterate c b x₀ t` for all `t`. -/
theorem le_affineIterate_of_step_le {x : ℕ → ℝ} {c b x₀ : ℝ} (hc : 0 ≤ c) (h0 : x 0 ≤ x₀)
    (hstep : ∀ t, x (t + 1) ≤ c * x t + b) (t : ℕ) :
    x t ≤ affineIterate c b x₀ t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact (hstep t).trans (add_le_add (mul_le_mul_of_nonneg_left ih hc) le_rfl)

/-- Lower discrete affine comparison: if `0 ≤ c`, `x₀ ≤ x 0`, and `c * x t + b ≤ x (t + 1)` for
all `t`, then `affineIterate c b x₀ t ≤ x t` for all `t`. -/
theorem affineIterate_le_of_le_step {x : ℕ → ℝ} {c b x₀ : ℝ} (hc : 0 ≤ c) (h0 : x₀ ≤ x 0)
    (hstep : ∀ t, c * x t + b ≤ x (t + 1)) (t : ℕ) :
    affineIterate c b x₀ t ≤ x t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hc) le_rfl).trans (hstep t)

/-- Forward nonnegativity for nonautonomous scalar sequences satisfying
`c t * x t + b t ≤ x (t + 1)` with `0 ≤ x 0`, `0 ≤ c t`, and `0 ≤ b t`. -/
theorem nonneg_of_step_nonneg {x c b : ℕ → ℝ} (h0 : 0 ≤ x 0) (hc : ∀ t, 0 ≤ c t)
    (hb : ∀ t, 0 ≤ b t) (hstep : ∀ t, c t * x t + b t ≤ x (t + 1)) (t : ℕ) :
    0 ≤ x t := by
  induction t with
  | zero => exact h0
  | succ t ih => exact (add_nonneg (mul_nonneg (hc t) ih) (hb t)).trans (hstep t)

/-! ### Dissipative `1 - lam` Recurrence Bounds -/

/-- For damping rate `0 < lam ≤ 1`, the geometric retention factor `(1 - lam) ^ t` lies in the
unit interval `[0, 1]` for every `t : ℕ`. -/
theorem dissipative_pow_mem_Icc {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (t : ℕ) :
    (1 - lam) ^ t ∈ Set.Icc 0 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hlam_le) t,
    pow_le_one₀ (sub_nonneg.mpr hlam_le) (sub_le_self 1 hlam_pos.le)⟩

/-- Transient geometric upper bound for a dissipative recurrence `x (t + 1) ≤ (1 - lam) * x t + b`
with damping rate `0 < lam ≤ 1`:
`x t ≤ (1 - lam) ^ t * x 0 + (1 - (1 - lam) ^ t) * (b / lam)`. -/
theorem dissipative_geom_bound {x : ℕ → ℝ} {lam b : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (t : ℕ) :
    x t ≤ (1 - lam) ^ t * x 0 + (1 - (1 - lam) ^ t) * (b / lam) := by
  have hc_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  have hc_ne : 1 - lam ≠ 1 := (sub_lt_self 1 hlam_pos).ne
  calc x t
    _ ≤ affineIterate (1 - lam) b (x 0) t :=
      le_affineIterate_of_step_le hc_nonneg le_rfl hstep t
    _ = (1 - lam) ^ t * x 0 + b * (1 - (1 - lam) ^ t) / (1 - (1 - lam)) :=
      affineIterate_eq_geom hc_ne b (x 0) t
    _ = (1 - lam) ^ t * x 0 + (1 - (1 - lam) ^ t) * (b / lam) := by ring

/-- Uniform ceiling `x t ≤ max (x 0) (b / lam)` for any sequence satisfying the dissipative step
inequality `x (t + 1) ≤ (1 - lam) * x t + b` with `0 < lam ≤ 1`. -/
theorem dissipative_le_max {x : ℕ → ℝ} {lam b : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (t : ℕ) :
    x t ≤ max (x 0) (b / lam) := by
  have hpow_nonneg : 0 ≤ (1 - lam) ^ t := pow_nonneg (sub_nonneg.mpr hlam_le) t
  have h1_sub_nonneg : 0 ≤ 1 - (1 - lam) ^ t :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hlam_le) (sub_le_self 1 hlam_pos.le))
  calc x t
    _ ≤ (1 - lam) ^ t * x 0 + (1 - (1 - lam) ^ t) * (b / lam) :=
      dissipative_geom_bound hlam_pos hlam_le hstep t
    _ ≤ (1 - lam) ^ t * max (x 0) (b / lam) +
        (1 - (1 - lam) ^ t) * max (x 0) (b / lam) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hpow_nonneg)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h1_sub_nonneg)
    _ = max (x 0) (b / lam) := by ring

/-- Forward invariance of any threshold `M` satisfying `b / lam ≤ M` and `x 0 ≤ M` for a
dissipative recurrence `x (t + 1) ≤ (1 - lam) * x t + b` with `0 < lam ≤ 1`. -/
theorem dissipative_le_of_le {x : ℕ → ℝ} {lam b M : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (hbM : b / lam ≤ M) (h0 : x 0 ≤ M)
    (t : ℕ) :
    x t ≤ M :=
  (dissipative_le_max hlam_pos hlam_le hstep t).trans (max_le h0 hbM)

/-- Additive upper bound `x t ≤ x 0 + b / lam` for a dissipative recurrence
`x (t + 1) ≤ (1 - lam) * x t + b` with `0 ≤ x 0`, `0 ≤ b`, and `0 < lam ≤ 1`. -/
theorem dissipative_le_add_div {x : ℕ → ℝ} {lam b : ℝ} (h0 : 0 ≤ x 0) (hb : 0 ≤ b)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (t : ℕ) :
    x t ≤ x 0 + b / lam :=
  (dissipative_le_max hlam_pos hlam_le hstep t).trans
    (max_le (le_add_of_nonneg_right (div_nonneg hb hlam_pos.le)) (le_add_of_nonneg_left h0))

/-- Every sequence satisfying `x (t + 1) ≤ (1 - lam) * x t + b` with `0 < lam ≤ 1` has a
bounded-above range in `ℝ`. -/
theorem bddAbove_range_of_dissipative_step {x : ℕ → ℝ} {lam b : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) :
    BddAbove (Set.range x) :=
  ⟨max (x 0) (b / lam), Set.forall_mem_range.mpr (dissipative_le_max hlam_pos hlam_le hstep)⟩

/-- Sharpness of the uniform ceiling `max x₀ (b / lam)` along the exact dissipative affine orbit
`affineIterate (1 - lam) b x₀` for `0 < lam ≤ 1`: the supremum of its range equals
`max x₀ (b / lam)`. -/
theorem sSup_range_affineIterate_dissipative {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (b x₀ : ℝ) :
    sSup (Set.range (affineIterate (1 - lam) b x₀)) = max x₀ (b / lam) := by
  have hstep : ∀ t,
      affineIterate (1 - lam) b x₀ (t + 1) ≤ (1 - lam) * affineIterate (1 - lam) b x₀ t + b :=
    fun t ↦ (affineIterate_succ (1 - lam) b x₀ t).le
  have h_bdd : BddAbove (Set.range (affineIterate (1 - lam) b x₀)) :=
    bddAbove_range_of_dissipative_step hlam_pos hlam_le hstep
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact dissipative_le_max hlam_pos hlam_le hstep t
  · exact le_csSup h_bdd ⟨0, affineIterate_zero (1 - lam) b x₀⟩
  · have h_abs : |1 - lam| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h_lim := tendsto_affineIterate_atTop h_abs b x₀
    rw [sub_sub_cancel] at h_lim
    exact le_of_tendsto h_lim (Filter.Eventually.of_forall fun t ↦
      le_csSup h_bdd (Set.mem_range_self t))

/-- Metric boundedness of a dissipative recurrence `x (t + 1) ≤ (1 - lam) * x t + b` with
`0 < lam ≤ 1` whenever its range is bounded below. -/
theorem isBounded_range_of_dissipative_step_of_bddBelow {x : ℕ → ℝ} {lam b : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (hbelow : BddBelow (Set.range x)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨L, hL⟩ := hbelow
  obtain ⟨U, hU⟩ := bddAbove_range_of_dissipative_step hlam_pos hlam_le hstep
  exact (Metric.isBounded_Icc L U).subset
    (Set.range_subset_iff.mpr fun t ↦ ⟨hL (Set.mem_range_self t), hU (Set.mem_range_self t)⟩)

/-- Metric boundedness of a nonnegative dissipative recurrence `x (t + 1) ≤ (1 - lam) * x t + b`
with `0 < lam ≤ 1`. -/
theorem isBounded_range_of_dissipative_step_of_nonneg {x : ℕ → ℝ} {lam b : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (hx_nonneg : ∀ t, 0 ≤ x t) :
    Bornology.IsBounded (Set.range x) :=
  isBounded_range_of_dissipative_step_of_bddBelow hlam_pos hlam_le hstep
    ⟨0, Set.forall_mem_range.mpr hx_nonneg⟩

/-- Eventual `ε`-absorption for dissipative recurrences: if `0 < lam ≤ 1`,
`x (t + 1) ≤ (1 - lam) * x t + b` for all `t`, and `0 < ε`, then eventually `x t ≤ b / lam + ε`. -/
theorem dissipative_eventually_le {x : ℕ → ℝ} {lam b ε : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + b) (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, x t ≤ b / lam + ε := by
  have hlim : Filter.Tendsto (fun t : ℕ ↦ (1 - lam) ^ t * (x 0 - b / lam))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hlam_le)
        (sub_lt_self 1 hlam_pos)).mul_const (x 0 - b / lam)
  refine (hlim.eventually (Iio_mem_nhds hε)).mono fun t ht ↦ ?_
  calc x t
    _ ≤ (1 - lam) ^ t * x 0 + (1 - (1 - lam) ^ t) * (b / lam) :=
      dissipative_geom_bound hlam_pos hlam_le hstep t
    _ = b / lam + (1 - lam) ^ t * (x 0 - b / lam) := by ring
    _ ≤ b / lam + ε := add_le_add le_rfl ht.le

/-- Quantitative ceiling along a dissipative cascade: if `0 < lam ≤ 1`, `0 ≤ α`, `u t ≤ U` for
all `t`, and `x (t + 1) ≤ (1 - lam) * x t + α * u t + β` for all `t`, then
`x t ≤ max (x 0) ((α * U + β) / lam)` for every `t`. -/
theorem dissipative_cascade_le_max {u x : ℕ → ℝ} {lam α β U : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hα : 0 ≤ α) (hu : ∀ t, u t ≤ U)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + α * u t + β) (t : ℕ) :
    x t ≤ max (x 0) ((α * U + β) / lam) :=
  dissipative_le_max hlam_pos hlam_le (b := α * U + β)
    (fun s ↦ (hstep s).trans (by linarith [mul_le_mul_of_nonneg_left (hu s) hα])) t

/-- Boundedness propagation along a dissipative cascade: if `0 < lam ≤ 1`, `0 ≤ α`, `u` is bounded
above, and `x (t + 1) ≤ (1 - lam) * x t + α * u t + β` for all `t`, then `x` is bounded above. -/
theorem dissipative_cascade_bddAbove {u x : ℕ → ℝ} {lam α β : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hα : 0 ≤ α) (hu : BddAbove (Set.range u))
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + α * u t + β) :
    BddAbove (Set.range x) := by
  obtain ⟨U, hU⟩ := hu
  refine bddAbove_range_of_dissipative_step hlam_pos hlam_le (b := α * U + β) fun t ↦ ?_
  calc x (t + 1)
    _ ≤ (1 - lam) * x t + α * u t + β := hstep t
    _ = (1 - lam) * x t + (α * u t + β) := add_assoc _ _ _
    _ ≤ (1 - lam) * x t + (α * U + β) :=
      add_le_add le_rfl
        (add_le_add (mul_le_mul_of_nonneg_left (hU (Set.mem_range_self t)) hα) le_rfl)

/-- Metric boundedness along a nonnegative dissipative cascade: if `0 < lam ≤ 1`, `0 ≤ α`, `u` is
bounded above, `0 ≤ x t` for all `t`, and `x (t + 1) ≤ (1 - lam) * x t + α * u t + β` for all `t`,
then the range of `x` is metrically bounded. -/
theorem dissipative_cascade_isBounded {u x : ℕ → ℝ} {lam α β : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (hα : 0 ≤ α) (hu : BddAbove (Set.range u))
    (hx_nonneg : ∀ t, 0 ≤ x t)
    (hstep : ∀ t, x (t + 1) ≤ (1 - lam) * x t + α * u t + β) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨U, hU⟩ := hu
  refine isBounded_range_of_dissipative_step_of_nonneg hlam_pos hlam_le (b := α * U + β)
    (fun t ↦ ?_) hx_nonneg
  exact (hstep t).trans (by linarith [mul_le_mul_of_nonneg_left (hU (Set.mem_range_self t)) hα])

/-! ### Sharpness Counterexamples -/

/-- At `c = 1` (`lam = 0`), any positive forcing `0 < b` makes `affineIterate 1 b x₀` strictly
increasing. -/
theorem strictMono_affineIterate_one_of_pos {b : ℝ} (hb : 0 < b) (x₀ : ℝ) :
    StrictMono (affineIterate 1 b x₀) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [affineIterate_succ, one_mul]
  exact lt_add_of_pos_right _ hb

/-- Divergence to `+∞` at `c = 1` (`lam = 0`) under positive forcing `0 < b`:
`affineIterate 1 b x₀ t → +∞` as `t → ∞`. -/
theorem tendsto_affineIterate_one_atTop_of_pos {b : ℝ} (hb : 0 < b) (x₀ : ℝ) :
    Filter.Tendsto (affineIterate 1 b x₀) Filter.atTop Filter.atTop := by
  have hlim : Filter.Tendsto (fun t : ℕ ↦ x₀ + (t : ℝ) * b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop x₀
      (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  exact hlim.congr fun t ↦ (affineIterate_one b x₀ t).symm

/-- Sharpness of `0 < lam` (`c < 1`) for boundedness: at `c = 1` (`lam = 0`), any positive forcing
`0 < b` produces an affine orbit whose range is not bounded above. -/
theorem not_bddAbove_range_affineIterate_one_of_pos {b : ℝ} (hb : 0 < b) (x₀ : ℝ) :
    ¬ BddAbove (Set.range (affineIterate 1 b x₀)) := by
  rintro ⟨M, hM⟩
  obtain ⟨t, ht⟩ := exists_nat_gt ((M - x₀) / b)
  have hlt : M < affineIterate 1 b x₀ t := by
    rw [affineIterate_one]
    exact sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hb).mp ht)
  exact hlt.not_ge (hM (Set.mem_range_self t))

/-- Sharpness of `lam ≤ 1` (`0 ≤ 1 - lam`) for nonnegativity preservation: when `1 < lam`, any
positive initial value `0 < x₀` maps to a strictly negative state in a single unforced step. -/
theorem affineIterate_neg_step_of_gt_one {lam x₀ : ℝ} (hlam : 1 < lam) (hx₀ : 0 < x₀) :
    affineIterate (1 - lam) 0 x₀ 1 < 0 := by
  rw [affineIterate_succ, affineIterate_zero, add_zero]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hlam) hx₀

/-- Exact magnitude formula for unforced over-dissipative iterates when `1 < lam` and `0 ≤ x₀`:
`|affineIterate (1 - lam) 0 x₀ t| = (lam - 1) ^ t * x₀` for every `t : ℕ`. -/
theorem abs_affineIterate_zero_forcing_of_gt_one {lam x₀ : ℝ} (hlam : 1 < lam)
    (hx₀ : 0 ≤ x₀) (t : ℕ) :
    |affineIterate (1 - lam) 0 x₀ t| = (lam - 1) ^ t * x₀ := by
  have hc : 1 - lam ≠ 1 := (sub_lt_self 1 (zero_lt_one.trans hlam)).ne
  rw [affineIterate_eq_geom hc 0 x₀ t, zero_mul, zero_div, add_zero, abs_mul, abs_pow,
    abs_of_neg (sub_neg.mpr hlam), neg_sub, abs_of_nonneg hx₀]

/-- Exponential blow-up of unforced over-dissipative iterates when `2 < lam` and `0 < x₀`:
`|affineIterate (1 - lam) 0 x₀ t| → +∞` as `t → ∞`. -/
theorem tendsto_abs_affineIterate_zero_forcing_atTop_of_gt_two {lam x₀ : ℝ} (hlam : 2 < lam)
    (hx₀ : 0 < x₀) :
    Filter.Tendsto (fun t ↦ |affineIterate (1 - lam) 0 x₀ t|) Filter.atTop Filter.atTop := by
  have h1 : 1 < lam := one_lt_two.trans hlam
  have hlim : Filter.Tendsto (fun t : ℕ ↦ (lam - 1) ^ t * x₀) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < lam - 1)).atTop_mul_const hx₀
  exact hlim.congr fun t ↦ (abs_affineIterate_zero_forcing_of_gt_one h1 hx₀.le t).symm

end PaperLib.Dynamics.Compartmental
