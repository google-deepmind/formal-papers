module

public import PaperLib.Analysis.DifferenceEquation.TimeScale.FloorProj
public import PaperLib.Analysis.DifferenceEquation.TimeScale.RdContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Hilger Delta Integral, Fundamental Theorem of Calculus, and Quadratic Extensions

This module constructs Stefan Hilger's definite delta integral on an arbitrary time scale `𝕋` via
Lebesgue integration of the càdlàg step extension `TimeScale.stepExt`, establishes its algebraic,
order, Chasles, and single-jump properties together with specializations to `ℝ` and `hℤ`, proves
Parts I and II of the Fundamental Theorem of Calculus on time scales, and develops the quadratic
time-scale monomial `h₂(t, s)` and global `C_rd^{Δ²}` extension from compact subintervals
`[a, b]_𝕋`.

## Main definitions and results

* `PaperLib.Analysis.TimeScale.deltaIntegral`: the definite delta integral `∫_a^b f(τ) Δτ`, together
  with `PaperLib.Analysis.TimeScale.IsRdContinuous.integrableOn_stepExt`, interval congruence,
  subinterval invariance, linearity, orientation reversal, and Chasles additivity
  `PaperLib.Analysis.TimeScale.deltaIntegral_add_adjacent`.
* `PaperLib.Analysis.TimeScale.deltaIntegral_mono_on`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_nonneg`,
  `PaperLib.Analysis.TimeScale.abs_deltaIntegral_le`,
  `PaperLib.Analysis.TimeScale.mul_sub_le_deltaIntegral_of_le`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_le_mul_sub_of_le`,
  `PaperLib.Analysis.TimeScale.abs_deltaIntegral_le_mul_sub`: monotonicity, triangle inequality, and
  integral mean value bounds.
* `PaperLib.Analysis.TimeScale.deltaIntegral_sigma`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_real_of_le`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_step_nat`: single-jump formula `∫_t^{σ(t)} f(τ) Δτ =
  μ(t) f(t)` and canonical specializations to `ℝ` and `hℤ`.
* `PaperLib.Analysis.TimeScale.continuousOn_deltaIntegral_right`,
  `PaperLib.Analysis.TimeScale.hasDeltaDerivAt_deltaIntegral_right`,
  `PaperLib.Analysis.TimeScale.deltaDeriv_deltaIntegral_right`,
  `PaperLib.Analysis.TimeScale.isCrdDelta_deltaIntegral_right`,
  `PaperLib.Analysis.TimeScale.continuousOn_deltaIntegral_left`,
  `PaperLib.Analysis.TimeScale.hasDeltaDerivAt_deltaIntegral_left`,
  `PaperLib.Analysis.TimeScale.deltaDeriv_deltaIntegral_left`,
  `PaperLib.Analysis.TimeScale.isCrdDelta_deltaIntegral_left`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_deltaDeriv`: Fundamental Theorem of Calculus Parts I
  (both endpoints) and II on time scales.
* `PaperLib.Analysis.TimeScale.h2`, `PaperLib.Analysis.TimeScale.h2_nonneg`,
  `PaperLib.Analysis.TimeScale.deltaDeriv_h2`, `PaperLib.Analysis.TimeScale.deltaDeriv2_h2`,
  `PaperLib.Analysis.TimeScale.isCrdDelta2_h2`,
  `PaperLib.Analysis.TimeScale.IsCrdDelta2.exists_global_extension`: the quadratic time-scale
  monomial `h₂(t, s) = ∫_s^t (τ - s) Δτ` and global `C_rd^{Δ²}(𝕋)` extension from compact
  subintervals `[a, b]_𝕋` with `[a, b]_𝕋^{κ²} ≠ ∅`.

## References

* A. Cabada and D. R. Vivero, *Expression of the Lebesgue Δ-integral on time scales as a usual
  Lebesgue integral; application to the calculus of Δ-antiderivatives*, Math. Comput. Modelling
  **43** (2006), 194–207, `doi:10.1016/j.mcm.2005.09.028`.
* G. Sh. Guseinov, *Integration on time scales*, J. Math. Anal. Appl. **285** (2003), 107–127,
  `doi:10.1016/S0022-247X(03)00361-5`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Analysis.TimeScale

/-! ### 1. Definite delta integral, integrability, congruence, and Chasles additivity -/

/-- The definite Hilger delta integral `∫_a^b f(τ) Δτ` along a time scale `T`, defined as the
Lebesgue integral `∫ x in [a, b), T.stepExt f x` when `a ≤ b` and `-∫ x in [b, a), T.stepExt f x`
when `b < a`. -/
@[expose] noncomputable def deltaIntegral (T : TimeScale) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a ≤ b then ∫ x in Set.Ico a b, T.stepExt f x else -∫ x in Set.Ico b a, T.stepExt f x

/-- Explicit unfolding of `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_def (T : TimeScale) (f : ℝ → ℝ) (a b : ℝ) :
    T.deltaIntegral f a b =
      if a ≤ b then ∫ x in Set.Ico a b, T.stepExt f x
      else -∫ x in Set.Ico b a, T.stepExt f x := rfl

/-- When `a ≤ b`, `T.deltaIntegral f a b` equals `∫ x in Set.Ico a b, T.stepExt f x`. -/
theorem deltaIntegral_of_le {T : TimeScale} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    T.deltaIntegral f a b = ∫ x in Set.Ico a b, T.stepExt f x := by
  simp [deltaIntegral_def, hab]

/-- When `b < a`, `T.deltaIntegral f a b` equals `-∫ x in Set.Ico b a, T.stepExt f x`. -/
theorem deltaIntegral_of_gt {T : TimeScale} {f : ℝ → ℝ} {a b : ℝ} (hba : b < a) :
    T.deltaIntegral f a b = -∫ x in Set.Ico b a, T.stepExt f x := by
  simp [deltaIntegral_def, not_le.mpr hba]

@[simp] theorem deltaIntegral_self (T : TimeScale) (f : ℝ → ℝ) (a : ℝ) :
    T.deltaIntegral f a a = 0 := by
  simp [deltaIntegral_def]

/-- Swapping the integration limits negates `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_swap (T : TimeScale) (f : ℝ → ℝ) (a b : ℝ) :
    T.deltaIntegral f b a = -T.deltaIntegral f a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [deltaIntegral_of_gt hab, deltaIntegral_of_le hab.le]
  · simp
  · rw [deltaIntegral_of_le hba.le, deltaIntegral_of_gt hba, neg_neg]

/-- For `a ≤ b` in `T` and any rd-continuous function `f` on `T`, the càdlàg step extension
`T.stepExt f` is Lebesgue integrable on `[a, b)`. -/
theorem IsRdContinuous.integrableOn_stepExt {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    MeasureTheory.IntegrableOn (T.stepExt f) (Set.Ico a b) MeasureTheory.volume := by
  rcases hf.exists_abs_le_icc ha hb hab with ⟨M, -, hM⟩
  exact TimeScale.integrableOn_stepExt ha hb
    (fun t ht hσ ↦ hf.continuousWithinAt_of_sigma_eq (mem_ico_iff.mp ht).1 hσ)
    ⟨M, fun t ht ↦ hM t (T.ico_subset_icc a b ht)⟩

/-- For `a ∈ T` and `a ≤ b`, `T.deltaIntegral f a b` depends only on the values of `f` on the
half-open time-scale interval `T.ico a b`. -/
theorem deltaIntegral_congr_ico {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g (T.ico a b)) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  rw [deltaIntegral_of_le hab, deltaIntegral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ico (stepExt_eqOn_Ico_of_eqOn_ico ha hfg)

/-- For `a, b ∈ T`, `T.deltaIntegral f a b` depends only on the values of `f` on
`T.icc (min a b) (max a b)`. -/
theorem deltaIntegral_congr_icc {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g (T.icc (min a b) (max a b))) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hfg
    exact deltaIntegral_congr_ico ha hab (hfg.mono (T.ico_subset_icc a b))
  · rw [min_eq_right hba, max_eq_left hba] at hfg
    rw [deltaIntegral_swap T f b a, deltaIntegral_swap T g b a,
      deltaIntegral_congr_ico hb hba (hfg.mono (T.ico_subset_icc b a))]

/-- Subinterval invariance: for `s, t ∈ T.icc a b` (`a ≤ b` in `T`), the delta integral along the
compact subinterval time scale `T.subinterval a b ha hb hab` coincides with `T.deltaIntegral`. -/
theorem deltaIntegral_subinterval_eq {T : TimeScale} {a b s t : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hs : s ∈ T.icc a b) (ht : t ∈ T.icc a b)
    (f : ℝ → ℝ) :
    (T.subinterval a b ha hb hab).deltaIntegral f s t = T.deltaIntegral f s t := by
  rcases le_or_gt s t with hst | hts
  · rw [deltaIntegral_of_le hst, deltaIntegral_of_le hst]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦
      stepExt_subinterval_eq ha hb hab f
        ⟨(mem_icc_iff.mp hs).2.1.trans hx.1, hx.2.trans_le (mem_icc_iff.mp ht).2.2⟩
  · rw [deltaIntegral_of_gt hts, deltaIntegral_of_gt hts, neg_inj]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦
      stepExt_subinterval_eq ha hb hab f
        ⟨(mem_icc_iff.mp ht).2.1.trans hx.1, hx.2.trans_le (mem_icc_iff.mp hs).2.2⟩

@[simp] theorem deltaIntegral_zero (T : TimeScale) (a b : ℝ) :
    T.deltaIntegral (fun _ ↦ 0) a b = 0 := by
  by_cases hab : a ≤ b <;> simp [deltaIntegral_def, hab]

/-- The delta integral of a constant function `c` from `a` to `b` equals `c * (b - a)`. -/
theorem deltaIntegral_const (T : TimeScale) (c a b : ℝ) :
    T.deltaIntegral (fun _ ↦ c) a b = c * (b - a) := by
  rcases le_or_gt a b with hab | hba
  · rw [deltaIntegral_of_le hab]
    simp only [stepExt_const, setIntegral_const, Real.volume_real_Ico_of_le hab, smul_eq_mul]
    ring
  · rw [deltaIntegral_of_gt hba]
    simp only [stepExt_const, setIntegral_const, Real.volume_real_Ico_of_le hba.le, smul_eq_mul]
    ring

/-- Left scalar multiplication commutes unconditionally with `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_const_mul (T : TimeScale) (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ c * f t) a b = c * T.deltaIntegral f a b := by
  have hfn : T.stepExt (fun t ↦ c * f t) = fun x ↦ c * T.stepExt f x :=
    funext (T.stepExt_const_mul c f)
  rcases le_or_gt a b with hab | hba
  · rw [deltaIntegral_of_le hab, deltaIntegral_of_le hab, hfn, integral_const_mul]
  · rw [deltaIntegral_of_gt hba, deltaIntegral_of_gt hba, hfn, integral_const_mul, mul_neg]

/-- Right scalar multiplication commutes unconditionally with `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_mul_const (T : TimeScale) (f : ℝ → ℝ) (c : ℝ) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ f t * c) a b = T.deltaIntegral f a b * c := by
  simpa only [mul_comm] using deltaIntegral_const_mul T c f a b

/-- Negation commutes unconditionally with `TimeScale.deltaIntegral`. -/
theorem deltaIntegral_neg (T : TimeScale) (f : ℝ → ℝ) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ -f t) a b = -T.deltaIntegral f a b := by
  simpa only [neg_one_mul] using deltaIntegral_const_mul T (-1) f a b

/-- Additivity of `TimeScale.deltaIntegral` for rd-continuous integrands with endpoints in `T`. -/
theorem deltaIntegral_add {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.deltaIntegral (fun t ↦ f t + g t) a b =
      T.deltaIntegral f a b + T.deltaIntegral g a b := by
  have hfn : T.stepExt (fun t ↦ f t + g t) = fun x ↦ T.stepExt f x + T.stepExt g x :=
    funext (T.stepExt_add f g)
  rcases le_or_gt a b with hab | hba
  · rw [deltaIntegral_of_le hab, deltaIntegral_of_le hab, deltaIntegral_of_le hab, hfn,
      integral_add (hf.integrableOn_stepExt ha hb hab) (hg.integrableOn_stepExt ha hb hab)]
  · rw [deltaIntegral_of_gt hba, deltaIntegral_of_gt hba, deltaIntegral_of_gt hba, hfn,
      integral_add (hf.integrableOn_stepExt hb ha hba.le) (hg.integrableOn_stepExt hb ha hba.le),
      neg_add]

/-- Subtraction rule for `TimeScale.deltaIntegral` for rd-continuous integrands with endpoints in
`T`. -/
theorem deltaIntegral_sub {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.deltaIntegral (fun t ↦ f t - g t) a b =
      T.deltaIntegral f a b - T.deltaIntegral g a b := by
  simpa only [sub_eq_add_neg, deltaIntegral_neg] using deltaIntegral_add ha hb hf hg.neg

private lemma deltaIntegral_add_adjacent_of_le {T : TimeScale} {u v w : ℝ}
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T) (huv : u ≤ v) (hvw : v ≤ w)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.deltaIntegral f u v + T.deltaIntegral f v w = T.deltaIntegral f u w := by
  rw [deltaIntegral_of_le huv, deltaIntegral_of_le hvw, deltaIntegral_of_le (huv.trans hvw),
    ← setIntegral_union (Ico_disjoint_Ico_same) measurableSet_Ico
      (hf.integrableOn_stepExt hu hv huv) (hf.integrableOn_stepExt hv hw hvw),
    Ico_union_Ico_eq_Ico huv hvw]

/-- Chasles interval additivity: for any `a, b, c ∈ T` (in arbitrary order) and any rd-continuous
`f` on `T`, `∫_a^b f Δτ + ∫_b^c f Δτ = ∫_a^c f Δτ`. -/
theorem deltaIntegral_add_adjacent {T : TimeScale} {a b c : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.deltaIntegral f a b + T.deltaIntegral f b c = T.deltaIntegral f a c := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact deltaIntegral_add_adjacent_of_le ha hb hc hab hbc hf
  · exact deltaIntegral_add_adjacent_of_le ha hb hc hab hbc hf
  · linarith [deltaIntegral_add_adjacent_of_le ha hc hb hac hcb hf, deltaIntegral_swap T f c b]
  · linarith [deltaIntegral_add_adjacent_of_le hc ha hb hca hab hf, deltaIntegral_swap T f c a,
      deltaIntegral_swap T f c b]
  · linarith [deltaIntegral_add_adjacent_of_le hb ha hc hba hac hf, deltaIntegral_swap T f b a]
  · linarith [deltaIntegral_add_adjacent_of_le hb hc ha hbc hca hf, deltaIntegral_swap T f b a,
      deltaIntegral_swap T f c a]
  · linarith [deltaIntegral_add_adjacent_of_le hc hb ha hcb hba hf, deltaIntegral_swap T f b a,
      deltaIntegral_swap T f c b, deltaIntegral_swap T f c a]
  · linarith [deltaIntegral_add_adjacent_of_le hc hb ha hcb hba hf, deltaIntegral_swap T f b a,
      deltaIntegral_swap T f c b, deltaIntegral_swap T f c a]

/-! ### 2. Monotonicity, triangle inequality, single-jump formula, and specializations -/

/-- Monotonicity of `TimeScale.deltaIntegral`: if `a ≤ b` in `T`, `f, g ∈ C_rd(𝕋)`, and `f ≤ g`
on `T.ico a b`, then `T.deltaIntegral f a b ≤ T.deltaIntegral g a b`. -/
theorem deltaIntegral_mono_on {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    (hle : ∀ t ∈ T.ico a b, f t ≤ g t) :
    T.deltaIntegral f a b ≤ T.deltaIntegral g a b := by
  rw [deltaIntegral_of_le hab, deltaIntegral_of_le hab]
  exact setIntegral_mono_on (hf.integrableOn_stepExt ha hb hab)
    (hg.integrableOn_stepExt ha hb hab) measurableSet_Ico fun _ hx ↦
    stepExt_le_of_le_on_ico ha hle hx

/-- Nonnegativity of `TimeScale.deltaIntegral`: if `a ≤ b` in `T`, `f ∈ C_rd(𝕋)`, and `0 ≤ f` on
`T.ico a b`, then `0 ≤ T.deltaIntegral f a b`. -/
theorem deltaIntegral_nonneg {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) (h0 : ∀ t ∈ T.ico a b, 0 ≤ f t) :
    0 ≤ T.deltaIntegral f a b := by
  simpa only [deltaIntegral_zero] using
    deltaIntegral_mono_on ha hb hab (isRdContinuous_const T 0) hf h0

/-- Triangle inequality for `TimeScale.deltaIntegral`: for `a ≤ b` in `T` and `f ∈ C_rd(𝕋)`,
`|∫_a^b f Δτ| ≤ ∫_a^b |f| Δτ`. -/
theorem abs_deltaIntegral_le {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    |T.deltaIntegral f a b| ≤ T.deltaIntegral (fun t ↦ |f t|) a b := by
  refine abs_le.mpr ⟨?_, deltaIntegral_mono_on ha hb hab hf hf.abs fun t _ ↦ le_abs_self (f t)⟩
  rw [← deltaIntegral_neg]
  exact deltaIntegral_mono_on ha hb hab hf.abs.neg hf fun t _ ↦ neg_abs_le (f t)

/-- Lower integral mean value bound: if `a ≤ b` in `T`, `f ∈ C_rd(𝕋)`, and `m ≤ f t` for all
`t ∈ T.ico a b`, then `m * (b - a) ≤ T.deltaIntegral f a b`. -/
theorem mul_sub_le_deltaIntegral_of_le {T : TimeScale} {a b m : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    (hge : ∀ t ∈ T.ico a b, m ≤ f t) :
    m * (b - a) ≤ T.deltaIntegral f a b := by
  simpa only [deltaIntegral_const] using
    deltaIntegral_mono_on ha hb hab (isRdContinuous_const T m) hf hge

/-- Upper integral mean value bound: if `a ≤ b` in `T`, `f ∈ C_rd(𝕋)`, and `f t ≤ M` for all
`t ∈ T.ico a b`, then `T.deltaIntegral f a b ≤ M * (b - a)`. -/
theorem deltaIntegral_le_mul_sub_of_le {T : TimeScale} {a b M : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    (hle : ∀ t ∈ T.ico a b, f t ≤ M) :
    T.deltaIntegral f a b ≤ M * (b - a) := by
  simpa only [deltaIntegral_const] using
    deltaIntegral_mono_on ha hb hab hf (isRdContinuous_const T M) hle

/-- Absolute integral mean value bound: if `a ≤ b` in `T`, `f ∈ C_rd(𝕋)`, and `|f t| ≤ M` for all
`t ∈ T.ico a b`, then `|T.deltaIntegral f a b| ≤ M * (b - a)`. -/
theorem abs_deltaIntegral_le_mul_sub {T : TimeScale} {a b M : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    (hle : ∀ t ∈ T.ico a b, |f t| ≤ M) :
    |T.deltaIntegral f a b| ≤ M * (b - a) :=
  (abs_deltaIntegral_le ha hb hab hf).trans (deltaIntegral_le_mul_sub_of_le ha hb hab hf.abs hle)

/-- Single-jump delta integral formula: for any `t ∈ T` and any `f : ℝ → ℝ`,
`∫_t^{σ(t)} f(τ) Δτ = μ(t) * f(t)`. -/
theorem deltaIntegral_sigma {T : TimeScale} {t : ℝ} (ht : t ∈ T) (f : ℝ → ℝ) :
    T.deltaIntegral f t (T.sigma t) = T.mu t * f t := by
  have hle : t ≤ T.sigma t := T.le_sigma t
  rw [deltaIntegral_of_le hle,
    setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ stepExt_eq_of_mem_Ico_sigma ht hx,
    setIntegral_const, Real.volume_real_Ico_of_le hle, smul_eq_mul, mu_def]

/-- On `TimeScale.real`, for `a ≤ b`, `real.deltaIntegral f a b` coincides with the Lebesgue
integral `∫ x in Set.Ico a b, f x`. -/
theorem deltaIntegral_real_of_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    real.deltaIntegral f a b = ∫ x in Set.Ico a b, f x := by
  rw [deltaIntegral_of_le hab, stepExt_real]

/-- On the uniform grid `step h hh` (`h > 0`), the delta integral from `m * h` to `(m + n) * h`
(`m : ℤ`, `n : ℕ`) equals the forward sum `∑ k ∈ Finset.range n, h * f ((m + k) * h)`. -/
theorem deltaIntegral_step_nat {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (m : ℤ) (n : ℕ) :
    (step h hh).deltaIntegral f ((m : ℝ) * h) (((m + n : ℤ) : ℝ) * h) =
      ∑ k ∈ Finset.range n, h * f (((m + k : ℤ) : ℝ) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := step h hh
    have ha : (m : ℝ) * h ∈ S := mul_mem_step h hh m
    have hb : ((m + n : ℤ) : ℝ) * h ∈ S := mul_mem_step h hh (m + n)
    have hsig : S.sigma (((m + n : ℤ) : ℝ) * h) = ((m + (n + 1 : ℕ) : ℤ) : ℝ) * h := by
      rw [sigma_step_mul h hh (m + n)]; push_cast; ring
    rw [← hsig, ← deltaIntegral_add_adjacent ha hb (S.sigma_mem hb) (isRdContinuous_step hh f),
      ih, deltaIntegral_sigma hb f, mu_step_mul h hh (m + n), Finset.sum_range_succ]

/-! ### 3. Fundamental Theorem of Calculus (Parts I and II) -/

/-- FTC Part I (continuity, upper endpoint): for `a ∈ T` and `f ∈ C_rd(𝕋)`, the indefinite delta
integral `t ↦ T.deltaIntegral f a t` is continuous on `T`. -/
theorem continuousOn_deltaIntegral_right {T : TimeScale} {a : ℝ} (ha : a ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    ContinuousOn (fun t ↦ T.deltaIntegral f a t) (T : Set ℝ) := by
  intro t₀ ht₀
  let K := T.icc (t₀ - 1) (t₀ + 1)
  have ht₀K : t₀ ∈ K := mem_icc_iff.mpr ⟨ht₀, by linarith, by linarith⟩
  have hKne : K.Nonempty := ⟨t₀, ht₀K⟩
  have hKcl : IsClosed K := T.isClosed_icc (t₀ - 1) (t₀ + 1)
  have hKbdd_lo : BddBelow K := ⟨t₀ - 1, fun _ hs ↦ (mem_icc_iff.mp hs).2.1⟩
  have hKbdd_hi : BddAbove K := ⟨t₀ + 1, fun _ hs ↦ (mem_icc_iff.mp hs).2.2⟩
  let u := sInf K
  let v := sSup K
  have huK : u ∈ K := hKcl.closure_eq ▸ csInf_mem_closure hKne hKbdd_lo
  have hvK : v ∈ K := hKcl.closure_eq ▸ csSup_mem_closure hKne hKbdd_hi
  have huT : u ∈ T := (mem_icc_iff.mp huK).1
  have hvT : v ∈ T := (mem_icc_iff.mp hvK).1
  have huv : u ≤ v := (csInf_le hKbdd_lo ht₀K).trans (le_csSup hKbdd_hi ht₀K)
  rcases hf.exists_abs_le_icc huT hvT huv with ⟨M, hM0, hM⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun s hsT hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hd1 : |s - t₀| < 1 := hd.trans_le (min_le_left _ _)
  have hsK : s ∈ K := mem_icc_iff.mpr ⟨hsT, by linarith [(abs_lt.mp hd1).1],
    by linarith [(abs_lt.mp hd1).2]⟩
  have hus : u ≤ s := csInf_le hKbdd_lo hsK
  have hsv : s ≤ v := le_csSup hKbdd_hi hsK
  have hut₀ : u ≤ t₀ := csInf_le hKbdd_lo ht₀K
  have ht₀v : t₀ ≤ v := le_csSup hKbdd_hi ht₀K
  have hdiff : T.deltaIntegral f a s - T.deltaIntegral f a t₀ = T.deltaIntegral f t₀ s := by
    linarith [deltaIntegral_add_adjacent ha ht₀ hsT hf]
  have hle_int : |T.deltaIntegral f t₀ s| ≤ M * |s - t₀| := by
    rcases le_total t₀ s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact abs_deltaIntegral_le_mul_sub ht₀ hsT hts hf fun τ hτ ↦
        hM τ (mem_icc_iff.mpr ⟨(mem_ico_iff.mp hτ).1,
          hut₀.trans (mem_ico_iff.mp hτ).2.1, (mem_ico_iff.mp hτ).2.2.le.trans hsv⟩)
    · rw [deltaIntegral_swap, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact abs_deltaIntegral_le_mul_sub hsT ht₀ hst hf fun τ hτ ↦
        hM τ (mem_icc_iff.mpr ⟨(mem_ico_iff.mp hτ).1,
          hus.trans (mem_ico_iff.mp hτ).2.1, (mem_ico_iff.mp hτ).2.2.le.trans ht₀v⟩)
  have hd2 := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp (hd.trans_le (min_le_right _ _))
  have hM1 : M * |s - t₀| ≤ (M + 1) * |s - t₀| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith [hdiff ▸ hle_int]

/-- FTC Part I (differentiability, upper endpoint): for `a ∈ T`, `f ∈ C_rd(𝕋)`, and `t ∈ T.kappa`,
the antiderivative `s ↦ T.deltaIntegral f a s` has delta derivative `f t` at `t`. -/
theorem hasDeltaDerivAt_deltaIntegral_right {T : TimeScale} {a : ℝ} (ha : a ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral f a s) (f t) t := by
  let F := fun s ↦ T.deltaIntegral f a s
  have htT : t ∈ T := T.kappa_subset ht
  rcases lt_or_eq_of_le (T.le_sigma t) with hrs | heq
  · have hc : ContinuousWithinAt F (T : Set ℝ) t := continuousOn_deltaIntegral_right ha hf t htT
    have hd := hasDeltaDerivAt_of_isRightScattered hrs hc
    have hnum : F (T.sigma t) - F t = T.mu t * f t := by
      linarith [deltaIntegral_add_adjacent ha htT (T.sigma_mem htT) hf, deltaIntegral_sigma htT f]
    rwa [hnum, mul_div_cancel_left₀ (f t) (mu_pos_iff.mpr hrs).ne'] at hd
  · have hsig : T.sigma t = t := heq.symm
    rw [hasDeltaDerivAt_def]
    intro ε hε
    rcases Metric.continuousWithinAt_iff.mp (hf.continuousWithinAt_of_sigma_eq htT hsig) ε hε with
      ⟨δ, hδ, hbδ⟩
    refine ⟨δ, hδ, fun s hsT hd ↦ ?_⟩
    rw [hsig]
    have hrem : (F t - F s) - f t * (t - s) = T.deltaIntegral (fun τ ↦ f τ - f t) s t := by
      have h1 : F t - F s = T.deltaIntegral f s t := by
        linarith [deltaIntegral_add_adjacent ha hsT htT hf]
      rw [h1, ← deltaIntegral_const T (f t) s t,
        ← deltaIntegral_sub hsT htT hf (isRdContinuous_const T (f t))]
    rw [hrem]
    have hg : T.IsRdContinuous (fun τ ↦ f τ - f t) := hf.sub (isRdContinuous_const T (f t))
    rcases le_or_gt s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      refine abs_deltaIntegral_le_mul_sub hsT htT hst hg fun τ hτ ↦ ?_
      obtain ⟨hτT, hsτ, hτt⟩ := mem_ico_iff.mp hτ
      have hdτ : dist τ t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(abs_lt.mp hd).1], by linarith⟩
      exact (Real.dist_eq (f τ) (f t) ▸ hbδ hτT hdτ).le
    · rw [deltaIntegral_swap, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts.le)]
      refine abs_deltaIntegral_le_mul_sub htT hsT hts.le hg fun τ hτ ↦ ?_
      obtain ⟨hτT, htτ, hτs⟩ := mem_ico_iff.mp hτ
      have hdτ : dist τ t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [(abs_lt.mp hd).2]⟩
      exact (Real.dist_eq (f τ) (f t) ▸ hbδ hτT hdτ).le

/-- FTC Part I (`deltaDeriv` evaluation, upper endpoint): for `a ∈ T`, `f ∈ C_rd(𝕋)`, and
`t ∈ T.kappa`, `T.deltaDeriv (fun s ↦ T.deltaIntegral f a s) t = f t`. -/
theorem deltaDeriv_deltaIntegral_right {T : TimeScale} {a : ℝ} (ha : a ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun s ↦ T.deltaIntegral f a s) t = f t :=
  (hasDeltaDerivAt_deltaIntegral_right ha hf ht).deltaDeriv_eq ht

/-- FTC Part I (`C_rd^Δ` regularity, upper endpoint): for `a ∈ T` and `f ∈ C_rd(𝕋)`, the
antiderivative `s ↦ T.deltaIntegral f a s` belongs to `C_rd^Δ(𝕋)`. -/
theorem isCrdDelta_deltaIntegral_right {T : TimeScale} {a : ℝ} (ha : a ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.IsCrdDelta (fun s ↦ T.deltaIntegral f a s) := by
  have heq : Set.EqOn (T.deltaDeriv (fun s ↦ T.deltaIntegral f a s)) f T.kappa :=
    fun _ hs ↦ deltaDeriv_deltaIntegral_right ha hf hs
  refine isCrdDelta_iff.mpr
    ⟨fun _ ht ↦ (hasDeltaDerivAt_deltaIntegral_right ha hf ht).deltaDifferentiableAt,
     fun t ht hσ ↦
       ((hf.continuousWithinAt_of_sigma_eq (T.kappa_subset ht) hσ).mono T.kappa_subset).congr
         heq (heq ht),
     fun t _ hld ↦ ?_⟩
  rcases hf.exists_tendsto_left hld with ⟨L, hL⟩
  exact ⟨L, (hL.mono_left (nhdsWithin_mono t (inter_subset_inter_left _ T.kappa_subset))).congr'
    (eventually_nhdsWithin_of_forall fun _ hs ↦ (heq hs.1).symm)⟩

/-- FTC Part I (continuity, lower endpoint): for `b ∈ T` and `f ∈ C_rd(𝕋)`,
`t ↦ T.deltaIntegral f t b` is continuous on `T`. -/
theorem continuousOn_deltaIntegral_left {T : TimeScale} {b : ℝ} (hb : b ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    ContinuousOn (fun t ↦ T.deltaIntegral f t b) (T : Set ℝ) := by
  have hfn : (fun t ↦ T.deltaIntegral f t b) = fun t ↦ -T.deltaIntegral f b t :=
    funext fun t ↦ deltaIntegral_swap T f b t
  exact hfn ▸ (continuousOn_deltaIntegral_right hb hf).neg

/-- FTC Part I (differentiability, lower endpoint): for `b ∈ T`, `f ∈ C_rd(𝕋)`, and `t ∈ T.kappa`,
`s ↦ T.deltaIntegral f s b` has delta derivative `-f t` at `t`. -/
theorem hasDeltaDerivAt_deltaIntegral_left {T : TimeScale} {b : ℝ} (hb : b ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral f s b) (-f t) t := by
  have hfn : (fun s ↦ T.deltaIntegral f s b) = fun s ↦ -T.deltaIntegral f b s :=
    funext fun s ↦ deltaIntegral_swap T f b s
  exact hfn ▸ (hasDeltaDerivAt_deltaIntegral_right hb hf ht).neg

/-- FTC Part I (`deltaDeriv` evaluation, lower endpoint): for `b ∈ T`, `f ∈ C_rd(𝕋)`, and
`t ∈ T.kappa`, `T.deltaDeriv (fun s ↦ T.deltaIntegral f s b) t = -f t`. -/
theorem deltaDeriv_deltaIntegral_left {T : TimeScale} {b : ℝ} (hb : b ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun s ↦ T.deltaIntegral f s b) t = -f t :=
  (hasDeltaDerivAt_deltaIntegral_left hb hf ht).deltaDeriv_eq ht

/-- FTC Part I (`C_rd^Δ` regularity, lower endpoint): for `b ∈ T` and `f ∈ C_rd(𝕋)`,
`s ↦ T.deltaIntegral f s b` belongs to `C_rd^Δ(𝕋)`. -/
theorem isCrdDelta_deltaIntegral_left {T : TimeScale} {b : ℝ} (hb : b ∈ T)
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.IsCrdDelta (fun s ↦ T.deltaIntegral f s b) := by
  have hfn : (fun s ↦ T.deltaIntegral f s b) = fun s ↦ -T.deltaIntegral f b s :=
    funext fun s ↦ deltaIntegral_swap T f b s
  exact hfn ▸ (isCrdDelta_deltaIntegral_right hb hf).neg

private lemma deltaIntegral_deltaDeriv_of_le {T : TimeScale} {F : ℝ → ℝ} (hF : T.IsCrdDelta F)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    T.deltaIntegral (T.deltaDeriv F) a b = F b - F a := by
  rcases hF.exists_isRdContinuous_eqOn_ico ha hb hab with ⟨g, hg, heq⟩
  let G : ℝ → ℝ := fun s ↦ T.deltaIntegral g a s + F a
  have hκ_ico : ∀ t ∈ T.ico a b, t ∈ T.kappa :=
    fun _ ht ↦ mem_kappa_of_lt (mem_ico_iff.mp ht).1 hb (mem_ico_iff.mp ht).2.2
  have hFG : Set.EqOn F G (T.icc a b) :=
    eqOn_icc_of_deltaDeriv_eq ha hb hab
      (hF.continuousOn.mono (T.icc_subset a b))
      (((continuousOn_deltaIntegral_right ha hg).add continuousOn_const).mono (T.icc_subset a b))
      (fun t ht ↦ hF.deltaDifferentiableAt (hκ_ico t ht))
      (fun t ht ↦ ((hasDeltaDerivAt_deltaIntegral_right ha hg
        (hκ_ico t ht)).deltaDifferentiableAt).add (deltaDifferentiableAt_const T (F a) t))
      (fun t ht ↦ by
        have hd1 := (hasDeltaDerivAt_deltaIntegral_right ha hg (hκ_ico t ht)).deltaDifferentiableAt
        rw [deltaDeriv_add (hκ_ico t ht) hd1 (deltaDifferentiableAt_const T (F a) t),
          deltaDeriv_deltaIntegral_right ha hg (hκ_ico t ht), deltaDeriv_const, add_zero, heq ht])
      (by simp [G])
  have hb_eq := hFG (mem_icc_iff.mpr ⟨hb, hab, le_rfl⟩)
  rw [deltaIntegral_congr_ico ha hab heq.symm]
  linarith

/-- FTC Part II (Newton-Leibniz formula on time scales): for any `F ∈ C_rd^Δ(𝕋)` and any
`a, b ∈ T`, `∫_a^b F^Δ(τ) Δτ = F b - F a`. -/
theorem deltaIntegral_deltaDeriv {T : TimeScale} {F : ℝ → ℝ} (hF : T.IsCrdDelta F)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (T.deltaDeriv F) a b = F b - F a := by
  rcases le_total a b with hab | hba
  · exact deltaIntegral_deltaDeriv_of_le hF ha hb hab
  · rw [deltaIntegral_swap, deltaIntegral_deltaDeriv_of_le hF hb ha hba]; ring

/-! ### 4. Quadratic time-scale monomial `h₂` and global `C_rd^{Δ²}` extension -/

/-- The quadratic time-scale monomial `h₂(t, s) = ∫_s^t (τ - s) Δτ`. -/
@[expose] noncomputable def h2 (T : TimeScale) (t s : ℝ) : ℝ :=
  T.deltaIntegral (fun τ ↦ τ - s) s t

/-- Explicit unfolding of `TimeScale.h2`. -/
theorem h2_def (T : TimeScale) (t s : ℝ) :
    T.h2 t s = T.deltaIntegral (fun τ ↦ τ - s) s t := rfl

@[simp] theorem h2_self (T : TimeScale) (s : ℝ) : T.h2 s s = 0 := by
  simp [h2_def]

/-- For all `s, t ∈ T`, the quadratic monomial `T.h2 t s` is nonnegative. -/
theorem h2_nonneg {T : TimeScale} {t s : ℝ} (hs : s ∈ T) (ht : t ∈ T) : 0 ≤ T.h2 t s := by
  have hf : T.IsRdContinuous (fun τ ↦ τ - s) :=
    (isRdContinuous_id T).sub (isRdContinuous_const T s)
  rw [h2_def]
  rcases le_total s t with hst | hts
  · exact deltaIntegral_nonneg hs ht hst hf fun τ hτ ↦ sub_nonneg.mpr (mem_ico_iff.mp hτ).2.1
  · rw [deltaIntegral_swap, ← deltaIntegral_neg]
    exact deltaIntegral_nonneg ht hs hts hf.neg fun τ hτ ↦ by
      linarith [(mem_ico_iff.mp hτ).2.2]

/-- For `s ∈ T` and `t ∈ T.kappa`, `τ ↦ T.h2 τ s` has delta derivative `t - s` at `t`. -/
theorem hasDeltaDerivAt_h2 {T : TimeScale} {s : ℝ} (hs : s ∈ T) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun τ ↦ T.h2 τ s) (t - s) t :=
  hasDeltaDerivAt_deltaIntegral_right hs
    ((isRdContinuous_id T).sub (isRdContinuous_const T s)) ht

/-- For `s ∈ T` and `t ∈ T.kappa`, `T.deltaDeriv (fun τ ↦ T.h2 τ s) t = t - s`. -/
theorem deltaDeriv_h2 {T : TimeScale} {s : ℝ} (hs : s ∈ T) {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun τ ↦ T.h2 τ s) t = t - s :=
  (hasDeltaDerivAt_h2 hs ht).deltaDeriv_eq ht

/-- For `s ∈ T` and `t ∈ T.kappa2`, `T.deltaDeriv2 (fun τ ↦ T.h2 τ s) t = 1`. -/
theorem deltaDeriv2_h2 {T : TimeScale} {s : ℝ} (hs : s ∈ T) {t : ℝ} (ht : t ∈ T.kappa2) :
    T.deltaDeriv2 (fun τ ↦ T.h2 τ s) t = 1 := by
  have hne : T.kappa.Nonempty := ⟨t, T.kappa2_subset_kappa ht⟩
  let K := T.kappaTimeScale hne
  have htK : t ∈ K.kappa := by rwa [kappa_kappaTimeScale]
  rw [deltaDeriv2_eq_of_nonempty hne,
    deltaDeriv_congr_of_eqOn (f₂ := fun τ ↦ τ - s) fun _ hτ ↦ deltaDeriv_h2 hs hτ]
  simpa using ((hasDeltaDerivAt_id K t).sub (hasDeltaDerivAt_const K s t)).deltaDeriv_eq htK

/-- For every `s ∈ T`, `τ ↦ T.h2 τ s` belongs to `C_rd^{Δ²}(𝕋)`. -/
theorem isCrdDelta2_h2 {T : TimeScale} {s : ℝ} (hs : s ∈ T) :
    T.IsCrdDelta2 (fun τ ↦ T.h2 τ s) :=
  isCrdDelta2_iff.mpr
    ⟨isCrdDelta_deltaIntegral_right hs ((isRdContinuous_id T).sub (isRdContinuous_const T s)),
     fun h ↦ ((isCrdDelta_id (T.kappaTimeScale h)).sub
       (isCrdDelta_const (T.kappaTimeScale h) s)).congr fun _ hτ ↦ (deltaDeriv_h2 hs hτ).symm⟩

/-! #### Helpers for global `C_rd^{Δ²}` extension -/

private lemma deltaIntegral_kappaTimeScale_eq {T : TimeScale} (h : T.kappa.Nonempty)
    {u v : ℝ} (hu : u ∈ T.kappa) (hv : v ∈ T.kappa) (f : ℝ → ℝ) :
    (T.kappaTimeScale h).deltaIntegral f u v = T.deltaIntegral f u v := by
  let K := T.kappaTimeScale h
  have hle_case : ∀ {p q : ℝ}, p ∈ T.kappa → q ∈ T.kappa → p ≤ q →
      ∫ x in Set.Ico p q, K.stepExt f x = ∫ x in Set.Ico p q, T.stepExt f x := by
    intro p q hp hq hpq
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [stepExt_def, stepExt_def]
    congr 1
    have hpK : p ∈ K := mem_kappaTimeScale_iff.mpr hp
    have hqK : q ∈ K := mem_kappaTimeScale_iff.mpr hq
    have hTx_lt : T.floorProj x < q :=
      (T.floorProj_le_of_le (T.kappa_subset hp) hx.1).trans_lt hx.2
    have hTx_K : T.floorProj x ∈ K := mem_kappaTimeScale_iff.mpr
      (T.mem_kappa_of_le (T.floorProj_mem x) hq hTx_lt.le)
    exact le_antisymm
      (T.le_floorProj_of_mem (T.kappa_subset (K.floorProj_mem x)) (K.floorProj_le_of_le hpK hx.1))
      (K.le_floorProj_of_mem hTx_K (T.floorProj_le_of_le (T.kappa_subset hp) hx.1))
  rcases le_or_gt u v with huv | hvu
  · rw [deltaIntegral_of_le huv, deltaIntegral_of_le huv]
    exact hle_case hu hv huv
  · rw [deltaIntegral_of_gt hvu, deltaIntegral_of_gt hvu, neg_inj]
    exact hle_case hv hu hvu.le

private lemma exists_isRdContinuous_kappaTimeScale {T : TimeScale} (h : T.kappa.Nonempty)
    {w : ℝ → ℝ} (hw : T.IsRdContinuous w) :
    ∃ w' : ℝ → ℝ, (T.kappaTimeScale h).IsRdContinuous w' ∧
      ∀ u ∈ T.kappa, ∀ v ∈ T.kappa, u ≤ v → Set.EqOn w' w ((T.kappaTimeScale h).ico u v) := by
  let K := T.kappaTimeScale h
  have hld_imp : ∀ t ∈ K, K.IsLeftDense t → T.IsLeftDense t := fun t ht hldK ↦ by
    rcases isLeftDense_iff_forall_pos.mp hldK with ⟨_, hp⟩
    refine isLeftDense_iff_forall_pos.mpr ⟨T.kappa_subset ht, fun δ hδ ↦ ?_⟩
    rcases hp δ hδ with ⟨s, hsK, hds, hst⟩
    exact ⟨s, T.kappa_subset hsK, hds, hst⟩
  have hlimK : ∀ t ∈ K, K.IsLeftDense t →
      ∃ L : ℝ, Tendsto w (nhdsWithin t ((K : Set ℝ) ∩ Set.Iio t)) (nhds L) := by
    intro t ht hldK
    rcases hw.exists_tendsto_left (hld_imp t ht hldK) with ⟨L, hL⟩
    exact ⟨L, hL.mono_left (nhdsWithin_mono t (inter_subset_inter_left _ T.kappa_subset))⟩
  have hc_lt : ∀ t ∈ K, (∃ s ∈ K, t < s) → K.sigma t = t →
      ContinuousWithinAt w (K : Set ℝ) t := by
    rintro t ht ⟨s, hsK, hts⟩ hσK
    have hσ_mem : T.sigma t ∈ T.kappa := T.sigma_mem_kappa_of_lt (T.kappa_subset ht) hsK hts
    rw [sigma_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) hσ_mem] at hσK
    exact (hw.continuousWithinAt_of_sigma_eq (T.kappa_subset ht) hσK).mono T.kappa_subset
  by_cases hbad : ∃ r ∈ K, (∀ s ∈ K, s ≤ r) ∧ K.IsLeftDense r
  · rcases hbad with ⟨r, hrK, hmax, hldr⟩
    rcases hlimK r hrK hldr with ⟨L, hL⟩
    refine ⟨Function.update w r L, isRdContinuous_iff.mpr ⟨fun t ht hσK ↦ ?_, fun t ht hldK ↦ ?_⟩,
      fun u _ v hv _ s hs ↦ Function.update_of_ne ((mem_ico_iff.mp hs).2.2.trans_le (hmax v hv)).ne
        L w⟩
    · rcases lt_or_eq_of_le (hmax t ht) with htr | rfl
      · have hev : Function.update w r L =ᶠ[nhdsWithin t (K : Set ℝ)] w :=
          Eventually.mono (nhdsWithin_le_nhds (isOpen_ne.mem_nhds htr.ne))
            fun s hs ↦ Function.update_of_ne hs L w
        exact (hc_lt t ht ⟨r, hrK, htr⟩ hσK).congr_of_eventuallyEq hev
          (Function.update_of_ne htr.ne L w)
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ, hδ, hbδ⟩
        refine ⟨δ, hδ, fun s hsK hd ↦ ?_⟩
        rcases lt_or_eq_of_le (hmax s hsK) with hsr | rfl
        · simpa [Function.update_of_ne hsr.ne] using hbδ ⟨hsK, hsr⟩ hd
        · simp [hε]
    · rcases hlimK t ht hldK with ⟨Lt, hLt⟩
      exact ⟨Lt, hLt.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
        (Function.update_of_ne (hs.2.trans_le (hmax t ht)).ne L w).symm)⟩
  · refine ⟨w, isRdContinuous_iff.mpr ⟨fun t ht hσK ↦ ?_, hlimK⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
    by_cases hhi : ∃ s ∈ K, t < s
    · exact hc_lt t ht hhi hσK
    · have hmax : ∀ s ∈ K, s ≤ t := fun s hs ↦ not_lt.mp fun hts ↦ hhi ⟨s, hs, hts⟩
      have hnld : ¬ K.IsLeftDense t := fun hld ↦ hbad ⟨t, ht, hmax, hld⟩
      by_cases hlow : ((K : Set ℝ) ∩ Set.Iio t).Nonempty
      · have hrho : K.rho t < t := lt_of_le_of_ne (K.rho_le t) fun heq ↦
          hnld (isLeftDense_iff.mpr ⟨ht, hlow, heq⟩)
        refine Metric.continuousWithinAt_iff.mpr fun _ hε ↦
          ⟨t - K.rho t, sub_pos.mpr hrho, fun s hsK hd ↦ ?_⟩
        obtain rfl : s = t := le_antisymm (hmax s hsK) (not_lt.mp fun hst ↦ by
          linarith [K.le_rho_of_lt hsK hst, (abs_lt.mp (Real.dist_eq s t ▸ hd)).1])
        simpa using hε
      · refine Metric.continuousWithinAt_iff.mpr fun _ hε ↦ ⟨1, zero_lt_one, fun s hsK _ ↦ ?_⟩
        obtain rfl : s = t := le_antisymm (hmax s hsK) (not_lt.mp fun hst ↦ hlow ⟨s, hsK, hst⟩)
        simpa using hε

private lemma isCrdDelta2_add_deltaIntegral {T : TimeScale} {a : ℝ} (ha : a ∈ T)
    {w : ℝ → ℝ} (hw : T.IsRdContinuous w) (c₀ c₁ : ℝ) :
    T.IsCrdDelta2 (fun t ↦ c₀ + T.deltaIntegral (fun s ↦ c₁ + T.deltaIntegral w a s) a t) := by
  let V : ℝ → ℝ := fun s ↦ c₁ + T.deltaIntegral w a s
  let U : ℝ → ℝ := fun t ↦ c₀ + T.deltaIntegral V a t
  have hV : T.IsCrdDelta V := (isCrdDelta_const T c₁).add (isCrdDelta_deltaIntegral_right ha hw)
  have hU : T.IsCrdDelta U :=
    (isCrdDelta_const T c₀).add (isCrdDelta_deltaIntegral_right ha hV.isRdContinuous)
  refine isCrdDelta2_iff.mpr ⟨hU, fun h ↦ ?_⟩
  let K := T.kappaTimeScale h
  rcases h with ⟨a₀, ha₀⟩
  rcases exists_isRdContinuous_kappaTimeScale ⟨a₀, ha₀⟩ hw with ⟨w', hw', heq_w⟩
  have ha₀K : a₀ ∈ K := mem_kappaTimeScale_iff.mpr ha₀
  let VK : ℝ → ℝ := fun s ↦ (c₁ + T.deltaIntegral w a a₀) + K.deltaIntegral w' a₀ s
  have hVK : K.IsCrdDelta VK :=
    (isCrdDelta_const K _).add (isCrdDelta_deltaIntegral_right ha₀K hw')
  refine hVK.congr fun s hsK ↦ ?_
  have hsκ : s ∈ T.kappa := mem_kappaTimeScale_iff.mp hsK
  have hU' : T.deltaDeriv U s = V s := by
    have hd := (hasDeltaDerivAt_const T c₀ s).add
      (hasDeltaDerivAt_deltaIntegral_right ha hV.isRdContinuous hsκ)
    simpa [U] using hd.deltaDeriv_eq hsκ
  have hKw : K.deltaIntegral w' a₀ s = K.deltaIntegral w a₀ s := by
    rcases le_total a₀ s with has | hsa
    · exact deltaIntegral_congr_ico ha₀K has (heq_w a₀ ha₀ s hsκ has)
    · rw [deltaIntegral_swap K w' s a₀, deltaIntegral_swap K w s a₀,
        deltaIntegral_congr_ico hsK hsa (heq_w s hsκ a₀ ha₀ hsa)]
  rw [hU', show VK s = (c₁ + T.deltaIntegral w a a₀) + K.deltaIntegral w' a₀ s from rfl, hKw,
    deltaIntegral_kappaTimeScale_eq ⟨a₀, ha₀⟩ ha₀ hsκ w]
  dsimp [V]
  linarith [deltaIntegral_add_adjacent ha (T.kappa_subset ha₀) (T.kappa_subset hsκ) hw]

private lemma sSup_kappa_subinterval {T : TimeScale} {a d : ℝ} (ha : a ∈ T) (hd : d ∈ T)
    (had : a ≤ d) (hne : (T.subinterval a d ha hd had).kappa.Nonempty) :
    let c := sSup (T.subinterval a d ha hd had).kappa
    c ∈ (T.subinterval a d ha hd had).kappa ∧ c ∈ T ∧ a ≤ c ∧ c ≤ d ∧
      (T.subinterval a d ha hd had).kappa = T.icc a c ∧
      (c < d → T.sigma c = d ∧ (T.subinterval a d ha hd had).sigma c = d) := by
  let D := T.subinterval a d ha hd had
  set c := sSup D.kappa
  have hbdd : BddAbove D.kappa :=
    ⟨d, fun _ ht ↦ (mem_subinterval_iff.mp (D.kappa_subset ht)).2.2⟩
  have hc_k : c ∈ D.kappa := D.isClosed_kappa.closure_eq ▸ csSup_mem_closure hne hbdd
  obtain ⟨hcT, hac, hcd⟩ := mem_subinterval_iff.mp (D.kappa_subset hc_k)
  have hset : D.kappa = T.icc a c := Subset.antisymm
    (fun t ht ↦ mem_icc_iff.mpr ⟨(mem_subinterval_iff.mp (D.kappa_subset ht)).1,
      (mem_subinterval_iff.mp (D.kappa_subset ht)).2.1, le_csSup hbdd ht⟩)
    (fun t ht ↦ D.mem_kappa_of_le
      (mem_subinterval_iff.mpr ⟨(mem_icc_iff.mp ht).1, (mem_icc_iff.mp ht).2.1,
        (mem_icc_iff.mp ht).2.2.trans hcd⟩) hc_k (mem_icc_iff.mp ht).2.2)
  refine ⟨hc_k, hcT, hac, hcd, hset, fun hcd_lt ↦ ?_⟩
  have hempty : ∀ x ∈ T, ¬ (c < x ∧ x < d) := fun x hxT ⟨hcx, hxd⟩ ↦
    hcx.not_ge (le_csSup hbdd (D.mem_kappa_of_lt
      (mem_subinterval_iff.mpr ⟨hxT, hac.trans hcx.le, hxd.le⟩)
      (mem_subinterval_iff.mpr ⟨hd, had, le_rfl⟩) hxd))
  have hσT : T.sigma c = d := by
    refine le_antisymm (T.sigma_le_of_lt hd hcd_lt) ?_
    by_contra! hlt
    rcases lt_or_eq_of_le (T.le_sigma c) with hrs | heq
    · exact hempty (T.sigma c) (T.sigma_mem hcT) ⟨hrs, hlt⟩
    · rcases (isRightDense_iff_forall_pos.mp
          (isRightDense_iff.mpr ⟨hcT, ⟨d, hd, hcd_lt⟩, heq.symm⟩)).2
          (d - c) (sub_pos.mpr hcd_lt) with ⟨x, hxT, hcx, hxd⟩
      exact hempty x hxT ⟨hcx, by linarith⟩
  exact ⟨hσT, (sigma_subinterval_of_lt ha hd had (mem_ico_iff.mpr ⟨hcT, hac, hcd_lt⟩)).trans hσT⟩

private lemma eqOn_icc_add_deltaIntegral {T : TimeScale} {a d : ℝ} (ha : a ∈ T) (hd : d ∈ T)
    (had : a ≤ d) (hne : (T.subinterval a d ha hd had).kappa.Nonempty)
    {v g : ℝ → ℝ} (hv : (T.subinterval a d ha hd had).IsCrdDelta v) (hg : T.IsRdContinuous g)
    (heq_ico : Set.EqOn g ((T.subinterval a d ha hd had).deltaDeriv v)
      (T.ico a (sSup (T.subinterval a d ha hd had).kappa)))
    (heq_c : sSup (T.subinterval a d ha hd had).kappa < d →
      g (sSup (T.subinterval a d ha hd had).kappa) =
        (T.subinterval a d ha hd had).deltaDeriv v (sSup (T.subinterval a d ha hd had).kappa)) :
    Set.EqOn (fun t ↦ v a + T.deltaIntegral g a t) v (T.icc a d) := by
  let D := T.subinterval a d ha hd had
  set c := sSup D.kappa
  obtain ⟨hc_k, hcT, hac, hcd, -, hjump⟩ := sSup_kappa_subinterval ha hd had hne
  have haD : a ∈ D := mem_subinterval_iff.mpr ⟨ha, le_rfl, had⟩
  have ha_icc : a ∈ T.icc a d := mem_icc_iff.mpr ⟨ha, le_rfl, had⟩
  have hle_c : ∀ t ∈ T.icc a c, v a + T.deltaIntegral g a t = v t := by
    intro t ht
    obtain ⟨htT, hat, htc⟩ := mem_icc_iff.mp ht
    have ht_icc : t ∈ T.icc a d := mem_icc_iff.mpr ⟨htT, hat, htc.trans hcd⟩
    have htD : t ∈ D := mem_subinterval_iff.mpr ⟨htT, hat, htc.trans hcd⟩
    have hcongr : D.deltaIntegral g a t = D.deltaIntegral (D.deltaDeriv v) a t :=
      deltaIntegral_congr_ico haD hat fun s hs ↦
        heq_ico (mem_ico_iff.mpr ⟨(mem_subinterval_iff.mp (mem_ico_iff.mp hs).1).1,
          (mem_ico_iff.mp hs).2.1, (mem_ico_iff.mp hs).2.2.trans_le htc⟩)
    rw [← deltaIntegral_subinterval_eq ha hd had ha_icc ht_icc g, hcongr,
      deltaIntegral_deltaDeriv hv haD htD]
    ring
  intro t ht
  obtain ⟨htT, hat, htd⟩ := mem_icc_iff.mp ht
  rcases le_or_gt t c with htc | hct
  · exact hle_c t (mem_icc_iff.mpr ⟨htT, hat, htc⟩)
  · have hcd_lt : c < d := hct.trans_le htd
    obtain ⟨hσT, hσD⟩ := hjump hcd_lt
    obtain rfl : t = d := le_antisymm htd (hσT ▸ T.sigma_le_of_lt htT hct)
    have hc_ico : c ∈ T.ico a t := mem_ico_iff.mpr ⟨hcT, hac, hcd_lt⟩
    have hcD : c ∈ D := D.kappa_subset hc_k
    have hsplit := deltaIntegral_add_adjacent ha hcT htT hg
    have hj_int : T.deltaIntegral g c t = T.mu c * g c := hσT ▸ deltaIntegral_sigma hcT g
    have hj_v := (hv.deltaDifferentiableAt hc_k).sigma_apply hcD
    rw [hσD, mu_subinterval_of_lt ha htT had hc_ico, ← heq_c hcd_lt] at hj_v
    linarith [hle_c c (mem_icc_iff.mpr ⟨hcT, hac, le_rfl⟩)]

private lemma exists_isRdContinuous_for_subinterval {T : TimeScale} {a d : ℝ}
    (ha : a ∈ T) (hd : d ∈ T) (had : a ≤ d)
    (hne : (T.subinterval a d ha hd had).kappa.Nonempty)
    {v : ℝ → ℝ} (hv : (T.subinterval a d ha hd had).IsCrdDelta v) :
    ∃ w : ℝ → ℝ, T.IsRdContinuous w ∧
      Set.EqOn (fun t ↦ v a + T.deltaIntegral w a t) v (T.icc a d) := by
  let D := T.subinterval a d ha hd had
  set c := sSup D.kappa
  obtain ⟨hc_k, hcT, hac, hcd, hset, hjump⟩ := sSup_kappa_subinterval ha hd had hne
  rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
  · have haD : a ∈ D := mem_subinterval_iff.mpr ⟨ha, le_rfl, had⟩
    have hdD : d ∈ D := mem_subinterval_iff.mpr ⟨hd, had, le_rfl⟩
    rcases hv.exists_isRdContinuous_eqOn_ico haD hdD had with ⟨g, hg, heq⟩
    refine ⟨clamp a d g, isRdContinuous_clamp ha hd had hg,
      eqOn_icc_add_deltaIntegral ha hd had hne hv (isRdContinuous_clamp ha hd had hg)
        (fun s hs ↦ ?_) (fun hlt ↦ (hlt.ne hcd_eq).elim)⟩
    obtain ⟨hsT, has, hsc⟩ := mem_ico_iff.mp hs
    have hsd : s < d := hsc.trans_le hcd
    rw [clamp_of_mem_Icc ⟨has, hsd.le⟩]
    exact heq (mem_ico_iff.mpr ⟨mem_subinterval_iff.mpr ⟨hsT, has, hsd.le⟩, has, hsd⟩)
  · obtain ⟨hσT, -⟩ := hjump hcd_lt
    let p := D.deltaDeriv v
    have hw_rd : T.IsRdContinuous (clamp a c p) := by
      refine isRdContinuous_iff.mpr ⟨fun t ht hσt ↦ ?_, fun t ht hld ↦ ?_⟩
      · rcases lt_trichotomy t a with hta | rfl | hat
        · exact continuousWithinAt_const.congr_of_eventuallyEq
            (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hta))
              fun _ hs ↦ clamp_of_lt_left hs) (clamp_of_lt_left hta)
        · have hac_lt : t < c := lt_of_le_of_ne hac fun heq ↦ by
            rw [heq] at hσt; linarith [hσT]
          have hσD : D.sigma t = t :=
            (sigma_subinterval_of_lt ha hd had
              (mem_ico_iff.mpr ⟨ha, le_rfl, hac_lt.trans hcd_lt⟩)).trans hσt
          have ha_k : t ∈ D.kappa := hset ▸ mem_icc_iff.mpr ⟨ha, le_rfl, hac⟩
          have hpa : ContinuousWithinAt p (T.icc t c) t := hset ▸ hv.2.1 t ha_k hσD
          rw [Metric.continuousWithinAt_iff, clamp_of_mem_Icc ⟨le_rfl, hac⟩]
          intro ε hε
          rcases Metric.continuousWithinAt_iff.mp hpa ε hε with ⟨δ₁, hδ₁, hb₁⟩
          refine ⟨min δ₁ (c - t), lt_min hδ₁ (sub_pos.mpr hac_lt), fun s hsT hd' ↦ ?_⟩
          rcases lt_or_ge s t with hst | hts
          · rw [clamp_of_lt_left hst, dist_self]; exact hε
          · have hsc : s ≤ c := by
              linarith [(abs_lt.mp (Real.dist_eq s t ▸ hd'.trans_le (min_le_right _ _))).2]
            rw [clamp_of_mem_Icc ⟨hts, hsc⟩]
            exact hb₁ (mem_icc_iff.mpr ⟨hsT, hts, hsc⟩) (hd'.trans_le (min_le_left _ _))
        · rcases lt_trichotomy t c with htc | heq_tc | hct
          · have hσD : D.sigma t = t :=
              (sigma_subinterval_of_lt ha hd had
                (mem_ico_iff.mpr ⟨ht, hat.le, htc.trans hcd_lt⟩)).trans hσt
            have ht_k : t ∈ D.kappa := hset ▸ mem_icc_iff.mpr ⟨ht, hat.le, htc.le⟩
            have hpt : ContinuousWithinAt (clamp a c p) (T.icc a c) t :=
              (hset ▸ hv.2.1 t ht_k hσD).congr (fun _ hs ↦ clamp_of_mem_Icc hs.2)
                (clamp_of_mem_Icc ⟨hat.le, htc.le⟩)
            have hnhds : nhdsWithin t (T : Set ℝ) = nhdsWithin t (T.icc a c) :=
              le_antisymm
                ((nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hat htc))).symm.trans_le
                  (nhdsWithin_mono t fun s ⟨hsI, hsT⟩ ↦
                    mem_icc_iff.mpr ⟨hsT, hsI.1.le, hsI.2.le⟩))
                (nhdsWithin_mono t (T.icc_subset a c))
            rwa [ContinuousWithinAt, hnhds]
          · rw [heq_tc] at hσt; linarith [hσt, hσT]
          · exact continuousWithinAt_const.congr_of_eventuallyEq
              (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hct))
                fun _ hs ↦ clamp_of_gt_right hac hs) (clamp_of_gt_right hac hct)
      · rcases le_or_gt t a with hta | hat
        · exact ⟨p a, tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun _ hs ↦
              (clamp_of_lt_left (hs.2.trans_le hta)).symm)⟩
        · rcases le_or_gt t c with htc | hct
          · have ht_k : t ∈ D.kappa := hset ▸ mem_icc_iff.mpr ⟨ht, hat.le, htc⟩
            have hldD : D.IsLeftDense t := by
              refine isLeftDense_iff_forall_pos.mpr
                ⟨D.kappa_subset ht_k, fun δ hδ ↦ ?_⟩
              rcases (isLeftDense_iff_forall_pos.mp hld).2 (min δ (t - a))
                  (lt_min hδ (sub_pos.mpr hat)) with ⟨s, hsT, hds, hst⟩
              refine ⟨s, mem_subinterval_iff.mpr ⟨hsT, ?_, hst.le.trans (htc.trans hcd)⟩,
                by linarith [min_le_left δ (t - a)], hst⟩
              linarith [min_le_right δ (t - a)]
            rcases hv.2.2 t ht_k hldD with ⟨L, hL⟩
            have hle : nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t) ≤
                nhdsWithin t (D.kappa ∩ Set.Iio t) :=
              (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hat))).symm.trans_le
                (nhdsWithin_mono t fun s ⟨has', hsT, hst⟩ ↦
                  ⟨hset ▸ mem_icc_iff.mpr ⟨hsT, has'.le, hst.le.trans htc⟩, hst⟩)
            exact ⟨L, (hL.mono_left hle).congr'
              (Eventually.mono (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hat)) ▸
                  self_mem_nhdsWithin)
                fun s ⟨has', _, hst⟩ ↦ (clamp_of_mem_Icc ⟨has'.le, hst.le.trans htc⟩).symm)⟩
          · exact ⟨p c, tendsto_const_nhds.congr'
              (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hct))
                fun _ hs ↦ (clamp_of_gt_right hac hs).symm)⟩
    exact ⟨clamp a c p, hw_rd,
      eqOn_icc_add_deltaIntegral ha hd had hne hv hw_rd
        (fun s hs ↦ clamp_of_mem_Icc ⟨(mem_ico_iff.mp hs).2.1, (mem_ico_iff.mp hs).2.2.le⟩)
        (fun _ ↦ clamp_of_mem_Icc ⟨hac, le_rfl⟩)⟩

/-- Global `C_rd^{Δ²}` extension theorem: for any `a ≤ b` in `T` such that
`(T.subinterval a b ha hb hab).kappa2` is nonempty, every `u ∈ C_rd^{Δ²}[a, b]_𝕋` extends to a
global function `U ∈ C_rd^{Δ²}(𝕋)` agreeing with `u` on `T.icc a b`. -/
theorem IsCrdDelta2.exists_global_extension {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hne : (T.subinterval a b ha hb hab).kappa2.Nonempty)
    {u : ℝ → ℝ} (hu : (T.subinterval a b ha hb hab).IsCrdDelta2 u) :
    ∃ U : ℝ → ℝ, T.IsCrdDelta2 U ∧ Set.EqOn U u (T.icc a b) := by
  let S := T.subinterval a b ha hb hab
  rcases hne with ⟨z₀, hz₀⟩
  have hne1 : S.kappa.Nonempty := ⟨z₀, S.kappa2_subset_kappa hz₀⟩
  obtain ⟨-, hc₁T, hac₁, -, hset₁, -⟩ := sSup_kappa_subinterval ha hb hab hne1
  let c₁ := sSup S.kappa
  let S₁ := T.subinterval a c₁ ha hc₁T hac₁
  have hS₁_eq : S.kappaTimeScale hne1 = S₁ := TimeScale.ext hset₁
  have hne_S₁ : S₁.kappa.Nonempty := by
    rw [← hS₁_eq, kappa_kappaTimeScale]
    exact ⟨z₀, hz₀⟩
  have hv : S₁.IsCrdDelta (S.deltaDeriv u) := hS₁_eq ▸ hu.2 hne1
  rcases exists_isRdContinuous_for_subinterval ha hc₁T hac₁ hne_S₁ hv with ⟨w, hw, hV_eq⟩
  let V : ℝ → ℝ := fun s ↦ S.deltaDeriv u a + T.deltaIntegral w a s
  have hV_rd : T.IsRdContinuous V :=
    ((isCrdDelta_const T _).add (isCrdDelta_deltaIntegral_right ha hw)).isRdContinuous
  refine ⟨fun t ↦ u a + T.deltaIntegral V a t,
    isCrdDelta2_add_deltaIntegral ha hw (u a) (S.deltaDeriv u a),
    eqOn_icc_add_deltaIntegral ha hb hab hne1 hu.1 hV_rd
      (fun s hs ↦ hV_eq (T.ico_subset_icc a c₁ hs))
      (fun _ ↦ hV_eq (mem_icc_iff.mpr ⟨hc₁T, hac₁, le_rfl⟩))⟩

end PaperLib.Analysis.TimeScale
