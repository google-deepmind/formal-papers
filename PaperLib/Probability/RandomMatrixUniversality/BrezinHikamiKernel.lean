module

public import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiDeterminant
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Cauchy.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gauge-Conjugated Brézin–Hikami Double-Contour Staircase Representation

Establishes the exact double-contour staircase integral representation of the gauge-conjugated
Brézin–Hikami correlation kernel `brezinHikamiKernel a t u v` for any injective real spectrum
`a : Fin N → ℝ` (`0 < N`), `t > 0`, reference point `(x₀, y₀)` (`y₀ > 0`), and symmetric
outer/inner staircase contours `(xGrid, hOut)` and `(xGrid, hIn)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Rectangular and staircase boundary contour integrals -/

section RectAndStaircaseContours

private lemma complex_mk_eq_add_mul_I (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)
private lemma continuous_mk_left (y : ℝ) : Continuous (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) := by
  simp_rw [complex_mk_eq_add_mul_I]; fun_prop
private lemma continuous_mk_right (x : ℝ) : Continuous (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) := by
  simp_rw [complex_mk_eq_add_mul_I]; fun_prop

/-- Positively oriented boundary integral of `F : ℂ → ℂ` around `[a, b] × [c, d]`. -/
def rectBoundaryIntegral (a b c d : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ x in a..b, F ⟨x, c⟩) + Complex.I * (∫ y in c..d, F ⟨b, y⟩) -
  (∫ x in a..b, F ⟨x, d⟩) - Complex.I * (∫ y in c..d, F ⟨a, y⟩)

theorem rectBoundaryIntegral_def (a b c d : ℝ) (F : ℂ → ℂ) :
    rectBoundaryIntegral a b c d F =
      (∫ x in a..b, F ⟨x, c⟩) + Complex.I * (∫ y in c..d, F ⟨b, y⟩) -
      (∫ x in a..b, F ⟨x, d⟩) - Complex.I * (∫ y in c..d, F ⟨a, y⟩) := by rfl

@[simp] theorem rectBoundaryIntegral_zero (a b c d : ℝ) :
    rectBoundaryIntegral a b c d (fun _ ↦ 0) = 0 := by simp [rectBoundaryIntegral_def]

theorem rectBoundaryIntegral_congr {a b c d : ℝ} {F G : ℂ → ℂ}
    (hbot : ∀ x ∈ uIcc a b, F ⟨x, c⟩ = G ⟨x, c⟩) (htop : ∀ x ∈ uIcc a b, F ⟨x, d⟩ = G ⟨x, d⟩)
    (hright : ∀ y ∈ uIcc c d, F ⟨b, y⟩ = G ⟨b, y⟩) (hleft : ∀ y ∈ uIcc c d, F ⟨a, y⟩ = G ⟨a, y⟩) :
    rectBoundaryIntegral a b c d F = rectBoundaryIntegral a b c d G := by
  simp only [rectBoundaryIntegral_def]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

theorem rectBoundaryIntegral_const_mul (a b c d : ℝ) (α : ℂ) (F : ℂ → ℂ) :
    rectBoundaryIntegral a b c d (fun w ↦ α * F w) = α * rectBoundaryIntegral a b c d F := by
  simp only [rectBoundaryIntegral_def, intervalIntegral.integral_const_mul]; ring

theorem rectBoundaryIntegral_sub {a b c d : ℝ} {F G : ℂ → ℂ}
    (hFb : IntervalIntegrable (fun x ↦ F ⟨x, c⟩) volume a b)
    (hGb : IntervalIntegrable (fun x ↦ G ⟨x, c⟩) volume a b)
    (hFt : IntervalIntegrable (fun x ↦ F ⟨x, d⟩) volume a b)
    (hGt : IntervalIntegrable (fun x ↦ G ⟨x, d⟩) volume a b)
    (hFr : IntervalIntegrable (fun y ↦ F ⟨b, y⟩) volume c d)
    (hGr : IntervalIntegrable (fun y ↦ G ⟨b, y⟩) volume c d)
    (hFl : IntervalIntegrable (fun y ↦ F ⟨a, y⟩) volume c d)
    (hGl : IntervalIntegrable (fun y ↦ G ⟨a, y⟩) volume c d) :
    rectBoundaryIntegral a b c d (fun w ↦ F w - G w) =
      rectBoundaryIntegral a b c d F - rectBoundaryIntegral a b c d G := by
  simp only [rectBoundaryIntegral_def, intervalIntegral.integral_sub hFb hGb,
    intervalIntegral.integral_sub hFt hGt, intervalIntegral.integral_sub hFr hGr,
    intervalIntegral.integral_sub hFl hGl]; ring

theorem rectBoundaryIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b c d : ℝ} (F : ι → ℂ → ℂ)
    (hb : ∀ i ∈ s, IntervalIntegrable (fun x ↦ F i ⟨x, c⟩) volume a b)
    (ht : ∀ i ∈ s, IntervalIntegrable (fun x ↦ F i ⟨x, d⟩) volume a b)
    (hr : ∀ i ∈ s, IntervalIntegrable (fun y ↦ F i ⟨b, y⟩) volume c d)
    (hl : ∀ i ∈ s, IntervalIntegrable (fun y ↦ F i ⟨a, y⟩) volume c d) :
    rectBoundaryIntegral a b c d (fun w ↦ ∑ i ∈ s, F i w) =
      ∑ i ∈ s, rectBoundaryIntegral a b c d (F i) := by
  simp only [rectBoundaryIntegral_def, intervalIntegral.integral_finsetSum hb,
    intervalIntegral.integral_finsetSum ht, intervalIntegral.integral_finsetSum hr,
    intervalIntegral.integral_finsetSum hl, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem rectBoundaryIntegral_eq_zero_of_differentiable_on_off_countable
    {a b c d : ℝ} {F : ℂ → ℂ} {s : Set ℂ} (hs : s.Countable)
    (hcont : ContinuousOn F (uIcc a b ×ℂ uIcc c d))
    (hdiff : ∀ w ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ s,
      DifferentiableAt ℂ F w) :
    rectBoundaryIntegral a b c d F = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    F ⟨a, c⟩ ⟨b, d⟩ s hs hcont hdiff
  simp only [smul_eq_mul] at h
  rw [rectBoundaryIntegral_def]; simp_rw [complex_mk_eq_add_mul_I]; linear_combination h

theorem rectBoundaryIntegral_eq_zero_of_differentiableOn {a b c d : ℝ} {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F (uIcc a b ×ℂ uIcc c d)) :
    rectBoundaryIntegral a b c d F = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, c⟩ ⟨b, d⟩ hdiff
  simp only [smul_eq_mul] at h
  rw [rectBoundaryIntegral_def]; simp_rw [complex_mk_eq_add_mul_I]; linear_combination h

/-- Positively oriented boundary integral of `F : ℂ → ℂ` around the symmetric staircase domain
`⋃ m : Fin M, [xGrid m.castSucc, xGrid m.succ] × [-h m, h m]`. -/
def staircaseBoundaryIntegral {M : ℕ} (xGrid : Fin (M + 1) → ℝ) (h : Fin M → ℝ)
    (F : ℂ → ℂ) : ℂ :=
  if hM : 0 < M then
    (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, -h m⟩) -
    (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, h m⟩) +
    Complex.I * (∫ y in (-h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)..
        (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩), F ⟨xGrid (Fin.last M), y⟩) -
    Complex.I * (∫ y in (-h ⟨0, hM⟩)..(h ⟨0, hM⟩), F ⟨xGrid 0, y⟩) +
    ∑ j : Fin (M - 1),
      (Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
          F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
       Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
          F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩))
  else 0

/-- Definitional expansion of `staircaseBoundaryIntegral` when `0 < M`. -/
theorem staircaseBoundaryIntegral_def {M : ℕ} (hM : 0 < M) (xGrid : Fin (M + 1) → ℝ)
    (h : Fin M → ℝ) (F : ℂ → ℂ) :
    staircaseBoundaryIntegral xGrid h F =
      (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, -h m⟩) -
      (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, h m⟩) +
      Complex.I * (∫ y in (-h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)..
          (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩), F ⟨xGrid (Fin.last M), y⟩) -
      Complex.I * (∫ y in (-h ⟨0, hM⟩)..(h ⟨0, hM⟩), F ⟨xGrid 0, y⟩) +
      ∑ j : Fin (M - 1),
        (Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
         Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩)) := by
  simp only [staircaseBoundaryIntegral, hM, ↓reduceDIte]

@[simp] theorem staircaseBoundaryIntegral_zero {M : ℕ} (xGrid : Fin (M + 1) → ℝ)
    (h : Fin M → ℝ) : staircaseBoundaryIntegral xGrid h (fun _ ↦ 0) = 0 := by
  by_cases hM : 0 < M <;> simp [staircaseBoundaryIntegral, hM]

theorem staircaseBoundaryIntegral_const_mul {M : ℕ} (xGrid : Fin (M + 1) → ℝ) (h : Fin M → ℝ)
    (α : ℂ) (F : ℂ → ℂ) :
    staircaseBoundaryIntegral xGrid h (fun w ↦ α * F w) =
      α * staircaseBoundaryIntegral xGrid h F := by
  by_cases hM : 0 < M
  · simp only [staircaseBoundaryIntegral_def hM, intervalIntegral.integral_const_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hstep : ∀ j : Fin (M - 1),
        Complex.I * (α * ∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
        Complex.I * (α * ∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) =
        α * (Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
          Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩)) := fun _ ↦ by ring
    simp_rw [hstep, ← Finset.mul_sum]; ring
  · simp [staircaseBoundaryIntegral, hM]

private lemma norm_five_terms_le (a b c d e : ℂ) :
    ‖a - b + c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a - b + c - d) e; have h2 := norm_sub_le (a - b + c) d
  have h3 := norm_add_le (a - b) c; have h4 := norm_sub_le a b; linarith

private lemma norm_intervalIntegral_le_min_max (a b : ℝ) (f : ℝ → ℂ) :
    ‖∫ y in a..b, f y‖ ≤ ∫ y in min a b..max a b, ‖f y‖ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; exact intervalIntegral.norm_integral_le_integral_norm h
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, norm_neg]
    exact intervalIntegral.norm_integral_le_integral_norm h

/-- Norm bound for `staircaseBoundaryIntegral` in terms of `∫ ‖F‖` on each horizontal slab,
vertical end segment, and interior vertical step segment. -/
theorem norm_staircaseBoundaryIntegral_le {M : ℕ} (hM : 0 < M)
    {xGrid : Fin (M + 1) → ℝ} (hx : StrictMono xGrid)
    {h : Fin M → ℝ} (hh : ∀ m : Fin M, 0 ≤ h m) (F : ℂ → ℂ) :
    ‖staircaseBoundaryIntegral xGrid h F‖ ≤
      (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, ‖F ⟨x, -h m⟩‖) +
      (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, ‖F ⟨x, h m⟩‖) +
      (∫ y in (-h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)..(h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩),
        ‖F ⟨xGrid (Fin.last M), y⟩‖) +
      (∫ y in (-h ⟨0, hM⟩)..(h ⟨0, hM⟩), ‖F ⟨xGrid 0, y⟩‖) +
      ∑ j : Fin (M - 1),
        ((∫ y in min (-h ⟨j.val, by omega⟩) (-h ⟨j.val + 1, by omega⟩)..
            max (-h ⟨j.val, by omega⟩) (-h ⟨j.val + 1, by omega⟩),
            ‖F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩‖) +
         (∫ y in min (h ⟨j.val + 1, by omega⟩) (h ⟨j.val, by omega⟩)..
            max (h ⟨j.val + 1, by omega⟩) (h ⟨j.val, by omega⟩),
            ‖F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩‖)) := by
  rw [staircaseBoundaryIntegral_def hM]
  refine (norm_five_terms_le _ _ _ _ _).trans <| add_le_add (add_le_add (add_le_add (add_le_add
    ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦
      intervalIntegral.norm_integral_le_integral_norm (hx (Fin.castSucc_lt_succ (i := m))).le)
    ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦
      intervalIntegral.norm_integral_le_integral_norm (hx (Fin.castSucc_lt_succ (i := m))).le))
    (by rw [norm_mul, Complex.norm_I, one_mul]
        exact intervalIntegral.norm_integral_le_integral_norm
          (by linarith [hh ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩])))
    (by rw [norm_mul, Complex.norm_I, one_mul]
        exact intervalIntegral.norm_integral_le_integral_norm (by linarith [hh ⟨0, hM⟩])))
    ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
      (norm_add_le _ _).trans <| add_le_add
        (by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_intervalIntegral_le_min_max _ _ _)
        (by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_intervalIntegral_le_min_max _ _ _))

/-- Pointwise-bound estimate for `‖staircaseBoundaryIntegral xGrid h F‖` matching the horizontal
slab, vertical step, and vertical end bounds of a symmetric staircase contour. -/
theorem norm_staircaseBoundaryIntegral_le_sum {M : ℕ} (hM : 0 < M)
    {xGrid : Fin (M + 1) → ℝ} (hx : StrictMono xGrid)
    {h : Fin M → ℝ} (hh : ∀ m : Fin M, 0 ≤ h m) (F : ℂ → ℂ)
    {Bh : Fin M → ℝ} {Bs : Fin (M - 1) → ℝ} {Be : ℝ}
    (hBh : ∀ m : Fin M, ∀ z : ℂ, z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
      |z.im| = h m → ‖F z‖ ≤ Bh m)
    (hBs : ∀ j : Fin (M - 1), ∀ z : ℂ, z.re = xGrid ⟨j.val + 1, by omega⟩ →
      |z.im| ∈ uIcc (h ⟨j.val, by omega⟩) (h ⟨j.val + 1, by omega⟩) → ‖F z‖ ≤ Bs j)
    (hBe_R : ∀ z : ℂ, z.re = xGrid (Fin.last M) →
      |z.im| ≤ h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ → ‖F z‖ ≤ Be)
    (hBe_L : ∀ z : ℂ, z.re = xGrid 0 → |z.im| ≤ h ⟨0, hM⟩ → ‖F z‖ ≤ Be) :
    ‖staircaseBoundaryIntegral xGrid h F‖ ≤
      2 * (∑ m : Fin M, Bh m * (xGrid m.succ - xGrid m.castSucc)) +
      2 * Be * (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + h ⟨0, hM⟩) +
      2 * (∑ j : Fin (M - 1), Bs j * |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩|) := by
  rw [staircaseBoundaryIntegral_def hM]
  have hslab (s : ℝ) (hs : |s| = 1) :
      ‖∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, s * h m⟩‖ ≤
        ∑ m : Fin M, Bh m * (xGrid m.succ - xGrid m.castSucc) :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      have hle : xGrid m.castSucc ≤ xGrid m.succ := (hx (Fin.castSucc_lt_succ (i := m))).le
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := Bh m)
        (a := xGrid m.castSucc) (b := xGrid m.succ) (f := fun x ↦ F ⟨x, s * h m⟩) fun x hxI ↦ by
          rw [uIoc_of_le hle] at hxI
          exact hBh m ⟨x, s * h m⟩ ⟨hxI.1.le, hxI.2⟩ (by simp [abs_mul, hs, abs_of_nonneg (hh m)])
      exact hbd.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
  have h1 : ‖∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, -h m⟩‖ ≤
      ∑ m : Fin M, Bh m * (xGrid m.succ - xGrid m.castSucc) := by
    simpa [neg_one_mul] using hslab (-1) (by norm_num)
  have h2 : ‖∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, h m⟩‖ ≤
      ∑ m : Fin M, Bh m * (xGrid m.succ - xGrid m.castSucc) := by
    simpa [one_mul] using hslab 1 (by norm_num)
  have hend (xE r : ℝ) (hr : 0 ≤ r) (hBe : ∀ z : ℂ, z.re = xE → |z.im| ≤ r → ‖F z‖ ≤ Be) :
      ‖Complex.I * ∫ y in (-r)..r, F ⟨xE, y⟩‖ ≤ Be * (2 * r) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := Be) (a := -r) (b := r)
      (f := fun y ↦ F ⟨xE, y⟩) fun y hyI ↦ by
        rw [uIoc_of_le (by linarith)] at hyI; exact hBe ⟨xE, y⟩ rfl (abs_le.mpr ⟨hyI.1.le, hyI.2⟩)
    exact hbd.trans_eq (by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)])
  have h3 := hend (xGrid (Fin.last M)) (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (hh _) hBe_R
  have h4 := hend (xGrid 0) (h ⟨0, hM⟩) (hh _) hBe_L
  have h5 : ‖∑ j : Fin (M - 1),
        (Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
         Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩))‖ ≤
      2 * (∑ j : Fin (M - 1), Bs j * |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
    have hnnL := hh ⟨j.val, by omega⟩; have hnnR := hh ⟨j.val + 1, by omega⟩
    have hbot : ‖Complex.I * ∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
        F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩‖ ≤
        Bs j * |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Bs j)
        fun y hyI ↦ ?_).trans_eq (by rw [show -h ⟨j.val + 1, by omega⟩ - -h ⟨j.val, by omega⟩ =
          -(h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩) by ring, abs_neg])
      have hyC := Ioc_subset_Icc_self hyI
      have hy_le : y ≤ 0 := hyC.2.trans (max_le (neg_nonpos.mpr hnnL) (neg_nonpos.mpr hnnR))
      exact hBs j ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩ rfl <| by
        rw [abs_of_nonpos hy_le]
        exact ⟨by linarith [hyC.2, max_neg_neg (h ⟨j.val, by omega⟩) (h ⟨j.val + 1, by omega⟩)],
          by linarith [hyC.1, min_neg_neg (h ⟨j.val, by omega⟩) (h ⟨j.val + 1, by omega⟩)]⟩
    have htop : ‖Complex.I * ∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
        F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩‖ ≤
        Bs j * |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Bs j)
        fun y hyI ↦ ?_).trans_eq (by rw [abs_sub_comm])
      have hyC := Ioc_subset_Icc_self hyI
      exact hBs j ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩ rfl <| by
        rw [abs_of_nonneg (le_trans (le_min hnnR hnnL) hyC.1), uIcc_comm]; exact hyC
    exact (norm_add_le _ _).trans (by linarith)
  exact (norm_five_terms_le _ _ _ _ _).trans (by linarith)

private lemma sum_intervalIntegral_adjacent {M : ℕ} (xGrid : Fin (M + 1) → ℝ) (f : ℝ → ℂ)
    (hint : ∀ m : Fin M, IntervalIntegrable f volume (xGrid m.castSucc) (xGrid m.succ)) :
    ∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, f x =
      ∫ x in xGrid 0..xGrid (Fin.last M), f x := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ xGrid i.castSucc) fun m ↦ hint m.castSucc
    have h1 : IntervalIntegrable f volume (xGrid 0) (xGrid (Fin.last k).castSucc) := by
      have : ∀ j : Fin (k + 1), IntervalIntegrable f volume (xGrid 0) (xGrid j.castSucc) := fun j ↦
        Fin.induction IntervalIntegrable.refl (fun r ihr ↦ ihr.trans (hint r.castSucc)) j
      exact this (Fin.last k)
    have h2 : IntervalIntegrable f volume (xGrid (Fin.last k).castSucc)
        (xGrid (Fin.last (k + 1))) := by simpa [Fin.succ_last] using hint (Fin.last k)
    have hsum : (∑ m : Fin k, ∫ x in xGrid m.castSucc.castSucc..xGrid m.castSucc.succ, f x) =
        ∫ x in xGrid 0..xGrid (Fin.last k).castSucc, f x := by
      rw [← show Fin.castSucc (0 : Fin (k + 1)) = 0 from rfl, ← hprev]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Fin.succ_castSucc]
    rw [hsum]; simpa [Fin.succ_last] using intervalIntegral.integral_add_adjacent_intervals h1 h2

private lemma sum_fin_sub_shift {M : ℕ} (hM : 0 < M) (g : Fin M → ℂ) :
    (∑ m : Fin M, g m) - g ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ =
      ∑ j : Fin (M - 1), g ⟨j.val, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Fin.sum_univ_castSucc,
    show (⟨k + 1 - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin (k + 1)) = Fin.last k by ext; simp,
    add_sub_cancel_right]
  exact Fintype.sum_equiv (finCongr (by simp : k = k + 1 - 1)) _ _ fun _ ↦ rfl

private lemma sum_fin_sub_zero {M : ℕ} (hM : 0 < M) (g : Fin M → ℂ) :
    (∑ m : Fin M, g m) - g ⟨0, hM⟩ = ∑ j : Fin (M - 1), g ⟨j.val + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Fin.sum_univ_succ, show (⟨0, hM⟩ : Fin (k + 1)) = 0 from rfl, add_sub_cancel_left]
  exact Fintype.sum_equiv (finCongr (by simp : k = k + 1 - 1)) _ _ fun _ ↦ rfl

/-- **Unified staircase-to-rectangle deformation**: for ANY height `Y : ℝ` (either above all `h m`
for outer deformation or below all `h m` for inner deformation), if `F` is holomorphic on every
upper band `[xGrid m, xGrid (m+1)] × uIcc (h m) Y` and lower band
`[xGrid m, xGrid (m+1)] × uIcc (-Y) (-h m)` and continuous on both vertical end lines, then the
staircase contour integral equals `rectBoundaryIntegral (xGrid 0) (xGrid (Fin.last M)) (-Y) Y F`. -/
theorem staircaseBoundaryIntegral_eq_rectBoundaryIntegral {M : ℕ} (hM : 0 < M)
    {xGrid : Fin (M + 1) → ℝ} {h : Fin M → ℝ} {Y : ℝ} {F : ℂ → ℂ}
    (hdiff_top : ∀ m : Fin M,
      DifferentiableOn ℂ F (uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (h m) Y))
    (hdiff_bot : ∀ m : Fin M,
      DifferentiableOn ℂ F (uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (-Y) (-h m)))
    (hcont_R : ContinuousOn (fun y : ℝ ↦ F ⟨xGrid (Fin.last M), y⟩)
      (uIcc (-max |Y| |h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩|)
        (max |Y| |h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩|)))
    (hcont_L : ContinuousOn (fun y : ℝ ↦ F ⟨xGrid 0, y⟩)
      (uIcc (-max |Y| |h ⟨0, hM⟩|) (max |Y| |h ⟨0, hM⟩|))) :
    staircaseBoundaryIntegral xGrid h F =
      rectBoundaryIntegral (xGrid 0) (xGrid (Fin.last M)) (-Y) Y F := by
  have hadd : staircaseBoundaryIntegral xGrid h F =
      staircaseBoundaryIntegral xGrid h F +
      (∑ m : Fin M, rectBoundaryIntegral (xGrid m.castSucc) (xGrid m.succ) (h m) Y F) +
      (∑ m : Fin M, rectBoundaryIntegral (xGrid m.castSucc) (xGrid m.succ) (-Y) (-h m) F) := by
    simp [fun m ↦ rectBoundaryIntegral_eq_zero_of_differentiableOn (hdiff_top m),
      fun m ↦ rectBoundaryIntegral_eq_zero_of_differentiableOn (hdiff_bot m)]
  rw [hadd, staircaseBoundaryIntegral_def hM]
  simp only [rectBoundaryIntegral_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbot_merge : (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, -Y⟩) =
      ∫ x in xGrid 0..xGrid (Fin.last M), F ⟨x, -Y⟩ :=
    sum_intervalIntegral_adjacent xGrid (fun x ↦ F ⟨x, -Y⟩) fun m ↦
      ((hdiff_bot m).continuousOn.comp (continuous_mk_left (-Y)).continuousOn
        fun _ hx ↦ ⟨hx, left_mem_uIcc⟩).intervalIntegrable
  have htop_merge : (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, F ⟨x, Y⟩) =
      ∫ x in xGrid 0..xGrid (Fin.last M), F ⟨x, Y⟩ :=
    sum_intervalIntegral_adjacent xGrid (fun x ↦ F ⟨x, Y⟩) fun m ↦
      ((hdiff_top m).continuousOn.comp (continuous_mk_left Y).continuousOn
        fun _ hx ↦ ⟨hx, right_mem_uIcc⟩).intervalIntegrable
  let Rtop (m : Fin M) : ℂ := Complex.I * ∫ y in h m..Y, F ⟨xGrid m.succ, y⟩
  let Ltop (m : Fin M) : ℂ := Complex.I * ∫ y in h m..Y, F ⟨xGrid m.castSucc, y⟩
  let Rbot (m : Fin M) : ℂ := Complex.I * ∫ y in (-Y)..(-h m), F ⟨xGrid m.succ, y⟩
  let Lbot (m : Fin M) : ℂ := Complex.I * ∫ y in (-Y)..(-h m), F ⟨xGrid m.castSucc, y⟩
  have hRt := sum_fin_sub_shift hM Rtop; have hLt := sum_fin_sub_zero hM Ltop
  have hRb := sum_fin_sub_shift hM Rbot; have hLb := sum_fin_sub_zero hM Lbot
  have hstep_cancel : ∀ j : Fin (M - 1),
      (Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
          F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) +
       Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
          F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩)) +
      (Rtop ⟨j.val, by omega⟩ - Ltop ⟨j.val + 1, by omega⟩) +
      (Rbot ⟨j.val, by omega⟩ - Lbot ⟨j.val + 1, by omega⟩) = 0 := fun j ↦ by
    have hint_tL : IntervalIntegrable (fun y ↦ F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) volume
        (h ⟨j.val, by omega⟩) Y :=
      ((hdiff_top ⟨j.val, by omega⟩).continuousOn.comp (continuous_mk_right _).continuousOn
        fun _ hy ↦ ⟨right_mem_uIcc, hy⟩).intervalIntegrable
    have hint_tR : IntervalIntegrable (fun y ↦ F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) volume
        (h ⟨j.val + 1, by omega⟩) Y :=
      ((hdiff_top ⟨j.val + 1, by omega⟩).continuousOn.comp (continuous_mk_right _).continuousOn
        fun _ hy ↦ ⟨left_mem_uIcc, hy⟩).intervalIntegrable
    have hint_bL : IntervalIntegrable (fun y ↦ F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) volume
        (-Y) (-h ⟨j.val, by omega⟩) :=
      ((hdiff_bot ⟨j.val, by omega⟩).continuousOn.comp (continuous_mk_right _).continuousOn
        fun _ hy ↦ ⟨right_mem_uIcc, hy⟩).intervalIntegrable
    have hint_bR : IntervalIntegrable (fun y ↦ F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩) volume
        (-Y) (-h ⟨j.val + 1, by omega⟩) :=
      ((hdiff_bot ⟨j.val + 1, by omega⟩).continuousOn.comp (continuous_mk_right _).continuousOn
        fun _ hy ↦ ⟨left_mem_uIcc, hy⟩).intervalIntegrable
    have ht_adj := intervalIntegral.integral_add_adjacent_intervals
      (hint_tR.trans hint_tL.symm) hint_tL
    have hb_adj := intervalIntegral.integral_add_adjacent_intervals
      hint_bL (hint_bL.symm.trans hint_bR)
    have hEqL : xGrid (⟨j.val, by omega⟩ : Fin M).succ = xGrid ⟨j.val + 1, by omega⟩ := rfl
    have hEqR : xGrid (⟨j.val + 1, by omega⟩ : Fin M).castSucc = xGrid ⟨j.val + 1, by omega⟩ := rfl
    dsimp only [Rtop, Ltop, Rbot, Lbot]; rw [hEqL, hEqR]
    linear_combination Complex.I * ht_adj + Complex.I * hb_adj
  have hend_merge (xE r : ℝ)
      (hcont : ContinuousOn (fun y : ℝ ↦ F ⟨xE, y⟩) (uIcc (-max |Y| |r|) (max |Y| |r|))) :
      Complex.I * (∫ y in (-r)..r, F ⟨xE, y⟩) + Complex.I * (∫ y in r..Y, F ⟨xE, y⟩) +
      Complex.I * (∫ y in (-Y)..(-r), F ⟨xE, y⟩) = Complex.I * ∫ y in (-Y)..Y, F ⟨xE, y⟩ := by
    let B := max |Y| |r|
    have hB : 0 ≤ B := le_trans (abs_nonneg Y) (le_max_left _ _)
    have hmem (z : ℝ) (hz : |z| ≤ B) : z ∈ uIcc (-B) B := by
      rw [uIcc_of_le (by linarith)]; exact abs_le.mp hz
    have hi1 : IntervalIntegrable (fun y ↦ F ⟨xE, y⟩) volume (-Y) (-r) :=
      (hcont.mono (uIcc_subset_uIcc (hmem (-Y) (by simp [B]))
        (hmem (-r) (by simp [B])))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦ F ⟨xE, y⟩) volume (-r) r :=
      (hcont.mono (uIcc_subset_uIcc (hmem (-r) (by simp [B]))
        (hmem r (le_max_right _ _)))).intervalIntegrable
    have hi3 : IntervalIntegrable (fun y ↦ F ⟨xE, y⟩) volume r Y :=
      (hcont.mono (uIcc_subset_uIcc (hmem r (le_max_right _ _))
        (hmem Y (le_max_left _ _)))).intervalIntegrable
    linear_combination Complex.I * intervalIntegral.integral_add_adjacent_intervals hi1 hi2 +
      Complex.I * intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  have hxLast : xGrid (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).succ = xGrid (Fin.last M) := by
    congr 1; ext; simp; omega
  have hR_end :
      Complex.I * (∫ y in (-h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)..
          (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩), F ⟨xGrid (Fin.last M), y⟩) +
      Rtop ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + Rbot ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ =
      Complex.I * ∫ y in (-Y)..Y, F ⟨xGrid (Fin.last M), y⟩ := by
    dsimp only [Rtop, Rbot]; rw [hxLast]
    exact hend_merge (xGrid (Fin.last M)) (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) hcont_R
  have hL_end :
      Complex.I * (∫ y in (-h ⟨0, hM⟩)..(h ⟨0, hM⟩), F ⟨xGrid 0, y⟩) +
      Ltop ⟨0, hM⟩ + Lbot ⟨0, hM⟩ = Complex.I * ∫ y in (-Y)..Y, F ⟨xGrid 0, y⟩ :=
    hend_merge (xGrid 0) (h ⟨0, hM⟩) hcont_L
  have hsum_cancel :
      ((∑ j : Fin (M - 1),
          Complex.I * (∫ y in (-h ⟨j.val, by omega⟩)..(-h ⟨j.val + 1, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩)) +
       (∑ j : Fin (M - 1),
          Complex.I * (∫ y in (h ⟨j.val + 1, by omega⟩)..(h ⟨j.val, by omega⟩),
            F ⟨xGrid ⟨j.val + 1, by omega⟩, y⟩))) +
      ((∑ j : Fin (M - 1), Rtop ⟨j.val, by omega⟩) - (∑ j : Fin (M - 1), Ltop ⟨j.val +
          1, by omega⟩)) +
      ((∑ j : Fin (M - 1), Rbot ⟨j.val, by omega⟩) - (∑ j : Fin (M - 1), Lbot ⟨j.val +
          1, by omega⟩)) =
      0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ hstep_cancel j
  have hxZero : xGrid (⟨0, hM⟩ : Fin M).castSucc = xGrid 0 := rfl
  dsimp only [Rtop, Ltop, Rbot, Lbot] at hRt hLt hRb hLb hR_end hL_end hsum_cancel
  rw [hxLast] at hRt hRb hR_end
  rw [hxZero] at hLt hLb hL_end
  linear_combination hbot_merge - htop_merge + hR_end - hL_end + hsum_cancel +
    hRt - hLt + hRb - hLb

end RectAndStaircaseContours

/-! ### Elementary Cauchy residue formula on rectangles and staircases -/

section CauchyResidues

/-- Exact Cauchy integral of `(w - p)⁻¹` around a rectangle strictly containing `p`:
`rectBoundaryIntegral a b c d (fun w ↦ (w - p)⁻¹) = 2 * π * I`. -/
theorem rectBoundaryIntegral_inv_sub_of_mem {a b c d : ℝ} {p : ℂ}
    (hre : p.re ∈ Ioo a b) (him : p.im ∈ Ioo c d) :
    rectBoundaryIntegral a b c d (fun w ↦ (w - p)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I := by
  have h := TauCeti.Contour.integral_boundary_rect_sub_inv ⟨hre, him⟩
  rw [rectBoundaryIntegral_def]; simp_rw [complex_mk_eq_add_mul_I]; linear_combination h

/-- Exact Cauchy integral of `g w / (w - p)` around a rectangle strictly containing `p`, for any
entire function `g : ℂ → ℂ`. -/
theorem rectBoundaryIntegral_div_sub_of_mem {a b c d : ℝ} {p : ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hre : p.re ∈ Ioo a b) (him : p.im ∈ Ioo c d) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        rectBoundaryIntegral a b c d (fun w ↦ g w / (w - p)) = g p := by
  have hd : DifferentiableOn ℂ (fun w ↦ g w / (w - p)) (Ioo a b ×ℂ Ioo c d \ ({p} : Finset ℂ)) :=
    hg.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const _))
      fun _ hw hsub ↦ hw.2 (by simp [sub_eq_zero.mp hsub])
  have hc : ContinuousOn (fun w ↦ g w / (w - p)) (Icc a b ×ℂ Icc c d \ ({p} : Finset ℂ)) :=
    hg.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
      fun _ hw hsub ↦ hw.2 (by simp [sub_eq_zero.mp hsub])
  have h := TauCeti.Contour.rectangle_boundary_integral_eq_residues (hre.1.trans hre.2).le
    (him.1.trans him.2).le (P := {p})
    (fun _ hq ↦ (Finset.mem_singleton.mp hq).symm ▸ ⟨hre, him⟩) hc hd
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hg.analyticAt p) 0
  simp only [zero_add, pow_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hres
  simp only [Finset.sum_singleton, hres] at h
  have hrect : rectBoundaryIntegral a b c d (fun w ↦ g w / (w - p)) =
      2 * (Real.pi : ℂ) * Complex.I * g p := by
    rw [rectBoundaryIntegral_def]; simp_rw [complex_mk_eq_add_mul_I]; linear_combination h
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hrect, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]

/-- Cauchy integral of `g w / (w - p)` around a rectangle not containing `p` is zero. -/
theorem rectBoundaryIntegral_div_sub_of_not_mem {a b c d : ℝ} {p : ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hp : p ∉ uIcc a b ×ℂ uIcc c d) :
    rectBoundaryIntegral a b c d (fun w ↦ g w / (w - p)) = 0 :=
  rectBoundaryIntegral_eq_zero_of_differentiableOn <|
    hg.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const _))
      fun _w hw hsub ↦ hp (sub_eq_zero.mp hsub ▸ hw)

/-- Exact partial-fraction identity for the Brézin–Hikami Lagrange factor:
`(w - z)⁻¹ * ∏ m, (z - a m) / (w - a m) = (w - z)⁻¹ - ∑ j, bhLagrange a j z * (w - a j)⁻¹`. -/
theorem inv_sub_mul_prod_div_eq_sub_sum_bhLagrange {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {w z : ℂ} (hwz : w ≠ z) (hwa : ∀ j : Fin N, w ≠ (a j : ℂ)) :
    (w - z)⁻¹ * (∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ))) =
      (w - z)⁻¹ - ∑ j : Fin N, bhLagrange a j z * (w - (a j : ℂ))⁻¹ := by
  let P : ℂ[X] := ∏ m : Fin N, (Polynomial.X - Polynomial.C (a m : ℂ))
  let R : ℂ[X] := ∑ j : Fin N, Polynomial.C (bhLagrange a j z) *
    ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a m : ℂ))
  let D : ℂ[X] := P - Polynomial.C (P.eval z) - (Polynomial.X - Polynomial.C z) * R
  have hP_eval (x : ℂ) : P.eval x = ∏ m : Fin N, (x - (a m : ℂ)) := by
    simp [P, Polynomial.eval_prod]
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hR_eval (x : ℂ) : R.eval x = ∑ j : Fin N, bhLagrange a j z *
      ∏ m ∈ Finset.univ.erase j, (x - (a m : ℂ)) := by
    simp [R, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hR_deg : R.natDegree ≤ N - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Polynomial.natDegree_X_sub_C_le _).trans <| by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hR_lead : R.coeff (N - 1) = 1 := by
    have heq : R.coeff (N - 1) = ∑ j : Fin N, bhLagrange a j z := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Polynomial.coeff_C_mul]
      have hm : (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a m : ℂ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hd : (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a m : ℂ))).natDegree =
          N - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      rw [← hd, hm.coeff_natDegree, mul_one]
    rw [heq, sum_bhLagrange_eq_one hN ha z]
  have hXR_deg : ((Polynomial.X - Polynomial.C z) * R).natDegree ≤ N := by
    refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X_sub_C]; omega
  have hXR_coeffN : ((Polynomial.X - Polynomial.C z) * R).coeff N = 1 := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX : (Polynomial.X * R).coeff N = R.coeff (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      exact Polynomial.coeff_X_mul R (N - 1)
    rw [hX, hR_lead, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hD_deg : D.natDegree < N := by
    have hle : D.natDegree ≤ N :=
      (Polynomial.natDegree_sub_le _ _).trans <| max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hP_deg.le (by simp))) hXR_deg
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hcoeff : D.coeff N = 0 := by
      simp only [D, Polynomial.coeff_sub, Polynomial.coeff_C, hN.ne', ↓reduceIte, sub_zero]
      rw [← hP_deg, hP_monic.coeff_natDegree, hP_deg, hXR_coeffN, sub_self]
    have hne0 : D ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hEq; omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (by rw [Polynomial.leadingCoeff, hEq, hcoeff])
  have hD_zero : D = 0 := by
    by_contra hne
    have hroots : (Finset.univ.image (fun j : Fin N ↦ (a j : ℂ))) ⊆ D.roots.toFinset := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        hP_eval, hR_eval]
      have hPk : (∏ m : Fin N, ((a k : ℂ) - (a m : ℂ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
      have hRk : (∑ j : Fin N, bhLagrange a j z *
          ∏ m ∈ Finset.univ.erase j, ((a k : ℂ) - (a m : ℂ))) =
          ∏ m ∈ Finset.univ.erase k, (z - (a m : ℂ)) := by
        rw [Finset.sum_eq_single k]
        · rw [bhLagrange_def, Finset.prod_div_distrib]
          have hden : (∏ m ∈ Finset.univ.erase k, ((a k : ℂ) - (a m : ℂ))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun m hm ↦ sub_ne_zero.mpr <|
              Complex.ofReal_injective.ne fun heq ↦ Finset.ne_of_mem_erase hm (ha heq.symm)
          exact div_mul_cancel₀ _ hden
        · intro j _ hjk
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self _),
            mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hPk, zero_sub, hRk, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring
    have hcard : (Finset.univ.image (fun j : Fin N ↦ (a j : ℂ))).card ≤ D.natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D))
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ha (Complex.ofReal_injective h)),
      Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hev := congrArg (Polynomial.eval w) hD_zero
  simp only [D, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, hP_eval, hR_eval, sub_eq_zero] at hev
  have hPw_ne : (∏ m : Fin N, (w - (a m : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hwa j)
  have hwz_ne : w - z ≠ 0 := sub_ne_zero.mpr hwz
  have hsum_eq : (∑ j : Fin N, bhLagrange a j z * (w - (a j : ℂ))⁻¹) =
      (∑ j : Fin N, bhLagrange a j z * ∏ m ∈ Finset.univ.erase j, (w - (a m : ℂ))) /
        (∏ m : Fin N, (w - (a m : ℂ))) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ w - (a m : ℂ)) (Finset.mem_univ j)]
    have hj_ne : w - (a j : ℂ) ≠ 0 := sub_ne_zero.mpr (hwa j)
    have herase_ne : (∏ m ∈ Finset.univ.erase j, (w - (a m : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ sub_ne_zero.mpr (hwa m)
    field_simp [hj_ne, herase_ne]
  rw [Finset.prod_div_distrib, hsum_eq]
  apply mul_left_cancel₀ (mul_ne_zero hwz_ne hPw_ne)
  calc (w - z) * (∏ m : Fin N, (w - (a m : ℂ))) *
        ((w - z)⁻¹ * ((∏ m : Fin N, (z - (a m : ℂ))) / (∏ m : Fin N, (w - (a m : ℂ)))))
      = ∏ m : Fin N, (z - (a m : ℂ)) := by field_simp [hwz_ne, hPw_ne]
    _ = (∏ m : Fin N, (w - (a m : ℂ))) - (w - z) * (∑ j : Fin N, bhLagrange a j z *
          ∏ m ∈ Finset.univ.erase j, (w - (a m : ℂ))) := by linear_combination -hev
    _ = (w - z) * (∏ m : Fin N, (w - (a m : ℂ))) *
          ((w - z)⁻¹ - (∑ j : Fin N, bhLagrange a j z *
            ∏ m ∈ Finset.univ.erase j, (w - (a m : ℂ))) / (∏ m : Fin N, (w - (a m : ℂ)))) := by
        field_simp [hwz_ne, hPw_ne]

private lemma exists_slab_mem {M : ℕ} (hM : 0 < M) {xGrid : Fin (M + 1) → ℝ}
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (xGrid 0) (xGrid (Fin.last M))) :
    ∃ m : Fin M, x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) := by
  induction M with
  | zero => exact (lt_irrefl 0 hM).elim
  | succ k ih =>
    rcases k with _ | k'
    · exact ⟨0, hx₀⟩
    · by_cases hle : x₀ ≤ xGrid (Fin.last (k' + 1)).castSucc
      · obtain ⟨m, hm⟩ := ih (Nat.succ_pos k') (xGrid := fun i ↦ xGrid i.castSucc) ⟨hx₀.1, hle⟩
        exact ⟨m.castSucc, hm⟩
      · exact ⟨Fin.last (k' + 1), ⟨le_of_not_ge hle, hx₀.2⟩⟩

private lemma differentiableAt_lagrange_integrand {N : ℕ} {a : Fin N → ℝ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {w z : ℂ} (hwz : w ≠ z) (hwa : ∀ j : Fin N, w ≠ (a j : ℂ)) :
    DifferentiableAt ℂ
      (fun w ↦ g w / (w - z) * ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ))) w := by
  have hprod : DifferentiableAt ℂ (fun w ↦ ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ))) w := by
    have h := DifferentiableAt.finsetProd (u := Finset.univ)
      (f := fun (m : Fin N) (w : ℂ) ↦ (z - (a m : ℂ)) / (w - (a m : ℂ))) fun m _ ↦
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr (hwa m))
    convert h using 1; ext q; simp [Finset.prod_apply]
  exact ((hg w).div (differentiableAt_id.sub (differentiableAt_const _))
    (sub_ne_zero.mpr hwz)).mul hprod

private lemma continuous_lagrange_vert {N : ℕ} {a : Fin N → ℝ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {xE x₀ y : ℝ} (hne_x : xE ≠ x₀) (hne_a : ∀ j : Fin N, xE ≠ a j) :
    Continuous (fun y' : ℝ ↦ g ⟨xE, y'⟩ / ((⟨xE, y'⟩ : ℂ) - (⟨x₀, y⟩ : ℂ)) *
      ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / ((⟨xE, y'⟩ : ℂ) - (a m : ℂ))) :=
  ((hg.continuous.comp (continuous_mk_right xE)).div
    ((continuous_mk_right xE).sub continuous_const)
    fun _ h ↦ hne_x (congrArg Complex.re (sub_eq_zero.mp h))).mul
    (continuous_finsetProd _ fun m _ ↦ continuous_const.div
      ((continuous_mk_right xE).sub continuous_const)
      fun _ h ↦ hne_a m (congrArg Complex.re (sub_eq_zero.mp h)))

private lemma rectBoundaryIntegral_lagrange_residue {N : ℕ} (hN : 0 < N)
    {a : Fin N → ℝ} (ha : Function.Injective a) {A B Y : ℝ} (hY : 0 < Y)
    (ha_in : ∀ j : Fin N, A < a j ∧ a j < B) {x₀ y : ℝ} (hx₀ : A < x₀ ∧ x₀ < B)
    (hy_ne : |y| ≠ Y) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        rectBoundaryIntegral A B (-Y) Y (fun w ↦
          g w / (w - (⟨x₀, y⟩ : ℂ)) *
            ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / (w - (a m : ℂ))) =
      (if |y| < Y then g ⟨x₀, y⟩ else 0) -
        ∑ j : Fin N, g (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩ := by
  let z : ℂ := ⟨x₀, y⟩
  have hsplit (w : ℂ) (hwz : w ≠ z) (hwa : ∀ j : Fin N, w ≠ (a j : ℂ)) :
      g w / (w - z) * ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ)) =
        g w / (w - z) - ∑ j : Fin N, bhLagrange a j z * (g w / (w - (a j : ℂ))) := by
    have := congrArg (g w * ·) (inv_sub_mul_prod_div_eq_sub_sum_bhLagrange hN ha hwz hwa)
    simp only [mul_sub, Finset.mul_sum] at this
    calc g w / (w - z) * ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ))
        = g w * ((w - z)⁻¹ * ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ))) := by
            rw [div_eq_mul_inv]; ring
      _ = g w * (w - z)⁻¹ - ∑ j : Fin N, g w * (bhLagrange a j z * (w - (a j : ℂ))⁻¹) := this
      _ = _ := by
            rw [div_eq_mul_inv]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  have hne_z_b : ∀ x ∈ uIcc A B, (⟨x, -Y⟩ : ℂ) ≠ z := fun _ _ h ↦
    hy_ne (by have hi := congrArg Complex.im h; dsimp [z] at hi; rw [← hi, abs_neg, abs_of_pos hY])
  have hne_z_t : ∀ x ∈ uIcc A B, (⟨x, Y⟩ : ℂ) ≠ z := fun _ _ h ↦
    hy_ne (by have hi := congrArg Complex.im h; dsimp [z] at hi; rw [← hi, abs_of_pos hY])
  have hne_z_R : ∀ y' ∈ uIcc (-Y) Y, (⟨B, y'⟩ : ℂ) ≠ z := fun _ _ h ↦ hx₀.2.ne' (congrArg re h)
  have hne_z_L : ∀ y' ∈ uIcc (-Y) Y, (⟨A, y'⟩ : ℂ) ≠ z := fun _ _ h ↦ hx₀.1.ne (congrArg re h)
  have hne_a_b : ∀ x ∈ uIcc A B, ∀ j : Fin N, (⟨x, -Y⟩ : ℂ) ≠ (a j : ℂ) :=
    fun _ _ j h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hne_a_t : ∀ x ∈ uIcc A B, ∀ j : Fin N, (⟨x, Y⟩ : ℂ) ≠ (a j : ℂ) :=
    fun _ _ j h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hne_a_R : ∀ y' ∈ uIcc (-Y) Y, ∀ j : Fin N, (⟨B, y'⟩ : ℂ) ≠ (a j : ℂ) :=
    fun _ _ j h ↦ (ha_in j).2.ne' (congrArg Complex.re h)
  have hne_a_L : ∀ y' ∈ uIcc (-Y) Y, ∀ j : Fin N, (⟨A, y'⟩ : ℂ) ≠ (a j : ℂ) :=
    fun _ _ j h ↦ (ha_in j).1.ne (congrArg Complex.re h)
  have hcongr := rectBoundaryIntegral_congr
    (F := fun w ↦ g w / (w - z) * ∏ m : Fin N, (z - (a m : ℂ)) / (w - (a m : ℂ)))
    (G := fun w ↦ g w / (w - z) - ∑ j : Fin N, bhLagrange a j z * (g w / (w - (a j : ℂ))))
    (fun x hx ↦ hsplit _ (hne_z_b x hx) (hne_a_b x hx))
    (fun x hx ↦ hsplit _ (hne_z_t x hx) (hne_a_t x hx))
    (fun y' hy' ↦ hsplit _ (hne_z_R y' hy') (hne_a_R y' hy'))
    (fun y' hy' ↦ hsplit _ (hne_z_L y' hy') (hne_a_L y' hy'))
  have hint_h (p : ℂ) (y' : ℝ) (hne : ∀ x ∈ uIcc A B, (⟨x, y'⟩ : ℂ) ≠ p) :
      IntervalIntegrable (fun x ↦ g ⟨x, y'⟩ / (⟨x, y'⟩ - p)) volume A B :=
    ((hg.continuous.comp (continuous_mk_left y')).continuousOn.div
      ((continuous_mk_left y').sub continuous_const).continuousOn
      fun x hx ↦ sub_ne_zero.mpr (hne x hx)).intervalIntegrable
  have hint_v (p : ℂ) (x' : ℝ) (hne : ∀ y' ∈ uIcc (-Y) Y, (⟨x', y'⟩ : ℂ) ≠ p) :
      IntervalIntegrable (fun y' ↦ g ⟨x', y'⟩ / (⟨x', y'⟩ - p)) volume (-Y) Y :=
    ((hg.continuous.comp (continuous_mk_right x')).continuousOn.div
      ((continuous_mk_right x').sub continuous_const).continuousOn
      fun y' hy' ↦ sub_ne_zero.mpr (hne y' hy')).intervalIntegrable
  have hsum_h (y' : ℝ) (hne : ∀ x ∈ uIcc A B, ∀ j : Fin N, (⟨x, y'⟩ : ℂ) ≠ (a j : ℂ)) :
      IntervalIntegrable (fun x ↦ ∑ j : Fin N, bhLagrange a j z * (g ⟨x, y'⟩ / (⟨x, y'⟩ - a j)))
        volume A B := by
    have h := IntervalIntegrable.sum Finset.univ fun j _ ↦
      (hint_h (a j : ℂ) y' fun x hx ↦ hne x hx j).const_mul (bhLagrange a j z)
    convert h using 1; ext x; simp [Finset.sum_apply]
  have hsum_v (x' : ℝ) (hne : ∀ y' ∈ uIcc (-Y) Y, ∀ j : Fin N, (⟨x', y'⟩ : ℂ) ≠ (a j : ℂ)) :
      IntervalIntegrable (fun y' ↦ ∑ j : Fin N, bhLagrange a j z * (g ⟨x', y'⟩ / (⟨x', y'⟩ - a j)))
        volume (-Y) Y := by
    have h := IntervalIntegrable.sum Finset.univ fun j _ ↦
      (hint_v (a j : ℂ) x' fun y' hy' ↦ hne y' hy' j).const_mul (bhLagrange a j z)
    convert h using 1; ext y'; simp [Finset.sum_apply]
  rw [hcongr,
    rectBoundaryIntegral_sub (hint_h z (-Y) hne_z_b) (hsum_h (-Y) hne_a_b)
      (hint_h z Y hne_z_t) (hsum_h Y hne_a_t) (hint_v z B hne_z_R) (hsum_v B hne_a_R)
      (hint_v z A hne_z_L) (hsum_v A hne_a_L),
    rectBoundaryIntegral_finset_sum Finset.univ _
      (fun j _ ↦ (hint_h (a j : ℂ) (-Y) fun x hx ↦ hne_a_b x hx j).const_mul _)
      (fun j _ ↦ (hint_h (a j : ℂ) Y fun x hx ↦ hne_a_t x hx j).const_mul _)
      (fun j _ ↦ (hint_v (a j : ℂ) B fun y' hy' ↦ hne_a_R y' hy' j).const_mul _)
      (fun j _ ↦ (hint_v (a j : ℂ) A fun y' hy' ↦ hne_a_L y' hy' j).const_mul _),
    mul_sub, Finset.mul_sum]
  congr 1
  · split_ifs with hlt
    · exact rectBoundaryIntegral_div_sub_of_mem hg hx₀ (abs_lt.mp hlt)
    · have hgt : Y < |y| := lt_of_le_of_ne (not_lt.mp hlt) hy_ne.symm
      have hz_out : z ∉ uIcc A B ×ℂ uIcc (-Y) Y := fun hz ↦ by
        have hyI : y ∈ Icc (-Y) Y := by simpa [z, uIcc_of_le (by linarith : -Y ≤ Y)] using hz.2
        linarith [abs_le.mpr hyI]
      rw [rectBoundaryIntegral_div_sub_of_not_mem hg hz_out, mul_zero]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rectBoundaryIntegral_const_mul, mul_left_comm,
      rectBoundaryIntegral_div_sub_of_mem hg (by simpa using ha_in j) (by simp [hY]), mul_comm]

private lemma staircaseBoundaryIntegral_lagrange_eq_rect {N M : ℕ} (hM : 0 < M)
    {a : Fin N → ℝ} {xGrid : Fin (M + 1) → ℝ} {h : Fin M → ℝ} (Y : ℝ) {x₀ y : ℝ}
    (ha_in : ∀ j : Fin N, xGrid 0 < a j ∧ a j < xGrid (Fin.last M))
    (hx₀ : xGrid 0 < x₀ ∧ x₀ < xGrid (Fin.last M)) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (htop_z : ∀ m : Fin M, (⟨x₀, y⟩ : ℂ) ∉ uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (h m) Y)
    (htop_a : ∀ m : Fin M, ∀ j : Fin N,
      (a j : ℂ) ∉ uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (h m) Y)
    (hbot_z : ∀ m : Fin M,
      (⟨x₀, y⟩ : ℂ) ∉ uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (-Y) (-h m))
    (hbot_a : ∀ m : Fin M, ∀ j : Fin N,
      (a j : ℂ) ∉ uIcc (xGrid m.castSucc) (xGrid m.succ) ×ℂ uIcc (-Y) (-h m)) :
    staircaseBoundaryIntegral xGrid h (fun w ↦ g w / (w - (⟨x₀, y⟩ : ℂ)) *
        ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / (w - (a m : ℂ))) =
      rectBoundaryIntegral (xGrid 0) (xGrid (Fin.last M)) (-Y) Y (fun w ↦
        g w / (w - (⟨x₀, y⟩ : ℂ)) *
          ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / (w - (a m : ℂ))) :=
  staircaseBoundaryIntegral_eq_rectBoundaryIntegral hM
    (fun m w hw ↦ (differentiableAt_lagrange_integrand hg
      (fun hEq ↦ htop_z m (by rwa [← hEq]))
      (fun j hEq ↦ htop_a m j (by rwa [← hEq]))).differentiableWithinAt)
    (fun m w hw ↦ (differentiableAt_lagrange_integrand hg
      (fun hEq ↦ hbot_z m (by rwa [← hEq]))
      (fun j hEq ↦ hbot_a m j (by rwa [← hEq]))).differentiableWithinAt)
    (continuous_lagrange_vert hg hx₀.2.ne' (fun j ↦ (ha_in j).2.ne')).continuousOn
    (continuous_lagrange_vert hg hx₀.1.ne (fun j ↦ (ha_in j).1.ne)).continuousOn

/-- **Outer staircase residue evaluation**: for any entire `g : ℂ → ℂ`, injective real spectrum `a`
inside `(xGrid 0, xGrid (Fin.last M))`, and `z = ⟨x₀, y⟩` with `|y| ≤ y₀`, the outer staircase
encloses `z` and every `a j`. -/
theorem staircaseBoundaryIntegral_outer_residue {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    {xGrid : Fin (M + 1) → ℝ} (hxGrid : StrictMono xGrid)
    {hOut : Fin M → ℝ} (hhOut_pos : ∀ m : Fin M, 0 < hOut m)
    (ha_in : ∀ j : Fin N, xGrid 0 < a j ∧ a j < xGrid (Fin.last M))
    {x₀ y₀ y : ℝ} (hx₀ : xGrid 0 < x₀ ∧ x₀ < xGrid (Fin.last M))
    (hhOut_y₀ : ∀ m : Fin M, x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → y₀ < hOut m)
    (hy : |y| ≤ y₀) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        staircaseBoundaryIntegral xGrid hOut (fun w ↦ g w / (w - (⟨x₀, y⟩ : ℂ)) *
            ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / (w - (a m : ℂ))) =
      g ⟨x₀, y⟩ - ∑ j : Fin N, g (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩ := by
  let H : ℝ := max (y₀ + 1) ((Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ hOut) + 1)
  have hH_gt (m : Fin M) : hOut m < H := by
    have h1 := Finset.le_sup' hOut (Finset.mem_univ m)
    have h2 : (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ hOut) + 1 ≤ H := le_max_right _ _
    linarith
  have hH_y₀ : y₀ < H := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hxM (m : Fin M) (h : x₀ ∈ uIcc (xGrid m.castSucc) (xGrid m.succ)) :
      x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) := by
    simpa [uIcc_of_le (hxGrid (Fin.castSucc_lt_succ (i := m))).le] using h
  rw [staircaseBoundaryIntegral_lagrange_eq_rect hM H ha_in hx₀ hg
    (fun m hw ↦ by
      have hyI : y ∈ Icc (hOut m) H := by simpa [uIcc_of_le (hH_gt m).le] using hw.2
      linarith [hhOut_y₀ m (hxM m hw.1), le_abs_self y, hyI.1])
    (fun m _ hw ↦ by
      have hyI : (0 : ℝ) ∈ Icc (hOut m) H := by simpa [uIcc_of_le (hH_gt m).le] using hw.2
      linarith [hhOut_pos m, hyI.1])
    (fun m hw ↦ by
      have hyI : y ∈ Icc (-H) (-hOut m) := by
        simpa [uIcc_of_le (neg_le_neg (hH_gt m).le)] using hw.2
      linarith [hhOut_y₀ m (hxM m hw.1), neg_le_abs y, hyI.2])
    (fun m _ hw ↦ by
      have hyI : (0 : ℝ) ∈ Icc (-H) (-hOut m) := by
        simpa [uIcc_of_le (neg_le_neg (hH_gt m).le)] using hw.2
      linarith [hhOut_pos m, hyI.2]),
    rectBoundaryIntegral_lagrange_residue hN ha (lt_trans (hhOut_pos ⟨0, hM⟩) (hH_gt ⟨0, hM⟩))
      ha_in hx₀ (lt_of_le_of_lt hy hH_y₀).ne hg]
  simp [lt_of_le_of_lt hy hH_y₀]

/-- **Inner staircase residue evaluation**: for any entire `g : ℂ → ℂ`, injective real spectrum `a`
inside `(xGrid 0, xGrid (Fin.last M))`, and `z = ⟨x₀, y⟩` with `y₀ ≤ |y|`, the inner staircase
encloses every `a j` while excluding `z`. -/
theorem staircaseBoundaryIntegral_inner_residue {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    {xGrid : Fin (M + 1) → ℝ} (hxGrid : StrictMono xGrid)
    {hIn : Fin M → ℝ} (hhIn_pos : ∀ m : Fin M, 0 < hIn m)
    (ha_in : ∀ j : Fin N, xGrid 0 < a j ∧ a j < xGrid (Fin.last M))
    {x₀ y₀ y : ℝ} (hx₀ : xGrid 0 < x₀ ∧ x₀ < xGrid (Fin.last M))
    (hhIn_y₀ : ∀ m : Fin M, x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → hIn m < y₀)
    (hy : y₀ ≤ |y|) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        staircaseBoundaryIntegral xGrid hIn (fun w ↦ g w / (w - (⟨x₀, y⟩ : ℂ)) *
            ∏ m : Fin N, ((⟨x₀, y⟩ : ℂ) - (a m : ℂ)) / (w - (a m : ℂ))) =
      -∑ j : Fin N, g (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩ := by
  let hMin : ℝ := (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ hIn) / 2
  have hhMin_pos : 0 < hMin := by
    have hinf := (Finset.lt_inf'_iff ⟨⟨0, hM⟩, Finset.mem_univ _⟩).mpr fun m _ ↦ hhIn_pos m
    dsimp only [hMin]; linarith
  have hhMin_lt (m : Fin M) : hMin < hIn m := by
    have hle := Finset.inf'_le hIn (Finset.mem_univ m); dsimp only [hMin]; linarith [hhIn_pos m]
  have hhMin_lt_y₀ : hMin < y₀ := by
    obtain ⟨m₀, hm₀⟩ := exists_slab_mem hM ⟨hx₀.1.le, hx₀.2.le⟩
    exact (hhMin_lt m₀).trans (hhIn_y₀ m₀ hm₀)
  have hgt : hMin < |y| := lt_of_lt_of_le hhMin_lt_y₀ hy
  have hxM (m : Fin M) (h : x₀ ∈ uIcc (xGrid m.castSucc) (xGrid m.succ)) :
      x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) := by
    simpa [uIcc_of_le (hxGrid (Fin.castSucc_lt_succ (i := m))).le] using h
  rw [staircaseBoundaryIntegral_lagrange_eq_rect hM hMin ha_in hx₀ hg
    (fun m hw ↦ by
      have hyI : y ∈ Icc hMin (hIn m) := by simpa [uIcc_of_ge (hhMin_lt m).le] using hw.2
      have habs : |y| = y := abs_of_pos (lt_of_lt_of_le hhMin_pos hyI.1)
      linarith [hhIn_y₀ m (hxM m hw.1), hyI.2])
    (fun m _ hw ↦ by
      have hyI : (0 : ℝ) ∈ Icc hMin (hIn m) := by simpa [uIcc_of_ge (hhMin_lt m).le] using hw.2
      linarith [hyI.1])
    (fun m hw ↦ by
      have hyI : y ∈ Icc (-hIn m) (-hMin) := by
        simpa [uIcc_of_ge (neg_le_neg (hhMin_lt m).le)] using hw.2
      have habs : |y| = -y := abs_of_neg (lt_of_le_of_lt hyI.2 (neg_lt_zero.mpr hhMin_pos))
      linarith [hhIn_y₀ m (hxM m hw.1), hyI.1])
    (fun m _ hw ↦ by
      have hyI : (0 : ℝ) ∈ Icc (-hIn m) (-hMin) := by
        simpa [uIcc_of_ge (neg_le_neg (hhMin_lt m).le)] using hw.2
      linarith [hyI.2]),
    rectBoundaryIntegral_lagrange_residue hN ha hhMin_pos ha_in hx₀ hgt.ne' hg]
  simp [not_lt.mpr hgt.le]

end CauchyResidues

/-! ### Vertical contour shift for `bhPsi` and exponential gauge conjugation -/

section VerticalShiftAndGauge

private lemma exists_poly_bound_bhLagrange {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖bhLagrange a j z‖ ≤ C * (1 + ‖z‖) ^ N := by
  let C : ℝ := ∏ m ∈ Finset.univ.erase j, (1 + |a m|) / |a j - a m|
  refine ⟨C, Finset.prod_nonneg fun m _ ↦ div_nonneg (by positivity) (abs_nonneg _), fun z ↦ ?_⟩
  rw [bhLagrange_def, norm_prod]
  have hterm (m : Fin N) :
      ‖(z - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))‖ ≤
        ((1 + |a m|) / |a j - a m|) * (1 + ‖z‖) := by
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm,
      ← mul_div_assoc]
    have hnum : ‖z - (a m : ℂ)‖ ≤ (1 + |a m|) * (1 + ‖z‖) := by
      have h1 : ‖z - (a m : ℂ)‖ ≤ ‖z‖ + |a m| :=
        (norm_sub_le _ _).trans (by simp [Complex.norm_real])
      nlinarith [norm_nonneg z, abs_nonneg (a m)]
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  have hprod : (∏ m ∈ Finset.univ.erase j, ‖(z - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))‖) ≤
      ∏ m ∈ Finset.univ.erase j, (((1 + |a m|) / |a j - a m|) * (1 + ‖z‖)) := by
    gcongr with m _; exact hterm m
  refine hprod.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) ((Finset.card_erase_le).trans (by simp)))
    (Finset.prod_nonneg fun m _ ↦ div_nonneg (by positivity) (abs_nonneg _))

private lemma integrable_poly_exp_sq {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ d * Real.exp (-c * y ^ 2)) volume := by
  let v : ℝ≥0 := ⟨(2 * c)⁻¹, by positivity⟩
  have hv : v ≠ 0 := fun h ↦ (by positivity : (0 : ℝ) < (2 * c)⁻¹).ne' (congrArg NNReal.toReal h)
  have hv_val : (v : ℝ) = (2 * c)⁻¹ := rfl
  have hmem : MemLp (fun u : ℝ ↦ 1 + |u|) (d : ℝ≥0) (gaussianReal 0 v) :=
    (memLp_const 1).add (memLp_id_gaussianReal (d : ℝ≥0)).norm
  have h1 : Integrable (fun u : ℝ ↦ (1 + |u|) ^ d) (gaussianReal 0 v) :=
    hmem.integrable_norm_rpow'.congr (ae_of_all _ fun u ↦ by
      dsimp only
      rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)])
  have hpdf := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp h1
  have hconst : 0 < Real.sqrt (2 * Real.pi * (2 * c)⁻¹) := by positivity
  refine (hpdf.const_mul (Real.sqrt (2 * Real.pi * (2 * c)⁻¹))).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [smul_eq_mul]; rw [gaussianPDFReal_def, hv_val]; dsimp only
  have hexp : -((y - 0) ^ 2) / (2 * (2 * c)⁻¹) = -c * y ^ 2 := by field_simp [hc.ne']; ring
  rw [hexp]; field_simp [hconst.ne']

private lemma differentiable_bhLagrange {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    Differentiable ℂ (fun z : ℂ ↦ bhLagrange a j z) := by
  have h := Differentiable.finsetProd (u := Finset.univ.erase j)
    (f := fun (m : Fin N) (z : ℂ) ↦ (z - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) fun _ _ ↦
    (differentiable_id.sub (differentiable_const _)).div_const _
  convert h using 1; ext z; simp [bhLagrange_def, Finset.prod_apply]

private lemma re_ofReal_mul_sq_sub (c x y v : ℝ) :
    ((c : ℂ) * ((⟨x, y⟩ : ℂ) - (v : ℂ)) ^ 2).re = c * ((x - v) ^ 2 - y ^ 2) := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]; ring

private lemma integrable_bhLagrange_mul_exp {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (x₀ v : ℝ) :
    Integrable (fun y : ℝ ↦ bhLagrange a j ⟨x₀, y⟩ *
      Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((⟨x₀, y⟩ : ℂ) - (v : ℂ)) ^ 2)) volume := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < (N : ℝ) / (2 * t) := by positivity
  obtain ⟨C, hC_nn, hC⟩ := exists_poly_bound_bhLagrange a j
  let B : ℝ := C * (1 + |x₀|) ^ N * Real.exp ((N : ℝ) / (2 * t) * (x₀ - v) ^ 2)
  have hcont : Continuous (fun y : ℝ ↦ bhLagrange a j ⟨x₀, y⟩ *
      Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((⟨x₀, y⟩ : ℂ) - (v : ℂ)) ^ 2)) :=
    ((differentiable_bhLagrange a j).continuous.comp (continuous_mk_right x₀)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (((continuous_mk_right x₀).sub continuous_const).pow 2)))
  refine ((integrable_poly_exp_sq hc N).const_mul B).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Complex.norm_exp,
    show (N : ℂ) / (2 * (t : ℂ)) = (((N : ℝ) / (2 * t) : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul_sq_sub, mul_sub, sub_eq_add_neg, Real.exp_add]
  have hnorm_z : 1 + ‖(⟨x₀, y⟩ : ℂ)‖ ≤ (1 + |x₀|) * (1 + |y|) := by
    have h1 : ‖(⟨x₀, y⟩ : ℂ)‖ ≤ |x₀| + |y| := by
      simpa only [complex_mk_eq_add_mul_I, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_I, mul_one] using norm_add_le (x₀ : ℂ) ((y : ℂ) * Complex.I)
    nlinarith [abs_nonneg x₀, abs_nonneg y]
  have h1 := (hC ⟨x₀, y⟩).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hnorm_z N) hC_nn)
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by
    simp only [B, mul_pow, neg_mul]; ring)

/-- Vertical contour shift for `bhPsi`: shifting the line of integration from `Re z = v` to
`Re z = x₀` leaves `bhPsi a t j v` unchanged. -/
theorem bhPsi_eq_vertical_shift {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (x₀ v : ℝ) :
    (bhPsi a t j v : ℂ) =
      ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ : ℂ) *
        ∫ y : ℝ, bhLagrange a j ⟨x₀, y⟩ *
          Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((⟨x₀, y⟩ : ℂ) - (v : ℂ)) ^ 2) := by
  rw [← bhPsi_ofReal]; congr 1
  let H : ℂ → ℂ := fun z ↦ bhLagrange a j z *
    Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * (z - (v : ℂ)) ^ 2)
  have hH_diff : Differentiable ℂ H :=
    (differentiable_bhLagrange a j).mul <| Complex.differentiable_exp.comp
      ((differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow 2))
  have hline_v : (fun y : ℝ ↦ bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
      ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ)) = fun y : ℝ ↦ H ⟨v, y⟩ := by
    ext y; simp only [H, ← complex_mk_eq_add_mul_I]; congr 1; rw [Complex.ofReal_exp]; congr 1
    have hsub : (⟨v, y⟩ : ℂ) - (v : ℂ) = (y : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
    rw [hsub, mul_pow, Complex.I_sq]; push_cast; ring
  rw [hline_v]
  have hrect (R : ℝ) : rectBoundaryIntegral v x₀ (-R) R H = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiableOn hH_diff.differentiableOn
  have hhoriz_tendsto (s : ℝ) (hs : |s| = 1) :
      Tendsto (fun R : ℝ ↦ ∫ x in v..x₀, H ⟨x, s * R⟩) atTop (𝓝 0) := by
    obtain ⟨C, hC_nn, hC⟩ := exists_poly_bound_bhLagrange a j
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let c : ℝ := (N : ℝ) / (2 * t); have hc : 0 < c := by positivity
    let M₁ : ℝ := max |v| |x₀|; have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg v) (le_max_left _ _)
    let K : ℝ := |x₀ - v| * C * Real.exp (c * |x₀ - v| ^ 2); have hK_nn : 0 ≤ K := by positivity
    have hbd (R : ℝ) (hR : 0 ≤ R) :
        ‖∫ x in v..x₀, H ⟨x, s * R⟩‖ ≤ K * (1 + M₁ + R) ^ N * Real.exp (-c * R ^ 2) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          C * (1 + M₁ + R) ^ N * Real.exp (c * |x₀ - v| ^ 2) * Real.exp (-c * R ^ 2))
        fun x hxI ↦ ?_).trans_eq (by simp only [K]; ring)
      have hxC : x ∈ uIcc v x₀ := Ioc_subset_Icc_self hxI
      have hmin : -M₁ ≤ min v x₀ := le_min
        (by linarith [neg_abs_le v, le_max_left |v| |x₀|])
        (by linarith [neg_abs_le x₀, le_max_right |v| |x₀|])
      have habs_x : |x| ≤ M₁ := abs_le.mpr ⟨hmin.trans hxC.1, hxC.2.trans <|
        max_le ((le_abs_self v).trans (le_max_left _ _))
          ((le_abs_self x₀).trans (le_max_right _ _))⟩
      have hdiff_x : (x - v) ^ 2 ≤ |x₀ - v| ^ 2 := by
        have h1 : |x - v| ≤ |x₀ - v| := by
          rcases le_total v x₀ with h | h
          · rw [uIcc_of_le h] at hxC
            rw [abs_of_nonneg (sub_nonneg.mpr hxC.1), abs_of_nonneg (sub_nonneg.mpr h)]
            linarith [hxC.2]
          · rw [uIcc_of_ge h] at hxC
            rw [abs_of_nonpos (sub_nonpos.mpr hxC.2), abs_of_nonpos (sub_nonpos.mpr h)]
            linarith [hxC.1]
        simpa only [sq_abs] using sq_le_sq.mpr (by simpa only [abs_abs] using h1)
      have hnorm_z : ‖(⟨x, s * R⟩ : ℂ)‖ ≤ M₁ + R := by
        have h1 : ‖(⟨x, s * R⟩ : ℂ)‖ ≤ |x| + |s| * |R| := by
          simpa only [complex_mk_eq_add_mul_I, Complex.norm_real, Real.norm_eq_abs, norm_mul,
            Complex.norm_I, mul_one] using norm_add_le (x : ℂ) (((s * R : ℝ) : ℂ) * Complex.I)
        rw [hs, one_mul, abs_of_nonneg hR] at h1; linarith
      have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      rw [norm_mul, Complex.norm_exp,
        show (N : ℂ) / (2 * (t : ℂ)) = (c : ℂ) by simp only [c]; push_cast; ring,
        re_ofReal_mul_sq_sub,
        show c * ((x - v) ^ 2 - (s * R) ^ 2) = c * (x - v) ^ 2 + -c * R ^ 2 by
          linear_combination -c * R ^ 2 * hs2, Real.exp_add]
      have hL_le : ‖bhLagrange a j ⟨x, s * R⟩‖ ≤ C * (1 + M₁ + R) ^ N :=
        (hC _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) N) hC_nn)
      have hexp_le : Real.exp (c * (x - v) ^ 2) * Real.exp (-c * R ^ 2) ≤
          Real.exp (c * |x₀ - v| ^ 2) * Real.exp (-c * R ^ 2) :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff_x hc.le)) (Real.exp_pos _).le
      exact (mul_le_mul hL_le hexp_le (by positivity) (by positivity)).trans_eq (by ring)
    have hzero_lim : Tendsto (fun R : ℝ ↦ K * (1 + M₁ + R) ^ N * Real.exp (-c * R ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ (R ^ N : ℝ) * Real.exp (-c * R)) atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
          (tendsto_id.const_mul_atTop hc)
        have heq : (fun R : ℝ ↦ (R ^ N : ℝ) * Real.exp (-c * R)) =
            fun R : ℝ ↦ (c ^ N)⁻¹ * ((c * R) ^ N * Real.exp (-(c * R))) := by
          ext R; rw [mul_pow, neg_mul]; field_simp [pow_ne_zero N hc.ne']
        rw [heq]; simpa using hcomp.const_mul (c ^ N)⁻¹
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ K * (2 ^ N : ℝ) * (R ^ N * Real.exp (-c * R)))
        ?_ (by simpa using h1.const_mul (K * 2 ^ N))
      filter_upwards [eventually_ge_atTop (max 1 (1 + M₁))] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hR2 : 1 + M₁ ≤ R := (le_max_right _ _).trans hR
      have hRsq : R ≤ R ^ 2 := by nlinarith
      have hexp : Real.exp (-c * R ^ 2) ≤ Real.exp (-c * R) := Real.exp_le_exp.mpr (by nlinarith)
      have hpow : (1 + M₁ + R) ^ N ≤ (2 * R) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow hK_nn)
        hexp (Real.exp_pos _).le (by positivity)).trans_eq (by rw [mul_pow]; ring)
    exact squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono hbd) hzero_lim
  have htop_lim : Tendsto (fun R : ℝ ↦ ∫ x in v..x₀, H ⟨x, R⟩) atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz_tendsto 1 (by norm_num)
  have hbot_lim : Tendsto (fun R : ℝ ↦ ∫ x in v..x₀, H ⟨x, -R⟩) atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhoriz_tendsto (-1) (by norm_num)
  have hv_lim := intervalIntegral_tendsto_integral (integrable_bhLagrange_mul_exp hN a ht j v v)
    tendsto_neg_atTop_atBot tendsto_id
  have hx₀_lim := intervalIntegral_tendsto_integral (integrable_bhLagrange_mul_exp hN a ht j x₀ v)
    tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ ↦ rectBoundaryIntegral v x₀ (-R) R H) atTop
      (𝓝 (Complex.I * (∫ y : ℝ, H ⟨x₀, y⟩) - Complex.I * (∫ y : ℝ, H ⟨v, y⟩))) := by
    simpa only [rectBoundaryIntegral_def, H, id_eq, zero_add, sub_zero] using
      ((hbot_lim.add (hx₀_lim.const_mul Complex.I)).sub htop_lim).sub (hv_lim.const_mul Complex.I)
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp <|
    tendsto_nhds_unique hlim (by simp_rw [hrect]; exact tendsto_const_nhds))).symm

/-- Positive exponential gauge factor conjugating the Brézin–Hikami kernel at `x₀`. -/
def bhGauge (N : ℕ) (E t x₀ u : ℝ) : ℝ :=
  Real.exp ((N : ℝ) / (2 * t) * (u - E) ^ 2 - (N : ℝ) / t * (u - E) * (x₀ - E))

theorem bhGauge_def (N : ℕ) (E t x₀ u : ℝ) :
    bhGauge N E t x₀ u =
      Real.exp ((N : ℝ) / (2 * t) * (u - E) ^ 2 - (N : ℝ) / t * (u - E) * (x₀ - E)) := by rfl

@[simp] theorem bhGauge_self (N : ℕ) (E t x₀ : ℝ) : bhGauge N E t x₀ E = 1 := by simp [bhGauge_def]
theorem bhGauge_pos (N : ℕ) (E t x₀ u : ℝ) : 0 < bhGauge N E t x₀ u := Real.exp_pos _

/-- Gauge-conjugated Brézin–Hikami kernel `G(u) G(v)⁻¹ K_N(u, v)`. -/
def bhKernelConj {N : ℕ} (a : Fin N → ℝ) (E t x₀ u v : ℝ) : ℝ :=
  bhGauge N E t x₀ u * (bhGauge N E t x₀ v)⁻¹ * brezinHikamiKernel a t u v

theorem bhKernelConj_def {N : ℕ} (a : Fin N → ℝ) (E t x₀ u v : ℝ) :
    bhKernelConj a E t x₀ u v =
      bhGauge N E t x₀ u * (bhGauge N E t x₀ v)⁻¹ * brezinHikamiKernel a t u v := by rfl

@[simp] theorem bhKernelConj_diag {N : ℕ} (a : Fin N → ℝ) (E t x₀ u : ℝ) :
    bhKernelConj a E t x₀ u u = brezinHikamiKernel a t u u := by
  rw [bhKernelConj_def, mul_inv_cancel₀ (bhGauge_pos N E t x₀ u).ne', one_mul]

/-- Gauge invariance of all `k × k` correlation determinants. -/
theorem det_bhKernelConj_eq {N k : ℕ} (a : Fin N → ℝ) (E t x₀ c : ℝ) (x : Fin k → ℝ) :
    (Matrix.of fun r s : Fin k ↦ c * bhKernelConj a E t x₀ (x r) (x s)).det =
      (Matrix.of fun r s : Fin k ↦ c * brezinHikamiKernel a t (x r) (x s)).det := by
  let d : Fin k → ℝ := fun r ↦ bhGauge N E t x₀ (x r)
  let dInv : Fin k → ℝ := fun r ↦ (bhGauge N E t x₀ (x r))⁻¹
  have hmat : (Matrix.of fun r s : Fin k ↦ c * bhKernelConj a E t x₀ (x r) (x s)) =
      Matrix.diagonal d *
        (Matrix.of fun r s : Fin k ↦ c * brezinHikamiKernel a t (x r) (x s)) *
      Matrix.diagonal dInv := by
    ext r s
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, bhKernelConj_def, d, dInv]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun r _ ↦ mul_inv_cancel₀ (bhGauge_pos N E t x₀ (x r)).ne', one_mul]

end VerticalShiftAndGauge

/-! ### Double-contour staircase representation and steepest-descent modulus formula -/

section DoubleContourRepresentation

/-- Double-contour integrand for the gauge-conjugated Brézin–Hikami kernel. -/
def bhIntegrand {N : ℕ} (a : Fin N → ℝ) (E t x₀ u v : ℝ) (w z : ℂ) : ℂ :=
  Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((z - (E : ℂ)) ^ 2 - (w - (E : ℂ)) ^ 2) +
      (N : ℂ) / (t : ℂ) * ((u - E : ℝ) * (w - (E : ℂ)) - (v - E : ℝ) * (z - (E : ℂ)) -
        ((u - v : ℝ) : ℂ) * ((x₀ - E : ℝ) : ℂ))) / (w - z) *
    ∏ j : Fin N, (z - (a j : ℂ)) / (w - (a j : ℂ))

theorem bhIntegrand_def {N : ℕ} (a : Fin N → ℝ) (E t x₀ u v : ℝ) (w z : ℂ) :
    bhIntegrand a E t x₀ u v w z =
      Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((z - (E : ℂ)) ^ 2 - (w - (E : ℂ)) ^ 2) +
          (N : ℂ) / (t : ℂ) * ((u - E : ℝ) * (w - (E : ℂ)) - (v - E : ℝ) * (z - (E : ℂ)) -
            ((u - v : ℝ) : ℂ) * ((x₀ - E : ℝ) : ℂ))) / (w - z) *
        ∏ j : Fin N, (z - (a j : ℂ)) / (w - (a j : ℂ)) := by rfl

private lemma integral_Icc_exp_mul_I (α y₀ : ℝ) (hy₀ : 0 < y₀) :
    ∫ y in Icc (-y₀) y₀, Complex.exp (((α * y : ℝ) : ℂ) * Complex.I) =
      ((if α = 0 then 2 * y₀ else 2 * Real.sin (α * y₀) / α : ℝ) : ℂ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -y₀ ≤ y₀)]
  by_cases hα : α = 0
  · subst hα; simp; ring
  · simp only [hα, ↓reduceIte]
    let P : ℝ → ℂ := fun y ↦ Complex.exp (((α * y : ℝ) : ℂ) * Complex.I) / ((α : ℂ) * Complex.I)
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hαI : (α : ℂ) * Complex.I ≠ 0 := mul_ne_zero hαC Complex.I_ne_zero
    have hderiv (y : ℝ) : HasDerivAt P (Complex.exp (((α * y : ℝ) : ℂ) * Complex.I)) y := by
      have harg : HasDerivAt (fun y : ℝ ↦ ((α * y : ℝ) : ℂ) * Complex.I)
          ((α : ℂ) * Complex.I) y := by
        have h1 : (fun y : ℝ ↦ ((α * y : ℝ) : ℂ) * Complex.I) =
            fun y : ℝ ↦ ((α : ℂ) * Complex.I) * (y : ℂ) := by ext y; push_cast; ring
        rw [h1]; simpa using ((hasDerivAt_id y).ofReal_comp).const_mul ((α : ℂ) * Complex.I)
      convert (harg.cexp).div_const ((α : ℂ) * Complex.I) using 1
      field_simp [hαC, Complex.I_ne_zero]
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (((α * y : ℝ) : ℂ) * Complex.I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      (hcont.intervalIntegrable (-y₀) y₀)]
    simp only [P]
    have hneg : -((α * y₀ : ℝ) : ℂ) * Complex.I = ((α * (-y₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsin : ((Real.sin (α * y₀) : ℝ) : ℂ) =
        (Complex.exp (((α * (-y₀) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((α * y₀ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin, hneg]
    rw [show ((2 * Real.sin (α * y₀) / α : ℝ) : ℂ) =
      2 * ((Real.sin (α * y₀) : ℝ) : ℂ) / (α : ℂ) by push_cast; rfl, hsin]
    field_simp [hαI, hαC, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring

/-- **Main Exact Double-Contour Staircase Representation** for the gauge-conjugated
Brézin–Hikami kernel: for any injective real spectrum `a : Fin N → ℝ` (`0 < N`), `t > 0`,
and symmetric outer/inner staircase contours enclosing `a` and separated at `(x₀, ±y₀)`,
`bhKernelConj a E t x₀ u v` equals the exact bulk sine kernel at density `N y₀ / (π t)` minus
the double-contour integral of `bhIntegrand` along `Re z = x₀` and the outer/inner staircases. -/
theorem bhKernelConj_eq_sine_sub_staircase {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {a : Fin N → ℝ} (ha : Function.Injective a) {t : ℝ} (ht : 0 < t)
    (E : ℝ) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    {xGrid : Fin (M + 1) → ℝ} (hxGrid : StrictMono xGrid)
    {hOut hIn : Fin M → ℝ}
    (ha_in : ∀ j : Fin N, xGrid 0 < a j ∧ a j < xGrid (Fin.last M))
    (hx₀ : xGrid 0 < x₀ ∧ x₀ < xGrid (Fin.last M))
    (hh_pos : ∀ m : Fin M, 0 < hIn m ∧ hIn m < hOut m)
    (hh_y₀ : ∀ m : Fin M, x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
      hIn m < y₀ ∧ y₀ < hOut m)
    (u v : ℝ) :
    (bhKernelConj a E t x₀ u v : ℂ) =
      ((if u = v then (N : ℝ) * y₀ / (Real.pi * t)
        else Real.sin ((N : ℝ) * y₀ / t * (u - v)) / (Real.pi * (u - v))) : ℂ) -
      ((N : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I)) *
        ((∫ y in Icc (-y₀) y₀,
            staircaseBoundaryIntegral xGrid hOut (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩)) +
         (∫ y in (Icc (-y₀) y₀)ᶜ,
            staircaseBoundaryIntegral xGrid hIn (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let gu : ℂ → ℂ := fun w ↦
    Complex.exp (-(N : ℂ) / (2 * (t : ℂ)) * (w - (E : ℂ)) ^ 2 +
      (N : ℂ) / (t : ℂ) * ((u - E : ℝ) : ℂ) * (w - (E : ℂ)))
  let hvz : ℂ → ℂ := fun z ↦
    Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * (z - (E : ℂ)) ^ 2 -
      (N : ℂ) / (t : ℂ) * (((v - E : ℝ) : ℂ) * (z - (E : ℂ)) +
        ((u - v : ℝ) : ℂ) * ((x₀ - E : ℝ) : ℂ)))
  have hgu_diff : Differentiable ℂ gu :=
    Complex.differentiable_exp.comp <|
      ((differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow 2)).add
        ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
  have hint_fac (w z : ℂ) :
      bhIntegrand a E t x₀ u v w z =
        hvz z * (gu w / (w - z) * ∏ j : Fin N, (z - (a j : ℂ)) / (w - (a j : ℂ))) := by
    simp only [bhIntegrand_def, gu, hvz, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 2; congr 1; ring
  let Kint : ℝ → ℂ := fun y ↦ ∑ j : Fin N, hvz ⟨x₀, y⟩ * gu (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩
  have hgauge_exp (j : Fin N) (y : ℝ) :
      hvz ⟨x₀, y⟩ * gu (a j : ℂ) =
        ((bhGauge N E t x₀ u * (bhGauge N E t x₀ v)⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((⟨x₀, y⟩ : ℂ) - (v : ℂ)) ^ 2) := by
    simp only [hvz, gu, bhGauge_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
      ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have hterm_eq (j : Fin N) :
      (fun y : ℝ ↦ hvz ⟨x₀, y⟩ * gu (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩) =
        fun y : ℝ ↦ (((bhGauge N E t x₀ u * (bhGauge N E t x₀ v)⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) : ℝ) : ℂ)) *
          (bhLagrange a j ⟨x₀, y⟩ *
            Complex.exp ((N : ℂ) / (2 * (t : ℂ)) * ((⟨x₀, y⟩ : ℂ) - (v : ℂ)) ^ 2)) := by
    ext y; rw [hgauge_exp j y]; ring
  have hKint_term (j : Fin N) :
      Integrable (fun y : ℝ ↦ hvz ⟨x₀, y⟩ * gu (a j : ℂ) * bhLagrange a j ⟨x₀, y⟩) volume := by
    rw [hterm_eq j]; exact (integrable_bhLagrange_mul_exp hN a ht j x₀ v).const_mul _
  have hKint_int : Integrable Kint volume := integrable_finsetSum _ fun j _ ↦ hKint_term j
  have hK_eq : (bhKernelConj a E t x₀ u v : ℂ) =
      ((N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ))) * ∫ y : ℝ, Kint y := by
    rw [bhKernelConj_def, brezinHikamiKernel_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
    simp_rw [bhPhi_def, Complex.ofReal_mul, Complex.ofReal_inv,
      bhPsi_eq_vertical_shift hN a ht _ x₀ v]
    have hsqrt : ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ : ℂ) *
        ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ : ℂ) =
        (N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ)) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; field_simp [hNpos.ne', ht.ne', Real.pi_ne_zero]
    rw [Finset.mul_sum, integral_finsetSum _ fun j _ ↦ hKint_term j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm_eq j, integral_const_mul, Complex.ofReal_mul, Complex.ofReal_inv, ← hsqrt]; ring
  have hdiag (y : ℝ) : hvz ⟨x₀, y⟩ * gu ⟨x₀, y⟩ =
      Complex.exp (((((N : ℝ) / t * (u - v)) * y : ℝ) : ℂ) * Complex.I) := by
    simp only [hvz, gu, ← Complex.exp_add]; congr 1; rw [complex_mk_eq_add_mul_I]; push_cast; ring
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hout_pt (y : ℝ) (hy : y ∈ Icc (-y₀) y₀) :
      staircaseBoundaryIntegral xGrid hOut (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (Complex.exp (((((N : ℝ) / t * (u - v)) * y : ℝ) : ℂ) * Complex.I) - Kint y) := by
    simp_rw [hint_fac]; rw [staircaseBoundaryIntegral_const_mul]
    have hres := congrArg ((2 * (Real.pi : ℂ) * Complex.I) * ·) <|
      staircaseBoundaryIntegral_outer_residue hN hM ha hxGrid
        (fun m ↦ lt_trans (hh_pos m).1 (hh_pos m).2) ha_in hx₀
        (fun m hm ↦ (hh_y₀ m hm).2) (abs_le.mpr hy) hgu_diff
    rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul] at hres
    rw [hres, mul_left_comm, mul_sub, hdiag y, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hin_pt (y : ℝ) (hy : y ∈ (Icc (-y₀) y₀)ᶜ) :
      staircaseBoundaryIntegral xGrid hIn (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩) =
        (2 * (Real.pi : ℂ) * Complex.I) * (-Kint y) := by
    simp_rw [hint_fac]; rw [staircaseBoundaryIntegral_const_mul]
    have hy_ge : y₀ ≤ |y| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · exact (le_of_lt (by linarith)).trans (neg_le_abs y)
      · exact (le_of_lt h).trans (le_abs_self y)
    have hres := congrArg ((2 * (Real.pi : ℂ) * Complex.I) * ·) <|
      staircaseBoundaryIntegral_inner_residue hN hM ha hxGrid (fun m ↦ (hh_pos m).1)
        ha_in hx₀ (fun m hm ↦ (hh_y₀ m hm).1) hy_ge hgu_diff
    rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul] at hres
    rw [hres, mul_left_comm, mul_neg, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hout_int : (∫ y in Icc (-y₀) y₀,
      staircaseBoundaryIntegral xGrid hOut (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((∫ y in Icc (-y₀) y₀,
        Complex.exp (((((N : ℝ) / t * (u - v)) * y : ℝ) : ℂ) * Complex.I)) -
        ∫ y in Icc (-y₀) y₀, Kint y) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hout_pt, integral_const_mul,
      integral_sub ((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc)
        hKint_int.integrableOn]
  have hin_int : (∫ y in (Icc (-y₀) y₀)ᶜ,
      staircaseBoundaryIntegral xGrid hIn (fun w ↦ bhIntegrand a E t x₀ u v w ⟨x₀, y⟩)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (-(∫ y in (Icc (-y₀) y₀)ᶜ, Kint y)) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc.compl hin_pt, integral_const_mul,
      integral_neg]
  have hsine_eval : ((N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ))) * (∫ y in Icc (-y₀) y₀,
        Complex.exp (((((N : ℝ) / t * (u - v)) * y : ℝ) : ℂ) * Complex.I)) =
      ((if u = v then (N : ℝ) * y₀ / (Real.pi * t)
        else Real.sin ((N : ℝ) * y₀ / t * (u - v)) / (Real.pi * (u - v))) : ℂ) := by
    rw [integral_Icc_exp_mul_I _ y₀ hy₀]
    have hcast : ((N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ))) =
        (((N : ℝ) / (2 * Real.pi * t) : ℝ) : ℂ) := by push_cast; ring
    have hreal : (N : ℝ) / (2 * Real.pi * t) *
        (if (N : ℝ) / t * (u - v) = 0 then 2 * y₀
          else 2 * Real.sin ((N : ℝ) / t * (u - v) * y₀) / ((N : ℝ) / t * (u - v))) =
        if u = v then (N : ℝ) * y₀ / (Real.pi * t)
        else Real.sin ((N : ℝ) * y₀ / t * (u - v)) / (Real.pi * (u - v)) := by
      by_cases huv : u = v
      · subst huv; simp only [sub_self, mul_zero, ↓reduceIte]; field_simp [Real.pi_ne_zero, ht.ne']
      · have hne : (N : ℝ) / t * (u - v) ≠ 0 :=
          mul_ne_zero (div_ne_zero hNpos.ne' ht.ne') (sub_ne_zero.mpr huv)
        simp only [huv, hne, ↓reduceIte]
        rw [show (N : ℝ) / t * (u - v) * y₀ = (N : ℝ) * y₀ / t * (u - v) by ring]
        field_simp [Real.pi_ne_zero, ht.ne', hNpos.ne', sub_ne_zero.mpr huv]
    rw [hcast, ← Complex.ofReal_mul, hreal]; split_ifs <;> push_cast <;> rfl
  have hpref : ((N : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I) = (N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ)) := by
    field_simp [Real.pi_ne_zero, ht.ne', Complex.I_ne_zero]; ring
  rw [hout_int, hin_int, ← mul_add, ← mul_assoc, hpref, hK_eq, ← hsine_eval]
  linear_combination -((N : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ))) *
    MeasureTheory.integral_add_compl measurableSet_Icc hKint_int

/-- Modulus of `bhIntegrand` factored directly as the ratio of the `z` and `w` Brézin–Hikami
phase factors times `exp((N / t) * (u - E) * (w.re - x₀)) / ‖w - ⟨x₀, y⟩‖`. Note that `v`
cancels identically along `z = ⟨x₀, y⟩`. -/
theorem norm_bhIntegrand_eq_div {N : ℕ} (a : Fin N → ℝ) (E t x₀ u v : ℝ) (w : ℂ) (y : ℝ) :
    ‖bhIntegrand a E t x₀ u v w ⟨x₀, y⟩‖ =
      (‖Complex.exp ((N : ℂ) * ((⟨x₀, y⟩ : ℂ) - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          ∏ j : Fin N, ((⟨x₀, y⟩ : ℂ) - (a j : ℂ))‖ /
       ‖Complex.exp ((N : ℂ) * (w - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          ∏ j : Fin N, (w - (a j : ℂ))‖) *
        Real.exp ((N : ℝ) / t * (u - E) * (w.re - x₀)) / ‖w - (⟨x₀, y⟩ : ℂ)‖ := by
  let z : ℂ := ⟨x₀, y⟩
  rw [bhIntegrand_def, norm_mul, norm_div, Complex.norm_exp, norm_prod]
  have hre : ((N : ℂ) / (2 * (t : ℂ)) * ((z - (E : ℂ)) ^ 2 - (w - (E : ℂ)) ^ 2) +
      (N : ℂ) / (t : ℂ) * ((u - E : ℝ) * (w - (E : ℂ)) - (v - E : ℝ) * (z - (E : ℂ)) -
        ((u - v : ℝ) : ℂ) * ((x₀ - E : ℝ) : ℂ))).re =
      ((N : ℂ) * (z - (E : ℂ)) ^ 2 / (2 * (t : ℂ))).re -
      ((N : ℂ) * (w - (E : ℂ)) ^ 2 / (2 * (t : ℂ))).re +
      (N : ℝ) / t * (u - E) * (w.re - x₀) := by
    have h1 : (N : ℂ) / (2 * (t : ℂ)) = (((N : ℝ) / (2 * t) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (N : ℂ) / (t : ℂ) = (((N : ℝ) / t : ℝ) : ℂ) := by push_cast; ring
    have h3 (q : ℂ) : (N : ℂ) * (q - (E : ℂ)) ^ 2 / (2 * (t : ℂ)) =
        (((N : ℝ) / (2 * t) : ℝ) : ℂ) * (q - (E : ℂ)) ^ 2 := by push_cast; ring
    rw [h1, h2, h3 z, h3 w]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, z]; ring
  rw [hre, Real.exp_add, Real.exp_sub, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    norm_prod, norm_prod]
  simp only [norm_div, Finset.prod_div_distrib]; ring

/-- Explicit logarithmic modulus formula for `bhIntegrand a E t x₀ u v w ⟨x₀, y⟩` away from the
real spectrum `a`. -/
theorem norm_bhIntegrand_eq {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (E t x₀ u v : ℝ)
    {w : ℂ} {y : ℝ} (hw : ∀ j : Fin N, w ≠ (a j : ℂ))
    (hz : ∀ j : Fin N, (⟨x₀, y⟩ : ℂ) ≠ (a j : ℂ)) :
    ‖bhIntegrand a E t x₀ u v w ⟨x₀, y⟩‖ =
      Real.exp ((N : ℝ) *
        ((((x₀ - E) ^ 2 - y ^ 2) / (2 * t) +
            (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x₀ - a j) ^ 2 + y ^ 2)) -
         (((w.re - E) ^ 2 - w.im ^ 2) / (2 * t) +
            (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((w.re - a j) ^ 2 + w.im ^ 2))) +
        (N : ℝ) / t * (u - E) * (w.re - x₀)) / ‖w - (⟨x₀, y⟩ : ℂ)‖ := by
  have hphi (q : ℂ) (hq : ∀ j : Fin N, q ≠ (a j : ℂ)) :
      ‖Complex.exp ((N : ℂ) * (q - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          ∏ j : Fin N, (q - (a j : ℂ))‖ =
        Real.exp ((N : ℝ) * (((q.re - E) ^ 2 - q.im ^ 2) / (2 * t) +
          (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((q.re - a j) ^ 2 + q.im ^ 2))) := by
    rw [norm_mul, Complex.norm_exp, norm_prod, mul_add, Real.exp_add]
    congr 1
    · congr 1
      have h1 : (N : ℂ) * (q - (E : ℂ)) ^ 2 / (2 * (t : ℂ)) =
          (((N : ℝ) / (2 * t) : ℝ) : ℂ) * ((⟨q.re, q.im⟩ : ℂ) - (E : ℂ)) ^ 2 := by push_cast; ring
      rw [h1, re_ofReal_mul_sq_sub]; ring
    · have hterm (j : Fin N) : ‖q - (a j : ℂ)‖ =
          Real.exp ((2 : ℝ)⁻¹ * Real.log ((q.re - a j) ^ 2 + q.im ^ 2)) := by
        have hnsq : ‖q - (a j : ℂ)‖ ^ 2 = (q.re - a j) ^ 2 + q.im ^ 2 := by
          rw [Complex.sq_norm]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, sub_zero, ← sq]
        have hpos : 0 < (q.re - a j) ^ 2 + q.im ^ 2 := by
          rw [← hnsq]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq j)))
        rw [← Real.sqrt_sq (norm_nonneg _), hnsq, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hpos, mul_comm, one_div]
      simp_rw [hterm, ← Real.exp_sum]; congr 1
      rw [← Finset.mul_sum]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [norm_bhIntegrand_eq_div, hphi ⟨x₀, y⟩ hz, hphi w hw, ← Real.exp_sub, ← Real.exp_add]
  congr 2; ring

end DoubleContourRepresentation
end ProbabilityTheory
