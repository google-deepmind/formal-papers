module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Macdonald's Modified Bessel Function of Purely Imaginary Order

Real analytic theory of Macdonald's modified Bessel function of purely imaginary order
`K_{i r}(y)`, defined via Schläfli's cosine integral on `(0, ∞)`, including its sharp
integrability domain (`0 < y`), uniform exponential decay bounds inherited from `K_0`,
`C^∞` smoothness on `(0, ∞)`, the imaginary-order modified Bessel differential equation,
the hyperbolic Laplacian eigenmode identity for Maass Fourier modes `√y * K_{i r}(c * y)`,
and large-argument strict positivity.

## Main declarations

* `Real.besselKImag`, `Real.besselKImag_def`, `Real.besselKImag_zero_left`,
  `Real.besselKImag_neg_left`: Macdonald's modified Bessel function of purely imaginary order
  `K_{i r}(y)` via Schläfli's cosine integral, specialization at `r = 0`, and evenness in `r`.
* `Real.BesselKImagIntegrable`, `Real.besselKImagIntegrable_def`,
  `Real.integrableOn_exp_neg_mul_cosh_mul_cos`, `Real.besselKImagIntegrable_of_pos`,
  `Real.not_besselKImagIntegrable_of_nonpos`, `Real.besselKImagIntegrable_iff`,
  `Real.exists_besselKImagIntegrable`, `Real.exists_not_besselKImagIntegrable`: sharp
  integrability characterization (`0 < y`) with positive and negative witnesses.
* `Real.abs_besselKImag_le_besselK_zero`,
  `Real.abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg`,
  `Real.abs_sqrt_mul_besselKImag_le`, `Real.abs_sqrt_mul_besselKImag_mul_le`,
  `Real.one_div_four_lt_besselKImag_zero_one`: uniform-in-order exponential decay bounds on
  `(0, ∞)` and concrete non-vanishing lower bound at `(0, 1)`.
* `Real.hasDerivAt_besselKImag`, `Real.hasDerivAt_deriv_besselKImag`,
  `Real.contDiffOn_besselKImag_Ioi`, `Real.continuousOn_besselKImag_Ioi`,
  `Real.sq_mul_deriv_deriv_besselKImag_add`,
  `Real.sq_mul_deriv_deriv_sqrt_mul_besselKImag`: parametric differentiation, `C^∞` smoothness,
  imaginary-order modified Bessel ODE, and hyperbolic Laplacian eigenmode equation.
* `Real.exists_besselKImag_pos`, `Real.exists_pos_besselKImag_mul_ne_zero`: large-argument strict
  positivity of `K_{i r}(y)` and non-vanishing witness for scaled modes `K_{i r}(c * y)`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Real

/-! ### Definition, order symmetries, and sharp integrability domain -/

/-- Macdonald's modified Bessel function of purely imaginary order `i r`, defined by Schläfli's
cosine integral `K_{i r}(y) = ∫ t in Ioi 0, exp (-y * cosh t) * cos (r * t)`. -/
@[pp_nodot]
def besselKImag (r y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cos (r * t)

/-- Unfolds `Real.besselKImag` to Schläfli's cosine integral on `(0, ∞)`. -/
theorem besselKImag_def (r y : ℝ) :
    besselKImag r y = ∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cos (r * t) := by rfl

/-- Specialization at order zero: `besselKImag 0 y = besselK 0 y`. -/
@[simp, grind =]
theorem besselKImag_zero_left (y : ℝ) : besselKImag 0 y = besselK 0 y := by
  simp only [besselKImag_def, besselK_def, zero_mul, cos_zero, cosh_zero]

/-- Evenness in the imaginary order parameter: `besselKImag (-r) y = besselKImag r y`. -/
@[simp, grind =]
theorem besselKImag_neg_left (r y : ℝ) : besselKImag (-r) y = besselKImag r y := by
  simp only [besselKImag_def, neg_mul, cos_neg]

/-- Integrability predicate for Schläfli's cosine integral defining `Real.besselKImag r y`
on `(0, ∞)`. -/
def BesselKImagIntegrable (r y : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t)) (Ioi 0)

/-- Unfolds `Real.BesselKImagIntegrable` to `IntegrableOn` on `(0, ∞)`. -/
theorem besselKImagIntegrable_def (r y : ℝ) :
    BesselKImagIntegrable r y ↔
      IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t)) (Ioi 0) := by rfl

/-- For `0 < y`, Schläfli's cosine integrand `t ↦ exp (-y * cosh t) * cos (r * t)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cosh_mul_cos {r y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t)) (Ioi 0) := by
  refine (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), zero_mul, cosh_zero, mul_one]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

/-- Positive domain witness: `Real.BesselKImagIntegrable r y` holds whenever `0 < y`. -/
theorem besselKImagIntegrable_of_pos (r : ℝ) {y : ℝ} (hy : 0 < y) :
    BesselKImagIntegrable r y :=
  integrableOn_exp_neg_mul_cosh_mul_cos hy

private lemma not_integrableOn_abs_cos_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun t : ℝ ↦ |cos (a * t)|) (Ioi 0) := by
  intro hint
  let I : ℕ → Set ℝ := fun k ↦ Ioc (2 * k * π / a) ((2 * k * π + π / 3) / a)
  set c : ℝ := π / (6 * a)
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ t in Ioi (0 : ℝ), |cos (a * t)|) / c)
  have hlt : ∫ t in Ioi (0 : ℝ), |cos (a * t)| < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  have hsub : ∀ k : ℕ, I k ⊆ Ioi (0 : ℝ) := by
    intro k t ht
    exact lt_of_le_of_lt (by positivity) ht.1
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) I := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun t htj htk ↦ ?_
    rcases lt_or_gt_of_ne hjk with hlt_jk | hlt_kj
    · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt_jk
      have h1 : (2 * j * π + π / 3) / a < 2 * k * π / a := by
        refine div_lt_div_of_pos_right ?_ ha
        nlinarith [pi_pos]
      linarith [htj.2, htk.1]
    · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt_kj
      have h1 : (2 * k * π + π / 3) / a < 2 * j * π / a := by
        refine div_lt_div_of_pos_right ?_ ha
        nlinarith [pi_pos]
      linarith [htk.2, htj.1]
  have hterm : ∀ k : ℕ, c ≤ ∫ t in I k, |cos (a * t)| := by
    intro k
    have hle_end : 2 * (k : ℝ) * π / a ≤ (2 * k * π + π / 3) / a := by
      refine div_le_div_of_nonneg_right ?_ ha.le
      linarith [pi_pos]
    have hconst : ∫ _ in I k, (1 / 2 : ℝ) = c := by
      dsimp only [I, c]
      rw [setIntegral_const, volume_real_Ioc_of_le hle_end, smul_eq_mul]
      field_simp [ha.ne']
      ring
    refine hconst ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set (hsub k)) measurableSet_Ioc fun t ht ↦ ?_
    set u : ℝ := a * t - 2 * k * π
    have hu0 : 0 ≤ u := by
      have h1 : 2 * (k : ℝ) * π < t * a := (div_lt_iff₀ ha).mp ht.1
      dsimp [u]; linarith
    have hu1 : u ≤ π / 3 := by
      have h2 : t * a ≤ 2 * k * π + π / 3 := (le_div_iff₀ ha).mp ht.2
      dsimp [u]; linarith
    have hcos_eq : cos (a * t) = cos u := by
      have hshift : a * t = u + (k : ℕ) * (2 * π) := by dsimp [u]; ring
      rw [hshift, cos_add_nat_mul_two_pi]
    have hcos_ge : (1 / 2 : ℝ) ≤ cos u := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith [pi_pos]) hu1
    rw [hcos_eq]
    exact hcos_ge.trans (le_abs_self _)
  have hsum : (N : ℝ) * c ≤ ∫ t in Ioi (0 : ℝ), |cos (a * t)| := by
    calc (N : ℝ) * c = ∑ _ ∈ Finset.range N, c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in I k, |cos (a * t)| :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫ t in ⋃ k ∈ Finset.range N, I k, |cos (a * t)| := by
          rw [integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hdisj
            (fun k _ ↦ hint.mono_set (hsub k))]
      _ ≤ ∫ t in Ioi (0 : ℝ), |cos (a * t)| :=
          setIntegral_mono_set hint (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (iUnion₂_subset fun k (_ : k ∈ Finset.range N) ↦ hsub k))
  linarith

/-- Negative domain witness: `Real.BesselKImagIntegrable r y` fails whenever `y ≤ 0`. -/
theorem not_besselKImagIntegrable_of_nonpos (r : ℝ) {y : ℝ} (hy : y ≤ 0) :
    ¬ BesselKImagIntegrable r y := by
  intro hint
  by_cases hr : r = 0
  · subst hr
    have h0 : IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cosh (0 * t)) (Ioi 0) := by
      simpa [besselKImagIntegrable_def] using hint
    exact not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0 hy h0
  · have ha : 0 < |r| := abs_pos.mpr hr
    have habs : IntegrableOn (fun t : ℝ ↦ |cos (|r| * t)|) (Ioi 0) := by
      refine hint.abs.mono' (by fun_prop) ?_
      refine Eventually.of_forall fun t ↦ ?_
      have hexp : 1 ≤ exp (-y * cosh t) :=
        one_le_exp (mul_nonneg (neg_nonneg.mpr hy) (cosh_pos t).le)
      have hcos : cos (|r| * t) = cos (r * t) := by
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0]
        · rw [abs_of_neg hr0, neg_mul, cos_neg]
      rw [norm_eq_abs, abs_abs, hcos, abs_mul, abs_of_pos (exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) hexp
    exact not_integrableOn_abs_cos_mul_Ioi ha habs

/-- Sharp domain characterization `Real.BesselKImagIntegrable r y ↔ 0 < y`. -/
@[simp, grind =]
theorem besselKImagIntegrable_iff {r y : ℝ} : BesselKImagIntegrable r y ↔ 0 < y :=
  ⟨fun h ↦ lt_of_not_ge fun hy ↦ not_besselKImagIntegrable_of_nonpos r hy h,
    besselKImagIntegrable_of_pos r⟩

/-- Non-vacuity witness: for every `r : ℝ`, there exists `y : ℝ` satisfying
`BesselKImagIntegrable`. -/
theorem exists_besselKImagIntegrable (r : ℝ) : ∃ y : ℝ, BesselKImagIntegrable r y :=
  ⟨1, besselKImagIntegrable_of_pos r zero_lt_one⟩

/-- Non-tautology witness: for every `r : ℝ`, there exists `y : ℝ` failing
`BesselKImagIntegrable`. -/
theorem exists_not_besselKImagIntegrable (r : ℝ) : ∃ y : ℝ, ¬ BesselKImagIntegrable r y :=
  ⟨0, not_besselKImagIntegrable_of_nonpos r le_rfl⟩

/-! ### Uniform exponential decay bounds and concrete positivity witness -/

/-- Uniform domination by the order-zero Macdonald function: for all `r : ℝ` and `0 < y`,
`|besselKImag r y| ≤ besselK 0 y`. -/
theorem abs_besselKImag_le_besselK_zero (r : ℝ) {y : ℝ} (hy : 0 < y) :
    |besselKImag r y| ≤ besselK 0 y := by
  rw [besselKImag_def, besselK_def]
  calc |∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cos (r * t)|
      ≤ ∫ t in Ioi (0 : ℝ), |exp (-y * cosh t) * cos (r * t)| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t))
    _ ≤ ∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cosh (0 * t) := by
        refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cos hy).abs
          (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hy) measurableSet_Ioi fun t _ ↦ ?_
        rw [abs_mul, abs_of_pos (exp_pos _), zero_mul, cosh_zero, mul_one]
        exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

/-- Uniform exponential decay bound on `(0, ∞)`: for all `r : ℝ` and `0 < y`,
`|besselKImag r y| ≤ √(π / (2 * y)) * exp (-y)`. -/
theorem abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg (r : ℝ) {y : ℝ} (hy : 0 < y) :
    |besselKImag r y| ≤ √(π / (2 * y)) * exp (-y) :=
  (abs_besselKImag_le_besselK_zero r hy).trans (besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hy)

/-- Uniform Whittaker-normalized decay bound on `(0, ∞)`: for all `r : ℝ` and `0 < y`,
`|√y * besselKImag r y| ≤ √(π / 2) * exp (-y)`. -/
theorem abs_sqrt_mul_besselKImag_le (r : ℝ) {y : ℝ} (hy : 0 < y) :
    |√y * besselKImag r y| ≤ √(π / 2) * exp (-y) := by
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg y)]
  calc √y * |besselKImag r y|
      ≤ √y * (√(π / (2 * y)) * exp (-y)) :=
        mul_le_mul_of_nonneg_left (abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg r hy)
          (sqrt_nonneg y)
    _ = √(π / 2) * exp (-y) := by
        rw [← mul_assoc, ← sqrt_mul hy.le]
        congr 2
        field_simp [hy.ne']

/-- Scaled Maass-mode exponential decay bound on `(0, ∞)`: for all `r : ℝ` and `0 < c`, `0 < y`,
`|√y * besselKImag r (c * y)| ≤ √(π / (2 * c)) * exp (-c * y)`. -/
theorem abs_sqrt_mul_besselKImag_mul_le (r c : ℝ) {y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    |√y * besselKImag r (c * y)| ≤ √(π / (2 * c)) * exp (-c * y) := by
  have hcy : 0 < c * y := mul_pos hc hy
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg y)]
  calc √y * |besselKImag r (c * y)|
      ≤ √y * (√(π / (2 * (c * y))) * exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left (abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg r hcy)
          (sqrt_nonneg y)
    _ = √(π / (2 * c)) * exp (-c * y) := by
        rw [← mul_assoc, ← sqrt_mul hy.le, neg_mul]
        congr 2
        field_simp [hc.ne', hy.ne']

/-- Concrete non-vanishing witness at `(0, 1)`: `1 / 4 < besselKImag 0 1`. -/
theorem one_div_four_lt_besselKImag_zero_one : (1 / 4 : ℝ) < besselKImag 0 1 := by
  rw [besselKImag_zero_left]
  exact one_div_four_lt_besselK_zero_one

/-! ### Derivatives, `C^∞` smoothness, and imaginary-order modified Bessel ODE -/

private def besselKImagPow (k : ℕ) (r y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cosh t ^ k * cos (r * t)

private lemma cosh_pow_le_two_mul_cosh_nat_mul (k : ℕ) (t : ℝ) :
    cosh t ^ k ≤ 2 * cosh (k * t) := by
  have h1 : cosh t ≤ exp |t| := by
    rw [cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
    · rw [abs_of_neg ht]; linarith [exp_le_exp.mpr (by linarith : t ≤ -t)]
  have h2 : exp (k * |t|) ≤ 2 * cosh (k * t) := by
    rw [cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [exp_pos (-(k * t))]
    · rw [abs_of_neg ht, mul_neg]; linarith [exp_pos (k * t)]
  calc cosh t ^ k ≤ (exp |t|) ^ k := pow_le_pow_left₀ (cosh_pos t).le h1 k
    _ = exp (k * |t|) := (exp_natCast_mul k |t|).symm
    _ ≤ 2 * cosh (k * t) := h2

private lemma integrableOn_besselKImagPow (k : ℕ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cosh t ^ k * cos (r * t)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_cosh_mul_cosh (k : ℝ) hy).const_mul 2).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_pos (pow_pos (cosh_pos t) k)]
  calc exp (-y * cosh t) * cosh t ^ k * |cos (r * t)|
      ≤ exp (-y * cosh t) * cosh t ^ k :=
        mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ ≤ exp (-y * cosh t) * (2 * cosh (k * t)) :=
        mul_le_mul_of_nonneg_left (cosh_pow_le_two_mul_cosh_nat_mul k t) (exp_pos _).le
    _ = 2 * (exp (-y * cosh t) * cosh (k * t)) := by ring

private lemma hasDerivAt_besselKImagPow (k : ℕ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (besselKImagPow k r) (-besselKImagPow (k + 1) r y) y := by
  have hy2 : 0 < y / 2 := half_pos hy
  let F : ℝ → ℝ → ℝ := fun u t ↦ exp (-u * cosh t) * cosh t ^ k * cos (r * t)
  let F' : ℝ → ℝ → ℝ := fun u t ↦ -(exp (-u * cosh t) * cosh t ^ (k + 1) * cos (r * t))
  let bound : ℝ → ℝ := fun t ↦
    2 * (exp (-(y / 2) * cosh t) * cosh (((k + 1 : ℕ) : ℝ) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh ((k + 1 : ℕ) : ℝ) hy2).const_mul 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (y / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hy))
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    (integrableOn_besselKImagPow k r hy)
    (by fun_prop : Continuous (F' y)).aestronglyMeasurable
    (Eventually.of_forall fun t u (hu : y / 2 < u) ↦ ?_)
    hb_int
    (Eventually.of_forall fun t u _ ↦ ?_)).2
  · refine hd.congr_deriv ?_
    simp only [F', besselKImagPow, integral_neg]
  · dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (pow_pos (cosh_pos t) (k + 1))]
    have hexp : exp (-u * cosh t) ≤ exp (-(y / 2) * cosh t) :=
      exp_le_exp.mpr (by nlinarith [cosh_pos t])
    calc exp (-u * cosh t) * cosh t ^ (k + 1) * |cos (r * t)|
        ≤ exp (-u * cosh t) * cosh t ^ (k + 1) :=
          mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _ ≤ exp (-(y / 2) * cosh t) * cosh t ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ exp (-(y / 2) * cosh t) * (2 * cosh (((k + 1 : ℕ) : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left (cosh_pow_le_two_mul_cosh_nat_mul (k + 1) t) (exp_pos _).le
      _ = 2 * (exp (-(y / 2) * cosh t) * cosh (((k + 1 : ℕ) : ℝ) * t)) := by ring
  · dsimp only [F, F']
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * cosh t) (-cosh t) u :=
      ((hasDerivAt_id u).neg.mul_const (cosh t)).congr_deriv (by ring)
    exact (((h1.exp).mul_const (cosh t ^ k)).mul_const (cos (r * t))).congr_deriv (by
      rw [pow_succ]; ring)

private lemma besselKImag_eq_pow_zero (r : ℝ) : besselKImag r = besselKImagPow 0 r := by
  ext y
  simp only [besselKImag_def, besselKImagPow, pow_zero, mul_one]

/-- First derivative of `Real.besselKImag r` on `(0, ∞)`:
`K_{i r}'(y) = -∫ t in Ioi 0, exp (-y * cosh t) * cosh t * cos (r * t)`. -/
theorem hasDerivAt_besselKImag (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (besselKImag r)
      (-∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cosh t * cos (r * t)) y := by
  rw [besselKImag_eq_pow_zero]
  simpa [besselKImagPow, pow_one] using hasDerivAt_besselKImagPow 0 r hy

/-- Second derivative of `Real.besselKImag r` on `(0, ∞)`:
`K_{i r}''(y) = ∫ t in Ioi 0, exp (-y * cosh t) * cosh t ^ 2 * cos (r * t)`. -/
theorem hasDerivAt_deriv_besselKImag (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (besselKImag r))
      (∫ t in Ioi (0 : ℝ), exp (-y * cosh t) * cosh t ^ 2 * cos (r * t)) y := by
  have hev : deriv (besselKImag r) =ᶠ[𝓝 y] fun u ↦ -besselKImagPow 1 r u := by
    filter_upwards [eventually_gt_nhds hy] with u hu
    simpa [besselKImagPow, pow_one] using (hasDerivAt_besselKImag r hu).deriv
  have hd := (hasDerivAt_besselKImagPow 1 r hy).neg.congr_of_eventuallyEq hev
  simpa [besselKImagPow] using hd

private lemma contDiffOn_nat_besselKImagPow (n : ℕ) (r : ℝ) :
    ∀ k : ℕ, ContDiffOn ℝ n (besselKImagPow k r) (Ioi 0) := by
  induction n with
  | zero =>
    intro k
    exact contDiffOn_zero.mpr fun y hy ↦
      (hasDerivAt_besselKImagPow k r hy).continuousAt.continuousWithinAt
  | succ n ih =>
    intro k y (hy : 0 < y)
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun u ↦ -besselKImagPow (k + 1) r u
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
    have hg : ContDiffAt ℝ n g y :=
      ((ih (k + 1)).contDiffAt (isOpen_Ioi.mem_nhds hy)).neg
    refine ⟨fun u ↦ L (g u), ⟨Ioi 0, isOpen_Ioi.mem_nhds hy, fun u hu ↦ ?_⟩,
      L.contDiff.contDiffAt.comp y hg⟩
    exact (hasDerivAt_besselKImagPow k r hu).hasFDerivAt

/-- `Real.besselKImag r` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_besselKImag_Ioi (r : ℝ) : ContDiffOn ℝ ∞ (besselKImag r) (Ioi 0) := by
  rw [besselKImag_eq_pow_zero]
  exact contDiffOn_infty.mpr fun n ↦ contDiffOn_nat_besselKImagPow n r 0

/-- `Real.besselKImag r` is continuous on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_besselKImag_Ioi (r : ℝ) : ContinuousOn (besselKImag r) (Ioi 0) :=
  (contDiffOn_besselKImag_Ioi r).continuousOn

/-- **Imaginary-order modified Bessel differential equation** on `(0, ∞)`:
`y^2 K_{i r}''(y) + y K_{i r}'(y) - (y^2 - r^2) K_{i r}(y) = 0`. -/
theorem sq_mul_deriv_deriv_besselKImag_add (r : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ 2 * deriv (deriv (besselKImag r)) y + y * deriv (besselKImag r) y -
      (y ^ 2 - r ^ 2) * besselKImag r y = 0 := by
  let g : ℝ → ℝ := fun t ↦ exp (-y * cosh t) * (-y * sinh t * cos (r * t) + r * sin (r * t))
  let g' : ℝ → ℝ := fun t ↦
    y ^ 2 * (exp (-y * cosh t) * cosh t ^ 2 * cos (r * t)) -
      y * (exp (-y * cosh t) * cosh t * cos (r * t)) -
      (y ^ 2 - r ^ 2) * (exp (-y * cosh t) * cos (r * t))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ exp (-y * cosh u)) ((-y * sinh t) * exp (-y * cosh t)) t := by
      have hc : HasDerivAt (fun u ↦ -y * cosh u) (-y * sinh t) t :=
        ((hasDerivAt_cosh t).const_mul (-y)).congr_deriv (by ring)
      exact hc.exp.congr_deriv (by ring)
    have hcos : HasDerivAt (fun u ↦ cos (r * u)) (-r * sin (r * t)) t :=
      ((hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun u ↦ sin (r * u)) (r * cos (r * t)) t :=
      ((hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ -y * sinh u * cos (r * u) + r * sin (r * u))
        (-y * cosh t * cos (r * t) + r * y * sinh t * sin (r * t) + r ^ 2 * cos (r * t)) t := by
      have ha := ((hasDerivAt_sinh t).const_mul (-y)).mul hcos
      have hb := hsin.const_mul r
      exact (ha.add hb).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    linear_combination -y ^ 2 * exp (-y * cosh t) * cos (r * t) * cosh_sq_sub_sinh_sq t
  have hi2 : IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cosh t ^ 2 * cos (r * t)) (Ioi 0) :=
    integrableOn_besselKImagPow 2 r hy
  have hi1 : IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cosh t * cos (r * t)) (Ioi 0) := by
    simpa [pow_one] using integrableOn_besselKImagPow 1 r hy
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_cosh_mul_cos hy
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    ((hi2.const_mul (y ^ 2)).sub (hi1.const_mul y)).sub (hi0.const_mul (y ^ 2 - r ^ 2))
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ (2 + |r|) * exp (-(y / 4) * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ (y / 4) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      have hexp := tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa [Function.comp_def, neg_mul] using hexp.const_mul (2 + |r|)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hsinh : |sinh t| ≤ cosh t := by
      have hsq : sinh t ^ 2 ≤ cosh t ^ 2 := by linarith [cosh_sq_sub_sinh_sq t]
      simpa [abs_of_pos (cosh_pos t)] using sq_le_sq.mp hsq
    have hbr : |-y * sinh t * cos (r * t) + r * sin (r * t)| ≤ y * cosh t + |r| := by
      calc |-y * sinh t * cos (r * t) + r * sin (r * t)|
          ≤ |-y * sinh t * cos (r * t)| + |r * sin (r * t)| := abs_add_le _ _
        _ = y * |sinh t| * |cos (r * t)| + |r| * |sin (r * t)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hy, abs_mul]
        _ ≤ y * cosh t * 1 + |r| * 1 := by
            gcongr
            · exact abs_cos_le_one _
            · exact abs_sin_le_one _
        _ = y * cosh t + |r| := by ring
    have hlin_exp : y * cosh t ≤ 2 * exp ((y / 2) * cosh t) := by
      linarith [add_one_le_exp ((y / 2) * cosh t)]
    have hcosh_ge : t / 2 ≤ cosh t := by
      rw [cosh_eq]
      linarith [add_one_le_exp t, exp_pos (-t)]
    have hexp_half : exp (-(y / 2) * cosh t) ≤ exp (-(y / 4) * t) :=
      exp_le_exp.mpr (by nlinarith)
    have hsplit : exp (-y * cosh t) = exp (-(y / 2) * cosh t) * exp (-(y / 2) * cosh t) := by
      rw [← exp_add]; congr 1; ring
    have hterm1 : exp (-y * cosh t) * (y * cosh t) ≤ 2 * exp (-(y / 2) * cosh t) := by
      rw [hsplit, mul_assoc]
      have hbound : exp (-(y / 2) * cosh t) * (y * cosh t) ≤ 2 := by
        calc exp (-(y / 2) * cosh t) * (y * cosh t)
            ≤ exp (-(y / 2) * cosh t) * (2 * exp ((y / 2) * cosh t)) :=
              mul_le_mul_of_nonneg_left hlin_exp (exp_pos _).le
          _ = 2 * (exp (-(y / 2) * cosh t) * exp ((y / 2) * cosh t)) := by ring
          _ = 2 := by rw [← exp_add]; ring_nf; simp
      nlinarith [exp_pos (-(y / 2) * cosh t)]
    have hterm2 : exp (-y * cosh t) * |r| ≤ |r| * exp (-(y / 2) * cosh t) := by
      have he : exp (-y * cosh t) ≤ exp (-(y / 2) * cosh t) :=
        exp_le_exp.mpr (by nlinarith [cosh_pos t])
      rw [mul_comm |r|]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg r)
    calc exp (-y * cosh t) * |-y * sinh t * cos (r * t) + r * sin (r * t)|
        ≤ exp (-y * cosh t) * (y * cosh t + |r|) :=
          mul_le_mul_of_nonneg_left hbr (exp_pos _).le
      _ = exp (-y * cosh t) * (y * cosh t) + exp (-y * cosh t) * |r| := by ring
      _ ≤ (2 + |r|) * exp (-(y / 2) * cosh t) := by linarith
      _ ≤ (2 + |r|) * exp (-(y / 4) * t) :=
          mul_le_mul_of_nonneg_left hexp_half (by positivity)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      y ^ 2 * deriv (deriv (besselKImag r)) y + y * deriv (besselKImag r) y -
        (y ^ 2 - r ^ 2) * besselKImag r y := by
    have hi21 : IntegrableOn
        (fun t : ℝ ↦ y ^ 2 * (exp (-y * cosh t) * cosh t ^ 2 * cos (r * t)) -
          y * (exp (-y * cosh t) * cosh t * cos (r * t))) (Ioi 0) :=
      (hi2.const_mul (y ^ 2)).sub (hi1.const_mul y)
    dsimp only [g']
    rw [integral_sub hi21 (hi0.const_mul (y ^ 2 - r ^ 2)),
      integral_sub (hi2.const_mul (y ^ 2)) (hi1.const_mul y),
      integral_const_mul, integral_const_mul, integral_const_mul,
      (hasDerivAt_deriv_besselKImag r hy).deriv, (hasDerivAt_besselKImag r hy).deriv,
      ← besselKImag_def]
    ring
  rw [← heval]
  exact hftc

/-! ### Hyperbolic Laplacian eigenmode identity for Maass Fourier modes -/

/-- **Hyperbolic Laplacian eigenmode identity** for Maass Fourier modes `√y * K_{i r}(c * y)`:
for `0 < c` and `0 < y`,
`y^2 * (w''(y) - c^2 * w(y)) + (r^2 + 1/4) * w(y) = 0`. -/
theorem sq_mul_deriv_deriv_sqrt_mul_besselKImag (r : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    y ^ 2 * (deriv (deriv (fun u ↦ √u * besselKImag r (c * u))) y -
        c ^ 2 * (√y * besselKImag r (c * y))) +
      (r ^ 2 + 1 / 4) * (√y * besselKImag r (c * y)) = 0 := by
  let f : ℝ → ℝ := besselKImag r
  let w : ℝ → ℝ := fun u ↦ √u * f (c * u)
  have hw1 : ∀ {u : ℝ}, 0 < u →
      HasDerivAt w ((1 / (2 * √u)) * f (c * u) + √u * (c * deriv f (c * u))) u := by
    intro u hu
    have hcu : 0 < c * u := mul_pos hc hu
    have hsqrt : HasDerivAt sqrt (1 / (2 * √u)) u := hasDerivAt_sqrt hu.ne'
    have hf : HasDerivAt (fun v ↦ f (c * v)) (c * deriv f (c * u)) u := by
      have hdf : HasDerivAt f (deriv f (c * u)) (c * u) :=
        (hasDerivAt_besselKImag r hcu).differentiableAt.hasDerivAt
      exact (hdf.comp u ((hasDerivAt_id u).const_mul c)).congr_deriv (by ring)
    exact hsqrt.mul hf
  have hev : deriv w =ᶠ[𝓝 y]
      fun u ↦ (1 / (2 * √u)) * f (c * u) + √u * (c * deriv f (c * u)) := by
    filter_upwards [eventually_gt_nhds hy] with u hu using (hw1 hu).deriv
  have hcy : 0 < c * y := mul_pos hc hy
  have hsqrt_pos : 0 < √y := sqrt_pos.mpr hy
  have hsqrt : HasDerivAt sqrt (1 / (2 * √y)) y := hasDerivAt_sqrt hy.ne'
  have hinv_sqrt : HasDerivAt (fun u ↦ 1 / (2 * √u)) (-(1 / (4 * y * √y))) y := by
    have h2 : HasDerivAt (fun u ↦ 2 * √u) (1 / √y) y :=
      (hsqrt.const_mul 2).congr_deriv (by field_simp [hsqrt_pos.ne'])
    have hinv : HasDerivAt (fun u ↦ (2 * √u)⁻¹) (-(1 / (4 * y * √y))) y := by
      refine (h2.inv (by positivity)).congr_deriv ?_
      have hsq : √y ^ 2 = y := sq_sqrt hy.le
      field_simp [hsqrt_pos.ne', hy.ne']
      rw [hsq]
      ring
    simpa [one_div] using hinv
  have hf1 : HasDerivAt (fun u ↦ f (c * u)) (c * deriv f (c * y)) y := by
    have hdf : HasDerivAt f (deriv f (c * y)) (c * y) :=
      (hasDerivAt_besselKImag r hcy).differentiableAt.hasDerivAt
    exact (hdf.comp y ((hasDerivAt_id y).const_mul c)).congr_deriv (by ring)
  have hf2 : HasDerivAt (fun u ↦ c * deriv f (c * u)) (c ^ 2 * deriv (deriv f) (c * y)) y := by
    have hdf2 : HasDerivAt (deriv f) (deriv (deriv f) (c * y)) (c * y) :=
      (hasDerivAt_deriv_besselKImag r hcy).differentiableAt.hasDerivAt
    have hcomp := hdf2.comp y ((hasDerivAt_id y).const_mul c)
    exact (hcomp.const_mul c).congr_deriv (by ring)
  have hd2 := ((hinv_sqrt.mul hf1).add (hsqrt.mul hf2)).congr_of_eventuallyEq hev
  have hode : (c * y) ^ 2 * deriv (deriv f) (c * y) + c * y * deriv f (c * y) -
      ((c * y) ^ 2 - r ^ 2) * f (c * y) = 0 :=
    sq_mul_deriv_deriv_besselKImag_add r hcy
  set K0 : ℝ := f (c * y)
  set K1 : ℝ := deriv f (c * y)
  set K2 : ℝ := deriv (deriv f) (c * y)
  have hsq : √y ^ 2 = y := sq_sqrt hy.le
  change y ^ 2 * (deriv (deriv w) y - c ^ 2 * (√y * K0)) + (r ^ 2 + 1 / 4) * (√y * K0) = 0
  rw [hd2.deriv]
  have halg : y ^ 2 * ((-(1 / (4 * y * √y)) * K0 + 1 / (2 * √y) * (c * K1) +
        (1 / (2 * √y) * (c * K1) + √y * (c ^ 2 * K2))) - c ^ 2 * (√y * K0)) +
      (r ^ 2 + 1 / 4) * (√y * K0) =
      √y * ((c * y) ^ 2 * K2 + c * y * K1 - ((c * y) ^ 2 - r ^ 2) * K0) := by
    field_simp [hsqrt_pos.ne', hy.ne']
    rw [hsq]
    ring
  rw [halg, hode, mul_zero]

/-! ### Large-argument strict positivity and nonvanishing -/

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : cosh a ≤ cosh b := by
  rw [cosh_eq, cosh_eq]
  have h1 : 0 ≤ (exp b - exp a) * (1 - exp (-(a + b))) :=
    mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hab))
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have hexp : exp (-a) - exp (-b) = exp (-(a + b)) * (exp b - exp a) := by
    rw [mul_sub, ← exp_add, ← exp_add]; congr 1 <;> congr 1 <;> ring
  linarith

private lemma cosh_lt_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : cosh a < cosh b := by
  rw [cosh_eq, cosh_eq]
  have h1 : 0 < (exp b - exp a) * (1 - exp (-(a + b))) :=
    mul_pos (sub_pos.mpr (exp_lt_exp.mpr hab))
      (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have hexp : exp (-a) - exp (-b) = exp (-(a + b)) * (exp b - exp a) := by
    rw [mul_sub, ← exp_add, ← exp_add]; congr 1 <;> congr 1 <;> ring
  linarith

/-- For every real order `r`, `besselKImag r y` is strictly positive for all sufficiently large
`y > 0`. -/
theorem exists_besselKImag_pos (r : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ y : ℝ, Y ≤ y → 0 < besselKImag r y := by
  set δ : ℝ := min 1 (π / (3 * (|r| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_pi : δ ≤ π / (3 * (|r| + 1)) := min_le_right _ _
  have hΔ_pos : 0 < cosh δ - cosh (δ / 2) :=
    sub_pos.mpr (cosh_lt_cosh_of_nonneg (by positivity) (by linarith))
  set B : ℝ := besselK 0 1
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg (besselKImag 0 1)).trans (abs_besselKImag_le_besselK_zero 0 zero_lt_one)
  set Y : ℝ := max 1 ((cosh δ + log (4 * (B + 1) / δ)) / (cosh δ - cosh (δ / 2)) + 1)
  have hY_ge1 : 1 ≤ Y := le_max_left _ _
  refine ⟨Y, lt_of_lt_of_le zero_lt_one hY_ge1, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := hY_ge1.trans hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set f : ℝ → ℝ := fun t ↦ exp (-y * cosh t) * cos (r * t)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_mul_cosh_mul_cos hy_pos
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ := (Ioc_union_Ioi_eq_Ioi hδ_pos.le).symm
  have hsplit2 : Ioc (0 : ℝ) δ = Ioc 0 (δ / 2) ∪ Ioc (δ / 2) δ :=
    (Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)).symm
  have hI1_sub : Ioc (0 : ℝ) (δ / 2) ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hI2_sub : Ioc (δ / 2) δ ⊆ Ioi 0 := fun _ ht ↦ lt_trans (by positivity) ht.1
  have hI3_sub : Ioi δ ⊆ Ioi 0 := fun _ ht ↦ lt_trans hδ_pos ht
  have hint1 : IntegrableOn f (Ioc 0 (δ / 2)) := hf_int.mono_set hI1_sub
  have hint2 : IntegrableOn f (Ioc (δ / 2) δ) := hf_int.mono_set hI2_sub
  have hint3 : IntegrableOn f (Ioi δ) := hf_int.mono_set hI3_sub
  have hdisj1 : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hdisj2 : Disjoint (Ioc (0 : ℝ) (δ / 2)) (Ioc (δ / 2) δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hcos_ge : ∀ t ∈ Ioc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ cos (r * t) := by
    intro t ht
    have hrt : |r * t| ≤ π / 3 := by
      rw [abs_mul, abs_of_pos ht.1]
      have h1 : |r| * t ≤ |r| * (π / (3 * (|r| + 1))) :=
        mul_le_mul_of_nonneg_left (ht.2.trans hδ_le_pi) (abs_nonneg r)
      have h2 : |r| * (π / (3 * (|r| + 1))) ≤ (|r| + 1) * (π / (3 * (|r| + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (|r| + 1) * (π / (3 * (|r| + 1))) = π / 3 := by
        have hne : |r| + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    rw [show cos (r * t) = cos |r * t| by rcases le_or_gt 0 (r * t) with h | h <;>
      simp [abs_of_nonneg, abs_of_neg, h, cos_neg], ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hrt
  have hmain : (δ / 4) * exp (-y * cosh (δ / 2)) ≤ ∫ t in Ioc (0 : ℝ) (δ / 2), f t := by
    have hconst : ∫ _ in Ioc (0 : ℝ) (δ / 2), ((1 / 2 : ℝ) * exp (-y * cosh (δ / 2))) =
        (δ / 4) * exp (-y * cosh (δ / 2)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
    refine hconst ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint1 measurableSet_Ioc fun t ht ↦ ?_
    have hexp : exp (-y * cosh (δ / 2)) ≤ exp (-y * cosh t) :=
      exp_le_exp.mpr (by nlinarith [cosh_le_cosh_of_nonneg ht.1.le ht.2])
    have hc : (1 / 2 : ℝ) ≤ cos (r * t) := hcos_ge t ⟨ht.1, ht.2.trans (by linarith)⟩
    have h1 := mul_le_mul hexp hc (by norm_num) (exp_pos _).le
    dsimp only [f]; linarith
  have hmid : 0 ≤ ∫ t in Ioc (δ / 2) δ, f t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (exp_pos _).le (by linarith [hcos_ge t ⟨lt_trans (by positivity) ht.1, ht.2⟩])
  have htail_abs : |∫ t in Ioi δ, f t| ≤ exp (-(y - 1) * cosh δ) * B := by
    have hdom_int : IntegrableOn (fun t : ℝ ↦ exp (-(y - 1) * cosh δ) * exp (-cosh t)) (Ioi δ) :=
      ((integrableOn_exp_neg_mul_cosh_mul_cosh 0 zero_lt_one).mono_set hI3_sub |>.congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi).const_mul _
    calc |∫ t in Ioi δ, f t|
        ≤ ∫ t in Ioi δ, |f t| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ t in Ioi δ, exp (-(y - 1) * cosh δ) * exp (-cosh t) := by
          refine setIntegral_mono_on hint3.abs hdom_int measurableSet_Ioi fun t ht ↦ ?_
          dsimp only [f]
          rw [abs_mul, abs_of_pos (exp_pos _), ← exp_add]
          have h1 : exp (-y * cosh t) * |cos (r * t)| ≤ exp (-y * cosh t) :=
            mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
          have h2 : exp (-y * cosh t) ≤ exp (-(y - 1) * cosh δ + -cosh t) :=
            exp_le_exp.mpr (by nlinarith [cosh_le_cosh_of_nonneg hδ_pos.le (le_of_lt ht)])
          exact h1.trans h2
      _ = exp (-(y - 1) * cosh δ) * ∫ t in Ioi δ, exp (-cosh t) := integral_const_mul _ _
      _ ≤ exp (-(y - 1) * cosh δ) * B := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          rw [show B = ∫ t in Ioi (0 : ℝ), exp (-cosh t) by simp [B, besselK_def]]
          exact setIntegral_mono_set
            ((integrableOn_exp_neg_mul_cosh_mul_cosh 0 zero_lt_one).congr_fun
              (fun t _ ↦ by simp) measurableSet_Ioi)
            (ae_of_all _ fun _ ↦ (exp_pos _).le) hI3_sub.eventuallySubset
  have hdecom : besselKImag r y =
      (∫ t in Ioc (0 : ℝ) (δ / 2), f t) + (∫ t in Ioc (δ / 2) δ, f t) + (∫ t in Ioi δ, f t) := by
    rw [besselKImag_def, hsplit1,
      setIntegral_union hdisj1 measurableSet_Ioi (hf_int.mono_set (fun _ ht ↦ ht.1)) hint3,
      hsplit2, setIntegral_union hdisj2 measurableSet_Ioc hint1 hint2]
  have hlog : log (4 * (B + 1) / δ) < y * (cosh δ - cosh (δ / 2)) - cosh δ := by
    have h1 : (cosh δ + log (4 * (B + 1) / δ)) / (cosh δ - cosh (δ / 2)) + 1 ≤ y :=
      (le_max_right _ _).trans hy
    have h2 : (cosh δ + log (4 * (B + 1) / δ)) / (cosh δ - cosh (δ / 2)) < y := by linarith
    have h3 := (div_lt_iff₀ hΔ_pos).mp h2
    linarith
  have hexp_lt : exp (-(y - 1) * cosh δ) * B < (δ / 4) * exp (-y * cosh (δ / 2)) := by
    have hratio : exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) < δ / (4 * (B + 1)) := by
      rw [← exp_log (show 0 < δ / (4 * (B + 1)) by positivity)]
      refine exp_lt_exp.mpr ?_
      have hinv : log (δ / (4 * (B + 1))) = -log (4 * (B + 1) / δ) := by
        rw [← log_inv, inv_div]
      linarith
    have hB_lt : exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) * B < δ / 4 := by
      have h1 : exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) * B <
          (δ / (4 * (B + 1))) * (B + 1) := by
        calc exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) * B
            ≤ exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) * (B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ < (δ / (4 * (B + 1))) * (B + 1) :=
              mul_lt_mul_of_pos_right hratio (by linarith)
      have h2 : (δ / (4 * (B + 1))) * (B + 1) = δ / 4 := by
        have hne : B + 1 ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have hfac : exp (-(y - 1) * cosh δ) =
        exp (-y * cosh (δ / 2)) * exp (-(y * (cosh δ - cosh (δ / 2)) - cosh δ)) := by
      rw [← exp_add]; congr 1; ring
    rw [hfac, mul_assoc]
    have := mul_lt_mul_of_pos_left hB_lt (exp_pos (-y * cosh (δ / 2)))
    linarith
  have htail_ge : -(exp (-(y - 1) * cosh δ) * B) ≤ ∫ t in Ioi δ, f t :=
    neg_le_of_abs_le htail_abs
  linarith

/-- For every real order `r` and every positive scale `c > 0`, there exists `y > 0` such that
`besselKImag r (c * y) ≠ 0`. -/
theorem exists_pos_besselKImag_mul_ne_zero (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ y : ℝ, 0 < y ∧ besselKImag r (c * y) ≠ 0 := by
  obtain ⟨Y, hY, hpos⟩ := exists_besselKImag_pos r
  refine ⟨Y / c, div_pos hY hc, ?_⟩
  rw [mul_div_cancel₀ Y hc.ne']
  exact (hpos Y le_rfl).ne'

end Real

end
