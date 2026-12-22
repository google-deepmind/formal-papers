module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Ohno–Sugawa's Quadratic Disc Functional

Formalizes the quadratic unit-disc supremum functional
$$Y(a, b, c) = \sup_{z \in \overline{\mathbb{D}}} (|a + b z + c z^2| + 1 - |z|^2)$$
for real coefficients $a, b, c \in \mathbb{R}$, establishes its closed-disc attainment, upper-bound
characterization, open-disc supremum equivalence, symmetries, and lower bounds, and proves
**Ohno–Sugawa's closed-form formula** when $a c \ge 0$ (R. Ohno and T. Sugawa, *Coefficient
estimates of analytic endomorphisms of the unit disk fixing a point with applications to concave
functions*, Kyoto J. Math. **58** (2018), no. 2, 227–241), together with a concrete interior-regime
evaluation and a strict counterexample showing that the hypothesis $0 \le a * c$ cannot be dropped.

## Main declarations

- `Complex.ohnoSugawaY`, `Complex.ohnoSugawaY_def`: the quadratic disc functional
  `sSup ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''`
  `Metric.closedBall 0 1)`.
- `Complex.exists_mem_closedBall_eq_ohnoSugawaY`, `Complex.le_ohnoSugawaY_of_mem_closedBall`,
  `Complex.le_ohnoSugawaY_of_norm_le_one`, `Complex.le_ohnoSugawaY_of_mem_ball`,
  `Complex.ohnoSugawaY_le_iff`, `Complex.ohnoSugawaY_eq_sSup_ball`: closed-disc attainment,
  closed-disc and open-disc upper-bound API, and equality with the open-disc supremum.
- `Complex.ohnoSugawaY_zero`, `Complex.ohnoSugawaY_const`, `Complex.ohnoSugawaY_neg_all`,
  `Complex.ohnoSugawaY_neg_mid`, `Complex.one_add_abs_le_ohnoSugawaY`,
  `Complex.ohnoSugawaY_nonneg`: constant evaluations, sign symmetries, and lower bounds.
- `Complex.ohnoSugawaY_eq_of_mul_nonneg`, `Complex.ohnoSugawaY_eq_add_abs_of_mul_nonneg`,
  `Complex.ohnoSugawaY_eq_one_add_sq_div_of_mul_nonneg`: Ohno–Sugawa's closed-form formula for
  `0 ≤ a * c` and its boundary-regime and interior-regime specializations.
- `Complex.ohnoSugawaY_half_one_quarter`, `Complex.ohnoSugawaY_one_two_neg_one_lt_four`:
  concrete interior-regime benchmark `ohnoSugawaY (1 / 2) 1 (1 / 4) = 11 / 6` and sharpness
  witness `ohnoSugawaY 1 2 (-1) < |1| + |2| + |-1|` when `a * c < 0`.

## References

* Ming Li, Ao-Li Zhu, *Coefficient estimates for the class of q-starlike functions*,
  arXiv:2508.03223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace Complex

/-! ### Definition, Attainment, and Basic API -/

/-- Ohno–Sugawa's quadratic unit-disc functional
`sup_{z ∈ closedBall 0 1} (‖a + b z + c z ^ 2‖ + 1 - ‖z‖ ^ 2)` for real parameters
`a, b, c : ℝ`. -/
noncomputable def ohnoSugawaY (a b c : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
    Metric.closedBall 0 1)

/-- Definitional unfolding of `Complex.ohnoSugawaY`. -/
theorem ohnoSugawaY_def (a b c : ℝ) :
    ohnoSugawaY a b c =
      sSup ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall 0 1) := by
  rw [ohnoSugawaY]

private lemma continuous_ohnoSugawaIntegrand (a b c : ℝ) :
    Continuous (fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) := by
  fun_prop

private lemma isCompact_image_closedBall_ohnoSugawa (a b c : ℝ) :
    IsCompact ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
      Metric.closedBall 0 1) :=
  (isCompact_closedBall (0 : ℂ) 1).image (continuous_ohnoSugawaIntegrand a b c)

private lemma nonempty_closedBall_unit : (Metric.closedBall (0 : ℂ) 1).Nonempty :=
  ⟨0, mem_closedBall_self zero_le_one⟩

private lemma bddAbove_image_closedBall_ohnoSugawa (a b c : ℝ) :
    BddAbove ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
      Metric.closedBall 0 1) :=
  (isCompact_image_closedBall_ohnoSugawa a b c).bddAbove

/-- The supremum defining `Complex.ohnoSugawaY a b c` is attained at some point of the closed unit
disc `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_mem_closedBall_eq_ohnoSugawaY (a b c : ℝ) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 = ohnoSugawaY a b c := by
  rw [ohnoSugawaY_def]
  exact (mem_image _ _ _).mp <|
    (isCompact_image_closedBall_ohnoSugawa a b c).sSup_mem
      (nonempty_closedBall_unit.image _)

/-- Pointwise upper bound on the closed unit disc: for every `z ∈ Metric.closedBall (0 : ℂ) 1`,
`‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c`. -/
theorem le_ohnoSugawaY_of_mem_closedBall {a b c : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c := by
  rw [ohnoSugawaY_def]
  exact le_csSup (bddAbove_image_closedBall_ohnoSugawa a b c) (mem_image_of_mem _ hz)

/-- Pointwise upper bound under `‖z‖ ≤ 1`:
`‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c`. -/
theorem le_ohnoSugawaY_of_norm_le_one {a b c : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c :=
  le_ohnoSugawaY_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)

/-- Pointwise upper bound on the open unit disc `Metric.ball (0 : ℂ) 1`:
`‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c`. -/
theorem le_ohnoSugawaY_of_mem_ball {a b c : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ ohnoSugawaY a b c :=
  le_ohnoSugawaY_of_mem_closedBall (ball_subset_closedBall hz)

/-- Least-upper-bound characterization of `Complex.ohnoSugawaY` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem ohnoSugawaY_le_iff {a b c M : ℝ} :
    ohnoSugawaY a b c ≤ M ↔
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ M := by
  rw [ohnoSugawaY_def, csSup_le_iff (bddAbove_image_closedBall_ohnoSugawa a b c)
    (nonempty_closedBall_unit.image _), forall_mem_image]

/-- Equivalence between the closed-disc and open-disc suprema defining `Complex.ohnoSugawaY`. -/
theorem ohnoSugawaY_eq_sSup_ball (a b c : ℝ) :
    ohnoSugawaY a b c =
      sSup ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.ball 0 1) := by
  set Φ : ℂ → ℝ := fun z ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2
  have hne : (Φ '' Metric.ball 0 1).Nonempty := ⟨Φ 0, mem_image_of_mem Φ (mem_ball_self one_pos)⟩
  have hbdd : BddAbove (Φ '' Metric.ball 0 1) :=
    (bddAbove_image_closedBall_ohnoSugawa a b c).mono (image_mono ball_subset_closedBall)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [ohnoSugawaY_le_iff, ← closure_ball (0 : ℂ) one_ne_zero]
    exact isClosed_le (continuous_ohnoSugawaIntegrand a b c) continuous_const
      |>.closure_subset_iff.mpr fun z hz ↦ le_csSup hbdd (mem_image_of_mem Φ hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact le_ohnoSugawaY_of_mem_ball hz

/-- Evaluation of `Complex.ohnoSugawaY` at `(0, 0, 0)`. -/
@[grind =]
theorem ohnoSugawaY_zero : ohnoSugawaY 0 0 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ohnoSugawaY_le_iff]
    intro z _
    have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [norm_zero, zero_add]
    linarith
  · have h := le_ohnoSugawaY_of_norm_le_one (a := 0) (b := 0) (c := 0) (z := 0) (by simp)
    simpa using h

/-- Evaluation of `Complex.ohnoSugawaY` when `b = 0` and `c = 0`. -/
@[simp, grind =]
theorem ohnoSugawaY_const (a : ℝ) : ohnoSugawaY a 0 0 = |a| + 1 := by
  refine le_antisymm ?_ ?_
  · rw [ohnoSugawaY_le_iff]
    intro z _
    have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    simp only [ofReal_zero, zero_mul, add_zero, norm_real, Real.norm_eq_abs]
    linarith
  · have h := le_ohnoSugawaY_of_norm_le_one (a := a) (b := 0) (c := 0) (z := 0) (by simp)
    simpa [Real.norm_eq_abs] using h

/-- Simultaneous negation invariance `ohnoSugawaY (-a) (-b) (-c) = ohnoSugawaY a b c`. -/
@[grind =]
theorem ohnoSugawaY_neg_all (a b c : ℝ) :
    ohnoSugawaY (-a) (-b) (-c) = ohnoSugawaY a b c := by
  have hfun : (fun z : ℂ ↦ ‖((-a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ +
      1 - ‖z‖ ^ 2) =
      (fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) := by
    ext z
    have hneg : ((-a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2 =
        -((a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2) := by push_cast; ring
    rw [hneg, norm_neg]
  rw [ohnoSugawaY_def, ohnoSugawaY_def, hfun]

/-- Middle-coefficient sign invariance `ohnoSugawaY a (-b) c = ohnoSugawaY a b c` via `z ↦ -z`. -/
@[simp, grind =]
theorem ohnoSugawaY_neg_mid (a b c : ℝ) :
    ohnoSugawaY a (-b) c = ohnoSugawaY a b c := by
  have aux : ∀ a' b' c' : ℝ, ohnoSugawaY a' (-b') c' ≤ ohnoSugawaY a' b' c' := by
    intro a' b' c'
    rw [ohnoSugawaY_le_iff]
    intro z hz
    have hnz : ‖-z‖ ≤ 1 := by rw [norm_neg]; exact mem_closedBall_zero_iff.mp hz
    have h := le_ohnoSugawaY_of_norm_le_one (a := a') (b := b') (c := c') hnz
    have heq : (a' : ℂ) + ((-b' : ℝ) : ℂ) * z + (c' : ℂ) * z ^ 2 =
        (a' : ℂ) + (b' : ℂ) * (-z) + (c' : ℂ) * (-z) ^ 2 := by push_cast; ring
    rwa [← heq, norm_neg] at h
  exact le_antisymm (aux a b c) (by simpa using aux a (-b) c)

/-- Origin evaluation lower bound `1 + |a| ≤ ohnoSugawaY a b c`. -/
theorem one_add_abs_le_ohnoSugawaY (a b c : ℝ) : 1 + |a| ≤ ohnoSugawaY a b c := by
  have h := le_ohnoSugawaY_of_norm_le_one (a := a) (b := b) (c := c) (z := 0) (by simp)
  simp only [mul_zero, add_zero, zero_pow (by positivity : 2 ≠ 0), norm_zero, sub_zero,
    norm_real, Real.norm_eq_abs] at h
  linarith

/-- Nonnegativity of `Complex.ohnoSugawaY a b c` for all `a, b, c : ℝ`. -/
theorem ohnoSugawaY_nonneg (a b c : ℝ) : 0 ≤ ohnoSugawaY a b c := by
  have h := one_add_abs_le_ohnoSugawaY a b c
  have ha : 0 ≤ |a| := abs_nonneg a
  linarith

/-! ### Ohno–Sugawa's Closed-Form Theorem for `0 ≤ a * c` -/

/-- Upper bound by the radial quadratic `(1 + |a|) + |b| * ‖z‖ - (1 - |c|) * ‖z‖ ^ 2` via the
triangle inequality. -/
private lemma ohnoSugawaIntegrand_le_radial (a b c : ℝ) (z : ℂ) :
    ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤
      (1 + |a|) + |b| * ‖z‖ - (1 - |c|) * ‖z‖ ^ 2 := by
  have htri : ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ ≤
      |a| + |b| * ‖z‖ + |c| * ‖z‖ ^ 2 := by
    calc
      ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖
          ≤ ‖(a : ℂ) + (b : ℂ) * z‖ + ‖(c : ℂ) * z ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * z‖ + ‖(c : ℂ) * z ^ 2‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = |a| + |b| * ‖z‖ + |c| * ‖z‖ ^ 2 := by
            simp [norm_pow, norm_real, Real.norm_eq_abs]
  linarith

/-- Coherent sign selection for `0 ≤ a * c`: there exist `σ₁, σ₂ : ℝ` with `σ₁ ^ 2 = 1`,
`σ₂ ^ 2 = 1`, `σ₁ * a = |a|`, `σ₁ * c = |c|`, and `σ₁ * σ₂ * b = |b|`. -/
private lemma exists_signs_of_mul_nonneg {a c : ℝ} (b : ℝ) (hac : 0 ≤ a * c) :
    ∃ σ₁ σ₂ : ℝ, σ₁ ^ 2 = 1 ∧ σ₂ ^ 2 = 1 ∧
      σ₁ * a = |a| ∧ σ₁ * c = |c| ∧ σ₁ * σ₂ * b = |b| := by
  have hσ₁ : ∃ σ₁ : ℝ, σ₁ ^ 2 = 1 ∧ σ₁ * a = |a| ∧ σ₁ * c = |c| := by
    by_cases ha : 0 ≤ a
    · by_cases ha0 : a = 0
      · subst ha0
        by_cases hc : 0 ≤ c
        · exact ⟨1, by norm_num, by simp, by simp [abs_of_nonneg hc]⟩
        · push Not at hc
          exact ⟨-1, by norm_num, by simp, by simp [abs_of_neg hc]⟩
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hc : 0 ≤ c := nonneg_of_mul_nonneg_right hac hapos
        exact ⟨1, by norm_num, by simp [abs_of_nonneg ha], by simp [abs_of_nonneg hc]⟩
    · push Not at ha
      have hc : c ≤ 0 := nonpos_of_mul_nonneg_right hac ha
      exact ⟨-1, by norm_num, by simp [abs_of_neg ha], by simp [abs_of_nonpos hc]⟩
  obtain ⟨σ₁, hσ₁sq, hσ₁a, hσ₁c⟩ := hσ₁
  by_cases hb : 0 ≤ σ₁ * b
  · refine ⟨σ₁, 1, hσ₁sq, by norm_num, hσ₁a, hσ₁c, ?_⟩
    have h1 : |σ₁| = 1 := sq_eq_one_iff.mp hσ₁sq |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    calc
      σ₁ * 1 * b = σ₁ * b := by ring
      _ = |σ₁ * b| := (abs_of_nonneg hb).symm
      _ = |σ₁| * |b| := abs_mul σ₁ b
      _ = |b| := by rw [h1, one_mul]
  · push Not at hb
    refine ⟨σ₁, -1, hσ₁sq, by norm_num, hσ₁a, hσ₁c, ?_⟩
    have h1 : |σ₁| = 1 := sq_eq_one_iff.mp hσ₁sq |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    calc
      σ₁ * (-1) * b = -(σ₁ * b) := by ring
      _ = |σ₁ * b| := (abs_of_neg hb).symm
      _ = |σ₁| * |b| := abs_mul σ₁ b
      _ = |b| := by rw [h1, one_mul]

/-- When `0 ≤ a * c`, for every `r ∈ [0, 1]` there exists `z ∈ Metric.closedBall (0 : ℂ) 1` on the
real axis attaining `(1 + |a|) + |b| * r - (1 - |c|) * r ^ 2`. -/
private lemma radial_quadratic_le_ohnoSugawaY_of_mul_nonneg {a b c r : ℝ} (hac : 0 ≤ a * c)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + |a|) + |b| * r - (1 - |c|) * r ^ 2 ≤ ohnoSugawaY a b c := by
  obtain ⟨σ₁, σ₂, hσ₁sq, hσ₂sq, hσ₁a, hσ₁c, hσ₁₂b⟩ := exists_signs_of_mul_nonneg b hac
  have habs₁ : |σ₁| = 1 :=
    (sq_eq_one_iff.mp hσ₁sq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have habs₂ : |σ₂| = 1 :=
    (sq_eq_one_iff.mp hσ₂sq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  let z : ℂ := ((σ₂ * r : ℝ) : ℂ)
  have hnorm : ‖z‖ = r := by
    simp only [z, norm_real, Real.norm_eq_abs, abs_mul, habs₂, one_mul, abs_of_nonneg hr0]
  have hz : ‖z‖ ≤ 1 := hnorm ▸ hr1
  have hval : ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ =
      |a| + |b| * r + |c| * r ^ 2 := by
    have hcast : (a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2 =
        ((a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2 : ℝ) : ℂ) := by
      simp [z]
    rw [hcast, norm_real, Real.norm_eq_abs]
    have hmul : σ₁ * (a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2) =
        |a| + |b| * r + |c| * r ^ 2 := by
      calc
        σ₁ * (a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2)
            = (σ₁ * a) + (σ₁ * σ₂ * b) * r + (σ₁ * c) * σ₂ ^ 2 * r ^ 2 := by ring
        _ = |a| + |b| * r + |c| * r ^ 2 := by rw [hσ₁a, hσ₁₂b, hσ₁c, hσ₂sq]; ring
    have hnonneg : 0 ≤ |a| + |b| * r + |c| * r ^ 2 := by positivity
    calc
      |a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2|
          = |σ₁| * |a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2| := by rw [habs₁, one_mul]
      _ = |σ₁ * (a + b * (σ₂ * r) + c * (σ₂ * r) ^ 2)| := (abs_mul _ _).symm
      _ = abs (|a| + |b| * r + |c| * r ^ 2) := by rw [hmul]
      _ = |a| + |b| * r + |c| * r ^ 2 := abs_of_nonneg hnonneg
  have hle := le_ohnoSugawaY_of_norm_le_one (a := a) (b := b) (c := c) hz
  rw [hval, hnorm] at hle
  linarith

/-- One-dimensional quadratic maximization on `[0, 1]`: for `r ∈ [0, 1]`,
`(1 + |a|) + |b| * r - (1 - |c|) * r ^ 2` is bounded above by Ohno–Sugawa's piecewise target. -/
private lemma radial_quadratic_le_piecewise (a b c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + |a|) + |b| * r - (1 - |c|) * r ^ 2 ≤
      if 2 * (1 - |c|) ≤ |b| then |a| + |b| + |c| else 1 + |a| + b ^ 2 / (4 * (1 - |c|)) := by
  split_ifs with hcond
  · have hdiff : (|a| + |b| + |c|) - ((1 + |a|) + |b| * r - (1 - |c|) * r ^ 2) =
        (1 - r) * (|b| - (1 - |c|) * (1 + r)) := by ring
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hfac : 0 ≤ |b| - (1 - |c|) * (1 + r) := by
      by_cases hc : 1 - |c| ≤ 0
      · have hmul : (1 - |c|) * (1 + r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
        have hb0 : 0 ≤ |b| := abs_nonneg b
        linarith
      · push Not at hc
        have hmul : (1 - |c|) * (1 + r) ≤ 2 * (1 - |c|) := by nlinarith
        linarith
    have hprod : 0 ≤ (1 - r) * (|b| - (1 - |c|) * (1 + r)) := mul_nonneg h1r hfac
    linarith
  · push Not at hcond
    have hcpos : 0 < 1 - |c| := by
      have hb0 : 0 ≤ |b| := abs_nonneg b
      linarith
    have h4pos : 0 < 4 * (1 - |c|) := by positivity
    have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
    have hident : 1 + |a| + b ^ 2 / (4 * (1 - |c|)) -
        ((1 + |a|) + |b| * r - (1 - |c|) * r ^ 2) =
        (|b| - 2 * (1 - |c|) * r) ^ 2 / (4 * (1 - |c|)) := by
      field_simp [h4pos.ne']
      nlinarith [hsq]
    have hnonneg : 0 ≤ (|b| - 2 * (1 - |c|) * r) ^ 2 / (4 * (1 - |c|)) :=
      div_nonneg (sq_nonneg _) h4pos.le
    linarith

/-- **Ohno–Sugawa's Lemma (`0 ≤ a * c` case)** (R. Ohno and T. Sugawa, *Kyoto J. Math.* **58**
(2018), no. 2, 227–241): for real parameters `a, b, c` with `0 ≤ a * c`,
`ohnoSugawaY a b c = |a| + |b| + |c|` if `2 * (1 - |c|) ≤ |b|`, and
`ohnoSugawaY a b c = 1 + |a| + b ^ 2 / (4 * (1 - |c|))` if `|b| < 2 * (1 - |c|)`. -/
theorem ohnoSugawaY_eq_of_mul_nonneg {a b c : ℝ} (hac : 0 ≤ a * c) :
    ohnoSugawaY a b c =
      if 2 * (1 - |c|) ≤ |b| then |a| + |b| + |c| else 1 + |a| + b ^ 2 / (4 * (1 - |c|)) := by
  refine le_antisymm ?_ ?_
  · rw [ohnoSugawaY_le_iff]
    intro z hz
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    exact (ohnoSugawaIntegrand_le_radial a b c z).trans
      (radial_quadratic_le_piecewise a b c hr0 hr1)
  · split_ifs with hcond
    · have h1 := radial_quadratic_le_ohnoSugawaY_of_mul_nonneg (b := b) (r := 1) hac
        zero_le_one le_rfl
      linarith
    · push Not at hcond
      have hcpos : 0 < 1 - |c| := by
        have hb0 : 0 ≤ |b| := abs_nonneg b
        linarith
      have h2pos : 0 < 2 * (1 - |c|) := by positivity
      let r₀ : ℝ := |b| / (2 * (1 - |c|))
      have hr0 : 0 ≤ r₀ := div_nonneg (abs_nonneg b) h2pos.le
      have hr1 : r₀ ≤ 1 := (div_le_one h2pos).mpr hcond.le
      have hval : (1 + |a|) + |b| * r₀ - (1 - |c|) * r₀ ^ 2 =
          1 + |a| + b ^ 2 / (4 * (1 - |c|)) := by
        dsimp only [r₀]
        have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
        field_simp [hcpos.ne']
        nlinarith [hsq]
      rw [← hval]
      exact radial_quadratic_le_ohnoSugawaY_of_mul_nonneg hac hr0 hr1

/-- Boundary-attained regime of Ohno–Sugawa's formula: when `0 ≤ a * c` and
`2 * (1 - |c|) ≤ |b|`, `ohnoSugawaY a b c = |a| + |b| + |c|`. -/
theorem ohnoSugawaY_eq_add_abs_of_mul_nonneg {a b c : ℝ} (hac : 0 ≤ a * c)
    (hb : 2 * (1 - |c|) ≤ |b|) :
    ohnoSugawaY a b c = |a| + |b| + |c| := by
  rw [ohnoSugawaY_eq_of_mul_nonneg hac, ite_eq_left hb]

/-- Interior-attained regime of Ohno–Sugawa's formula: when `0 ≤ a * c` and
`|b| < 2 * (1 - |c|)`, `ohnoSugawaY a b c = 1 + |a| + b ^ 2 / (4 * (1 - |c|))`. -/
theorem ohnoSugawaY_eq_one_add_sq_div_of_mul_nonneg {a b c : ℝ} (hac : 0 ≤ a * c)
    (hb : |b| < 2 * (1 - |c|)) :
    ohnoSugawaY a b c = 1 + |a| + b ^ 2 / (4 * (1 - |c|)) := by
  rw [ohnoSugawaY_eq_of_mul_nonneg hac, ite_eq_right (not_le.mpr hb)]

/-! ### Benchmarks and Hypothesis-Sharpness Counterexample (`a * c < 0`) -/

/-- Concrete interior-regime benchmark: for `(a, b, c) = (1 / 2, 1, 1 / 4)`, we have
`0 ≤ a * c` and `|b| = 1 < 3 / 2 = 2 * (1 - |c|)`, yielding `ohnoSugawaY (1 / 2) 1 (1 / 4) = 11 / 6`
attained at `z = 2 / 3`. -/
theorem ohnoSugawaY_half_one_quarter : ohnoSugawaY (1 / 2) 1 (1 / 4) = 11 / 6 := by
  rw [ohnoSugawaY_eq_one_add_sq_div_of_mul_nonneg (by norm_num) (by norm_num)]
  norm_num

/-- Sharpness of the sign hypothesis `0 ≤ a * c`: for `(a, b, c) = (1, 2, -1)`, we have
`a * c = -1 < 0` and `2 * (1 - |c|) = 0 ≤ |b|`, yet `ohnoSugawaY 1 2 (-1) < |1| + |2| + |-1|`. -/
theorem ohnoSugawaY_one_two_neg_one_lt_four :
    ohnoSugawaY 1 2 (-1) < |1| + |2| + |-1| := by
  have hle : ohnoSugawaY 1 2 (-1) ≤ Real.sqrt 8 + 1 := by
    rw [ohnoSugawaY_le_iff]
    intro z hz
    have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hsq_le : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rw [← normSq_eq_norm_sq, normSq_apply] at h1
      nlinarith
    have hre_le : z.re ≤ 1 := by
      have h1 : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
      nlinarith
    have hre_ge : -1 ≤ z.re := by
      have h1 : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
      nlinarith
    set w : ℂ := ((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * z + ((-1 : ℝ) : ℂ) * z ^ 2
    have hw_sq : ‖w‖ ^ 2 ≤ 8 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      have hre : w.re = 1 + 2 * z.re - (z.re ^ 2 - z.im ^ 2) := by
        simp only [w, sq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        ring
      have him : w.im = 2 * z.im - 2 * z.re * z.im := by
        simp only [w, sq, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        ring
      rw [hre, him]
      set s : ℝ := z.re ^ 2 + z.im ^ 2
      have him_sq : z.im ^ 2 = s - z.re ^ 2 := by ring
      have hid : (1 + 2 * z.re - (z.re ^ 2 - z.im ^ 2)) *
            (1 + 2 * z.re - (z.re ^ 2 - z.im ^ 2)) +
          (2 * z.im - 2 * z.re * z.im) * (2 * z.im - 2 * z.re * z.im) =
          (1 + s) ^ 2 + 4 * (1 - z.re) * (z.re + s) := by
        linear_combination (4 * z.re ^ 2 - 8 * z.re + 4 + 2 * s + 2) * him_sq
      rw [hid]
      have hs0 : 0 ≤ s := by positivity
      have hs1 : (1 + s) ^ 2 ≤ 4 := by nlinarith
      have hterm : 4 * (1 - z.re) * (z.re + s) ≤ 4 * (1 - z.re ^ 2) := by
        have h1mr : 0 ≤ 1 - z.re := by linarith
        have hrs : z.re + s ≤ z.re + 1 := by linarith
        nlinarith
      nlinarith [sq_nonneg z.re]
    have hw_le : ‖w‖ ≤ Real.sqrt 8 := by
      rw [← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt hw_sq
    have hz0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    linarith
  have hsqrt8 : Real.sqrt 8 < 3 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrhs : (|1| + |2| + |-1| : ℝ) = 4 := by norm_num
  linarith

end Complex
