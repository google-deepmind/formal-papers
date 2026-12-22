module

public import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
public import PaperLib.NumberTheory.Zsqrtd.HurwitzApproximation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Function.Floor

/-!
# Foundations of Hurwitz Complex Continued Fractions

Foundational analytic, geometric, measure-theoretic, and arithmetic theory of **Hurwitz complex
continued fractions** (`HurwitzContFract`), reusing `GaussianInt` (`Zsqrtd (-1)`),
`GaussianInt.linfNorm` (`PaperLib.NumberTheory.Zsqrtd.GaussianValuation`), and
`GaussianInt.IsGaussianRational` (`PaperLib.NumberTheory.Zsqrtd.HurwitzApproximation`):

1. **Nearest Gaussian integer rounding (`round`)**: coordinatewise half-shifted floor
   $[z] = \langle \lfloor \mathrm{Re}(z) + 1/2 \rfloor, \lfloor \mathrm{Im}(z) + 1/2 \rfloor
   \rangle$, $\mathbb{Z}[i]$-equivariance, error bounds $\|z - [z]\|^2 \le 1/2$ and
   $\|z - [z]\| \le (\sqrt{2})^{-1} < 1$, and measurability.
2. **Fundamental squares (`square`, `puncturedSquare`, `irrationalSquare`)**: $\mathfrak{F} =
   [-1/2, 1/2) \times [-1/2, 1/2)$, $\mathfrak{F}^* = \mathfrak{F} \setminus \{0\}$, and
   $\mathfrak{F}' = \mathfrak{F} \setminus \mathbb{Q}(i)$, closure/interior, countability and
   Lebesgue nullness of $\mathbb{Q}(i)$, measurability, and unit Lebesgue measure.
3. **Inversion geometry (`closedExterior`, `openExterior`)**: inversion equivalences, exact images
   `image_inv_puncturedSquare`, `image_inv_closure_square`, `image_inv_closure_square_diff_zero`,
   and exterior norm lower bounds on `round z⁻¹`.
4. **Complex Gauss map (`gaussMap`), remainders (`rem`), digits (`digit`)**: measurability,
   $\mathbb{Q}(i)$-invariance, Euclidean termination `isGaussianRational_iff_exists_rem_eq_zero`,
   shift identities, and `√2 ≤ ‖(digit z n : ℂ)‖`.
5. **Norm bridges and witnesses**: `GaussianInt.linfNorm` comparisons, boundary points, the fixed
   point $\sqrt{2} - 1$, and the $2$-periodic orbit $(1 - \sqrt{2}/2)(1 + i)$.

## Main declarations

- `Zsqrtd.instCountable`, `Zsqrtd.instMeasurableSpace`, `Zsqrtd.instDiscreteMeasurableSpace`.
- `HurwitzContFract.norm_toComplex_sq_eq_norm`, `HurwitzContFract.norm_toComplex_eq_sqrt_norm`,
  `HurwitzContFract.linfNorm_le_norm_toComplex`,
  `HurwitzContFract.norm_toComplex_le_sqrt_two_mul_linfNorm`,
  `HurwitzContFract.one_le_linfNorm_of_two_le_norm`.
- `HurwitzContFract.round`, `HurwitzContFract.norm_sub_round_sq_le_half`,
  `HurwitzContFract.norm_sub_round_le_inv_sqrt_two`, `HurwitzContFract.measurable_round`.
- `HurwitzContFract.square`, `HurwitzContFract.puncturedSquare`,
  `HurwitzContFract.irrationalSquare`, `HurwitzContFract.closure_square`,
  `HurwitzContFract.interior_square`, `HurwitzContFract.volume_square`,
  `HurwitzContFract.volume_puncturedSquare`, `HurwitzContFract.volume_irrationalSquare`,
  `HurwitzContFract.countable_isGaussianRational`, `HurwitzContFract.volume_isGaussianRational`.
- `HurwitzContFract.closedExterior`, `HurwitzContFract.openExterior`,
  `HurwitzContFract.neg_half_le_re_iff_le_norm_inv_add_one`,
  `HurwitzContFract.re_lt_half_iff_lt_norm_inv_sub_one`,
  `HurwitzContFract.re_le_half_iff_le_norm_inv_sub_one`,
  `HurwitzContFract.neg_half_le_im_iff_le_norm_inv_sub_I`,
  `HurwitzContFract.im_lt_half_iff_lt_norm_inv_add_I`,
  `HurwitzContFract.im_le_half_iff_le_norm_inv_add_I`,
  `HurwitzContFract.image_inv_puncturedSquare`, `HurwitzContFract.image_inv_closure_square`,
  `HurwitzContFract.image_inv_closure_square_diff_zero`,
  `HurwitzContFract.image_inv_puncturedSquare_ne_repeated_openExterior_I`,
  `HurwitzContFract.image_inv_closure_square_diff_zero_ne_inter`,
  `HurwitzContFract.two_le_norm_round_inv_of_mem_puncturedSquare`.
- `HurwitzContFract.gaussMap`, `HurwitzContFract.rem`, `HurwitzContFract.digit`,
  `HurwitzContFract.isGaussianRational_iff_exists_rem_eq_zero`,
  `HurwitzContFract.sqrt_two_le_norm_digit_of_not_isGaussianRational`.
- `HurwitzContFract.sqrt_two_sub_one_mem_irrationalSquare`,
  `HurwitzContFract.digit_sqrt_two_sub_one`, `HurwitzContFract.two_periodic_witness`.

## References

* Gerardo González Robert, *A Complex Borel-Bernstein Theorem*, arXiv:2104.05129 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Zsqrtd

/-- Every ring `ℤ√d` is countable via its injective coordinate map into `ℤ × ℤ`. -/
instance instCountable (d : ℤ) : Countable (Zsqrtd d) :=
  Function.Injective.countable (f := fun z : Zsqrtd d ↦ (z.re, z.im))
    fun _ _ h ↦ Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The discrete measurable space structure (`⊤`) on `ℤ√d`. -/
instance instMeasurableSpace (d : ℤ) : MeasurableSpace (Zsqrtd d) := ⊤

/-- Every subset of `ℤ√d` is measurable under `Zsqrtd.instMeasurableSpace`. -/
instance instDiscreteMeasurableSpace (d : ℤ) : DiscreteMeasurableSpace (Zsqrtd d) :=
  ⟨fun _ ↦ trivial⟩

end Zsqrtd

namespace HurwitzContFract

open Complex Filter MeasureTheory Set

/-! ### Bridges between `‖(a : ℂ)‖`, `Zsqrtd.norm`, and `GaussianInt.linfNorm` -/

/-- The squared Euclidean norm of a Gaussian integer in `ℂ` equals its algebraic norm. -/
theorem norm_toComplex_sq_eq_norm (a : GaussianInt) : ‖(a : ℂ)‖ ^ 2 = (a.norm : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]

/-- The Euclidean norm of a Gaussian integer in `ℂ` equals the square root of its norm. -/
theorem norm_toComplex_eq_sqrt_norm (a : GaussianInt) : ‖(a : ℂ)‖ = Real.sqrt (a.norm : ℝ) := by
  rw [← norm_toComplex_sq_eq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- The $\ell_\infty$-norm of a Gaussian integer is bounded above by its Euclidean norm in `ℂ`. -/
theorem linfNorm_le_norm_toComplex (a : GaussianInt) : (a.linfNorm : ℝ) ≤ ‖(a : ℂ)‖ := by
  have hsq : (a.linfNorm : ℝ) ^ 2 ≤ ‖(a : ℂ)‖ ^ 2 := by
    rw [norm_toComplex_sq_eq_norm]; exact_mod_cast GaussianInt.linfNorm_sq_le_norm a
  have hnn : 0 ≤ (a.linfNorm : ℝ) := by exact_mod_cast GaussianInt.linfNorm_nonneg a
  nlinarith [norm_nonneg (a : ℂ)]

/-- The Euclidean norm of a Gaussian integer in `ℂ` is at most $\sqrt{2}$ times its
$\ell_\infty$-norm. -/
theorem norm_toComplex_le_sqrt_two_mul_linfNorm (a : GaussianInt) :
    ‖(a : ℂ)‖ ≤ Real.sqrt 2 * (a.linfNorm : ℝ) := by
  have hsq : ‖(a : ℂ)‖ ^ 2 ≤ (Real.sqrt 2 * (a.linfNorm : ℝ)) ^ 2 := by
    rw [norm_toComplex_sq_eq_norm, mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast GaussianInt.norm_le_two_mul_linfNorm_sq a
  have hnn : 0 ≤ Real.sqrt 2 * (a.linfNorm : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg 2) (by exact_mod_cast GaussianInt.linfNorm_nonneg a)
  nlinarith [norm_nonneg (a : ℂ)]

/-- Any Gaussian integer of norm at least $2$ has $\ell_\infty$-norm at least $1$. -/
theorem one_le_linfNorm_of_two_le_norm {a : GaussianInt} (ha : 2 ≤ a.norm) : 1 ≤ a.linfNorm := by
  have := GaussianInt.norm_le_two_mul_linfNorm_sq a
  have := GaussianInt.linfNorm_nonneg a; nlinarith

/-! ### Nearest Gaussian integer rounding -/

/-- Nearest Gaussian integer rounding $[z] = \langle \lfloor \mathrm{Re}(z) + 1/2 \rfloor,
\lfloor \mathrm{Im}(z) + 1/2 \rfloor \rangle$ on `ℂ`, breaking half-integer ties upward so that
$z - [z] \in [-1/2, 1/2) \times [-1/2, 1/2)$. -/
noncomputable def round (z : ℂ) : GaussianInt := ⟨⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋⟩

theorem round_def (z : ℂ) : round z = ⟨⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋⟩ := rfl

@[simp, grind =] theorem round_re (z : ℂ) : (round z).re = ⌊z.re + 1 / 2⌋ := rfl

@[simp, grind =] theorem round_im (z : ℂ) : (round z).im = ⌊z.im + 1 / 2⌋ := rfl

private lemma floor_add_half_eq_iff (x : ℝ) (k : ℤ) :
    ⌊x + 1 / 2⌋ = k ↔ x - (k : ℝ) ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  rw [Int.floor_eq_iff, Set.mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp, grind =] theorem round_zero : round 0 = 0 := by
  ext <;> simp only [round_re, round_im, Complex.zero_re, Complex.zero_im, zero_add,
    Zsqrtd.re_zero, Zsqrtd.im_zero, Int.floor_eq_zero_iff, Set.mem_Ico] <;> norm_num

@[simp, grind =] theorem round_gaussianInt (a : GaussianInt) : round (a : ℂ) = a := by
  ext
  · rw [round_re, floor_add_half_eq_iff, GaussianInt.intCast_re, sub_self]; norm_num
  · rw [round_im, floor_add_half_eq_iff, GaussianInt.intCast_im, sub_self]; norm_num

@[simp, grind =] theorem round_add_gaussianInt (z : ℂ) (a : GaussianInt) :
    round (z + (a : ℂ)) = round z + a := by
  ext
  · simp only [round_re, Zsqrtd.re_add, Complex.add_re, ← GaussianInt.intCast_re]
    rw [show z.re + (a.re : ℝ) + 1 / 2 = (z.re + 1 / 2) + (a.re : ℝ) by ring, Int.floor_add_intCast]
  · simp only [round_im, Zsqrtd.im_add, Complex.add_im, ← GaussianInt.intCast_im]
    rw [show z.im + (a.im : ℝ) + 1 / 2 = (z.im + 1 / 2) + (a.im : ℝ) by ring, Int.floor_add_intCast]

@[simp, grind =] theorem round_sub_gaussianInt (z : ℂ) (a : GaussianInt) :
    round (z - (a : ℂ)) = round z - a := by
  rw [sub_eq_add_neg, ← GaussianInt.toComplex_neg, round_add_gaussianInt, sub_eq_add_neg]

theorem round_eq_iff (z : ℂ) (a : GaussianInt) :
    round z = a ↔
      (z - (a : ℂ)).re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧
        (z - (a : ℂ)).im ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  rw [Zsqrtd.ext_iff, round_re, round_im, floor_add_half_eq_iff, floor_add_half_eq_iff,
    Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

theorem round_eq_zero_iff (z : ℂ) :
    round z = 0 ↔
      z.re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  simpa [GaussianInt.toComplex_zero] using round_eq_iff z 0

theorem sub_round_re_mem_Ico (z : ℂ) :
    (z - (round z : ℂ)).re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := ((round_eq_iff z (round z)).mp rfl).1

theorem sub_round_im_mem_Ico (z : ℂ) :
    (z - (round z : ℂ)).im ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := ((round_eq_iff z (round z)).mp rfl).2

theorem abs_sub_round_re_le (z : ℂ) : |(z - (round z : ℂ)).re| ≤ 1 / 2 := by
  have ⟨h1, h2⟩ := sub_round_re_mem_Ico z; exact abs_le.mpr ⟨by linarith, h2.le⟩

theorem abs_sub_round_im_le (z : ℂ) : |(z - (round z : ℂ)).im| ≤ 1 / 2 := by
  have ⟨h1, h2⟩ := sub_round_im_mem_Ico z; exact abs_le.mpr ⟨by linarith, h2.le⟩

/-- Squared Euclidean error bound $\|z - [z]\|^2 \le 1/2$. -/
theorem norm_sub_round_sq_le_half (z : ℂ) : ‖z - (round z : ℂ)‖ ^ 2 ≤ 1 / 2 := by
  have hre : (z - (round z : ℂ)).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round_re_le z) 2
  have him : (z - (round z : ℂ)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round_im_le z) 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith [sq (z - (round z : ℂ)).re, sq (z - (round z : ℂ)).im]

/-- Euclidean error bound $\|z - [z]\| \le (\sqrt{2})^{-1}$. -/
theorem norm_sub_round_le_inv_sqrt_two (z : ℂ) : ‖z - (round z : ℂ)‖ ≤ (Real.sqrt 2)⁻¹ := by
  have hsq : ‖z - (round z : ℂ)‖ ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    simpa [one_div] using norm_sub_round_sq_le_half z
  nlinarith [norm_nonneg (z - (round z : ℂ)), inv_nonneg.mpr (Real.sqrt_nonneg 2)]

/-- Strict Euclidean error bound $\|z - [z]\| < 1$. -/
theorem norm_sub_round_lt_one (z : ℂ) : ‖z - (round z : ℂ)‖ < 1 := by
  have hsq := norm_sub_round_sq_le_half z; nlinarith [norm_nonneg (z - (round z : ℂ))]

/-- Nearest Gaussian integer rounding is measurable from `ℂ` to `GaussianInt`. -/
theorem measurable_round : Measurable round :=
  (measurable_of_countable (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).comp <|
    (Int.measurable_floor.comp (Complex.continuous_re.measurable.add_const (1 / 2))).prodMk
      (Int.measurable_floor.comp (Complex.continuous_im.measurable.add_const (1 / 2)))

/-! ### Fundamental square, punctured square, and irrational square -/

/-- The half-open fundamental square $\mathfrak{F} = \{z \in \mathbb{C} \mid [z] = 0\} =
[-1/2, 1/2) \times [-1/2, 1/2)$. -/
def square : Set ℂ := {z : ℂ | round z = 0}

theorem square_def : square = {z : ℂ | round z = 0} := rfl

theorem mem_square_iff_round_eq_zero {z : ℂ} : z ∈ square ↔ round z = 0 := Iff.rfl

@[simp, grind =] theorem mem_square_iff {z : ℂ} :
    z ∈ square ↔
      z.re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ z.im ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) :=
  round_eq_zero_iff z

theorem square_eq_reProdIm :
    square = Set.Ico (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  ext z; simp [Complex.mem_reProdIm]

theorem sub_mem_square_iff_round_eq {z : ℂ} {a : GaussianInt} :
    z - (a : ℂ) ∈ square ↔ round z = a := by
  rw [mem_square_iff_round_eq_zero, round_sub_gaussianInt, sub_eq_zero]

theorem sub_round_mem_square (z : ℂ) : z - (round z : ℂ) ∈ square :=
  sub_mem_square_iff_round_eq.mpr rfl

theorem zero_mem_square : (0 : ℂ) ∈ square := by rw [mem_square_iff_round_eq_zero, round_zero]

theorem norm_sq_le_half_of_mem_square {z : ℂ} (hz : z ∈ square) : ‖z‖ ^ 2 ≤ 1 / 2 := by
  have h := norm_sub_round_sq_le_half z
  rwa [mem_square_iff_round_eq_zero.mp hz, GaussianInt.toComplex_zero, sub_zero] at h

theorem norm_le_inv_sqrt_two_of_mem_square {z : ℂ} (hz : z ∈ square) :
    ‖z‖ ≤ (Real.sqrt 2)⁻¹ := by
  have h := norm_sub_round_le_inv_sqrt_two z
  rwa [mem_square_iff_round_eq_zero.mp hz, GaussianInt.toComplex_zero, sub_zero] at h

theorem norm_lt_one_of_mem_square {z : ℂ} (hz : z ∈ square) : ‖z‖ < 1 := by
  have h := norm_sub_round_lt_one z
  rwa [mem_square_iff_round_eq_zero.mp hz, GaussianInt.toComplex_zero, sub_zero] at h

/-- The topological closure of `square` is the closed square `[-1/2, 1/2] ×ℂ [-1/2, 1/2]`. -/
theorem closure_square :
    closure square = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [square_eq_reProdIm, Complex.closure_reProdIm, closure_Ico (by norm_num)]

/-- The topological interior of `square` is the open square `(-1/2, 1/2) ×ℂ (-1/2, 1/2)`. -/
theorem interior_square :
    interior square = Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [square_eq_reProdIm, Complex.interior_reProdIm, interior_Ico]

theorem measurableSet_square : MeasurableSet square := by
  rw [square_def]; exact (measurableSet_singleton 0).preimage measurable_round

/-- The fundamental square `square` has Lebesgue measure $1$. -/
theorem volume_square : MeasureTheory.volume square = 1 := by
  have hpre : square = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ico (-1 / 2 : ℝ) (1 / 2)) := by
    ext z; simp [Set.mem_preimage, Set.mem_prod]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet)]
  change (volume.prod volume) (Set.Ico (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ico (-1 / 2 : ℝ) (1 / 2)) = 1
  rw [Measure.prod_prod, Real.volume_Ico]; norm_num

/-- The punctured fundamental square $\mathfrak{F}^* = \mathfrak{F} \setminus \{0\}$. -/
def puncturedSquare : Set ℂ := square \ {0}

theorem puncturedSquare_def : puncturedSquare = square \ {0} := rfl

@[simp, grind =] theorem mem_puncturedSquare_iff {z : ℂ} :
    z ∈ puncturedSquare ↔ z ∈ square ∧ z ≠ 0 := Iff.rfl

theorem puncturedSquare_subset_square : puncturedSquare ⊆ square := Set.sdiff_subset

theorem measurableSet_puncturedSquare : MeasurableSet puncturedSquare :=
  measurableSet_square.diff (measurableSet_singleton 0)

/-- The punctured fundamental square `puncturedSquare` has Lebesgue measure $1$. -/
theorem volume_puncturedSquare : MeasureTheory.volume puncturedSquare = 1 := by
  rw [puncturedSquare_def, measure_sdiff_null (measure_singleton (0 : ℂ)), volume_square]

/-- The irrational fundamental square $\mathfrak{F}' = \mathfrak{F} \setminus \mathbb{Q}(i)$. -/
def irrationalSquare : Set ℂ := square \ {z : ℂ | GaussianInt.IsGaussianRational z}

theorem irrationalSquare_def :
    irrationalSquare = square \ {z : ℂ | GaussianInt.IsGaussianRational z} := rfl

@[simp, grind =] theorem mem_irrationalSquare_iff {z : ℂ} :
    z ∈ irrationalSquare ↔ z ∈ square ∧ ¬ GaussianInt.IsGaussianRational z := Iff.rfl

theorem ne_zero_of_mem_irrationalSquare {z : ℂ} (hz : z ∈ irrationalSquare) : z ≠ 0 := by
  rintro rfl; exact hz.2 GaussianInt.isGaussianRational_zero

theorem irrationalSquare_subset_puncturedSquare : irrationalSquare ⊆ puncturedSquare :=
  fun _ hz ↦ ⟨hz.1, ne_zero_of_mem_irrationalSquare hz⟩

theorem irrationalSquare_subset_square : irrationalSquare ⊆ square := Set.sdiff_subset

/-- The set of Gaussian rationals $\mathbb{Q}(i) \subseteq \mathbb{C}$ is countable. -/
theorem countable_isGaussianRational : {z : ℂ | GaussianInt.IsGaussianRational z}.Countable := by
  refine (Set.countable_range (fun p : GaussianInt × GaussianInt ↦ (p.1 : ℂ) / (p.2 : ℂ))).mono ?_
  intro z hz
  obtain ⟨a, q, _, rfl⟩ := (GaussianInt.isGaussianRational_iff z).mp hz
  exact ⟨(a, q), rfl⟩

/-- The set of Gaussian rationals $\mathbb{Q}(i) \subseteq \mathbb{C}$ has Lebesgue measure $0$. -/
theorem volume_isGaussianRational :
    MeasureTheory.volume {z : ℂ | GaussianInt.IsGaussianRational z} = 0 :=
  countable_isGaussianRational.measure_zero volume

theorem measurableSet_irrationalSquare : MeasurableSet irrationalSquare :=
  measurableSet_square.diff countable_isGaussianRational.measurableSet

/-- The irrational fundamental square `irrationalSquare` has Lebesgue measure $1$. -/
theorem volume_irrationalSquare : MeasureTheory.volume irrationalSquare = 1 := by
  rw [irrationalSquare_def, measure_sdiff_null volume_isGaussianRational, volume_square]

/-- The rational part `square \ irrationalSquare` has Lebesgue measure $0$. -/
theorem volume_square_diff_irrationalSquare :
    MeasureTheory.volume (square \ irrationalSquare) = 0 :=
  measure_mono_null (fun _ hz ↦ not_not.mp fun h ↦ hz.2 ⟨hz.1, h⟩) volume_isGaussianRational

/-! ### Inversion geometry of the fundamental square -/

/-- The closed exterior $\overline{\mathbb{E}}(c) = \{w \in \mathbb{C} \mid 1 \le \|w - c\|\}$
of the unit disk centered at `c`. -/
noncomputable def closedExterior (c : ℂ) : Set ℂ := (Metric.ball c 1)ᶜ

/-- The open exterior $\mathbb{E}(c) = \{w \in \mathbb{C} \mid 1 < \|w - c\|\}$ of the closed unit
disk centered at `c`. -/
noncomputable def openExterior (c : ℂ) : Set ℂ := (Metric.closedBall c 1)ᶜ

theorem closedExterior_def (c : ℂ) : closedExterior c = (Metric.ball c 1)ᶜ := rfl

theorem openExterior_def (c : ℂ) : openExterior c = (Metric.closedBall c 1)ᶜ := rfl

@[simp, grind =] theorem mem_closedExterior_iff {c w : ℂ} :
    w ∈ closedExterior c ↔ 1 ≤ ‖w - c‖ := by
  rw [closedExterior_def, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]

@[simp, grind =] theorem mem_openExterior_iff {c w : ℂ} : w ∈ openExterior c ↔ 1 < ‖w - c‖ := by
  rw [openExterior_def, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]

theorem openExterior_subset_closedExterior (c : ℂ) : openExterior c ⊆ closedExterior c :=
  fun _ hw ↦ mem_closedExterior_iff.mpr (mem_openExterior_iff.mp hw).le

theorem isClosed_closedExterior (c : ℂ) : IsClosed (closedExterior c) :=
  Metric.isOpen_ball.isClosed_compl

theorem isOpen_openExterior (c : ℂ) : IsOpen (openExterior c) :=
  Metric.isClosed_closedBall.isOpen_compl

theorem measurableSet_closedExterior (c : ℂ) : MeasurableSet (closedExterior c) :=
  (isClosed_closedExterior c).measurableSet

theorem measurableSet_openExterior (c : ℂ) : MeasurableSet (openExterior c) :=
  (isOpen_openExterior c).measurableSet

/-- The closure of `openExterior c` equals `closedExterior c`. -/
theorem closure_openExterior (c : ℂ) : closure (openExterior c) = closedExterior c := by
  refine subset_antisymm
    (closure_minimal (openExterior_subset_closedExterior c) (isClosed_closedExterior c)) ?_
  intro w hw
  rw [mem_closedExterior_iff] at hw
  have hpos : 0 < ‖w - c‖ := lt_of_lt_of_le zero_lt_one hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := ε / (2 * ‖w - c‖)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmul : δ * ‖w - c‖ = ε / 2 := by dsimp [δ]; field_simp [hpos.ne']
  refine ⟨c + (1 + δ) • (w - c), ?_, ?_⟩
  · rw [mem_openExterior_iff, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · rw [dist_eq_norm, show w - (c + (1 + δ) • (w - c)) = -(δ • (w - c)) by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
      norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]; linarith

private lemma norm_inv_sub_sq_eq {z c : ℂ} (hz : z ≠ 0) (hc : ‖c‖ = 1) :
    ‖z⁻¹ - c‖ ^ 2 - 1 = (1 - 2 * (c * z).re) / ‖z‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have h1 : z⁻¹ - c = (1 - c * z) / z := by field_simp [hz]
  have hmul : ‖1 - c * z‖ ^ 2 = 1 - 2 * (c * z).re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcz : ‖c * z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_mul, hc, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hcz
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith [hcz]
  rw [h1, norm_div, div_pow, hmul, div_sub_one hz_pos.ne']; ring

private lemma re_mul_le_half_iff_le_norm_inv_sub {z c : ℂ} (hz : z ≠ 0) (hc : ‖c‖ = 1) :
    (c * z).re ≤ 1 / 2 ↔ 1 ≤ ‖z⁻¹ - c‖ := by
  have hz_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hsq : 1 ≤ ‖z⁻¹ - c‖ ↔ 0 ≤ ‖z⁻¹ - c‖ ^ 2 - 1 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (z⁻¹ - c)], fun h ↦ by nlinarith [norm_nonneg (z⁻¹ - c)]⟩
  rw [hsq, norm_inv_sub_sq_eq hz hc, div_nonneg_iff]
  exact ⟨fun h ↦ Or.inl ⟨by linarith, hz_pos.le⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith⟩

private lemma re_mul_lt_half_iff_lt_norm_inv_sub {z c : ℂ} (hz : z ≠ 0) (hc : ‖c‖ = 1) :
    (c * z).re < 1 / 2 ↔ 1 < ‖z⁻¹ - c‖ := by
  have hz_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hsq : 1 < ‖z⁻¹ - c‖ ↔ 0 < ‖z⁻¹ - c‖ ^ 2 - 1 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (z⁻¹ - c)], fun h ↦ by nlinarith [norm_nonneg (z⁻¹ - c)]⟩
  rw [hsq, norm_inv_sub_sq_eq hz hc, div_pos_iff]
  exact ⟨fun h ↦ Or.inl ⟨by linarith, hz_pos⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith⟩

theorem neg_half_le_re_iff_le_norm_inv_add_one {z : ℂ} (hz : z ≠ 0) :
    -1 / 2 ≤ z.re ↔ 1 ≤ ‖z⁻¹ + 1‖ := by
  have h := re_mul_le_half_iff_le_norm_inv_sub hz (c := -1) (by simp)
  simpa [sub_neg_eq_add, neg_re] using (⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩ :
    -1 / 2 ≤ z.re ↔ -z.re ≤ 1 / 2).trans (by simpa [neg_re] using h)

theorem re_lt_half_iff_lt_norm_inv_sub_one {z : ℂ} (hz : z ≠ 0) :
    z.re < 1 / 2 ↔ 1 < ‖z⁻¹ - 1‖ := by
  simpa using re_mul_lt_half_iff_lt_norm_inv_sub hz (c := 1) (by simp)

theorem re_le_half_iff_le_norm_inv_sub_one {z : ℂ} (hz : z ≠ 0) :
    z.re ≤ 1 / 2 ↔ 1 ≤ ‖z⁻¹ - 1‖ := by
  simpa using re_mul_le_half_iff_le_norm_inv_sub hz (c := 1) (by simp)

theorem neg_half_le_im_iff_le_norm_inv_sub_I {z : ℂ} (hz : z ≠ 0) :
    -1 / 2 ≤ z.im ↔ 1 ≤ ‖z⁻¹ - Complex.I‖ := by
  have h := re_mul_le_half_iff_le_norm_inv_sub hz (c := Complex.I) Complex.norm_I
  rw [Complex.I_mul_re] at h
  exact (⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩ : -1 / 2 ≤ z.im ↔ -z.im ≤ 1 / 2).trans h

theorem im_lt_half_iff_lt_norm_inv_add_I {z : ℂ} (hz : z ≠ 0) :
    z.im < 1 / 2 ↔ 1 < ‖z⁻¹ + Complex.I‖ := by
  simpa [sub_neg_eq_add] using re_mul_lt_half_iff_lt_norm_inv_sub hz (c := -Complex.I) (by simp)

theorem im_le_half_iff_le_norm_inv_add_I {z : ℂ} (hz : z ≠ 0) :
    z.im ≤ 1 / 2 ↔ 1 ≤ ‖z⁻¹ + Complex.I‖ := by
  simpa [sub_neg_eq_add] using re_mul_le_half_iff_le_norm_inv_sub hz (c := -Complex.I) (by simp)

/-- Exact image of the punctured fundamental square under complex inversion $z \mapsto z^{-1}$:
$\iota(\mathfrak{F}^*) = \overline{\mathbb{E}}(-1) \cap \overline{\mathbb{E}}(i) \cap
\mathbb{E}(1) \cap \mathbb{E}(-i)$. -/
theorem image_inv_puncturedSquare :
    (fun z : ℂ ↦ z⁻¹) '' puncturedSquare =
      closedExterior (-1) ∩ closedExterior Complex.I ∩ openExterior 1 ∩
        openExterior (-Complex.I) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    have ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := mem_square_iff.mp hz.1
    simp only [Set.mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff, sub_neg_eq_add]
    exact ⟨⟨⟨(neg_half_le_re_iff_le_norm_inv_add_one hz.2).mp hre1,
        (neg_half_le_im_iff_le_norm_inv_sub_I hz.2).mp him1⟩,
        (re_lt_half_iff_lt_norm_inv_sub_one hz.2).mp hre2⟩,
      (im_lt_half_iff_lt_norm_inv_add_I hz.2).mp him2⟩
  · intro hw
    simp only [Set.mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff,
      sub_neg_eq_add] at hw
    obtain ⟨⟨⟨hwm1, hwi⟩, hw1⟩, hwmi⟩ := hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw1
    have hwinv : w⁻¹ ≠ 0 := inv_ne_zero hw0
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    rw [mem_puncturedSquare_iff, mem_square_iff]
    exact ⟨⟨⟨(neg_half_le_re_iff_le_norm_inv_add_one hwinv).mpr (by rwa [inv_inv]),
        (re_lt_half_iff_lt_norm_inv_sub_one hwinv).mpr (by rwa [inv_inv])⟩,
      ⟨(neg_half_le_im_iff_le_norm_inv_sub_I hwinv).mpr (by rwa [inv_inv]),
        (im_lt_half_iff_lt_norm_inv_add_I hwinv).mpr (by rwa [inv_inv])⟩⟩, hwinv⟩

/-- Sharpness witness: replacing `openExterior (-Complex.I)` by `openExterior Complex.I` in
`image_inv_puncturedSquare` yields a strictly different set (witnessed by `-Complex.I`). -/
theorem image_inv_puncturedSquare_ne_repeated_openExterior_I :
    (fun z : ℂ ↦ z⁻¹) '' puncturedSquare ≠
      closedExterior (-1) ∩ closedExterior Complex.I ∩ openExterior 1 ∩
        openExterior Complex.I := by
  intro heq
  have hmem : (-Complex.I : ℂ) ∈ closedExterior (-1) ∩ closedExterior Complex.I ∩ openExterior 1 ∩
      openExterior Complex.I := by
    simp only [Set.mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff, sub_neg_eq_add]
    have hns : ∀ w : ℂ, 1 < Complex.normSq w → 1 < ‖w‖ := fun w h ↦ by
      rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg w]
    refine ⟨⟨⟨(hns _ ?_).le, ?_⟩, hns _ ?_⟩, hns _ ?_⟩
    · simp [Complex.normSq_apply]
    · exact (hns _ (by norm_num [Complex.normSq_apply])).le
    · simp [Complex.normSq_apply]
    · norm_num [Complex.normSq_apply]
  rw [← heq, image_inv_puncturedSquare] at hmem
  have hbad := mem_openExterior_iff.mp hmem.2
  rw [sub_self, norm_zero] at hbad; linarith

/-- Image of `closure square \ {0}` under inversion $z \mapsto z^{-1}$: the intersection of the
four closed exteriors with $0$ removed (since $0$ has distance $1$ from all four points
$\pm 1, \pm i$). -/
theorem image_inv_closure_square_diff_zero :
    (fun z : ℂ ↦ z⁻¹) '' (closure square \ {0}) =
      (closedExterior (-1) ∩ closedExterior Complex.I ∩ closedExterior 1 ∩
        closedExterior (-Complex.I)) \ {0} := by
  ext w; constructor
  · rintro ⟨z, ⟨hzcl, hz0⟩, rfl⟩
    rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hzcl
    simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_closedExterior_iff, sub_neg_eq_add,
      Set.mem_singleton_iff]
    exact ⟨⟨⟨⟨(neg_half_le_re_iff_le_norm_inv_add_one hz0).mp hzcl.1.1,
        (neg_half_le_im_iff_le_norm_inv_sub_I hz0).mp hzcl.2.1⟩,
        (re_le_half_iff_le_norm_inv_sub_one hz0).mp hzcl.1.2⟩,
        (im_le_half_iff_le_norm_inv_add_I hz0).mp hzcl.2.2⟩, inv_ne_zero hz0⟩
  · intro hw
    simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_closedExterior_iff, sub_neg_eq_add,
      Set.mem_singleton_iff] at hw
    obtain ⟨⟨⟨⟨hwm1, hwi⟩, hw1⟩, hwmi⟩, hw0⟩ := hw
    have hwinv : w⁻¹ ≠ 0 := inv_ne_zero hw0
    refine ⟨w⁻¹, ⟨?_, hwinv⟩, inv_inv w⟩
    rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨(neg_half_le_re_iff_le_norm_inv_add_one hwinv).mpr (by rwa [inv_inv]),
        (re_le_half_iff_le_norm_inv_sub_one hwinv).mpr (by rwa [inv_inv])⟩,
      ⟨(neg_half_le_im_iff_le_norm_inv_sub_I hwinv).mpr (by rwa [inv_inv]),
        (im_le_half_iff_le_norm_inv_add_I hwinv).mpr (by rwa [inv_inv])⟩⟩

/-- Under Lean's totalized inversion ($0^{-1} = 0$), the unpunctured closed square maps onto the
full intersection of the four closed exteriors. -/
theorem image_inv_closure_square :
    (fun z : ℂ ↦ z⁻¹) '' closure square =
      closedExterior (-1) ∩ closedExterior Complex.I ∩ closedExterior 1 ∩
        closedExterior (-Complex.I) := by
  have h0_ext : (0 : ℂ) ∈ closedExterior (-1) ∩ closedExterior Complex.I ∩ closedExterior 1 ∩
      closedExterior (-Complex.I) := by simp
  ext w
  by_cases hw : w = 0
  · subst hw; simp only [h0_ext, iff_true, Set.mem_image]
    exact ⟨0, subset_closure zero_mem_square, inv_zero⟩
  · have hmem := Set.ext_iff.mp image_inv_closure_square_diff_zero w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hw, not_false_eq_true, and_true] at hmem
    rw [← hmem]
    refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, ⟨hz, ?_⟩, h⟩, fun ⟨z, ⟨hz, _⟩, h⟩ ↦ ⟨z, hz, h⟩⟩
    rintro rfl; exact hw (by simpa using h.symm)

/-- The puncture `\ {0}` in `image_inv_closure_square_diff_zero` cannot be dropped, since `0`
lies in all four closed exteriors but not in `(·)⁻¹ '' (closure square \ {0})`. -/
theorem image_inv_closure_square_diff_zero_ne_inter :
    (fun z : ℂ ↦ z⁻¹) '' (closure square \ {0}) ≠
      closedExterior (-1) ∩ closedExterior Complex.I ∩ closedExterior 1 ∩
        closedExterior (-Complex.I) := by
  intro heq
  have h0 : (0 : ℂ) ∈ closedExterior (-1) ∩ closedExterior Complex.I ∩ closedExterior 1 ∩
      closedExterior (-Complex.I) := by simp
  rw [← heq] at h0; rcases h0 with ⟨z, ⟨_, hz0⟩, hinv⟩; exact inv_ne_zero hz0 hinv

/-- Every element of `puncturedSquare` has inverse norm at least `√2`. -/
theorem sqrt_two_le_norm_inv_of_mem_puncturedSquare {z : ℂ} (hz : z ∈ puncturedSquare) :
    Real.sqrt 2 ≤ ‖z⁻¹‖ := by
  rw [norm_inv, ← inv_inv (Real.sqrt 2)]
  exact inv_anti₀ (norm_pos_iff.mpr hz.2) (norm_le_inv_sqrt_two_of_mem_square hz.1)

/-- For `z ∈ puncturedSquare` and every Gaussian integer unit `u ∈ {±1, ±i}`,
`1 ≤ ‖z⁻¹ - (u : ℂ)‖`. -/
theorem one_le_norm_inv_sub_unit_of_mem_puncturedSquare {z : ℂ} (hz : z ∈ puncturedSquare)
    {u : GaussianInt} (hu : IsUnit u) : 1 ≤ ‖z⁻¹ - (u : ℂ)‖ := by
  have hinv : z⁻¹ ∈ closedExterior (-1) ∩ closedExterior Complex.I ∩ openExterior 1 ∩
      openExterior (-Complex.I) := by rw [← image_inv_puncturedSquare]; exact ⟨z, hz, rfl⟩
  simp only [Set.mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff] at hinv
  rcases GaussianInt.isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl
  · rw [GaussianInt.toComplex_one]; exact hinv.1.2.le
  · rw [GaussianInt.toComplex_neg, GaussianInt.toComplex_one]; exact hinv.1.1.1
  · rw [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I by simp [GaussianInt.toComplex_def]]
    exact hinv.1.1.2
  · rw [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I by simp [GaussianInt.toComplex_def]]
    exact hinv.2.le

/-- For `z ∈ puncturedSquare`, `round z⁻¹` has algebraic norm at least $2$. -/
theorem two_le_norm_round_inv_of_mem_puncturedSquare {z : ℂ} (hz : z ∈ puncturedSquare) :
    2 ≤ (round z⁻¹).norm := by
  have hnn : 0 ≤ (round z⁻¹).norm := GaussianInt.norm_nonneg _
  have hne0 : (round z⁻¹).norm ≠ 0 := by
    intro h0
    have hlt : ‖z⁻¹‖ < 1 := by
      have h := norm_sub_round_lt_one z⁻¹
      rwa [GaussianInt.norm_eq_zero.mp h0, GaussianInt.toComplex_zero, sub_zero] at h
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [sqrt_two_le_norm_inv_of_mem_puncturedSquare hz]
  have hne1 : (round z⁻¹).norm ≠ 1 := fun h1 ↦ by
    have hu := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (round z⁻¹)).mp h1
    linarith [one_le_norm_inv_sub_unit_of_mem_puncturedSquare hz hu, norm_sub_round_lt_one z⁻¹]
  omega

/-- For `z ∈ puncturedSquare`, `round z⁻¹` has Euclidean norm at least `√2`. -/
theorem sqrt_two_le_norm_toComplex_round_inv_of_mem_puncturedSquare {z : ℂ}
    (hz : z ∈ puncturedSquare) : Real.sqrt 2 ≤ ‖(round z⁻¹ : ℂ)‖ := by
  rw [norm_toComplex_eq_sqrt_norm]
  exact Real.sqrt_le_sqrt (by exact_mod_cast two_le_norm_round_inv_of_mem_puncturedSquare hz)

theorem round_inv_ne_zero_of_mem_puncturedSquare {z : ℂ} (hz : z ∈ puncturedSquare) :
    round z⁻¹ ≠ 0 := fun h ↦ by
  have h2 := two_le_norm_round_inv_of_mem_puncturedSquare hz
  rw [h, Zsqrtd.norm_zero] at h2; omega

theorem not_isUnit_round_inv_of_mem_puncturedSquare {z : ℂ} (hz : z ∈ puncturedSquare) :
    ¬ IsUnit (round z⁻¹) := fun hu ↦ by
  have h1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (round z⁻¹)).mpr hu
  have h2 := two_le_norm_round_inv_of_mem_puncturedSquare hz; omega

/-! ### Complex Gauss map, remainders, termination, and Hurwitz digits -/

/-- The complex Gauss map $T : \mathbb{C} \to \mathfrak{F}$, defined by $T(0) = 0$ and
$T(z) = z^{-1} - [z^{-1}]$ for $z \ne 0$. -/
noncomputable def gaussMap (z : ℂ) : ℂ :=
  if z = 0 then 0 else z⁻¹ - (round z⁻¹ : ℂ)

theorem gaussMap_def (z : ℂ) :
    gaussMap z = if z = 0 then 0 else z⁻¹ - (round z⁻¹ : ℂ) := rfl

@[simp, grind =] theorem gaussMap_zero : gaussMap 0 = 0 := by simp [gaussMap_def]

theorem gaussMap_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    gaussMap z = z⁻¹ - (round z⁻¹ : ℂ) := by simp [gaussMap_def, hz]

theorem gaussMap_mem_square (z : ℂ) : gaussMap z ∈ square := by
  by_cases hz : z = 0
  · subst hz; rw [gaussMap_zero]; exact zero_mem_square
  · rw [gaussMap_of_ne_zero hz]; exact sub_round_mem_square z⁻¹

/-- The complex Gauss map `gaussMap` is measurable. -/
theorem measurable_gaussMap : Measurable gaussMap :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_inv.sub ((measurable_of_countable _).comp (measurable_round.comp measurable_inv)))

/-- `gaussMap` preserves and reflects membership in $\mathbb{Q}(i)$. -/
theorem isGaussianRational_gaussMap_iff (z : ℂ) :
    GaussianInt.IsGaussianRational (gaussMap z) ↔ GaussianInt.IsGaussianRational z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [gaussMap_of_ne_zero hz, sub_eq_add_neg, ← GaussianInt.toComplex_neg,
      GaussianInt.isGaussianRational_add_gaussianInt_iff, GaussianInt.isGaussianRational_inv_iff]

theorem gaussMap_ne_zero_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) : gaussMap z ≠ 0 :=
  fun h0 ↦ hz ((isGaussianRational_gaussMap_iff z).mp (h0 ▸ GaussianInt.isGaussianRational_zero))

theorem gaussMap_mem_irrationalSquare {z : ℂ} (hz : ¬ GaussianInt.IsGaussianRational z) :
    gaussMap z ∈ irrationalSquare :=
  ⟨gaussMap_mem_square z, mt (isGaussianRational_gaussMap_iff z).mp hz⟩

/-- The $n$-th Hurwitz remainder $r_n(z) = T^n(z - [z]) \in \mathfrak{F}$. -/
noncomputable def rem (z : ℂ) (n : ℕ) : ℂ := gaussMap^[n] (z - (round z : ℂ))

theorem rem_def (z : ℂ) (n : ℕ) : rem z n = gaussMap^[n] (z - (round z : ℂ)) := rfl

@[simp, grind =] theorem rem_zero (z : ℂ) : rem z 0 = z - (round z : ℂ) := rfl

@[simp, grind =] theorem rem_succ (z : ℂ) (n : ℕ) : rem z (n + 1) = gaussMap (rem z n) :=
  Function.iterate_succ_apply' gaussMap n (z - (round z : ℂ))

theorem rem_mem_square (z : ℂ) (n : ℕ) : rem z n ∈ square := by
  cases n with
  | zero => exact sub_round_mem_square z
  | succ n => rw [rem_succ]; exact gaussMap_mem_square _

theorem rem_of_mem_square {z : ℂ} (hz : z ∈ square) (n : ℕ) : rem z n = gaussMap^[n] z := by
  rw [rem_def, mem_square_iff_round_eq_zero.mp hz, GaussianInt.toComplex_zero, sub_zero]

@[simp, grind =] theorem rem_add_gaussianInt (z : ℂ) (a : GaussianInt) (n : ℕ) :
    rem (z + (a : ℂ)) n = rem z n := by
  rw [rem_def, rem_def, round_add_gaussianInt, GaussianInt.toComplex_add]; congr 1; ring

@[simp, grind =] theorem rem_gaussianInt (a : GaussianInt) (n : ℕ) : rem (a : ℂ) n = 0 := by
  induction n with
  | zero => simp [round_gaussianInt]
  | succ n ih => rw [rem_succ, ih, gaussMap_zero]

theorem rem_rem (z : ℂ) (m n : ℕ) : rem (rem z m) n = rem z (m + n) := by
  rw [rem_of_mem_square (rem_mem_square z m), rem_def, rem_def,
    ← Function.iterate_add_apply, add_comm]

theorem rem_eq_zero_of_eq_zero {z : ℂ} {n : ℕ} (h : rem z n = 0) : rem z (n + 1) = 0 := by
  rw [rem_succ, h, gaussMap_zero]

theorem rem_eq_zero_of_le {z : ℂ} {m n : ℕ} (hmn : m ≤ n) (hm : rem z m = 0) : rem z n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact hm
  | succ k ih => exact rem_eq_zero_of_eq_zero ih

/-- For each `n : ℕ`, the $n$-th Hurwitz remainder map `z ↦ rem z n` is measurable. -/
theorem measurable_rem (n : ℕ) : Measurable (fun z : ℂ ↦ rem z n) :=
  (measurable_gaussMap.iterate n).comp
    (measurable_id.sub ((measurable_of_countable _).comp measurable_round))

theorem isGaussianRational_rem_iff (z : ℂ) (n : ℕ) :
    GaussianInt.IsGaussianRational (rem z n) ↔ GaussianInt.IsGaussianRational z := by
  induction n with
  | zero =>
    rw [rem_zero, sub_eq_add_neg, ← GaussianInt.toComplex_neg,
      GaussianInt.isGaussianRational_add_gaussianInt_iff]
  | succ n ih => rw [rem_succ, isGaussianRational_gaussMap_iff, ih]

theorem rem_ne_zero_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) (n : ℕ) : rem z n ≠ 0 :=
  fun h0 ↦ hz ((isGaussianRational_rem_iff z n).mp (h0 ▸ GaussianInt.isGaussianRational_zero))

private lemma exists_iterate_gaussMap_eq_zero_of_div (m : ℕ) :
    ∀ a q : GaussianInt, a.norm.natAbs = m → q ≠ 0 → (a : ℂ) / (q : ℂ) ∈ square →
      ∃ n : ℕ, gaussMap^[n] ((a : ℂ) / (q : ℂ)) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a q hm hq hmem
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha, GaussianInt.toComplex_zero]⟩
    · have haC : (a : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr ha
      have hqC : (q : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
      set c : GaussianInt := round ((q : ℂ) / (a : ℂ))
      set r : GaussianInt := q - a * c
      have hT : gaussMap ((a : ℂ) / (q : ℂ)) = (r : ℂ) / (a : ℂ) := by
        rw [gaussMap_of_ne_zero (div_ne_zero haC hqC), inv_div]
        simp only [r, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
        field_simp [haC]; rfl
      have hTmem : (r : ℂ) / (a : ℂ) ∈ square := hT ▸ gaussMap_mem_square _
      have hr_lt_a : r.norm.natAbs < m := by
        subst hm
        have hlt_norm : ‖(r : ℂ)‖ < ‖(a : ℂ)‖ := by
          have := norm_lt_one_of_mem_square hTmem
          rwa [norm_div, div_lt_one (norm_pos_iff.mpr haC)] at this
        have hlt_sq : (r.norm : ℝ) < (a.norm : ℝ) := by
          rw [← norm_toComplex_sq_eq_norm, ← norm_toComplex_sq_eq_norm]
          nlinarith [norm_nonneg (r : ℂ)]
        have hlt_int : r.norm < a.norm := by exact_mod_cast hlt_sq
        have := GaussianInt.norm_nonneg r; have := GaussianInt.norm_nonneg a; omega
      obtain ⟨k, hk⟩ := ih r.norm.natAbs hr_lt_a r a rfl ha hTmem
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hT, hk]⟩

/-- **Euclidean termination theorem for Hurwitz continued fractions**: a complex number is a
Gaussian rational if and only if some Hurwitz remainder vanishes. -/
theorem isGaussianRational_iff_exists_rem_eq_zero (z : ℂ) :
    GaussianInt.IsGaussianRational z ↔ ∃ n : ℕ, rem z n = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦
    (isGaussianRational_rem_iff z n).mp (hn ▸ GaussianInt.isGaussianRational_zero)⟩
  obtain ⟨a, q, hq, rfl⟩ := (GaussianInt.isGaussianRational_iff z).mp hz
  have hqC : (q : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  set r₀ : GaussianInt := a - q * round ((a : ℂ) / (q : ℂ))
  have hsub : (a : ℂ) / (q : ℂ) - (round ((a : ℂ) / (q : ℂ)) : ℂ) = (r₀ : ℂ) / (q : ℂ) := by
    simp only [r₀, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]; field_simp [hqC]
  obtain ⟨n, hn⟩ := exists_iterate_gaussMap_eq_zero_of_div r₀.norm.natAbs r₀ q rfl hq
    (hsub ▸ sub_round_mem_square _)
  exact ⟨n, by rw [rem_def, hsub, hn]⟩

/-- The Hurwitz continued fraction digits (partial quotients) $a_n(z) \in \mathbb{Z}[i]$, with
$a_0(z) = [z]$, $a_{n+1}(z) = [r_n(z)^{-1}]$ when $r_n(z) \ne 0$, and $a_{n+1}(z) = 0$ after
termination. -/
noncomputable def digit (z : ℂ) : ℕ → GaussianInt
  | 0 => round z
  | n + 1 => if rem z n = 0 then 0 else round (rem z n)⁻¹

@[simp, grind =] theorem digit_zero (z : ℂ) : digit z 0 = round z := rfl

theorem digit_succ (z : ℂ) (n : ℕ) :
    digit z (n + 1) = if rem z n = 0 then 0 else round (rem z n)⁻¹ := rfl

theorem digit_succ_of_ne_zero {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    digit z (n + 1) = round (rem z n)⁻¹ := by simp [digit_succ, h]

theorem digit_succ_of_eq_zero {z : ℂ} {n : ℕ} (h : rem z n = 0) :
    digit z (n + 1) = 0 := by simp [digit_succ, h]

theorem digit_add_gaussianInt_zero (z : ℂ) (a : GaussianInt) :
    digit (z + (a : ℂ)) 0 = digit z 0 + a := round_add_gaussianInt z a

@[simp, grind =] theorem digit_add_gaussianInt_succ (z : ℂ) (a : GaussianInt) (n : ℕ) :
    digit (z + (a : ℂ)) (n + 1) = digit z (n + 1) := by simp only [digit_succ, rem_add_gaussianInt]

theorem digit_add_succ_eq_digit_rem (z : ℂ) (m n : ℕ) :
    digit z (m + n + 1) = digit (rem z m) (n + 1) := by simp only [digit_succ, rem_rem]

theorem digit_succ_eq_digit_rem (z : ℂ) (n : ℕ) :
    digit z (n + 1) = digit (rem z n) 1 := by simpa using digit_add_succ_eq_digit_rem z n 0

@[simp, grind =] theorem round_gaussMap (z : ℂ) : round (gaussMap z) = 0 :=
  mem_square_iff_round_eq_zero.mp (gaussMap_mem_square z)

theorem digit_gaussMap_zero (z : ℂ) : digit (gaussMap z) 0 = 0 := round_gaussMap z

/-- On `square`, applying `gaussMap` shifts the positive-index Hurwitz digits by one. -/
theorem digit_gaussMap {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    digit (gaussMap z) (n + 1) = digit z (n + 2) := by
  have h1 : rem z 1 = gaussMap z := by rw [rem_of_mem_square hz, Function.iterate_one]
  rw [← h1, ← digit_add_succ_eq_digit_rem z 1 n, show 1 + n + 1 = n + 2 by omega]

/-- For each `n : ℕ`, the $n$-th Hurwitz digit map `z ↦ digit z n` is measurable. -/
theorem measurable_digit (n : ℕ) : Measurable (fun z : ℂ ↦ digit z n) := by
  cases n with
  | zero => exact measurable_round
  | succ n =>
    exact Measurable.ite ((measurableSet_singleton 0).preimage (measurable_rem n))
      measurable_const (measurable_round.comp (measurable_inv.comp (measurable_rem n)))

/-- Fundamental continued-fraction step: when `rem z n ≠ 0`,
`(rem z n)⁻¹ = (digit z (n + 1) : ℂ) + rem z (n + 1)`. -/
theorem inv_rem_eq_digit_add_rem {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    (rem z n)⁻¹ = (digit z (n + 1) : ℂ) + rem z (n + 1) := by
  rw [digit_succ_of_ne_zero h, rem_succ, gaussMap_of_ne_zero h]; ring

theorem two_le_norm_digit_succ {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    2 ≤ (digit z (n + 1)).norm := by
  rw [digit_succ_of_ne_zero h]
  exact two_le_norm_round_inv_of_mem_puncturedSquare ⟨rem_mem_square z n, h⟩

theorem sqrt_two_le_norm_digit_succ {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    Real.sqrt 2 ≤ ‖(digit z (n + 1) : ℂ)‖ := by
  rw [digit_succ_of_ne_zero h]
  exact sqrt_two_le_norm_toComplex_round_inv_of_mem_puncturedSquare ⟨rem_mem_square z n, h⟩

/-- For every non-Gaussian-rational complex number and every `n ≥ 1`,
`√2 ≤ ‖(digit z n : ℂ)‖`. -/
theorem sqrt_two_le_norm_digit_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 ≤ ‖(digit z n : ℂ)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sqrt_two_le_norm_digit_succ (rem_ne_zero_of_not_isGaussianRational hz k)

/-! ### Nontrivial positive and negative witnesses -/

theorem zero_notMem_puncturedSquare : (0 : ℂ) ∉ puncturedSquare := fun h ↦ h.2 rfl

theorem neg_half_mem_square : (-1 / 2 : ℂ) ∈ square := by rw [mem_square_iff]; norm_num

theorem half_notMem_square : (1 / 2 : ℂ) ∉ square := by rw [mem_square_iff]; norm_num

theorem neg_half_I_mem_square : (-1 / 2 : ℂ) * Complex.I ∈ square := by
  rw [mem_square_iff]; norm_num

theorem half_I_notMem_square : (1 / 2 : ℂ) * Complex.I ∉ square := by
  rw [mem_square_iff]; norm_num

private lemma sqrt_two_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.45 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.45)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma inv_sqrt_two_sub_one :
    (((Real.sqrt 2 - 1 : ℝ) : ℂ))⁻¹ = ((Real.sqrt 2 + 1 : ℝ) : ℂ) := by
  have hmul : ((Real.sqrt 2 - 1 : ℝ) : ℂ) * ((Real.sqrt 2 + 1 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hsq : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq, Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

private lemma round_inv_sqrt_two_sub_one : round (((Real.sqrt 2 - 1 : ℝ) : ℂ))⁻¹ = 2 := by
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  rw [inv_sqrt_two_sub_one, round_eq_iff,
    show ((2 : GaussianInt) : ℂ) = (2 : ℂ) by simp [GaussianInt.toComplex_def]]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Set.mem_Ico]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The irrational number `√2 - 1` lies in `irrationalSquare`. -/
theorem sqrt_two_sub_one_mem_irrationalSquare :
    ((Real.sqrt 2 - 1 : ℝ) : ℂ) ∈ irrationalSquare := by
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  refine ⟨?_, fun hrat ↦ ?_⟩
  · rw [mem_square_iff]; simp only [Complex.ofReal_re, Complex.ofReal_im, Set.mem_Ico]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have h1 : ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 - 1 : ℝ) : ℂ) + (1 : GaussianInt) := by
      rw [GaussianInt.toComplex_one]; push_cast; ring
    exact GaussianInt.not_isGaussianRational_sqrt_two
      (h1 ▸ (GaussianInt.isGaussianRational_add_gaussianInt_iff _ _).mpr hrat)

/-- The irrational number `√2 - 1` is a fixed point of `gaussMap`. -/
theorem gaussMap_sqrt_two_sub_one :
    gaussMap ((Real.sqrt 2 - 1 : ℝ) : ℂ) = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
  have hw0 := ne_zero_of_mem_irrationalSquare sqrt_two_sub_one_mem_irrationalSquare
  rw [gaussMap_of_ne_zero hw0, round_inv_sqrt_two_sub_one, inv_sqrt_two_sub_one,
    show ((2 : GaussianInt) : ℂ) = (2 : ℂ) by simp [GaussianInt.toComplex_def]]
  push_cast; ring

/-- The Hurwitz continued fraction digits of `√2 - 1` are `a₀ = 0` and `a_{n+1} = 2` for all `n`.
-/
theorem digit_sqrt_two_sub_one :
    digit ((Real.sqrt 2 - 1 : ℝ) : ℂ) 0 = 0 ∧
      ∀ n : ℕ, digit ((Real.sqrt 2 - 1 : ℝ) : ℂ) (n + 1) = 2 := by
  have hw := sqrt_two_sub_one_mem_irrationalSquare
  have hrem : ∀ n : ℕ, rem ((Real.sqrt 2 - 1 : ℝ) : ℂ) n = ((Real.sqrt 2 - 1 : ℝ) : ℂ) :=
    fun n ↦ by rw [rem_of_mem_square hw.1, Function.iterate_fixed gaussMap_sqrt_two_sub_one]
  refine ⟨mem_square_iff_round_eq_zero.mp hw.1, fun n ↦ ?_⟩
  have hne : rem ((Real.sqrt 2 - 1 : ℝ) : ℂ) n ≠ 0 := by
    rw [hrem n]; exact ne_zero_of_mem_irrationalSquare hw
  rw [digit_succ_of_ne_zero hne, hrem n, round_inv_sqrt_two_sub_one]

/-- Explicit $2$-periodic orbit of the complex Gauss map:
$z_1 = (1 - \sqrt{2}/2)(1 + i) \in \mathfrak{F}'$ satisfies $T(T(z_1)) = z_1$, $a_0(z_1) = 0$,
$a_{2k+1}(z_1) = 2 - 2i$, and $a_{2k+2}(z_1) = -2 - 2i$ for all $k \in \mathbb{N}$. -/
theorem two_periodic_witness :
    let z₁ : ℂ := ((1 - Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)
    z₁ ∈ irrationalSquare ∧ gaussMap (gaussMap z₁) = z₁ ∧
      digit z₁ 0 = 0 ∧
      (∀ k : ℕ, digit z₁ (2 * k + 1) = ⟨2, -2⟩) ∧
      (∀ k : ℕ, digit z₁ (2 * k + 2) = ⟨-2, -2⟩) := by
  intro z₁
  set z₂ : ℂ := ((1 - Real.sqrt 2 / 2 : ℝ) : ℂ) * (-1 + Complex.I)
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz₁_sq : z₁ ∈ square := by
    have hre : z₁.re = 1 - Real.sqrt 2 / 2 := by simp [z₁]
    have him : z₁.im = 1 - Real.sqrt 2 / 2 := by simp [z₁]
    rw [mem_square_iff, hre, him]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hz₁_irr : ¬ GaussianInt.IsGaussianRational z₁ := fun hrat ↦ by
    have hsum := hrat.add hrat.conj
    have heq : z₁ + starRingEnd ℂ z₁ = (2 : ℂ) - ((Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp only [z₁]; rw [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
      push_cast; ring
    rw [heq] at hsum
    have h2 : GaussianInt.IsGaussianRational (2 : ℂ) := by
      simpa using GaussianInt.isGaussianRational_natCast 2
    exact GaussianInt.not_isGaussianRational_sqrt_two (by simpa using h2.sub hsum)
  have hz₁_mem : z₁ ∈ irrationalSquare := ⟨hz₁_sq, hz₁_irr⟩
  have hz₁_ne : z₁ ≠ 0 := ne_zero_of_mem_irrationalSquare hz₁_mem
  have hz₁_inv : z₁⁻¹ = ((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) :=
    (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> simp [z₁] <;> nlinarith [hsq2])).symm
  have hround₁ : round z₁⁻¹ = ⟨2, -2⟩ := by
    have hre : ((((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)) -
        ((⟨2, -2⟩ : GaussianInt) : ℂ)).re = Real.sqrt 2 / 2 - 1 := by
      simp [GaussianInt.toComplex_def]; ring
    have him : ((((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)) -
        ((⟨2, -2⟩ : GaussianInt) : ℂ)).im = 1 - Real.sqrt 2 / 2 := by
      simp [GaussianInt.toComplex_def]; ring
    rw [hz₁_inv, round_eq_iff, hre, him]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hT₁ : gaussMap z₁ = z₂ := by
    rw [gaussMap_of_ne_zero hz₁_ne, hround₁, hz₁_inv]
    apply Complex.ext <;> simp [z₂, GaussianInt.toComplex_def] <;> ring
  have hz₂_ne : z₂ ≠ 0 := hT₁ ▸ gaussMap_ne_zero_of_not_isGaussianRational hz₁_irr
  have hz₂_inv : z₂⁻¹ = ((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (-1 - Complex.I) :=
    (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> simp [z₂] <;> nlinarith [hsq2])).symm
  have hround₂ : round z₂⁻¹ = ⟨-2, -2⟩ := by
    have hre : ((((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (-1 - Complex.I)) -
        ((⟨-2, -2⟩ : GaussianInt) : ℂ)).re = 1 - Real.sqrt 2 / 2 := by
      simp [GaussianInt.toComplex_def]; ring
    have him : ((((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) * (-1 - Complex.I)) -
        ((⟨-2, -2⟩ : GaussianInt) : ℂ)).im = 1 - Real.sqrt 2 / 2 := by
      simp [GaussianInt.toComplex_def]; ring
    rw [hz₂_inv, round_eq_iff, hre, him]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hT₂ : gaussMap z₂ = z₁ := by
    rw [gaussMap_of_ne_zero hz₂_ne, hround₂, hz₂_inv]
    apply Complex.ext <;> simp [z₁, GaussianInt.toComplex_def] <;> ring
  have hrem_even : ∀ k : ℕ, rem z₁ (2 * k) = z₁ := fun k ↦ by
    induction k with
    | zero => rw [mul_zero, rem_of_mem_square hz₁_sq, Function.iterate_zero_apply]
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, rem_succ, rem_succ, ih, hT₁, hT₂]
  have hrem_odd : ∀ k : ℕ, rem z₁ (2 * k + 1) = z₂ := fun k ↦ by
    rw [rem_succ, hrem_even k, hT₁]
  refine ⟨hz₁_mem, by rw [hT₁, hT₂], mem_square_iff_round_eq_zero.mp hz₁_sq, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · have hne : rem z₁ (2 * k) ≠ 0 := by rw [hrem_even k]; exact hz₁_ne
    rw [digit_succ_of_ne_zero hne, hrem_even k, hround₁]
  · have hne : rem z₁ (2 * k + 1) ≠ 0 := by rw [hrem_odd k]; exact hz₂_ne
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, digit_succ_of_ne_zero hne, hrem_odd k, hround₂]

end HurwitzContFract
