module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic

import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Function.Floor

/-!
# Foundations of $\alpha$-Hurwitz Complex Continued Fractions

Foundational analytic, geometric, measure-theoretic, and arithmetic theory of
**$\alpha$-Hurwitz complex continued fractions** (`AlphaHurwitzContFract`), parameterized by
$\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}^2$ and reusing `GaussianInt` (`Zsqrtd (-1)`),
`GaussianInt.IsGaussianRational`, and `HurwitzContFract`
(`PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic`):

1. **$\alpha$-shifted rounding (`round`)**: coordinatewise shifted floor
   $\langle \lfloor \mathrm{Re}(z) - \alpha_1 \rfloor + 1,
   \lfloor \mathrm{Im}(z) - \alpha_2 \rfloor + 1 \rangle$, $\mathbb{Z}[i]$-equivariance,
   specialization to `HurwitzContFract.round` at $\alpha = (1/2, 1/2)$, measurability, and
   zero/lattice-point guards on $(0, 1]^2$.
2. **Fundamental $\alpha$-squares (`square`, `puncturedSquare`, `irrationalSquare`)**:
   $U_\alpha = [\alpha_1 - 1, \alpha_1) \times [\alpha_2 - 1, \alpha_2)$, its punctured and
   irrational variants, closure/interior/frontier, compactness, boundedness, measurability, unit
   Lebesgue area, and Lebesgue nullness of the boundary.
3. **The $\alpha$-Gauss map (`gaussMap`), remainders (`rem`), and digits (`digit`)**:
   measurability, $\mathbb{Q}(i)$-invariance, specialization to `HurwitzContFract` at
   $\alpha = (1/2, 1/2)$, remainder shift and invariance identities, and the continued-fraction
   step equation.
4. **Admissible parameter sets (`admissibleSet`, `strictAdmissibleSet`) & corner geometry**:
   genuine Euclidean disk intersections in $\mathbb{C} \cong \mathbb{R}^2$, coordinate bounds
   $0 < \alpha_1, \alpha_2 < 1$, unit-disk containment of $\overline{U_\alpha}$, strict radius
   contraction on `strictAdmissibleSet`, three-corner characterization on the unit circle, and the
   corner-exclusion lemma for rational $\alpha_1$.
5. **Nontrivial positive and negative witnesses**: concrete verification on `(1/2, 1/2)`,
   `(2/3, 1/2)`, `(1/5, 3/5)`, `(2/5, 1/5)`, `(0, 0)`, and `(3/5, 4/5)`.

## Main declarations

- `AlphaHurwitzContFract.round`, `AlphaHurwitzContFract.round_half_half`,
  `AlphaHurwitzContFract.measurable_round`.
- `AlphaHurwitzContFract.square`, `AlphaHurwitzContFract.puncturedSquare`,
  `AlphaHurwitzContFract.irrationalSquare`, `AlphaHurwitzContFract.closure_square`,
  `AlphaHurwitzContFract.interior_square`, `AlphaHurwitzContFract.frontier_square`,
  `AlphaHurwitzContFract.volume_square`, `AlphaHurwitzContFract.volume_frontier_square`.
- `AlphaHurwitzContFract.gaussMap`, `AlphaHurwitzContFract.rem`, `AlphaHurwitzContFract.digit`,
  `AlphaHurwitzContFract.inv_rem_eq_digit_add_rem`.
- `AlphaHurwitzContFract.admissibleSet`, `AlphaHurwitzContFract.strictAdmissibleSet`,
  `AlphaHurwitzContFract.closure_square_subset_closedBall_of_mem_admissibleSet`,
  `AlphaHurwitzContFract.exists_closure_square_subset_closedBall_lt_one_of_mem_strictAdmissibleSet`,
  `AlphaHurwitzContFract.eq_corner_of_mem_closure_square_inter_sphere`,
  `AlphaHurwitzContFract.corner_inv_sub_eq_of_mem_closure_square_inter_sphere`,
  `AlphaHurwitzContFract.norm_inv_sub_lt_one_of_rat_fst`.
- `AlphaHurwitzContFract.two_thirds_half_mem_strictAdmissibleSet`,
  `AlphaHurwitzContFract.one_fifth_three_fifths_mem_admissibleSet`,
  `AlphaHurwitzContFract.two_fifths_one_fifth_mem_admissibleSet`,
  `AlphaHurwitzContFract.zero_notMem_admissibleSet`,
  `AlphaHurwitzContFract.one_fifth_three_fifths_notMem_strictAdmissibleSet`,
  `AlphaHurwitzContFract.three_fifths_four_fifths_notMem_admissibleSet`.

## References

* Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner, *A finiteness condition for complex
  continued fraction algorithms*, arXiv:2406.18689 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlphaHurwitzContFract

open Complex Filter MeasureTheory Set

/-! ### $\alpha$-shifted Gaussian integer rounding -/

private lemma floor_sub_add_one_eq_iff (a x : ℝ) (k : ℤ) :
    ⌊x - a⌋ + 1 = k ↔ x - (k : ℝ) ∈ Set.Ico (a - 1) a := by
  have hfl : ⌊x - a⌋ + 1 = k ↔ ⌊x - a⌋ = k - 1 := by omega
  rw [hfl, Int.floor_eq_iff, Set.mem_Ico]
  push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- $\alpha$-shifted Gaussian integer rounding on $\mathbb{C}$ for parameter
$\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}^2$, returning the unique $a \in \mathbb{Z}[i]$
such that $z - a \in [\alpha_1 - 1, \alpha_1) \times [\alpha_2 - 1, \alpha_2)$. -/
noncomputable def round (α : ℝ × ℝ) (z : ℂ) : GaussianInt :=
  ⟨⌊z.re - α.1⌋ + 1, ⌊z.im - α.2⌋ + 1⟩

theorem round_def (α : ℝ × ℝ) (z : ℂ) :
    round α z = ⟨⌊z.re - α.1⌋ + 1, ⌊z.im - α.2⌋ + 1⟩ := rfl

@[simp, grind =] theorem round_re (α : ℝ × ℝ) (z : ℂ) : (round α z).re = ⌊z.re - α.1⌋ + 1 := rfl

@[simp, grind =] theorem round_im (α : ℝ × ℝ) (z : ℂ) : (round α z).im = ⌊z.im - α.2⌋ + 1 := rfl

theorem round_eq_iff (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) :
    round α z = a ↔
      (z - (a : ℂ)).re ∈ Set.Ico (α.1 - 1) α.1 ∧
        (z - (a : ℂ)).im ∈ Set.Ico (α.2 - 1) α.2 := by
  rw [Zsqrtd.ext_iff, round_re, round_im, floor_sub_add_one_eq_iff, floor_sub_add_one_eq_iff,
    Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

theorem round_eq_zero_iff (α : ℝ × ℝ) (z : ℂ) :
    round α z = 0 ↔ z.re ∈ Set.Ico (α.1 - 1) α.1 ∧ z.im ∈ Set.Ico (α.2 - 1) α.2 := by
  simpa [GaussianInt.toComplex_zero] using round_eq_iff α z 0

@[simp, grind =] theorem round_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) :
    round α (z + (a : ℂ)) = round α z + a := by
  ext
  · simp only [round_re, Zsqrtd.re_add, Complex.add_re, ← GaussianInt.intCast_re]
    rw [show z.re + (a.re : ℝ) - α.1 = (z.re - α.1) + (a.re : ℝ) by ring,
      Int.floor_add_intCast]
    ring
  · simp only [round_im, Zsqrtd.im_add, Complex.add_im, ← GaussianInt.intCast_im]
    rw [show z.im + (a.im : ℝ) - α.2 = (z.im - α.2) + (a.im : ℝ) by ring,
      Int.floor_add_intCast]
    ring

@[simp, grind =] theorem round_sub_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) :
    round α (z - (a : ℂ)) = round α z - a := by
  rw [sub_eq_add_neg, ← GaussianInt.toComplex_neg, round_add_gaussianInt, sub_eq_add_neg]

/-- At $\alpha = (1/2, 1/2)$, $\alpha$-shifted rounding specializes to `HurwitzContFract.round`. -/
@[simp↓, grind =] theorem round_half_half (z : ℂ) :
    round (1 / 2, 1 / 2) z = HurwitzContFract.round z := by
  ext
  · rw [round_re, HurwitzContFract.round_re, ← Int.floor_add_one]
    congr 1; ring
  · rw [round_im, HurwitzContFract.round_im, ← Int.floor_add_one]
    congr 1; ring

theorem sub_round_re_mem_Ico (α : ℝ × ℝ) (z : ℂ) :
    (z - (round α z : ℂ)).re ∈ Set.Ico (α.1 - 1) α.1 :=
  ((round_eq_iff α z (round α z)).mp rfl).1

theorem sub_round_im_mem_Ico (α : ℝ × ℝ) (z : ℂ) :
    (z - (round α z : ℂ)).im ∈ Set.Ico (α.2 - 1) α.2 :=
  ((round_eq_iff α z (round α z)).mp rfl).2

/-- For every parameter $\alpha \in \mathbb{R}^2$, `round α : ℂ → GaussianInt` is Borel
measurable. -/
theorem measurable_round (α : ℝ × ℝ) : Measurable (round α) :=
  (measurable_of_countable (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).comp <|
    ((Int.measurable_floor.comp (Complex.continuous_re.measurable.sub_const α.1)).add_const
      1).prodMk
      ((Int.measurable_floor.comp (Complex.continuous_im.measurable.sub_const α.2)).add_const 1)

/-- When $\alpha \in (0, 1]^2$, `0` rounds to `0`. -/
theorem round_zero_of_mem {α : ℝ × ℝ} (hα : α.1 ∈ Set.Ioc 0 1 ∧ α.2 ∈ Set.Ioc 0 1) :
    round α 0 = 0 := by
  rw [round_eq_zero_iff, Complex.zero_re, Complex.zero_im, Set.mem_Ico, Set.mem_Ico]
  exact ⟨⟨by linarith [hα.1.2], hα.1.1⟩, ⟨by linarith [hα.2.2], hα.2.1⟩⟩

/-- When $\alpha \in (0, 1]^2$, every Gaussian integer rounds to itself. -/
theorem round_gaussianInt_of_mem {α : ℝ × ℝ} (hα : α.1 ∈ Set.Ioc 0 1 ∧ α.2 ∈ Set.Ioc 0 1)
    (a : GaussianInt) : round α (a : ℂ) = a := by
  rw [← zero_add (a : ℂ), round_add_gaussianInt, round_zero_of_mem hα, zero_add]

/-! ### Fundamental $\alpha$-squares -/

/-- The half-open fundamental $\alpha$-square $U_\alpha = \{z \in \mathbb{C} \mid [z]_\alpha = 0\}
= [\alpha_1 - 1, \alpha_1) \times [\alpha_2 - 1, \alpha_2)$. -/
def square (α : ℝ × ℝ) : Set ℂ := {z : ℂ | round α z = 0}

theorem square_def (α : ℝ × ℝ) : square α = {z : ℂ | round α z = 0} := rfl

theorem mem_square_iff_round_eq_zero {α : ℝ × ℝ} {z : ℂ} :
    z ∈ square α ↔ round α z = 0 := Iff.rfl

@[simp, grind =] theorem mem_square_iff {α : ℝ × ℝ} {z : ℂ} :
    z ∈ square α ↔ z.re ∈ Set.Ico (α.1 - 1) α.1 ∧ z.im ∈ Set.Ico (α.2 - 1) α.2 :=
  round_eq_zero_iff α z

theorem square_eq_reProdIm (α : ℝ × ℝ) :
    square α = Set.Ico (α.1 - 1) α.1 ×ℂ Set.Ico (α.2 - 1) α.2 := by
  ext z; simp [Complex.mem_reProdIm]

@[simp↓, grind =] theorem square_half_half : square (1 / 2, 1 / 2) = HurwitzContFract.square := by
  ext z
  rw [mem_square_iff_round_eq_zero, HurwitzContFract.mem_square_iff_round_eq_zero, round_half_half]

theorem sub_mem_square_iff_round_eq {α : ℝ × ℝ} {z : ℂ} {a : GaussianInt} :
    z - (a : ℂ) ∈ square α ↔ round α z = a := by
  rw [mem_square_iff_round_eq_zero, round_sub_gaussianInt, sub_eq_zero]

theorem sub_round_mem_square (α : ℝ × ℝ) (z : ℂ) : z - (round α z : ℂ) ∈ square α :=
  sub_mem_square_iff_round_eq.mpr rfl

/-- Every $z \in \mathbb{C}$ differs from a unique Gaussian integer $a \in \mathbb{Z}[i]$ by an
element of $U_\alpha$. -/
theorem existsUnique_sub_mem_square (α : ℝ × ℝ) (z : ℂ) :
    ∃! a : GaussianInt, z - (a : ℂ) ∈ square α :=
  ⟨round α z, sub_round_mem_square α z, fun _ ha ↦ (sub_mem_square_iff_round_eq.mp ha).symm⟩

theorem zero_mem_square_iff (α : ℝ × ℝ) :
    (0 : ℂ) ∈ square α ↔ α.1 ∈ Set.Ioc 0 1 ∧ α.2 ∈ Set.Ioc 0 1 := by
  rw [mem_square_iff, Complex.zero_re, Complex.zero_im, Set.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Set.mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h2, by linarith⟩, ⟨h4, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, h1⟩, ⟨by linarith, h3⟩⟩⟩

/-- The topological closure of `square α` is the closed square
$[\alpha_1 - 1, \alpha_1] \times [\alpha_2 - 1, \alpha_2]$. -/
theorem closure_square (α : ℝ × ℝ) :
    closure (square α) = Set.Icc (α.1 - 1) α.1 ×ℂ Set.Icc (α.2 - 1) α.2 := by
  rw [square_eq_reProdIm, Complex.closure_reProdIm, closure_Ico (by linarith),
    closure_Ico (by linarith)]

/-- The topological interior of `square α` is the open square
$(\alpha_1 - 1, \alpha_1) \times (\alpha_2 - 1, \alpha_2)$. -/
theorem interior_square (α : ℝ × ℝ) :
    interior (square α) = Set.Ioo (α.1 - 1) α.1 ×ℂ Set.Ioo (α.2 - 1) α.2 := by
  rw [square_eq_reProdIm, Complex.interior_reProdIm, interior_Ico, interior_Ico]

/-- The topological boundary `frontier (square α)` equals the union of its four closed sides. -/
theorem frontier_square (α : ℝ × ℝ) :
    frontier (square α) =
      Set.Icc (α.1 - 1) α.1 ×ℂ {α.2 - 1, α.2} ∪
        {α.1 - 1, α.1} ×ℂ Set.Icc (α.2 - 1) α.2 := by
  rw [square_eq_reProdIm, Complex.frontier_reProdIm, closure_Ico (by linarith),
    closure_Ico (by linarith), frontier_Ico (by linarith), frontier_Ico (by linarith)]

theorem mem_frontier_square_iff {α : ℝ × ℝ} {z : ℂ} :
    z ∈ frontier (square α) ↔
      z ∈ closure (square α) ∧
        (z.re = α.1 - 1 ∨ z.re = α.1 ∨ z.im = α.2 - 1 ∨ z.im = α.2) := by
  rw [frontier_square, closure_square, Set.mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm,
    Complex.mem_reProdIm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (⟨hre, him | him⟩ | ⟨hre | hre, him⟩)
    · exact ⟨⟨hre, by constructor <;> linarith⟩, Or.inr (Or.inr (Or.inl him))⟩
    · exact ⟨⟨hre, by constructor <;> linarith⟩, Or.inr (Or.inr (Or.inr him))⟩
    · exact ⟨⟨by constructor <;> linarith, him⟩, Or.inl hre⟩
    · exact ⟨⟨by constructor <;> linarith, him⟩, Or.inr (Or.inl hre)⟩
  · rintro ⟨⟨hre, him⟩, h | h | h | h⟩
    · exact Or.inr ⟨Or.inl h, him⟩
    · exact Or.inr ⟨Or.inr h, him⟩
    · exact Or.inl ⟨hre, Or.inl h⟩
    · exact Or.inl ⟨hre, Or.inr h⟩

theorem frontier_interior_square (α : ℝ × ℝ) :
    frontier (interior (square α)) = frontier (square α) := by
  rw [interior_square, frontier_square, Complex.frontier_reProdIm, closure_Ioo (by linarith),
    closure_Ioo (by linarith), frontier_Ioo (by linarith), frontier_Ioo (by linarith)]

theorem isOpen_interior_square (α : ℝ × ℝ) : IsOpen (interior (square α)) := isOpen_interior

theorem isBounded_square (α : ℝ × ℝ) : Bornology.IsBounded (square α) := by
  rw [square_eq_reProdIm]; exact (Metric.isBounded_Ico _ _).reProdIm (Metric.isBounded_Ico _ _)

theorem isCompact_closure_square (α : ℝ × ℝ) : IsCompact (closure (square α)) := by
  rw [closure_square]; exact isCompact_Icc.reProdIm isCompact_Icc

theorem measurableSet_square (α : ℝ × ℝ) : MeasurableSet (square α) := by
  rw [square_def]; exact (measurableSet_singleton 0).preimage (measurable_round α)

/-- Every fundamental $\alpha$-square `square α` has Lebesgue measure $1$. -/
theorem volume_square (α : ℝ × ℝ) : MeasureTheory.volume (square α) = 1 := by
  have hpre : square α = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (α.1 - 1) α.1 ×ˢ Set.Ico (α.2 - 1) α.2) := by
    ext z; simp [Set.mem_preimage, Set.mem_prod]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet)]
  change (volume.prod volume) (Set.Ico (α.1 - 1) α.1 ×ˢ Set.Ico (α.2 - 1) α.2) = 1
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp [show α.1 - (α.1 - 1) = 1 by ring, show α.2 - (α.2 - 1) = 1 by ring]

/-- The boundary `frontier (square α)` has planar Lebesgue measure $0$. -/
theorem volume_frontier_square (α : ℝ × ℝ) : MeasureTheory.volume (frontier (square α)) = 0 := by
  have h1 : volume (Set.Icc (α.1 - 1) α.1 ×ℂ ({α.2 - 1, α.2} : Set ℝ)) = 0 := by
    have hp : Set.Icc (α.1 - 1) α.1 ×ℂ ({α.2 - 1, α.2} : Set ℝ) =
        Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (α.1 - 1) α.1 ×ˢ ({α.2 - 1, α.2} : Set ℝ)) := by
      ext z; simp [Complex.mem_reProdIm]
    rw [hp, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_Icc.prod (Set.toFinite _).measurableSet).nullMeasurableSet)]
    change (volume.prod volume) (Set.Icc (α.1 - 1) α.1 ×ˢ ({α.2 - 1, α.2} : Set ℝ)) = 0
    rw [Measure.prod_prod, (Set.toFinite ({α.2 - 1, α.2} : Set ℝ)).measure_zero, mul_zero]
  have h2 : volume (({α.1 - 1, α.1} : Set ℝ) ×ℂ Set.Icc (α.2 - 1) α.2) = 0 := by
    have hp : ({α.1 - 1, α.1} : Set ℝ) ×ℂ Set.Icc (α.2 - 1) α.2 =
        Complex.measurableEquivRealProd ⁻¹'
          (({α.1 - 1, α.1} : Set ℝ) ×ˢ Set.Icc (α.2 - 1) α.2) := by
      ext z; simp [Complex.mem_reProdIm]
    rw [hp, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (((Set.toFinite _).measurableSet.prod measurableSet_Icc).nullMeasurableSet)]
    change (volume.prod volume) (({α.1 - 1, α.1} : Set ℝ) ×ˢ Set.Icc (α.2 - 1) α.2) = 0
    rw [Measure.prod_prod, (Set.toFinite ({α.1 - 1, α.1} : Set ℝ)).measure_zero, zero_mul]
  rw [frontier_square]
  exact measure_union_null h1 h2

/-- The punctured fundamental $\alpha$-square $U_\alpha^* = U_\alpha \setminus \{0\}$. -/
def puncturedSquare (α : ℝ × ℝ) : Set ℂ := square α \ {0}

theorem puncturedSquare_def (α : ℝ × ℝ) : puncturedSquare α = square α \ {0} := rfl

@[simp, grind =] theorem mem_puncturedSquare_iff {α : ℝ × ℝ} {z : ℂ} :
    z ∈ puncturedSquare α ↔ z ∈ square α ∧ z ≠ 0 := Iff.rfl

theorem puncturedSquare_subset_square (α : ℝ × ℝ) : puncturedSquare α ⊆ square α := Set.sdiff_subset

@[simp↓, grind =] theorem puncturedSquare_half_half :
    puncturedSquare (1 / 2, 1 / 2) = HurwitzContFract.puncturedSquare := by
  rw [puncturedSquare_def, HurwitzContFract.puncturedSquare_def, square_half_half]

theorem measurableSet_puncturedSquare (α : ℝ × ℝ) : MeasurableSet (puncturedSquare α) :=
  (measurableSet_square α).diff (measurableSet_singleton 0)

theorem volume_puncturedSquare (α : ℝ × ℝ) : MeasureTheory.volume (puncturedSquare α) = 1 := by
  rw [puncturedSquare_def, measure_sdiff_null (measure_singleton (0 : ℂ)), volume_square]

/-- The irrational fundamental $\alpha$-square $U_\alpha' = U_\alpha \setminus \mathbb{Q}(i)$. -/
def irrationalSquare (α : ℝ × ℝ) : Set ℂ :=
  square α \ {z : ℂ | GaussianInt.IsGaussianRational z}

theorem irrationalSquare_def (α : ℝ × ℝ) :
    irrationalSquare α = square α \ {z : ℂ | GaussianInt.IsGaussianRational z} := rfl

@[simp, grind =] theorem mem_irrationalSquare_iff {α : ℝ × ℝ} {z : ℂ} :
    z ∈ irrationalSquare α ↔ z ∈ square α ∧ ¬ GaussianInt.IsGaussianRational z := Iff.rfl

theorem ne_zero_of_mem_irrationalSquare {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ irrationalSquare α) :
    z ≠ 0 := by
  rintro rfl; exact hz.2 GaussianInt.isGaussianRational_zero

theorem irrationalSquare_subset_puncturedSquare (α : ℝ × ℝ) :
    irrationalSquare α ⊆ puncturedSquare α :=
  fun _ hz ↦ ⟨hz.1, ne_zero_of_mem_irrationalSquare hz⟩

theorem irrationalSquare_subset_square (α : ℝ × ℝ) : irrationalSquare α ⊆ square α :=
  Set.sdiff_subset

@[simp↓, grind =] theorem irrationalSquare_half_half :
    irrationalSquare (1 / 2, 1 / 2) = HurwitzContFract.irrationalSquare := by
  rw [irrationalSquare_def, HurwitzContFract.irrationalSquare_def, square_half_half]

theorem measurableSet_irrationalSquare (α : ℝ × ℝ) : MeasurableSet (irrationalSquare α) :=
  (measurableSet_square α).diff HurwitzContFract.countable_isGaussianRational.measurableSet

theorem volume_irrationalSquare (α : ℝ × ℝ) : MeasureTheory.volume (irrationalSquare α) = 1 := by
  rw [irrationalSquare_def, measure_sdiff_null HurwitzContFract.volume_isGaussianRational,
    volume_square]

/-! ### The $\alpha$-Gauss map, remainders, and digits -/

/-- The $\alpha$-Hurwitz Gauss map $T_\alpha : \mathbb{C} \to \mathbb{C}$, defined by
$T_\alpha(0) = 0$ and $T_\alpha(z) = z^{-1} - [z^{-1}]_\alpha$ for $z \ne 0$. -/
noncomputable def gaussMap (α : ℝ × ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z⁻¹ - (round α z⁻¹ : ℂ)

theorem gaussMap_def (α : ℝ × ℝ) (z : ℂ) :
    gaussMap α z = if z = 0 then 0 else z⁻¹ - (round α z⁻¹ : ℂ) := rfl

@[simp, grind =] theorem gaussMap_zero (α : ℝ × ℝ) : gaussMap α 0 = 0 := by simp [gaussMap_def]

theorem gaussMap_of_ne_zero (α : ℝ × ℝ) {z : ℂ} (hz : z ≠ 0) :
    gaussMap α z = z⁻¹ - (round α z⁻¹ : ℂ) := by simp [gaussMap_def, hz]

@[simp↓, grind =] theorem gaussMap_half_half :
    gaussMap (1 / 2, 1 / 2) = HurwitzContFract.gaussMap := by
  ext z
  by_cases hz : z = 0
  · subst hz; simp [HurwitzContFract.gaussMap_zero]
  · rw [gaussMap_of_ne_zero _ hz, HurwitzContFract.gaussMap_of_ne_zero hz, round_half_half]

theorem gaussMap_mem_square_of_ne_zero {α : ℝ × ℝ} {z : ℂ} (hz : z ≠ 0) :
    gaussMap α z ∈ square α := by
  rw [gaussMap_of_ne_zero α hz]; exact sub_round_mem_square α z⁻¹

theorem gaussMap_mem_square_of_zero_mem {α : ℝ × ℝ} (h0 : (0 : ℂ) ∈ square α) (z : ℂ) :
    gaussMap α z ∈ square α := by
  by_cases hz : z = 0
  · subst hz; rwa [gaussMap_zero]
  · exact gaussMap_mem_square_of_ne_zero hz

/-- For every parameter $\alpha \in \mathbb{R}^2$, `gaussMap α` is Borel measurable. -/
theorem measurable_gaussMap (α : ℝ × ℝ) : Measurable (gaussMap α) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_inv.sub
      ((measurable_of_countable _).comp ((measurable_round α).comp measurable_inv)))

theorem isGaussianRational_gaussMap_iff (α : ℝ × ℝ) (z : ℂ) :
    GaussianInt.IsGaussianRational (gaussMap α z) ↔ GaussianInt.IsGaussianRational z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [gaussMap_of_ne_zero α hz, sub_eq_add_neg, ← GaussianInt.toComplex_neg,
      GaussianInt.isGaussianRational_add_gaussianInt_iff, GaussianInt.isGaussianRational_inv_iff]

theorem gaussMap_ne_zero_of_not_isGaussianRational (α : ℝ × ℝ) {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) : gaussMap α z ≠ 0 :=
  fun h0 ↦ hz ((isGaussianRational_gaussMap_iff α z).mp (h0 ▸ GaussianInt.isGaussianRational_zero))

theorem gaussMap_mem_irrationalSquare (α : ℝ × ℝ) {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) : gaussMap α z ∈ irrationalSquare α :=
  have hne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ GaussianInt.isGaussianRational_zero)
  ⟨gaussMap_mem_square_of_ne_zero hne, mt (isGaussianRational_gaussMap_iff α z).mp hz⟩

/-- The $n$-th $\alpha$-Hurwitz remainder $r_{\alpha, n}(z) = T_\alpha^n(z - [z]_\alpha)$. -/
noncomputable def rem (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (gaussMap α)^[n] (z - (round α z : ℂ))

theorem rem_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    rem α z n = (gaussMap α)^[n] (z - (round α z : ℂ)) := rfl

@[simp, grind =] theorem rem_zero (α : ℝ × ℝ) (z : ℂ) :
    rem α z 0 = z - (round α z : ℂ) := rfl

@[simp, grind =] theorem rem_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    rem α z (n + 1) = gaussMap α (rem α z n) :=
  Function.iterate_succ_apply' (gaussMap α) n (z - (round α z : ℂ))

@[simp↓, grind =] theorem rem_half_half (z : ℂ) (n : ℕ) :
    rem (1 / 2, 1 / 2) z n = HurwitzContFract.rem z n := by
  rw [rem_def, HurwitzContFract.rem_def, round_half_half, gaussMap_half_half]

theorem rem_of_mem_square {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    rem α z n = (gaussMap α)^[n] z := by
  rw [rem_def, mem_square_iff_round_eq_zero.mp hz, GaussianInt.toComplex_zero, sub_zero]

theorem rem_mem_square_of_ne_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (h : rem α z n ≠ 0) :
    rem α z n ∈ square α := by
  cases n with
  | zero => exact sub_round_mem_square α z
  | succ k =>
    rw [rem_succ]
    exact gaussMap_mem_square_of_ne_zero (fun hk ↦ h (by rw [rem_succ, hk, gaussMap_zero]))

theorem rem_mem_square_of_zero_mem {α : ℝ × ℝ} (h0 : (0 : ℂ) ∈ square α) (z : ℂ) (n : ℕ) :
    rem α z n ∈ square α := by
  cases n with
  | zero => exact sub_round_mem_square α z
  | succ k => rw [rem_succ]; exact gaussMap_mem_square_of_zero_mem h0 _

/-- Every remainder `rem α z n` lies unconditionally in `square α`. -/
theorem rem_mem_square (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : rem α z n ∈ square α := by
  by_cases h0 : (0 : ℂ) ∈ square α
  · exact rem_mem_square_of_zero_mem h0 z n
  · induction n with
    | zero => exact sub_round_mem_square α z
    | succ k ih =>
      rw [rem_succ]
      exact gaussMap_mem_square_of_ne_zero (fun hk ↦ h0 (hk ▸ ih))

theorem rem_eq_zero_of_eq_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (h : rem α z n = 0) :
    rem α z (n + 1) = 0 := by
  rw [rem_succ, h, gaussMap_zero]

theorem rem_eq_zero_of_le {α : ℝ × ℝ} {z : ℂ} {m n : ℕ} (hmn : m ≤ n) (hm : rem α z m = 0) :
    rem α z n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact hm
  | succ k ih => exact rem_eq_zero_of_eq_zero ih

theorem rem_ne_zero_of_le {α : ℝ × ℝ} {z : ℂ} {m n : ℕ} (hmn : m ≤ n) (hn : rem α z n ≠ 0) :
    rem α z m ≠ 0 :=
  fun hm ↦ hn (rem_eq_zero_of_le hmn hm)

theorem rem_rem (α : ℝ × ℝ) (z : ℂ) (m n : ℕ) :
    rem α (rem α z m) n = rem α z (m + n) := by
  rw [rem_of_mem_square (rem_mem_square α z m), rem_def, rem_def,
    ← Function.iterate_add_apply, add_comm]

@[simp, grind =] theorem rem_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) (n : ℕ) :
    rem α (z + (a : ℂ)) n = rem α z n := by
  rw [rem_def, rem_def, round_add_gaussianInt, GaussianInt.toComplex_add]; congr 1; ring

theorem measurable_rem (α : ℝ × ℝ) (n : ℕ) : Measurable (fun z : ℂ ↦ rem α z n) :=
  ((measurable_gaussMap α).iterate n).comp
    (measurable_id.sub ((measurable_of_countable _).comp (measurable_round α)))

theorem isGaussianRational_rem_iff (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    GaussianInt.IsGaussianRational (rem α z n) ↔ GaussianInt.IsGaussianRational z := by
  induction n with
  | zero =>
    rw [rem_zero, sub_eq_add_neg, ← GaussianInt.toComplex_neg,
      GaussianInt.isGaussianRational_add_gaussianInt_iff]
  | succ n ih => rw [rem_succ, isGaussianRational_gaussMap_iff, ih]

theorem rem_ne_zero_of_not_isGaussianRational (α : ℝ × ℝ) {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) (n : ℕ) : rem α z n ≠ 0 :=
  fun h0 ↦ hz ((isGaussianRational_rem_iff α z n).mp (h0 ▸ GaussianInt.isGaussianRational_zero))

/-- The $\alpha$-Hurwitz continued fraction digits $a_{\alpha, n}(z) \in \mathbb{Z}[i]$, with
$a_{\alpha, 0}(z) = [z]_\alpha$, $a_{\alpha, n+1}(z) = [r_{\alpha, n}(z)^{-1}]_\alpha$ when
$r_{\alpha, n}(z) \ne 0$, and $0$ after termination. -/
noncomputable def digit (α : ℝ × ℝ) (z : ℂ) : ℕ → GaussianInt
  | 0 => round α z
  | n + 1 => if rem α z n = 0 then 0 else round α (rem α z n)⁻¹

@[simp, grind =] theorem digit_zero (α : ℝ × ℝ) (z : ℂ) : digit α z 0 = round α z := rfl

theorem digit_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    digit α z (n + 1) = if rem α z n = 0 then 0 else round α (rem α z n)⁻¹ := rfl

theorem digit_succ_of_ne_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (h : rem α z n ≠ 0) :
    digit α z (n + 1) = round α (rem α z n)⁻¹ := by simp [digit_succ, h]

theorem digit_succ_of_eq_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (h : rem α z n = 0) :
    digit α z (n + 1) = 0 := by simp [digit_succ, h]

@[simp↓, grind =] theorem digit_half_half (z : ℂ) (n : ℕ) :
    digit (1 / 2, 1 / 2) z n = HurwitzContFract.digit z n := by
  cases n with
  | zero => exact round_half_half z
  | succ n =>
    simp only [digit_succ, HurwitzContFract.digit_succ, rem_half_half, round_half_half]

theorem digit_add_gaussianInt_zero (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) :
    digit α (z + (a : ℂ)) 0 = digit α z 0 + a :=
  round_add_gaussianInt α z a

@[simp, grind =] theorem digit_add_gaussianInt_succ (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt)
    (n : ℕ) : digit α (z + (a : ℂ)) (n + 1) = digit α z (n + 1) := by
  simp only [digit_succ, rem_add_gaussianInt]

theorem digit_add_succ_eq_digit_rem (α : ℝ × ℝ) (z : ℂ) (m n : ℕ) :
    digit α z (m + n + 1) = digit α (rem α z m) (n + 1) := by
  simp only [digit_succ, rem_rem]

theorem digit_succ_eq_digit_rem (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    digit α z (n + 1) = digit α (rem α z n) 1 := by
  simpa using digit_add_succ_eq_digit_rem α z n 0

theorem measurable_digit (α : ℝ × ℝ) (n : ℕ) : Measurable (fun z : ℂ ↦ digit α z n) := by
  cases n with
  | zero => exact measurable_round α
  | succ n =>
    exact Measurable.ite ((measurableSet_singleton 0).preimage (measurable_rem α n))
      measurable_const ((measurable_round α).comp (measurable_inv.comp (measurable_rem α n)))

/-- Fundamental continued-fraction step: whenever `rem α z n ≠ 0`,
`(rem α z n)⁻¹ = (digit α z (n + 1) : ℂ) + rem α z (n + 1)`. -/
theorem inv_rem_eq_digit_add_rem {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (h : rem α z n ≠ 0) :
    (rem α z n)⁻¹ = (digit α z (n + 1) : ℂ) + rem α z (n + 1) := by
  rw [digit_succ_of_ne_zero h, rem_succ, gaussMap_of_ne_zero α h]; ring

/-! ### Admissible parameter sets and corner geometry -/

/-- The admissible parameter domain $\mathcal{D} \subseteq \mathbb{R}^2$ for convergent
$\alpha$-Hurwitz continued fractions, modeled via genuine Euclidean unit disks in
$\mathbb{C} \cong \mathbb{R}^2$:
$\mathcal{D} = B_1(0) \cap \overline{B_1(1)} \cap \overline{B_1(i)} \cap \overline{B_1(1 + i)}$.
-/
noncomputable def admissibleSet : Set (ℝ × ℝ) :=
  Complex.equivRealProd ''
    (Metric.ball (0 : ℂ) 1 ∩ closure (Metric.ball (1 : ℂ) 1) ∩
      closure (Metric.ball Complex.I 1) ∩ closure (Metric.ball (1 + Complex.I) 1))

/-- The strict admissible parameter domain $\mathcal{D}^\circ \subseteq \mathbb{R}^2$ where all
four corners of $\overline{U_\alpha}$ lie strictly inside the open unit disk:
$\mathcal{D}^\circ = B_1(0) \cap B_1(1) \cap B_1(i) \cap B_1(1 + i)$. -/
noncomputable def strictAdmissibleSet : Set (ℝ × ℝ) :=
  Complex.equivRealProd ''
    (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) 1 ∩
      Metric.ball Complex.I 1 ∩ Metric.ball (1 + Complex.I) 1)

theorem admissibleSet_def :
    admissibleSet =
      Complex.equivRealProd ''
        (Metric.ball (0 : ℂ) 1 ∩ closure (Metric.ball (1 : ℂ) 1) ∩
          closure (Metric.ball Complex.I 1) ∩ closure (Metric.ball (1 + Complex.I) 1)) :=
  rfl

theorem strictAdmissibleSet_def :
    strictAdmissibleSet =
      Complex.equivRealProd ''
        (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) 1 ∩
          Metric.ball Complex.I 1 ∩ Metric.ball (1 + Complex.I) 1) :=
  rfl

private lemma mem_ball_complex_iff (c : ℂ) (α : ℝ × ℝ) :
    Complex.equivRealProd.symm α ∈ Metric.ball c 1 ↔
      (α.1 - c.re) ^ 2 + (α.2 - c.im) ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.equivRealProd_symm_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> nlinarith

private lemma mem_closure_ball_complex_iff (c : ℂ) (α : ℝ × ℝ) :
    Complex.equivRealProd.symm α ∈ closure (Metric.ball c 1) ↔
      (α.1 - c.re) ^ 2 + (α.2 - c.im) ^ 2 ≤ 1 := by
  rw [closure_ball c one_ne_zero, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.equivRealProd_symm_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> nlinarith

@[simp, grind =] theorem mem_admissibleSet_iff {α : ℝ × ℝ} :
    α ∈ admissibleSet ↔
      α.1 ^ 2 + α.2 ^ 2 < 1 ∧ (α.1 - 1) ^ 2 + α.2 ^ 2 ≤ 1 ∧
        α.1 ^ 2 + (α.2 - 1) ^ 2 ≤ 1 ∧ (α.1 - 1) ^ 2 + (α.2 - 1) ^ 2 ≤ 1 := by
  rw [admissibleSet_def, Complex.equivRealProd.image_eq_preimage_symm]
  simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball_complex_iff,
    mem_closure_ball_complex_iff, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, sub_zero, add_zero, zero_add]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

@[simp, grind =] theorem mem_strictAdmissibleSet_iff {α : ℝ × ℝ} :
    α ∈ strictAdmissibleSet ↔
      α.1 ^ 2 + α.2 ^ 2 < 1 ∧ (α.1 - 1) ^ 2 + α.2 ^ 2 < 1 ∧
        α.1 ^ 2 + (α.2 - 1) ^ 2 < 1 ∧ (α.1 - 1) ^ 2 + (α.2 - 1) ^ 2 < 1 := by
  rw [strictAdmissibleSet_def, Complex.equivRealProd.image_eq_preimage_symm]
  simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball_complex_iff, Complex.zero_re,
    Complex.zero_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, sub_zero, add_zero, zero_add]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

theorem strictAdmissibleSet_subset_admissibleSet : strictAdmissibleSet ⊆ admissibleSet := by
  intro α hα
  rw [mem_strictAdmissibleSet_iff] at hα
  rw [mem_admissibleSet_iff]
  exact ⟨hα.1, hα.2.1.le, hα.2.2.1.le, hα.2.2.2.le⟩

theorem half_half_mem_strictAdmissibleSet : (1 / 2, 1 / 2) ∈ strictAdmissibleSet := by
  rw [mem_strictAdmissibleSet_iff]; norm_num

theorem half_half_mem_admissibleSet : (1 / 2, 1 / 2) ∈ admissibleSet :=
  strictAdmissibleSet_subset_admissibleSet half_half_mem_strictAdmissibleSet

theorem pos_fst_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) : 0 < α.1 := by
  obtain ⟨_, h2, _, h4⟩ := mem_admissibleSet_iff.mp hα
  by_contra hle
  push Not at hle
  have hsq : 1 ≤ (α.1 - 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (α.2 - 1 / 2)]

theorem fst_lt_one_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) : α.1 < 1 := by
  have h1 := (mem_admissibleSet_iff.mp hα).1
  nlinarith [sq_nonneg α.2]

theorem pos_snd_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) : 0 < α.2 := by
  obtain ⟨_, _, h3, h4⟩ := mem_admissibleSet_iff.mp hα
  by_contra hle
  push Not at hle
  have hsq : 1 ≤ (α.2 - 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (α.1 - 1 / 2)]

theorem snd_lt_one_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) : α.2 < 1 := by
  have h1 := (mem_admissibleSet_iff.mp hα).1
  nlinarith [sq_nonneg α.1]

theorem zero_mem_square_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) :
    (0 : ℂ) ∈ square α :=
  (zero_mem_square_iff α).mpr
    ⟨⟨pos_fst_of_mem_admissibleSet hα, (fst_lt_one_of_mem_admissibleSet hα).le⟩,
      ⟨pos_snd_of_mem_admissibleSet hα, (snd_lt_one_of_mem_admissibleSet hα).le⟩⟩

theorem gaussMap_mem_square_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (z : ℂ) : gaussMap α z ∈ square α :=
  gaussMap_mem_square_of_zero_mem (zero_mem_square_of_mem_admissibleSet hα) z

theorem rem_mem_square_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet) (z : ℂ)
    (n : ℕ) : rem α z n ∈ square α :=
  rem_mem_square_of_zero_mem (zero_mem_square_of_mem_admissibleSet hα) z n

private lemma closure_square_unit_coords {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ closure (square α)) :
    0 ≤ z.re - (α.1 - 1) ∧ 0 ≤ 1 - (z.re - (α.1 - 1)) ∧
      0 ≤ z.im - (α.2 - 1) ∧ 0 ≤ 1 - (z.im - (α.2 - 1)) := by
  rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hz
  exact ⟨sub_nonneg.mpr hz.1.1, by linarith [hz.1.2], sub_nonneg.mpr hz.2.1, by linarith [hz.2.2]⟩

private lemma norm_sq_corner_convex_id (α : ℝ × ℝ) (z : ℂ) :
    let u := z.re - (α.1 - 1)
    let v := z.im - (α.2 - 1)
    ‖z‖ ^ 2 + u * (1 - u) + v * (1 - v) =
      (1 - u) * (1 - v) * ((α.1 - 1) ^ 2 + (α.2 - 1) ^ 2) +
        (1 - u) * v * ((α.1 - 1) ^ 2 + α.2 ^ 2) +
        u * (1 - v) * (α.1 ^ 2 + (α.2 - 1) ^ 2) +
        u * v * (α.1 ^ 2 + α.2 ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_sq_le_of_closure_square {α : ℝ × ℝ} {z : ℂ} {M : ℝ}
    (hz : z ∈ closure (square α))
    (h00 : α.1 ^ 2 + α.2 ^ 2 ≤ M) (h10 : (α.1 - 1) ^ 2 + α.2 ^ 2 ≤ M)
    (h01 : α.1 ^ 2 + (α.2 - 1) ^ 2 ≤ M) (h11 : (α.1 - 1) ^ 2 + (α.2 - 1) ^ 2 ≤ M) :
    ‖z‖ ^ 2 ≤ M := by
  obtain ⟨hu0, hu1, hv0, hv1⟩ := closure_square_unit_coords hz
  set u := z.re - (α.1 - 1)
  set v := z.im - (α.2 - 1)
  have hid := norm_sq_corner_convex_id α z
  nlinarith [mul_nonneg hu0 hu1, mul_nonneg hv0 hv1, mul_nonneg hu1 hv1, mul_nonneg hu1 hv0,
    mul_nonneg hu0 hv1, mul_nonneg hu0 hv0]

/-- For every admissible parameter $\alpha \in \mathcal{D}$, the closed fundamental square
$\overline{U_\alpha}$ is contained in the closed unit disk $\overline{D}(0; 1)$. -/
theorem closure_square_subset_closedBall_of_mem_admissibleSet {α : ℝ × ℝ}
    (hα : α ∈ admissibleSet) : closure (square α) ⊆ Metric.closedBall 0 1 := by
  obtain ⟨h00, h10, h01, h11⟩ := mem_admissibleSet_iff.mp hα
  intro z hz
  have hsq := norm_sq_le_of_closure_square hz h00.le h10 h01 h11
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z]

theorem norm_le_one_of_mem_closure_square_of_mem_admissibleSet {α : ℝ × ℝ}
    (hα : α ∈ admissibleSet) {z : ℂ} (hz : z ∈ closure (square α)) : ‖z‖ ≤ 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using
    closure_square_subset_closedBall_of_mem_admissibleSet hα hz

theorem norm_le_one_of_mem_square_of_mem_admissibleSet {α : ℝ × ℝ}
    (hα : α ∈ admissibleSet) {z : ℂ} (hz : z ∈ square α) : ‖z‖ ≤ 1 :=
  norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα (subset_closure hz)

/-- For every strictly admissible parameter $\alpha \in \mathcal{D}^\circ$, $\overline{U_\alpha}$
is contained in a closed disk $\overline{D}(0; R)$ with $R < 1$. -/
theorem exists_closure_square_subset_closedBall_lt_one_of_mem_strictAdmissibleSet {α : ℝ × ℝ}
    (hα : α ∈ strictAdmissibleSet) : ∃ R < 1, closure (square α) ⊆ Metric.closedBall 0 R := by
  obtain ⟨h00, h10, h01, h11⟩ := mem_strictAdmissibleSet_iff.mp hα
  set M : ℝ :=
    max (α.1 ^ 2 + α.2 ^ 2)
      (max ((α.1 - 1) ^ 2 + α.2 ^ 2)
        (max (α.1 ^ 2 + (α.2 - 1) ^ 2) ((α.1 - 1) ^ 2 + (α.2 - 1) ^ 2)))
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hM1 : M < 1 := max_lt h00 (max_lt h10 (max_lt h01 h11))
  refine ⟨Real.sqrt M, ?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hM0 hM1
  · intro z hz
    have hsq : ‖z‖ ^ 2 ≤ Real.sqrt M ^ 2 := by
      rw [Real.sq_sqrt hM0]
      exact norm_sq_le_of_closure_square hz (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z, Real.sqrt_nonneg M]

theorem norm_lt_one_of_mem_closure_square_of_mem_strictAdmissibleSet {α : ℝ × ℝ}
    (hα : α ∈ strictAdmissibleSet) {z : ℂ} (hz : z ∈ closure (square α)) : ‖z‖ < 1 := by
  obtain ⟨R, hR, hsub⟩ :=
    exists_closure_square_subset_closedBall_lt_one_of_mem_strictAdmissibleSet hα
  have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz
  exact lt_of_le_of_lt hle hR

/-- **Three-corner unit-circle characterization**: if $\alpha \in \mathcal{D}$,
$z \in \overline{U_\alpha}$, and $\|z\| = 1$, then $z$ must be one of the three outer corners
$(\alpha_1 - 1) + \alpha_2 i$, $\alpha_1 + (\alpha_2 - 1) i$, or
$(\alpha_1 - 1) + (\alpha_2 - 1) i$. -/
theorem eq_corner_of_mem_closure_square_inter_sphere {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    {z : ℂ} (hz : z ∈ closure (square α)) (hnorm : ‖z‖ = 1) :
    (z.re = α.1 - 1 ∧ z.im = α.2) ∨ (z.re = α.1 ∧ z.im = α.2 - 1) ∨
      (z.re = α.1 - 1 ∧ z.im = α.2 - 1) := by
  obtain ⟨h00, h10, h01, h11⟩ := mem_admissibleSet_iff.mp hα
  obtain ⟨hu0, hu1, hv0, hv1⟩ := closure_square_unit_coords hz
  set u := z.re - (α.1 - 1)
  set v := z.im - (α.2 - 1)
  have hid := norm_sq_corner_convex_id α z
  have hnz1 : ‖z‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  have hu_eq : u * (1 - u) = 0 := by
    nlinarith [mul_nonneg hu0 hu1, mul_nonneg hv0 hv1, mul_nonneg hu1 hv1, mul_nonneg hu1 hv0,
      mul_nonneg hu0 hv1, mul_nonneg hu0 hv0]
  have hv_eq : v * (1 - v) = 0 := by
    nlinarith [mul_nonneg hu0 hu1, mul_nonneg hv0 hv1, mul_nonneg hu1 hv1, mul_nonneg hu1 hv0,
      mul_nonneg hu0 hv1, mul_nonneg hu0 hv0]
  have huv_eq : u * v * (1 - (α.1 ^ 2 + α.2 ^ 2)) = 0 := by
    nlinarith [mul_nonneg hu0 hu1, mul_nonneg hv0 hv1, mul_nonneg hu1 hv1, mul_nonneg hu1 hv0,
      mul_nonneg hu0 hv1, mul_nonneg hu0 hv0]
  have huv0 : u * v = 0 := (mul_eq_zero.mp huv_eq).resolve_right (by linarith)
  rcases mul_eq_zero.mp hu_eq with hu | hu <;> rcases mul_eq_zero.mp hv_eq with hv | hv
  · exact Or.inr (Or.inr ⟨by dsimp [u] at hu; linarith, by dsimp [v] at hv; linarith⟩)
  · exact Or.inl ⟨by dsimp [u] at hu; linarith, by dsimp [v] at hv; linarith⟩
  · exact Or.inr (Or.inl ⟨by dsimp [u] at hu; linarith, by dsimp [v] at hv; linarith⟩)
  · exfalso; rw [show u = 1 by linarith, show v = 1 by linarith, mul_one] at huv0; norm_num at huv0

/-- For every $\alpha \in \mathcal{D}$, the intersection $\overline{U_\alpha} \cap S^1(0)$ is
finite. -/
theorem finite_closure_square_inter_sphere {α : ℝ × ℝ} (hα : α ∈ admissibleSet) :
    (closure (square α) ∩ Metric.sphere (0 : ℂ) 1).Finite := by
  have hsub : closure (square α) ∩ Metric.sphere (0 : ℂ) 1 ⊆
      ({⟨α.1 - 1, α.2⟩, ⟨α.1, α.2 - 1⟩, ⟨α.1 - 1, α.2 - 1⟩} : Set ℂ) := by
    intro z ⟨hz, hs⟩
    rw [Metric.mem_sphere, dist_zero_right] at hs
    rcases eq_corner_of_mem_closure_square_inter_sphere hα hz hs with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Complex.ext h1 h2)
    · exact Or.inr (Or.inl (Complex.ext h1 h2))
    · exact Or.inr (Or.inr (Complex.ext h1 h2))
  exact (Set.toFinite _).subset hsub

private lemma half_of_sum_int {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {m : ℤ} {x y : ℝ}
    (hx : x = a - 1 ∨ x = a) (hy : y = a - 1 ∨ y = a) (hm : (m : ℝ) = x + y) : a = 1 / 2 := by
  have hm_gt : (-2 : ℝ) < (m : ℝ) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  have hm_lt : (m : ℝ) < 2 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  have h1 : (-2 : ℤ) < m := by exact_mod_cast hm_gt
  have h2 : m < 2 := by exact_mod_cast hm_lt
  rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl <;>
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hm <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith

/-- **Corner-Exclusion Lemma**: if $\alpha \in \mathcal{D}$ and a unit-norm point
$v \in \overline{U_\alpha}$ maps under $z \mapsto z^{-1} - b$ ($b \in \mathbb{Z}[i]$) to
another unit-norm point in $\overline{U_\alpha}$, then $\alpha_2 = 1/2$, $\mathrm{Re}(v)^2 = 3/4$,
and $\alpha_1 \notin \mathbb{Q}$. -/
theorem corner_inv_sub_eq_of_mem_closure_square_inter_sphere {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    {v : ℂ} (hv : v ∈ closure (square α)) (hvnorm : ‖v‖ = 1) {b : GaussianInt}
    (hw : v⁻¹ - (b : ℂ) ∈ closure (square α)) (hwnorm : ‖v⁻¹ - (b : ℂ)‖ = 1) :
    α.2 = 1 / 2 ∧ v.re ^ 2 = 3 / 4 ∧ ¬ ∃ q : ℚ, (q : ℝ) = α.1 := by
  have hα2_pos := pos_snd_of_mem_admissibleSet hα
  have hα2_lt := snd_lt_one_of_mem_admissibleSet hα
  have hv_c := eq_corner_of_mem_closure_square_inter_sphere hα hv hvnorm
  have hw_c := eq_corner_of_mem_closure_square_inter_sphere hα hw hwnorm
  have hv_inv : v⁻¹ = starRingEnd ℂ v := by
    have hmul : v * starRingEnd ℂ v = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hvnorm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul |>.symm
  have hw_im : (v⁻¹ - (b : ℂ)).im = -v.im - (b.im : ℝ) := by
    rw [hv_inv, Complex.sub_im, Complex.conj_im, ← GaussianInt.intCast_im]
  have hv_im_cases : v.im = α.2 - 1 ∨ v.im = α.2 := by
    rcases hv_c with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inl h
  have hw_im_cases : (v⁻¹ - (b : ℂ)).im = α.2 - 1 ∨ (v⁻¹ - (b : ℂ)).im = α.2 := by
    rcases hw_c with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inl h
  have hα2 : α.2 = 1 / 2 :=
    half_of_sum_int hα2_pos hα2_lt hv_im_cases hw_im_cases (m := -b.im) (by push_cast; linarith)
  have hvim_sq : v.im ^ 2 = 1 / 4 := by
    rcases hv_im_cases with hvi | hvi <;> rw [hvi, hα2] <;> norm_num
  have hvre_sq : v.re ^ 2 = 3 / 4 := by
    have hns := Complex.sq_norm v
    rw [Complex.normSq_apply, hvnorm, one_pow] at hns
    nlinarith
  refine ⟨hα2, hvre_sq, ?_⟩
  rintro ⟨q, hq⟩
  have hv_re_cases : v.re = α.1 - 1 ∨ v.re = α.1 := by
    rcases hv_c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  set r : ℚ := if v.re = α.1 then 2 * q else 2 * (q - 1)
  have hr : (r : ℝ) = 2 * v.re := by
    rcases hv_re_cases with hvr | hvr
    · have hne : v.re ≠ α.1 := by linarith
      simp only [r, hne, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_one, hq]
      linarith
    · simp only [r, hvr, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat, hq]
  have hrsq : (r : ℝ) ^ 2 = ((3 : ℕ) : ℝ) := by
    rw [hr]; norm_num; linarith
  have hsqrt3 : Real.sqrt ((3 : ℕ) : ℝ) = (|r| : ℚ) := by
    rw [← hrsq, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  exact (Nat.prime_three.irrational_sqrt).ne_rat |r| hsqrt3

/-- **Rational-parameter corner contraction**: when $\alpha \in \mathcal{D}$ has $\alpha_1 \in
\mathbb{Q}$, any unit-norm corner $v \in \overline{U_\alpha}$ whose image $v^{-1} - b$ lies in
$\overline{U_\alpha}$ actually falls strictly inside the open unit disk: $\|v^{-1} - b\| < 1$. -/
theorem norm_inv_sub_lt_one_of_rat_fst {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hq : ∃ q : ℚ, (q : ℝ) = α.1) {v : ℂ} (hv : v ∈ closure (square α)) (hvnorm : ‖v‖ = 1)
    {b : GaussianInt} (hw : v⁻¹ - (b : ℂ) ∈ closure (square α)) :
    ‖v⁻¹ - (b : ℂ)‖ < 1 := by
  have hle := norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hw
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact (corner_inv_sub_eq_of_mem_closure_square_inter_sphere hα hv hvnorm hw heq).2.2 hq

/-! ### Nontrivial positive and negative witnesses -/

theorem two_thirds_half_mem_strictAdmissibleSet :
    (2 / 3, 1 / 2) ∈ strictAdmissibleSet := by
  rw [mem_strictAdmissibleSet_iff]; norm_num

theorem one_fifth_three_fifths_mem_admissibleSet :
    (1 / 5, 3 / 5) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff]; norm_num

theorem two_fifths_one_fifth_mem_admissibleSet :
    (2 / 5, 1 / 5) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff]; norm_num

/-- At the boundary-admissible parameter $\alpha = (2/5, 1/5) \in \mathcal{D}$, the bottom-left
corner $(-3/5, -4/5)$ lies inside the half-open fundamental square $U_\alpha$ and has unit norm. -/
theorem corner_mem_square_two_fifths_one_fifth :
    (⟨-3 / 5, -4 / 5⟩ : ℂ) ∈ square (2 / 5, 1 / 5) ∧
      ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ = 1 := by
  refine ⟨by rw [mem_square_iff]; norm_num, ?_⟩
  have hsq : ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg (⟨-3 / 5, -4 / 5⟩ : ℂ)]

theorem zero_notMem_admissibleSet : (0, 0) ∉ admissibleSet := by
  rw [mem_admissibleSet_iff]; norm_num

theorem one_fifth_three_fifths_notMem_strictAdmissibleSet :
    (1 / 5, 3 / 5) ∉ strictAdmissibleSet := by
  rw [mem_strictAdmissibleSet_iff]; norm_num

theorem three_fifths_four_fifths_notMem_admissibleSet :
    (3 / 5, 4 / 5) ∉ admissibleSet := by
  rw [mem_admissibleSet_iff]; norm_num

end AlphaHurwitzContFract
