module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Planar Bivariate Joint Densities and Shear Convolutions

This module develops the measure-theoretic calculus of bivariate real random vectors $(X, Y)$ with
joint Lebesgue probability density $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and the
unit-Jacobian planar shear transformation $(X, X + Y)$, together with its specialization to
nonnegative quadrant support $[0, \infty)^2$.

## Main declarations

- `ProbabilityTheory.HasBivariatePDF`: joint Lebesgue density predicate for $(X, Y)$ under $P$.
- `ProbabilityTheory.unitSquareMeasure`, `ProbabilityTheory.unitSquarePDF`: canonical nontrivial
  probability measure and uniform density witness on $[0, 1]^2$.
- `ProbabilityTheory.HasBivariatePDF.hasLaw_prod`, `ProbabilityTheory.HasBivariatePDF.hasPDF_prod`:
  `ProbabilityTheory.HasLaw` and `MeasureTheory.HasPDF` representations of the joint distribution.
- `ProbabilityTheory.HasBivariatePDF.map_fst_eq_withDensity`,
  `ProbabilityTheory.HasBivariatePDF.map_snd_eq_withDensity`,
  `ProbabilityTheory.HasBivariatePDF.hasPDF_fst`,
  `ProbabilityTheory.HasBivariatePDF.hasPDF_snd`: marginal density and `MeasureTheory.HasPDF`
  laws for $X$ and $Y$.
- `ProbabilityTheory.HasBivariatePDF.shear_add`: unit-Jacobian shear law $(X, X + Y)$ with density
  $(x, s) \mapsto f(x, s - x)$.
- `ProbabilityTheory.HasBivariatePDF.map_add_eq_withDensity`: truncated convolution law for
  $X + Y$ under nonnegative quadrant support.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped Topology

section BivariatePDF

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}

/-- `ProbabilityTheory.HasBivariatePDF X Y P f` asserts that $X, Y$ and uncurried $f \ge 0$ are
measurable and $(X, Y)_* P$ has planar Lebesgue density $f$. -/
def HasBivariatePDF (X Y : Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable Y ∧ Measurable (Function.uncurry f) ∧ (∀ x y, 0 ≤ f x y) ∧
    Measure.map (fun ω ↦ (X ω, Y ω)) P =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2))

/-- Definitional unfolding of `ProbabilityTheory.HasBivariatePDF`. -/
lemma hasBivariatePDF_def (X Y : Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ → ℝ) :
    HasBivariatePDF X Y P f =
      (Measurable X ∧ Measurable Y ∧ Measurable (Function.uncurry f) ∧ (∀ x y, 0 ≤ f x y) ∧
        Measure.map (fun ω ↦ (X ω, Y ω)) P =
          volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2))) := rfl

/-- `ProbabilityTheory.HasBivariatePDF` unfolds to measurability, nonnegativity of $f$, and the
`MeasureTheory.Measure.withDensity` law identity. -/
@[simp, grind =]
lemma hasBivariatePDF_iff :
    HasBivariatePDF X Y P f ↔
      Measurable X ∧ Measurable Y ∧ Measurable (Function.uncurry f) ∧ (∀ x y, 0 ≤ f x y) ∧
        Measure.map (fun ω ↦ (X ω, Y ω)) P =
          volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) :=
  Iff.rfl

/-- Measurability of the first coordinate $X$ from `ProbabilityTheory.HasBivariatePDF`. -/
lemma HasBivariatePDF.measurable_left (h : HasBivariatePDF X Y P f) : Measurable X := h.1

/-- Measurability of the second coordinate $Y$ from `ProbabilityTheory.HasBivariatePDF`. -/
lemma HasBivariatePDF.measurable_right (h : HasBivariatePDF X Y P f) : Measurable Y := h.2.1

/-- Planar Borel measurability of `Function.uncurry f` from `ProbabilityTheory.HasBivariatePDF`. -/
lemma HasBivariatePDF.measurable_uncurry
    (h : HasBivariatePDF X Y P f) : Measurable (Function.uncurry f) := h.2.2.1

/-- Planar Borel measurability of `(x, y) ↦ ENNReal.ofReal (f x y)` under `HasBivariatePDF`. -/
lemma HasBivariatePDF.measurable_ofReal_uncurry
    (h : HasBivariatePDF X Y P f) : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) :=
  h.measurable_uncurry.ennreal_ofReal

/-- Pointwise nonnegativity $0 \le f(x, y)$ from `ProbabilityTheory.HasBivariatePDF`. -/
lemma HasBivariatePDF.nonneg (h : HasBivariatePDF X Y P f) (x y : ℝ) : 0 ≤ f x y := h.2.2.2.1 x y

/-- Joint pushforward `withDensity` identity from `ProbabilityTheory.HasBivariatePDF`. -/
lemma HasBivariatePDF.map_eq_withDensity (h : HasBivariatePDF X Y P f) :
    Measure.map (fun ω ↦ (X ω, Y ω)) P =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) :=
  h.2.2.2.2

/-- A pair $(X, Y)$ satisfying `ProbabilityTheory.HasBivariatePDF` satisfies
`ProbabilityTheory.HasLaw` with respect to the planar Lebesgue measure weighted by $f$. -/
theorem HasBivariatePDF.hasLaw_prod (h : HasBivariatePDF X Y P f) :
    HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2))) P :=
  ⟨(h.measurable_left.prodMk h.measurable_right).aemeasurable, h.map_eq_withDensity⟩

/-- A pair $(X, Y)$ satisfying `ProbabilityTheory.HasBivariatePDF` has a Radon–Nikodym
probability density with respect to planar Lebesgue measure (`MeasureTheory.HasPDF`). -/
theorem HasBivariatePDF.hasPDF_prod (h : HasBivariatePDF X Y P f) :
    HasPDF (fun ω ↦ (X ω, Y ω)) P (volume : Measure (ℝ × ℝ)) :=
  hasPDF_of_map_eq_withDensity (h.measurable_left.prodMk h.measurable_right).aemeasurable _
    h.measurable_ofReal_uncurry.aemeasurable h.map_eq_withDensity

/-- `ProbabilityTheory.unitSquareMeasure` is the planar Lebesgue measure restricted to the unit
square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- `ProbabilityTheory.unitSquareMeasure` is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure :=
  ⟨by rw [unitSquareMeasure, Measure.restrict_apply_univ, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]⟩

/-- `ProbabilityTheory.unitSquarePDF` is the indicator joint density $\mathbf{1}_{[0, 1]^2}(x,
y)$ of the uniform distribution on $[0, 1]^2$. -/
noncomputable def unitSquarePDF (x y : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x, y)

/-- Definitional unfolding of `ProbabilityTheory.unitSquarePDF`. -/
lemma unitSquarePDF_def :
    unitSquarePDF = fun x y ↦ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x, y) :=
  rfl

/-- `ProbabilityTheory.unitSquarePDF` evaluates at $(x, y)$ to the indicator $\mathbf{1}_{[0, 1]
\times [0, 1]}(x, y)$. -/
@[simp, grind =]
lemma unitSquarePDF_apply (x y : ℝ) :
    unitSquarePDF x y = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x, y) := rfl

/-- Coordinate projections on $(\mathbb{R} \times \mathbb{R}, \mathrm{unitSquareMeasure})$
satisfy `ProbabilityTheory.HasBivariatePDF` with density `ProbabilityTheory.unitSquarePDF`. -/
theorem hasBivariatePDF_fst_snd_unitSquareMeasure :
    HasBivariatePDF Prod.fst Prod.snd unitSquareMeasure unitSquarePDF := by
  have hs : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measurableSet_Icc.prod
      measurableSet_Icc
  refine ⟨measurable_fst, measurable_snd, measurable_const.indicator hs, fun x y ↦ ?_, ?_⟩
  · exact indicator_nonneg (fun _ _ ↦ zero_le_one) (x, y)
  · rw [Measure.map_id', unitSquareMeasure, ← withDensity_indicator_one hs]
    congr 1; ext p
    by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hp, unitSquarePDF_apply, indicator_of_mem hp, Pi.one_apply,
        ENNReal.ofReal_one]
    · rw [indicator_of_notMem hp, unitSquarePDF_apply, indicator_of_notMem hp,
        ENNReal.ofReal_zero]

/-- There exists a nontrivial probability space with random variables satisfying
`ProbabilityTheory.HasBivariatePDF` and a nonzero density value. -/
theorem exists_nontrivial_hasBivariatePDF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X Y : Ω → ℝ) (f : ℝ → ℝ → ℝ) (_ : f (1 / 2) (1 / 2) ≠ 0),
      HasBivariatePDF X Y P f := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, unitSquareMeasure, inferInstance,
    Prod.fst, Prod.snd, unitSquarePDF, ?_, hasBivariatePDF_fst_snd_unitSquareMeasure⟩
  have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [mem_prod]; constructor <;> rw [mem_Icc] <;> norm_num
  rw [unitSquarePDF_apply, indicator_of_mem hmem]; exact one_ne_zero

/-- On any probability space, no pair of real random variables satisfies
`ProbabilityTheory.HasBivariatePDF` with the identically zero function. -/
theorem not_hasBivariatePDF_zero {P : Measure Ω} [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    ¬ HasBivariatePDF X Y P (fun _ _ ↦ 0) := by
  intro h
  have h1 : Measure.map (fun ω ↦ (X ω, Y ω)) P univ = 1 := by
    rw [Measure.map_apply (h.measurable_left.prodMk h.measurable_right) MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [h.map_eq_withDensity] at h1; simp at h1

/-- There exists a nontrivial probability space with random variables for which
`ProbabilityTheory.HasBivariatePDF` fails. -/
theorem exists_not_hasBivariatePDF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X Y : Ω → ℝ) (f : ℝ → ℝ → ℝ), ¬ HasBivariatePDF X Y P f :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, unitSquareMeasure, inferInstance, Prod.fst, Prod.snd,
    fun _ _ ↦ 0, not_hasBivariatePDF_zero Prod.fst Prod.snd⟩

/-- Swapping coordinates $(X, Y) \mapsto (Y, X)$ transposes the joint Lebesgue density $f(x, y)
\mapsto f(y, x)$. -/
theorem HasBivariatePDF.swap (h : HasBivariatePDF X Y P f) :
    HasBivariatePDF Y X P (fun y x ↦ f x y) := by
  have hmeas_swap : Measurable (Function.uncurry fun y x ↦ f x y) :=
    h.measurable_uncurry.comp measurable_swap
  refine ⟨h.measurable_right, h.measurable_left, hmeas_swap, fun y x ↦ h.nonneg x y, ?_⟩
  have hcomp : (fun ω ↦ (Y ω, X ω)) = Prod.swap ∘ fun ω ↦ (X ω, Y ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_swap (h.measurable_left.prodMk h.measurable_right),
    h.map_eq_withDensity]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs]
  have hvol : Measure.map Prod.swap (volume : Measure (ℝ × ℝ)) = volume := by
    rw [Measure.volume_eq_prod, Measure.prod_swap]
  have hmap := setLIntegral_map hs hmeas_swap.ennreal_ofReal measurable_swap
    (μ := (volume : Measure (ℝ × ℝ)))
  rwa [hvol, eq_comm] at hmap

/-- On a finite measure space, a joint density $f$ satisfying `ProbabilityTheory.HasBivariatePDF`
is Bochner integrable over $\mathbb{R} \times \mathbb{R}$. -/
theorem HasBivariatePDF.integrable_uncurry [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f) :
    Integrable (Function.uncurry f) (volume : Measure (ℝ × ℝ)) :=
  TauCeti.MeasureTheory.integrable_of_eq_withDensity h.map_eq_withDensity
    h.measurable_uncurry.aemeasurable (ae_of_all _ fun p ↦ h.nonneg p.1 p.2)

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, for Lebesgue-almost
every $x \in \mathbb{R}$, the slice $y \mapsto f(x, y)$ is Bochner integrable. -/
theorem HasBivariatePDF.ae_integrable_right [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f) :
    ∀ᵐ x ∂(volume : Measure ℝ), Integrable (f x) volume := by
  have hint := h.integrable_uncurry; rw [Measure.volume_eq_prod] at hint; exact hint.prod_right_ae

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, the first marginal
density $x \mapsto \int_{\mathbb{R}} f(x, y)\,dy$ is Bochner integrable. -/
theorem HasBivariatePDF.integrable_marginal_fst [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : Integrable (fun x ↦ ∫ y, f x y) volume := by
  have hint := h.integrable_uncurry; rw [Measure.volume_eq_prod] at hint
  exact hint.integral_prod_left

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, the second marginal
density $y \mapsto \int_{\mathbb{R}} f(x, y)\,dx$ is Bochner integrable. -/
theorem HasBivariatePDF.integrable_marginal_snd [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : Integrable (fun y ↦ ∫ x, f x y) volume :=
  h.swap.integrable_marginal_fst

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, the planar integral of
$f$ equals the total real mass $P(\Omega)$. -/
theorem HasBivariatePDF.integral_prod_eq_measureReal_univ [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : ∫ p : ℝ × ℝ, f p.1 p.2 = P.real univ := by
  have hlin : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p.1 p.2) = P univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h.map_eq_withDensity,
      Measure.map_apply (h.measurable_left.prodMk h.measurable_right) MeasurableSet.univ,
      preimage_univ]
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume := h.integrable_uncurry
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun p ↦ h.nonneg
    p.1 p.2)
  rw [measureReal_def, ← hlin, ← hof]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun p : ℝ × ℝ ↦ h.nonneg p.1 p.2)).symm

/-- On a probability space, a joint density $f$ integrates to $1$ over $\mathbb{R} \times
\mathbb{R}$. -/
theorem HasBivariatePDF.integral_prod_eq_one [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∫ p : ℝ × ℝ, f p.1 p.2 = 1 := by rw [h.integral_prod_eq_measureReal_univ, probReal_univ]

/-- On a probability space, the iterated integral $\int_{\mathbb{R}} \int_{\mathbb{R}} f(x,
y)\,dy \,dx$ equals $1$. -/
theorem HasBivariatePDF.iterated_integral_eq_one [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) : (∫ x, ∫ y, f x y) = 1 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume := h.integrable_uncurry
  rw [Measure.volume_eq_prod] at hint
  have hprod := integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) hint
  rw [← Measure.volume_eq_prod] at hprod; exact hprod.symm.trans h.integral_prod_eq_one

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $P \circ X^{-1}$ has
Lebesgue density $x \mapsto \int_{\mathbb{R}} f(x, y)\,dy$. -/
theorem HasBivariatePDF.map_fst_eq_withDensity [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f) :
    Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (∫ y, f x y)) := by
  have hfst : Measure.map X P = (Measure.map (fun ω ↦ (X ω, Y ω)) P).map Prod.fst := by
    rw [Measure.map_map measurable_fst (h.measurable_left.prodMk h.measurable_right)]; rfl
  rw [hfst, h.map_eq_withDensity]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hprod : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [hprod, Measure.volume_eq_prod, ← lintegral_indicator (hs.prod MeasurableSet.univ),
    lintegral_prod _
      (h.measurable_ofReal_uncurry.indicator (hs.prod MeasurableSet.univ)).aemeasurable]
  have hind : (fun x : ℝ ↦ ∫⁻ y : ℝ,
      (s ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) (x, y)) =
      s.indicator (fun x : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f x y)) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hind, lintegral_indicator hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [h.ae_integrable_right] with x hx _
  exact (ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun y ↦ h.nonneg x y)).symm

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $P \circ Y^{-1}$ has
Lebesgue density $y \mapsto \int_{\mathbb{R}} f(x, y)\,dx$. -/
theorem HasBivariatePDF.map_snd_eq_withDensity [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f) :
    Measure.map Y P = volume.withDensity (fun y ↦ ENNReal.ofReal (∫ x, f x y)) :=
  h.swap.map_fst_eq_withDensity

/-- On a finite measure space, `ProbabilityTheory.HasBivariatePDF` implies `MeasureTheory.HasPDF`
for the first coordinate $X$. -/
theorem HasBivariatePDF.hasPDF_fst [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f) :
    HasPDF X P volume :=
  hasPDF_of_map_eq_withDensity h.measurable_left.aemeasurable _
    h.integrable_marginal_fst.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    h.map_fst_eq_withDensity

/-- On a finite measure space, `ProbabilityTheory.HasBivariatePDF` implies `MeasureTheory.HasPDF`
for the second coordinate $Y$. -/
theorem HasBivariatePDF.hasPDF_snd [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : HasPDF Y P volume := h.swap.hasPDF_fst

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $(P \{X \in s \wedge Y
\in t\}).\mathrm{toReal} = \int_s \int_t f(u, v)\,dv\,du$ for measurable $s, t$. -/
theorem HasBivariatePDF.toReal_measure_prod_mem [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (P {ω | X ω ∈ s ∧ Y ω ∈ t}).toReal = ∫ u in s, ∫ v in t, f u v := by
  have hpre : {ω | X ω ∈ s ∧ Y ω ∈ t} = (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) := rfl
  have hmeas_prod : Measurable (fun ω ↦ (X ω, Y ω)) := h.measurable_left.prodMk h.measurable_right
  rw [hpre, ← Measure.map_apply hmeas_prod (hs.prod ht), h.map_eq_withDensity,
    withDensity_apply _ (hs.prod ht)]
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (s ×ˢ t) (volume : Measure (ℝ × ℝ)) :=
    h.integrable_uncurry.integrableOn
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_on
    (Eventually.of_forall fun p ↦ h.nonneg p.1 p.2)
  rw [← hofReal, ENNReal.toReal_ofReal (setIntegral_nonneg (hs.prod ht) fun p _ ↦ h.nonneg p.1
    p.2)]
  rw [Measure.volume_eq_prod] at hint_on ⊢
  exact setIntegral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) hint_on

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $(P \{X \le x \wedge Y
\le y\}).\mathrm{toReal} = \int_{(-\infty, x]} \int_{(-\infty, y]} f(u, v)\,dv\,du$. -/
theorem HasBivariatePDF.toReal_measure_le_and_le [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (x y : ℝ) :
    (P {ω | X ω ≤ x ∧ Y ω ≤ y}).toReal = ∫ u in Iic x, ∫ v in Iic y, f u v :=
  h.toReal_measure_prod_mem measurableSet_Iic measurableSet_Iic

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $(P \{x < X \wedge y <
Y\}).\mathrm{toReal} = \int_{(x, \infty)} \int_{(y, \infty)} f(u, v)\,dv\,du$. -/
theorem HasBivariatePDF.toReal_measure_lt_and_lt [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (x y : ℝ) :
    (P {ω | x < X ω ∧ y < Y ω}).toReal = ∫ u in Ioi x, ∫ v in Ioi y, f u v :=
  h.toReal_measure_prod_mem measurableSet_Ioi measurableSet_Ioi

/-- On a finite measure space, $(P \{X \le x \wedge Y \le y\}).\mathrm{toReal}$ converges to $(P
\{Y \le y\}).\mathrm{toReal}$ as $x \to +\infty$. -/
theorem tendsto_toReal_measure_le_and_le_atTop {P : Measure Ω} [IsFiniteMeasure P]
    (X Y : Ω → ℝ) (y : ℝ) : Tendsto (fun x : ℝ ↦ (P {ω | X ω ≤ x ∧ Y ω ≤ y}).toReal) atTop
      (𝓝 (P {ω | Y ω ≤ y}).toReal) := by
  have hmono : Monotone (fun x : ℝ ↦ {ω : Ω | X ω ≤ x ∧ Y ω ≤ y}) :=
    fun x₁ x₂ hx ω hω ↦ ⟨hω.1.trans hx, hω.2⟩
  have hunion : (⋃ n : ℕ, {ω : Ω | X ω ≤ (n : ℝ) ∧ Y ω ≤ y}) = {ω : Ω | Y ω ≤ y} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ let ⟨n, hn⟩ := exists_nat_ge (X ω); ⟨n, hn, hy⟩⟩
  have hseq : Tendsto (fun n : ℕ ↦ P {ω | X ω ≤ (n : ℝ) ∧ Y ω ≤ y}) atTop (𝓝 (P {ω | Y ω ≤ y})) :=
    hunion ▸ tendsto_measure_iUnion_atTop (fun m n hmn ↦ hmono (Nat.cast_le.mpr hmn))
  have hreal_tendsto : Tendsto (fun x : ℝ ↦ P {ω | X ω ≤ x ∧ Y ω ≤ y}) atTop
      (𝓝 (P {ω | Y ω ≤ y})) := by
    refine tendsto_atTop_isLUB (fun x₁ x₂ hx ↦ measure_mono (hmono hx)) ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩; exact measure_mono fun ω hω ↦ hω.2
    · exact fun b hb ↦ le_of_tendsto hseq (Eventually.of_forall fun n ↦ hb ⟨(n : ℝ), rfl⟩)
  exact (ENNReal.tendsto_toReal (measure_ne_top P {ω | Y ω ≤ y})).comp hreal_tendsto

/-- Under `ProbabilityTheory.HasBivariatePDF`, measurable $\varphi(X, Y)$ is $P$-integrable if
and only if $(x, y) \mapsto \varphi(x, y)\,f(x, y)$ is planar integrable. -/
theorem HasBivariatePDF.integrable_mul_iff
    (h : HasBivariatePDF X Y P f) {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P ↔
      Integrable (fun p : ℝ × ℝ ↦ φ p.1 p.2 * f p.1 p.2) volume := by
  have hmeas_XY : Measurable (fun ω ↦ (X ω, Y ω)) := h.measurable_left.prodMk h.measurable_right
  have hcomp : (fun ω ↦ φ (X ω) (Y ω)) = Function.uncurry φ ∘ fun ω ↦ (X ω, Y ω) := rfl
  rw [hcomp, ← integrable_map_measure hφ.aestronglyMeasurable hmeas_XY.aemeasurable,
    h.map_eq_withDensity, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (ρ := fun p : ℝ × ℝ ↦ f p.1 p.2) h.measurable_uncurry.aemeasurable
      (ae_of_all _ fun p ↦ h.nonneg p.1 p.2)]
  exact integrable_congr (ae_of_all _ fun p ↦ mul_comm (f p.1 p.2) (φ p.1 p.2))

/-- Under `ProbabilityTheory.HasBivariatePDF`, an integrable measurable observable satisfies
$\int \varphi(X, Y)\,dP = \int_{\mathbb{R}} \int_{\mathbb{R}} \varphi(x, y)\,f(x, y)\,dy\,dx$. -/
theorem HasBivariatePDF.integral_comp_eq
    (h : HasBivariatePDF X Y P f) {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ))
    (hφ_int : Integrable (fun ω ↦ φ (X ω) (Y ω)) P) :
    ∫ ω, φ (X ω) (Y ω) ∂P = ∫ x, ∫ y, φ x y * f x y := by
  have hmeas_XY : Measurable (fun ω ↦ (X ω, Y ω)) := h.measurable_left.prodMk h.measurable_right
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 p.2 * f p.1 p.2) volume :=
    (h.integrable_mul_iff hφ).mp hφ_int
  have h1 : ∫ ω, φ (X ω) (Y ω) ∂P =
      ∫ p : ℝ × ℝ, Function.uncurry φ p ∂(Measure.map (fun ω ↦ (X ω, Y ω)) P) :=
    (integral_map hmeas_XY.aemeasurable hφ.aestronglyMeasurable).symm
  rw [h1, h.map_eq_withDensity, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (ρ := fun p : ℝ × ℝ ↦ f p.1 p.2) h.measurable_uncurry.aemeasurable
    (ae_of_all _ fun p ↦ h.nonneg p.1 p.2)]
  have hsmul : (fun p : ℝ × ℝ ↦ f p.1 p.2 • Function.uncurry φ p) =
      fun p : ℝ × ℝ ↦ φ p.1 p.2 * f p.1 p.2 := by
    ext p; rw [smul_eq_mul, mul_comm]; rfl
  rw [hsmul]; rw [Measure.volume_eq_prod] at hprod_int ⊢
  exact integral_prod (fun p : ℝ × ℝ ↦ φ p.1 p.2 * f p.1 p.2) hprod_int

end BivariatePDF

section PlanarShearConvolution

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}

/-- If $(X, Y)$ satisfies `ProbabilityTheory.HasBivariatePDF` with density $f$, then $(X, X +
Y)$ has bivariate density $(x, s) \mapsto f(x, s - x)$. -/
theorem HasBivariatePDF.shear_add (h : HasBivariatePDF X Y P f) :
    HasBivariatePDF X (fun ω ↦ X ω + Y ω) P (fun x s ↦ f x (s - x)) := by
  have hmeas_shear : Measurable (Function.uncurry fun x s : ℝ ↦ f x (s - x)) :=
    h.measurable_uncurry.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  refine ⟨h.measurable_left, h.measurable_left.add h.measurable_right, hmeas_shear,
    fun x s ↦ h.nonneg x (s - x), ?_⟩
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 + p.2)
  have hS : Measurable S := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hcomp : (fun ω ↦ (X ω, X ω + Y ω)) = S ∘ fun ω ↦ (X ω, Y ω) := rfl
  rw [hcomp, ← Measure.map_map hS (h.measurable_left.prodMk h.measurable_right),
    h.map_eq_withDensity]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hS hs, withDensity_apply _ (hS hs), withDensity_apply _ hs,
    ← lintegral_indicator (hS hs), ← lintegral_indicator hs]
  have hind : (S ⁻¹' s).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) =
      (s.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q.1 (q.2 - q.1))) ∘ S := by
    ext p; by_cases hp : S p ∈ s
    · rw [Function.comp_apply, indicator_of_mem (show p ∈ S ⁻¹' s from hp), indicator_of_mem hp]
      simp [S]
    · rw [Function.comp_apply, indicator_of_notMem (show p ∉ S ⁻¹' s from hp),
        indicator_of_notMem hp]
  have hmeas_ind :
      Measurable (s.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q.1 (q.2 - q.1))) :=
    hmeas_shear.ennreal_ofReal.indicator hs
  rw [hind, Measure.volume_eq_prod,
    lintegral_prod _ (hmeas_ind.comp hS).aemeasurable, lintegral_prod _ hmeas_ind.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_add_left_eq_self
    (fun y ↦ s.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q.1 (q.2 - q.1))) (x, y)) x

/-- If $f$ vanishes outside the nonnegative quadrant $[0, \infty)^2$, then the sheared density
$g(x, s) = f(x, s - x)$ vanishes whenever $x < 0$ or $s < x$. -/
theorem shear_eq_zero_of_lt_or_lt
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {x s : ℝ} (hxs : x < 0 ∨ s < x) :
    f x (s - x) = 0 :=
  hxs.elim (fun hx ↦ hf_supp x (s - x) (Or.inl hx))
    (fun hs ↦ hf_supp x (s - x) (Or.inr (sub_neg.mpr hs)))

/-- Under `ProbabilityTheory.HasBivariatePDF` with density supported on $[0, \infty)^2$, the
event $\{X \le 0\}$ has measure zero. -/
theorem HasBivariatePDF.measure_fst_nonpos_eq_zero
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) :
    P {ω | X ω ≤ 0} = 0 := by
  have hpre : {ω | X ω ≤ 0} = (fun ω ↦ (X ω, Y ω)) ⁻¹' (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply (h.measurable_left.prodMk h.measurable_right)
      (measurableSet_Iic.prod MeasurableSet.univ),
    h.map_eq_withDensity, withDensity_apply _ (measurableSet_Iic.prod MeasurableSet.univ),
    Measure.volume_eq_prod, ← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
    lintegral_prod _ (h.measurable_ofReal_uncurry.indicator
      (measurableSet_Iic.prod MeasurableSet.univ)).aemeasurable]
  have hind : (fun x : ℝ ↦ ∫⁻ y : ℝ, (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) (x, y)) =
      (Iic (0 : ℝ)).indicator (fun x : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f x y)) := by
    ext x; by_cases hx : x ≤ 0 <;> simp [hx]
  rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_congr Iio_ae_eq_Iic.symm]
  have hzero : ∀ x ∈ Iio (0 : ℝ), (∫⁻ y : ℝ, ENNReal.ofReal (f x y)) = 0 := fun x hx ↦ by
    simp [hf_supp x _ (Or.inl hx)]
  rw [setLIntegral_congr_fun measurableSet_Iio hzero, lintegral_zero]

/-- Under `ProbabilityTheory.HasBivariatePDF` with density supported on $[0, \infty)^2$, the
event $\{Y \le 0\}$ has measure zero. -/
theorem HasBivariatePDF.measure_snd_nonpos_eq_zero
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) :
    P {ω | Y ω ≤ 0} = 0 :=
  h.swap.measure_fst_nonpos_eq_zero fun y x hyx ↦ hf_supp x y hyx.symm

private lemma setIntegral_eq_of_symmDiff_eq_zero {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {g : ℝ → ℝ}
    (hzero : ∀ t, (t ∈ A ∧ t ∉ B) ∨ (t ∈ B ∧ t ∉ A) → g t = 0) :
    (∫ t in A, g t) = ∫ t in B, g t := by
  rw [← integral_indicator hA, ← integral_indicator hB]; congr 1; ext t
  by_cases htA : t ∈ A <;> by_cases htB : t ∈ B
  · rw [indicator_of_mem htA, indicator_of_mem htB]
  · rw [indicator_of_mem htA, indicator_of_notMem htB, hzero t (Or.inl ⟨htA, htB⟩)]
  · rw [indicator_of_notMem htA, indicator_of_mem htB, (hzero t (Or.inr ⟨htB, htA⟩)).symm]
  · rw [indicator_of_notMem htA, indicator_of_notMem htB]

private lemma setIntegral_Iic_shear_eq_Icc
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (u s : ℝ) :
    (∫ v in Iic s, f u (v - u)) = ∫ v in Icc u s, f u (v - u) :=
  setIntegral_eq_of_symmDiff_eq_zero measurableSet_Iic measurableSet_Icc fun v hv ↦ by
    rcases hv with ⟨hvs, hvnot⟩ | ⟨hvIcc, hvnot⟩
    · exact shear_eq_zero_of_lt_or_lt hf_supp (Or.inr (lt_of_not_ge fun huv ↦ hvnot ⟨huv, hvs⟩))
    · exact False.elim (hvnot hvIcc.2)

private lemma setIntegral_Icc_shear_eq_sub {f : ℝ → ℝ → ℝ} (u s : ℝ) :
    (∫ v in Icc u s, f u (v - u)) = ∫ y in Icc 0 (s - u), f u y := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (Icc (0 : ℝ) (s - u)).indicator (f u) y) u)
  congr 1; ext v
  by_cases hv : v ∈ Icc u s
  · have hy : v - u ∈ Icc (0 : ℝ) (s - u) := ⟨sub_nonneg.mpr hv.1, sub_le_sub_right hv.2 u⟩
    rw [indicator_of_mem hv, indicator_of_mem hy]
  · have hy : v - u ∉ Icc (0 : ℝ) (s - u) := fun hm ↦
      hv ⟨sub_nonneg.mp hm.1, by linarith [hm.2]⟩
    rw [indicator_of_notMem hv, indicator_of_notMem hy]

/-- When $f$ vanishes outside $[0, \infty)^2$, $(P \{X \le x \wedge X + Y \le
s\}).\mathrm{toReal} = \int_{(-\infty, \min(x, s)]} \int_{[u, s]} f(u, v - u)\,dv\,du$. -/
theorem HasBivariatePDF.toReal_measure_le_and_add_le_eq_Iic_min [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (x s : ℝ) :
    (P {ω | X ω ≤ x ∧ X ω + Y ω ≤ s}).toReal =
      ∫ u in Iic (min x s), ∫ v in Icc u s, f u (v - u) := by
  rw [h.shear_add.toReal_measure_le_and_le x s]
  simp_rw [setIntegral_Iic_shear_eq_Icc hf_supp]
  refine setIntegral_eq_of_symmDiff_eq_zero measurableSet_Iic measurableSet_Iic fun u hu ↦ ?_
  rcases hu with ⟨hux, hunot⟩ | ⟨humin, hunot⟩
  · have hus : ¬ u ≤ s := fun hus ↦ hunot (le_min hux hus)
    rw [Icc_eq_empty hus, setIntegral_empty]
  · exact False.elim (hunot (le_min_iff.mp humin).1)

/-- When $f$ vanishes outside $[0, \infty)^2$, $(P \{X \le x \wedge X + Y \le
s\}).\mathrm{toReal} = \int_{[0, \min(x, s)]} \int_{[u, s]} f(u, v - u)\,dv\,du$. -/
theorem HasBivariatePDF.toReal_measure_le_and_add_le_eq_Icc_min [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (x s : ℝ) :
    (P {ω | X ω ≤ x ∧ X ω + Y ω ≤ s}).toReal =
      ∫ u in Icc 0 (min x s), ∫ v in Icc u s, f u (v - u) := by
  rw [h.toReal_measure_le_and_add_le_eq_Iic_min hf_supp x s]
  refine setIntegral_eq_of_symmDiff_eq_zero measurableSet_Iic measurableSet_Icc fun u hu ↦ ?_
  rcases hu with ⟨hum, hunot⟩ | ⟨huIcc, hunot⟩
  · have hu0 : u < 0 := lt_of_not_ge fun h0 ↦ hunot ⟨h0, hum⟩
    exact setIntegral_eq_zero_of_forall_eq_zero fun v _ ↦
      shear_eq_zero_of_lt_or_lt hf_supp (Or.inl hu0)
  · exact False.elim (hunot huIcc.2)

/-- For $x \le s$, the joint cumulative distribution function of $(X, X + Y)$ equals $\int_{[0,
x]} \int_{[u, s]} f(u, v - u)\,dv\,du$. -/
theorem HasBivariatePDF.toReal_measure_le_and_add_le_of_le [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {x s : ℝ} (hxs : x ≤ s) :
    (P {ω | X ω ≤ x ∧ X ω + Y ω ≤ s}).toReal = ∫ u in Icc 0 x, ∫ v in Icc u s, f u (v - u) := by
  rw [h.toReal_measure_le_and_add_le_eq_Icc_min hf_supp x s, min_eq_left hxs]

/-- When $f$ vanishes outside $[0, \infty)^2$, $(P \{X \le x \wedge X + Y \le
s\}).\mathrm{toReal} = \int_{[0, \min(x, s)]} \int_{[0, s - u]} f(u, y)\,dy\,du$. -/
theorem HasBivariatePDF.toReal_measure_le_and_add_le_eq_sub [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (x s : ℝ) :
    (P {ω | X ω ≤ x ∧ X ω + Y ω ≤ s}).toReal =
      ∫ u in Icc 0 (min x s), ∫ y in Icc 0 (s - u), f u y := by
  rw [h.toReal_measure_le_and_add_le_eq_Icc_min hf_supp x s]
  simp_rw [setIntegral_Icc_shear_eq_sub]

/-- When $f$ vanishes outside $[0, \infty)^2$, the marginal event $\{X + Y \le s\}$ has the same
measure as the diagonal joint event $\{X \le s \wedge X + Y \le s\}$. -/
theorem HasBivariatePDF.measure_add_le_eq_measure_le_and_add_le {X Y : Ω → ℝ} {P : Measure Ω}
    {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (s : ℝ) :
    P {ω | X ω + Y ω ≤ s} = P {ω | X ω ≤ s ∧ X ω + Y ω ≤ s} := by
  refine le_antisymm ?_ (measure_mono fun ω hω ↦ hω.2)
  calc
    P {ω | X ω + Y ω ≤ s} ≤ P ({ω | X ω ≤ s ∧ X ω + Y ω ≤ s} ∪ {ω | Y ω ≤ 0}) := by
      refine measure_mono fun ω hω ↦ ?_
      have hω' : X ω + Y ω ≤ s := hω
      by_cases hxs : X ω ≤ s
      · exact Or.inl ⟨hxs, hω'⟩
      · exact Or.inr (show Y ω ≤ 0 by linarith)
    _ ≤ P {ω | X ω ≤ s ∧ X ω + Y ω ≤ s} + P {ω | Y ω ≤ 0} := measure_union_le _ _
    _ = P {ω | X ω ≤ s ∧ X ω + Y ω ≤ s} := by
      rw [h.measure_snd_nonpos_eq_zero hf_supp, add_zero]

/-- When $f$ vanishes outside $[0, \infty)^2$, $(P \{X + Y \le s\}).\mathrm{toReal} = \int_{[0,
s]} \int_{[0, s - u]} f(u, y)\,dy\,du$. -/
theorem HasBivariatePDF.toReal_measure_add_le [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (s : ℝ) :
    (P {ω | X ω + Y ω ≤ s}).toReal = ∫ u in Icc 0 s, ∫ y in Icc 0 (s - u), f u y := by
  rw [h.measure_add_le_eq_measure_le_and_add_le hf_supp s,
    h.toReal_measure_le_and_add_le_eq_sub hf_supp s s, min_self]

/-- As $x \to +\infty$, the joint cumulative distribution function $G(x, s) = P(X \le x \wedge X
+ Y \le s)$ converges to the marginal cumulative distribution function $F_S(s) = P(X + Y \le s)$.
-/
theorem tendsto_toReal_measure_le_and_add_le_atTop {P : Measure Ω} [IsFiniteMeasure P]
    (X Y : Ω → ℝ) (s : ℝ) : Tendsto (fun x : ℝ ↦ (P {ω | X ω ≤ x ∧ X ω + Y ω ≤ s}).toReal) atTop
      (𝓝 (P {ω | X ω + Y ω ≤ s}).toReal) :=
  tendsto_toReal_measure_le_and_le_atTop X (fun ω ↦ X ω + Y ω) s

private lemma setIntegral_Ioi_shear_eq_sub (f : ℝ → ℝ → ℝ) (u s : ℝ) :
    (∫ v in Ioi s, f u (v - u)) = ∫ y in Ioi (s - u), f u y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (Ioi (s - u)).indicator (f u) y) u
  refine Eq.trans ?_ hshift
  congr 1; ext v
  by_cases hv : v ∈ Ioi s
  · have hy : v - u ∈ Ioi (s - u) := sub_lt_sub_right hv u
    rw [indicator_of_mem hv, indicator_of_mem hy]
  · have hy : v - u ∉ Ioi (s - u) := fun hm ↦ hv ((sub_lt_sub_iff_right u).mp hm)
    rw [indicator_of_notMem hv, indicator_of_notMem hy]

/-- When $f$ vanishes outside $[0, \infty)^2$ and $x \le s$, $(P \{x < X \wedge s < X +
Y\}).\mathrm{toReal}$ splits into integrals over $[x, s]$ and $(s, \infty)$. -/
theorem HasBivariatePDF.toReal_measure_lt_and_add_lt [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {x s : ℝ} (hxs : x ≤ s) :
    (P {ω | x < X ω ∧ s < X ω + Y ω}).toReal = (∫ u in Icc x s, ∫ y in Ioi (s - u), f u y) +
        ∫ u in Ioi s, ∫ y in Ioi 0, f u y := by
  rw [h.shear_add.toReal_measure_lt_and_lt x s]
  have hint_slice : Integrable (fun u : ℝ ↦ ∫ v in Ioi s, f u (v - u)) volume := by
    have hint : Integrable (fun p : ℝ × ℝ ↦
        (Ioi s).indicator (fun v ↦ f p.1 (v - p.1)) p.2) (volume.prod volume) := by
      have hshear_int := h.shear_add.integrable_uncurry
      rw [Measure.volume_eq_prod] at hshear_int
      have hmeas : Measurable (fun p : ℝ × ℝ ↦
          (Ioi s).indicator (fun v ↦ f p.1 (v - p.1)) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ (Ioi s).indicator (fun v ↦ f p.1 (v - p.1)) p.2) =
            (univ ×ˢ Ioi s).indicator (fun p : ℝ × ℝ ↦ f p.1 (p.2 - p.1)) := by
          ext p; by_cases hp : p.2 ∈ Ioi s
          · have hp' : p ∈ univ ×ˢ Ioi s := ⟨trivial, hp⟩
            rw [indicator_of_mem hp, indicator_of_mem hp']
          · rw [indicator_of_notMem hp,
              indicator_of_notMem (fun hm : p ∈ univ ×ˢ Ioi s ↦ hp hm.2)]
        rw [heq]
        exact h.shear_add.measurable_uncurry.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
      refine hshear_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p.2 ∈ Ioi s
      · rw [indicator_of_mem hp, Real.norm_of_nonneg (h.nonneg p.1 (p.2 - p.1))]; exact le_rfl
      · rw [indicator_of_notMem hp, norm_zero]; exact h.nonneg p.1 (p.2 - p.1)
    simpa [integral_indicator measurableSet_Ioi] using hint.integral_prod_left
  rw [← Ioc_union_Ioi_eq_Ioi hxs,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_slice.integrableOn
      hint_slice.integrableOn, integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
  congr 1
  · simp_rw [setIntegral_Ioi_shear_eq_sub]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hrestrict : (∫ v in Ioi s, f u (v - u)) = ∫ v in Ioi u, f u (v - u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hae : (Ioi s).indicator (fun v ↦ f u (v - u)) =ᵐ[volume]
          (Ioi u).indicator (fun v ↦ f u (v - u)) := by
        have hne : ({u} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
          rw [mem_ae_iff, compl_compl, Real.volume_singleton]
        filter_upwards [hne] with v hvu
        by_cases hvs : v ∈ Ioi s
        · by_cases huv : v ∈ Ioi u
          · rw [indicator_of_mem hvs, indicator_of_mem huv]
          · have hlt : v < u := lt_of_le_of_ne (not_lt.mp huv) hvu
            rw [indicator_of_mem hvs, indicator_of_notMem huv,
              shear_eq_zero_of_lt_or_lt hf_supp (Or.inr hlt)]
        · have huv : v ∉ Ioi u := fun hm ↦ hvs (lt_trans hu hm)
          rw [indicator_of_notMem hvs, indicator_of_notMem huv]
      exact integral_congr_ae hae
    rw [hrestrict, setIntegral_Ioi_shear_eq_sub, sub_self]

/-- When $f$ vanishes outside $[0, \infty)^2$, the marginal tail event $\{s < X + Y\}$ has the
same measure as the joint survival event $\{0 < X \wedge s < X + Y\}$. -/
theorem HasBivariatePDF.measure_add_lt_eq_measure_pos_and_add_lt {X Y : Ω → ℝ} {P : Measure Ω}
    {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (s : ℝ) :
    P {ω | s < X ω + Y ω} = P {ω | 0 < X ω ∧ s < X ω + Y ω} := by
  refine le_antisymm ?_ (measure_mono fun ω hω ↦ hω.2)
  calc
    P {ω | s < X ω + Y ω} ≤ P ({ω | 0 < X ω ∧ s < X ω + Y ω} ∪ {ω | X ω ≤ 0}) := by
      refine measure_mono fun ω hω ↦ ?_
      by_cases hx : 0 < X ω
      · exact Or.inl ⟨hx, hω⟩
      · exact Or.inr (not_lt.mp hx)
    _ ≤ P {ω | 0 < X ω ∧ s < X ω + Y ω} + P {ω | X ω ≤ 0} := measure_union_le _ _
    _ = P {ω | 0 < X ω ∧ s < X ω + Y ω} := by
      rw [h.measure_fst_nonpos_eq_zero hf_supp, add_zero]

/-- When $f$ vanishes outside $[0, \infty)^2$ and $0 \le s$, $(P \{s < X + Y\}).\mathrm{toReal}$
splits into integrals over $[0, s]$ and $(s, \infty)$. -/
theorem HasBivariatePDF.toReal_measure_add_lt [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {s : ℝ} (hs : 0 ≤ s) :
    (P {ω | s < X ω + Y ω}).toReal = (∫ u in Icc 0 s, ∫ y in Ioi (s - u), f u y) +
        ∫ u in Ioi s, ∫ y in Ioi 0, f u y := by
  rw [h.measure_add_lt_eq_measure_pos_and_add_lt hf_supp s,
    h.toReal_measure_lt_and_add_lt hf_supp hs]

/-- If $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ vanishes outside $[0, \infty)^2$, then
$\int_{\mathbb{R}} f(x, s - x)\,dx = \int_{[0, s]} f(x, s - x)\,dx$ for every $s \in
\mathbb{R}$. -/
theorem integral_shear_eq_setIntegral_Icc (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (s : ℝ) :
    (∫ x, f x (s - x)) = ∫ x in Icc 0 s, f x (s - x) := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases hx : x ∈ Icc 0 s
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    by_cases hx0 : x < 0
    · exact shear_eq_zero_of_lt_or_lt hf_supp (Or.inl hx0)
    · have hsx : s < x := lt_of_not_ge fun hxs ↦ hx ⟨not_lt.mp hx0, hxs⟩
      exact shear_eq_zero_of_lt_or_lt hf_supp (Or.inr hsx)

/-- When $f$ vanishes outside $[0, \infty)^2$ on a finite measure space, $P \circ (X + Y)^{-1}$
has Lebesgue density $s \mapsto \int_{[0, s]} f(x, s - x)\,dx$. -/
theorem HasBivariatePDF.map_add_eq_withDensity [IsFiniteMeasure P] (h : HasBivariatePDF X Y P f)
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) : Measure.map (fun ω ↦ X ω + Y ω) P =
      volume.withDensity (fun s ↦ ENNReal.ofReal (∫ x in Icc 0 s, f x (s - x))) := by
  rw [h.shear_add.map_snd_eq_withDensity]
  simp_rw [integral_shear_eq_setIntegral_Icc hf_supp]

end PlanarShearConvolution

end ProbabilityTheory
