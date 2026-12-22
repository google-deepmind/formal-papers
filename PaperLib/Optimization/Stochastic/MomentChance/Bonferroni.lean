module

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Stochastic.MomentChance.GaussianHalfspace

/-!
# Joint versus Individual Chance Constraints and Bonferroni Allocation

This module establishes the three structural relationships between joint chance constraints (JCCs),
individual chance constraints (ICCs), and additive risk-budget allocations:

1. **Distributionally robust joint implies individual**: whenever a decision `x` is distributionally
   robust JCC feasible at risk tolerance `ε` across a family `Pset` of finite measures, each
   constituent constraint `g j` holds with `Measure.real` at least `1 - ε` under every `P ∈ Pset`.
2. **Bonferroni sum-budget sufficiency**: for any probability measure `P` (and pointwise across any
   ambiguity set `Pset` of probability measures), allocating risk budgets `εs : Fin m → ℝ` with
   `∑ j, εs j ≤ ε` across measurable individual constraint events guarantees joint chance-constraint
   feasibility at level `ε`, specializing for `m ≠ 0` to the uniform split `ε / m`.
3. **Failure of unadjusted individual-to-joint implication**: on `EuclideanSpace ℝ (Fin 2)` under
   the standard bivariate Gaussian `ProbabilityTheory.multivariateGaussian 0 1`, for every interior
   risk tolerance `ε ∈ Set.Ioo 0 1`, each coordinate threshold `ζ j ≤ gaussianReliabilityIndex ε`
   has exact probability `1 - ε`, whereas the joint quadrant event has exact probability
   `(1 - ε) ^ 2 < 1 - ε`, refuting both single-measure and singleton distributionally robust JCC
   feasibility without risk-budget adjustment.

## Main declarations

- `PaperLib.ChanceConstrained.isDRJCCFeasible_fin_one_iff`,
  `PaperLib.ChanceConstrained.IsDRJCCFeasible.measureReal_ge_of_mem`,
  `PaperLib.ChanceConstrained.IsDRJCCFeasible.forall_icc`,
  `PaperLib.ChanceConstrained.IsDRJCCFeasible.implies_icc`.
- `PaperLib.ChanceConstrained.isMeasureJCCFeasible_of_bonferroni`,
  `PaperLib.ChanceConstrained.isMeasureJCCFeasible_of_uniform_bonferroni`,
  `PaperLib.ChanceConstrained.isDRJCCFeasible_of_bonferroni`,
  `PaperLib.ChanceConstrained.isDRJCCFeasible_of_uniform_bonferroni`.
- `PaperLib.ChanceConstrained.multivariateGaussian_zero_one_coord_le`,
  `PaperLib.ChanceConstrained.multivariateGaussian_zero_one_forall_le`,
  `PaperLib.ChanceConstrained.bivariateStdGaussian_coord_le`,
  `PaperLib.ChanceConstrained.bivariateStdGaussian_coord_zero_le`,
  `PaperLib.ChanceConstrained.bivariateStdGaussian_coord_one_le`,
  `PaperLib.ChanceConstrained.bivariateStdGaussian_joint_le`,
  `PaperLib.ChanceConstrained.bivariateStdGaussian_joint_lt_one_sub`,
  `PaperLib.ChanceConstrained.not_isMeasureJCCFeasible_bivariateStdGaussian`.

## References

- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- Arkadi Nemirovski and Alexander Shapiro, "Convex Approximations of Chance Constrained Programs",
  *SIAM Journal on Optimization*, 2006, DOI `10.1137/050622328`.
- Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński,
  *Lectures on Stochastic Programming*, Society for Industrial and Applied Mathematics, 2009,
  DOI `10.1137/1.9780898718751`.
- Steve Zymler, Daniel Kuhn, and Berç Rustem, "Distributionally robust joint chance constraints
  with second-order moment information", *Mathematical Programming*, 2011,
  DOI `10.1007/s10107-011-0494-7`.
* Yoshihiro Kanno, *Structural reliability under uncertainty in moments: distributionally-robust
  reliability-based design optimization*, arXiv:2106.08490 (2021) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set ChanceConstrained
open scoped ENNReal NNReal

namespace PaperLib.ChanceConstrained

/-! ### Distributionally robust joint chance constraints imply individual chance constraints -/

section DRJCCImpliesICC

variable {X Ξ : Type*} [MeasurableSpace Ξ] {m : ℕ}

/-- Single-constraint `Fin 1` characterization of `IsDRJCCFeasible`. -/
theorem isDRJCCFeasible_fin_one_iff (Pset : Set (Measure Ξ)) (g : Fin 1 → X → Ξ → ℝ)
    (ε : ℝ) (x : X) :
    IsDRJCCFeasible Pset g ε x ↔ ∀ P ∈ Pset, 1 - ε ≤ P.real {ξ | g 0 x ξ ≤ 0} := by
  simp only [isDRJCCFeasible_iff, isMeasureJCCFeasible_fin_one_iff]

variable {P : Measure Ξ} {Pset : Set (Measure Ξ)} {g : Fin m → X → Ξ → ℝ} {ε : ℝ} {x : X}

/-- If `x` is distributionally robust JCC feasible for `(Pset, g, ε)`, then at any finite measure
`P ∈ Pset` every individual constraint `g j x ξ ≤ 0` holds with real measure at least `1 - ε`. -/
theorem IsDRJCCFeasible.measureReal_ge_of_mem [IsFiniteMeasure P]
    (h : IsDRJCCFeasible Pset g ε x) (hP : P ∈ Pset) (j : Fin m) :
    1 - ε ≤ P.real {ξ | g j x ξ ≤ 0} :=
  isMeasureJCCFeasible_implies_icc (h.isMeasureJCCFeasible hP) j

/-- If `x` is distributionally robust JCC feasible for `(Pset, g, ε)` across a set `Pset` of finite
measures, then every individual constraint `g j` holds with real measure at least `1 - ε` uniformly
over all `j : Fin m` and all `P ∈ Pset`. -/
theorem IsDRJCCFeasible.forall_icc (h : IsDRJCCFeasible Pset g ε x)
    (hfin : ∀ P ∈ Pset, IsFiniteMeasure P) :
    ∀ j : Fin m, ∀ P ∈ Pset, 1 - ε ≤ P.real {ξ | g j x ξ ≤ 0} := by
  intro j P hP
  have hPfin : IsFiniteMeasure P := hfin P hP
  exact IsDRJCCFeasible.measureReal_ge_of_mem h hP j

/-- Pointwise projection of `IsDRJCCFeasible.forall_icc` at a member `P ∈ Pset` and constraint index
`j : Fin m` when every measure in `Pset` is finite. See `IsDRJCCFeasible.measureReal_ge_of_mem`
when only `P` is known to be finite. -/
theorem IsDRJCCFeasible.implies_icc (h : IsDRJCCFeasible Pset g ε x)
    (hfin : ∀ Q ∈ Pset, IsFiniteMeasure Q) (hP : P ∈ Pset) (j : Fin m) :
    1 - ε ≤ P.real {ξ | g j x ξ ≤ 0} :=
  IsDRJCCFeasible.forall_icc h hfin j P hP

end DRJCCImpliesICC

/-! ### Bonferroni risk-budget allocation -/

section BonferroniAllocation

variable {X Ξ : Type*} [MeasurableSpace Ξ] {m : ℕ}

/-- **Bonferroni sum-budget sufficiency (single measure)**: for a probability measure `P`, if each
individual constraint event `{ξ | g j x ξ ≤ 0}` is measurable and holds with probability at least
`1 - εs j` where `∑ j, εs j ≤ ε`, then `x` is measure-JCC feasible at risk tolerance `ε`. -/
theorem isMeasureJCCFeasible_of_bonferroni (P : Measure Ξ) [IsProbabilityMeasure P]
    {g : Fin m → X → Ξ → ℝ} {x : X} {ε : ℝ} {εs : Fin m → ℝ}
    (hmeas : ∀ j, MeasurableSet {ξ | g j x ξ ≤ 0}) (hsum : ∑ j, εs j ≤ ε)
    (hicc : ∀ j, 1 - εs j ≤ P.real {ξ | g j x ξ ≤ 0}) :
    IsMeasureJCCFeasible P g ε x := by
  rw [isMeasureJCCFeasible_iff]
  have hE_compl : (jointSatisfiedEvent g x)ᶜ = ⋃ j : Fin m, {ξ | g j x ξ ≤ 0}ᶜ := by
    rw [jointSatisfiedEvent_eq_iInter, Set.compl_iInter]
  have hE_meas : MeasurableSet (jointSatisfiedEvent g x) := by
    rw [jointSatisfiedEvent_eq_iInter]
    exact MeasurableSet.iInter hmeas
  have hviol : 1 - P.real (jointSatisfiedEvent g x) ≤ ε :=
    calc 1 - P.real (jointSatisfiedEvent g x)
      _ = P.real (jointSatisfiedEvent g x)ᶜ := by
          rw [measureReal_compl hE_meas, probReal_univ]
      _ = P.real (⋃ j : Fin m, {ξ | g j x ξ ≤ 0}ᶜ) := by rw [hE_compl]
      _ ≤ ∑ j : Fin m, P.real {ξ | g j x ξ ≤ 0}ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin m, εs j := Finset.sum_le_sum fun j _ ↦ by
          rw [measureReal_compl (hmeas j), probReal_univ]
          linarith [hicc j]
      _ ≤ ε := hsum
  linarith

/-- **Uniform Bonferroni sufficiency (single measure)**: for `m ≠ 0` and a probability measure `P`,
if each measurable individual constraint `{ξ | g j x ξ ≤ 0}` holds with probability at least
`1 - ε / m`, then `x` is measure-JCC feasible at risk tolerance `ε`. -/
theorem isMeasureJCCFeasible_of_uniform_bonferroni (P : Measure Ξ) [IsProbabilityMeasure P]
    {g : Fin m → X → Ξ → ℝ} {x : X} {ε : ℝ} (hm : m ≠ 0)
    (hmeas : ∀ j, MeasurableSet {ξ | g j x ξ ≤ 0})
    (hicc : ∀ j, 1 - ε / m ≤ P.real {ξ | g j x ξ ≤ 0}) :
    IsMeasureJCCFeasible P g ε x := by
  refine isMeasureJCCFeasible_of_bonferroni P hmeas ?_ hicc
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hm)]

/-- **Bonferroni sum-budget sufficiency (distributionally robust)**: for a set `Pset` of probability
measures, if each individual constraint event `{ξ | g j x ξ ≤ 0}` is measurable and holds with
probability at least `1 - εs j` across all `P ∈ Pset` where `∑ j, εs j ≤ ε`, then `x` is
distributionally robust JCC feasible for `(Pset, g, ε)`. -/
theorem isDRJCCFeasible_of_bonferroni {Pset : Set (Measure Ξ)}
    {g : Fin m → X → Ξ → ℝ} {x : X} {ε : ℝ} {εs : Fin m → ℝ}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hmeas : ∀ j, MeasurableSet {ξ | g j x ξ ≤ 0}) (hsum : ∑ j, εs j ≤ ε)
    (hicc : ∀ j, ∀ P ∈ Pset, 1 - εs j ≤ P.real {ξ | g j x ξ ≤ 0}) :
    IsDRJCCFeasible Pset g ε x := by
  rw [isDRJCCFeasible_iff]
  intro P hP
  have hPprob : IsProbabilityMeasure P := hprob P hP
  exact isMeasureJCCFeasible_of_bonferroni P hmeas hsum fun j ↦ hicc j P hP

/-- **Uniform Bonferroni sufficiency (distributionally robust)**: for `m ≠ 0` and a set `Pset` of
probability measures, if each measurable individual constraint `{ξ | g j x ξ ≤ 0}` holds with
probability at least `1 - ε / m` across all `P ∈ Pset`, then `x` is distributionally robust JCC
feasible for `(Pset, g, ε)`. -/
theorem isDRJCCFeasible_of_uniform_bonferroni {Pset : Set (Measure Ξ)}
    {g : Fin m → X → Ξ → ℝ} {x : X} {ε : ℝ} (hm : m ≠ 0)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hmeas : ∀ j, MeasurableSet {ξ | g j x ξ ≤ 0})
    (hicc : ∀ j, ∀ P ∈ Pset, 1 - ε / m ≤ P.real {ξ | g j x ξ ≤ 0}) :
    IsDRJCCFeasible Pset g ε x := by
  rw [isDRJCCFeasible_iff]
  intro P hP
  have hPprob : IsProbabilityMeasure P := hprob P hP
  exact isMeasureJCCFeasible_of_uniform_bonferroni P hm hmeas fun j ↦ hicc j P hP

end BonferroniAllocation

/-! ### Failure of unadjusted individual-to-joint implication under standard bivariate Gaussian -/

section BivariateGaussianRefutation

/-- Under the standard multivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ ι`,
each coordinate `i : ι` satisfies `ζ i ≤ gaussianReliabilityIndex ε` with exact probability
`1 - ε` for every `ε ∈ Set.Ioo 0 1`. -/
theorem multivariateGaussian_zero_one_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (i : ι) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix ι ι ℝ)).real
      {ζ | ζ i ≤ gaussianReliabilityIndex ε} = 1 - ε := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i)
  have hpre : {ζ : EuclideanSpace ℝ ι | ζ i ≤ gaussianReliabilityIndex ε} =
      (fun ζ : EuclideanSpace ℝ ι ↦ ζ i) ⁻¹' Set.Iic (gaussianReliabilityIndex ε) := rfl
  have hmeas :=
    hmp.measure_preimage (measurableSet_Iic (a := gaussianReliabilityIndex ε)).nullMeasurableSet
  have hreal : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).real
      {ζ | ζ i ≤ gaussianReliabilityIndex ε} =
      (gaussianReal ((0 : EuclideanSpace ℝ ι) i)
        ((1 : Matrix ι ι ℝ) i i).toNNReal).real (Set.Iic (gaussianReliabilityIndex ε)) := by
    rw [hpre, Measure.real, Measure.real, hmeas]
  have hparam : gaussianReal ((0 : EuclideanSpace ℝ ι) i) ((1 : Matrix ι ι ℝ) i i).toNNReal =
      gaussianReal 0 1 := by
    simp
  rw [hreal, hparam, ← cdf_eq_real, cdf_gaussianReliabilityIndex hε]

/-- Under the standard multivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ ι`,
the joint orthant `{ζ | ∀ i : ι, ζ i ≤ gaussianReliabilityIndex ε}` has exact probability
`(1 - ε) ^ Fintype.card ι` for every `ε ∈ Set.Ioo 0 1`. -/
theorem multivariateGaussian_zero_one_forall_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix ι ι ℝ)).real
      {ζ | ∀ i : ι, ζ i ≤ gaussianReliabilityIndex ε} = (1 - ε) ^ Fintype.card ι := by
  let t := gaussianReliabilityIndex ε
  have hmeas_set : MeasurableSet {ζ : EuclideanSpace ℝ ι | ∀ i : ι, ζ i ≤ t} := by
    have heq : {ζ : EuclideanSpace ℝ ι | ∀ i : ι, ζ i ≤ t} =
        ⋂ i : ι, {ζ : EuclideanSpace ℝ ι | ζ i ≤ t} := by ext ζ; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hpre : WithLp.toLp 2 ⁻¹' {ζ : EuclideanSpace ℝ ι | ∀ i : ι, ζ i ≤ t} =
      Set.univ.pi fun _ : ι ↦ Set.Iic t := by
    ext x
    simp [Pi.le_def]
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.real,
    Measure.map_apply (by fun_prop) hmeas_set, hpre, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ((gaussianReal 0 1) (Set.Iic t)).toReal = 1 - ε := by
    rw [← measureReal_def, ← cdf_eq_real, cdf_gaussianReliabilityIndex hε]
  rw [Finset.prod_congr rfl fun _ _ ↦ hfactor, Finset.prod_const, Finset.card_univ]

/-- Under the standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`,
each coordinate `j : Fin 2` satisfies `ζ j ≤ gaussianReliabilityIndex ε` with exact probability
`1 - ε` for every `ε ∈ Set.Ioo 0 1`. -/
theorem bivariateStdGaussian_coord_le {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (j : Fin 2) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {ζ | ζ j ≤ gaussianReliabilityIndex ε} = 1 - ε :=
  multivariateGaussian_zero_one_coord_le hε j

/-- Under the standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`,
the first coordinate satisfies `ζ 0 ≤ gaussianReliabilityIndex ε` with exact probability `1 - ε` for
every `ε ∈ Set.Ioo 0 1`. -/
theorem bivariateStdGaussian_coord_zero_le {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {ζ | ζ 0 ≤ gaussianReliabilityIndex ε} = 1 - ε :=
  bivariateStdGaussian_coord_le hε 0

/-- Under the standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`,
the second coordinate satisfies `ζ 1 ≤ gaussianReliabilityIndex ε` with exact probability `1 - ε`
for every `ε ∈ Set.Ioo 0 1`. -/
theorem bivariateStdGaussian_coord_one_le {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {ζ | ζ 1 ≤ gaussianReliabilityIndex ε} = 1 - ε :=
  bivariateStdGaussian_coord_le hε 1

/-- Under the standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`,
the joint quadrant `{ζ | ζ 0 ≤ gaussianReliabilityIndex ε ∧ ζ 1 ≤ gaussianReliabilityIndex ε}` has
exact probability `(1 - ε) ^ 2` for every `ε ∈ Set.Ioo 0 1`. -/
theorem bivariateStdGaussian_joint_le {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {ζ | ζ 0 ≤ gaussianReliabilityIndex ε ∧ ζ 1 ≤ gaussianReliabilityIndex ε} = (1 - ε) ^ 2 := by
  have heq : {ζ : EuclideanSpace ℝ (Fin 2) |
      ζ 0 ≤ gaussianReliabilityIndex ε ∧ ζ 1 ≤ gaussianReliabilityIndex ε} =
      {ζ | ∀ j : Fin 2, ζ j ≤ gaussianReliabilityIndex ε} := by
    ext ζ
    simp [Fin.forall_fin_two]
  rw [heq, multivariateGaussian_zero_one_forall_le hε, Fintype.card_fin]

/-- Under the standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`,
for every `ε ∈ Set.Ioo 0 1` the joint quadrant probability strictly falls short of `1 - ε`. -/
theorem bivariateStdGaussian_joint_lt_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {ζ | ζ 0 ≤ gaussianReliabilityIndex ε ∧ ζ 1 ≤ gaussianReliabilityIndex ε} < 1 - ε := by
  rw [bivariateStdGaussian_joint_le hε]
  have hpos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hlt : 1 - ε < 1 := sub_lt_self 1 hε.1
  nlinarith

/-- **Non-converse of individual-to-joint chance constraints**: under the standard bivariate
Gaussian `μ₂ = multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)` and any `ε ∈ Set.Ioo 0 1`,
for the two coordinate constraints `g j () ζ = ζ j - gaussianReliabilityIndex ε`, every individual
chance constraint holds at level `1 - ε`, yet `IsMeasureJCCFeasible μ₂ g ε ()` and
`IsDRJCCFeasible {μ₂} g ε ()` both fail. -/
theorem not_isMeasureJCCFeasible_bivariateStdGaussian {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let g : Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun j _ ζ ↦ ζ j - gaussianReliabilityIndex ε
    (∀ j : Fin 2, 1 - ε ≤ μ₂.real {ζ | g j () ζ ≤ 0}) ∧
      ¬ IsMeasureJCCFeasible μ₂ g ε () ∧
      ¬ IsDRJCCFeasible {μ₂} g ε () := by
  dsimp only
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let g : Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j _ ζ ↦ ζ j - gaussianReliabilityIndex ε
  have hicc : ∀ j : Fin 2, 1 - ε ≤ μ₂.real {ζ | g j () ζ ≤ 0} := by
    intro j
    have hev : {ζ : EuclideanSpace ℝ (Fin 2) | g j () ζ ≤ 0} =
        {ζ | ζ j ≤ gaussianReliabilityIndex ε} := by
      ext ζ
      simp [g]
    rw [hev, bivariateStdGaussian_coord_le hε j]
  have hnot_meas : ¬ IsMeasureJCCFeasible μ₂ g ε () := by
    rw [isMeasureJCCFeasible_iff]
    have hjoint : jointSatisfiedEvent g () =
        {ζ : EuclideanSpace ℝ (Fin 2) |
          ζ 0 ≤ gaussianReliabilityIndex ε ∧ ζ 1 ≤ gaussianReliabilityIndex ε} := by
      ext ζ
      simp [g, Fin.forall_fin_two]
    rw [hjoint]
    exact not_le.mpr (bivariateStdGaussian_joint_lt_one_sub hε)
  have hnot_dr : ¬ IsDRJCCFeasible {μ₂} g ε () := fun hdr ↦
    hnot_meas (hdr.isMeasureJCCFeasible rfl)
  exact ⟨hicc, hnot_meas, hnot_dr⟩

end BivariateGaussianRefutation

end PaperLib.ChanceConstrained
