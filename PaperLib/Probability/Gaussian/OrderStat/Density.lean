module

public import PaperLib.Probability.Gaussian.OrderStat.Defs
public import PaperLib.Probability.Gaussian.OrderStat.TieBreaking
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian Order-Statistic Density Factorization via Residual Projection

This module develops the Gaussian residual projection, monotone slice weights, and Lebesgue
density factorization for randomized tie-broken order statistics of finite Gaussian families with
unit marginal variances and arbitrary correlation structure (possibly singular covariance) and mean:

1. **Gaussian residual projection (`ProbabilityTheory.gaussianResidualCoeff`,
   `ProbabilityTheory.gaussianResidual`)**:
   orthogonal decomposition `X ω l = X ω j * cov[X · l, X · j; P] + gaussianResidual X P j ω l`,
   with self-coefficient `1`, upper bound `gaussianResidualCoeff X P l j ≤ 1` from nonnegativity of
   `Var[X · j - X · l; P]`, and independence `indepFun_eval_gaussianResidual` between `X · j` and
   `gaussianResidual X P j` for jointly Gaussian `X`.
2. **Monotone slice inclusion weights and density (`ProbabilityTheory.gaussianOrderStatSliceWeight`,
   `ProbabilityTheory.kTildeMaxWeightSum`, `ProbabilityTheory.kTildeMaxDensity`)**:
   the slice weight `g_j(y) = ∫ v, tieInclusionWeight k (y Σ_{· j} + v) j ∂(P.map V_j)`,
   bounded in `[0, 1]`, nondecreasing and measurable in `y`, giving the marginal identity
   `measureReal_mem_randomArgmaxSet_and_eval_mem_eq` and the centered factorization
   `kTildeMaxDensity_eq_gaussianPDFReal_mul_kTildeMaxWeightSum`.
3. **Density factorization and absolute continuity (`ProbabilityTheory.hasPDF_kTildeMax`,
   `ProbabilityTheory.absolutelyContinuous_map_descOrderStat_volume`,
   `ProbabilityTheory.measureReal_descOrderStat_eq_zero`)**:
   exact `withDensity` presentation and Radon–Nikodym density of `kTildeMax k (X p.1) p.2`,
   absolute continuity of the laws of both `kTildeMax` and `Statistics.descOrderStat` with
   respect to Lebesgue measure, and atomlessness of `Statistics.descOrderStat (X ω) k`.

## References

* Damian Kozbur, *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with
  Discussion of Applications to Multiple Testing*, arXiv:2107.10766 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory

/-! ### 1. Gaussian Residual Projection -/

section ResidualProjection

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The regression coefficient `cov[X · l, X · j; P]` used in the Gaussian residual projection of
`X` onto coordinate `j`. -/
def gaussianResidualCoeff (X : Ω → ι → ℝ) (P : Measure Ω) (l j : ι) : ℝ :=
  cov[fun ω ↦ X ω l, fun ω ↦ X ω j; P]

/-- Defining formula for `ProbabilityTheory.gaussianResidualCoeff`. -/
theorem gaussianResidualCoeff_def (X : Ω → ι → ℝ) (P : Measure Ω) (l j : ι) :
    gaussianResidualCoeff X P l j = cov[fun ω ↦ X ω l, fun ω ↦ X ω j; P] := by
  dsimp only [gaussianResidualCoeff]

/-- The residual coefficient vanishes under the zero measure. -/
@[simp]
theorem gaussianResidualCoeff_zero_measure (X : Ω → ι → ℝ) (l j : ι) :
    gaussianResidualCoeff X (0 : Measure Ω) l j = 0 := by
  simp [gaussianResidualCoeff_def]

/-- The residual coefficient vanishes when the random family is identically zero. -/
@[simp]
theorem gaussianResidualCoeff_zero (P : Measure Ω) (l j : ι) :
    gaussianResidualCoeff (0 : Ω → ι → ℝ) P l j = 0 := by
  simp [gaussianResidualCoeff_def, covariance]

/-- When coordinate `j` has variance `1`, the self-projection coefficient
`gaussianResidualCoeff X P j j` equals `1`. -/
theorem gaussianResidualCoeff_self_eq_one {X : Ω → ι → ℝ} {P : Measure Ω} {j : ι}
    (hXj : AEMeasurable (fun ω ↦ X ω j) P) (hvar : Var[fun ω ↦ X ω j; P] = 1) :
    gaussianResidualCoeff X P j j = 1 := by
  rw [gaussianResidualCoeff_def, covariance_self hXj, hvar]

/-- For unit-variance square-integrable coordinates `l` and `j`, the residual coefficient satisfies
`gaussianResidualCoeff X P l j ≤ 1`, obtained from
`0 ≤ Var[fun ω ↦ X ω j - X ω l; P] = 2 * (1 - cov[X · l, X · j; P])`. -/
theorem gaussianResidualCoeff_le_one {X : Ω → ι → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {l j : ι} (hXl : MemLp (fun ω ↦ X ω l) 2 P) (hXj : MemLp (fun ω ↦ X ω j) 2 P)
    (hvarl : Var[fun ω ↦ X ω l; P] = 1) (hvarj : Var[fun ω ↦ X ω j; P] = 1) :
    gaussianResidualCoeff X P l j ≤ 1 := by
  have hnonneg : 0 ≤ Var[fun ω ↦ X ω j - X ω l; P] := variance_nonneg _ _
  have hvar_sub : Var[fun ω ↦ X ω j - X ω l; P] =
      Var[fun ω ↦ X ω j; P] - 2 * cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P] +
        Var[fun ω ↦ X ω l; P] :=
    variance_fun_sub hXj hXl
  rw [hvarj, hvarl, covariance_comm (fun ω ↦ X ω j) (fun ω ↦ X ω l)] at hvar_sub
  rw [gaussianResidualCoeff_def]
  linarith

/-- The Gaussian residual vector obtained by projecting `X` onto coordinate `j`:
`gaussianResidual X P j ω l = X ω l - gaussianResidualCoeff X P l j * X ω j`. -/
def gaussianResidual (X : Ω → ι → ℝ) (P : Measure Ω) (j : ι) (ω : Ω) (l : ι) : ℝ :=
  X ω l - gaussianResidualCoeff X P l j * X ω j

/-- Defining formula for `ProbabilityTheory.gaussianResidual`. -/
theorem gaussianResidual_def (X : Ω → ι → ℝ) (P : Measure Ω) (j : ι) (ω : Ω) (l : ι) :
    gaussianResidual X P j ω l = X ω l - gaussianResidualCoeff X P l j * X ω j := by
  dsimp only [gaussianResidual]

/-- The Gaussian residual of the zero random family is zero. -/
@[simp]
theorem gaussianResidual_zero (P : Measure Ω) (j : ι) :
    gaussianResidual (0 : Ω → ι → ℝ) P j = 0 := by
  ext ω l
  simp [gaussianResidual_def]

/-- Under the zero measure, the Gaussian residual equals `X`. -/
@[simp]
theorem gaussianResidual_zero_measure (X : Ω → ι → ℝ) (j : ι) :
    gaussianResidual X (0 : Measure Ω) j = X := by
  ext ω l
  simp [gaussianResidual_def]

/-- Measurability of `ProbabilityTheory.gaussianResidual`. -/
@[fun_prop]
theorem measurable_gaussianResidual (P : Measure Ω) (j : ι) {X : Ω → ι → ℝ} (hX : Measurable X) :
    Measurable (gaussianResidual X P j) := by
  refine Measurable.of_eval fun l ↦ ?_
  exact ((measurable_pi_apply l).comp hX).sub
    (measurable_const.mul ((measurable_pi_apply j).comp hX))

/-- Decomposition of coordinate `l` of `X` into its projection onto coordinate `j` and the
orthogonal residual `gaussianResidual X P j`. -/
theorem eval_eq_mul_gaussianResidualCoeff_add_gaussianResidual
    (X : Ω → ι → ℝ) (P : Measure Ω) (j : ι) (ω : Ω) (l : ι) :
    X ω l = X ω j * gaussianResidualCoeff X P l j + gaussianResidual X P j ω l := by
  rw [gaussianResidual_def]
  ring

private lemma aemeasurable_gaussianResidual_of_hasGaussianLaw [Finite ι]
    {X : Ω → ι → ℝ} {P : Measure Ω} (hX : HasGaussianLaw X P) (j : ι) :
    AEMeasurable (gaussianResidual X P j) P := by
  refine aemeasurable_pi_iff.mpr fun l ↦ ?_
  have hXl : AEMeasurable (fun ω ↦ X ω l) P :=
    (HasGaussianLaw.eval (X := fun i ω ↦ X ω i) hX l).aemeasurable
  have hXj : AEMeasurable (fun ω ↦ X ω j) P :=
    (HasGaussianLaw.eval (X := fun i ω ↦ X ω i) hX j).aemeasurable
  exact hXl.sub (aemeasurable_const.mul hXj)

/-- For a jointly Gaussian family `X` with unit marginal variances, coordinate `X · j` and the
residual vector `gaussianResidual X P j` are independent. -/
theorem indepFun_eval_gaussianResidual [Finite ι] {X : Ω → ι → ℝ} {P : Measure Ω}
    (hX : HasGaussianLaw X P) (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1) (j : ι) :
    IndepFun (fun ω ↦ X ω j) (gaussianResidual X P j) P := by
  let _ := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  let proj : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  let L : (ι → ℝ) →L[ℝ] (Unit → ℝ) × (ι → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun _ : Unit ↦ proj j)
      (ContinuousLinearMap.pi fun l : ι ↦ proj l - gaussianResidualCoeff X P l j • proj j)
  have hLX : (L ∘ X) = fun ω ↦ (fun _ : Unit ↦ X ω j, gaussianResidual X P j ω) := by
    ext ω <;> simp [L, proj, gaussianResidual_def]
  have hjoint : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ X ω j, gaussianResidual X P j ω)) P := by
    rw [← hLX]
    exact hX.map L
  have hcov : ∀ (_ : Unit) (l : ι),
      cov[fun ω ↦ X ω j, fun ω ↦ gaussianResidual X P j ω l; P] = 0 := by
    intro _ l
    have hXj : MemLp (fun ω ↦ X ω j) 2 P :=
      (HasGaussianLaw.eval (X := fun i ω ↦ X ω i) hX j).memLp_two
    have hXl : MemLp (fun ω ↦ X ω l) 2 P :=
      (HasGaussianLaw.eval (X := fun i ω ↦ X ω i) hX l).memLp_two
    have hsub : cov[fun ω ↦ X ω j, fun ω ↦ gaussianResidual X P j ω l; P] =
        cov[fun ω ↦ X ω j, fun ω ↦ X ω l; P] -
          cov[fun ω ↦ X ω j, fun ω ↦ gaussianResidualCoeff X P l j * X ω j; P] :=
      covariance_fun_sub_right hXj hXl (hXj.const_mul _)
    rw [hsub, covariance_const_mul_right, covariance_self hXj.aemeasurable, hvar j,
      covariance_comm (fun ω ↦ X ω j) (fun ω ↦ X ω l), ← gaussianResidualCoeff_def]
    ring
  have hind : IndepFun (fun ω (_ : Unit) ↦ X ω j) (gaussianResidual X P j) P :=
    hjoint.indepFun_of_covariance_eval hcov
  exact hind.comp (measurable_pi_apply ()) measurable_id

end ResidualProjection

/-! ### 2. Monotone Slice Weights and Density Function -/

section SliceWeight

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The monotone slice inclusion weight `g_j(y)`: the conditional expectation of
`tieInclusionWeight k (y Σ_{· j} + V_j) j` over the Gaussian residual `V_j`. -/
def gaussianOrderStatSliceWeight (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (j : ι)
    (y : ℝ) : ℝ :=
  ∫ v : ι → ℝ, tieInclusionWeight k (fun l ↦ y * gaussianResidualCoeff X P l j + v l) j
    ∂(P.map (gaussianResidual X P j))

/-- Defining formula for `ProbabilityTheory.gaussianOrderStatSliceWeight`. -/
theorem gaussianOrderStatSliceWeight_def (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (j : ι)
    (y : ℝ) :
    gaussianOrderStatSliceWeight P X k j y =
      ∫ v : ι → ℝ, tieInclusionWeight k (fun l ↦ y * gaussianResidualCoeff X P l j + v l) j
        ∂(P.map (gaussianResidual X P j)) := by
  dsimp only [gaussianOrderStatSliceWeight]

/-- The slice inclusion weight vanishes under the zero measure. -/
@[simp]
theorem gaussianOrderStatSliceWeight_zero_measure (X : Ω → ι → ℝ) (k : ℕ) (j : ι) (y : ℝ) :
    gaussianOrderStatSliceWeight (0 : Measure Ω) X k j y = 0 := by
  simp [gaussianOrderStatSliceWeight_def]

/-- Nonnegativity of `ProbabilityTheory.gaussianOrderStatSliceWeight`. -/
theorem gaussianOrderStatSliceWeight_nonneg (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (j : ι)
    (y : ℝ) :
    0 ≤ gaussianOrderStatSliceWeight P X k j y :=
  integral_nonneg fun _ ↦ tieInclusionWeight_nonneg k _ j

private lemma integrable_tieInclusionWeight_slice (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ι → ℝ) (k : ℕ) (j : ι) (y : ℝ) :
    Integrable
      (fun v : ι → ℝ ↦ tieInclusionWeight k (fun l ↦ y * gaussianResidualCoeff X P l j + v l) j)
      (P.map (gaussianResidual X P j)) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun v ↦ ?_)
  · exact ((measurable_tieInclusionWeight k j).comp
      (Measurable.of_eval fun l ↦ measurable_const.add (measurable_pi_apply l)))
      |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (tieInclusionWeight_nonneg _ _ _)]
    exact tieInclusionWeight_le_one _ _ _

/-- Upper bound `gaussianOrderStatSliceWeight P X k j y ≤ 1` for a probability measure `P`. -/
theorem gaussianOrderStatSliceWeight_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ι → ℝ) (k : ℕ) (j : ι) (y : ℝ) :
    gaussianOrderStatSliceWeight P X k j y ≤ 1 := by
  calc gaussianOrderStatSliceWeight P X k j y
      ≤ ∫ _v : ι → ℝ, (1 : ℝ) ∂(P.map (gaussianResidual X P j)) :=
        integral_mono (integrable_tieInclusionWeight_slice P X k j y) (integrable_const 1)
          fun _ ↦ tieInclusionWeight_le_one _ _ _
    _ = 1 := by simp

/-- For square-integrable `X` with unit marginal variances, `gaussianOrderStatSliceWeight P X k j`
is monotone nondecreasing on `ℝ`. -/
theorem monotone_gaussianOrderStatSliceWeight {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℝ} {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    (hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1) (j : ι) :
    Monotone (gaussianOrderStatSliceWeight P X k j) := by
  intro y₁ y₂ hy
  refine integral_mono (integrable_tieInclusionWeight_slice P X k j y₁)
    (integrable_tieInclusionWeight_slice P X k j y₂) fun v ↦ ?_
  refine monotone_tieInclusionWeight_slice hk hkp j fun l ↦ ?_
  have hself : gaussianResidualCoeff X P j j = 1 :=
    gaussianResidualCoeff_self_eq_one (hL2 j).aemeasurable (hvar j)
  have hle : gaussianResidualCoeff X P l j ≤ 1 :=
    gaussianResidualCoeff_le_one (hL2 l) (hL2 j) (hvar l) (hvar j)
  have hdiff : 0 ≤ 1 - gaussianResidualCoeff X P l j := sub_nonneg.mpr hle
  simp only [hself, mul_one]
  nlinarith

/-- Measurability of `ProbabilityTheory.gaussianOrderStatSliceWeight`. -/
@[fun_prop]
theorem measurable_gaussianOrderStatSliceWeight (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ι → ℝ) (k : ℕ) (j : ι) :
    Measurable (gaussianOrderStatSliceWeight P X k j) := by
  have hf : Measurable (fun p : ℝ × (ι → ℝ) ↦
      tieInclusionWeight k (fun l ↦ p.1 * gaussianResidualCoeff X P l j + p.2 l) j) :=
    (measurable_tieInclusionWeight k j).comp
      (Measurable.of_eval fun l ↦
        (measurable_fst.mul measurable_const).add ((measurable_pi_apply l).comp measurable_snd))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Disintegration formula for `B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j` via
independence of `X · j` and `gaussianResidual X P j`. -/
theorem integral_indicator_mul_tieInclusionWeight_eq {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P) (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1)
    (k : ℕ) (j : ι) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ ω, B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P =
      ∫ y in B,
        gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y ∂volume := by
  have := hX.isProbabilityMeasure
  let F : ℝ × (ι → ℝ) → ℝ := fun p ↦
    B.indicator 1 p.1 * tieInclusionWeight k (fun l ↦ p.1 * gaussianResidualCoeff X P l j + p.2 l) j
  have hF_meas : Measurable F :=
    ((measurable_one.indicator hB).comp measurable_fst).mul
      ((measurable_tieInclusionWeight k j).comp (Measurable.of_eval fun l ↦
        (measurable_fst.mul measurable_const).add ((measurable_pi_apply l).comp measurable_snd)))
  have hXj_eval : HasGaussianLaw (fun ω ↦ X ω j) P :=
    HasGaussianLaw.eval (X := fun i ω ↦ X ω i) hX j
  have hXj_aem : AEMeasurable (fun ω ↦ X ω j) P := hXj_eval.aemeasurable
  have hV_aem : AEMeasurable (gaussianResidual X P j) P :=
    aemeasurable_gaussianResidual_of_hasGaussianLaw hX j
  have hind : IndepFun (fun ω ↦ X ω j) (gaussianResidual X P j) P :=
    indepFun_eval_gaussianResidual hX hvar j
  have hmap_prod : P.map (fun ω ↦ (X ω j, gaussianResidual X P j ω)) =
      (P.map (fun ω ↦ X ω j)).prod (P.map (gaussianResidual X P j)) :=
    hind.map_prod_eq_prod_map_map hXj_aem hV_aem
  have hmap_gauss : P.map (fun ω ↦ X ω j) = gaussianReal (∫ ω, X ω j ∂P) 1 := by
    rw [hXj_eval.map_eq_gaussianReal, hvar j, Real.toNNReal_one]
  have hF_int : Integrable F
      ((gaussianReal (∫ ω, X ω j ∂P) 1).prod (P.map (gaussianResidual X P j))) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 : 0 ≤ B.indicator (1 : ℝ → ℝ) p.1 := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : B.indicator (1 : ℝ → ℝ) p.1 ≤ 1 := by by_cases h : p.1 ∈ B <;> simp [h]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (tieInclusionWeight_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_left (tieInclusionWeight_le_one _ _ _) h1).trans (by linarith)
  have hcomp : (fun ω ↦ B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) =
      fun ω ↦ F (X ω j, gaussianResidual X P j ω) := by
    ext ω
    dsimp only [F]
    congr 2
    ext l
    exact eval_eq_mul_gaussianResidualCoeff_add_gaussianResidual X P j ω l
  rw [hcomp, ← integral_map (hXj_aem.prodMk hV_aem) hF_meas.aestronglyMeasurable,
    hmap_prod, hmap_gauss, integral_prod F hF_int]
  have hinner : (fun y : ℝ ↦ ∫ v : ι → ℝ, F (y, v) ∂(P.map (gaussianResidual X P j))) =
      fun y : ℝ ↦ B.indicator 1 y * gaussianOrderStatSliceWeight P X k j y := by
    ext y
    dsimp only [F, gaussianOrderStatSliceWeight]
    exact integral_const_mul _ _
  rw [hinner, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_indicator hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ B <;> simp [hy]

private lemma measurableSet_mem_randomArgmaxSet (k : ℕ) (t : OrderStatTieSpace ι k) (j : ι) :
    MeasurableSet {x : ι → ℝ | j ∈ randomArgmaxSet k x t} := by
  classical
  let f : Finset (Finset ι) → Finset ι := fun M ↦
    let S : Finset {B : Finset ι // #B = k} := Finset.univ.filter fun B ↦ B.val ∈ M
    if hS : S.Nonempty then (permArgmin S hS t.subsetPerm).val else ∅
  have hrand : ∀ x : ι → ℝ, randomArgmaxSet k x t = f (kSubsetArgmax k x) := fun x ↦ by
    rw [randomArgmaxSet_def]
  have heq : {x : ι → ℝ | j ∈ randomArgmaxSet k x t} =
      ⋃ M ∈ ((Finset.univ.powersetCard k).powerset.filter fun M ↦ j ∈ f M),
        {x : ι → ℝ | kSubsetArgmax k x = M} := by
    ext x
    have hmem : kSubsetArgmax k x ∈ (Finset.univ.powersetCard k).powerset :=
      Finset.mem_powerset.mpr fun B hB ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, (mem_kSubsetArgmax.mp hB).1⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨kSubsetArgmax k x, ⟨hmem, (hrand x) ▸ hj⟩, rfl⟩,
      fun ⟨_, ⟨_, hM⟩, hkx⟩ ↦ (hrand x).symm ▸ (hkx ▸ hM)⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun M _ ↦
    measurableSet_kSubsetArgmax_eq k M

/-- Exact probability formula for the joint event `j ∈ randomArgmaxSet k (X p.1) p.2 ∧ X p.1 j ∈ B`
under `P.prod (tieMeasure ι k)`. -/
theorem measureReal_mem_randomArgmaxSet_and_eval_mem_eq {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P) (hXm : Measurable X)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1) (j : ι) {B : Set ℝ} (hB : MeasurableSet B) :
    (P.prod (tieMeasure ι k)).real {p | j ∈ randomArgmaxSet k (X p.1) p.2 ∧ X p.1 j ∈ B} =
      ∫ y in B,
        gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y ∂volume := by
  have := hX.isProbabilityMeasure
  let S : Set (Ω × OrderStatTieSpace ι k) :=
    {p | j ∈ randomArgmaxSet k (X p.1) p.2 ∧ X p.1 j ∈ B}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ t : OrderStatTieSpace ι k,
        (({ω | j ∈ randomArgmaxSet k (X ω) t} ∩ {ω | X ω j ∈ B}) ×ˢ {t}) := by
      ext ⟨ω, t⟩
      simp [S]
    rw [heq]
    refine MeasurableSet.iUnion fun t ↦ MeasurableSet.prod ?_ (measurableSet_singleton t)
    exact (hXm (measurableSet_mem_randomArgmaxSet k t j)).inter
      (((measurable_pi_apply j).comp hXm) hB)
  have hfiber : ∀ ω : Ω, tieMeasure ι k (Prod.mk ω ⁻¹' S) =
      ENNReal.ofReal (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) := by
    intro ω
    by_cases hω : X ω j ∈ B
    · have hpre : Prod.mk ω ⁻¹' S = {t | j ∈ randomArgmaxSet k (X ω) t} := by
        ext t
        simp [S, hω]
      rw [hpre, ← ofReal_measureReal (measure_ne_top _ _),
        tieMeasure_mem_randomArgmaxSet_eq hkp (X ω) j]
      simp [hω]
    · have hpre : Prod.mk ω ⁻¹' S = ∅ := by
        ext t
        simp [S, hω]
      simp [hpre, hω]
  have hf_meas : Measurable fun ω ↦ B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j :=
    ((measurable_one.indicator hB).comp ((measurable_pi_apply j).comp hXm)).mul
      ((measurable_tieInclusionWeight k j).comp hXm)
  have hf_int : Integrable (fun ω ↦ B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ B.indicator (1 : ℝ → ℝ) (X ω j) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : B.indicator (1 : ℝ → ℝ) (X ω j) ≤ 1 := by by_cases h : X ω j ∈ B <;> simp [h]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (tieInclusionWeight_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_left (tieInclusionWeight_le_one _ _ _) h1).trans (by linarith)
  have hprod : (P.prod (tieMeasure ι k)) S =
      ENNReal.ofReal (∫ ω, B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P) := by
    rw [Measure.prod_apply hS_meas]
    simp_rw [hfiber]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall fun ω ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (tieInclusionWeight_nonneg _ _ _))]
  have hreal := congrArg ENNReal.toReal hprod
  have hint_nn :
      0 ≤ ∫ ω, B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P :=
    integral_nonneg fun ω ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (tieInclusionWeight_nonneg _ _ _)
  rw [← measureReal_def, ENNReal.toReal_ofReal hint_nn] at hreal
  exact hreal.trans (integral_indicator_mul_tieInclusionWeight_eq hX hvar k j hB)

/-- The averaged slice inclusion weight
`\tilde G_k(y) = (k : ℝ)⁻¹ * ∑ j, gaussianOrderStatSliceWeight P X k j y`. -/
def kTildeMaxWeightSum (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : ι, gaussianOrderStatSliceWeight P X k j y

/-- Defining formula for `ProbabilityTheory.kTildeMaxWeightSum`. -/
theorem kTildeMaxWeightSum_def (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    kTildeMaxWeightSum P X k y = (k : ℝ)⁻¹ * ∑ j : ι, gaussianOrderStatSliceWeight P X k j y := by
  dsimp only [kTildeMaxWeightSum]

/-- `kTildeMaxWeightSum` vanishes when `k = 0`. -/
@[simp]
theorem kTildeMaxWeightSum_zero (P : Measure Ω) (X : Ω → ι → ℝ) (y : ℝ) :
    kTildeMaxWeightSum P X 0 y = 0 := by
  simp [kTildeMaxWeightSum_def]

/-- `kTildeMaxWeightSum` vanishes under the zero measure. -/
@[simp]
theorem kTildeMaxWeightSum_zero_measure (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    kTildeMaxWeightSum (0 : Measure Ω) X k y = 0 := by
  simp [kTildeMaxWeightSum_def]

/-- For square-integrable `X` with unit marginal variances, `kTildeMaxWeightSum P X k` is monotone
nondecreasing on `ℝ`. -/
theorem monotone_kTildeMaxWeightSum {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1) :
    Monotone (kTildeMaxWeightSum P X k) := by
  intro y₁ y₂ hy
  simp only [kTildeMaxWeightSum_def]
  gcongr with j _
  exact monotone_gaussianOrderStatSliceWeight hk hkp hL2 hvar j hy

/-- Nonnegativity of `ProbabilityTheory.kTildeMaxWeightSum`. -/
theorem kTildeMaxWeightSum_nonneg (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    0 ≤ kTildeMaxWeightSum P X k y := by
  rw [kTildeMaxWeightSum_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ gaussianOrderStatSliceWeight_nonneg P X k j y)

/-- The Lebesgue density `\tilde f_k(y)` of the tie-broken order statistic
`kTildeMax k (X p.1) p.2`. -/
def kTildeMaxDensity (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ)⁻¹ *
    ∑ j : ι, gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y

/-- Defining formula for `ProbabilityTheory.kTildeMaxDensity`. -/
theorem kTildeMaxDensity_def (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    kTildeMaxDensity P X k y =
      (k : ℝ)⁻¹ *
        ∑ j : ι, gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y := by
  dsimp only [kTildeMaxDensity]

/-- `kTildeMaxDensity` vanishes when `k = 0`. -/
@[simp]
theorem kTildeMaxDensity_zero (P : Measure Ω) (X : Ω → ι → ℝ) (y : ℝ) :
    kTildeMaxDensity P X 0 y = 0 := by
  simp [kTildeMaxDensity_def]

/-- `kTildeMaxDensity` vanishes under the zero measure. -/
@[simp]
theorem kTildeMaxDensity_zero_measure (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    kTildeMaxDensity (0 : Measure Ω) X k y = 0 := by
  simp [kTildeMaxDensity_def]

/-- Nonnegativity of `ProbabilityTheory.kTildeMaxDensity`. -/
theorem kTildeMaxDensity_nonneg (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (y : ℝ) :
    0 ≤ kTildeMaxDensity P X k y := by
  rw [kTildeMaxDensity_def]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun j _ ↦
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianOrderStatSliceWeight_nonneg P X k j y)

/-- Measurability of `ProbabilityTheory.kTildeMaxDensity`. -/
@[fun_prop]
theorem measurable_kTildeMaxDensity (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ι → ℝ) (k : ℕ) :
    Measurable (kTildeMaxDensity P X k) := by
  have heq : kTildeMaxDensity P X k =
      fun y ↦ (k : ℝ)⁻¹ *
        ∑ j : ι, gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y :=
    funext (kTildeMaxDensity_def P X k)
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  exact (measurable_gaussianPDFReal _ _).mul (measurable_gaussianOrderStatSliceWeight P X k j)

/-- Centered factorization: when `X` has mean zero, `kTildeMaxDensity P X k y` factors as
`gaussianPDFReal 0 1 y * kTildeMaxWeightSum P X k y`. -/
theorem kTildeMaxDensity_eq_gaussianPDFReal_mul_kTildeMaxWeightSum
    (P : Measure Ω) (X : Ω → ι → ℝ) (k : ℕ) (hmean : ∀ j : ι, ∫ ω, X ω j ∂P = 0) (y : ℝ) :
    kTildeMaxDensity P X k y = gaussianPDFReal 0 1 y * kTildeMaxWeightSum P X k y := by
  simp_rw [kTildeMaxDensity_def, kTildeMaxWeightSum_def, hmean, ← Finset.mul_sum]
  ring

end SliceWeight

/-! ### 3. Density Factorization and Absolute Continuity -/

section DensityFactorization

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Probability of `{p | kTildeMax k (X p.1) p.2 ∈ B}` equals the Lebesgue set integral of
`kTildeMaxDensity P X k` over `B`. -/
theorem measureReal_kTildeMax_mem_eq_setIntegral [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} =
      ∫ y in B, kTildeMaxDensity P X k y ∂volume := by
  have := hX.isProbabilityMeasure
  rw [measureReal_kTildeMax_mem_eq_sum P hk hkp hXm hB]
  have hint_term : ∀ j : ι, IntegrableOn
      (fun y ↦ gaussianPDFReal (∫ ω, X ω j ∂P) 1 y * gaussianOrderStatSliceWeight P X k j y)
      B volume := by
    intro j
    refine Integrable.integrableOn ?_
    refine (integrable_gaussianPDFReal (∫ ω, X ω j ∂P) 1).mono' ?_
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((measurable_gaussianPDFReal _ _).mul
        (measurable_gaussianOrderStatSliceWeight P X k j)).aestronglyMeasurable
    · have hnn : 0 ≤ gaussianPDFReal (∫ ω, X ω j ∂P) 1 y *
          gaussianOrderStatSliceWeight P X k j y :=
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianOrderStatSliceWeight_nonneg P X k j y)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
        (gaussianOrderStatSliceWeight_le_one P X k j y)
  simp_rw [fun j ↦ integral_indicator_mul_tieInclusionWeight_eq hX hvar k j hB]
  rw [← integral_finsetSum _ (fun j _ ↦ hint_term j), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [kTildeMaxDensity_def]

/-- Integrability of `kTildeMaxDensity P X k` with respect to Lebesgue measure. -/
theorem integrable_kTildeMaxDensity (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ι → ℝ) (k : ℕ) :
    Integrable (kTildeMaxDensity P X k) volume := by
  have hbound : Integrable (fun y : ℝ ↦ (k : ℝ)⁻¹ *
      ∑ j : ι, gaussianPDFReal (∫ ω, X ω j ∂P) 1 y *
        (P.map (gaussianResidual X P j)).real Set.univ) volume := by
    refine Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ ?_) _
    exact (integrable_gaussianPDFReal _ _).mul_const _
  refine hbound.mono' (measurable_kTildeMaxDensity P X k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (kTildeMaxDensity_nonneg P X k y), kTildeMaxDensity_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have hw_le : gaussianOrderStatSliceWeight P X k j y ≤
      (P.map (gaussianResidual X P j)).real Set.univ := by
    calc gaussianOrderStatSliceWeight P X k j y
        ≤ ∫ _v : ι → ℝ, (1 : ℝ) ∂(P.map (gaussianResidual X P j)) :=
          integral_mono (integrable_tieInclusionWeight_slice P X k j y) (integrable_const 1)
            fun _ ↦ tieInclusionWeight_le_one _ _ _
      _ = (P.map (gaussianResidual X P j)).real Set.univ := by simp
  exact mul_le_mul_of_nonneg_left hw_le (gaussianPDFReal_nonneg _ _ _)

/-- The pushforward law of `kTildeMax k (X p.1) p.2` under `P.prod (tieMeasure ι k)` equals
`volume.withDensity (fun y ↦ ENNReal.ofReal (kTildeMaxDensity P X k y))`. -/
theorem map_kTildeMax_eq_withDensity [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) :
    (P.prod (tieMeasure ι k)).map (fun p ↦ kTildeMax k (X p.1) p.2) =
      volume.withDensity fun y ↦ ENNReal.ofReal (kTildeMaxDensity P X k y) := by
  have := hX.isProbabilityMeasure
  have hf_meas : Measurable (fun p : Ω × OrderStatTieSpace ι k ↦ kTildeMax k (X p.1) p.2) :=
    (measurable_kTildeMax k).comp ((hXm.comp measurable_fst).prodMk measurable_snd)
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hf_meas hB]
  change (P.prod (tieMeasure ι k)) {p | kTildeMax k (X p.1) p.2 ∈ B} =
    (volume.withDensity fun y ↦ ENNReal.ofReal (kTildeMaxDensity P X k y)) B
  rw [← ofReal_measureReal (measure_ne_top _ _),
    measureReal_kTildeMax_mem_eq_setIntegral hk hkp hX hXm hvar hB, withDensity_apply _ hB,
    ofReal_integral_eq_lintegral_ofReal (integrable_kTildeMaxDensity P X k).integrableOn
      (Filter.Eventually.of_forall fun y ↦ kTildeMaxDensity_nonneg P X k y)]

/-- `kTildeMax k (X p.1) p.2` has a probability density function with respect to Lebesgue
measure under `P.prod (tieMeasure ι k)`. -/
theorem hasPDF_kTildeMax [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) :
    HasPDF (fun p ↦ kTildeMax k (X p.1) p.2) (P.prod (tieMeasure ι k)) volume := by
  have hf_meas : Measurable (fun p : Ω × OrderStatTieSpace ι k ↦ kTildeMax k (X p.1) p.2) :=
    (measurable_kTildeMax k).comp ((hXm.comp measurable_fst).prodMk measurable_snd)
  have := hX.isProbabilityMeasure
  exact HasLaw.hasPDF ⟨hf_meas.aemeasurable, map_kTildeMax_eq_withDensity hk hkp hX hXm hvar⟩
    (measurable_kTildeMaxDensity P X k).ennreal_ofReal.aemeasurable

/-- The Radon–Nikodym density of `kTildeMax k (X p.1) p.2` agrees a.e. with
`ENNReal.ofReal ∘ kTildeMaxDensity P X k`. -/
theorem pdf_kTildeMax_ae_eq [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) :
    pdf (fun p ↦ kTildeMax k (X p.1) p.2) (P.prod (tieMeasure ι k)) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (kTildeMaxDensity P X k y) := by
  have hf_meas : Measurable (fun p : Ω × OrderStatTieSpace ι k ↦ kTildeMax k (X p.1) p.2) :=
    (measurable_kTildeMax k).comp ((hXm.comp measurable_fst).prodMk measurable_snd)
  have := hX.isProbabilityMeasure
  exact HasLaw.pdf_eq ⟨hf_meas.aemeasurable, map_kTildeMax_eq_withDensity hk hkp hX hXm hvar⟩
    (measurable_kTildeMaxDensity P X k).ennreal_ofReal.aemeasurable

/-- The law of `kTildeMax k (X p.1) p.2` is absolutely continuous with respect to Lebesgue
measure. -/
theorem absolutelyContinuous_map_kTildeMax_volume [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) :
    (P.prod (tieMeasure ι k)).map (fun p ↦ kTildeMax k (X p.1) p.2) ≪ volume := by
  have := hasPDF_kTildeMax hk hkp hX hXm hvar
  exact HasPDF.absolutelyContinuous

/-- The law of the `k`-th order statistic `Statistics.descOrderStat (X ω) k` is absolutely
continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_descOrderStat_volume [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) :
    P.map (fun ω ↦ Statistics.descOrderStat (X ω) k) ≪ volume := by
  have := hX.isProbabilityMeasure
  have hk_meas : Measurable fun ω ↦ Statistics.descOrderStat (X ω) k :=
    (Statistics.measurable_descOrderStat k).comp hXm
  have hkt_meas : Measurable fun p : Ω × OrderStatTieSpace ι k ↦ kTildeMax k (X p.1) p.2 :=
    (measurable_kTildeMax k).comp ((hXm.comp measurable_fst).prodMk measurable_snd)
  refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_
  rw [Measure.map_apply hk_meas hB, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hle : P.real {ω | Statistics.descOrderStat (X ω) k ∈ B} ≤
      (k : ℝ) * (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} :=
    measureReal_descOrderStat_mem_le_mul_kTildeMax P hk hkp hXm hB
  have hzero_tilde : (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} = 0 := by
    have hpre : {p : Ω × OrderStatTieSpace ι k | kTildeMax k (X p.1) p.2 ∈ B} =
        (fun p ↦ kTildeMax k (X p.1) p.2) ⁻¹' B := rfl
    rw [hpre, ← map_measureReal_apply hkt_meas hB, measureReal_def,
      absolutelyContinuous_map_kTildeMax_volume hk hkp hX hXm hvar hvol, ENNReal.toReal_zero]
  rw [hzero_tilde, mul_zero] at hle
  exact le_antisymm hle measureReal_nonneg

/-- For every `y : ℝ`, `Statistics.descOrderStat (X ω) k` takes value `y` with probability `0`
(atomlessness). -/
theorem measureReal_descOrderStat_eq_zero [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hXm : Measurable X) (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) :
    P.real {ω | Statistics.descOrderStat (X ω) k = y} = 0 := by
  have hk_meas : Measurable fun ω ↦ Statistics.descOrderStat (X ω) k :=
    (Statistics.measurable_descOrderStat k).comp hXm
  have hpre : {ω | Statistics.descOrderStat (X ω) k = y} =
      (fun ω ↦ Statistics.descOrderStat (X ω) k) ⁻¹' {y} := rfl
  rw [hpre, ← map_measureReal_apply hk_meas (measurableSet_singleton y), measureReal_def,
    absolutelyContinuous_map_descOrderStat_volume hk hkp hX hXm hvar (measure_singleton y),
    ENNReal.toReal_zero]

end DensityFactorization

end ProbabilityTheory
