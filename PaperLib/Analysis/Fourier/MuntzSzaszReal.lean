module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Real-Exponent Müntz–Szász Systems and Sufficiency of the Divergence Condition

This module defines the real-exponent power systems $\{x \mapsto x^\omega : \omega \in \Omega\}$ on
compact positive intervals $[A, B]$ ($0 < A \le B$) in $C([A, B], \mathbb{C})$ and
$L^p([A, B], \mathbb{C})$ ($1 \le p < \infty$), and proves the sufficiency direction of the
real-exponent Müntz–Szász completeness theorem: whenever $\Omega \subseteq \mathbb{R}$ is countable
and
\[
  \sum_{\omega \in \Omega \setminus \{0\}} |\omega|^{-1} = \infty,
\]
the complex linear span of $\{x^\omega : \omega \in \Omega\}$ is dense in both $C([A, B],
\mathbb{C})$ and $L^p([A, B], \mathbb{C})$ ($1 \le p < \infty$).

## Main declarations

* `MuntzSzasz.rpowContinuousMap`, `MuntzSzasz.rpowContinuousMap_def`,
  `MuntzSzasz.rpowContinuousMap_apply`, `MuntzSzasz.rpowLp`, `MuntzSzasz.rpowLp_def`,
  `MuntzSzasz.rpowLp_coeFn_ae_eq`, `MuntzSzasz.extendIccZero`, `MuntzSzasz.extendIccZero_def`,
  `MuntzSzasz.extendIccZero_of_mem`, `MuntzSzasz.extendIccZero_of_notMem`,
  `MuntzSzasz.memLp_extendIccZero`, `MuntzSzasz.toLpIcc`, `MuntzSzasz.denseRange_toLpIcc`:
  real-power systems $x \mapsto x^\omega$, zero extensions, and $L^p$ embeddings on $[A, B]$.
* `MuntzSzasz.dense_span_rpow_Icc_of_not_summable`,
  `MuntzSzasz.dense_span_rpow_Icc_lp_of_not_summable`: density in $C([A, B], \mathbb{C})$ and
  $L^p([A, B], \mathbb{C})$ ($1 \le p < \infty$) when $\sum |\omega|^{-1} = \infty$.
* `MuntzSzasz.not_dense_span_continuous_of_exists_orthogonal`,
  `MuntzSzasz.not_dense_span_lp_of_exists_orthogonal`, `MuntzSzasz.paleyWiener_support_le`,
  `MuntzSzasz.differentiable_int_exp_mul_Icc`: non-density criteria, Paley--Wiener strip support
  localization, and holomorphy of compactly supported exponential transforms.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal FourierTransform MeasureTheory

namespace MuntzSzasz

section Definitions

/-- The continuous function `x ↦ (x.1 : ℂ) ^ (ω : ℂ)` on `Set.Icc A B` (defined via `Real.rpow`
when `0 < A` and `0` otherwise). -/
@[expose]
noncomputable def rpowContinuousMap (A B : ℝ) (ω : ℝ) : C(Set.Icc A B, ℂ) :=
  if hA : 0 < A then
    ⟨fun x : Set.Icc A B ↦ ((Real.rpow x.val ω : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (Continuous.rpow continuous_subtypeVal continuous_const
        (fun x ↦ Or.inl (lt_of_lt_of_le hA x.property.1).ne'))⟩
  else 0

/-- Definitional equation for `MuntzSzasz.rpowContinuousMap`. -/
theorem rpowContinuousMap_def (A B : ℝ) (ω : ℝ) :
    rpowContinuousMap A B ω =
      if hA : 0 < A then
        ⟨fun x : Set.Icc A B ↦ ((Real.rpow x.val ω : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (Continuous.rpow continuous_subtypeVal continuous_const
            (fun x ↦ Or.inl (lt_of_lt_of_le hA x.property.1).ne'))⟩
      else 0 := rfl

/-- Evaluation of `MuntzSzasz.rpowContinuousMap A B ω` at `x ∈ Set.Icc A B` for `0 < A`. -/
@[simp, grind =]
theorem rpowContinuousMap_apply {A B : ℝ} (hA : 0 < A) (ω : ℝ) (x : Set.Icc A B) :
    rpowContinuousMap A B ω x = ((x.val : ℂ) ^ (ω : ℂ)) := by
  simp only [rpowContinuousMap, hA, ↓reduceDIte, ContinuousMap.coe_mk]
  exact Complex.ofReal_cpow (le_of_lt (lt_of_lt_of_le hA x.property.1)) ω

/-- Zero-extension of a continuous function on `Set.Icc A B` to `ℝ`. -/
@[expose]
noncomputable def extendIccZero {A B : ℝ} (f : C(Set.Icc A B, ℂ)) (x : ℝ) : ℂ :=
  if hx : x ∈ Set.Icc A B then f ⟨x, hx⟩ else 0

/-- Definitional equation for `MuntzSzasz.extendIccZero`. -/
theorem extendIccZero_def {A B : ℝ} (f : C(Set.Icc A B, ℂ)) (x : ℝ) :
    extendIccZero f x = if hx : x ∈ Set.Icc A B then f ⟨x, hx⟩ else 0 := rfl

/-- Evaluation of `MuntzSzasz.extendIccZero` inside `Set.Icc A B`. -/
@[simp, grind =]
theorem extendIccZero_of_mem {A B : ℝ} (f : C(Set.Icc A B, ℂ)) {x : ℝ} (hx : x ∈ Set.Icc A B) :
    extendIccZero f x = f ⟨x, hx⟩ := by simp [extendIccZero, hx]

/-- Evaluation of `MuntzSzasz.extendIccZero` outside `Set.Icc A B`. -/
@[simp, grind =]
theorem extendIccZero_of_notMem {A B : ℝ} (f : C(Set.Icc A B, ℂ)) {x : ℝ} (hx : x ∉ Set.Icc A B) :
    extendIccZero f x = 0 := by simp [extendIccZero, hx]

private lemma aestronglyMeasurable_extendIccZero {A B : ℝ} (f : C(Set.Icc A B, ℂ)) :
    AEStronglyMeasurable (extendIccZero f) (volume.restrict (Set.Icc A B)) :=
  (continuousOn_iff_continuous_domRestrict.mpr
    ((funext fun x ↦ by simp [extendIccZero, Set.domRestrict, x.property] :
      (Set.Icc A B).domRestrict (extendIccZero f) = f) ▸ f.continuous)).aestronglyMeasurable
    measurableSet_Icc

/-- Every continuous function on `Set.Icc A B` extended by zero lies in
`ℒ^p(volume.restrict (Set.Icc A B))`. -/
lemma memLp_extendIccZero {A B : ℝ} (p : ℝ≥0∞) (f : C(Set.Icc A B, ℂ)) :
    MemLp (extendIccZero f) p (volume.restrict (Set.Icc A B)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc A B)) := ⟨by simp [lt_top_iff_ne_top]⟩
  refine MemLp.of_bound (aestronglyMeasurable_extendIccZero f) ‖f‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [extendIccZero, hx, ↓reduceDIte]; exact f.norm_coe_le_norm ⟨x, hx⟩

/-- Bounded `ℂ`-linear embedding of `C(Set.Icc A B, ℂ)` into
`Lp ℂ p (volume.restrict (Set.Icc A B))` via zero extension. -/
@[expose]
noncomputable def toLpIcc (A B : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Set.Icc A B, ℂ) →L[ℂ] Lp ℂ p (volume.restrict (Set.Icc A B)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendIccZero p f).toLp (extendIccZero f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_extendIccZero p (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendIccZero p f).toLp (extendIccZero f))
            ((memLp_extendIccZero p g).toLp (extendIccZero g)),
          (memLp_extendIccZero p f).coeFn_toLp,
          (memLp_extendIccZero p g).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ Set.Icc A B <;> simp [extendIccZero_of_mem, extendIccZero_of_notMem, hx]
      map_smul' := fun c f ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_extendIccZero p (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendIccZero p f).toLp (extendIccZero f)),
          (memLp_extendIccZero p f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ Set.Icc A B <;> simp [extendIccZero_of_mem, extendIccZero_of_notMem, hx] }
    (↑(measureUnivNNReal (volume.restrict (Set.Icc A B))) ^ p.toReal⁻¹)
    (fun f ↦ by
      have : IsFiniteMeasure (volume.restrict (Set.Icc A B)) := ⟨by simp [lt_top_iff_ne_top]⟩
      refine Lp.norm_le_of_ae_bound (norm_nonneg f) ?_
      filter_upwards [(memLp_extendIccZero p f).coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with x h1 hx
      change ‖((memLp_extendIccZero p f).toLp (extendIccZero f) : ℝ → ℂ) x‖ ≤ ‖f‖
      rw [h1, extendIccZero_of_mem _ hx]; exact f.norm_coe_le_norm ⟨x, hx⟩)

/-- Density of the image of `MuntzSzasz.toLpIcc A B p` in
`Lp ℂ p (volume.restrict (Set.Icc A B))` for `1 ≤ p < ∞`. -/
theorem denseRange_toLpIcc (A B : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (toLpIcc A B p) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc A B)) := ⟨by simp [lt_top_iff_ne_top]⟩
  refine (BoundedContinuousFunction.toLp_denseRange (E := ℂ)
    (μ := volume.restrict (Set.Icc A B)) ℂ hp).mono ?_
  rintro _ ⟨g, rfl⟩
  let gIcc : C(Set.Icc A B, ℂ) :=
    ⟨fun x : Set.Icc A B ↦ g x.val, g.continuous.comp continuous_subtypeVal⟩
  refine ⟨gIcc, Lp.ext ?_⟩
  change ((memLp_extendIccZero p gIcc).toLp (extendIccZero gIcc) : ℝ → ℂ) =ᵐ[_] _
  filter_upwards [(memLp_extendIccZero p gIcc).coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp p (volume.restrict (Set.Icc A B)) ℂ g,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
  rw [h1, h2, extendIccZero_of_mem _ hx]; rfl

/-- The `L^p(Set.Icc A B)` element corresponding to `x ↦ (x.1 : ℂ) ^ (ω : ℂ)`. -/
@[expose]
noncomputable def rpowLp (A B : ℝ) (p : ℝ≥0∞) (ω : ℝ) :
    Lp ℂ p (volume.restrict (Set.Icc A B)) :=
  (memLp_extendIccZero p (rpowContinuousMap A B ω)).toLp
    (extendIccZero (rpowContinuousMap A B ω))

/-- Definitional equation for `MuntzSzasz.rpowLp`. -/
theorem rpowLp_def (A B : ℝ) (p : ℝ≥0∞) (ω : ℝ) :
    rpowLp A B p ω =
      (memLp_extendIccZero p (rpowContinuousMap A B ω)).toLp
        (extendIccZero (rpowContinuousMap A B ω)) := rfl

/-- Almost-everywhere equality between `MuntzSzasz.rpowLp` and `x ↦ (x : ℂ) ^ (ω : ℂ)` on
`Set.Icc A B` when `0 < A`. -/
theorem rpowLp_coeFn_ae_eq {A B : ℝ} (hA : 0 < A) (p : ℝ≥0∞) (ω : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc A B)),
      (rpowLp A B p ω : ℝ → ℂ) x = ((x : ℂ) ^ (ω : ℂ)) := by
  rw [rpowLp_def]
  filter_upwards [(memLp_extendIccZero p (rpowContinuousMap A B ω)).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with x h1 hx
  rw [h1, extendIccZero_of_mem _ hx, rpowContinuousMap_apply hA]

end Definitions

section SufficiencyHelpers

private lemma exists_complex_strongDual_annihilating_of_ne_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Submodule ℂ E} (hW : W.topologicalClosure ≠ ⊤) :
    ∃ Λ : StrongDual ℂ E, Λ ≠ 0 ∧ ∀ w ∈ W, Λ w = 0 := by
  have hex : ∃ f₀ : E, f₀ ∉ (W.topologicalClosure : Set E) := by
    by_contra! hall; exact hW (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨f₀, hf₀⟩ := hex
  obtain ⟨φ, u, hφf₀, hφW⟩ := geometric_hahn_banach_point_closed
    (W.topologicalClosure.restrictScalars ℝ).convex W.isClosed_topologicalClosure hf₀
  have hu_pos : u < 0 := by simpa only [map_zero] using hφW 0 W.topologicalClosure.zero_mem
  have hφ_zero : ∀ w ∈ W.topologicalClosure, φ w = 0 := by
    intro w hw; by_contra hne
    have hlt := hφW _ ((W.topologicalClosure.restrictScalars ℝ).smul_mem ((u - 1) / φ w) hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; linarith
  let Λlm : E →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (φ f : ℂ) - Complex.I * (φ (Complex.I • f) : ℂ)
      map_add' := fun f g ↦ by simp only [smul_add, map_add, Complex.ofReal_add]; ring
      map_smul' := fun c f ↦ by
        have hII : Complex.I • (Complex.I • f) = (-1 : ℝ) • f := by
          rw [smul_smul, Complex.I_mul_I]; norm_cast
        have hdecomp : c • f = c.re • f + c.im • (Complex.I • f) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, mul_smul]; rfl
        have hIdecomp : Complex.I • (c.re • f + c.im • (Complex.I • f)) =
            (-c.im) • f + c.re • (Complex.I • f) := by
          rw [smul_add, smul_comm Complex.I c.re f, smul_comm Complex.I c.im (Complex.I • f),
            hII, smul_smul, mul_neg_one, add_comm]
        rw [hdecomp, hIdecomp, map_add, map_add, map_smul φ c.re, map_smul φ c.im,
          map_smul φ (-c.im), map_smul φ c.re]
        simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          RingHom.id_apply]
        calc (c.re : ℂ) * (φ f : ℂ) + (c.im : ℂ) * (φ (Complex.I • f) : ℂ) -
              Complex.I * (-(c.im : ℂ) * (φ f : ℂ) + (c.re : ℂ) * (φ (Complex.I • f) : ℂ))
            = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (φ f : ℂ) -
                ((c.re : ℂ) * Complex.I + (c.im : ℂ) * (-1)) * (φ (Complex.I • f) : ℂ) := by ring
          _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
                ((φ f : ℂ) - Complex.I * (φ (Complex.I • f) : ℂ)) := by
              rw [← Complex.I_mul_I]; ring
          _ = c * ((φ f : ℂ) - Complex.I * (φ (Complex.I • f) : ℂ)) := by
              rw [Complex.re_add_im] }
  have hcont : Continuous Λlm :=
    (Complex.continuous_ofReal.comp φ.continuous).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_const.smul continuous_id))))
  refine ⟨⟨Λlm, hcont⟩, fun h0 ↦ ?_, fun w hw ↦ ?_⟩
  · have hre := congrArg Complex.re (DFunLike.congr_fun h0 f₀)
    simp [Λlm] at hre; linarith
  · have hwcl : w ∈ W.topologicalClosure := W.le_topologicalClosure hw
    simp [Λlm, hφ_zero w hwcl,
      hφ_zero (Complex.I • w) (W.topologicalClosure.smul_mem Complex.I hwcl)]

private lemma strongDual_eq_zero_of_vanish_nat_rpow {A B : ℝ} (hA : 0 < A)
    (Λ : StrongDual ℂ C(Set.Icc A B, ℂ))
    (hvan : ∀ n : ℕ, Λ (rpowContinuousMap A B (n : ℝ)) = 0) :
    Λ = 0 := by
  let liftReal : C(Set.Icc A B, ℝ) → C(Set.Icc A B, ℂ) :=
    fun g ↦ ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hvan_poly : ∀ P : Polynomial ℝ, Λ (liftReal (P.toContinuousMapOn (Set.Icc A B))) = 0 := by
    intro P
    have hdecomp : liftReal (P.toContinuousMapOn (Set.Icc A B)) =
        ∑ i ∈ P.support, (P.coeff i : ℂ) • rpowContinuousMap A B (i : ℝ) := by
      ext x
      rw [ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, P.eval_eq_sum, Polynomial.sum_def,
        Complex.ofReal_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [rpowContinuousMap_apply hA]
    rw [hdecomp, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hvan i, smul_zero]
  have hvan_real : ∀ g : C(Set.Icc A B, ℝ), Λ (liftReal g) = 0 := by
    intro g
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have hΛ_pos : 0 < ‖Λ‖ + 1 := by positivity
    obtain ⟨P, hP⟩ :=
      exists_polynomial_near_continuousMap A B g (ε / (‖Λ‖ + 1)) (div_pos hε hΛ_pos)
    have hdiff_norm : ‖liftReal (P.toContinuousMapOn (Set.Icc A B)) - liftReal g‖ ≤
        ‖P.toContinuousMapOn (Set.Icc A B) - g‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro x
      simp only [liftReal, sub_apply, ContinuousMap.coe_mk, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc A B) - g) x
    calc ‖Λ (liftReal g)‖
        = ‖Λ (liftReal g - liftReal (P.toContinuousMapOn (Set.Icc A B)))‖ := by
          rw [map_sub, hvan_poly P, sub_zero]
      _ ≤ ‖Λ‖ * ‖liftReal g - liftReal (P.toContinuousMapOn (Set.Icc A B))‖ := Λ.le_opNorm _
      _ ≤ (‖Λ‖ + 1) * ‖P.toContinuousMapOn (Set.Icc A B) - g‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul (by linarith) hdiff_norm (norm_nonneg _) hΛ_pos.le
      _ ≤ (‖Λ‖ + 1) * (ε / (‖Λ‖ + 1)) := mul_le_mul_of_nonneg_left hP.le hΛ_pos.le
      _ = ε := mul_div_cancel₀ _ hΛ_pos.ne'
  ext f
  let fre : C(Set.Icc A B, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fim : C(Set.Icc A B, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hf : f = liftReal fre + Complex.I • liftReal fim := by
    ext x
    simp only [liftReal, fre, fim, add_apply, smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im (f x)).symm
  rw [hf, map_add, map_smul, hvan_real fre, hvan_real fim, smul_zero, add_zero, zero_apply]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih hft fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg hft) ((hf a (Finset.mem_insert_self a t)).trans
        (hfg a (Finset.mem_insert_self a t)))

private def seqBound (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => max (seqBound lam N) (lam N)

private lemma seqBound_nonneg (lam : ℕ → ℝ) (N : ℕ) : 0 ≤ seqBound lam N := by
  induction N with | zero => exact le_rfl | succ N ih => exact ih.trans (le_max_left _ _)

private lemma le_seqBound_of_lt (lam : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    lam k ≤ seqBound lam N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (ih hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private noncomputable def seqRightHalfPlaneBlaschke (lam : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, (z - (lam k : ℂ)) / (z + (lam k : ℂ))

private lemma seqRightHalfPlaneBlaschke_zero (lam : ℕ → ℝ) (z : ℂ) :
    seqRightHalfPlaneBlaschke lam 0 z = 1 := by simp [seqRightHalfPlaneBlaschke]

private lemma seqRightHalfPlaneBlaschke_succ (lam : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    seqRightHalfPlaneBlaschke lam (N + 1) z =
      seqRightHalfPlaneBlaschke lam N z * ((z - (lam N : ℂ)) / (z + (lam N : ℂ))) := by
  rw [seqRightHalfPlaneBlaschke, seqRightHalfPlaneBlaschke, Finset.prod_range_succ]

private lemma add_ofReal_ne_zero_of_pos {z : ℂ} {c : ℝ} (hz : 0 ≤ z.re) (hc : 0 < c) :
    z + (c : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith

private lemma sq_norm_add_sub_sq_norm_sub_ofReal (z : ℂ) (c : ℝ) :
    ‖z + (c : ℂ)‖ ^ 2 - ‖z - (c : ℂ)‖ ^ 2 = 4 * c * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]; ring

private lemma differentiableOn_seqRightHalfPlaneBlaschke {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (N : ℕ) : DifferentiableOn ℂ (seqRightHalfPlaneBlaschke lam N) {z : ℂ | 0 < z.re} := by
  induction N with
  | zero =>
    rw [show seqRightHalfPlaneBlaschke lam 0 = fun _ ↦ (1 : ℂ) from
      funext (seqRightHalfPlaneBlaschke_zero lam)]
    exact differentiableOn_const 1
  | succ N ih =>
    rw [show seqRightHalfPlaneBlaschke lam (N + 1) =
      fun z ↦ seqRightHalfPlaneBlaschke lam N z * ((z - (lam N : ℂ)) / (z + (lam N : ℂ))) from
      funext (seqRightHalfPlaneBlaschke_succ lam N)]
    exact ih.mul ((differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _)
      fun _ hz ↦ add_ofReal_ne_zero_of_pos (le_of_lt hz) (hpos N))

private lemma continuousOn_seqRightHalfPlaneBlaschke {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (N : ℕ) : ContinuousOn (seqRightHalfPlaneBlaschke lam N) {z : ℂ | 0 ≤ z.re} := by
  induction N with
  | zero =>
    rw [show seqRightHalfPlaneBlaschke lam 0 = fun _ ↦ (1 : ℂ) from
      funext (seqRightHalfPlaneBlaschke_zero lam)]
    exact continuousOn_const
  | succ N ih =>
    rw [show seqRightHalfPlaneBlaschke lam (N + 1) =
      fun z ↦ seqRightHalfPlaneBlaschke lam N z * ((z - (lam N : ℂ)) / (z + (lam N : ℂ))) from
      funext (seqRightHalfPlaneBlaschke_succ lam N)]
    exact ih.mul ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun _ hz ↦ add_ofReal_ne_zero_of_pos hz (hpos N))

private lemma norm_seqRightHalfPlaneBlaschke_eq_one_of_re_eq_zero {lam : ℕ → ℝ}
    (hpos : ∀ k, 0 < lam k) (N : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖seqRightHalfPlaneBlaschke lam N z‖ = 1 := by
  rw [seqRightHalfPlaneBlaschke, norm_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hden : ‖z + (lam k : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (add_ofReal_ne_zero_of_pos (le_of_eq hz.symm) (hpos k))
  have hsq : ‖z - (lam k : ℂ)‖ ^ 2 = ‖z + (lam k : ℂ)‖ ^ 2 := by
    have h := sq_norm_add_sub_sq_norm_sub_ofReal z (lam k); rw [hz, mul_zero] at h; linarith
  have hnorm : ‖z - (lam k : ℂ)‖ = ‖z + (lam k : ℂ)‖ := by
    nlinarith [norm_nonneg (z - (lam k : ℂ)), norm_nonneg (z + (lam k : ℂ))]
  rw [norm_div, hnorm, div_self hden]

private lemma norm_seqRightHalfPlaneBlaschke_ge_of_norm_eq {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (N : ℕ) {M R : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k ∈ Finset.range N, lam k ≤ M)
    (hMR : M < R) {z : ℂ} (hz : ‖z‖ = R) :
    ((R - M) / (R + M)) ^ N ≤ ‖seqRightHalfPlaneBlaschke lam N z‖ := by
  have hbase_nonneg : 0 ≤ (R - M) / (R + M) := div_nonneg (by linarith) (by linarith)
  rw [seqRightHalfPlaneBlaschke, norm_prod]
  calc ((R - M) / (R + M)) ^ N
      = ∏ _k ∈ Finset.range N, ((R - M) / (R + M)) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range N, ‖(z - (lam k : ℂ)) / (z + (lam k : ℂ))‖ := by
        refine finset_prod_le_prod_real _ (fun _ _ ↦ hbase_nonneg) fun k hk ↦ ?_
        have hkM : lam k ≤ M := hM k hk
        have hnum : R - M ≤ ‖z - (lam k : ℂ)‖ := by
          have htri := norm_sub_norm_le z (lam k : ℂ)
          rw [hz, Complex.norm_real, Real.norm_of_nonneg (hpos k).le] at htri; linarith
        have hden_le : ‖z + (lam k : ℂ)‖ ≤ R + M := by
          have htri := norm_add_le z (lam k : ℂ)
          rw [hz, Complex.norm_real, Real.norm_of_nonneg (hpos k).le] at htri; linarith
        have hden_pos : 0 < ‖z + (lam k : ℂ)‖ := by
          have htri : ‖z‖ - ‖(lam k : ℂ)‖ ≤ ‖z + (lam k : ℂ)‖ := by
            simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le z (-(lam k : ℂ))
          rw [hz, Complex.norm_real, Real.norm_of_nonneg (hpos k).le] at htri; linarith
        rw [norm_div]; exact div_le_div₀ (by linarith) hnum hden_pos hden_le

private lemma tendsto_norm_seqRightHalfPlaneBlaschke_atTop {lam : ℕ → ℝ}
    (hgt1 : ∀ k, 1 < lam k) (hdiv : ¬ Summable (fun k ↦ (lam k)⁻¹))
    {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N ↦ ‖seqRightHalfPlaneBlaschke lam N z‖) atTop (𝓝 0) := by
  have hpos : ∀ k, 0 < lam k := fun k ↦ zero_lt_one.trans (hgt1 k)
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz
  let κ : ℝ := min (1 / 4) (1 / (4 * ‖z‖ ^ 2))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hterm : ∀ k : ℕ, κ * (lam k)⁻¹ ≤ lam k / ‖z + (lam k : ℂ)‖ ^ 2 := by
    intro k; have hk1 := hgt1 k; have hkp := hpos k
    have hden_pos : 0 < ‖z + (lam k : ℂ)‖ := norm_pos_iff.mpr (add_ofReal_ne_zero_of_pos hz.le hkp)
    by_cases hle : lam k ≤ ‖z‖
    · have hden_le : ‖z + (lam k : ℂ)‖ ≤ 2 * ‖z‖ := by
        calc ‖z + (lam k : ℂ)‖ ≤ ‖z‖ + ‖(lam k : ℂ)‖ := norm_add_le z _
          _ = ‖z‖ + lam k := by rw [Complex.norm_real, Real.norm_of_nonneg hkp.le]
          _ ≤ 2 * ‖z‖ := by linarith
      have hsq_le : ‖z + (lam k : ℂ)‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
      calc κ * (lam k)⁻¹ ≤ (1 / (4 * ‖z‖ ^ 2)) * 1 :=
            mul_le_mul (min_le_right _ _) ((inv_le_one₀ hkp).mpr hk1.le)
              (inv_nonneg.mpr hkp.le) (by positivity)
        _ = 1 / (4 * ‖z‖ ^ 2) := mul_one _
        _ ≤ lam k / (4 * ‖z‖ ^ 2) := div_le_div_of_nonneg_right hk1.le (by positivity)
        _ ≤ lam k / ‖z + (lam k : ℂ)‖ ^ 2 :=
            div_le_div_of_nonneg_left hkp.le (sq_pos_of_pos hden_pos) hsq_le
    · push Not at hle
      have hden_le : ‖z + (lam k : ℂ)‖ ≤ 2 * lam k := by
        calc ‖z + (lam k : ℂ)‖ ≤ ‖z‖ + ‖(lam k : ℂ)‖ := norm_add_le z _
          _ = ‖z‖ + lam k := by rw [Complex.norm_real, Real.norm_of_nonneg hkp.le]
          _ ≤ 2 * lam k := by linarith
      have hsq_le : ‖z + (lam k : ℂ)‖ ^ 2 ≤ 4 * (lam k) ^ 2 := by nlinarith
      calc κ * (lam k)⁻¹ ≤ (1 / 4) * (lam k)⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hkp.le)
        _ = lam k / (4 * (lam k) ^ 2) := by field_simp
        _ ≤ lam k / ‖z + (lam k : ℂ)‖ ^ 2 :=
            div_le_div_of_nonneg_left hkp.le (sq_pos_of_pos hden_pos) hsq_le
  have hsum_top : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (lam k)⁻¹) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ inv_nonneg.mpr (hpos k).le) |>.mp hdiv
  have hweights_top :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lam k / ‖z + (lam k : ℂ)‖ ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) (hsum_top.const_mul_atTop hκ_pos)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
  have hsq_le : ∀ N : ℕ, ‖seqRightHalfPlaneBlaschke lam N z‖ ^ 2 ≤
      Real.exp (-(4 * z.re * ∑ k ∈ Finset.range N, lam k / ‖z + (lam k : ℂ)‖ ^ 2)) := by
    intro N; rw [seqRightHalfPlaneBlaschke, norm_prod, ← Finset.prod_pow]
    calc ∏ k ∈ Finset.range N, ‖(z - (lam k : ℂ)) / (z + (lam k : ℂ))‖ ^ 2
        ≤ ∏ k ∈ Finset.range N, Real.exp (-(4 * lam k * z.re / ‖z + (lam k : ℂ)‖ ^ 2)) := by
          refine finset_prod_le_prod_real _ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
          have hden_pos : 0 < ‖z + (lam k : ℂ)‖ :=
            norm_pos_iff.mpr (add_ofReal_ne_zero_of_pos hz.le (hpos k))
          have hden_sq_ne : ‖z + (lam k : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
          have hdiff := sq_norm_add_sub_sq_norm_sub_ofReal z (lam k)
          have hratio : ‖(z - (lam k : ℂ)) / (z + (lam k : ℂ))‖ ^ 2 =
              1 - 4 * lam k * z.re / ‖z + (lam k : ℂ)‖ ^ 2 := by
            rw [norm_div, div_pow]; field_simp; linarith
          rw [hratio]; linarith [Real.add_one_le_exp (-(4 * lam k * z.re / ‖z + (lam k : ℂ)‖ ^ 2))]
      _ = Real.exp (-(4 * z.re * ∑ k ∈ Finset.range N, lam k / ‖z + (lam k : ℂ)‖ ^ 2)) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp_zero :
      Tendsto (fun N : ℕ ↦
        Real.exp (-(4 * z.re * ∑ k ∈ Finset.range N, lam k / ‖z + (lam k : ℂ)‖ ^ 2)))
        atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hweights_top.const_mul_atTop (by positivity)))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hexp_zero)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

private lemma exists_factor_seqRightHalfPlaneBlaschke {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k)
    (hinj : Function.Injective lam) {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hvan : ∀ k : ℕ, f (lam k : ℂ) = 0) :
    ∀ N : ℕ, ∃ g : ℂ → ℂ,
      ContinuousOn g {z : ℂ | 0 ≤ z.re} ∧ DifferentiableOn ℂ g {z : ℂ | 0 < z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → f z = g z * seqRightHalfPlaneBlaschke lam N z) ∧
      (∀ k : ℕ, N ≤ k → g (lam k : ℂ) = 0) := by
  intro N; induction N with
  | zero =>
    exact ⟨f, hcont, hdiff, fun _ _ ↦ by simp [seqRightHalfPlaneBlaschke_zero], fun _ _ ↦ hvan _⟩
  | succ N ih =>
    rcases ih with ⟨g, hg_cont, hg_diff, hfac, hzero⟩
    let c : ℂ := (lam N : ℂ)
    have hc_open : {z : ℂ | 0 < z.re} ∈ 𝓝 c :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa [c] using hpos N)
    have hc_closed : {z : ℂ | 0 ≤ z.re} ∈ 𝓝 c :=
      Filter.mem_of_superset hc_open fun _ (hz : 0 < _) ↦ le_of_lt hz
    have hgc : g c = 0 := hzero N le_rfl
    let g' : ℂ → ℂ := fun z ↦ dslope g c z * (z + c)
    refine ⟨g',
      ((continuousOn_dslope hc_closed).2 ⟨hg_cont, hg_diff.differentiableAt hc_open⟩).mul
        (continuousOn_id.add continuousOn_const),
      ((Complex.differentiableOn_dslope hc_open).2 hg_diff).mul (differentiableOn_id.add_const c),
      fun z hz ↦ ?_, fun k hk ↦ ?_⟩
    · have hzc_ne : z + c ≠ 0 := add_ofReal_ne_zero_of_pos hz (hpos N)
      have hdslope_eq : (z - c) * dslope g c z = g z := by simpa [hgc] using sub_smul_dslope g c z
      rw [seqRightHalfPlaneBlaschke_succ, hfac z hz]
      have hstep : g' z * ((z - c) / (z + c)) = g z := by
        calc g' z * ((z - c) / (z + c)) = dslope g c z * (z + c) * ((z - c) / (z + c)) := rfl
          _ = (z - c) * dslope g c z := by field_simp [hzc_ne]
          _ = g z := hdslope_eq
      calc g z * seqRightHalfPlaneBlaschke lam N z
          = (g' z * ((z - c) / (z + c))) * seqRightHalfPlaneBlaschke lam N z := by rw [hstep]
        _ = g' z * (seqRightHalfPlaneBlaschke lam N z * ((z - c) / (z + c))) := by ring
    · have hne : (lam k : ℂ) ≠ c := fun heq ↦ by
        have := hinj (Complex.ofReal_injective heq); omega
      simp [g', dslope_of_ne _ hne, slope_def_field, hzero k (Nat.le_of_succ_le hk), hgc]

private lemma eq_zero_of_bounded_rightHalfPlane_of_vanish_seq {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C)
    {lam : ℕ → ℝ} (hgt1 : ∀ k, 1 < lam k) (hinj : Function.Injective lam)
    (hdiv : ¬ Summable (fun k ↦ (lam k)⁻¹))
    (hvan : ∀ k : ℕ, f (lam k : ℂ) = 0) :
    ∀ z : ℂ, 0 < z.re → f z = 0 := by
  have hpos : ∀ k, 0 < lam k := fun k ↦ zero_lt_one.trans (hgt1 k)
  rcases hbdd with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0 (by simp))
  intro z hz
  have hbound : ∀ N : ℕ, ‖f z‖ ≤ C * ‖seqRightHalfPlaneBlaschke lam N z‖ := by
    intro N
    rcases exists_factor_seqRightHalfPlaneBlaschke hpos hinj hcont hdiff hvan N with
      ⟨g, hg_cont, hg_diff, hfac, _⟩
    let M : ℝ := seqBound lam N
    have hM0 : 0 ≤ M := seqBound_nonneg lam N
    have hM : ∀ k ∈ Finset.range N, lam k ≤ M := fun k hk ↦
      le_seqBound_of_lt lam (Finset.mem_range.mp hk)
    have hg_le_C : ‖g z‖ ≤ C := by
      have hR_bound : ∀ R : ℝ, max M ‖z‖ < R → ‖g z‖ ≤ C / ((R - M) / (R + M)) ^ N := by
        intro R hR
        have hMR : M < R := lt_of_le_of_lt (le_max_left _ _) hR
        have hRz : ‖z‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
        have hratio_pos : 0 < (R - M) / (R + M) := div_pos (by linarith) (by linarith)
        have hratio_le_one : (R - M) / (R + M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have hpow_pos : 0 < ((R - M) / (R + M)) ^ N := pow_pos hratio_pos N
        have hpow_le_one : ((R - M) / (R + M)) ^ N ≤ 1 := pow_le_one₀ hratio_pos.le hratio_le_one
        let U : Set ℂ := {w : ℂ | 0 < w.re} ∩ Metric.ball (0 : ℂ) R
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
        have hcl_sub : closure U ⊆ {w : ℂ | 0 ≤ w.re} ∩ Metric.closedBall (0 : ℂ) R :=
          closure_minimal
            (fun w hw ↦ ⟨Set.mem_ofPred_eq.mpr (le_of_lt hw.1), Metric.ball_subset_closedBall hw.2⟩)
            ((isClosed_le continuous_const Complex.continuous_re).inter Metric.isClosed_closedBall)
        refine Complex.norm_le_of_forall_mem_frontier_norm_le
          (Metric.isBounded_ball.subset Set.inter_subset_right)
          ⟨hg_diff.mono Set.inter_subset_left, hg_cont.mono (hcl_sub.trans Set.inter_subset_left)⟩
          (fun w hw ↦ ?_) (subset_closure ⟨hz, by simpa using hRz⟩)
        have hw_cl := hcl_sub hw.1
        have hw_re : 0 ≤ w.re := hw_cl.1
        have hw_norm : ‖w‖ ≤ R := by simpa using hw_cl.2
        rcases eq_or_ne w.re 0 with hre0 | hre_ne
        · have hB1 := norm_seqRightHalfPlaneBlaschke_eq_one_of_re_eq_zero hpos N hre0
          have hgw : ‖g w‖ ≤ C := by
            have := congrArg norm (hfac w hw_re); rw [norm_mul, hB1, mul_one] at this
            rw [← this]; exact hC w hw_re
          exact hgw.trans ((div_one C).symm.trans_le
            (div_le_div_of_nonneg_left hC_nonneg hpow_pos hpow_le_one))
        · have hnormR : ‖w‖ = R := le_antisymm hw_norm (le_of_not_gt fun hlt ↦ by
            have hnotU : w ∉ U := by rw [← hU_open.interior_eq]; exact hw.2
            exact hnotU ⟨lt_of_le_of_ne hw_re hre_ne.symm, by simpa using hlt⟩)
          have hB_ge := norm_seqRightHalfPlaneBlaschke_ge_of_norm_eq hpos N hM0 hM hMR hnormR
          refine (le_div_iff₀ hpow_pos).mpr ?_
          calc ‖g w‖ * ((R - M) / (R + M)) ^ N
              ≤ ‖g w‖ * ‖seqRightHalfPlaneBlaschke lam N w‖ :=
                mul_le_mul_of_nonneg_left hB_ge (norm_nonneg _)
            _ = ‖f w‖ := by rw [← norm_mul, ← hfac w hw_re]
            _ ≤ C := hC w hw_re
      have hlim_ratio : Tendsto (fun R : ℝ ↦ (R - M) / (R + M)) atTop (𝓝 1) := by
        have hMdiv : Tendsto (fun R : ℝ ↦ M / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1 : Tendsto (fun R : ℝ ↦ (1 - M / R) / (1 + M / R)) atTop (𝓝 1) := by
          convert (tendsto_const_nhds.sub hMdiv).div (tendsto_const_nhds.add hMdiv)
            (by norm_num : (1 : ℝ) + 0 ≠ 0) using 2; norm_num
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (-M))] with R hR
        have hR0 : R ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hR).ne'
        rw [one_sub_div hR0, one_add_div hR0, div_div_div_cancel_right₀ hR0]
      have hlim_rhs : Tendsto (fun R : ℝ ↦ C / ((R - M) / (R + M)) ^ N) atTop (𝓝 C) := by
        simpa [Pi.div_def] using
          (tendsto_const_nhds (x := C)).div (hlim_ratio.pow N) (pow_ne_zero N one_ne_zero)
      exact ge_of_tendsto hlim_rhs ((eventually_gt_atTop (max M ‖z‖)).mono fun R hR ↦ hR_bound R hR)
    calc ‖f z‖ = ‖g z‖ * ‖seqRightHalfPlaneBlaschke lam N z‖ := by rw [hfac z hz.le, norm_mul]
      _ ≤ C * ‖seqRightHalfPlaneBlaschke lam N z‖ :=
          mul_le_mul_of_nonneg_right hg_le_C (norm_nonneg _)
  have hlim_zero : Tendsto (fun N : ℕ ↦ C * ‖seqRightHalfPlaneBlaschke lam N z‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_norm_seqRightHalfPlaneBlaschke_atTop hgt1 hdiv hz)
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim_zero (Eventually.of_forall hbound))

private noncomputable def expLogContinuousMap {A B : ℝ} (hA : 0 < A) (z : ℂ) :
    C(Set.Icc A B, ℂ) :=
  ⟨fun x : Set.Icc A B ↦ Complex.exp (z * (Real.log x.val : ℂ)),
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_subtypeVal.log fun x ↦ (lt_of_lt_of_le hA x.property.1).ne')))⟩

private lemma expLogContinuousMap_ofReal {A B : ℝ} (hA : 0 < A) (ω : ℝ) :
    expLogContinuousMap (B := B) hA (ω : ℂ) = rpowContinuousMap A B ω := by
  ext x; rw [rpowContinuousMap_apply hA]
  change Complex.exp ((ω : ℂ) * (Real.log x.val : ℂ)) = (x.val : ℂ) ^ (ω : ℂ)
  have hx : 0 < x.val := lt_of_lt_of_le hA x.property.1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

private lemma differentiable_expLogContinuousMap {A B : ℝ} (hA : 0 < A) :
    Differentiable ℂ (expLogContinuousMap (B := B) hA) := by
  intro z₀
  let Lmax : ℝ := max |Real.log A| |Real.log B|
  have hL_bound : ∀ x : Set.Icc A B, |Real.log x.val| ≤ Lmax := by
    intro x; have hx0 : 0 < x.val := lt_of_lt_of_le hA x.property.1
    rcases le_or_gt 1 x.val with hx1 | hx1
    · rw [abs_of_nonneg (Real.log_nonneg hx1)]
      exact (Real.log_le_log (zero_lt_one.trans_le hx1) x.property.2).trans
        ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1.le)]
      exact (neg_le_neg (Real.log_le_log hA x.property.1)).trans
        ((abs_of_nonpos (Real.log_nonpos hA.le (x.property.1.trans hx1.le))).symm.le.trans
          (le_max_left _ _))
  let D : C(Set.Icc A B, ℂ) :=
    ⟨fun x : Set.Icc A B ↦ (Real.log x.val : ℂ) * Complex.exp (z₀ * (Real.log x.val : ℂ)), by
      have hlog : Continuous (fun x : Set.Icc A B ↦ (Real.log x.val : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_subtypeVal.log fun x ↦ (lt_of_lt_of_le hA x.property.1).ne')
      exact hlog.mul (Complex.continuous_exp.comp (continuous_const.mul hlog))⟩
  let M₀ : ℝ := Real.exp (‖z₀‖ * Lmax)
  have hhas : HasDerivAt (expLogContinuousMap (B := B) hA) D z₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min (1 / (Lmax + 1)) (c / (M₀ * (Lmax + 1) ^ 2 * Real.exp 1 + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))]
    intro x
    have hLx : ‖(Real.log x.val : ℂ)‖ ≤ Lmax := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hL_bound x
    have hL0 : 0 ≤ Lmax := (abs_nonneg _).trans (le_max_left _ _)
    have hhL : ‖h * (Real.log x.val : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖h‖ * ‖(Real.log x.val : ℂ)‖ ≤ (1 / (Lmax + 1)) * Lmax :=
            mul_le_mul (hh.trans_le (min_le_left _ _)).le hLx (norm_nonneg _) (by positivity)
        _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    have hexp_z₀ : ‖Complex.exp (z₀ * (Real.log x.val : ℂ))‖ ≤ M₀ := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      calc (z₀ * (Real.log x.val : ℂ)).re ≤ ‖z₀‖ * ‖(Real.log x.val : ℂ)‖ :=
            (Complex.re_le_norm _).trans_eq (norm_mul _ _)
        _ ≤ ‖z₀‖ * Lmax := mul_le_mul_of_nonneg_left hLx (norm_nonneg _)
    have htaylor : ‖Complex.exp (h * (Real.log x.val : ℂ)) - 1 - h * (Real.log x.val : ℂ)‖ ≤
        ‖h * (Real.log x.val : ℂ)‖ ^ 2 * Real.exp 1 := by
      have h1 := Complex.norm_exp_sub_one_sub_id_le hhL
      have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [sq_nonneg ‖h * (Real.log x.val : ℂ)‖]
    change ‖expLogContinuousMap (B := B) hA (z₀ + h) x -
      expLogContinuousMap (B := B) hA z₀ x - (h • D) x‖ ≤ c * ‖h‖
    have hident :
        expLogContinuousMap (B := B) hA (z₀ + h) x -
            expLogContinuousMap (B := B) hA z₀ x - (h • D) x =
          Complex.exp (z₀ * (Real.log x.val : ℂ)) *
            (Complex.exp (h * (Real.log x.val : ℂ)) - 1 - h * (Real.log x.val : ℂ)) := by
      simp only [expLogContinuousMap, D, ContinuousMap.coe_mk, smul_apply,
        smul_eq_mul]
      rw [add_mul, Complex.exp_add]; ring
    rw [hident, norm_mul]
    calc ‖Complex.exp (z₀ * (Real.log x.val : ℂ))‖ *
            ‖Complex.exp (h * (Real.log x.val : ℂ)) - 1 - h * (Real.log x.val : ℂ)‖
        ≤ M₀ * (‖h * (Real.log x.val : ℂ)‖ ^ 2 * Real.exp 1) :=
          mul_le_mul hexp_z₀ htaylor (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ M₀ * ((‖h‖ * (Lmax + 1)) ^ 2 * Real.exp 1) := by
          have : ‖h * (Real.log x.val : ℂ)‖ ≤ ‖h‖ * (Lmax + 1) := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          gcongr
      _ = (M₀ * (Lmax + 1) ^ 2 * Real.exp 1 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hden_pos : 0 < M₀ * (Lmax + 1) ^ 2 * Real.exp 1 + 1 := by positivity
          calc M₀ * (Lmax + 1) ^ 2 * Real.exp 1 * ‖h‖
              ≤ (M₀ * (Lmax + 1) ^ 2 * Real.exp 1 + 1) * δ :=
                mul_le_mul (by linarith) hh.le (norm_nonneg _) hden_pos.le
            _ ≤ (M₀ * (Lmax + 1) ^ 2 * Real.exp 1 + 1) *
                  (c / (M₀ * (Lmax + 1) ^ 2 * Real.exp 1 + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hden_pos.le
            _ = c := mul_div_cancel₀ _ hden_pos.ne'
  exact hhas.differentiableAt

private lemma norm_expLogContinuousMap_le_of_re_nonneg {A B : ℝ} (hA : 0 < A)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖expLogContinuousMap (B := B) hA z‖ ≤ Real.exp (z.re * Real.log B) := by
  rw [ContinuousMap.norm_le _ (Real.exp_pos _).le]; intro x
  change ‖Complex.exp (z * (Real.log x.val : ℂ))‖ ≤ Real.exp (z.re * Real.log B)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hx : 0 < x.val := lt_of_lt_of_le hA x.property.1
  have hre : (z * (Real.log x.val : ℂ)).re = z.re * Real.log x.val := by simp
  rw [hre]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hx x.property.2) hz

private lemma eq_zero_of_strongDual_vanish_pos_div {A B : ℝ} (hA : 0 < A)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hdiv : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ 0 < ω} ↦ (ω.val)⁻¹))
    (Λ : StrongDual ℂ C(Set.Icc A B, ℂ))
    (hvan : ∀ ω ∈ Ω, Λ (rpowContinuousMap A B ω) = 0) :
    Λ = 0 := by
  let Φ : ℂ → ℂ := fun z ↦ Λ (expLogContinuousMap (B := B) hA z)
  have hΦ_diff : Differentiable ℂ Φ := fun z ↦
    (Λ.hasFDerivAt.comp z (differentiable_expLogContinuousMap hA z).hasFDerivAt).differentiableAt
  have hΦ_anal : AnalyticOnNhd ℂ Φ Set.univ :=
    (differentiableOn_univ.mpr hΦ_diff).analyticOnNhd isOpen_univ
  have hΦ_van : ∀ ω ∈ Ω, Φ (ω : ℂ) = 0 := fun ω hω ↦ by
    change Λ (expLogContinuousMap (B := B) hA (ω : ℂ)) = 0
    rw [expLogContinuousMap_ofReal hA ω]; exact hvan ω hω
  have hΦ_zero : Φ = 0 := by
    by_cases hinf : ({ω ∈ Ω | 0 < ω ∧ ω ≤ 1}).Infinite
    · obtain ⟨x₀, _, hacc⟩ :=
        hinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hω ↦ ⟨hω.2.1.le, hω.2.2⟩)
      have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy h ↦
            hy (Complex.ofReal_injective h)))
      have hfreqR : ∃ᶠ y : ℝ in 𝓝[≠] x₀, Φ (y : ℂ) = 0 := by
        rw [accPt_iff_frequently] at hacc; rw [frequently_nhdsWithin_iff]
        exact hacc.mono fun y hy ↦ ⟨hΦ_van y hy.2.1, hy.1⟩
      exact funext fun z ↦ hΦ_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ _) (htend.frequently hfreqR) (mem_univ z)
    · push Not at hinf
      have hdiv_gt1 : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ 1 < ω} ↦ (ω.val)⁻¹) := by
        intro hsum_gt1; apply hdiv
        have : Finite {ω : ℝ // ω ∈ Ω ∧ 0 < ω ∧ ω ≤ 1} := hinf
        let e : {ω : ℝ // ω ∈ Ω ∧ 0 < ω} ≃
            {ω : ℝ // ω ∈ Ω ∧ 0 < ω ∧ ω ≤ 1} ⊕ {ω : ℝ // ω ∈ Ω ∧ 1 < ω} :=
          { toFun := fun ω ↦ if h : ω.val ≤ 1 then Sum.inl ⟨ω.val, ω.property.1, ω.property.2, h⟩
              else Sum.inr ⟨ω.val, ω.property.1, lt_of_not_ge h⟩
            invFun := fun s ↦ match s with
              | Sum.inl ω => ⟨ω.val, ω.property.1, ω.property.2.1⟩
              | Sum.inr ω => ⟨ω.val, ω.property.1, zero_lt_one.trans ω.property.2⟩
            left_inv := fun ω ↦ by dsimp only; split_ifs <;> rfl
            right_inv := fun s ↦ by rcases s with ω | ω <;> simp [ω.property.2] }
        let fsum : {ω : ℝ // ω ∈ Ω ∧ 0 < ω ∧ ω ≤ 1} ⊕ {ω : ℝ // ω ∈ Ω ∧ 1 < ω} → ℝ :=
          fun s ↦ match s with | Sum.inl ω => (ω.val)⁻¹ | Sum.inr ω => (ω.val)⁻¹
        refine ((Equiv.summable_iff e).mpr (Summable.sum fsum Summable.of_finite hsum_gt1)).congr
          fun ω ↦ ?_
        dsimp only [Function.comp_def, e, fsum, Equiv.coe_fn_mk]; split_ifs <;> rfl
      have hinf_gt1 : ({ω ∈ Ω | 1 < ω}).Infinite := by
        by_contra hfin; push Not at hfin
        have : Finite {ω : ℝ // ω ∈ Ω ∧ 1 < ω} := hfin
        exact hdiv_gt1 Summable.of_finite
      have hsub_gt1 : {ω ∈ Ω | 1 < ω} ⊆ Ω := fun _ hω ↦ hω.1
      have : Encodable {ω : ℝ // ω ∈ Ω ∧ 1 < ω} := (hΩ.mono hsub_gt1).toEncodable
      have : Infinite {ω : ℝ // ω ∈ Ω ∧ 1 < ω} := Set.infinite_coe_iff.mpr hinf_gt1
      let e_nat : ℕ ≃ {ω : ℝ // ω ∈ Ω ∧ 1 < ω} :=
        (Denumerable.ofEncodableOfInfinite {ω : ℝ // ω ∈ Ω ∧ 1 < ω}).eqv.symm
      let lam : ℕ → ℝ := fun k ↦ (e_nat k).val
      let Ψ : ℂ → ℂ := fun z ↦ Φ z * Complex.exp (-z * (Real.log B : ℂ))
      have hΨ_diff : Differentiable ℂ Ψ :=
        hΦ_diff.mul (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _))
      have hΨ_bdd : ∀ z : ℂ, 0 ≤ z.re → ‖Ψ z‖ ≤ ‖Λ‖ := by
        intro z hz
        simp only [Ψ, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc ‖Φ z‖ * Real.exp (-z.re * Real.log B)
            ≤ (‖Λ‖ * Real.exp (z.re * Real.log B)) * Real.exp (-z.re * Real.log B) :=
              mul_le_mul_of_nonneg_right ((Λ.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (norm_expLogContinuousMap_le_of_re_nonneg hA hz)
                  (norm_nonneg Λ))) (Real.exp_pos _).le
          _ = ‖Λ‖ := by
              rw [mul_assoc, ← Real.exp_add,
                show z.re * Real.log B + -z.re * Real.log B = 0 by ring, Real.exp_zero, mul_one]
      have hΨ_zero_open := eq_zero_of_bounded_rightHalfPlane_of_vanish_seq
        hΨ_diff.continuous.continuousOn hΨ_diff.differentiableOn ⟨‖Λ‖, hΨ_bdd⟩
        (fun k ↦ (e_nat k).property.2) (fun _ _ h ↦ e_nat.injective (Subtype.ext h))
        (fun hsum ↦ hdiv_gt1 ((Equiv.summable_iff e_nat).mp hsum))
        (fun k ↦ by simp [Ψ, hΦ_van (e_nat k).val (e_nat k).property.1])
      have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), Φ z = 0 := by
        have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
        refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds
          (Filter.mem_of_superset hopen fun z hz ↦ ?_))
        simpa [Ψ] using hΨ_zero_open z hz
      exact funext fun z ↦ hΦ_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ _) hfreq (mem_univ z)
  refine strongDual_eq_zero_of_vanish_nat_rpow hA Λ fun n ↦ ?_
  rw [← expLogContinuousMap_ofReal hA (n : ℝ)]; exact congrFun hΦ_zero (n : ℂ)

private noncomputable def invHomeoIcc {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Set.Icc A B ≃ₜ Set.Icc B⁻¹ A⁻¹ where
  toFun x := ⟨x.val⁻¹, inv_anti₀ (lt_of_lt_of_le hA x.property.1) x.property.2,
    inv_anti₀ hA x.property.1⟩
  invFun y :=
    let hy0 : 0 < y.val := lt_of_lt_of_le (inv_pos.mpr (hA.trans_le hAB)) y.property.1
    ⟨y.val⁻¹, (le_inv_comm₀ hA hy0).mpr y.property.2,
      (inv_le_comm₀ hy0 (hA.trans_le hAB)).mpr y.property.1⟩
  left_inv x := Subtype.ext (inv_inv x.val)
  right_inv y := Subtype.ext (inv_inv y.val)
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtypeVal.inv₀ fun x ↦ (lt_of_lt_of_le hA x.property.1).ne') _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtypeVal.inv₀ fun y ↦
      (lt_of_lt_of_le (inv_pos.mpr (hA.trans_le hAB)) y.property.1).ne') _

end SufficiencyHelpers

section MainTheorems

/-- **Sufficiency in the real-exponent Müntz–Szász completeness theorem (`C([A, B], ℂ)`)**:
if `0 < A ≤ B` and `Ω ⊆ ℝ` is countable with `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`, then
`span_ℂ {x ↦ x^ω : ω ∈ Ω}` is dense in `C(Set.Icc A B, ℂ)`. -/
theorem dense_span_rpow_Icc_of_not_summable {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hdiv : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (rpowContinuousMap A B ∘ Subtype.val : Ω → C(Set.Icc A B, ℂ)))) = ⊤ := by
  by_contra hne
  obtain ⟨Λ, hΛ_ne, hΛ_van⟩ := exists_complex_strongDual_annihilating_of_ne_top hne
  have hvan_Ω : ∀ ω ∈ Ω, Λ (rpowContinuousMap A B ω) = 0 := fun ω hω ↦
    hΛ_van _ (Submodule.subset_span ⟨⟨ω, hω⟩, rfl⟩)
  have hsplit : (¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ 0 < ω} ↦ (ω.val)⁻¹)) ∨
      (¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω < 0} ↦ (-ω.val)⁻¹)) := by
    by_contra hboth; push Not at hboth; apply hdiv
    let e : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ≃
        {ω : ℝ // ω ∈ Ω ∧ 0 < ω} ⊕ {ω : ℝ // ω ∈ Ω ∧ ω < 0} :=
      { toFun := fun ω ↦ if h : 0 < ω.val then Sum.inl ⟨ω.val, ω.property.1, h⟩
          else Sum.inr ⟨ω.val, ω.property.1, lt_of_le_of_ne (le_of_not_gt h) ω.property.2⟩
        invFun := fun s ↦ match s with
          | Sum.inl ω => ⟨ω.val, ω.property.1, ω.property.2.ne'⟩
          | Sum.inr ω => ⟨ω.val, ω.property.1, ω.property.2.ne⟩
        left_inv := fun ω ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by rcases s with ω | ω <;> simp [ω.property.2, not_lt_of_gt] }
    let fsum : {ω : ℝ // ω ∈ Ω ∧ 0 < ω} ⊕ {ω : ℝ // ω ∈ Ω ∧ ω < 0} → ℝ :=
      fun s ↦ match s with | Sum.inl ω => (ω.val)⁻¹ | Sum.inr ω => (-ω.val)⁻¹
    refine ((Equiv.summable_iff e).mpr (Summable.sum fsum hboth.1 hboth.2)).congr fun ω ↦ ?_
    dsimp only [Function.comp_def, e, fsum, Equiv.coe_fn_mk]
    split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) ω.property.2)]
  rcases hsplit with hdiv_pos | hdiv_neg
  · exact hΛ_ne (eq_zero_of_strongDual_vanish_pos_div hA hΩ hdiv_pos Λ hvan_Ω)
  · have hBinv : 0 < B⁻¹ := inv_pos.mpr (hA.trans_le hAB)
    let fwd : C(Set.Icc A B, Set.Icc B⁻¹ A⁻¹) :=
      ⟨invHomeoIcc hA hAB, (invHomeoIcc hA hAB).continuous⟩
    let bwd : C(Set.Icc B⁻¹ A⁻¹, Set.Icc A B) :=
      ⟨(invHomeoIcc hA hAB).symm, (invHomeoIcc hA hAB).symm.continuous⟩
    let pull : C(Set.Icc B⁻¹ A⁻¹, ℂ) →L[ℂ] C(Set.Icc A B, ℂ) :=
      { toFun := fun f ↦ f.comp fwd
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := ContinuousMap.continuous_precomp fwd }
    let Λ' : StrongDual ℂ C(Set.Icc B⁻¹ A⁻¹, ℂ) := Λ.comp pull
    have hΛ'_ne : Λ' ≠ 0 := by
      intro h0; apply hΛ_ne; ext f
      have hf : pull (f.comp bwd) = f := by ext x; simp [pull, fwd, bwd]
      rw [← hf]; exact DFunLike.congr_fun h0 _
    have hpull_rpow : ∀ ω : ℝ,
        pull (rpowContinuousMap B⁻¹ A⁻¹ (-ω)) = rpowContinuousMap A B ω := by
      intro ω; ext x
      have hval : ((invHomeoIcc hA hAB x : Set.Icc B⁻¹ A⁻¹) : ℝ) = x.val⁻¹ := rfl
      change rpowContinuousMap B⁻¹ A⁻¹ (-ω) (invHomeoIcc hA hAB x) = rpowContinuousMap A B ω x
      rw [rpowContinuousMap_apply hBinv, rpowContinuousMap_apply hA, hval]
      have hx : 0 < x.val := lt_of_lt_of_le hA x.property.1
      rw [← Complex.ofReal_cpow (inv_nonneg.mpr hx.le), ← Complex.ofReal_cpow hx.le]
      congr 1; rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
    have hdiv_neg' : ¬ Summable (fun μ : {μ : ℝ // μ ∈ Neg.neg '' Ω ∧ 0 < μ} ↦ (μ.val)⁻¹) := by
      intro hsum_neg'; apply hdiv_neg
      let e : {ω : ℝ // ω ∈ Ω ∧ ω < 0} ≃ {μ : ℝ // μ ∈ Neg.neg '' Ω ∧ 0 < μ} :=
        { toFun := fun ω ↦ ⟨-ω.val, ⟨ω.val, ω.property.1, rfl⟩, neg_pos.mpr ω.property.2⟩
          invFun := fun μ ↦ ⟨-μ.val, by
            rcases μ.property.1 with ⟨ω, hω, hωμ⟩; simpa [← hωμ] using hω,
              neg_lt_zero.mpr μ.property.2⟩
          left_inv := fun ω ↦ Subtype.ext (neg_neg ω.val)
          right_inv := fun μ ↦ Subtype.ext (neg_neg μ.val) }
      exact (Equiv.summable_iff e).mpr hsum_neg'
    have hvan_neg : ∀ μ ∈ Neg.neg '' Ω, Λ' (rpowContinuousMap B⁻¹ A⁻¹ μ) = 0 := by
      rintro _ ⟨ω, hω, rfl⟩; change Λ (pull (rpowContinuousMap B⁻¹ A⁻¹ (-ω))) = 0
      rw [hpull_rpow ω]; exact hvan_Ω ω hω
    exact hΛ'_ne (eq_zero_of_strongDual_vanish_pos_div hBinv (hΩ.image _) hdiv_neg' Λ' hvan_neg)

/-- **Sufficiency in the real-exponent Müntz–Szász completeness theorem (`L^p([A, B], ℂ)`)**:
if `0 < A ≤ B`, `1 ≤ p < ∞`, and `Ω ⊆ ℝ` is countable with `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`, then
`span_ℂ {x ↦ x^ω : ω ∈ Ω}` is dense in `Lp ℂ p (volume.restrict (Set.Icc A B))`. -/
theorem dense_span_rpow_Icc_lp_of_not_summable {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hdiv : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (rpowLp A B p ∘ Subtype.val : Ω →
        Lp ℂ p (volume.restrict (Set.Icc A B))))) = ⊤ := by
  let S_cont := Submodule.span ℂ
    (Set.range (rpowContinuousMap A B ∘ Subtype.val : Ω → C(Set.Icc A B, ℂ)))
  let S_lp := Submodule.span ℂ
    (Set.range (rpowLp A B p ∘ Subtype.val : Ω → Lp ℂ p (volume.restrict (Set.Icc A B))))
  have hcont_dense : Dense (S_cont : Set C(Set.Icc A B, ℂ)) :=
    dense_iff_closure_eq.mpr
      (congrArg SetLike.coe (dense_span_rpow_Icc_of_not_summable hA hAB hΩ hdiv))
  have himg_sub : toLpIcc A B p '' (S_cont : Set C(Set.Icc A B, ℂ)) ⊆ (S_lp : Set _) := by
    rintro _ ⟨f, hf, rfl⟩
    change (toLpIcc A B p).toLinearMap f ∈ S_lp
    have hmap : S_cont.map (toLpIcc A B p).toLinearMap ≤ S_lp := by
      rw [Submodule.map_span_le]; rintro _ ⟨ω, rfl⟩; exact Submodule.subset_span ⟨ω, rfl⟩
    exact hmap (Submodule.mem_map_of_mem hf)
  have hlp_dense : Dense (S_lp : Set (Lp ℂ p (volume.restrict (Set.Icc A B)))) :=
    ((denseRange_toLpIcc A B p hp).dense_image (toLpIcc A B p).continuous hcont_dense).mono himg_sub
  exact SetLike.coe_injective (dense_iff_closure_eq.mp hlp_dense)

end MainTheorems

section PaleyWienerAndOrthogonality

private lemma norm_ofReal_add_I_sq (x : ℝ) : ‖((x : ℂ) + Complex.I) ^ 2‖ = 1 + x ^ 2 := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private lemma norm_neg_two_pi_I_mul (w : ℂ) : ‖-2 * π * Complex.I * w‖ = 2 * π * ‖w‖ := by
  rw [show (-2 * π * Complex.I * w : ℂ) = (((-(2 * π) : ℝ) : ℂ) * Complex.I) * w by push_cast; ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * π), Complex.norm_I]; ring

private lemma re_two_pi_I_mul_ofReal (u : ℝ) (w : ℂ) :
    (2 * π * Complex.I * (u : ℂ) * w).re = -2 * π * u * w.im := by
  calc (2 * π * Complex.I * (u : ℂ) * w).re
      = (((2 * π * u : ℝ) : ℂ) * (Complex.I * w)).re := by congr 1; push_cast; ring
    _ = -2 * π * u * w.im := by simp

private lemma norm_exp_two_pi_I_mul_shift (u y T : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (u : ℂ) * ((y : ℂ) + (T : ℂ) * Complex.I))‖ =
      Real.exp (-2 * π * u * T) := by
  rw [Complex.norm_exp, re_two_pi_I_mul_ofReal]; simp

private lemma norm_shift_integrand_le {H : ℂ → ℂ} {L u MQ δ : ℝ} (hδ : δ = (u - L) / 2)
    (hshift_bd : ∀ (T y : ℝ), 0 ≤ T →
      ‖H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖ ≤
        MQ * Real.exp (2 * π * (L + δ) * T) * (1 + y ^ 2)⁻¹)
    {T : ℝ} (hT : 0 ≤ T) (y : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (u : ℂ) * ((y : ℂ) + (T : ℂ) * Complex.I)) *
      H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖ ≤
      (MQ * Real.exp (-2 * π * δ * T)) * (1 + y ^ 2)⁻¹ := by
  rw [norm_mul, norm_exp_two_pi_I_mul_shift u y T]
  calc Real.exp (-2 * π * u * T) * ‖H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ Real.exp (-2 * π * u * T) * (MQ * Real.exp (2 * π * (L + δ) * T) * (1 + y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hshift_bd T y hT) (Real.exp_pos _).le
    _ = (MQ * (Real.exp (-2 * π * u * T) * Real.exp (2 * π * (L + δ) * T))) * (1 + y ^ 2)⁻¹ := by
        ring
    _ = (MQ * Real.exp (-2 * π * δ * T)) * (1 + y ^ 2)⁻¹ := by
        rw [← Real.exp_add]; congr 3; rw [hδ]; ring

private lemma paleyWiener_upperHalfPlane_bound {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    {L C₀ C₁₀ δ : ℝ} (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₁₀ : 0 ≤ C₁₀) (hδ : 0 < δ)
    (hH_exp : ∀ z : ℂ, ‖H z‖ ≤ C₀ * Real.exp (L * ‖z‖))
    (hH_im : ∀ z : ℂ, |z.re| ≤ 0 → ‖H z‖ ≤ C₁₀ / (1 + z.im ^ 2)) :
    ∃ MQ : ℝ, 0 ≤ MQ ∧ ∀ (T y : ℝ), 0 ≤ T →
      ‖H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖ ≤
        MQ * Real.exp (2 * π * (L + δ) * T) * (1 + y ^ 2)⁻¹ := by
  let Q : ℂ → ℂ := fun w ↦
    (w + Complex.I) ^ 2 * Complex.exp (2 * π * Complex.I * ((L + δ : ℝ) : ℂ) * w) *
      H (-2 * π * Complex.I * w)
  have hQ_diff : Differentiable ℂ Q :=
    (((differentiable_id.add_const _).pow 2).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).mul
      (hH_diff.comp ((differentiable_const _).mul differentiable_id))
  have hQ_re : ∀ x : ℝ, ‖Q (x : ℂ)‖ ≤ C₁₀ := fun x ↦ by
    have h2 : ‖Complex.exp (2 * π * Complex.I * ((L + δ : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h3 := hH_im (-2 * π * Complex.I * (x : ℂ)) (by simp)
    rw [show (-2 * π * Complex.I * (x : ℂ)).im = -2 * π * x by simp] at h3
    have hden : 1 + x ^ 2 ≤ 1 + (-2 * π * x) ^ 2 := by
      have : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg x]
    rw [norm_mul, norm_mul, norm_ofReal_add_I_sq, h2, mul_one]
    calc (1 + x ^ 2) * ‖H (-2 * π * Complex.I * (x : ℂ))‖
        ≤ (1 + x ^ 2) * (C₁₀ / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left
          (h3.trans (div_le_div_of_nonneg_left hC₁₀ (by positivity) hden)) (by positivity)
      _ = C₁₀ := mul_div_cancel₀ _ (by positivity)
  let K_im : ℝ := (3 / (2 * π * δ) + 1) ^ 2
  have hQ_im : ∀ y : ℝ, 0 ≤ y → ‖Q ((y : ℂ) * Complex.I)‖ ≤ C₀ * K_im := fun y hy ↦ by
    have h1 : ‖((y : ℂ) * Complex.I + Complex.I) ^ 2‖ = (y + 1) ^ 2 := by
      rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖Complex.exp (2 * π * Complex.I * ((L + δ : ℝ) : ℂ) * ((y : ℂ) * Complex.I))‖ =
        Real.exp (-2 * π * (L + δ) * y) := by
      simpa using norm_exp_two_pi_I_mul_shift (L + δ) 0 y
    have h3 : ‖H (-2 * π * Complex.I * ((y : ℂ) * Complex.I))‖ ≤ C₀ * Real.exp (2 * π * L * y) := by
      refine (hH_exp _).trans ?_
      rw [norm_neg_two_pi_I_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy,
        Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)) hC₀
    have h4 : (y + 1) ^ 2 * Real.exp (-2 * π * δ * y) ≤ K_im := by
      have hc : 0 < 2 * π * δ := by positivity
      have hexp_ge : 1 + (2 * π * δ) * y / 3 ≤ Real.exp ((2 * π * δ) * y / 3) := by
        linarith [Real.add_one_le_exp ((2 * π * δ) * y / 3)]
      have hy_le : y + 1 ≤ (3 / (2 * π * δ) + 1) * Real.exp ((2 * π * δ) * y / 3) := by
        have hmul_y : (3 / (2 * π * δ)) * ((2 * π * δ) * y / 3) = y := by field_simp [hc.ne']
        have hlin_y : y + 1 ≤ (3 / (2 * π * δ) + 1) * (1 + (2 * π * δ) * y / 3) := by
          have : 0 ≤ (2 * π * δ) * y / 3 := by positivity
          linarith [show (3 / (2 * π * δ) + 1) * (1 + (2 * π * δ) * y / 3) =
            3 / (2 * π * δ) + (3 / (2 * π * δ)) * ((2 * π * δ) * y / 3) + 1 +
              (2 * π * δ) * y / 3 by ring, show (0 : ℝ) ≤ 3 / (2 * π * δ) by positivity]
        exact hlin_y.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
      have hsq : (y + 1) ^ 2 ≤ K_im * Real.exp ((2 * π * δ) * y) := by
        calc (y + 1) ^ 2 ≤ ((3 / (2 * π * δ) + 1) * Real.exp ((2 * π * δ) * y / 3)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hy_le 2
          _ = K_im * Real.exp (2 * ((2 * π * δ) * y / 3)) := by
              rw [mul_pow, ← exp_natCast_mul]; dsimp only [K_im]; norm_num
          _ ≤ K_im * Real.exp ((2 * π * δ) * y) := by
              have : 2 * ((2 * π * δ) * y / 3) ≤ (2 * π * δ) * y := by
                linarith [mul_nonneg hc.le hy]
              gcongr
      rw [show -2 * π * δ * y = -((2 * π * δ) * y) by ring, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr hsq
    rw [norm_mul, norm_mul, h1, h2]
    calc (y + 1) ^ 2 * Real.exp (-2 * π * (L + δ) * y) *
            ‖H (-2 * π * Complex.I * ((y : ℂ) * Complex.I))‖
        ≤ (y + 1) ^ 2 * Real.exp (-2 * π * (L + δ) * y) * (C₀ * Real.exp (2 * π * L * y)) := by
          gcongr
      _ = C₀ * ((y + 1) ^ 2 * (Real.exp (-2 * π * (L + δ) * y) * Real.exp (2 * π * L * y))) := by
          ring
      _ = C₀ * ((y + 1) ^ 2 * Real.exp (-2 * π * δ * y)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ C₀ * K_im := mul_le_mul_of_nonneg_left h4 hC₀
  let MQ : ℝ := max C₁₀ (C₀ * K_im)
  have hQ_ub : ∀ w : ℂ, 0 ≤ w.im → ‖Q w‖ ≤ MQ := by
    let B : ℝ := 2 * π * (2 * L + δ) + 2
    let C_big : ℝ := max 1 (4 * (C₀ + 1) * Real.exp (2 * π * L))
    have hBigO : ∀ s : Set ℂ,
        Q =O[Bornology.cobounded ℂ ⊓ 𝓟 s] fun w : ℂ ↦ Real.exp (B * ‖w‖ ^ (1 : ℝ)) := by
      intro s; refine Asymptotics.IsBigO.of_bound C_big (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖(w + Complex.I) ^ 2‖ ≤ Real.exp (2 * ‖w‖) := by
        have : ‖w + Complex.I‖ ≤ Real.exp ‖w‖ :=
          (by simpa using norm_add_le w Complex.I : ‖w + Complex.I‖ ≤ ‖w‖ + 1).trans
            (by linarith [Real.add_one_le_exp ‖w‖])
        calc ‖(w + Complex.I) ^ 2‖ ≤ (Real.exp ‖w‖) ^ 2 :=
              (norm_pow _ 2).trans_le (pow_le_pow_left₀ (norm_nonneg _) this 2)
          _ = Real.exp (2 * ‖w‖) := by rw [← exp_natCast_mul]; ring_nf
      have h2 : ‖Complex.exp (2 * π * Complex.I * ((L + δ : ℝ) : ℂ) * w)‖ ≤
          Real.exp (2 * π * (L + δ) * ‖w‖) := by
        rw [Complex.norm_exp, re_two_pi_I_mul_ofReal]; refine Real.exp_le_exp.mpr ?_
        have hneg : -w.im ≤ ‖w‖ := (neg_le_abs w.im).trans (Complex.abs_im_le_norm w)
        calc -2 * π * (L + δ) * w.im = 2 * π * (L + δ) * (-w.im) := by ring
          _ ≤ 2 * π * (L + δ) * ‖w‖ := by gcongr
      rw [norm_mul, norm_mul]
      calc ‖(w + Complex.I) ^ 2‖ * ‖Complex.exp (2 * π * Complex.I * ((L + δ : ℝ) : ℂ) * w)‖ *
              ‖H (-2 * π * Complex.I * w)‖
          ≤ Real.exp (2 * ‖w‖) * Real.exp (2 * π * (L + δ) * ‖w‖) *
              (C₀ * Real.exp (2 * π * L * ‖w‖)) := by
            have hH : ‖H (-2 * π * Complex.I * w)‖ ≤ C₀ * Real.exp (2 * π * L * ‖w‖) :=
              (hH_exp _).trans (by rw [norm_neg_two_pi_I_mul]; ring_nf; exact le_rfl)
            gcongr
        _ = C₀ * (Real.exp (2 * ‖w‖) * Real.exp (2 * π * (L + δ) * ‖w‖) *
              Real.exp (2 * π * L * ‖w‖)) := by ring
        _ = C₀ * Real.exp (B * ‖w‖) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [B]; ring
        _ ≤ C_big * Real.exp (B * ‖w‖) := by
            have hC_ge : C₀ ≤ C_big := by
              have := Real.one_le_exp (by positivity : 0 ≤ 2 * π * L)
              exact (by nlinarith : C₀ ≤ 4 * (C₀ + 1) * Real.exp (2 * π * L)).trans
                (le_max_right _ _)
            gcongr
    intro w hw; rcases le_or_gt 0 w.re with hre | hre
    · exact PhragmenLindelof.quadrant_I hQ_diff.diffContOnCl ⟨1, by norm_num, _, hBigO _⟩
        (fun x _ ↦ (hQ_re x).trans (le_max_left _ _))
        (fun y hy ↦ (hQ_im y hy).trans (le_max_right _ _)) hre hw
    · exact PhragmenLindelof.quadrant_II hQ_diff.diffContOnCl ⟨1, by norm_num, _, hBigO _⟩
        (fun x _ ↦ (hQ_re x).trans (le_max_left _ _))
        (fun y hy ↦ (hQ_im y hy).trans (le_max_right _ _)) hre.le hw
  refine ⟨MQ, le_trans hC₁₀ (le_max_left _ _), fun T y hT ↦ ?_⟩
  set w : ℂ := (y : ℂ) + (T : ℂ) * Complex.I
  have hQw := hQ_ub w (by simp [w, hT])
  have hwI : 1 + y ^ 2 ≤ ‖(w + Complex.I) ^ 2‖ := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      mul_one, zero_add]
    nlinarith [sq_nonneg T]
  rw [norm_mul, norm_mul, norm_exp_two_pi_I_mul_shift (L + δ) y T] at hQw
  have h2 : (1 + y ^ 2) * ‖H (-2 * π * Complex.I * w)‖ * Real.exp (-2 * π * (L + δ) * T) ≤ MQ := by
    linarith [(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwI (Real.exp_pos _).le)
      (norm_nonneg _)).trans hQw]
  have hmul :
      (1 + y ^ 2) * ‖H (-2 * π * Complex.I * w)‖ ≤ MQ * Real.exp (2 * π * (L + δ) * T) := by
    calc (1 + y ^ 2) * ‖H (-2 * π * Complex.I * w)‖
        = ((1 + y ^ 2) * ‖H (-2 * π * Complex.I * w)‖ * Real.exp (-2 * π * (L + δ) * T)) *
            Real.exp (2 * π * (L + δ) * T) := by
          rw [mul_assoc ((1 + y ^ 2) * _), ← Real.exp_add]; ring_nf; simp
      _ ≤ MQ * Real.exp (2 * π * (L + δ) * T) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith

private lemma paleyWiener_horizontal_shift_eq {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    {L u MQ δ : ℝ} (hL : 0 < L) (hu : L < u) (hδ : δ = (u - L) / 2)
    (hH_strip : ∀ X : ℝ, 0 ≤ X →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : ℂ, |z.re| ≤ X → ‖H z‖ ≤ C₁ / (1 + z.im ^ 2))
    (hshift_bd : ∀ (T y : ℝ), 0 ≤ T →
      ‖H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖ ≤
        MQ * Real.exp (2 * π * (L + δ) * T) * (1 + y ^ 2)⁻¹)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ y : ℝ, Complex.exp (2 * π * Complex.I * (u : ℂ) * (y : ℂ)) *
        H (-2 * π * Complex.I * (y : ℂ))) =
      ∫ y : ℝ, Complex.exp (2 * π * Complex.I * (u : ℂ) * ((y : ℂ) + (T : ℂ) * Complex.I)) *
        H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I)) := by
  let Φ : ℂ → ℂ := fun w ↦
    Complex.exp (2 * π * Complex.I * (u : ℂ) * w) * H (-2 * π * Complex.I * w)
  have hΦ_diff : Differentiable ℂ Φ :=
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).mul
      (hH_diff.comp ((differentiable_const _).mul differentiable_id))
  obtain ⟨C₁T, _, hHT⟩ := hH_strip (2 * π * T) (by positivity)
  have hΦ_top_int : Integrable (fun y : ℝ ↦ Φ ((y : ℂ) + (T : ℂ) * Complex.I)) volume :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hΦ_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall (norm_shift_integrand_le hδ hshift_bd hT))
  have hΦ_bot_int : Integrable (fun y : ℝ ↦ Φ (y : ℂ)) volume := by
    refine (integrable_inv_one_add_sq.const_mul (MQ * Real.exp (-2 * π * δ * 0))).mono'
      (hΦ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hexp1 : ‖Complex.exp (2 * π * Complex.I * (u : ℂ) * (y : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simpa [Φ, hexp1] using hshift_bd 0 y le_rfl
  have ht_bot : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, Φ (y : ℂ)) atTop (𝓝 (∫ y : ℝ, Φ (y : ℂ))) :=
    intervalIntegral_tendsto_integral hΦ_bot_int tendsto_neg_atTop_atBot tendsto_id
  have ht_top : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, Φ ((y : ℂ) + (T : ℂ) * Complex.I)) atTop
      (𝓝 (∫ y : ℝ, Φ ((y : ℂ) + (T : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hΦ_top_int tendsto_neg_atTop_atBot tendsto_id
  have hvert_tend : ∀ σ : ℝ, σ ≠ 0 →
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..T, Φ (((σ * R : ℝ) : ℂ) + (s : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro σ hσ
    have h_bd : ∀ R : ℝ,
        ‖∫ s in (0 : ℝ)..T, Φ (((σ * R : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          (C₁T / (1 + (2 * π * σ * R) ^ 2)) * |T - 0| := fun R ↦ by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le hT] at hs; have hs0 : 0 ≤ s := hs.1.le
      set w : ℂ := ((σ * R : ℝ) : ℂ) + (s : ℂ) * Complex.I
      have hexp_le : ‖Complex.exp (2 * π * Complex.I * (u : ℂ) * w)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff, re_two_pi_I_mul_ofReal]
        have hu0 : 0 < u := hL.trans hu
        simp only [w, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * π * u) hs0]
      have hre_w : |(-2 * π * Complex.I * w).re| ≤ 2 * π * T := by
        have hre : (-2 * π * Complex.I * w).re = 2 * π * s := by simp [w]
        rw [hre, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
      have him_w : (-2 * π * Complex.I * w).im = -(2 * π * σ * R) := by simp [w]; ring
      have hH_bd : ‖H (-2 * π * Complex.I * w)‖ ≤ C₁T / (1 + (2 * π * σ * R) ^ 2) := by
        have h1 := hHT (-2 * π * Complex.I * w) hre_w; rw [him_w, neg_sq] at h1; exact h1
      rw [norm_mul]
      exact (mul_le_mul hexp_le hH_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h_lim : Tendsto (fun R : ℝ ↦ (C₁T / (1 + (2 * π * σ * R) ^ 2)) * |T - 0|) atTop (𝓝 0) := by
      have hc_pos : 0 < (2 * π * σ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by positivity) hσ)
      have hden : Tendsto (fun R : ℝ ↦ 1 + (2 * π * σ * R) ^ 2) atTop atTop := by
        rw [show (fun R : ℝ ↦ 1 + (2 * π * σ * R) ^ 2) = fun R : ℝ ↦ 1 + (2 * π * σ) ^ 2 * R ^ 2
          by ext R; ring]
        exact tendsto_atTop_add_const_left atTop 1
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc_pos)
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp hden).const_mul C₁T).mul_const |T - 0|
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
        (fun _ ↦ norm_nonneg _) h_bd)
  have hrect_tend := ((ht_bot.sub ht_top).add ((by simpa using hvert_tend 1 one_ne_zero :
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..T, Φ ((R : ℂ) + (s : ℂ) * Complex.I))
        atTop (𝓝 0)).const_mul Complex.I)).sub ((by simpa using hvert_tend (-1) (by norm_num) :
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..T, Φ ((-R : ℂ) + (s : ℂ) * Complex.I))
        atTop (𝓝 0)).const_mul Complex.I)
  have hrect_zero : (fun R : ℝ ↦
      (∫ y in (-R)..R, Φ (y : ℂ)) - (∫ y in (-R)..R, Φ ((y : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ s in (0 : ℝ)..T, Φ ((R : ℂ) + (s : ℂ) * Complex.I)) -
        Complex.I * (∫ s in (0 : ℝ)..T, Φ ((-R : ℂ) + (s : ℂ) * Complex.I))) = fun _ ↦ 0 := by
    ext R; simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      Φ (-R : ℂ) ((R : ℂ) + (T : ℂ) * Complex.I) hΦ_diff.differentiableOn
  rw [hrect_zero] at hrect_tend
  have hlim0 := tendsto_nhds_unique hrect_tend tendsto_const_nhds
  simp only [mul_zero, add_zero, sub_zero, sub_eq_zero] at hlim0; exact hlim0

private lemma paleyWiener_pos_support_le {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    {L C₀ : ℝ} (hL : 0 < L)
    (hH_exp : ∀ z : ℂ, ‖H z‖ ≤ C₀ * Real.exp (L * ‖z‖))
    (hH_strip : ∀ X : ℝ, 0 ≤ X →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : ℂ, |z.re| ≤ X → ‖H z‖ ≤ C₁ / (1 + z.im ^ 2))
    {u : ℝ} (hu : L < u) :
    (𝓕⁻ (fun y : ℝ ↦ H (-2 * π * Complex.I * (y : ℂ)))) u = 0 := by
  let δ : ℝ := (u - L) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hC₀ : 0 ≤ C₀ := le_trans (norm_nonneg (H 0)) (by simpa using hH_exp 0)
  obtain ⟨C₁₀, hC₁₀, hH_im⟩ := hH_strip 0 le_rfl
  obtain ⟨MQ, _, hshift_bd⟩ := paleyWiener_upperHalfPlane_bound hH_diff hL hC₀ hC₁₀ hδ hH_exp hH_im
  have hf_eq : (𝓕⁻ (fun y : ℝ ↦ H (-2 * π * Complex.I * (y : ℂ)))) u =
      ∫ y : ℝ, Complex.exp (2 * π * Complex.I * (u : ℂ) * (y : ℂ)) *
        H (-2 * π * Complex.I * (y : ℂ)) := by
    rw [Real.fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]; congr with y
    simp only [smul_eq_mul]; congr 2; push_cast; ring
  have hnorm_le : ∀ T : ℝ, 0 ≤ T →
      ‖(𝓕⁻ (fun y : ℝ ↦ H (-2 * π * Complex.I * (y : ℂ)))) u‖ ≤
        (MQ * Real.exp (-2 * π * δ * T)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := fun T hT ↦ by
    rw [hf_eq, paleyWiener_horizontal_shift_eq hH_diff hL hu rfl hH_strip hshift_bd hT]
    calc ‖∫ y : ℝ, Complex.exp (2 * π * Complex.I * (u : ℂ) * ((y : ℂ) + (T : ℂ) * Complex.I)) *
            H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖
        ≤ ∫ y : ℝ, ‖Complex.exp (2 * π * Complex.I * (u : ℂ) * ((y : ℂ) + (T : ℂ) * Complex.I)) *
            H (-2 * π * Complex.I * ((y : ℂ) + (T : ℂ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (MQ * Real.exp (-2 * π * δ * T)) * (1 + y ^ 2)⁻¹ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall (norm_shift_integrand_le rfl hshift_bd hT))
      _ = (MQ * Real.exp (-2 * π * δ * T)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := integral_const_mul _ _
  have h_tend0 : Tendsto
      (fun T : ℝ ↦ (MQ * Real.exp (-2 * π * δ * T)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ -(2 * π * δ * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π * δ))
    have h2 : Tendsto (fun T : ℝ ↦ Real.exp (-2 * π * δ * T)) atTop (𝓝 0) := by
      rw [show (fun T : ℝ ↦ Real.exp (-2 * π * δ * T)) = Real.exp ∘ fun T : ℝ ↦ -(2 * π * δ * T)
        by ext T; simp [neg_mul]]
      exact Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero, zero_mul] using (h2.const_mul MQ).mul_const (∫ y : ℝ, (1 + y ^ 2)⁻¹)
  exact norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      h_tend0 ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hnorm_le T hT))

/-- **Paley–Wiener support localization**: if `H : ℂ → ℂ` is entire of exponential type `L > 0`
and satisfies `‖H(z)‖ ≤ C₁(X)/(1 + Im(z)²)` on every vertical strip `|Re(z)| ≤ X`, then the inverse
Fourier transform of `y ↦ H(-2πiy)` vanishes identically for `|u| > L`. -/
theorem paleyWiener_support_le {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    {L C₀ : ℝ} (hL : 0 < L)
    (hH_exp : ∀ z : ℂ, ‖H z‖ ≤ C₀ * Real.exp (L * ‖z‖))
    (hH_strip : ∀ X : ℝ, 0 ≤ X →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : ℂ, |z.re| ≤ X → ‖H z‖ ≤ C₁ / (1 + z.im ^ 2))
    {u : ℝ} (hu : L < |u|) :
    (𝓕⁻ (fun y : ℝ ↦ H (-2 * π * Complex.I * (y : ℂ)))) u = 0 := by
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu; exact paleyWiener_pos_support_le hH_diff hL hH_exp hH_strip hu
  · rw [abs_of_neg hu0] at hu
    have hneg := paleyWiener_pos_support_le (hH_diff.comp differentiable_neg) hL
      (fun z ↦ by simpa using hH_exp (-z))
      (fun X hX ↦ by
        obtain ⟨C₁, hC₁, hS⟩ := hH_strip X hX
        exact ⟨C₁, hC₁, fun z hz ↦ by simpa using hS (-z) (by simpa using hz)⟩) hu
    change (𝓕⁻ (fun y : ℝ ↦ H (-(-2 * π * Complex.I * (y : ℂ))))) (-u) = 0 at hneg
    have heq : (𝓕⁻ (fun y : ℝ ↦ H (-(-2 * π * Complex.I * (y : ℂ))))) (-u) =
        (𝓕⁻ (fun y : ℝ ↦ H (-2 * π * Complex.I * (y : ℂ)))) u := by
      rw [Real.fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul,
        Real.fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul, ← integral_neg_eq_self]
      congr with y; simp only [smul_eq_mul]; congr 2 <;> (push_cast; ring)
    rwa [heq] at hneg

/-- Holomorphy of the compactly supported exponential transform
`z ↦ ∫ u in [-L, L], exp(z * (u + m)) * g(u)` for continuous `g`. -/
theorem differentiable_int_exp_mul_Icc {L m : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ u in Set.Icc (-L) L, Complex.exp (z * ((u + m : ℝ) : ℂ)) * g u) := by
  intro z₀
  let B₀ : ℝ := (L + |m|) * Real.exp ((‖z₀‖ + 1) * (L + |m|))
  let F : ℂ → ℝ → ℂ := fun w u ↦ Complex.exp (w * ((u + m : ℝ) : ℂ)) * g u
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    Complex.exp (w * ((u + m : ℝ) : ℂ)) * ((u + m : ℝ) : ℂ) * g u
  have hcont_F : ∀ w : ℂ, Continuous (F w) := fun w ↦ by dsimp [F]; fun_prop
  have hcont_F' : Continuous (F' z₀) := by dsimp [F']; fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Set.Icc (-L) L)) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun w ↦ (hcont_F w).aestronglyMeasurable) (hcont_F z₀).integrableOn_Icc
    hcont_F'.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun u hu w hw ↦ ?_)
    ((hg.norm.integrableOn_Icc).const_mul B₀)
    ((ae_restrict_mem measurableSet_Icc).mono fun u _ w _ ↦ ?_)
  · exact hd.2.differentiableAt
  · rw [mem_ball, dist_eq_norm] at hw
    have hzn : ‖w‖ ≤ ‖z₀‖ + 1 := by linarith [norm_sub_norm_le w z₀]
    have hum : |u + m| ≤ L + |m| := (abs_add_le _ _).trans (by linarith [abs_le.mpr hu])
    have hre : (w * ((u + m : ℝ) : ℂ)).re ≤ (‖z₀‖ + 1) * (L + |m|) := by
      have hn : ‖w * ((u + m : ℝ) : ℂ)‖ = ‖w‖ * |u + m| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.re_le_norm _).trans
        (hn.trans_le (mul_le_mul hzn hum (abs_nonneg _) (by positivity)))
    dsimp [F']; rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    calc Real.exp (w * ((u + m : ℝ) : ℂ)).re * |u + m| * ‖g u‖
        ≤ Real.exp ((‖z₀‖ + 1) * (L + |m|)) * (L + |m|) * ‖g u‖ := by gcongr
      _ = B₀ * ‖g u‖ := by dsimp [B₀]; ring
  · have h1 : HasDerivAt (fun z : ℂ ↦ z * ((u + m : ℝ) : ℂ)) ((u + m : ℝ) : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const ((u + m : ℝ) : ℂ)
    simpa [F, F', Function.comp_apply] using
      ((Complex.hasDerivAt_exp (w * ((u + m : ℝ) : ℂ))).comp w h1).mul_const (g u)

private lemma continuousOn_extendIccZero {a b : ℝ} (w : C(Set.Icc a b, ℂ)) :
    ContinuousOn (extendIccZero w) (Set.Icc a b) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((funext fun x ↦ extendIccZero_of_mem w x.property :
      (Set.Icc a b).domRestrict (extendIccZero w) = w) ▸ w.continuous)

private lemma eq_zero_of_setIntegral_mul_conj_eq_zero {a b : ℝ} (hab : a < b)
    (w : C(Set.Icc a b, ℂ))
    (hint : (∫ x in Set.Icc a b,
      extendIccZero ⟨fun t : Set.Icc a b ↦ starRingEnd ℂ (w t),
        continuous_star.comp w.continuous⟩ x * extendIccZero w x) = 0) :
    w = 0 := by
  have heq_normSq : (fun x : ℝ ↦
      extendIccZero ⟨fun t : Set.Icc a b ↦ starRingEnd ℂ (w t),
        continuous_star.comp w.continuous⟩ x * extendIccZero w x) =
      fun x : ℝ ↦ RCLike.ofReal (‖extendIccZero w x‖ ^ 2) := by
    ext x; by_cases hx : x ∈ Set.Icc a b
    · simp only [extendIccZero_of_mem _ hx, ContinuousMap.coe_mk]
      exact_mod_cast Complex.conj_mul' (w ⟨x, hx⟩)
    · simp [extendIccZero_of_notMem _ hx]
  have hint_w : IntegrableOn (fun x : ℝ ↦ ‖extendIccZero w x‖ ^ 2) (Set.Icc a b) volume :=
    ((continuousOn_extendIccZero w).norm.pow 2).integrableOn_compact isCompact_Icc
  have hint_re : (∫ x in Set.Icc a b, ‖extendIccZero w x‖ ^ 2) = 0 := by
    have h1 : (∫ x in Set.Icc a b, RCLike.ofReal (‖extendIccZero w x‖ ^ 2) : ℂ) = 0 := by
      rw [← heq_normSq, hint]
    rwa [integral_ofReal, RCLike.ofReal_eq_zero] at h1
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖extendIccZero w x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_w).mp hint_re
  have hIoo : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), w ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0 := by
    intro x hx; by_contra hne
    have hpos : 0 < ‖w ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    let U : Set ℝ :=
      {y : ℝ | ∃ hy : y ∈ Set.Ioo a b, 0 < ‖w ⟨y, Set.Ioo_subset_Icc_self hy⟩‖ ^ 2}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]; rintro y ⟨hy, hy_pos⟩
      have hnhds : {t : Set.Icc a b | 0 < ‖w t‖ ^ 2} ∈
          𝓝 (⟨y, Set.Ioo_subset_Icc_self hy⟩ : Set.Icc a b) :=
        (isOpen_lt continuous_const (w.continuous.norm.pow 2)).mem_nhds hy_pos
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds
      obtain ⟨V, hV, hVU⟩ := hnhds
      exact Filter.mem_of_superset (Filter.inter_mem hV (isOpen_Ioo.mem_nhds hy))
        fun z hz ↦ ⟨hz.2, hVU hz.1⟩
    have hU_zero : volume U = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      refine measure_mono_null (fun y ⟨hy_ioo, hy_pos⟩ ↦ ?_) hae
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp]
      exact ⟨Set.Ioo_subset_Icc_self hy_ioo, by
        rw [extendIccZero_of_mem _ (Set.Ioo_subset_Icc_self hy_ioo)]; exact hy_pos.ne'⟩
    exact (hU_open.measure_pos volume ⟨x, hx, hpos⟩).ne' hU_zero
  ext ⟨x, hx⟩
  have hmem_cl := Metric.mem_closure_iff.mp (by rw [closure_Ioo hab.ne]; exact hx)
  rw [← dist_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp
    (w.continuous.continuousAt (x := ⟨x, hx⟩)) (ε / 2) (half_pos hε)
  obtain ⟨y, hy_ioo, hy_dist⟩ := hmem_cl δ hδ
  have hd_w := hδ_map (by rw [Subtype.dist_eq, dist_comm]; exact hy_dist :
    dist (⟨y, Set.Ioo_subset_Icc_self hy_ioo⟩ : Set.Icc a b) ⟨x, hx⟩ < δ)
  rw [hIoo y hy_ioo, dist_comm] at hd_w; change dist (w ⟨x, hx⟩) 0 ≤ 0 + ε; linarith

private lemma annihilate_of_dense_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (f : ι → E) (Λ : StrongDual ℂ E) (hw_orth : ∀ i : ι, Λ (f i) = 0)
    (hdense : Submodule.topologicalClosure (Submodule.span ℂ (Set.range f)) = ⊤) (u : E) :
    Λ u = 0 := by
  have hcl :
      Submodule.topologicalClosure (Submodule.span ℂ (Set.range f)) ≤ LinearMap.ker Λ.toLinearMap :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ LinearMap.mem_ker.mpr (hw_orth i)))
      (isClosed_singleton.preimage Λ.continuous)
  exact LinearMap.mem_ker.mp (hcl (hdense ▸ Submodule.mem_top))

/-- Non-density in `C([a, b], ℂ)` (`a < b`) from the existence of a nonzero continuous weight
`w ∈ C([a, b], ℂ)` orthogonal to every generator `f i`. -/
theorem not_dense_span_continuous_of_exists_orthogonal {a b : ℝ} (hab : a < b)
    {ι : Type*} (f : ι → C(Set.Icc a b, ℂ)) {w : C(Set.Icc a b, ℂ)} (hw_ne : w ≠ 0)
    (hw_orth : ∀ i : ι, (∫ x in Set.Icc a b, extendIccZero (f i) x * extendIccZero w x) = 0) :
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range f)) ≠ ⊤ := by
  intro hdense
  have hint : ∀ u : C(Set.Icc a b, ℂ),
      IntegrableOn (fun x : ℝ ↦ extendIccZero u x * extendIccZero w x) (Set.Icc a b) volume :=
    fun u ↦ ((continuousOn_extendIccZero u).mul (continuousOn_extendIccZero w)).integrableOn_compact
      isCompact_Icc
  let Λ : StrongDual ℂ C(Set.Icc a b, ℂ) := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in Set.Icc a b, extendIccZero u x * extendIccZero w x
      map_add' := fun u v ↦ by
        rw [← integral_add (hint u) (hint v)]
        exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
          simp only [extendIccZero_of_mem _ hx, add_apply, add_mul]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
          simp only [extendIccZero_of_mem _ hx, smul_apply, smul_eq_mul, mul_assoc] }
    (‖w‖ * (volume (Set.Icc a b)).toReal) (fun u ↦ by
      calc ‖∫ x in Set.Icc a b, extendIccZero u x * extendIccZero w x‖
          ≤ ∫ x in Set.Icc a b, ‖extendIccZero u x * extendIccZero w x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Icc a b, ‖u‖ * ‖w‖ := setIntegral_mono_on (hint u).norm
            continuous_const.integrableOn_Icc measurableSet_Icc fun x hx ↦ by
              rw [norm_mul, extendIccZero_of_mem _ hx, extendIccZero_of_mem _ hx]
              exact mul_le_mul (u.norm_coe_le_norm ⟨x, hx⟩) (w.norm_coe_le_norm ⟨x, hx⟩)
                (norm_nonneg _) (norm_nonneg _)
        _ = ‖w‖ * (volume (Set.Icc a b)).toReal * ‖u‖ := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]; ring)
  exact hw_ne (eq_zero_of_setIntegral_mul_conj_eq_zero hab w
    (annihilate_of_dense_span f Λ hw_orth hdense
      ⟨fun t : Set.Icc a b ↦ starRingEnd ℂ (w t), continuous_star.comp w.continuous⟩))

/-- Non-density in `Lp ℂ p (volume.restrict (Set.Icc a b))` (`a < b`, `1 ≤ p`) from the existence
of a nonzero continuous weight `w ∈ C([a, b], ℂ)` orthogonal to every generator `f i`. -/
theorem not_dense_span_lp_of_exists_orthogonal {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} (f : ι → Lp ℂ p (volume.restrict (Set.Icc a b)))
    {w : C(Set.Icc a b, ℂ)} (hw_ne : w ≠ 0)
    (hw_orth : ∀ i : ι, (∫ x in Set.Icc a b, (f i : ℝ → ℂ) x * extendIccZero w x) = 0) :
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range f)) ≠ ⊤ := by
  intro hdense
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simp [lt_top_iff_ne_top]⟩
  have hw_meas : AEStronglyMeasurable (extendIccZero w) (volume.restrict (Set.Icc a b)) :=
    (continuousOn_extendIccZero w).aestronglyMeasurable measurableSet_Icc
  have hint : ∀ u : Lp ℂ p (volume.restrict (Set.Icc a b)),
      IntegrableOn (fun x : ℝ ↦ (u : ℝ → ℂ) x * extendIccZero w x) (Set.Icc a b) volume :=
    fun u ↦ by
      have hu1 := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
      refine (hu1.norm.mul_const ‖w‖).mono' (hu1.aestronglyMeasurable.mul hw_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, extendIccZero_of_mem _ hx]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm ⟨x, hx⟩) (norm_nonneg _)
  let Λ : StrongDual ℂ (Lp ℂ p (volume.restrict (Set.Icc a b))) := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in Set.Icc a b, (u : ℝ → ℂ) x * extendIccZero w x
      map_add' := fun u v ↦ by
        rw [← integral_add (hint u) (hint v)]
        exact setIntegral_congr_ae measurableSet_Icc
          ((ae_imp_of_ae_restrict (Lp.coeFn_add u v)).mono fun x hx hm ↦ by
            rw [hx hm, Pi.add_apply, add_mul])
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact setIntegral_congr_ae measurableSet_Icc
          ((ae_imp_of_ae_restrict (Lp.coeFn_smul c u)).mono fun x hx hm ↦ by
            rw [hx hm, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]) }
    (‖w‖ * (volume (Set.Icc a b)).toReal ^ (1 - p.toReal⁻¹)) (fun u ↦ by
      have hp1 : 1 ≤ p := Fact.out
      have hu1 := (Lp.memLp u).integrable hp1
      have h1 : ‖∫ x in Set.Icc a b, (u : ℝ → ℂ) x * extendIccZero w x‖ ≤
          ‖w‖ * ∫ x in Set.Icc a b, ‖(u : ℝ → ℂ) x‖ := by
        calc ‖∫ x in Set.Icc a b, (u : ℝ → ℂ) x * extendIccZero w x‖
            ≤ ∫ x in Set.Icc a b, ‖(u : ℝ → ℂ) x * extendIccZero w x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Set.Icc a b, ‖w‖ * ‖(u : ℝ → ℂ) x‖ :=
              integral_mono_ae (hint u).norm (hu1.norm.const_mul ‖w‖)
                ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
                  dsimp only; rw [norm_mul, mul_comm, extendIccZero_of_mem _ hx]
                  exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm ⟨x, hx⟩) (norm_nonneg _))
          _ = ‖w‖ * ∫ x in Set.Icc a b, ‖(u : ℝ → ℂ) x‖ := integral_const_mul _ _
      have h2 : (∫ x in Set.Icc a b, ‖(u : ℝ → ℂ) x‖) ≤
          (volume (Set.Icc a b)).toReal ^ (1 - p.toReal⁻¹) * ‖u‖ := by
        have hvol_ne_zero : (volume.restrict (Set.Icc a b)) Set.univ ≠ 0 := by
          rw [Measure.restrict_apply_univ, Real.volume_Icc]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
        have he := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
            (ENNReal.rpow_ne_top_of_ne_zero hvol_ne_zero (by simp)))
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (Lp.aestronglyMeasurable u))
        rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hu1,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
          ← Lp.norm_def, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ, mul_comm] at he
        · simpa using he
        · exact hu1.aestronglyMeasurable
      calc ‖∫ x in Set.Icc a b, (u : ℝ → ℂ) x * extendIccZero w x‖
          ≤ ‖w‖ * ((volume (Set.Icc a b)).toReal ^ (1 - p.toReal⁻¹) * ‖u‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = ‖w‖ * (volume (Set.Icc a b)).toReal ^ (1 - p.toReal⁻¹) * ‖u‖ := by ring)
  let f₀ : C(Set.Icc a b, ℂ) :=
    ⟨fun t : Set.Icc a b ↦ starRingEnd ℂ (w t), continuous_star.comp w.continuous⟩
  have h0' : (∫ x in Set.Icc a b, extendIccZero f₀ x * extendIccZero w x) = 0 := by
    rw [← annihilate_of_dense_span f Λ hw_orth hdense
      ((memLp_extendIccZero p f₀).toLp (extendIccZero f₀))]
    exact setIntegral_congr_ae measurableSet_Icc
      ((ae_imp_of_ae_restrict (memLp_extendIccZero p f₀).coeFn_toLp).mono fun x hx hm ↦ by
        rw [hx hm])
  exact hw_ne (eq_zero_of_setIntegral_mul_conj_eq_zero hab w h0')

end PaleyWienerAndOrthogonality

end MuntzSzasz
