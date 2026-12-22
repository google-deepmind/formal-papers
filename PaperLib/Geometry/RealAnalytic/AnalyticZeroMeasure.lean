module

public import TauCeti.Analysis.Analytic.Uniqueness
public import PaperLib.Analysis.Analytic.ZeroSet
public import PaperLib.Geometry.RealAnalytic.AnalyticSet
public import PaperLib.Geometry.RealAnalytic.OneDim
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Inverse-Trigonometric Real-Analyticity and Countable Analytic Zero-Locus Genericity

This module establishes real-analyticity of the square-root and inverse trigonometric/hyperbolic
functions alongside one-dimensional discreteness, nowhere-density, Euclidean Lebesgue nullity, and
Baire category genericity theorems for countable families of real-analytic zero loci:

- **Real-analyticity of square root, inverse trigonometric, and hyperbolic functions**
  (`Real.analyticAt_sqrt`, `Real.analyticOnNhd_sqrt`, `Real.analyticAt_arctan`,
  `Real.analyticOnNhd_arctan`, `AnalyticAt.arctan`, `AnalyticOnNhd.arctan`,
  `Real.arccos_eq_pi_div_two_sub_arctan`, `Real.analyticAt_arccos`, `Real.analyticOnNhd_arccos`,
  `Real.analyticAt_arcsin`, `Real.analyticOnNhd_arcsin`, `Real.arcosh_eq_log_add_sqrt`,
  `Real.analyticOnNhd_log_add_sqrt_sub_one`, `Real.analyticOnNhd_arcosh_Ioi`; plus Mathlib's
  `Real.analyticOnNhd_arcosh`).
- **One-dimensional discreteness, countability, and Lebesgue nullity**
  (`AnalyticOnNhd.isDiscrete_setOf_eq_zero_real`, `AnalyticOnNhd.countable_setOf_eq_zero_real`,
  `AnalyticOnNhd.volume_setOf_eq_zero_real`; global semianalyticity and compact finiteness are
  provided by TauCeti's `AnalyticOnNhd.isSemianalytic_setOf_eq_zero` and
  `AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact`).
- **Coordinate, orthant-cylinder, Euclidean Lebesgue nullity, and Baire genericity**
  (`AnalyticOnNhd.volume_setOf_eq_zero_pi_univ`,
  `AnalyticOnNhd.volume_setOf_eq_zero_pi_posOrthant`,
  `AnalyticOnNhd.volume_setOf_eq_zero_euclidean`, `AnalyticOnNhd.ae_ne_zero_restrict_euclidean`,
  `AnalyticOnNhd.isNowhereDense_setOf_eq_zero`, `AnalyticOnNhd.isOpen_setOf_ne_zero`,
  `AnalyticOnNhd.isNowhereDense_setOf_eq_zero_univ`,
  `AnalyticOnNhd.volume_iUnion_setOf_eq_zero_euclidean`,
  `AnalyticOnNhd.volume_sdiff_iUnion_setOf_eq_zero_euclidean`,
  `AnalyticOnNhd.ae_forall_ne_zero_restrict_euclidean`,
  `AnalyticOnNhd.subset_closure_sdiff_iUnion_setOf_eq_zero`,
  `AnalyticOnNhd.nonempty_sdiff_iUnion_setOf_eq_zero`,
  `AnalyticOnNhd.dense_compl_iUnion_setOf_eq_zero`; nonvanishing density is provided by TauCeti's
  `AnalyticOnNhd.subset_closure_setOf_ne_zero` and `AnalyticOnNhd.dense_setOf_ne_zero`), building
  on `AnalyticOnNhd.interior_setOf_eq_zero_eq_empty`, `AnalyticOnNhd.volume_setOf_eq_zero_pi`, and
  `AnalyticOnNhd.measure_setOf_eq_zero`, plus positive
  (`AnalyticOnNhd.volume_unitSphere_euclideanFinTwo_eq_zero`) and sharpness witnesses
  (`AnalyticOnNhd.not_analytic_zeroLocus_Ici_zero`,
  `AnalyticOnNhd.volume_zero_fun_unitBox_finTwo`).

## Main declarations

- `Real.analyticAt_sqrt`, `Real.analyticOnNhd_sqrt`, `Real.analyticAt_arctan`,
  `Real.analyticOnNhd_arctan`, `AnalyticAt.arctan`, `AnalyticOnNhd.arctan`,
  `Real.arccos_eq_pi_div_two_sub_arctan`, `Real.analyticAt_arccos`, `Real.analyticOnNhd_arccos`,
  `Real.analyticAt_arcsin`, `Real.analyticOnNhd_arcsin`, `Real.arcosh_eq_log_add_sqrt`,
  `Real.analyticOnNhd_log_add_sqrt_sub_one`, `Real.analyticOnNhd_arcosh_Ioi`.
- `AnalyticOnNhd.isDiscrete_setOf_eq_zero_real`, `AnalyticOnNhd.countable_setOf_eq_zero_real`,
  `AnalyticOnNhd.volume_setOf_eq_zero_real`.
- `AnalyticOnNhd.volume_setOf_eq_zero_pi_univ`,
  `AnalyticOnNhd.volume_setOf_eq_zero_pi_posOrthant`,
  `AnalyticOnNhd.volume_setOf_eq_zero_euclidean`, `AnalyticOnNhd.ae_ne_zero_restrict_euclidean`,
  `AnalyticOnNhd.isNowhereDense_setOf_eq_zero`, `AnalyticOnNhd.isOpen_setOf_ne_zero`,
  `AnalyticOnNhd.isNowhereDense_setOf_eq_zero_univ`.
- `AnalyticOnNhd.volume_iUnion_setOf_eq_zero_euclidean`,
  `AnalyticOnNhd.volume_sdiff_iUnion_setOf_eq_zero_euclidean`,
  `AnalyticOnNhd.ae_forall_ne_zero_restrict_euclidean`,
  `AnalyticOnNhd.subset_closure_sdiff_iUnion_setOf_eq_zero`,
  `AnalyticOnNhd.nonempty_sdiff_iUnion_setOf_eq_zero`,
  `AnalyticOnNhd.dense_compl_iUnion_setOf_eq_zero`.
- `AnalyticOnNhd.volume_unitSphere_euclideanFinTwo_eq_zero`,
  `AnalyticOnNhd.not_analytic_zeroLocus_Ici_zero`,
  `AnalyticOnNhd.volume_zero_fun_unitBox_finTwo`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TauCeti Topology

/-! ### Real-Analyticity of Square Root, Inverse Trigonometric, and Hyperbolic Functions -/

namespace Real

private noncomputable def sqPosPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun t := t ^ 2
  invFun := Real.sqrt
  source := Ioi 0
  target := Ioi 0
  map_source' _ ht := sq_pos_of_pos ht
  map_target' _ ht := Real.sqrt_pos.mpr ht
  left_inv' _ ht := Real.sqrt_sq ht.le
  right_inv' _ ht := Real.sq_sqrt ht.le
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_pow 2).continuousOn
  continuousOn_invFun := Real.continuous_sqrt.continuousOn

/-- The real square root is real-analytic at every positive real number. -/
theorem analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hsq : AnalyticAt ℝ (fun t : ℝ ↦ t ^ 2) (Real.sqrt x) := analyticAt_id.pow 2
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * Real.sqrt x) (Real.sqrt x) := by
    simpa using (hasDerivAt_pow 2 (Real.sqrt x))
  have hne : 2 * Real.sqrt x ≠ 0 := by positivity
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hne)
  have hfderiv : fderiv ℝ sqPosPartialHomeomorph (Real.sqrt x) = (i : ℝ →L[ℝ] ℝ) := by
    change fderiv ℝ (fun t : ℝ ↦ t ^ 2) (Real.sqrt x) = (i : ℝ →L[ℝ] ℝ)
    rw [hderiv.hasFDerivAt.fderiv]
    ext
    simp [i]
  exact sqPosPartialHomeomorph.analyticAt_symm hx hsq hfderiv

attribute [local fun_prop] analyticAt_sqrt

/-- The real square root is real-analytic on $(0, \infty)$. -/
theorem analyticOnNhd_sqrt : AnalyticOnNhd ℝ Real.sqrt (Ioi 0) :=
  fun _ hx ↦ analyticAt_sqrt hx

/-- `Real.arctan` is real-analytic at every point of $\mathbb{R}$. -/
theorem analyticAt_arctan {x : ℝ} : AnalyticAt ℝ Real.arctan x := by
  have htan_eq : Real.tan = fun t : ℝ ↦ Real.sin t / Real.cos t := funext Real.tan_eq_sin_div_cos
  have hcos : Real.cos (Real.arctan x) ≠ 0 := (Real.cos_arctan_pos x).ne'
  have htan_an : AnalyticAt ℝ Real.tan (Real.arctan x) := by
    rw [htan_eq]
    exact Real.analyticAt_sin.div Real.analyticAt_cos hcos
  have hderiv : HasDerivAt Real.tan (1 / Real.cos (Real.arctan x) ^ 2) (Real.arctan x) :=
    Real.hasDerivAt_tan hcos
  have hne : 1 / Real.cos (Real.arctan x) ^ 2 ≠ 0 := by positivity
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hne)
  have hfderiv : fderiv ℝ Real.tanPartialHomeomorph (Real.arctan x) = (i : ℝ →L[ℝ] ℝ) := by
    rw [Real.coe_tanPartialHomeomorph, hderiv.hasFDerivAt.fderiv]
    ext
    simp [i]
  simpa only [Real.coe_tanPartialHomeomorph_symm] using
    Real.tanPartialHomeomorph.analyticAt_symm (mem_univ x) htan_an hfderiv

/-- `Real.arctan` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_arctan : AnalyticOnNhd ℝ Real.arctan univ :=
  fun _ _ ↦ analyticAt_arctan

/-- On $(-1, 1)$, $\arccos(x) = \pi / 2 - \arctan\bigl(x / \sqrt{1 - x^2}\bigr)$. -/
theorem arccos_eq_pi_div_two_sub_arctan {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.arccos x = Real.pi / 2 - Real.arctan (x / √(1 - x ^ 2)) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan hx]

/-- `Real.arcsin` is real-analytic at every $x \notin \{-1, 1\}$. -/
theorem analyticAt_arcsin {x : ℝ} (h₁ : x ≠ -1) (h₂ : x ≠ 1) : AnalyticAt ℝ Real.arcsin x :=
  (Real.contDiffAt_arcsin h₁ h₂).analyticAt

/-- `Real.arcsin` is real-analytic on $(-1, 1)$. -/
theorem analyticOnNhd_arcsin : AnalyticOnNhd ℝ Real.arcsin (Ioo (-1 : ℝ) 1) :=
  fun _ hx ↦ analyticAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)

/-- `Real.arccos` is real-analytic at every $x \notin \{-1, 1\}$. -/
theorem analyticAt_arccos {x : ℝ} (h₁ : x ≠ -1) (h₂ : x ≠ 1) : AnalyticAt ℝ Real.arccos x :=
  (Real.contDiffAt_arccos h₁ h₂).analyticAt

/-- `Real.arccos` is real-analytic on $(-1, 1)$, agreeing locally with
$\pi / 2 - \arctan\bigl(x / \sqrt{1 - x^2}\bigr)$. -/
theorem analyticOnNhd_arccos : AnalyticOnNhd ℝ Real.arccos (Ioo (-1 : ℝ) 1) := by
  intro x hx
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : AnalyticAt ℝ (fun y : ℝ ↦ √(1 - y ^ 2)) x := by fun_prop (disch := positivity)
  have hrad_ne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcomp : AnalyticAt ℝ (fun y : ℝ ↦ Real.pi / 2 - Real.arctan (y / √(1 - y ^ 2))) x :=
    analyticAt_const.sub (analyticAt_arctan.comp (analyticAt_id.div hsqrt hrad_ne))
  refine hcomp.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (arccos_eq_pi_div_two_sub_arctan hy).symm

/-- For $x \ge 1$, $\mathrm{arcosh}(x) = \log\bigl(x + \sqrt{x^2 - 1}\bigr)$. -/
theorem arcosh_eq_log_add_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.arcosh x = Real.log (x + √(x ^ 2 - 1)) := by
  rw [← Real.log_exp (Real.arcosh x), Real.exp_arcosh hx]

/-- The explicit logarithm-and-radical expression $x \mapsto \log\bigl(x + \sqrt{x^2 - 1}\bigr)$ is
real-analytic on $(1, \infty)$. -/
theorem analyticOnNhd_log_add_sqrt_sub_one :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.log (x + √(x ^ 2 - 1))) (Ioi 1) := by
  intro x hx
  have hsub : 0 < x ^ 2 - 1 := by nlinarith [mem_Ioi.mp hx]
  have hsqrt : AnalyticAt ℝ (fun y : ℝ ↦ √(y ^ 2 - 1)) x := by fun_prop (disch := positivity)
  have harg : 0 < x + √(x ^ 2 - 1) := add_pos (lt_trans zero_lt_one hx) (Real.sqrt_pos.mpr hsub)
  exact (analyticAt_id.add hsqrt).log harg

/-- Specialization of Mathlib's `Real.analyticOnNhd_arcosh` to the open ray $(1, \infty)$. -/
theorem analyticOnNhd_arcosh_Ioi : AnalyticOnNhd ℝ Real.arcosh (Ioi (1 : ℝ)) :=
  Real.analyticOnNhd_arcosh Subset.rfl

end Real

section AnalyticArctanComp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition of `Real.arctan` with a real-analytic function at `x` is real-analytic at `x`. -/
theorem AnalyticAt.arctan {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y ↦ Real.arctan (f y)) x :=
  Real.analyticAt_arctan.comp hf

/-- Composition of `Real.arctan` with a real-analytic function on `s` is real-analytic on `s`. -/
theorem AnalyticOnNhd.arctan {f : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (fun y ↦ Real.arctan (f y)) s :=
  fun x hx ↦ (hf x hx).arctan

end AnalyticArctanComp

/-! ### One-Dimensional Analytic Zero Loci on `ℝ` -/

namespace AnalyticOnNhd

/-- The zero locus $\{x \in I \mid f(x) = 0\}$ of a real-analytic function on a preconnected set
$I \subseteq \mathbb{R}$ that does not vanish identically on $I$ is discrete in the subspace
topology. -/
theorem isDiscrete_setOf_eq_zero_real {f : ℝ → ℝ} {I : Set ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hI : IsPreconnected I) (hne : ∃ x₀ ∈ I, f x₀ ≠ 0) :
    IsDiscrete {x ∈ I | f x = 0} := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx ↦ ?_
  have hne_loc : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
    refine (hf x hx.1).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ ?_
    obtain ⟨x₀, hx₀I, hfx₀⟩ := hne
    exact hfx₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hI hx.1 hzero hx₀I)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne_loc)
  refine ⟨U, hUo, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyU, _, hfy⟩
    by_contra hyx
    exact (hU hyU hyx) hfy
  · exact singleton_subset_iff.2 ⟨hxU, hx⟩

/-- The zero locus $\{x \in I \mid f(x) = 0\}$ of a real-analytic function on a preconnected set
$I \subseteq \mathbb{R}$ that does not vanish identically on $I$ is countable. -/
theorem countable_setOf_eq_zero_real {f : ℝ → ℝ} {I : Set ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hI : IsPreconnected I) (hne : ∃ x₀ ∈ I, f x₀ ≠ 0) :
    {x ∈ I | f x = 0}.Countable :=
  hf.countable_setOf_eq_zero hI hne

/-- The zero locus $\{x \in I \mid f(x) = 0\}$ of a real-analytic function on a preconnected set
$I \subseteq \mathbb{R}$ that does not vanish identically on $I$ has Lebesgue measure zero. -/
theorem volume_setOf_eq_zero_real {f : ℝ → ℝ} {I : Set ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hI : IsPreconnected I) (hne : ∃ x₀ ∈ I, f x₀ ≠ 0) :
    (volume : Measure ℝ) {x ∈ I | f x = 0} = 0 :=
  (hf.countable_setOf_eq_zero_real hI hne).measure_zero volume

/-! ### Coordinate, Orthant-Cylinder, Euclidean Nullity, and Baire Genericity -/

/-- Global specialization of `AnalyticOnNhd.volume_setOf_eq_zero_pi` to $U = \mathbb{R}^n$. -/
theorem volume_setOf_eq_zero_pi_univ {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x₀ : Fin n → ℝ, f x₀ ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {x : Fin n → ℝ | f x = 0} = 0 := by
  have hne' : ∃ x₀ ∈ (univ : Set (Fin n → ℝ)), f x₀ ≠ 0 := by simpa using hne
  simpa using hf.volume_setOf_eq_zero_pi isPreconnected_univ hne'

/-- Orthant-cylinder specialization of `AnalyticOnNhd.volume_setOf_eq_zero_pi` to
$(0, \infty)^k \times \mathbb{R}^m \subseteq \mathbb{R}^{k + m}$. -/
theorem volume_setOf_eq_zero_pi_posOrthant {k m : ℕ} {f : (Fin (k + m) → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (univ.pi fun i : Fin (k + m) ↦ if i.val < k then Ioi 0 else univ))
    (hne : ∃ x₀ ∈ univ.pi (fun i : Fin (k + m) ↦ if i.val < k then Ioi 0 else univ), f x₀ ≠ 0) :
    (volume : Measure (Fin (k + m) → ℝ))
      {x ∈ univ.pi (fun i : Fin (k + m) ↦ if i.val < k then Ioi 0 else univ) | f x = 0} = 0 := by
  refine hf.volume_setOf_eq_zero_pi (isPreconnected_univ_pi fun i ↦ ?_) hne
  split_ifs
  · exact isPreconnected_Ioi
  · exact isPreconnected_univ

/-- **Euclidean Lebesgue nullity of proper real-analytic zero loci**: if
$U \subseteq \mathrm{EuclideanSpace}\; \mathbb{R}\; (\mathrm{Fin}\; n)$ is preconnected and
$f \colon \mathrm{EuclideanSpace}\; \mathbb{R}\; (\mathrm{Fin}\; n) \to \mathbb{R}$ is
real-analytic on $U$ without vanishing identically on $U$, then
$\mathcal{L}^n(\{x \in U \mid f(x) = 0\}) = 0$. -/
theorem volume_setOf_eq_zero_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x₀ ∈ U, f x₀ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x ∈ U | f x = 0} = 0 :=
  hf.measure_setOf_eq_zero hconn hne

/-- Almost everywhere on a preconnected set $U \subseteq \mathrm{EuclideanSpace}\; \mathbb{R}\;
(\mathrm{Fin}\; n)$, a non-identically-zero real-analytic function $f$ on $U$ is nonzero. -/
theorem ae_ne_zero_restrict_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x₀ ∈ U, f x₀ ≠ 0) :
    ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U), f x ≠ 0 := by
  obtain ⟨x₀, hx₀U, hfx₀⟩ := hne
  let V : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn {y | AnalyticAt ℝ f y} x₀
  have hV_open : IsOpen V := (isOpen_analyticAt ℝ f).connectedComponentIn
  have hUV : U ⊆ V := hconn.subset_connectedComponentIn hx₀U hf
  have hV_ae : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict V), f x ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' hV_open.measurableSet]
    have hsub : {x | ¬ f x ≠ 0} ∩ V = {x ∈ V | f x = 0} := by ext x; simp [and_comm]
    rw [hsub]
    exact volume_setOf_eq_zero_euclidean (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn ⟨x₀, hUV hx₀U, hfx₀⟩
  exact hV_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV))

/-- **Nowhere-density of proper real-analytic zero loci** in any real normed space: on an open
preconnected set $U \subseteq E$, if $f \colon E \to \mathbb{R}$ is real-analytic on $U$ and does
not vanish identically on $U$, then $\{x \in U \mid f(x) = 0\}$ is nowhere dense in $E$. -/
theorem isNowhereDense_setOf_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hne : ∃ x₀ ∈ U, f x₀ ≠ 0) :
    IsNowhereDense {x ∈ U | f x = 0} := by
  change interior (closure {x ∈ U | f x = 0}) = ∅
  refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  obtain ⟨z, hz_int, hzZ⟩ :=
    mem_closure_iff.1 (interior_subset hy) (interior (closure {x ∈ U | f x = 0})) isOpen_interior hy
  have hW_sub : interior (closure {x ∈ U | f x = 0}) ∩ U ⊆ {x ∈ U | f x = 0} := by
    rintro w ⟨hw_int, hwU⟩
    refine ⟨hwU, ?_⟩
    by_contra hfw
    obtain ⟨p, hpne, hpZ⟩ := mem_closure_iff_nhds.1 (interior_subset hw_int) _
      ((hf w hwU).continuousAt.eventually_ne hfw)
    exact hpne hpZ.2
  have hz_intZ : z ∈ interior {x ∈ U | f x = 0} :=
    mem_interior.2 ⟨_, hW_sub, isOpen_interior.inter hU, hz_int, hzZ.1⟩
  rw [hf.interior_setOf_eq_zero_eq_empty hconn hne] at hz_intZ
  exact Set.notMem_empty z hz_intZ

/-- On an open set $U \subseteq E$, the nonvanishing locus $\{x \in U \mid f(x) \ne 0\}$ of a
function real-analytic on $U$ is open in $E$. -/
theorem isOpen_setOf_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U) :
    IsOpen {x ∈ U | f x ≠ 0} := by
  have hset : {x ∈ U | f x ≠ 0} = U ∩ f ⁻¹' ({0} : Set ℝ)ᶜ := by ext x; simp
  exact hset ▸ hf.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton

/-- Globally on a real normed space $E$, the zero locus $\{x \mid f(x) = 0\}$ of a
non-identically-zero entire real-analytic function is closed and nowhere dense. -/
theorem isNowhereDense_setOf_eq_zero_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x₀ : E, f x₀ ≠ 0) :
    IsNowhereDense {x : E | f x = 0} := by
  refine hf.isRealAnalyticSet_setOf_eq_zero.eq_univ_or_isNowhereDense.resolve_left fun huniv ↦ ?_
  obtain ⟨x₀, hfx₀⟩ := hne
  have hx₀_mem : x₀ ∈ {x : E | f x = 0} := huniv ▸ mem_univ x₀
  exact hfx₀ hx₀_mem

/-- **Countable-union Lebesgue nullity** on `EuclideanSpace ℝ (Fin n)`: the union of the zero
loci of countably many non-identically-zero real-analytic functions on a preconnected set $U$
has Lebesgue measure zero. -/
theorem volume_iUnion_setOf_eq_zero_euclidean {n : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) U) (hconn : IsPreconnected U)
    (hne : ∀ k, ∃ x₀ ∈ U, f k x₀ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (⋃ k, {x ∈ U | f k x = 0}) = 0 :=
  measure_iUnion_null fun k ↦ volume_setOf_eq_zero_euclidean (hf k) hconn (hne k)

/-- **Full-measure simultaneous nonvanishing** on `EuclideanSpace ℝ (Fin n)`: removing the zero
loci of countably many non-identically-zero real-analytic functions from a preconnected set $U$
preserves the Lebesgue measure of $U$. -/
theorem volume_sdiff_iUnion_setOf_eq_zero_euclidean {n : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) U) (hconn : IsPreconnected U)
    (hne : ∀ k, ∃ x₀ ∈ U, f k x₀ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (U \ ⋃ k, {x ∈ U | f k x = 0}) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) U :=
  measure_sdiff_null (volume_iUnion_setOf_eq_zero_euclidean hf hconn hne)

/-- Almost everywhere on a preconnected set $U \subseteq \mathrm{EuclideanSpace}\; \mathbb{R}\;
(\mathrm{Fin}\; n)$, countably many non-identically-zero real-analytic functions on $U$ are
simultaneously nonzero. -/
theorem ae_forall_ne_zero_restrict_euclidean {n : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) U) (hconn : IsPreconnected U)
    (hne : ∀ k, ∃ x₀ ∈ U, f k x₀ ≠ 0) :
    ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U), ∀ k, f k x ≠ 0 :=
  ae_all_iff.2 fun k ↦ ae_ne_zero_restrict_euclidean (hf k) hconn (hne k)

/-- **Baire-category density for countable families**: in any Baire real normed space $E$ (in
particular $\mathrm{EuclideanSpace}\; \mathbb{R}\; (\mathrm{Fin}\; n)$), if $U \subseteq E$ is
open and preconnected and each $f_k$ ($k \in \mathbb{N}$) is real-analytic on $U$ and takes a
nonzero value on $U$, then $U \setminus \bigcup_{k \in \mathbb{N}} \{x \in U \mid f_k(x) = 0\}$
is dense in $U$. -/
theorem subset_closure_sdiff_iUnion_setOf_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BaireSpace E]
    {f : ℕ → E → ℝ} {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) U) (hne : ∀ k, ∃ x₀ ∈ U, f k x₀ ≠ 0) :
    U ⊆ closure (U \ ⋃ k, {x ∈ U | f k x = 0}) := by
  let c : ℕ → Set E := fun k ↦ closure {x ∈ U | f k x = 0}
  have hc_nd : ∀ k, IsNowhereDense (c k) := fun k ↦ by
    change interior (closure (c k)) = ∅
    rw [isClosed_closure.closure_eq]
    exact isNowhereDense_setOf_eq_zero hU hconn (hf k) (hne k)
  have hint : interior (⋃ k, c k) = ∅ :=
    interior_iUnion_eq_empty_of_isClosed_nat (fun _ ↦ isClosed_closure) hc_nd
  have hdense : Dense (⋃ k, c k)ᶜ := interior_eq_empty_iff_dense_compl.1 hint
  have hsub : (⋃ k, c k)ᶜ ∩ U ⊆ U \ ⋃ k, {x ∈ U | f k x = 0} := fun x ⟨hx_compl, hxU⟩ ↦
    ⟨hxU, fun hx_mem ↦ hx_compl <|
      let ⟨k, hxk⟩ := mem_iUnion.1 hx_mem
      mem_iUnion.2 ⟨k, subset_closure hxk⟩⟩
  exact fun x hxU ↦ closure_mono hsub (hU.closure_inter ⟨hdense x, hxU⟩)

/-- **Existence of simultaneous nonvanishing points**: under the hypotheses of
`AnalyticOnNhd.subset_closure_sdiff_iUnion_setOf_eq_zero`, the simultaneous nonvanishing locus
$U \setminus \bigcup_{k \in \mathbb{N}} \{x \in U \mid f_k(x) = 0\}$ is nonempty. -/
theorem nonempty_sdiff_iUnion_setOf_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BaireSpace E]
    {f : ℕ → E → ℝ} {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) U) (hne : ∀ k, ∃ x₀ ∈ U, f k x₀ ≠ 0) :
    (U \ ⋃ k, {x ∈ U | f k x = 0}).Nonempty := by
  obtain ⟨x₀, hx₀U, -⟩ := hne 0
  exact closure_nonempty_iff.1
    ⟨x₀, subset_closure_sdiff_iUnion_setOf_eq_zero hU hconn hf hne hx₀U⟩

/-- Global Baire-category density for countable families of non-identically-zero entire
real-analytic functions on a Baire real normed space $E$. -/
theorem dense_compl_iUnion_setOf_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BaireSpace E]
    {f : ℕ → E → ℝ} (hf : ∀ k, AnalyticOnNhd ℝ (f k) univ)
    (hne : ∀ k, ∃ x₀ : E, f k x₀ ≠ 0) :
    Dense (⋃ k, {x : E | f k x = 0})ᶜ := by
  rw [dense_iff_closure_eq]
  have hne' : ∀ k, ∃ x₀ ∈ (univ : Set E), f k x₀ ≠ 0 := fun k ↦
    let ⟨x₀, hx₀⟩ := hne k
    ⟨x₀, mem_univ x₀, hx₀⟩
  have hsub := subset_closure_sdiff_iUnion_setOf_eq_zero isOpen_univ isPreconnected_univ hf hne'
  have hcompl : (univ \ ⋃ k, {x ∈ (univ : Set E) | f k x = 0}) =
      (⋃ k, {x : E | f k x = 0})ᶜ := by ext x; simp
  exact top_unique (hcompl ▸ hsub)

/-! ### Positive and Negative / Sharpness Witnesses -/

/-- **Positive witness**: in `EuclideanSpace ℝ (Fin 2)`, the unit circle `Metric.sphere 0 1` has
planar Lebesgue measure zero, is closed and nowhere dense, and has open dense complement. -/
theorem volume_unitSphere_euclideanFinTwo_eq_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        0 ∧
      IsNowhereDense (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Dense (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ x x - 1
  have hf : AnalyticOnNhd ℝ f univ := fun x _ ↦
    (AnalyticAt.comp₂ (h := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        inner ℝ p.1 p.2)
      ((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        |>.analyticAt_bilinear (x, x))
      analyticAt_id analyticAt_id).sub analyticAt_const
  have hS_eq : S = {x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) | f x = 0} := by
    ext x
    simp only [S, f, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, mem_univ, true_and,
      sub_eq_zero, real_inner_self_eq_norm_sq]
    rw [← sq_eq_sq₀ (norm_nonneg x) zero_le_one, one_pow]
  have hne : ∃ x₀ ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), f x₀ ≠ 0 :=
    ⟨0, mem_univ 0, by simp [f]⟩
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = 0 :=
    hS_eq ▸ volume_setOf_eq_zero_euclidean hf isPreconnected_univ hne
  have hS_ra : IsRealAnalyticSet S := isRealAnalyticSet_sphere 0 1
  have hS_ne_univ : S ≠ univ := fun huniv ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := huniv ▸ mem_univ 0
    simp [S] at h0
  exact ⟨hvol, hS_ra.eq_univ_or_isNowhereDense.resolve_left hS_ne_univ,
    hS_ra.dense_compl_of_ne_univ hS_ne_univ⟩

/-- **Sharpness of real-analyticity**: on $\mathbb{R}$, the closed nonnegative ray $[0, \infty)$ is
semianalytic (`TauCeti.isSemianalytic_Ici_zero`) yet has infinite Lebesgue measure
$\mathcal{L}^1([0, \infty)) = \infty \ne 0$, is not a global real-analytic set, and cannot equal
the zero locus $\{x \in \mathbb{R} \mid f(x) = 0\}$ of any non-identically-zero entire
real-analytic function $f \colon \mathbb{R} \to \mathbb{R}$. -/
theorem not_analytic_zeroLocus_Ici_zero :
    (volume : Measure ℝ) (Ici (0 : ℝ)) = ⊤ ∧
      (volume : Measure ℝ) (Ici (0 : ℝ)) ≠ 0 ∧
      IsSemianalytic (Ici (0 : ℝ)) ∧
      ¬ IsRealAnalyticSet (Ici (0 : ℝ)) ∧
      ¬ ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f univ ∧ (∃ x, f x ≠ 0) ∧ Ici (0 : ℝ) = {x | f x = 0} := by
  refine ⟨Real.volume_Ici, by simp, isSemianalytic_Ici_zero, not_isRealAnalyticSet_Ici_zero, ?_⟩
  rintro ⟨f, hf, ⟨x₀, hx₀⟩, hEq⟩
  have hvol : (volume : Measure ℝ) (Ici (0 : ℝ)) = 0 := by
    rw [hEq]
    simpa using hf.volume_setOf_eq_zero_real isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩
  simp at hvol

/-- **Sharpness of nonvanishing**: on the open unit square $(0, 1)^2 \subseteq \mathrm{Fin}\; 2
\to \mathbb{R}$, the identically zero function is real-analytic yet its zero locus has positive
Lebesgue measure $1 \ne 0$. -/
theorem volume_zero_fun_unitBox_finTwo :
    (volume : Measure (Fin 2 → ℝ))
        {x ∈ univ.pi (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) | (0 : (Fin 2 → ℝ) → ℝ) x = 0} = 1 ∧
      (volume : Measure (Fin 2 → ℝ))
        {x ∈ univ.pi (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) | (0 : (Fin 2 → ℝ) → ℝ) x = 0} ≠ 0 := by
  let U : Set (Fin 2 → ℝ) := univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1
  have hset : {x ∈ U | (0 : (Fin 2 → ℝ) → ℝ) x = 0} = U := by ext x; simp
  rw [hset]
  have hvol : (volume : Measure (Fin 2 → ℝ)) U = 1 := by simp [U, Real.volume_pi_Ioo]
  exact ⟨hvol, by simp [hvol]⟩

end AnalyticOnNhd
