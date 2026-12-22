module

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analyticity, Nodal Derivatives, Contour Residues, and Real Poles of Barycentric Rational Functions

This module develops the normed-field calculus, complex contour residue theory, weight
normalization, and real-pole separation theory for barycentric rational representations built on
`PaperLib.NumericalAnalysis.Approximation.Barycentric.Basic`:

1. **Nodal analyticity, removable-singularity limits, and nodal derivatives**: over any
   nontrivially normed field `𝕜`, the polynomial-pair quotient `barycentricPolyQuot s z w f` is
   analytic at every support node `z j` with nonzero weight `w j ≠ 0`, agrees with
   `barycentricQuot s z w f` on a punctured neighborhood of `z j`, converges to `f j`, and has
   nodal derivative `-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j`.
2. **Simple Froissart doublet l'Hôpital limit and poles**: at any off-node common zero `Z` of
   `barycentricNum` and `barycentricDen` with `deriv (barycentricDen s z w) Z ≠ 0`,
   `barycentricQuot s z w f` converges to
   `deriv (barycentricNum s z w f) Z / deriv (barycentricDen s z w) Z` along `𝓝[≠] Z`; at an
   off-node zero `p` of `barycentricDen` where `barycentricNum ≠ 0` and some weight is nonzero,
   `‖barycentricQuot‖` diverges to `atTop` along `𝓝[≠] p`.
3. **Complex contour residues and weight normalization**: over `ℂ`, Cauchy's integral formula around
   an isolated simple zero `p` of `barycentricDen` gives residue
   `barycentricNum s z w f p / (-(∑ j ∈ s, w j / (p - z j) ^ 2))`; over `[RCLike 𝕜]`, weights can
   be scaled to unit `ℓ²` or `ℓ^∞` norm while preserving `barycentricQuot`, `barycentricPolyQuot`,
   and `barycentricRatFunc`.
4. **Real pole existence and sign-separation**: over `ℝ`, every coprime polynomial quotient `p / q`
   with `Odd q.natDegree` has a real pole, and any pair of adjacent ordered real support nodes with
   same-sign nonzero real weights `0 < w k.castSucc * w k.succ` encloses a zero of `barycentricDen`
   in `(z k.castSucc, z k.succ)`.

## Main declarations

* `PaperLib.NumericalAnalysis.barycentricPolyQuot_analyticAt_node`,
  `PaperLib.NumericalAnalysis.eventually_barycentricQuot_eq_polyQuot_node`,
  `PaperLib.NumericalAnalysis.tendsto_barycentricQuot_node`,
  `PaperLib.NumericalAnalysis.hasDerivAt_barycentricPolyQuot_node`,
  `PaperLib.NumericalAnalysis.deriv_barycentricPolyQuot_node`,
  `PaperLib.NumericalAnalysis.tendsto_slope_barycentricQuot_node`
* `PaperLib.NumericalAnalysis.hasDerivAt_barycentricDen`,
  `PaperLib.NumericalAnalysis.hasDerivAt_barycentricNum`,
  `PaperLib.NumericalAnalysis.deriv_barycentricDen`,
  `PaperLib.NumericalAnalysis.deriv_barycentricNum`,
  `PaperLib.NumericalAnalysis.tendsto_barycentricQuot_of_froissartDoublet`,
  `PaperLib.NumericalAnalysis.tendsto_norm_barycentricQuot_atTop_of_den_eq_zero`
* `PaperLib.NumericalAnalysis.circleIntegral_barycentricQuot_of_simpleZero`,
  `PaperLib.NumericalAnalysis.exists_barycentric_l2_normalized`,
  `PaperLib.NumericalAnalysis.exists_barycentric_lInf_normalized`
* `PaperLib.NumericalAnalysis.exists_real_pole_of_odd_natDegree`,
  `PaperLib.NumericalAnalysis.exists_barycentricDen_eq_zero_between`

## References

* William Mitchell, *Two intriguing variants of the AAA algorithm for rational approximation*,
  arXiv:2508.11169 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Finset Polynomial

namespace PaperLib.NumericalAnalysis

/-! ### 1. Nodal Analyticity, Limits, and First Derivative Formula -/

section NormedFieldCalculus

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma analyticAt_polynomial_eval (p : Polynomial 𝕜) (x : 𝕜) :
    AnalyticAt 𝕜 (fun y ↦ p.eval y) x := by
  have h : (fun y ↦ p.eval y) = fun y ↦ ∑ i ∈ p.support, p.coeff i * y ^ i := by
    ext y; exact p.eval_eq_sum
  rw [h]
  exact Finset.analyticAt_fun_sum p.support fun i _ ↦
    analyticAt_const.mul (analyticAt_id.pow i)

private lemma eventually_notMem_image_nhdsNE (s : Finset ι) (z : ι → 𝕜) (x : 𝕜) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ z '' ↑s := by
  have hne : ∀ j ∈ s, ∀ᶠ y in 𝓝[≠] x, y ≠ z j := fun j _ ↦ by
    by_cases hxj : x = z j
    · subst hxj; exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hxj)
  rw [← Finset.eventually_all] at hne
  filter_upwards [hne] with y hy ⟨j, hj, hjy⟩
  exact hy j hj hjy.symm

section DecidableNodes

variable [DecidableEq ι]

/-- Over any nontrivially normed field `𝕜`, the polynomial-pair quotient `barycentricPolyQuot` is
analytic at every support node `z j` (`j ∈ s`) with `Set.InjOn z s` and `w j ≠ 0`. -/
theorem barycentricPolyQuot_analyticAt_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    AnalyticAt 𝕜 (barycentricPolyQuot s z w f) (z j) := by
  have hden_ne : (barycentricDenPoly s z w).eval (z j) ≠ 0 := by
    rw [barycentricDenPoly_eval_node z w hj]
    refine mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    rcases Finset.mem_erase.mp hk with ⟨hkj, hks⟩
    exact sub_ne_zero.mpr fun heq ↦ hkj (hz hks hj heq.symm)
  rw [show barycentricPolyQuot s z w f = fun x ↦
      (barycentricNumPoly s z w f).eval x / (barycentricDenPoly s z w).eval x from
    funext (barycentricPolyQuot_def s z w f)]
  exact (analyticAt_polynomial_eval _ (z j)).div (analyticAt_polynomial_eval _ (z j)) hden_ne

/-- On a punctured neighborhood of a support node `z j` with `Set.InjOn z s` and `w j ≠ 0`,
`barycentricDen s z w` is nonzero and `barycentricQuot s z w f` coincides with
`barycentricPolyQuot s z w f`. -/
theorem eventually_barycentricQuot_eq_polyQuot_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    ∀ᶠ y in 𝓝[≠] (z j),
      barycentricDen s z w y ≠ 0 ∧
        barycentricQuot s z w f y = barycentricPolyQuot s z w f y := by
  have hden_ne : (barycentricDenPoly s z w).eval (z j) ≠ 0 := by
    rw [barycentricDenPoly_eval_node z w hj]
    refine mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    rcases Finset.mem_erase.mp hk with ⟨hkj, hks⟩
    exact sub_ne_zero.mpr fun heq ↦ hkj (hz hks hj heq.symm)
  have hcont : ContinuousAt (fun y ↦ (barycentricDenPoly s z w).eval y) (z j) :=
    (analyticAt_polynomial_eval _ (z j)).continuousAt
  have hev_poly : ∀ᶠ y in 𝓝[≠] (z j), (barycentricDenPoly s z w).eval y ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds (hcont.tendsto.eventually_ne hden_ne)
  filter_upwards [eventually_notMem_image_nhdsNE s z (z j), hev_poly] with y hy_notMem hy_poly
  refine ⟨?_, (barycentricPolyQuot_eq_barycentricQuot w f hy_notMem).symm⟩
  intro hden0
  exact hy_poly ((barycentricDenPoly_eval_eq_zero_iff w hy_notMem).mpr hden0)

end DecidableNodes

/-- **Nodal removable-singularity limit**: over any nontrivially normed field `𝕜`, if `z` is
injective on `s`, `j ∈ s`, and `w j ≠ 0`, then `barycentricQuot s z w f` converges to `f j` along
`𝓝[≠] (z j)`. -/
theorem tendsto_barycentricQuot_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    Tendsto (barycentricQuot s z w f) (𝓝[≠] (z j)) (𝓝 (f j)) := by
  classical
  have hcont : ContinuousAt (barycentricPolyQuot s z w f) (z j) :=
    (barycentricPolyQuot_analyticAt_node f hz hj hw).continuousAt
  have htend : Tendsto (barycentricPolyQuot s z w f) (𝓝[≠] (z j)) (𝓝 (f j)) := by
    rw [← barycentricPolyQuot_eval_node hz f hj hw]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [eventually_barycentricQuot_eq_polyQuot_node f hz hj hw] with y hy
  exact hy.2.symm

section DecidableDeriv

variable [DecidableEq ι]

private lemma sub_mul_barycentricDen_eq {s : Finset ι} {z : ι → 𝕜} (w : ι → 𝕜) {i : ι}
    (hi : i ∈ s) {y : 𝕜} (hy : y ≠ z i) :
    (y - z i) * barycentricDen s z w y =
      w i + (y - z i) * ∑ j ∈ s.erase i, w j / (y - z j) := by
  rw [barycentricDen_def, ← Finset.add_sum_erase _ _ hi, mul_add,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hy)]

private lemma barycentricNum_sub_mul_barycentricDen {s : Finset ι} (z w f : ι → 𝕜) {i : ι}
    (hi : i ∈ s) (y : 𝕜) :
    barycentricNum s z w f y - f i * barycentricDen s z w y =
      -∑ j ∈ s.erase i, (f i - f j) / (y - z j) * w j := by
  rw [barycentricNum_def, barycentricDen_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ hi]
  have hi0 : w i * f i / (y - z i) - f i * (w i / (y - z i)) = 0 := by ring
  rw [hi0, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Nodal first derivative formula (`HasDerivAt`)**: at any support node `z i` (`i ∈ s`) with
`Set.InjOn z s` and `w i ≠ 0`, `barycentricPolyQuot s z w f` is differentiable at `z i` with
derivative `-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j`. -/
theorem hasDerivAt_barycentricPolyQuot_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {i : ι} (hi : i ∈ s) (hw : w i ≠ 0) :
    HasDerivAt (barycentricPolyQuot s z w f)
      (-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j) (z i) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hnum_tend : Tendsto (fun y ↦ -∑ j ∈ s.erase i, (f i - f j) / (y - z j) * w j)
      (𝓝[≠] (z i)) (𝓝 (-∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j)) := by
    refine Tendsto.neg (Tendsto.mono_left (tendsto_finsetSum _ fun j hj ↦ ?_) nhdsWithin_le_nhds)
    rcases Finset.mem_erase.mp hj with ⟨hji, hjs⟩
    have hne : z i - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hz hjs hi h.symm)
    exact (tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hne).mul tendsto_const_nhds
  have hden_sum_tend : Tendsto (fun y ↦ ∑ j ∈ s.erase i, w j / (y - z j))
      (𝓝 (z i)) (𝓝 (∑ j ∈ s.erase i, w j / (z i - z j))) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨hji, hjs⟩
    have hne : z i - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hz hjs hi h.symm)
    exact tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hne
  have hsub_tend : Tendsto (fun y : 𝕜 ↦ y - z i) (𝓝 (z i)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun y : 𝕜 ↦ y) (𝓝 (z i)) (𝓝 (z i))).sub
      (tendsto_const_nhds (x := z i))
  have hden_tend : Tendsto (fun y ↦ w i + (y - z i) * ∑ j ∈ s.erase i, w j / (y - z j))
      (𝓝[≠] (z i)) (𝓝 (w i)) := by
    have hmul : Tendsto (fun y ↦ w i + (y - z i) * ∑ j ∈ s.erase i, w j / (y - z j))
        (𝓝 (z i)) (𝓝 (w i + 0 * ∑ j ∈ s.erase i, w j / (z i - z j))) :=
      tendsto_const_nhds.add (hsub_tend.mul hden_sum_tend)
    rw [zero_mul, add_zero] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun y ↦
      (-∑ j ∈ s.erase i, (f i - f j) / (y - z j) * w j) /
      (w i + (y - z i) * ∑ j ∈ s.erase i, w j / (y - z j)))
      (𝓝[≠] (z i))
      (𝓝 ((-∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j) / w i)) :=
    hnum_tend.div hden_tend hw
  have hlim_eq : (-∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j) / w i =
      -(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j := by
    rw [div_eq_mul_inv]; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_barycentricQuot_eq_polyQuot_node f hz hi hw,
    eventually_mem_nhdsWithin] with y hy hy_ne
  obtain ⟨hden_ne, hquot_eq⟩ := hy
  rw [slope_def_field, barycentricPolyQuot_eval_node hz f hi hw, ← hquot_eq, barycentricQuot_def,
    ← sub_mul_barycentricDen_eq w hi hy_ne, ← barycentricNum_sub_mul_barycentricDen z w f hi y]
  have hy_sub : y - z i ≠ 0 := sub_ne_zero.mpr hy_ne
  field_simp [hden_ne, hy_sub]

/-- **Nodal first derivative formula (`deriv` form)**: at any support node `z i` (`i ∈ s`) with
`Set.InjOn z s` and `w i ≠ 0`, `deriv (barycentricPolyQuot s z w f) (z i)` equals
`-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j`. -/
theorem deriv_barycentricPolyQuot_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {i : ι} (hi : i ∈ s) (hw : w i ≠ 0) :
    deriv (barycentricPolyQuot s z w f) (z i) =
      -(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j :=
  (hasDerivAt_barycentricPolyQuot_node f hz hi hw).deriv

/-- **Nodal difference-quotient limit**: along `𝓝[≠] (z i)`,
`(barycentricQuot s z w f y - f i) / (y - z i)` converges to
`-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j`. -/
theorem tendsto_slope_barycentricQuot_node {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    (hz : Set.InjOn z s) {i : ι} (hi : i ∈ s) (hw : w i ≠ 0) :
    Tendsto (fun y ↦ (barycentricQuot s z w f y - f i) / (y - z i)) (𝓝[≠] (z i))
      (𝓝 (-(w i)⁻¹ * ∑ j ∈ s.erase i, (f i - f j) / (z i - z j) * w j)) := by
  have ht := (hasDerivAt_barycentricPolyQuot_node f hz hi hw).tendsto_slope
  refine ht.congr' ?_
  filter_upwards [eventually_barycentricQuot_eq_polyQuot_node f hz hi hw] with y hy
  simp [slope_def_field, hy.2, barycentricPolyQuot_eval_node hz f hi hw]

end DecidableDeriv

end NormedFieldCalculus

/-! ### 2. Off-Node Derivatives, L'Hôpital at Froissart Doublets, and Poles -/

section OffNodeCalculus

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Away from `z '' s`, `barycentricDen s z w` has derivative
`-(∑ j ∈ s, w j / (x - z j) ^ 2)` at `x`. -/
theorem hasDerivAt_barycentricDen (s : Finset ι) {z : ι → 𝕜} (w : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' ↑s) :
    HasDerivAt (barycentricDen s z w) (-(∑ j ∈ s, w j / (x - z j) ^ 2)) x := by
  have hterm : ∀ j ∈ s, HasDerivAt (fun y ↦ w j / (y - z j)) (-w j / (x - z j) ^ 2) x := by
    intro j hj
    have hxj : x - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, hj, h.symm⟩
    have hsub : HasDerivAt (fun y : 𝕜 ↦ y - z j) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (z j)
    have hdiv := (hasDerivAt_const x (w j)).div hsub hxj
    convert hdiv using 1
    simp only [zero_mul, mul_one, zero_sub]
  have hsum : HasDerivAt (fun y ↦ ∑ j ∈ s, w j / (y - z j))
      (-(∑ j ∈ s, w j / (x - z j) ^ 2)) x := by
    simpa [Finset.sum_neg_distrib, neg_div] using HasDerivAt.fun_sum hterm
  rwa [show barycentricDen s z w = fun y ↦ ∑ j ∈ s, w j / (y - z j) from
    funext fun y ↦ barycentricDen_def s z w y]

/-- Away from `z '' s`, `barycentricNum s z w f` has derivative
`-(∑ j ∈ s, w j * f j / (x - z j) ^ 2)` at `x`. -/
theorem hasDerivAt_barycentricNum (s : Finset ι) {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' ↑s) :
    HasDerivAt (barycentricNum s z w f) (-(∑ j ∈ s, w j * f j / (x - z j) ^ 2)) x := by
  rw [show barycentricNum s z w f = barycentricDen s z (fun j ↦ w j * f j) from
    funext (barycentricNum_eq_barycentricDen_mul s z w f)]
  exact hasDerivAt_barycentricDen s (fun j ↦ w j * f j) hx

/-- Explicit formula for `deriv (barycentricDen s z w) x` away from `z '' s`. -/
theorem deriv_barycentricDen (s : Finset ι) {z : ι → 𝕜} (w : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' ↑s) :
    deriv (barycentricDen s z w) x = -(∑ j ∈ s, w j / (x - z j) ^ 2) :=
  (hasDerivAt_barycentricDen s w hx).deriv

/-- Explicit formula for `deriv (barycentricNum s z w f) x` away from `z '' s`. -/
theorem deriv_barycentricNum (s : Finset ι) {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' ↑s) :
    deriv (barycentricNum s z w f) x = -(∑ j ∈ s, w j * f j / (x - z j) ^ 2) :=
  (hasDerivAt_barycentricNum s w f hx).deriv

/-- **L'Hôpital's rule at a simple Froissart doublet**: if `Z ∉ z '' s`,
`barycentricNum s z w f Z = 0`, `barycentricDen s z w Z = 0`, and
`deriv (barycentricDen s z w) Z ≠ 0`, then `barycentricDen s z w` is nonzero on a punctured
neighborhood of `Z` and `barycentricQuot s z w f` converges to
`deriv (barycentricNum s z w f) Z / deriv (barycentricDen s z w) Z` along `𝓝[≠] Z`. -/
theorem tendsto_barycentricQuot_of_froissartDoublet {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    {Z : 𝕜} (hZ : Z ∉ z '' ↑s) (hnum : barycentricNum s z w f Z = 0)
    (hden : barycentricDen s z w Z = 0) (hden' : deriv (barycentricDen s z w) Z ≠ 0) :
    (∀ᶠ y in 𝓝[≠] Z, barycentricDen s z w y ≠ 0) ∧
      Tendsto (barycentricQuot s z w f) (𝓝[≠] Z)
        (𝓝 (deriv (barycentricNum s z w f) Z / deriv (barycentricDen s z w) Z)) := by
  have hN_slope : Tendsto (fun y ↦ barycentricNum s z w f y / (y - Z)) (𝓝[≠] Z)
      (𝓝 (deriv (barycentricNum s z w f) Z)) := by
    have ht := (hasDerivAt_barycentricNum s w f hZ).deriv ▸
      (hasDerivAt_barycentricNum s w f hZ).tendsto_slope
    refine ht.congr' (Eventually.of_forall fun y ↦ ?_)
    rw [slope_def_field, hnum, sub_zero]
  have hD_slope : Tendsto (fun y ↦ barycentricDen s z w y / (y - Z)) (𝓝[≠] Z)
      (𝓝 (deriv (barycentricDen s z w) Z)) := by
    have ht := (hasDerivAt_barycentricDen s w hZ).deriv ▸
      (hasDerivAt_barycentricDen s w hZ).tendsto_slope
    refine ht.congr' (Eventually.of_forall fun y ↦ ?_)
    rw [slope_def_field, hden, sub_zero]
  have hD_slope_ne : ∀ᶠ y in 𝓝[≠] Z, barycentricDen s z w y / (y - Z) ≠ 0 :=
    hD_slope.eventually_ne hden'
  have hD_ne : ∀ᶠ y in 𝓝[≠] Z, barycentricDen s z w y ≠ 0 := by
    filter_upwards [hD_slope_ne, eventually_mem_nhdsWithin] with y hy _ h0
    exact hy (by simp [h0])
  refine ⟨hD_ne, ?_⟩
  refine (hN_slope.div hD_slope hden').congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy_ne
  dsimp only [Pi.div_apply]
  rw [barycentricQuot_def, div_div_div_cancel_right₀ (sub_ne_zero.mpr hy_ne)]

/-- If `barycentricDenPoly s z w ≠ 0`, then any off-node zero `p ∉ z '' s` of `barycentricDen` is
isolated on a punctured neighborhood of `p`. -/
private lemma eventually_barycentricDen_ne_zero_of_denPoly_ne_zero [DecidableEq ι]
    {s : Finset ι} {z w : ι → 𝕜} (hQ : barycentricDenPoly s z w ≠ 0) (p : 𝕜) :
    ∀ᶠ y in 𝓝[≠] p, barycentricDen s z w y ≠ 0 := by
  classical
  have hne : ∀ a ∈ (barycentricDenPoly s z w).roots.toFinset ∪ s.image z,
      ∀ᶠ y in 𝓝[≠] p, y ≠ a := fun a _ ↦ by
    by_cases hpa : p = a
    · subst hpa; exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hpa)
  rw [← Finset.eventually_all] at hne
  filter_upwards [hne] with y hy hden0
  have hy_notMem : y ∉ z '' ↑s := fun ⟨j, hj, hxj⟩ ↦
    hy (z j) (Finset.mem_union_right _ (Finset.mem_image_of_mem z hj)) hxj.symm
  have hQ0 : (barycentricDenPoly s z w).eval y = 0 :=
    (barycentricDenPoly_eval_eq_zero_iff w hy_notMem).mpr hden0
  have hy_root : y ∈ (barycentricDenPoly s z w).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hQ0)
  exact hy y (Finset.mem_union_left _ hy_root) rfl

/-- At an off-node zero `p ∉ z '' s` of `barycentricDen s z w` where `barycentricNum s z w f p ≠ 0`,
assuming `Set.InjOn z s` and some `j₀ ∈ s` with `w j₀ ≠ 0`, `‖barycentricQuot s z w f y‖`
diverges to `atTop` along `𝓝[≠] p`. -/
theorem tendsto_norm_barycentricQuot_atTop_of_den_eq_zero {s : Finset ι} {z w : ι → 𝕜}
    (f : ι → 𝕜) (hz : Set.InjOn z s) {j₀ : ι} (hj₀ : j₀ ∈ s) (hw₀ : w j₀ ≠ 0)
    {p : 𝕜} (hp : p ∉ z '' ↑s) (hden : barycentricDen s z w p = 0)
    (hnum : barycentricNum s z w f p ≠ 0) :
    Tendsto (fun y ↦ ‖barycentricQuot s z w f y‖) (𝓝[≠] p) atTop := by
  classical
  have hQ_ne : barycentricDenPoly s z w ≠ 0 := barycentricDenPoly_ne_zero hz hj₀ hw₀
  have hN_tend : Tendsto (fun y ↦ ‖barycentricNum s z w f y‖) (𝓝[≠] p)
      (𝓝 ‖barycentricNum s z w f p‖) :=
    ((hasDerivAt_barycentricNum s w f hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
  have hD_tend : Tendsto (fun y ↦ ‖barycentricDen s z w y‖) (𝓝[≠] p) (𝓝 0) := by
    simpa [hden] using
      ((hasDerivAt_barycentricDen s w hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
  have hD_pos : ∀ᶠ y in 𝓝[≠] p, 0 < ‖barycentricDen s z w y‖ := by
    filter_upwards [eventually_barycentricDen_ne_zero_of_denPoly_ne_zero hQ_ne p] with y hy
    exact norm_pos_iff.mpr hy
  have hD_inv : Tendsto (fun y ↦ ‖barycentricDen s z w y‖⁻¹) (𝓝[≠] p) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hD_tend, hD_pos⟩)
  have hmul : Tendsto (fun y ↦ ‖barycentricNum s z w f y‖ * ‖barycentricDen s z w y‖⁻¹)
      (𝓝[≠] p) atTop :=
    Tendsto.pos_mul_atTop (norm_pos_iff.mpr hnum) hN_tend hD_inv
  refine hmul.congr fun y ↦ ?_
  rw [barycentricQuot_def, norm_div, div_eq_mul_inv]

end OffNodeCalculus

/-! ### 3. Complex Contour Residues and Weight Normalization -/

section ResiduesAndNorms

variable {ι : Type*}

/-- **Complex contour residue formula**: over `ℂ`, if `p ∉ z '' s` is a simple zero of
`barycentricDen s z w` (`barycentricDen s z w p = 0` and
`deriv (barycentricDen s z w) p ≠ 0`), and `R > 0` is a radius such that `Metric.closedBall p R`
is disjoint from `z '' s` and contains no zero of `barycentricDen s z w` other than `p`, then
`(2 * π * I)⁻¹ * ∮ z in C(p, R), barycentricQuot s z w f z =
  barycentricNum s z w f p / deriv (barycentricDen s z w) p`. -/
theorem circleIntegral_barycentricQuot_of_simpleZero {s : Finset ι} {z w : ι → ℂ} (f : ι → ℂ)
    {p : ℂ} (hp : p ∉ z '' ↑s) (hden : barycentricDen s z w p = 0)
    (hden' : deriv (barycentricDen s z w) p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hclosed_nodes : ∀ y ∈ Metric.closedBall p R, y ∉ z '' ↑s)
    (hclosed_zeros : ∀ y ∈ Metric.closedBall p R, barycentricDen s z w y = 0 → y = p) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ y in C(p, R), barycentricQuot s z w f y =
      barycentricNum s z w f p / deriv (barycentricDen s z w) p := by
  classical
  let g : ℂ → ℂ := fun y ↦
    if y = p then deriv (barycentricDen s z w) p else barycentricDen s z w y / (y - p)
  have hg_diff_ne : ∀ y ∈ Metric.closedBall p R, y ≠ p → DifferentiableAt ℂ g y := by
    intro y hy hyn
    have hy_nodes := hclosed_nodes y hy
    have hev : g =ᶠ[𝓝 y] fun u ↦ barycentricDen s z w u / (u - p) := by
      filter_upwards [isOpen_ne.mem_nhds hyn] with u hun
      simp [g, hun]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hasDerivAt_barycentricDen s w hy_nodes).differentiableAt.div
      ((differentiableAt_id).sub_const p) (sub_ne_zero.mpr hyn)
  have hg_cont_p : ContinuousAt g p := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show g p = deriv (barycentricDen s z w) p by simp [g]]
    have hD_slope : Tendsto (fun y ↦ barycentricDen s z w y / (y - p)) (𝓝[≠] p)
        (𝓝 (deriv (barycentricDen s z w) p)) := by
      have ht := (hasDerivAt_barycentricDen s w hp).deriv ▸
        (hasDerivAt_barycentricDen s w hp).tendsto_slope
      refine ht.congr' (Eventually.of_forall fun y ↦ ?_)
      rw [slope_def_field, hden, sub_zero]
    refine hD_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyp : y ≠ p := hy
    simp [g, hyp]
  have hg_cont : ContinuousOn g (Metric.closedBall p R) := by
    intro y hy
    by_cases hyp : y = p
    · subst hyp; exact hg_cont_p.continuousWithinAt
    · exact (hg_diff_ne y hy hyp).continuousAt.continuousWithinAt
  have hg_nz : ∀ y ∈ Metric.closedBall p R, g y ≠ 0 := by
    intro y hy
    by_cases hyp : y = p
    · subst hyp; simp [g, hden']
    · simp only [g, hyp, ↓reduceIte]
      exact div_ne_zero (fun h0 ↦ hyp (hclosed_zeros y hy h0)) (sub_ne_zero.mpr hyp)
  let h : ℂ → ℂ := fun y ↦ barycentricNum s z w f y / g y
  have hh_cont : ContinuousOn h (Metric.closedBall p R) := by
    have hN_cont : ContinuousOn (barycentricNum s z w f) (Metric.closedBall p R) := fun y hy ↦
      (hasDerivAt_barycentricNum s w f (hclosed_nodes y hy)).continuousAt.continuousWithinAt
    exact hN_cont.div hg_cont hg_nz
  have hh_diff : ∀ y ∈ Metric.ball p R \ ({p} : Set ℂ), DifferentiableAt ℂ h y := by
    intro y hy
    rcases hy with ⟨hy_ball, hy_ne⟩
    have hy_closed := Metric.ball_subset_closedBall hy_ball
    have hN_diff := (hasDerivAt_barycentricNum s w f (hclosed_nodes y hy_closed)).differentiableAt
    exact hN_diff.div (hg_diff_ne y hy_closed hy_ne) (hg_nz y hy_closed)
  have hCauchy : ∮ y in C(p, R), (y - p)⁻¹ • h y =
      (2 * (Real.pi : ℂ) * Complex.I) • h p :=
    Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (Set.countable_singleton p) (Metric.mem_ball_self hR) hh_cont hh_diff
  have hint_eq : (∮ y in C(p, R), barycentricQuot s z w f y) =
      ∮ y in C(p, R), (y - p)⁻¹ • h y := by
    refine circleIntegral.integral_congr hR.le fun y hy ↦ ?_
    have hyp : y ≠ p := fun heq ↦ by
      rw [heq, Metric.mem_sphere, dist_self] at hy; exact hR.ne hy
    simp only [smul_eq_mul, h, g, hyp, ↓reduceIte, barycentricQuot_def]
    have hD_ne : barycentricDen s z w y ≠ 0 := fun h0 ↦
      hyp (hclosed_zeros y (Metric.sphere_subset_closedBall hy) h0)
    have hsub_ne : y - p ≠ 0 := sub_ne_zero.mpr hyp
    field_simp [hD_ne, hsub_ne]
  have hp_eval : h p = barycentricNum s z w f p / deriv (barycentricDen s z w) p := by
    simp [h, g]
  rw [hint_eq, hCauchy, smul_eq_mul, hp_eval, inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- **Unit `ℓ²` weight normalization**: over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), if `j₀ ∈ s` and
`w j₀ ≠ 0`, there exist scaled weights `w'` with `∑ j ∈ s, ‖w' j‖ ^ 2 = 1` preserving
`barycentricQuot`, `barycentricPolyQuot`, and `barycentricRatFunc` as well as nonzero support. -/
theorem exists_barycentric_l2_normalized [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) {j₀ : ι} (hj₀ : j₀ ∈ s) (hw₀ : w j₀ ≠ 0) :
    ∃ w' : ι → 𝕜, (∀ j ∈ s, w j ≠ 0 → w' j ≠ 0) ∧
      (∑ j ∈ s, ‖w' j‖ ^ 2 = 1) ∧
      (∀ x, barycentricQuot s z w' f x = barycentricQuot s z w f x) ∧
      (∀ x, barycentricPolyQuot s z w' f x = barycentricPolyQuot s z w f x) ∧
      barycentricRatFunc s z w' f = barycentricRatFunc s z w f := by
  let S : ℝ := ∑ j ∈ s, ‖w j‖ ^ 2
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hw₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) hj₀)
  let r : ℝ := Real.sqrt S
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
  let c : 𝕜 := ((r⁻¹ : ℝ) : 𝕜)
  have hc_ne : c ≠ 0 := by simpa [c] using inv_ne_zero hr_pos.ne'
  refine ⟨c • w, fun j _ hj ↦ mul_ne_zero hc_ne hj, ?_,
    fun x ↦ barycentricQuot_smul_weights s z hc_ne w f x,
    fun x ↦ barycentricPolyQuot_smul_weights s z hc_ne w f x,
    barycentricRatFunc_smul_weights s z hc_ne w f⟩
  have hnorm_c : ‖c‖ = r⁻¹ := by
    simp only [c, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos)]
  calc
    ∑ j ∈ s, ‖(c • w) j‖ ^ 2
        = ∑ j ∈ s, ‖c‖ ^ 2 * ‖w j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    _ = ‖c‖ ^ 2 * S := (Finset.mul_sum s _ _).symm
    _ = (r ^ 2)⁻¹ * S := by rw [hnorm_c, inv_pow]
    _ = 1 := by rw [Real.sq_sqrt hS_pos.le, inv_mul_cancel₀ hS_pos.ne']

/-- **Unit `ℓ^∞` weight normalization**: over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), if `j₀ ∈ s` and
`w j₀ ≠ 0`, there exist scaled weights `w'` with `s.sup' hs (fun j ↦ ‖w' j‖) = 1` preserving
`barycentricQuot`, `barycentricPolyQuot`, and `barycentricRatFunc` as well as nonzero support. -/
theorem exists_barycentric_lInf_normalized [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜] {s : Finset ι}
    (hs : s.Nonempty) {z w : ι → 𝕜} (f : ι → 𝕜) {j₀ : ι} (hj₀ : j₀ ∈ s) (hw₀ : w j₀ ≠ 0) :
    ∃ w' : ι → 𝕜, (∀ j ∈ s, w j ≠ 0 → w' j ≠ 0) ∧
      (s.sup' hs (fun j ↦ ‖w' j‖) = 1) ∧
      (∀ x, barycentricQuot s z w' f x = barycentricQuot s z w f x) ∧
      (∀ x, barycentricPolyQuot s z w' f x = barycentricPolyQuot s z w f x) ∧
      barycentricRatFunc s z w' f = barycentricRatFunc s z w f := by
  let M : ℝ := s.sup' hs fun j ↦ ‖w j‖
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (norm_pos_iff.mpr hw₀) (Finset.le_sup' (fun j ↦ ‖w j‖) hj₀)
  let c : 𝕜 := ((M⁻¹ : ℝ) : 𝕜)
  have hc_ne : c ≠ 0 := by simpa [c] using inv_ne_zero hM_pos.ne'
  refine ⟨c • w, fun j _ hj ↦ mul_ne_zero hc_ne hj, ?_,
    fun x ↦ barycentricQuot_smul_weights s z hc_ne w f x,
    fun x ↦ barycentricPolyQuot_smul_weights s z hc_ne w f x,
    barycentricRatFunc_smul_weights s z hc_ne w f⟩
  have hnorm_c : ‖c‖ = M⁻¹ := by
    simp only [c, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hM_pos)]
  obtain ⟨j_max, hj_max, hM_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ ‖w j‖)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun j hj ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_c, inv_mul_le_one₀ hM_pos]
    exact Finset.le_sup' (fun k ↦ ‖w k‖) hj
  · calc
      1 = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
      _ = M⁻¹ * ‖w j_max‖ := congrArg (M⁻¹ * ·) hM_eq
      _ = ‖c‖ * ‖w j_max‖ := by rw [hnorm_c]
      _ = ‖(c • w) j_max‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ s.sup' hs (fun j ↦ ‖(c • w) j‖) := Finset.le_sup' (fun j ↦ ‖(c • w) j‖) hj_max

end ResiduesAndNorms

/-! ### 4. Real Pole Existence and Sign Separation -/

section RealPoles

/-- **Real pole existence for odd denominator degree**: over `ℝ`, if `p, q : Polynomial ℝ` are
coprime (`IsCoprime p q`) and `Odd q.natDegree`, then there exists a real root `x : ℝ` of `q` with
`p.eval x ≠ 0`, and consequently `Tendsto (fun y ↦ |p.eval y / q.eval y|) (𝓝[≠] x) atTop`. -/
theorem exists_real_pole_of_odd_natDegree {p q : Polynomial ℝ} (hcop : IsCoprime p q)
    (hodd : Odd q.natDegree) :
    ∃ x : ℝ, q.eval x = 0 ∧ p.eval x ≠ 0 ∧
      Tendsto (fun y ↦ |p.eval y / q.eval y|) (𝓝[≠] x) atTop := by
  classical
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  have hqx : q.eval x = 0 := hx
  have hpx : p.eval x ≠ 0 := by
    intro hp0
    obtain ⟨a, b, hab⟩ := hcop
    have heval := congrArg (Polynomial.eval x) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hp0, hqx,
      mul_zero, add_zero] at heval
    exact zero_ne_one heval
  have hq_ne : q ≠ 0 := by
    intro hq0; subst hq0; simp at hodd
  refine ⟨x, hqx, hpx, ?_⟩
  have hp_tend : Tendsto (fun y ↦ |p.eval y|) (𝓝[≠] x) (𝓝 |p.eval x|) :=
    (p.continuous.tendsto x).mono_left nhdsWithin_le_nhds |>.abs
  have hq_tend : Tendsto (fun y ↦ |q.eval y|) (𝓝[≠] x) (𝓝 0) := by
    simpa [hqx] using (q.continuous.tendsto x).mono_left nhdsWithin_le_nhds |>.abs
  have hq_pos : ∀ᶠ y in 𝓝[≠] x, 0 < |q.eval y| := by
    have hne : ∀ a ∈ q.roots.toFinset, ∀ᶠ y in 𝓝[≠] x, y ≠ a := fun a _ ↦ by
      by_cases hxa : x = a
      · subst hxa; exact self_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hxa)
    rw [← Finset.eventually_all] at hne
    filter_upwards [hne] with y hy
    exact abs_pos.mpr fun hqy ↦
      hy y (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hqy)) rfl
  have hq_inv : Tendsto (fun y ↦ |q.eval y|⁻¹) (𝓝[≠] x) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hq_tend, hq_pos⟩)
  have hmul := Tendsto.pos_mul_atTop (abs_pos.mpr hpx) hp_tend hq_inv
  refine hmul.congr fun y ↦ ?_
  rw [abs_div, div_eq_mul_inv]

/-- **Real pole separation between adjacent same-sign real weights**: given `n + 2` strictly
increasing real nodes `z : Fin (n + 2) → ℝ` (`StrictMono z`) and real weights `w : Fin (n + 2) → ℝ`,
if `k : Fin (n + 1)` satisfies `0 < w k.castSucc * w k.succ`, then there exists a real pole
`x ∈ Set.Ioo (z k.castSucc) (z k.succ)` where `barycentricDen Finset.univ z w x = 0`. -/
theorem exists_barycentricDen_eq_zero_between {n : ℕ} {z : Fin (n + 2) → ℝ}
    (hz : StrictMono z) (w : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    (hw : 0 < w k.castSucc * w k.succ) :
    ∃ x ∈ Set.Ioo (z k.castSucc) (z k.succ), barycentricDen Finset.univ z w x = 0 := by
  let Q : Polynomial ℝ := barycentricDenPoly Finset.univ z w
  have hQ_cast : Q.eval (z k.castSucc) =
      w k.castSucc * ∏ j ∈ Finset.univ.erase k.castSucc, (z k.castSucc - z j) :=
    barycentricDenPoly_eval_node z w (Finset.mem_univ k.castSucc)
  have hQ_succ : Q.eval (z k.succ) =
      w k.succ * ∏ j ∈ Finset.univ.erase k.succ, (z k.succ - z j) :=
    barycentricDenPoly_eval_node z w (Finset.mem_univ k.succ)
  have hprod_opp :
      (∏ j ∈ Finset.univ.erase k.castSucc, (z k.castSucc - z j)) *
        (∏ j ∈ Finset.univ.erase k.succ, (z k.succ - z j)) < 0 := by
    let S_both := (Finset.univ.erase k.castSucc).erase k.succ
    have hk_lt : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have h1 : k.succ ∈ (Finset.univ : Finset (Fin (n + 2))).erase k.castSucc :=
      Finset.mem_erase.mpr ⟨hk_lt.ne', Finset.mem_univ _⟩
    have h2 : k.castSucc ∈ (Finset.univ : Finset (Fin (n + 2))).erase k.succ :=
      Finset.mem_erase.mpr ⟨hk_lt.ne, Finset.mem_univ _⟩
    have hS2 : (Finset.univ.erase k.succ).erase k.castSucc = S_both :=
      Finset.erase_right_comm
    rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2, hS2]
    have hneg_pair : (z k.castSucc - z k.succ) * (z k.succ - z k.castSucc) < 0 := by
      have hlt : z k.castSucc < z k.succ := hz hk_lt
      nlinarith
    have hprod_pos :
        0 < (∏ j ∈ S_both, (z k.castSucc - z j)) * (∏ j ∈ S_both, (z k.succ - z j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun j hj ↦ ?_
      have hj_ne1 : j ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj_ne2 : j ≠ k.succ := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hj_ne1 with hj_lt | hj_gt
      · have hj_lt_succ : j < k.succ := hj_lt.trans hk_lt
        exact mul_pos (sub_pos.mpr (hz hj_lt)) (sub_pos.mpr (hz hj_lt_succ))
      · have hk_succ_lt : k.succ < j := by
          have : (k : ℕ) < (j : ℕ) := hj_gt
          exact lt_of_le_of_ne (Nat.succ_le_of_lt this) hj_ne2.symm
        exact mul_pos_of_neg_of_neg (sub_neg.mpr (hz hj_gt)) (sub_neg.mpr (hz hk_succ_lt))
    calc
      (z k.castSucc - z k.succ) * (∏ j ∈ S_both, (z k.castSucc - z j)) *
          ((z k.succ - z k.castSucc) * (∏ j ∈ S_both, (z k.succ - z j)))
          = ((z k.castSucc - z k.succ) * (z k.succ - z k.castSucc)) *
              ((∏ j ∈ S_both, (z k.castSucc - z j)) * (∏ j ∈ S_both, (z k.succ - z j))) := by
            ring
      _ < 0 := mul_neg_of_neg_of_pos hneg_pair hprod_pos
  have hQ_opp : Q.eval (z k.castSucc) * Q.eval (z k.succ) < 0 := by
    rw [hQ_cast, hQ_succ]
    calc
      w k.castSucc * (∏ j ∈ Finset.univ.erase k.castSucc, (z k.castSucc - z j)) *
          (w k.succ * (∏ j ∈ Finset.univ.erase k.succ, (z k.succ - z j)))
          = (w k.castSucc * w k.succ) *
              ((∏ j ∈ Finset.univ.erase k.castSucc, (z k.castSucc - z j)) *
                (∏ j ∈ Finset.univ.erase k.succ, (z k.succ - z j))) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hw hprod_opp
  have hk_lt : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hle : z k.castSucc ≤ z k.succ := (hz hk_lt).le
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Q.eval (z k.castSucc)) (Q.eval (z k.succ)) ∪
      Set.Icc (Q.eval (z k.succ)) (Q.eval (z k.castSucc)) := by
    rcases lt_trichotomy (Q.eval (z k.castSucc)) 0 with ha | ha | ha
    · have hb : 0 < Q.eval (z k.succ) := by nlinarith
      exact Or.inl ⟨ha.le, hb.le⟩
    · simp [ha] at hQ_opp
    · have hb : Q.eval (z k.succ) < 0 := by nlinarith
      exact Or.inr ⟨hb.le, ha.le⟩
  have hivt : ∃ x ∈ Set.Icc (z k.castSucc) (z k.succ), Q.eval x = 0 := by
    rcases h0_mem with h0 | h0
    · exact intermediate_value_Icc hle Q.continuous.continuousOn h0
    · exact intermediate_value_Icc' hle Q.continuous.continuousOn h0
  obtain ⟨x, hx_Icc, hx_root⟩ := hivt
  have hx_ne1 : x ≠ z k.castSucc := fun heq ↦ by
    rw [heq] at hx_root; simp [hx_root] at hQ_opp
  have hx_ne2 : x ≠ z k.succ := fun heq ↦ by
    rw [heq] at hx_root; simp [hx_root] at hQ_opp
  have hx_Ioo : x ∈ Set.Ioo (z k.castSucc) (z k.succ) :=
    ⟨lt_of_le_of_ne hx_Icc.1 hx_ne1.symm, lt_of_le_of_ne hx_Icc.2 hx_ne2⟩
  have hx_notMem : x ∉ z '' (Finset.univ : Finset (Fin (n + 2))) := by
    rintro ⟨j, -, rfl⟩
    rcases le_or_gt j k.castSucc with hj | hj
    · exact not_lt_of_ge (hz.monotone hj) hx_Ioo.1
    · have hk_succ_le : k.succ ≤ j := Nat.succ_le_of_lt hj
      exact not_lt_of_ge (hz.monotone hk_succ_le) hx_Ioo.2
  refine ⟨x, hx_Ioo, ?_⟩
  exact (barycentricDenPoly_eval_eq_zero_iff w hx_notMem).mp hx_root

end RealPoles

end PaperLib.NumericalAnalysis
