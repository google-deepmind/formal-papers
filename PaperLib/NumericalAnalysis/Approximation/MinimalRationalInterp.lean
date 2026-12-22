module

public import PaperLib.NumericalAnalysis.Approximation.BarycentricRational
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Basic
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Calculus
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial

/-!
# Barycentric Rational and Minimal Rational Interpolation in Normed and Hilbert Spaces

This module extends `PaperLib.NumericalAnalysis.Approximation.Barycentric.Basic`,
`PaperLib.NumericalAnalysis.Approximation.Barycentric.Calculus`, and
`PaperLib.NumericalAnalysis.Approximation.BarycentricRational` to vector-valued barycentric
rational interpolation over a complex normed space `E` and minimal rational interpolation (MRI)
over a complex inner product space `E`:

1. **Vector-valued barycentric rational representation**: cleared and un-cleared barycentric
   numerators `barycentricClearedNum` and `barycentricRationalNum`, the globally defined
   interpolant `barycentricRationalInterp` dividing by the upstream scalar polynomial
   `PaperLib.NumericalAnalysis.barycentricDenPoly Finset.univ z q`, nodal-product identities off
   `Set.range z` bridging to `PaperLib.NumericalAnalysis.barycentricDen Finset.univ z q`, exact
   nodal interpolation, weight-scaling invariance, constant reproduction, and asymptotic behavior
   on `Bornology.cobounded ℂ`.
2. **Arrowhead companion poles, blow-up, Laurent expansion, and residues**: finite root count
   `≤ S - 1` of `barycentricDenPoly` via `RatFunc.barycentricPencilE` and
   `RatFunc.barycentricPencilB`, sharp pole blow-up characterization off `Set.range z`,
   non-vanishing of `barycentricRationalNum` for linearly independent samples, an explicit `S = 2`
   Froissart doublet witness using `RatFunc.barycentricPencilE`/`B`, the general order-`N`
   Laurent principal-part expansion at any root of `barycentricDenPoly` of multiplicity `N > 0`,
   and the simple-pole residue limit reusing `PaperLib.NumericalAnalysis.hasDerivAt_barycentricDen`
   and `PaperLib.NumericalAnalysis.deriv_barycentricDen`.
3. **Minimal rational interpolation (Gramian, Rayleigh quotient, and unit-norm)**: quadratic-form
   representation via the sample Gramian `G_{ij} = ⟪u_i, u_j⟫`, closed-form optimal weights
   `(1ᴴ G⁻¹ 1)⁻¹ G⁻¹ 1` minimizing `‖∑_j q_j u_j‖²` subject to `∑_j q_j = 1` when `G` is
   positive definite, equivalence with minimizing the scale-invariant Rayleigh quotient
   `‖∑_j q'_j u_j‖² / ‖∑_j q'_j‖²`, a two-node positive-definite witness, and existence and
   optimality of a minimal unit-norm eigenvector under `∑_j ‖q_j‖² = 1`.

## Main declarations

* `PaperLib.NumericalAnalysis.barycentricClearedNum`,
  `PaperLib.NumericalAnalysis.barycentricRationalNum`,
  `PaperLib.NumericalAnalysis.barycentricRationalInterp`: cleared and un-cleared vector-valued
  barycentric rational interpolant expressions over `E` paired with
  `PaperLib.NumericalAnalysis.barycentricDenPoly`.
* `PaperLib.NumericalAnalysis.barycentricClearedNum_eq_nodalProd_smul_barycentricRationalNum`,
  `PaperLib.NumericalAnalysis.barycentricRationalInterp_eq_barycentricRationalNum_div_den`,
  `PaperLib.NumericalAnalysis.barycentricRationalInterp_apply_node`,
  `PaperLib.NumericalAnalysis.barycentricRationalInterp_smul_weights`,
  `PaperLib.NumericalAnalysis.barycentricRationalInterp_const`,
  `PaperLib.NumericalAnalysis.tendsto_barycentricRationalInterp_cobounded`: nodal-product bridge,
  exact nodal interpolation, weight rescaling, constant reproduction, and limit at infinity.
* `PaperLib.NumericalAnalysis.finite_barycentricDenPoly_roots`,
  `PaperLib.NumericalAnalysis.ncard_barycentricDenPoly_roots_le`,
  `PaperLib.NumericalAnalysis.tendsto_norm_barycentricRationalInterp_atTop_iff`,
  `PaperLib.NumericalAnalysis.barycentricRationalNum_ne_zero_of_linearIndependent`,
  `PaperLib.NumericalAnalysis.barycentricClearedNum_ne_zero_of_linearIndependent`: pole eigenvalue
  bound, pole blow-up criterion, and linear-independence nonvanishing.
* `PaperLib.NumericalAnalysis.exists_laurent_barycentricRationalInterp`,
  `PaperLib.NumericalAnalysis.tendsto_sub_smul_barycentricRationalInterp`: general order-`N`
  Laurent principal-part expansion and simple-pole residue theorem.
* `PaperLib.NumericalAnalysis.sampleGramian`,
  `PaperLib.NumericalAnalysis.isHermitian_sampleGramian`,
  `PaperLib.NumericalAnalysis.star_dotProduct_sampleGramian_mulVec`,
  `PaperLib.NumericalAnalysis.norm_sum_smul_sq_eq_gramian`,
  `PaperLib.NumericalAnalysis.gramianMriWeights`,
  `PaperLib.NumericalAnalysis.gramianMriWeights_sum_eq_one`,
  `PaperLib.NumericalAnalysis.gramianMriWeights_optimal`,
  `PaperLib.NumericalAnalysis.norm_sum_smul_div_sq_eq`,
  `PaperLib.NumericalAnalysis.gramianMriWeights_rayleigh_optimal`,
  `PaperLib.NumericalAnalysis.unitNormMri_optimal`,
  `PaperLib.NumericalAnalysis.exists_unitNormMri_eigenvector`: Gramian, Rayleigh-quotient, and
  unit-norm minimal rational interpolation.

## References

* Davide Pradovera, *Adaptive approximation of nonlinear eigenproblems by minimal rational
  interpolation*, arXiv:2209.13205 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Matrix
open scoped BigOperators ComplexOrder Polynomial

namespace PaperLib.NumericalAnalysis

private lemma continuous_sum_fin {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_fin {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum_fin {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_fin {ι α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BarycentricRepresentation

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The cleared barycentric numerator `∑ j, (q j * ∏ j' ≠ j, (x - z j')) • u j` in `E`. -/
def barycentricClearedNum (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ) (x : ℂ) : E :=
  ∑ j : Fin S, (q j * ∏ j' ∈ Finset.univ.erase j, (x - z j')) • u j

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricClearedNum`. -/
theorem barycentricClearedNum_def (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ) (x : ℂ) :
    barycentricClearedNum z u q x =
      ∑ j : Fin S, (q j * ∏ j' ∈ Finset.univ.erase j, (x - z j')) • u j := by
  rw [barycentricClearedNum.eq_def]

@[simp, grind =]
theorem barycentricClearedNum_zero_weights (z : Fin S → ℂ) (u : Fin S → E) (x : ℂ) :
    barycentricClearedNum z u 0 x = 0 := by simp [barycentricClearedNum_def]

@[simp, grind =]
theorem barycentricClearedNum_zero_values (z : Fin S → ℂ) (q : Fin S → ℂ) (x : ℂ) :
    barycentricClearedNum z (0 : Fin S → E) q x = 0 := by simp [barycentricClearedNum_def]

/-- The cleared barycentric numerator is continuous on `ℂ`. -/
theorem continuous_barycentricClearedNum (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ) :
    Continuous (barycentricClearedNum z u q) := by
  have hfun : barycentricClearedNum z u q =
      fun x ↦ ∑ j : Fin S, (q j * ∏ j' ∈ Finset.univ.erase j, (x - z j')) • u j :=
    funext (barycentricClearedNum_def z u q)
  rw [hfun]
  exact continuous_sum_fin Finset.univ fun _ _ ↦ Continuous.smul
    (continuous_const.mul (continuous_prod_fin _ fun _ _ ↦ continuous_id.sub continuous_const))
    continuous_const

/-- The un-cleared barycentric numerator `∑ j, (q j / (x - z j)) • u j` in `E`. -/
noncomputable def barycentricRationalNum (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ)
    (x : ℂ) : E :=
  ∑ j : Fin S, (q j / (x - z j)) • u j

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricRationalNum`. -/
theorem barycentricRationalNum_def (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ) (x : ℂ) :
    barycentricRationalNum z u q x = ∑ j : Fin S, (q j / (x - z j)) • u j := by
  rw [barycentricRationalNum.eq_def]

@[simp, grind =]
theorem barycentricRationalNum_zero_weights (z : Fin S → ℂ) (u : Fin S → E) (x : ℂ) :
    barycentricRationalNum z u 0 x = 0 := by simp [barycentricRationalNum_def]

@[simp, grind =]
theorem barycentricRationalNum_zero_values (z : Fin S → ℂ) (q : Fin S → ℂ) (x : ℂ) :
    barycentricRationalNum z (0 : Fin S → E) q x = 0 := by simp [barycentricRationalNum_def]

/-- The barycentric rational interpolant
`((barycentricDenPoly Finset.univ z q).eval x)⁻¹ • barycentricClearedNum z u q x`, extending
`(barycentricDen Finset.univ z q x)⁻¹ • barycentricRationalNum z u q x` across removable
singularities at the interpolation nodes. -/
noncomputable def barycentricRationalInterp (z : Fin S → ℂ) (u : Fin S → E)
    (q : Fin S → ℂ) (x : ℂ) : E :=
  ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ • barycentricClearedNum z u q x

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricRationalInterp`. -/
theorem barycentricRationalInterp_def (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ)
    (x : ℂ) :
    barycentricRationalInterp z u q x =
      ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ • barycentricClearedNum z u q x := by
  rw [barycentricRationalInterp.eq_def]

@[simp, grind =]
theorem barycentricRationalInterp_zero_weights (z : Fin S → ℂ) (u : Fin S → E) (x : ℂ) :
    barycentricRationalInterp z u 0 x = 0 := by simp [barycentricRationalInterp_def]

@[simp, grind =]
theorem barycentricRationalInterp_zero_values (z : Fin S → ℂ) (q : Fin S → ℂ) (x : ℂ) :
    barycentricRationalInterp z (0 : Fin S → E) q x = 0 := by simp [barycentricRationalInterp_def]

private lemma notMem_image_univ {z : Fin S → ℂ} {x : ℂ} (hx : x ∉ Set.range z) :
    x ∉ z '' (Finset.univ : Finset (Fin S)) := by
  simpa using hx

private lemma sub_node_ne_zero {z : Fin S → ℂ} {x : ℂ} (hx : x ∉ Set.range z) (j : Fin S) :
    x - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨j, h.symm⟩

private lemma continuousAt_barycentricRationalNum {z : Fin S → ℂ} (u : Fin S → E) (q : Fin S → ℂ)
    {x : ℂ} (hx : x ∉ Set.range z) : ContinuousAt (barycentricRationalNum z u q) x := by
  have hfun : barycentricRationalNum z u q = fun y ↦ ∑ j : Fin S, (q j / (y - z j)) • u j :=
    funext (barycentricRationalNum_def z u q)
  rw [hfun]
  exact continuousAt_sum_fin Finset.univ fun j _ ↦ ContinuousAt.smul
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_node_ne_zero hx j))
    continuousAt_const

/-- Away from `Set.range z`, `barycentricClearedNum z u q x` equals the nodal polynomial
`(barycentricNodeProd Finset.univ z).eval x` scaling `barycentricRationalNum z u q x`. -/
theorem barycentricClearedNum_eq_nodalProd_smul_barycentricRationalNum {z : Fin S → ℂ}
    (u : Fin S → E) (q : Fin S → ℂ) {x : ℂ} (hx : x ∉ Set.range z) :
    barycentricClearedNum z u q x =
      (barycentricNodeProd Finset.univ z).eval x • barycentricRationalNum z u q x := by
  rw [barycentricClearedNum_def, barycentricRationalNum_def, barycentricNodeProd_eval,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_smul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1; have hne := sub_node_ne_zero hx j; field_simp [hne]

/-- Away from `Set.range z`, `barycentricRationalInterp z u q x` equals the un-cleared ratio
`(barycentricDen Finset.univ z q x)⁻¹ • barycentricRationalNum z u q x`. -/
theorem barycentricRationalInterp_eq_barycentricRationalNum_div_den {z : Fin S → ℂ}
    (u : Fin S → E) (q : Fin S → ℂ) {x : ℂ} (hx : x ∉ Set.range z) :
    barycentricRationalInterp z u q x =
      (barycentricDen Finset.univ z q x)⁻¹ • barycentricRationalNum z u q x := by
  have hx' := notMem_image_univ hx
  rw [barycentricRationalInterp_def, barycentricDenPoly_eval_eq_mul q hx',
    barycentricClearedNum_eq_nodalProd_smul_barycentricRationalNum u q hx,
    _root_.mul_inv_rev, mul_smul,
    inv_smul_smul₀ (barycentricNodeProd_eval_ne_zero hx')]

private lemma prod_erase_node_eq_zero {j k : Fin S} (hjk : j ≠ k) (z : Fin S → ℂ) :
    (∏ j' ∈ Finset.univ.erase j, (z k - z j')) = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self (z k))

private lemma barycentricClearedNum_apply_node (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ)
    (k : Fin S) :
    barycentricClearedNum z u q (z k) =
      (q k * ∏ j' ∈ Finset.univ.erase k, (z k - z j')) • u k := by
  rw [barycentricClearedNum_def]
  exact Finset.sum_eq_single k (fun j _ hjk ↦ by simp [prod_erase_node_eq_zero hjk z])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)

/-- **Exact nodal interpolation**: for pairwise distinct nodes `z` and any node `z k` with
nonzero weight `q k ≠ 0`, `barycentricRationalInterp z u q (z k) = u k`. -/
theorem barycentricRationalInterp_apply_node {z : Fin S → ℂ} (hz : Function.Injective z)
    (u : Fin S → E) {q : Fin S → ℂ} {k : Fin S} (hqk : q k ≠ 0) :
    barycentricRationalInterp z u q (z k) = u k := by
  rw [barycentricRationalInterp_def, barycentricClearedNum_apply_node,
    barycentricDenPoly_eval_node z q (Finset.mem_univ k)]
  have hprod : (∏ j' ∈ Finset.univ.erase k, (z k - z j')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j' hj' ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj').1 (hz h).symm
  exact inv_smul_smul₀ (mul_ne_zero hqk hprod) (u k)

/-- Nonzero uniform rescaling of the barycentric weights leaves `barycentricRationalInterp`
unchanged. -/
theorem barycentricRationalInterp_smul_weights (z : Fin S → ℂ) (u : Fin S → E) (q : Fin S → ℂ)
    {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    barycentricRationalInterp z u (c • q) x = barycentricRationalInterp z u q x := by
  have hnum : barycentricClearedNum z u (c • q) x = c • barycentricClearedNum z u q x := by
    rw [barycentricClearedNum_def, barycentricClearedNum_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc, mul_smul]
  have hden : (barycentricDenPoly Finset.univ z (c • q)).eval x =
      c * (barycentricDenPoly Finset.univ z q).eval x := by
    rw [barycentricDenPoly_smul_weights, Polynomial.eval_mul, Polynomial.eval_C]
  rw [barycentricRationalInterp_def, barycentricRationalInterp_def, hnum, hden,
    _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hc]

/-- If all sample values equal a constant `c : E` and `(barycentricDenPoly Finset.univ z q).eval x
≠ 0`, then `barycentricRationalInterp` reproduces `c`. -/
theorem barycentricRationalInterp_const (z : Fin S → ℂ) (q : Fin S → ℂ) (c : E) {x : ℂ}
    (hden : (barycentricDenPoly Finset.univ z q).eval x ≠ 0) :
    barycentricRationalInterp z (fun _ ↦ c) q x = c := by
  have hnum : barycentricClearedNum z (fun _ ↦ c) q x =
      (barycentricDenPoly Finset.univ z q).eval x • c := by
    rw [barycentricClearedNum_def, ← Finset.sum_smul, barycentricDenPoly_def,
      Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    exact (Lagrange.eval_nodal (s := Finset.univ.erase j) (v := z) (x := x)).symm
  rw [barycentricRationalInterp_def, hnum, inv_smul_smul₀ hden]

private lemma tendsto_inv_cobounded_nhds_zero :
    Tendsto (fun x : ℂ ↦ x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Filter.mem_cocompact.mpr
    ⟨Metric.closedBall (0 : ℂ) ε⁻¹, ProperSpace.isCompact_closedBall 0 ε⁻¹, Set.Subset.refl _⟩]
    with x hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [dist_zero_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hε hx

/-- **Asymptotic limit at infinity**: whenever `∑ j, q j ≠ 0`, `barycentricRationalInterp z u q`
converges along `Bornology.cobounded ℂ` to `(∑ j, q j)⁻¹ • ∑ j, q j • u j`. -/
theorem tendsto_barycentricRationalInterp_cobounded (z : Fin S → ℂ) (u : Fin S → E)
    {q : Fin S → ℂ} (hsum : ∑ j : Fin S, q j ≠ 0) :
    Tendsto (barycentricRationalInterp z u q) (Bornology.cobounded ℂ)
      (𝓝 ((∑ j : Fin S, q j)⁻¹ • ∑ j : Fin S, q j • u j)) := by
  rw [Metric.cobounded_eq_cocompact]
  have hinv0 : Tendsto (fun x : ℂ ↦ x⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa [Metric.cobounded_eq_cocompact] using tendsto_inv_cobounded_nhds_zero
  have hterm : ∀ j : Fin S,
      Tendsto (fun x : ℂ ↦ x * (q j / (x - z j))) (cocompact ℂ) (𝓝 (q j)) := by
    intro j
    have hlim : Tendsto (fun x : ℂ ↦ q j * (1 - z j * x⁻¹)⁻¹) (cocompact ℂ)
        (𝓝 (q j * (1 - z j * 0)⁻¹)) :=
      tendsto_const_nhds.mul (Tendsto.inv₀
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv0)) (by norm_num))
    rw [mul_zero, sub_zero, inv_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.mem_cocompact.mpr
      ⟨({0, z j} : Set ℂ), (Set.toFinite _).isCompact, Set.Subset.refl _⟩] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hxz : x - z j ≠ 0 := sub_ne_zero.mpr hx.2; field_simp [hx.1, hxz]
  have hden : Tendsto (fun x : ℂ ↦ x * barycentricDen Finset.univ z q x) (cocompact ℂ)
      (𝓝 (∑ j : Fin S, q j)) :=
    (tendsto_sum_fin Finset.univ fun j _ ↦ hterm j).congr fun x ↦ by
      rw [barycentricDen_def, Finset.mul_sum]
  have hnum : Tendsto (fun x : ℂ ↦ x • barycentricRationalNum z u q x) (cocompact ℂ)
      (𝓝 (∑ j : Fin S, q j • u j)) :=
    (tendsto_sum_fin Finset.univ fun j _ ↦ (hterm j).smul_const (u j)).congr fun x ↦ by
      rw [barycentricRationalNum_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
  refine ((hden.inv₀ hsum).smul hnum).congr' ?_
  filter_upwards [Filter.mem_cocompact.mpr
    ⟨insert (0 : ℂ) (Set.range z), (Set.Finite.insert 0 (Set.finite_range z)).isCompact,
      Set.Subset.refl _⟩] with x hx
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hx
  rw [barycentricRationalInterp_eq_barycentricRationalNum_div_den u q hx.2, _root_.mul_inv_rev,
    mul_smul, inv_smul_smul₀ hx.1]

end BarycentricRepresentation

section ArrowheadPolesAndLaurent

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma barycentricDenPoly_ne_zero_of_exists {z q : Fin S → ℂ} (hz : Function.Injective z)
    (hq : ∃ j, q j ≠ 0) : barycentricDenPoly Finset.univ z q ≠ 0 := by
  obtain ⟨k, hqk⟩ := hq
  exact barycentricDenPoly_ne_zero (Set.injOn_of_injective hz) (Finset.mem_univ k) hqk

/-- For pairwise distinct nodes `z` and not-all-zero weights `q`, the set of finite eigenvalues
of the arrowhead companion pencil `(RatFunc.barycentricPencilE z q, RatFunc.barycentricPencilB)`
(equivalently roots of `barycentricDenPoly Finset.univ z q`) is finite. -/
theorem finite_barycentricDenPoly_roots {z q : Fin S → ℂ} (hz : Function.Injective z)
    (hq : ∃ j, q j ≠ 0) :
    {lam : ℂ | (barycentricDenPoly Finset.univ z q).eval lam = 0}.Finite := by
  have hne := barycentricDenPoly_ne_zero_of_exists hz hq
  refine ((barycentricDenPoly Finset.univ z q).roots.toFinset.finite_toSet).subset fun lam hlam ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  exact hlam

/-- For pairwise distinct nodes `z` and not-all-zero weights `q`, the arrowhead companion pencil
has at most `S - 1` distinct finite eigenvalues. -/
theorem ncard_barycentricDenPoly_roots_le {z q : Fin S → ℂ} (hz : Function.Injective z)
    (hq : ∃ j, q j ≠ 0) :
    {lam : ℂ | (barycentricDenPoly Finset.univ z q).eval lam = 0}.ncard ≤ S - 1 := by
  have hne := barycentricDenPoly_ne_zero_of_exists hz hq
  obtain ⟨k₀, _⟩ := hq
  have hs_ne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  have hdeg_lt : (barycentricDenPoly Finset.univ z q).natDegree < S := by
    simpa using barycentricDenPoly_natDegree_lt hs_ne z q
  have hsub : {lam : ℂ | (barycentricDenPoly Finset.univ z q).eval lam = 0} ⊆
      ((barycentricDenPoly Finset.univ z q).roots.toFinset : Set ℂ) := by
    intro lam hlam
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hlam
  calc
    {lam : ℂ | (barycentricDenPoly Finset.univ z q).eval lam = 0}.ncard
      ≤ ((barycentricDenPoly Finset.univ z q).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (barycentricDenPoly Finset.univ z q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (barycentricDenPoly Finset.univ z q).roots := Multiset.toFinset_card_le _
    _ ≤ (barycentricDenPoly Finset.univ z q).natDegree := Polynomial.card_roots' _
    _ ≤ S - 1 := Nat.le_pred_of_lt hdeg_lt

/-- **Pole blow-up criterion**: for pairwise distinct nodes `z` and any point `lam ∉ Set.range z`
at which `barycentricRationalNum z u q lam ≠ 0`, `‖barycentricRationalInterp z u q x‖ → ∞` as
`x → lam` (`x ≠ lam`) if and only if `(barycentricDenPoly Finset.univ z q).eval lam = 0`
(equivalently `lam` is a generalized eigenvalue of
`(RatFunc.barycentricPencilE z q, RatFunc.barycentricPencilB)`). -/
theorem tendsto_norm_barycentricRationalInterp_atTop_iff {z : Fin S → ℂ} {u : Fin S → E}
    {q : Fin S → ℂ} (hz : Function.Injective z) {lam : ℂ} (hlam : lam ∉ Set.range z)
    (hnum : barycentricRationalNum z u q lam ≠ 0) :
    Tendsto (fun x ↦ ‖barycentricRationalInterp z u q x‖) (𝓝[≠] lam) Filter.atTop ↔
      (barycentricDenPoly Finset.univ z q).eval lam = 0 := by
  constructor
  · intro htop; by_contra hden
    have hcont : ContinuousAt (fun x ↦ ‖barycentricRationalInterp z u q x‖) lam := by
      have hfun : barycentricRationalInterp z u q =
          fun x ↦ ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ •
            barycentricClearedNum z u q x := funext (barycentricRationalInterp_def z u q)
      rw [hfun]
      exact ContinuousAt.norm (ContinuousAt.smul
        ((barycentricDenPoly Finset.univ z q).continuous.continuousAt.inv₀ hden)
        (continuous_barycentricClearedNum z u q).continuousAt)
    exact not_tendsto_atTop_of_tendsto_nhds (hcont.tendsto.mono_left nhdsWithin_le_nhds) htop
  · intro hden
    have hq : ∃ j, q j ≠ 0 := by
      by_contra hq0; push Not at hq0; have hqeq : q = 0 := funext hq0; subst hqeq; simp at hnum
    have hfin := finite_barycentricDenPoly_roots hz hq
    have hev_ne : ∀ᶠ x in 𝓝[≠] lam, (barycentricDenPoly Finset.univ z q).eval x ≠ 0 := by
      have hopen : IsOpen ({x : ℂ | (barycentricDenPoly Finset.univ z q).eval x = 0} \ {lam})ᶜ :=
        hfin.sdiff.isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
        with x hx hxlam
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        not_and] at hx
      exact fun h0 ↦ hx h0 hxlam
    have hlam' := notMem_image_univ hlam
    have hden0 : barycentricDen Finset.univ z q lam = 0 :=
      (barycentricDenPoly_eval_eq_zero_iff q hlam').mp hden
    have hopenz : IsOpen (Set.range z)ᶜ := (Set.finite_range z).isClosed.isOpen_compl
    have hden_nhds : Tendsto (fun x ↦ ‖barycentricDen Finset.univ z q x‖) (𝓝[≠] lam) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : ‖barycentricDen Finset.univ z q lam‖ = 0 := by rw [hden0, norm_zero]
        rw [← h0]
        exact ((hasDerivAt_barycentricDen Finset.univ q hlam').continuousAt.norm.tendsto).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [hev_ne, nhdsWithin_le_nhds (hopenz.mem_nhds hlam)] with x hxc hxz
        rw [Set.mem_Ioi, norm_pos_iff]
        exact (barycentricDenPoly_eval_eq_zero_iff q (notMem_image_univ hxz)).not.mp hxc
    have hprod_top :
        Tendsto (fun x ↦ ‖barycentricDen Finset.univ z q x‖⁻¹ * ‖barycentricRationalNum z u q x‖)
          (𝓝[≠] lam) Filter.atTop :=
      Filter.Tendsto.atTop_mul_pos (norm_pos_iff.mpr hnum)
        (tendsto_inv_nhdsGT_zero.comp hden_nhds)
        ((continuousAt_barycentricRationalNum u q hlam).norm.tendsto.mono_left nhdsWithin_le_nhds)
    refine hprod_top.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopenz.mem_nhds hlam)] with x hxz
    rw [barycentricRationalInterp_eq_barycentricRationalNum_div_den u q hxz, norm_smul, norm_inv]

/-- If the sample vectors `u : Fin S → E` are `ℂ`-linearly independent and `q ≠ 0`, then
`barycentricRationalNum z u q lam ≠ 0` at every point `lam ∉ Set.range z`. -/
theorem barycentricRationalNum_ne_zero_of_linearIndependent {z : Fin S → ℂ} {u : Fin S → E}
    (hu : LinearIndependent ℂ u) {q : Fin S → ℂ} (hq : q ≠ 0) {lam : ℂ}
    (hlam : lam ∉ Set.range z) : barycentricRationalNum z u q lam ≠ 0 := by
  intro hzero
  rw [barycentricRationalNum_def] at hzero
  have hcoeff := Fintype.linearIndependent_iff.mp hu _ hzero
  apply hq; ext j
  exact (div_eq_zero_iff.mp (hcoeff j)).resolve_right (sub_node_ne_zero hlam j)

/-- If the sample vectors `u : Fin S → E` are `ℂ`-linearly independent and `q ≠ 0`, then the
cleared numerator `barycentricClearedNum z u q lam ≠ 0` at every point `lam ∉ Set.range z`. -/
theorem barycentricClearedNum_ne_zero_of_linearIndependent {z : Fin S → ℂ} {u : Fin S → E}
    (hu : LinearIndependent ℂ u) {q : Fin S → ℂ} (hq : q ≠ 0) {lam : ℂ}
    (hlam : lam ∉ Set.range z) : barycentricClearedNum z u q lam ≠ 0 := by
  rw [barycentricClearedNum_eq_nodalProd_smul_barycentricRationalNum u q hlam]
  exact smul_ne_zero (barycentricNodeProd_eval_ne_zero (notMem_image_univ hlam))
    (barycentricRationalNum_ne_zero_of_linearIndependent hu hq hlam)

/-- Explicit `S = 2` Froissart doublet witness on `ℂ` with nodes `z = ![-1, 1]`, constant values
`u = ![1, 1]`, and weights `q = ![3, 1]`: the upstream arrowhead pencil
`(RatFunc.barycentricPencilE z q, RatFunc.barycentricPencilB)` has finite generalized eigenvalue
`1 / 2`, yet `barycentricRationalInterp z u q x = 1` for all `x ∉ ({-1, 1, 1 / 2} : Set ℂ)`. -/
private theorem froissart_doublet_cancellation_witness :
    let z : Fin 2 → ℂ := ![-1, 1]
    let u : Fin 2 → ℂ := ![1, 1]
    let q : Fin 2 → ℂ := ![3, 1]
    (∃ v : Option (Fin 2) → ℂ, v ≠ 0 ∧
        RatFunc.barycentricPencilE z q *ᵥ v = (1 / 2 : ℂ) • (RatFunc.barycentricPencilB *ᵥ v)) ∧
      ∀ x ∉ ({-1, 1, 1 / 2} : Set ℂ), barycentricRationalInterp z u q x = 1 := by
  intro z u q
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hden : ∀ x : ℂ, (barycentricDenPoly Finset.univ z q).eval x = 4 * x - 2 := fun x ↦ by
    simp only [z, q, barycentricDenPoly_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, he0, he1, Finset.prod_singleton,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  have hnum : ∀ x : ℂ, barycentricClearedNum z u q x = 4 * x - 2 := fun x ↦ by
    simp only [z, u, q, barycentricClearedNum_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, he0, he1, Finset.prod_singleton, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [RatFunc.exists_barycentricPencil_eigenvector_iff]
    rw [show RatFunc.barycentricClearPoly z q = barycentricDenPoly Finset.univ z q by
      rw [barycentricDenPoly_def]; rfl]
    rw [hden]; norm_num
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hne : 4 * x - 2 ≠ 0 := fun h0 ↦ hx.2.2 (by linear_combination h0 / 4)
    rw [barycentricRationalInterp_def, hden, hnum, smul_eq_mul, inv_mul_cancel₀ hne]

private lemma poly_div_pow_sub_mul (P Q : ℂ[X]) (lam : ℂ) (hQ : Q.eval lam ≠ 0) :
    ∀ N : ℕ, ∃ (a : ℕ → ℂ) (R : ℂ[X]),
      P = (∑ m ∈ Finset.range N, Polynomial.C (a m) * (Polynomial.X - Polynomial.C lam) ^ m) * Q +
          (Polynomial.X - Polynomial.C lam) ^ N * R ∧
        a 0 = P.eval lam / Q.eval lam
  | 0 => ⟨fun _ ↦ P.eval lam / Q.eval lam, P, by simp, rfl⟩
  | N + 1 => by
    obtain ⟨a, R, hP, ha0⟩ := poly_div_pow_sub_mul P Q lam hQ N
    let c : ℂ := R.eval lam / Q.eval lam
    have hroot : (R - Polynomial.C c * Q).eval lam = 0 := by
      simp only [c, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [div_mul_cancel₀ _ hQ, sub_self]
    obtain ⟨R', hR'⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨fun m ↦ if m = N then c else a m, R', ?_, ?_⟩
    · have hsum_eq :
          ∑ m ∈ Finset.range N,
              Polynomial.C (if m = N then c else a m) * (Polynomial.X - Polynomial.C lam) ^ m =
            ∑ m ∈ Finset.range N, Polynomial.C (a m) * (Polynomial.X - Polynomial.C lam) ^ m :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hm))]
      have hR_eq : R = Polynomial.C c * Q + (Polynomial.X - Polynomial.C lam) * R' :=
        eq_add_of_sub_eq' hR'
      have hlast : Polynomial.C (if N = N then c else a N) * (Polynomial.X - Polynomial.C lam) ^ N =
          Polynomial.C c * (Polynomial.X - Polynomial.C lam) ^ N := by simp
      rw [Finset.sum_range_succ, hsum_eq, hlast, add_mul, hP, hR_eq, pow_succ]
      ring
    · by_cases hN : (0 : ℕ) = N
      · subst hN
        have hP0 : P = R := by simpa using hP
        simp [c, hP0]
      · simp [hN, ha0]

private lemma analyticAt_poly_eval (p : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun y ↦ p.eval y) x := by
  have hfun : (fun y : ℂ ↦ p.eval y) = fun y ↦ ∑ e ∈ p.support, p.coeff e * y ^ e :=
    funext fun y ↦ p.eval_eq_sum
  rw [hfun]
  exact Finset.analyticAt_fun_sum p.support fun e _ ↦ analyticAt_const.mul (analyticAt_id.pow e)

/-- **General order-`N` Laurent principal-part expansion**:
if `barycentricDenPoly Finset.univ z q ≠ 0` and `lam: ℂ` is a root of multiplicity `N > 0`
(equivalently a finite generalized eigenvalue of `(RatFunc.barycentricPencilE z q,
RatFunc.barycentricPencilB)` of algebraic multiplicity `N`), then there exist `N` residue vectors
`r: Fin N → E`, an open neighborhood `Z` of `lam`, and an analytic remainder `s: ℂ → E` on `Z`
such that on `Z \ {lam}`, `barycentricDenPoly` is nonvanishing and
`barycentricRationalInterp z u q x = s x + ∑ k: Fin N, ((x - lam) ^ (k.1 + 1))⁻¹ • r k`.
Moreover, the highest-order residue `r ⟨N - 1, _⟩` is nonzero if and only if
`barycentricClearedNum z u q lam ≠ 0`. -/
theorem exists_laurent_barycentricRationalInterp {z : Fin S → ℂ} (u : Fin S → E) {q : Fin S → ℂ}
    (hq : barycentricDenPoly Finset.univ z q ≠ 0) {lam : ℂ}
    (hlam : (barycentricDenPoly Finset.univ z q).eval lam = 0) :
    let N := (barycentricDenPoly Finset.univ z q).rootMultiplicity lam
    ∃ (hN : 0 < N) (r : Fin N → E) (Z : Set ℂ) (s : ℂ → E),
      IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≠ 0 ↔ barycentricClearedNum z u q lam ≠ 0) ∧
        ∀ x ∈ Z \ {lam}, (barycentricDenPoly Finset.univ z q).eval x ≠ 0 ∧
          barycentricRationalInterp z u q x =
            s x + ∑ k : Fin N, ((x - lam) ^ (k.val + 1))⁻¹ • r k := by
  intro N
  have hN : 0 < N := (Polynomial.rootMultiplicity_pos hq).mpr hlam
  obtain ⟨Q, hDQ, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (barycentricDenPoly Finset.univ z q) hq lam
  have hQlam : Q.eval lam ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let Ppoly : Fin S → ℂ[X] := fun j ↦
    Polynomial.C (q j) * ∏ j' ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z j'))
  have hP_eval (j : Fin S) (x : ℂ) :
      (Ppoly j).eval x = q j * ∏ j' ∈ Finset.univ.erase j, (x - z j') := by
    simp only [Ppoly, Polynomial.eval_mul, Polynomial.eval_C]
    exact congrArg (q j * ·) (Lagrange.eval_nodal (s := Finset.univ.erase j) (v := z) (x := x))
  have hdiv : ∀ j : Fin S, ∃ (a : ℕ → ℂ) (R : ℂ[X]),
      Ppoly j = (∑ m ∈ Finset.range N,
          Polynomial.C (a m) * (Polynomial.X - Polynomial.C lam) ^ m) * Q +
          (Polynomial.X - Polynomial.C lam) ^ N * R ∧
        a 0 = (Ppoly j).eval lam / Q.eval lam :=
    fun j ↦ poly_div_pow_sub_mul (Ppoly j) Q lam hQlam N
  choose a R hPR ha0 using hdiv
  let r : Fin N → E := fun k ↦ ∑ j : Fin S, a j (N - 1 - k.val) • u j
  let Z : Set ℂ := {x : ℂ | Q.eval x ≠ 0}
  let s : ℂ → E := fun x ↦ ∑ j : Fin S, ((R j).eval x / Q.eval x) • u j
  have hZ_open : IsOpen Z := isOpen_ne.preimage Q.continuous
  have hlamZ : lam ∈ Z := hQlam
  have hs_ana : AnalyticOnNhd ℂ s Z := by
    intro x hx
    have hterm : ∀ j : Fin S, AnalyticAt ℂ (fun y ↦ ((R j).eval y / Q.eval y) • u j) x :=
      fun j ↦ ((analyticAt_poly_eval (R j) x).div (analyticAt_poly_eval Q x) hx).smul
        analyticAt_const
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ hterm j
  have hr_top : r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (Q.eval lam)⁻¹ • barycentricClearedNum z u q lam := by
    simp only [r, Nat.sub_self, ha0, barycentricClearedNum_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul, hP_eval j lam, div_eq_inv_mul]
  have hr_iff : r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≠ 0 ↔
      barycentricClearedNum z u q lam ≠ 0 := by
    rw [hr_top, smul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero hQlam)
  refine ⟨hN, r, Z, s, hZ_open, hlamZ, hs_ana, hr_iff, fun x ⟨hxZ, hxne⟩ ↦ ?_⟩
  have hxlam : x - lam ≠ 0 := sub_ne_zero.mpr hxne
  have hD_eval : (barycentricDenPoly Finset.univ z q).eval x = (x - lam) ^ N * Q.eval x := by
    rw [hDQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  have hD_ne : (barycentricDenPoly Finset.univ z q).eval x ≠ 0 := by
    rw [hD_eval]; exact mul_ne_zero (pow_ne_zero N hxlam) hxZ
  refine ⟨hD_ne, ?_⟩
  have hterm_eq (j : Fin S) :
      ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ * (Ppoly j).eval x =
        (R j).eval x / Q.eval x + ∑ k : Fin N, a j (N - 1 - k.val) / (x - lam) ^ (k.val + 1) := by
    have hPeval := congrArg (Polynomial.eval x) (hPR j)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X] at hPeval
    have hdiv_lhs : ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ * (Ppoly j).eval x =
        ((∑ m ∈ Finset.range N, a j m * (x - lam) ^ m) * Q.eval x) / ((x - lam) ^ N * Q.eval x) +
          ((x - lam) ^ N * (R j).eval x) / ((x - lam) ^ N * Q.eval x) := by
      rw [hD_eval, hPeval, inv_mul_eq_div, add_div]
    have hpoly_part :
        ((∑ m ∈ Finset.range N, a j m * (x - lam) ^ m) * Q.eval x) /
            ((x - lam) ^ N * Q.eval x) =
          ∑ k : Fin N, a j (N - 1 - k.val) / (x - lam) ^ (k.val + 1) := by
      rw [mul_div_mul_right _ _ hxZ, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
      rw [← Equiv.sum_comp (Fin.revPerm (n := N))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : k.val < N := k.isLt
      have hrev : (Fin.revPerm k : Fin N).val = N - 1 - k.val := by simp [Fin.revPerm]; omega
      have hexp : (x - lam) ^ N = (x - lam) ^ (k.val + 1) * (x - lam) ^ (N - 1 - k.val) := by
        rw [← pow_add]; congr 1; omega
      rw [hrev, hexp, mul_comm (a j (N - 1 - k.val)), mul_comm ((x - lam) ^ (k.val + 1)),
        mul_div_mul_left _ _ (pow_ne_zero _ hxlam)]
    have hrem_part : ((x - lam) ^ N * (R j).eval x) / ((x - lam) ^ N * Q.eval x) =
        (R j).eval x / Q.eval x :=
      mul_div_mul_left _ _ (pow_ne_zero N hxlam)
    rw [hdiv_lhs, hpoly_part, hrem_part, add_comm]
  have hsum_k :
      (∑ j : Fin S, ∑ k : Fin N, (a j (N - 1 - k.val) / (x - lam) ^ (k.val + 1)) • u j) =
        ∑ k : Fin N, ((x - lam) ^ (k.val + 1))⁻¹ • r k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [r, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  rw [barycentricRationalInterp_def, barycentricClearedNum_def, Finset.smul_sum]
  calc
    (∑ j : Fin S, ((barycentricDenPoly Finset.univ z q).eval x)⁻¹ •
        ((q j * ∏ j' ∈ Finset.univ.erase j, (x - z j')) • u j))
      = ∑ j : Fin S, (((barycentricDenPoly Finset.univ z q).eval x)⁻¹ * (Ppoly j).eval x) • u j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, hP_eval]
    _ = ∑ j : Fin S,
          (((R j).eval x / Q.eval x) • u j +
            (∑ k : Fin N, (a j (N - 1 - k.val) / (x - lam) ^ (k.val + 1)) • u j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hterm_eq j, add_smul, Finset.sum_smul]
    _ = s x + ∑ k : Fin N, ((x - lam) ^ (k.val + 1))⁻¹ • r k := by
        rw [Finset.sum_add_distrib, hsum_k]

/-- **Simple-pole residue formula**: at a simple root `lam ∉ Set.range z`
of `barycentricDen Finset.univ z q` where `deriv (barycentricDen Finset.univ z q) lam ≠ 0`
(equivalently `-∑ j, q j / (lam - z j) ^ 2 ≠ 0` via `deriv_barycentricDen`),
`(x - lam) • barycentricRationalInterp z u q x` converges along `𝓝[≠] lam` to
`(deriv (barycentricDen Finset.univ z q) lam)⁻¹ • barycentricRationalNum z u q lam`. -/
theorem tendsto_sub_smul_barycentricRationalInterp {z : Fin S → ℂ} {u : Fin S → E}
    {q : Fin S → ℂ} {lam : ℂ} (hlam : lam ∉ Set.range z)
    (hzero : barycentricDen Finset.univ z q lam = 0)
    (hderiv : deriv (barycentricDen Finset.univ z q) lam ≠ 0) :
    Tendsto (fun x ↦ (x - lam) • barycentricRationalInterp z u q x) (𝓝[≠] lam)
      (𝓝 ((deriv (barycentricDen Finset.univ z q) lam)⁻¹ • barycentricRationalNum z u q lam)) := by
  have hlam' := notMem_image_univ hlam
  have hd := hasDerivAt_barycentricDen Finset.univ q hlam'
  have hslope : Tendsto (slope (barycentricDen Finset.univ z q) lam) (𝓝[≠] lam)
      (𝓝 (deriv (barycentricDen Finset.univ z q) lam)) := by
    rw [hd.deriv]
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hnum : Tendsto (barycentricRationalNum z u q) (𝓝[≠] lam)
      (𝓝 (barycentricRationalNum z u q lam)) :=
    (continuousAt_barycentricRationalNum u q hlam).tendsto.mono_left nhdsWithin_le_nhds
  refine ((hslope.inv₀ hderiv).smul hnum).congr' ?_
  have hopen : IsOpen (Set.range z)ᶜ := (Set.finite_range z).isClosed.isOpen_compl
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlam), self_mem_nhdsWithin] with x hxz _
  rw [barycentricRationalInterp_eq_barycentricRationalNum_div_den u q hxz, slope_def_field,
    hzero, sub_zero, inv_div, div_eq_mul_inv, mul_comm, mul_smul]
  exact smul_comm _ _ _

end ArrowheadPolesAndLaurent

section MinimalRationalInterpolation

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The `S × S` complex sample Gramian matrix `G_{ij} = ⟪u i, u j⟫` associated with sample
vectors `u : Fin S → E`. -/
noncomputable def sampleGramian (u : Fin S → E) : Matrix (Fin S) (Fin S) ℂ :=
  Matrix.of fun i j ↦ inner ℂ (u i) (u j)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.sampleGramian`. -/
theorem sampleGramian_def (u : Fin S → E) :
    sampleGramian u = Matrix.of fun i j ↦ inner ℂ (u i) (u j) := by
  rw [sampleGramian.eq_def]

@[simp, grind =]
theorem sampleGramian_apply (u : Fin S → E) (i j : Fin S) :
    sampleGramian u i j = inner ℂ (u i) (u j) := by
  rw [sampleGramian_def, Matrix.of_apply]

/-- The sample Gramian `sampleGramian u` is Hermitian. -/
theorem isHermitian_sampleGramian (u : Fin S → E) : (sampleGramian u).IsHermitian := by
  ext i j; simp [inner_conj_symm]

private lemma star_dotProduct_gramian_mulVec_eq_inner (u : Fin S → E) (w d : Fin S → ℂ) :
    star w ⬝ᵥ (sampleGramian u *ᵥ d) =
      inner ℂ (∑ j : Fin S, w j • u j) (∑ j : Fin S, d j • u j) := by
  simp only [dotProduct, Matrix.mulVec, sampleGramian_apply, Pi.star_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def]; ring

/-- Sesquilinear Gramian quadratic-form identity `star q' ⬝ᵥ (G *ᵥ q') = ⟪∑ j, q' j • u j,
∑ j, q' j • u j⟫`. -/
theorem star_dotProduct_sampleGramian_mulVec (u : Fin S → E) (q' : Fin S → ℂ) :
    star q' ⬝ᵥ (sampleGramian u *ᵥ q') =
      inner ℂ (∑ j : Fin S, q' j • u j) (∑ j : Fin S, q' j • u j) :=
  star_dotProduct_gramian_mulVec_eq_inner u q' q'

/-- The imaginary part of the Gramian quadratic form `star q' ⬝ᵥ (G *ᵥ q')` vanishes. -/
theorem star_dotProduct_sampleGramian_mulVec_im (u : Fin S → E) (q' : Fin S → ℂ) :
    (star q' ⬝ᵥ (sampleGramian u *ᵥ q')).im = 0 := by
  rw [star_dotProduct_sampleGramian_mulVec, inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖∑ j : Fin S, q' j • u j‖) ^ 2).im = 0
  rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _

/-- Squared-norm representation `‖∑ j, q' j • u j‖² = Re (star q' ⬝ᵥ (G *ᵥ q'))`. -/
theorem norm_sum_smul_sq_eq_gramian (u : Fin S → E) (q' : Fin S → ℂ) :
    ‖∑ j : Fin S, q' j • u j‖ ^ 2 = (star q' ⬝ᵥ (sampleGramian u *ᵥ q')).re := by
  rw [star_dotProduct_sampleGramian_mulVec, inner_self_eq_norm_sq_to_K]
  change ‖∑ j : Fin S, q' j • u j‖ ^ 2 = ((Complex.ofReal ‖∑ j : Fin S, q' j • u j‖) ^ 2).re
  rw [← Complex.ofReal_pow]; exact (Complex.ofReal_re _).symm

/-- The closed-form Gramian minimal rational interpolation (MRI) weight vector
`(1ᴴ G⁻¹ 1)⁻¹ • (G⁻¹ *ᵥ 1)`. -/
noncomputable def gramianMriWeights (u : Fin S → E) : Fin S → ℂ :=
  let ones : Fin S → ℂ := fun _ ↦ 1
  (star ones ⬝ᵥ ((sampleGramian u)⁻¹ *ᵥ ones))⁻¹ • ((sampleGramian u)⁻¹ *ᵥ ones)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.gramianMriWeights`. -/
theorem gramianMriWeights_def (u : Fin S → E) :
    gramianMriWeights u =
      let ones : Fin S → ℂ := fun _ ↦ 1
      (star ones ⬝ᵥ ((sampleGramian u)⁻¹ *ᵥ ones))⁻¹ • ((sampleGramian u)⁻¹ *ᵥ ones) := by
  rw [gramianMriWeights.eq_def]

/-- When `S ≥ 1` and `sampleGramian u` is positive definite, the Gramian MRI weights sum to `1`. -/
theorem gramianMriWeights_sum_eq_one {u : Fin S → E} [NeZero S] (hG : (sampleGramian u).PosDef) :
    ∑ j : Fin S, gramianMriWeights u j = 1 := by
  let ones : Fin S → ℂ := fun _ ↦ 1
  have hones : ones ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne S)⟩; simp [ones] at h1
  have hpos : 0 < (star ones ⬝ᵥ ((sampleGramian u)⁻¹ *ᵥ ones)).re :=
    hG.inv.re_dotProduct_pos hones
  have hne : star ones ⬝ᵥ ((sampleGramian u)⁻¹ *ᵥ ones) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hsum_dot : ∀ w : Fin S → ℂ, ∑ j : Fin S, w j = star ones ⬝ᵥ w := fun w ↦ by
    simp [ones, dotProduct]
  rw [gramianMriWeights_def, hsum_dot, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hne]

/-- **Gramian Minimal Rational Interpolation optimality**: when `S ≥ 1` and `sampleGramian u`
is positive definite, `gramianMriWeights u` uniquely minimizes `‖∑ j, q' j • u j‖²` among all
weight vectors `q' : Fin S → ℂ` satisfying `∑ j, q' j = 1`. -/
theorem gramianMriWeights_optimal {u : Fin S → E} [NeZero S] (hG : (sampleGramian u).PosDef)
    {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j = 1) :
    ‖∑ j : Fin S, gramianMriWeights u j • u j‖ ^ 2 ≤ ‖∑ j : Fin S, q' j • u j‖ ^ 2 ∧
      (‖∑ j : Fin S, gramianMriWeights u j • u j‖ ^ 2 = ‖∑ j : Fin S, q' j • u j‖ ^ 2 ↔
        q' = gramianMriWeights u) := by
  let w : Fin S → ℂ := gramianMriWeights u
  let G : Matrix (Fin S) (Fin S) ℂ := sampleGramian u
  let ones : Fin S → ℂ := fun _ ↦ 1
  let c : ℂ := star ones ⬝ᵥ (G⁻¹ *ᵥ ones)
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  have hGw : G *ᵥ w = c⁻¹ • ones := by
    simp only [w, gramianMriWeights_def, G, ones, c, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hGGinv, Matrix.one_mulVec]
  let d : Fin S → ℂ := q' - w
  have hw_sum : ∑ j : Fin S, w j = 1 := gramianMriWeights_sum_eq_one hG
  have hd_sum : star ones ⬝ᵥ d = 0 := by
    simp [ones, d, dotProduct, Finset.sum_sub_distrib, hq', hw_sum]
  have horth : inner ℂ (∑ j : Fin S, w j • u j) (∑ j : Fin S, d j • u j) = 0 := by
    have h2 : star w ⬝ᵥ (G *ᵥ d) = star (G *ᵥ w) ⬝ᵥ d := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : star (sampleGramian u i j) = sampleGramian u j i := by
        simp [sampleGramian_apply, inner_conj_symm]
      change star (w i) * (sampleGramian u i j * d j) =
        star (sampleGramian u j i) * star (w i) * d j
      rw [← hij, star_star]; ring
    rw [← star_dotProduct_gramian_mulVec_eq_inner, h2, hGw]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hsum_eq : (∑ x : Fin S, starRingEnd ℂ (ones x) * d x) = star ones ⬝ᵥ d := rfl
    rw [hsum_eq, hd_sum, mul_zero]
  have hsplit : (∑ j : Fin S, q' j • u j) =
      (∑ j : Fin S, w j • u j) + (∑ j : Fin S, d j • u j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [d, sub_smul]
  have hpyth : ‖∑ j : Fin S, q' j • u j‖ ^ 2 =
      ‖∑ j : Fin S, w j • u j‖ ^ 2 + ‖∑ j : Fin S, d j • u j‖ ^ 2 := by
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, map_zero]; ring
  refine ⟨by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  rw [hpyth]
  refine ⟨fun heq ↦ ?_, fun hqw ↦ by simp [w, d, sub_eq_zero.mpr hqw]⟩
  have hnorm0 : ‖∑ j : Fin S, d j • u j‖ ^ 2 = 0 := by linarith
  rw [norm_sum_smul_sq_eq_gramian] at hnorm0
  refine sub_eq_zero.mp (by_contra fun hdne ↦ (ne_of_gt (hG.re_dotProduct_pos hdne)) hnorm0)

/-- Non-degenerate `S = 2` positive-definite witness on `EuclideanSpace ℂ (Fin 2)` with
orthonormal samples `e₀, e₁`: `sampleGramian u` is positive definite, `gramianMriWeights u =
fun _ ↦ 2⁻¹`, and the minimal squared norm equals `1 / 2`. -/
private theorem gramianMriWeights_two_witness :
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    (sampleGramian u).PosDef ∧
      gramianMriWeights u = (fun _ : Fin 2 ↦ (2 : ℂ)⁻¹) ∧
      ‖∑ j : Fin 2, gramianMriWeights u j • u j‖ ^ 2 = (1 / 2 : ℝ) := by
  intro u
  have hG : sampleGramian u = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, sampleGramian_apply, EuclideanSpace.inner_single_right]
  have hw : gramianMriWeights u = (fun _ : Fin 2 ↦ (2 : ℂ)⁻¹) := by
    ext j
    simp only [gramianMriWeights_def, hG, inv_one, Matrix.one_mulVec, dotProduct, Pi.star_apply,
      star_one, mul_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    norm_num
  refine ⟨by rw [hG]; exact Matrix.PosDef.one, hw, ?_⟩
  rw [norm_sum_smul_sq_eq_gramian, hw, hG]
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_two]; norm_num

/-- Scaling invariance of the normalized sample combination for `∑ j, q' j ≠ 0`. -/
theorem norm_sum_smul_div_sq_eq (u : Fin S → E) {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j ≠ 0) :
    ‖∑ j : Fin S, (q' j / ∑ i : Fin S, q' i) • u j‖ ^ 2 =
      ‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2 := by
  have hne : ‖∑ i : Fin S, q' i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq')
  have hvec : (∑ j : Fin S, (q' j / ∑ i : Fin S, q' i) • u j) =
      (∑ i : Fin S, q' i)⁻¹ • ∑ j : Fin S, q' j • u j := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_inv_mul, mul_smul]
  rw [hvec, norm_smul, norm_inv, mul_pow, inv_pow, mul_comm, ← div_eq_mul_inv,
    ← mul_div_cancel_right₀ (‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2) hne]

/-- **Rayleigh-quotient Minimal Rational Interpolation optimality**: when `S ≥ 1` and
`sampleGramian u` is positive definite, `gramianMriWeights u` minimizes the scale-invariant
Rayleigh quotient `‖∑ j, q' j • u j‖² / ‖∑ i, q' i‖²` over all `q' : Fin S → ℂ` with
`∑ i, q' i ≠ 0`, with equality if and only if `q'` is a nonzero scalar multiple of
`gramianMriWeights u`. -/
theorem gramianMriWeights_rayleigh_optimal {u : Fin S → E} [NeZero S]
    (hG : (sampleGramian u).PosDef) {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j ≠ 0) :
    ‖∑ j : Fin S, gramianMriWeights u j • u j‖ ^ 2 / ‖∑ i : Fin S, gramianMriWeights u i‖ ^ 2 ≤
        ‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2 ∧
      (‖∑ j : Fin S, gramianMriWeights u j • u j‖ ^ 2 / ‖∑ i : Fin S, gramianMriWeights u i‖ ^ 2 =
          ‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2 ↔
        ∃ c : ℂ, c ≠ 0 ∧ q' = c • gramianMriWeights u) := by
  let s : ℂ := ∑ i : Fin S, q' i
  let q'' : Fin S → ℂ := fun j ↦ q' j / s
  have hq'' : ∑ j : Fin S, q'' j = 1 := by
    simp only [q'', ← Finset.sum_div]; exact div_self hq'
  have hw_sum : ∑ i : Fin S, gramianMriWeights u i = 1 := gramianMriWeights_sum_eq_one hG
  obtain ⟨hle, heq⟩ := gramianMriWeights_optimal hG hq''
  rw [norm_sum_smul_div_sq_eq u hq'] at hle heq
  rw [hw_sum, norm_one, one_pow, div_one]
  refine ⟨hle, ?_⟩
  rw [heq]
  constructor
  · intro h
    refine ⟨s, hq', funext fun j ↦ ?_⟩
    have hj := congrFun h j
    simp only [q'', Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [mul_comm s]; exact (div_eq_iff hq').mp hj
  · rintro ⟨c, hc, rfl⟩
    ext j
    have hsum_c : s = c := by
      simp only [s, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_one]
    simp [q'', hsum_c, mul_div_cancel_left₀ _ hc]

private lemma star_dotProduct_self_eq_sum_sq_norm (x : Fin S → ℂ) :
    star x ⬝ᵥ x = ((∑ j : Fin S, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Unit-norm Minimal Rational Interpolation optimality**: when `S ≥ 1` (forced by
`∑ j, ‖v j‖² = 1`), if `v : Fin S → ℂ` satisfies `∑ j, ‖v j‖² = 1` and
`sampleGramian u *ᵥ v = μ • v` where `μ.re ≤ (isHermitian_sampleGramian u).eigenvalues i` for
every `i : Fin S`, then `‖∑ j, v j • u j‖² ≤ ‖∑ j, q' j • u j‖²` for every `q' : Fin S → ℂ`
with `∑ j, ‖q' j‖² = 1`. -/
theorem unitNormMri_optimal (u : Fin S → E) {v : Fin S → ℂ}
    (hv_norm : ∑ j : Fin S, ‖v j‖ ^ 2 = 1) {μ : ℂ}
    (hv_eig : sampleGramian u *ᵥ v = μ • v)
    (hμ : ∀ i : Fin S, μ.re ≤ (isHermitian_sampleGramian u).eigenvalues i)
    {q' : Fin S → ℂ} (hq'_norm : ∑ j : Fin S, ‖q' j‖ ^ 2 = 1) :
    ‖∑ j : Fin S, v j • u j‖ ^ 2 ≤ ‖∑ j : Fin S, q' j • u j‖ ^ 2 := by
  have hLHS : ‖∑ j : Fin S, v j • u j‖ ^ 2 = μ.re := by
    rw [norm_sum_smul_sq_eq_gramian, hv_eig, dotProduct_smul,
      star_dotProduct_self_eq_sum_sq_norm v, hv_norm, Complex.ofReal_one, smul_eq_mul, mul_one]
  let hH := isHermitian_sampleGramian u
  let U : Matrix (Fin S) (Fin S) ℂ := (hH.eigenvectorUnitary : Matrix (Fin S) (Fin S) ℂ)
  let y : Fin S → ℂ := star U *ᵥ q'
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_y : star y = star q' ᵥ* U := by
    ext i; simp [y, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hy_norm : ∑ i : Fin S, ‖y i‖ ^ 2 = 1 := by
    have hdot : star y ⬝ᵥ y = 1 := by
      calc
        star y ⬝ᵥ y = (star q' ᵥ* U) ⬝ᵥ (star U *ᵥ q') := by rw [hstar_y]
        _ = star q' ⬝ᵥ (U *ᵥ (star U *ᵥ q')) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star q' ⬝ᵥ ((U * star U) *ᵥ q') := by rw [← Matrix.mulVec_mulVec]
        _ = star q' ⬝ᵥ q' := by rw [hUU, Matrix.one_mulVec]
        _ = 1 := by rw [star_dotProduct_self_eq_sum_sq_norm q', hq'_norm, Complex.ofReal_one]
    have hre := congr_arg Complex.re hdot
    rw [star_dotProduct_self_eq_sum_sq_norm y, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hspec : sampleGramian u =
      U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hRHS : ‖∑ j : Fin S, q' j • u j‖ ^ 2 =
      ∑ i : Fin S, hH.eigenvalues i * ‖y i‖ ^ 2 := by
    rw [norm_sum_smul_sq_eq_gramian]
    conv_lhs => rw [hspec]
    have hquad :
        star q' ⬝ᵥ ((U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * star U) *ᵥ q') =
          star y ⬝ᵥ (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar_y]
    rw [hquad]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
      Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hyn : y i * starRingEnd ℂ (y i) = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hterm : starRingEnd ℂ (y i) * ((hH.eigenvalues i : ℂ) * y i) =
        ((hH.eigenvalues i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      calc
        starRingEnd ℂ (y i) * ((hH.eigenvalues i : ℂ) * y i)
          = (hH.eigenvalues i : ℂ) * (y i * starRingEnd ℂ (y i)) := by ring
        _ = (hH.eigenvalues i : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ) := by rw [hyn]
        _ = ((hH.eigenvalues i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hterm, Complex.ofReal_re]
  rw [hLHS, hRHS]
  calc
    μ.re = μ.re * ∑ i : Fin S, ‖y i‖ ^ 2 := by rw [hy_norm, mul_one]
    _ = ∑ i : Fin S, μ.re * ‖y i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin S, hH.eigenvalues i * ‖y i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)

/-- **Existence of an optimal unit-norm MRI eigenvector**: for any `S ≥ 1` and sample vectors
`u : Fin S → E`, a minimal-eigenvalue column of `(isHermitian_sampleGramian u).eigenvectorUnitary`
yields a unit-norm eigenvector `v : Fin S → ℂ` achieving the global minimum of `‖∑ j, q' j • u j‖²`
over the Euclidean unit sphere `∑ j, ‖q' j‖² = 1`. -/
theorem exists_unitNormMri_eigenvector [NeZero S] (u : Fin S → E) :
    ∃ (v : Fin S → ℂ) (μ : ℝ),
      (∑ j : Fin S, ‖v j‖ ^ 2 = 1) ∧
        sampleGramian u *ᵥ v = (μ : ℂ) • v ∧
        (∀ i : Fin S, μ ≤ (isHermitian_sampleGramian u).eigenvalues i) ∧
        ∀ q' : Fin S → ℂ, ∑ j : Fin S, ‖q' j‖ ^ 2 = 1 →
          ‖∑ j : Fin S, v j • u j‖ ^ 2 ≤ ‖∑ j : Fin S, q' j • u j‖ ^ 2 := by
  let hH := isHermitian_sampleGramian u
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  let U : Matrix (Fin S) (Fin S) ℂ := (hH.eigenvectorUnitary : Matrix (Fin S) (Fin S) ℂ)
  let v : Fin S → ℂ := fun j ↦ U j i₀
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hstarU_v : star U *ᵥ v = Pi.single i₀ (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec]
    have hij := congrFun (congrFun hstarU i) i₀
    rw [Matrix.mul_apply] at hij
    have hdot : star U i ⬝ᵥ v = ∑ x : Fin S, (star U) i x * U x i₀ := rfl
    rw [hdot, hij]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hstar_v : star v ⬝ᵥ v = 1 := by
    have hij := congrFun (congrFun hstarU i₀) i₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hij
    have hdot : star v ⬝ᵥ v = ∑ x : Fin S, (star U) i₀ x * U x i₀ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Pi.star_apply, Matrix.star_apply]
    rw [hdot, hij]
  have hv_norm : ∑ j : Fin S, ‖v j‖ ^ 2 = 1 := by
    have hre := congr_arg Complex.re hstar_v
    rw [star_dotProduct_self_eq_sum_sq_norm v, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hspec : sampleGramian u =
      U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hv_eig : sampleGramian u *ᵥ v = (hH.eigenvalues i₀ : ℂ) • v := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstarU_v]
    have hdiag : Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *ᵥ Pi.single i₀ (1 : ℂ) =
        Pi.single i₀ (hH.eigenvalues i₀ : ℂ) := by
      ext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i = i₀ <;> simp [hi]
    rw [hdiag]
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, v, mul_comm]
  refine ⟨v, hH.eigenvalues i₀, hv_norm, hv_eig, fun i ↦ hi₀ i (Finset.mem_univ i), ?_⟩
  intro q' hq'_norm
  exact unitNormMri_optimal u hv_norm hv_eig (by simpa using fun i ↦ hi₀ i (Finset.mem_univ i))
    hq'_norm

end MinimalRationalInterpolation

end PaperLib.NumericalAnalysis
