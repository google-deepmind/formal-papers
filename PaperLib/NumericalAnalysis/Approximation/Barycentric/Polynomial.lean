module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Second-Form and Symmetric Barycentric Polynomial Interpolation

This module develops the second barycentric form of Lagrange polynomial interpolation for vector-
and scalar-valued data together with half-grid barycentric evaluators for even and odd data on
origin-symmetric node sets.

## Main declarations

* `Lagrange.weightedBarycentricEval`, `Lagrange.nodalBarycentricEval`: second-form weighted and
  nodal barycentric evaluators on a finite index set `s` with values in an `F`-module `E`.
* `Lagrange.weightedBarycentricEval_const_mul_weights`: invariance under nonzero weight rescaling.
* `Lagrange.weightedBarycentricEval_eq_sum_basis`,
  `Lagrange.weightedBarycentricEval_eq_eval_interpolate`: agreement at every `x : F` with the
  Lagrange basis expansion and `Lagrange.interpolate` when weights are scaled nodal weights.
* `Lagrange.contDiff_weightedBarycentricEval`,
  `Lagrange.tendsto_weightedBarycentric_quotient_nhdsWithin`: `ContDiff ℝ ⊤` smoothness over `ℝ`
  and removable-singularity limit of the barycentric quotient at each interpolation node.
* `Lagrange.evenBarycentricWeight`, `Lagrange.evenWeightedBarycentricEval`,
  `Lagrange.evenBarycentricEval`: squared-difference half-grid weights and even evaluators.
* `Lagrange.mirroredOddGrid`, `Lagrange.mirroredEvenGrid`,
  `Lagrange.evenBarycentricEval_eq_eval_interpolate_odd`,
  `Lagrange.evenBarycentricEval_eq_eval_interpolate_even`: full `(2n + 1)`- and `(2n + 2)`-point
  origin-symmetric grids, weight symmetries and half-grid factorizations, and agreement with full
  symmetric Lagrange interpolation.
* `Lagrange.oddNoOriginWeightedBarycentricEval`, `Lagrange.oddNoOriginBarycentricEval`,
  `Lagrange.oddOriginWeightedBarycentricEval`, `Lagrange.oddOriginBarycentricEval`: half-grid odd
  barycentric evaluators, the bridge identity
  `Lagrange.oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval`, `ContDiff ℝ ⊤`
  smoothness, quotient equivalence away from `0`, and full symmetric Lagrange agreement.

## References

* Michael Chiwere, Grady B. Wright, *Barycentric interpolation formulas for the sphere and the
  disk*, arXiv:2410.05439 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Finset Topology

namespace Lagrange

/-! ### 1. General Second-Form Weighted Barycentric Evaluator -/

private lemma inv_mul_smul_smul {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {c d : F} (hc : c ≠ 0) (y : E) : (c * d)⁻¹ • (c • y) = d⁻¹ • y := by
  rw [mul_inv, mul_comm c⁻¹, mul_smul, inv_smul_smul₀ hc]

private lemma poly_eval_contDiff_top (p : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) ⊤

private lemma continuousAt_finsetSum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section WeightedGeneral

variable {ι F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Second-form weighted barycentric evaluator associated with an index finset `s`, node map
`v : ι → F`, weight map `w : ι → F`, and nodal values `r : ι → E`. -/
noncomputable def weightedBarycentricEval (s : Finset ι) (v w : ι → F) (r : ι → E) (x : F) : E := by
  classical
  exact if h : ∃ j ∈ s, x = v j then r h.choose
    else (∑ i ∈ s, w i / (x - v i))⁻¹ • ∑ i ∈ s, (w i / (x - v i)) • r i

theorem weightedBarycentricEval_def (s : Finset ι) (v w : ι → F) (r : ι → E) (x : F) :
    weightedBarycentricEval s v w r x =
      by classical exact if h : ∃ j ∈ s, x = v j then r h.choose
        else (∑ i ∈ s, w i / (x - v i))⁻¹ • ∑ i ∈ s, (w i / (x - v i)) • r i := rfl

/-- Away from `v '' s`, `Lagrange.weightedBarycentricEval` evaluates the second-form quotient. -/
theorem weightedBarycentricEval_of_forall_ne {s : Finset ι} {v : ι → F} (w : ι → F) (r : ι → E)
    {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    weightedBarycentricEval s v w r x =
      (∑ i ∈ s, w i / (x - v i))⁻¹ • ∑ i ∈ s, (w i / (x - v i)) • r i := by
  classical
  rw [weightedBarycentricEval_def]; split_ifs with h
  · rcases h with ⟨j, hj, hxj⟩; exact absurd hxj (hx j hj)
  · rfl

/-- Scalar specialization of `Lagrange.weightedBarycentricEval_of_forall_ne` as a field quotient. -/
theorem weightedBarycentricEval_field_of_forall_ne {s : Finset ι} {v : ι → F} (w r : ι → F)
    {x : F} (hx : ∀ j ∈ s, x ≠ v j) :
    weightedBarycentricEval s v w r x =
      (∑ i ∈ s, w i / (x - v i) * r i) / ∑ i ∈ s, w i / (x - v i) := by
  rw [weightedBarycentricEval_of_forall_ne w r hx, smul_eq_mul, inv_mul_eq_div]
  simp only [smul_eq_mul]

/-- Nodal interpolation property of `Lagrange.weightedBarycentricEval` on an injective node set. -/
@[simp]
theorem weightedBarycentricEval_node {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s)
    (w : ι → F) (r : ι → E) {j : ι} (hj : j ∈ s) :
    weightedBarycentricEval s v w r (v j) = r j := by
  classical
  rw [weightedBarycentricEval_def]; split_ifs with hex
  · exact congrArg r (hvs hex.choose_spec.1 hj hex.choose_spec.2.symm)
  · exact absurd ⟨j, hj, rfl⟩ hex

/-- Nonzero constant rescaling of weights on `s` leaves `Lagrange.weightedBarycentricEval`
unchanged at every `x : F`. -/
theorem weightedBarycentricEval_const_mul_weights {s : Finset ι} {v w w' : ι → F} {c : F}
    (hc : c ≠ 0) (hw : ∀ i ∈ s, w' i = c * w i) (r : ι → E) (x : F) :
    weightedBarycentricEval s v w' r x = weightedBarycentricEval s v w r x := by
  classical
  rw [weightedBarycentricEval_def, weightedBarycentricEval_def]; split_ifs with h
  · rfl
  · have hden : ∑ i ∈ s, w' i / (x - v i) = c * ∑ i ∈ s, w i / (x - v i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi, mul_div_assoc]
    have hnum : ∑ i ∈ s, (w' i / (x - v i)) • r i = c • ∑ i ∈ s, (w i / (x - v i)) • r i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi, mul_div_assoc, mul_smul]
    rw [hden, hnum, inv_mul_smul_smul hc]

/-- Pointwise congruence of `Lagrange.weightedBarycentricEval` in the weights on `s`. -/
theorem weightedBarycentricEval_congr_weights {s : Finset ι} {v w w' : ι → F}
    (hw : ∀ i ∈ s, w' i = w i) (r : ι → E) (x : F) :
    weightedBarycentricEval s v w' r x = weightedBarycentricEval s v w r x :=
  weightedBarycentricEval_const_mul_weights one_ne_zero (fun i hi ↦ by rw [hw i hi, one_mul]) r x

@[simp, grind =]
theorem weightedBarycentricEval_zero (s : Finset ι) (v w : ι → F) (x : F) :
    weightedBarycentricEval s v w (0 : ι → E) x = 0 := by
  classical rw [weightedBarycentricEval_def]; split_ifs <;> simp

/-- Additivity of `Lagrange.weightedBarycentricEval` in `r`. -/
theorem weightedBarycentricEval_add (s : Finset ι) (v w : ι → F) (r₁ r₂ : ι → E) (x : F) :
    weightedBarycentricEval s v w (r₁ + r₂) x =
      weightedBarycentricEval s v w r₁ x + weightedBarycentricEval s v w r₂ x := by
  classical
  rw [weightedBarycentricEval_def, weightedBarycentricEval_def, weightedBarycentricEval_def]
  split_ifs <;> simp [smul_add, Finset.sum_add_distrib]

/-- Scalar linearity of `Lagrange.weightedBarycentricEval` in `r`. -/
theorem weightedBarycentricEval_smul (s : Finset ι) (v w : ι → F) (a : F) (r : ι → E) (x : F) :
    weightedBarycentricEval s v w (a • r) x = a • weightedBarycentricEval s v w r x := by
  classical
  rw [weightedBarycentricEval_def, weightedBarycentricEval_def]
  split_ifs <;> simp [smul_comm _ a, Finset.smul_sum]

end WeightedGeneral

section WeightedDecidable

variable {ι F E : Type*} [DecidableEq ι] [Field F] [AddCommGroup E] [Module F E]

/-- Second-form polynomial barycentric evaluator with canonical weights `Lagrange.nodalWeight`. -/
noncomputable abbrev nodalBarycentricEval (s : Finset ι) (v : ι → F) (r : ι → E) (x : F) : E :=
  weightedBarycentricEval s v (nodalWeight s v) r x

theorem nodalBarycentricEval_def (s : Finset ι) (v : ι → F) (r : ι → E) (x : F) :
    nodalBarycentricEval s v r x = weightedBarycentricEval s v (nodalWeight s v) r x := rfl

/-- Master Lagrange basis expansion: whenever `v` is injective on a nonempty finset `s` and `w` is
a nonzero constant multiple of `Lagrange.nodalWeight s v`, `Lagrange.weightedBarycentricEval`
equals `∑ i ∈ s, (Lagrange.basis s v i).eval x • r i` at every `x : F`. -/
theorem weightedBarycentricEval_eq_sum_basis {s : Finset ι} {v w : ι → F} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) {c : F} (hc : c ≠ 0) (hw : ∀ i ∈ s, w i = c * nodalWeight s v i)
    (r : ι → E) (x : F) :
    weightedBarycentricEval s v w r x = ∑ i ∈ s, (Lagrange.basis s v i).eval x • r i := by
  rw [weightedBarycentricEval_const_mul_weights hc hw]
  by_cases hex : ∃ j ∈ s, x = v j
  · rcases hex with ⟨j, hj, rfl⟩
    rw [weightedBarycentricEval_node hvs _ r hj, ← Finset.add_sum_erase _ _ hj,
      Lagrange.eval_basis_self hvs hj, one_smul]
    have hzero : ∑ i ∈ s.erase j, (Lagrange.basis s v i).eval (v j) • r i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hi).1 hj, zero_smul]
    rw [hzero, add_zero]
  · have hx : ∀ j ∈ s, x ≠ v j := fun j hj hxj ↦ hex ⟨j, hj, hxj⟩
    rw [weightedBarycentricEval_of_forall_ne _ r hx]
    have hmul_one : eval x (nodal s v) * ∑ i ∈ s, nodalWeight s v i / (x - v i) = 1 := by
      calc eval x (nodal s v) * ∑ i ∈ s, nodalWeight s v i / (x - v i)
          = ∑ i ∈ s, eval x (nodal s v) * (nodalWeight s v i * (x - v i)⁻¹) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]
        _ = ∑ i ∈ s, eval x (Lagrange.basis s v i) :=
              Finset.sum_congr rfl fun i hi ↦ (Lagrange.eval_basis_not_at_node hi (hx i hi)).symm
        _ = eval x (∑ i ∈ s, Lagrange.basis s v i) := (Polynomial.eval_finsetSum s _ x).symm
        _ = 1 := by rw [Lagrange.sum_basis hvs hs, Polynomial.eval_one]
    rw [inv_eq_of_mul_eq_one_left hmul_one, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [div_eq_mul_inv, smul_smul, Lagrange.eval_basis_not_at_node hi (hx i hi)]

/-- Lagrange basis expansion of `Lagrange.nodalBarycentricEval`. -/
theorem nodalBarycentricEval_eq_sum_basis {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (r : ι → E) (x : F) :
    nodalBarycentricEval s v r x = ∑ i ∈ s, (Lagrange.basis s v i).eval x • r i :=
  weightedBarycentricEval_eq_sum_basis hvs hs one_ne_zero (fun _ _ ↦ (one_mul _).symm) r x

/-- Scalar agreement of `Lagrange.weightedBarycentricEval` with `Lagrange.interpolate` at every
`x : F`. -/
theorem weightedBarycentricEval_eq_eval_interpolate {s : Finset ι} {v w : ι → F}
    (hvs : Set.InjOn v s) (hs : s.Nonempty) {c : F} (hc : c ≠ 0)
    (hw : ∀ i ∈ s, w i = c * nodalWeight s v i) (r : ι → F) (x : F) :
    weightedBarycentricEval s v w r x = (Lagrange.interpolate s v r).eval x := by
  rw [weightedBarycentricEval_eq_sum_basis hvs hs hc hw, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, Polynomial.eval_mul, eval_C, mul_comm]

/-- Scalar agreement of `Lagrange.nodalBarycentricEval` with `Lagrange.interpolate`. -/
theorem nodalBarycentricEval_eq_eval_interpolate {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (r : ι → F) (x : F) :
    nodalBarycentricEval s v r x = (Lagrange.interpolate s v r).eval x :=
  weightedBarycentricEval_eq_eval_interpolate hvs hs one_ne_zero (fun _ _ ↦ (one_mul _).symm) r x

/-- Constant reproduction for `Lagrange.weightedBarycentricEval`. -/
theorem weightedBarycentricEval_const {s : Finset ι} {v w : ι → F} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) {c : F} (hc : c ≠ 0) (hw : ∀ i ∈ s, w i = c * nodalWeight s v i)
    (y : E) (x : F) :
    weightedBarycentricEval s v w (fun _ ↦ y) x = y := by
  rw [weightedBarycentricEval_eq_sum_basis hvs hs hc hw, ← Finset.sum_smul,
    ← Polynomial.eval_finsetSum, Lagrange.sum_basis hvs hs, Polynomial.eval_one, one_smul]

/-- Constant reproduction for `Lagrange.nodalBarycentricEval`. -/
theorem nodalBarycentricEval_const {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (y : E) (x : F) :
    nodalBarycentricEval s v (fun _ ↦ y) x = y :=
  weightedBarycentricEval_const hvs hs one_ne_zero (fun _ _ ↦ (one_mul _).symm) y x

end WeightedDecidable

section WeightedReal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over `ℝ`, `Lagrange.weightedBarycentricEval` is `ContDiff ℝ ⊤` when `w` is a nonzero multiple
of `Lagrange.nodalWeight s v`. -/
theorem contDiff_weightedBarycentricEval [DecidableEq ι] {s : Finset ι} {v w : ι → ℝ}
    (hvs : Set.InjOn v s) (hs : s.Nonempty) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ i ∈ s, w i = c * nodalWeight s v i) (r : ι → E) :
    ContDiff ℝ ⊤ (weightedBarycentricEval s v w r) := by
  rw [show weightedBarycentricEval s v w r =
      fun x : ℝ ↦ ∑ i ∈ s, (Lagrange.basis s v i).eval x • r i from
    funext (weightedBarycentricEval_eq_sum_basis hvs hs hc hw r)]
  exact ContDiff.sum fun i _ ↦ (poly_eval_contDiff_top (Lagrange.basis s v i)).smul contDiff_const

/-- Removable singularity of the second-form barycentric quotient at any node `v j` (`j ∈ s`) with
nonzero weight `w j ≠ 0`. -/
theorem tendsto_weightedBarycentric_quotient_nhdsWithin {s : Finset ι} {v w : ι → ℝ}
    (hvs : Set.InjOn v s) (r : ι → E) {j : ι} (hj : j ∈ s) (hwj : w j ≠ 0) :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ i ∈ s, w i / (x - v i))⁻¹ • ∑ i ∈ s, (w i / (x - v i)) • r i)
      (𝓝[≠] (v j)) (𝓝 (r j)) := by
  classical
  let denAux : ℝ → ℝ := fun x ↦ w j + (x - v j) * ∑ i ∈ s.erase j, w i / (x - v i)
  let numAux : ℝ → E := fun x ↦ w j • r j + (x - v j) • ∑ i ∈ s.erase j, (w i / (x - v i)) • r i
  have hsub_ne : ∀ i ∈ s.erase j, v j - v i ≠ 0 := fun i hi ↦ by
    rcases Finset.mem_erase.mp hi with ⟨hij, his⟩
    exact sub_ne_zero.mpr fun hveq ↦ hij (hvs his hj hveq.symm)
  have hden_cont : ContinuousAt denAux (v j) :=
    continuousAt_const.add <| (continuousAt_id.sub continuousAt_const).mul <|
      continuousAt_finsetSum (s.erase j) fun i hi ↦
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (hsub_ne i hi)
  have hnum_cont : ContinuousAt numAux (v j) :=
    continuousAt_const.add <| (continuousAt_id.sub continuousAt_const).smul <|
      continuousAt_finsetSum (s.erase j) fun i hi ↦
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (hsub_ne i hi)).smul
          continuousAt_const
  have hden_val : denAux (v j) = w j := by simp [denAux]
  have hnum_val : numAux (v j) = w j • r j := by simp [numAux]
  have hcomb_cont : ContinuousAt (fun x ↦ (denAux x)⁻¹ • numAux x) (v j) :=
    (hden_cont.inv₀ (hden_val ▸ hwj)).smul hnum_cont
  have hcomb_val : (denAux (v j))⁻¹ • numAux (v j) = r j := by
    rw [hden_val, hnum_val, inv_smul_smul₀ hwj]
  refine (hcomb_val ▸ tendsto_nhdsWithin_of_tendsto_nhds hcomb_cont.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxv : x - v j ≠ 0 := sub_ne_zero.mpr hx
  have hden_eq : denAux x = (x - v j) * ∑ i ∈ s, w i / (x - v i) := by
    rw [← Finset.add_sum_erase _ _ hj, mul_add, mul_div_cancel₀ _ hxv]
  have hnum_eq : numAux x = (x - v j) • ∑ i ∈ s, (w i / (x - v i)) • r i := by
    rw [← Finset.add_sum_erase _ _ hj, smul_add, smul_smul, mul_div_cancel₀ _ hxv]
  rw [hden_eq, hnum_eq, inv_mul_smul_smul hxv]

/-- Specialization of `Lagrange.tendsto_weightedBarycentric_quotient_nhdsWithin` to scaled nodal
weights. -/
theorem tendsto_weightedBarycentric_quotient_nhdsWithin_of_nodalWeight [DecidableEq ι]
    {s : Finset ι} {v w : ι → ℝ} (hvs : Set.InjOn v s) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ i ∈ s, w i = c * nodalWeight s v i) (r : ι → E) {j : ι} (hj : j ∈ s) :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ i ∈ s, w i / (x - v i))⁻¹ • ∑ i ∈ s, (w i / (x - v i)) • r i)
      (𝓝[≠] (v j)) (𝓝 (r j)) :=
  tendsto_weightedBarycentric_quotient_nhdsWithin hvs r hj
    (by rw [hw j hj]; exact mul_ne_zero hc (nodalWeight_ne_zero hvs hj))

end WeightedReal

/-! ### 2. Squared-Difference Half-Grid Weights and Even Barycentric Evaluator -/

section EvenSymmetric

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Half-grid barycentric weights `∏ i ≠ j, (ρ j ^ 2 - ρ i ^ 2)⁻¹` defined as
`Lagrange.nodalWeight` on the squared nodes `i ↦ ρ i ^ 2`. -/
noncomputable def evenBarycentricWeight {m : ℕ} (ρ : Fin m → F) (j : Fin m) : F :=
  nodalWeight Finset.univ (fun i ↦ ρ i ^ 2) j

theorem evenBarycentricWeight_def {m : ℕ} (ρ : Fin m → F) (j : Fin m) :
    evenBarycentricWeight ρ j = ∏ i ∈ Finset.univ.erase j, (ρ j ^ 2 - ρ i ^ 2)⁻¹ := rfl

/-- Nonvanishing of `Lagrange.evenBarycentricWeight` when `i ↦ ρ i ^ 2` is injective. -/
theorem evenBarycentricWeight_ne_zero {m : ℕ} {ρ : Fin m → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (j : Fin m) : evenBarycentricWeight ρ j ≠ 0 :=
  nodalWeight_ne_zero hρ.injOn (Finset.mem_univ j)

private lemma erase_castSucc_erase_last {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin (n + 1))).erase i.castSucc).erase (Fin.last n) =
      ((Finset.univ : Finset (Fin n)).erase i).map Fin.castSuccEmb := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.castSuccEmb_apply]
  exact ⟨fun ⟨hkl, hki⟩ ↦ by
      obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hkl
      exact ⟨m, fun hmi ↦ hki (congrArg Fin.castSucc hmi), rfl⟩,
    by rintro ⟨m, hmi, rfl⟩; exact ⟨Fin.castSucc_ne_last m, fun h ↦ hmi (Fin.castSucc_inj.mp h)⟩⟩

/-- Factorization of `Lagrange.evenBarycentricWeight ρ i.castSucc` when `ρ (Fin.last n) = 0`. -/
theorem evenBarycentricWeight_castSucc_of_last_eq_zero {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) (i : Fin n) :
    evenBarycentricWeight ρ i.castSucc =
      (ρ i.castSucc ^ 2)⁻¹ * evenBarycentricWeight (fun k : Fin n ↦ ρ k.castSucc) i := by
  rw [evenBarycentricWeight_def, evenBarycentricWeight_def]
  have hlast_mem : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hlast_mem, hρn, zero_pow two_ne_zero, sub_zero,
    erase_castSucc_erase_last i, Finset.prod_map]
  rfl

/-- Formula for `Lagrange.evenBarycentricWeight ρ (Fin.last n)` when `ρ (Fin.last n) = 0`. -/
theorem evenBarycentricWeight_last_of_eq_zero {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) :
    evenBarycentricWeight ρ (Fin.last n) = (-1) ^ n * (∏ i : Fin n, ρ i.castSucc ^ 2)⁻¹ := by
  rw [evenBarycentricWeight_def]
  have herase : (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) =
      (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_map,
      Fin.castSuccEmb_apply]
    exact ⟨Fin.eq_castSucc_of_ne_last, by rintro ⟨m, rfl⟩; exact Fin.castSucc_ne_last m⟩
  rw [herase, Finset.prod_map, hρn, zero_pow two_ne_zero]
  have hfactor : ∀ i : Fin n, (0 - ρ (Fin.castSuccEmb i) ^ 2)⁻¹ =
      (-1 : F) * (ρ i.castSucc ^ 2)⁻¹ := fun i ↦ by
    rw [zero_sub, ← neg_one_mul, mul_inv, inv_neg, inv_one]; rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib]

/-- Half-grid weighted barycentric evaluator for even functions. -/
noncomputable def evenWeightedBarycentricEval {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E)
    (x : F) : E :=
  weightedBarycentricEval Finset.univ (fun i ↦ ρ i ^ 2) w f (x ^ 2)

theorem evenWeightedBarycentricEval_def {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E) (x : F) :
    evenWeightedBarycentricEval ρ w f x =
      weightedBarycentricEval Finset.univ (fun i ↦ ρ i ^ 2) w f (x ^ 2) := rfl

/-- Half-grid polynomial barycentric evaluator for even functions with canonical weights
`Lagrange.evenBarycentricWeight`. -/
noncomputable abbrev evenBarycentricEval {m : ℕ} (ρ : Fin m → F) (f : Fin m → E) (x : F) : E :=
  evenWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x

theorem evenBarycentricEval_def {m : ℕ} (ρ : Fin m → F) (f : Fin m → E) (x : F) :
    evenBarycentricEval ρ f x = evenWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x := rfl

/-- Quotient formula for `Lagrange.evenWeightedBarycentricEval` when `∀ j, x ^ 2 ≠ ρ j ^ 2`. -/
theorem evenWeightedBarycentricEval_of_forall_sq_ne {m : ℕ} {ρ : Fin m → F} (w : Fin m → F)
    (f : Fin m → E) {x : F} (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    evenWeightedBarycentricEval ρ w f x =
      (∑ j, w j / (x ^ 2 - ρ j ^ 2))⁻¹ • ∑ j, (w j / (x ^ 2 - ρ j ^ 2)) • f j :=
  weightedBarycentricEval_of_forall_ne w f fun j _ ↦ hx j

/-- Scalar quotient formula for `Lagrange.evenWeightedBarycentricEval` away from `±ρ j`. -/
theorem evenWeightedBarycentricEval_field_of_forall_sq_ne {m : ℕ} {ρ : Fin m → F}
    (w f : Fin m → F) {x : F} (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    evenWeightedBarycentricEval ρ w f x =
      (∑ j, w j / (x ^ 2 - ρ j ^ 2) * f j) / ∑ j, w j / (x ^ 2 - ρ j ^ 2) :=
  weightedBarycentricEval_field_of_forall_ne w f fun j _ ↦ hx j

@[simp, grind =]
theorem evenWeightedBarycentricEval_neg {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E) (x : F) :
    evenWeightedBarycentricEval ρ w f (-x) = evenWeightedBarycentricEval ρ w f x := by
  rw [evenWeightedBarycentricEval_def, evenWeightedBarycentricEval_def, neg_sq]

@[simp]
theorem evenWeightedBarycentricEval_node {m : ℕ} {ρ : Fin m → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (w : Fin m → F) (f : Fin m → E) (j : Fin m) :
    evenWeightedBarycentricEval ρ w f (ρ j) = f j :=
  weightedBarycentricEval_node hρ.injOn w f (Finset.mem_univ j)

/-- Evaluation of `Lagrange.evenWeightedBarycentricEval` at `-ρ j`. -/
theorem evenWeightedBarycentricEval_neg_node {m : ℕ} {ρ : Fin m → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (w : Fin m → F) (f : Fin m → E) (j : Fin m) :
    evenWeightedBarycentricEval ρ w f (-ρ j) = f j := by
  rw [evenWeightedBarycentricEval_neg, evenWeightedBarycentricEval_node hρ]

/-- Weight scale invariance of `Lagrange.evenWeightedBarycentricEval`. -/
theorem evenWeightedBarycentricEval_const_mul_weights {m : ℕ} {ρ w w' : Fin m → F} {c : F}
    (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin m → E) (x : F) :
    evenWeightedBarycentricEval ρ w' f x = evenWeightedBarycentricEval ρ w f x :=
  weightedBarycentricEval_const_mul_weights hc (fun j _ ↦ hw j) f (x ^ 2)

@[simp, grind =]
theorem evenWeightedBarycentricEval_zero {m : ℕ} (ρ w : Fin m → F) (x : F) :
    evenWeightedBarycentricEval ρ w (0 : Fin m → E) x = 0 :=
  weightedBarycentricEval_zero Finset.univ (fun i ↦ ρ i ^ 2) w (x ^ 2)

/-- Additivity of `Lagrange.evenWeightedBarycentricEval` in `f`. -/
theorem evenWeightedBarycentricEval_add {m : ℕ} (ρ w : Fin m → F) (f₁ f₂ : Fin m → E) (x : F) :
    evenWeightedBarycentricEval ρ w (f₁ + f₂) x =
      evenWeightedBarycentricEval ρ w f₁ x + evenWeightedBarycentricEval ρ w f₂ x :=
  weightedBarycentricEval_add Finset.univ (fun i ↦ ρ i ^ 2) w f₁ f₂ (x ^ 2)

/-- Scalar linearity of `Lagrange.evenWeightedBarycentricEval` in `f`. -/
theorem evenWeightedBarycentricEval_smul {m : ℕ} (ρ w : Fin m → F) (a : F) (f : Fin m → E)
    (x : F) :
    evenWeightedBarycentricEval ρ w (a • f) x = a • evenWeightedBarycentricEval ρ w f x :=
  weightedBarycentricEval_smul Finset.univ (fun i ↦ ρ i ^ 2) w a f (x ^ 2)

/-- Expansion of `Lagrange.evenWeightedBarycentricEval` in the squared-node Lagrange basis. -/
theorem evenWeightedBarycentricEval_eq_sum_basis {n : ℕ} {ρ w : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) {c : F} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) (x : F) :
    evenWeightedBarycentricEval ρ w f x =
      ∑ j, (Lagrange.basis Finset.univ (fun i ↦ ρ i ^ 2) j).eval (x ^ 2) • f j :=
  weightedBarycentricEval_eq_sum_basis hρ.injOn Finset.univ_nonempty hc (fun j _ ↦ hw j) f (x ^ 2)

/-- Scalar polynomial representation of `Lagrange.evenWeightedBarycentricEval` as `Q(x ^ 2)`. -/
theorem evenWeightedBarycentricEval_eq_eval_interpolate_sq {n : ℕ} {ρ w : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) {c : F} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → F) (x : F) :
    evenWeightedBarycentricEval ρ w f x =
      (Lagrange.interpolate Finset.univ (fun i ↦ ρ i ^ 2) f).eval (x ^ 2) :=
  weightedBarycentricEval_eq_eval_interpolate hρ.injOn Finset.univ_nonempty hc
    (fun j _ ↦ hw j) f (x ^ 2)

/-- Constant reproduction for `Lagrange.evenWeightedBarycentricEval`. -/
theorem evenWeightedBarycentricEval_const {n : ℕ} {ρ w : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) {c : F} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (y : E) (x : F) :
    evenWeightedBarycentricEval ρ w (fun _ ↦ y) x = y :=
  weightedBarycentricEval_const hρ.injOn Finset.univ_nonempty hc (fun j _ ↦ hw j) y (x ^ 2)

/-- Constant reproduction for `Lagrange.evenBarycentricEval`. -/
theorem evenBarycentricEval_const {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (y : E) (x : F) :
    evenBarycentricEval ρ (fun _ ↦ y) x = y :=
  evenWeightedBarycentricEval_const hρ one_ne_zero (fun _ ↦ (one_mul _).symm) y x

end EvenSymmetric

/-- Smooth (`ContDiff ℝ ⊤`) regularity of `Lagrange.evenWeightedBarycentricEval` over `ℝ`. -/
theorem contDiff_evenWeightedBarycentricEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ρ w : Fin (n + 1) → ℝ} (hρ : Function.Injective fun i ↦ ρ i ^ 2) {c : ℝ}
    (hc : c ≠ 0) (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (evenWeightedBarycentricEval ρ w f) :=
  (contDiff_weightedBarycentricEval hρ.injOn Finset.univ_nonempty hc
    (fun j _ ↦ hw j) f).comp (contDiff_id.pow 2)

/-! ### 3. Full Origin-Symmetric Grids, Weight Symmetries, and Even Lagrange Equivalence -/

section MirroredGrids

/-- Full `(2n + 1)`-point origin-symmetric grid extending `ρ : Fin (n + 1) → F`. -/
def mirroredOddGrid {F : Type*} [Neg F] {n : ℕ} (ρ : Fin (n + 1) → F) (k : Fin (2 * n + 1)) : F :=
  if hk : k.val ≤ n then ρ ⟨k.val, Nat.lt_succ_of_le hk⟩ else -ρ ⟨2 * n - k.val, by omega⟩

theorem mirroredOddGrid_def {F : Type*} [Neg F] {n : ℕ} (ρ : Fin (n + 1) → F)
    (k : Fin (2 * n + 1)) :
    mirroredOddGrid ρ k =
      if hk : k.val ≤ n then ρ ⟨k.val, Nat.lt_succ_of_le hk⟩
      else -ρ ⟨2 * n - k.val, by omega⟩ := rfl

/-- Even extension of half-grid samples `f : Fin (n + 1) → E` to `Fin (2 * n + 1)`. -/
def mirroredEvenDataOdd {E : Type*} {n : ℕ} (f : Fin (n + 1) → E) (k : Fin (2 * n + 1)) : E :=
  if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩ else f ⟨2 * n - k.val, by omega⟩

theorem mirroredEvenDataOdd_def {E : Type*} {n : ℕ} (f : Fin (n + 1) → E) (k : Fin (2 * n + 1)) :
    mirroredEvenDataOdd f k =
      if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩
      else f ⟨2 * n - k.val, by omega⟩ := rfl

/-- Odd extension of half-grid samples `f : Fin (n + 1) → E` to `Fin (2 * n + 1)`. -/
def mirroredOddDataOdd {E : Type*} [Neg E] {n : ℕ} (f : Fin (n + 1) → E)
    (k : Fin (2 * n + 1)) : E :=
  if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩ else -f ⟨2 * n - k.val, by omega⟩

theorem mirroredOddDataOdd_def {E : Type*} [Neg E] {n : ℕ} (f : Fin (n + 1) → E)
    (k : Fin (2 * n + 1)) :
    mirroredOddDataOdd f k =
      if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩
      else -f ⟨2 * n - k.val, by omega⟩ := rfl

/-- Full `(2n + 2)`-point origin-symmetric grid extending `ρ : Fin (n + 1) → F`. -/
def mirroredEvenGrid {F : Type*} [Neg F] {n : ℕ} (ρ : Fin (n + 1) → F)
    (k : Fin (2 * n + 2)) : F :=
  if hk : k.val ≤ n then ρ ⟨k.val, Nat.lt_succ_of_le hk⟩ else -ρ ⟨2 * n + 1 - k.val, by omega⟩

theorem mirroredEvenGrid_def {F : Type*} [Neg F] {n : ℕ} (ρ : Fin (n + 1) → F)
    (k : Fin (2 * n + 2)) :
    mirroredEvenGrid ρ k =
      if hk : k.val ≤ n then ρ ⟨k.val, Nat.lt_succ_of_le hk⟩
      else -ρ ⟨2 * n + 1 - k.val, by omega⟩ := rfl

/-- Even extension of half-grid samples `f : Fin (n + 1) → E` to `Fin (2 * n + 2)`. -/
def mirroredEvenDataEven {E : Type*} {n : ℕ} (f : Fin (n + 1) → E) (k : Fin (2 * n + 2)) : E :=
  if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩ else f ⟨2 * n + 1 - k.val, by omega⟩

theorem mirroredEvenDataEven_def {E : Type*} {n : ℕ} (f : Fin (n + 1) → E) (k : Fin (2 * n + 2)) :
    mirroredEvenDataEven f k =
      if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩
      else f ⟨2 * n + 1 - k.val, by omega⟩ := rfl

/-- Odd extension of half-grid samples `f : Fin (n + 1) → E` to `Fin (2 * n + 2)`. -/
def mirroredOddDataEven {E : Type*} [Neg E] {n : ℕ} (f : Fin (n + 1) → E)
    (k : Fin (2 * n + 2)) : E :=
  if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩ else -f ⟨2 * n + 1 - k.val, by omega⟩

theorem mirroredOddDataEven_def {E : Type*} [Neg E] {n : ℕ} (f : Fin (n + 1) → E)
    (k : Fin (2 * n + 2)) :
    mirroredOddDataEven f k =
      if hk : k.val ≤ n then f ⟨k.val, Nat.lt_succ_of_le hk⟩
      else -f ⟨2 * n + 1 - k.val, by omega⟩ := rfl

/-- Reflection antisymmetry `v (2n - k) = -v k` of `Lagrange.mirroredOddGrid` when `ρ n = 0`. -/
theorem mirroredOddGrid_rev {F : Type*} [AddGroup F] {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) (k : Fin (2 * n + 1)) :
    mirroredOddGrid ρ k.rev = -mirroredOddGrid ρ k := by
  have hrev : k.rev.val = 2 * n - k.val := by rw [Fin.val_rev]; omega
  rw [mirroredOddGrid_def, mirroredOddGrid_def]; split_ifs with h1 h2
  · have hk : k.val = n := by omega
    have e1 : (⟨k.rev.val, Nat.lt_succ_of_le h1⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp only [Fin.val_last]; omega
    have e2 : (⟨k.val, Nat.lt_succ_of_le h2⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp only [Fin.val_last, hk]
    rw [e1, e2, hρn, neg_zero]
  · rw [neg_neg]; congr 1; ext; dsimp; omega
  · congr 2; ext; dsimp; omega
  · omega

/-- Reflection antisymmetry `v (2n + 1 - k) = -v k` of `Lagrange.mirroredEvenGrid`. -/
theorem mirroredEvenGrid_rev {F : Type*} [InvolutiveNeg F] {n : ℕ} (ρ : Fin (n + 1) → F)
    (k : Fin (2 * n + 2)) : mirroredEvenGrid ρ k.rev = -mirroredEvenGrid ρ k := by
  have hrev : k.rev.val = 2 * n + 1 - k.val := by rw [Fin.val_rev]; omega
  rw [mirroredEvenGrid_def, mirroredEvenGrid_def]; split_ifs with h1 h2
  · omega
  · rw [neg_neg]; congr 1; ext; dsimp; omega
  · congr 2; ext; dsimp; omega
  · omega

section MirroredField

variable {F : Type*} [Field F]

private lemma self_ne_neg_of_ne_zero {a : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) : a ≠ -a :=
  fun h ↦ ha ((mul_eq_zero.mp (by linear_combination h : (2 : F) * a = 0)).resolve_left h2)

/-- Injectivity of `Lagrange.mirroredOddGrid ρ` when `(2 : F) ≠ 0`, `i ↦ ρ i ^ 2` is injective,
and `ρ (Fin.last n) = 0`. -/
theorem mirroredOddGrid_injective {n : ℕ} {ρ : Fin (n + 1) → F} (h2 : (2 : F) ≠ 0)
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0) :
    Function.Injective (mirroredOddGrid ρ) := by
  intro k₁ k₂ heq
  have hne_neg : ∀ j : Fin (n + 1), j ≠ Fin.last n → ρ j ≠ -ρ j := fun j hj ↦
    self_ne_neg_of_ne_zero h2 fun h0 ↦ hj (hρ (by dsimp; rw [h0, hρn]))
  rw [mirroredOddGrid_def, mirroredOddGrid_def] at heq; split_ifs at heq with hk1 hk2 hk2'
  · ext; exact Fin.mk.inj (hρ (by dsimp; rw [heq]))
  · have hij : (⟨k₁.val, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) = ⟨2 * n - k₂.val, by omega⟩ :=
      hρ (by dsimp; rw [heq, neg_sq])
    have hj_ne : (⟨k₁.val, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) ≠ Fin.last n := fun hl ↦ by
      have hv := Fin.mk.inj hij; have hl' := Fin.mk.inj hl; omega
    exact False.elim (hne_neg _ hj_ne (by rwa [← hij] at heq))
  · have hij : (⟨2 * n - k₁.val, by omega⟩ : Fin (n + 1)) = ⟨k₂.val, Nat.lt_succ_of_le hk2'⟩ :=
      hρ (by dsimp; rw [← heq, neg_sq])
    have hj_ne : (⟨k₂.val, Nat.lt_succ_of_le hk2'⟩ : Fin (n + 1)) ≠ Fin.last n := fun hl ↦ by
      have hv := Fin.mk.inj hij; have hl' := Fin.mk.inj hl; omega
    exact False.elim (hne_neg _ hj_ne (by rw [hij] at heq; exact heq.symm))
  · have hv := Fin.mk.inj (hρ (by dsimp; rw [neg_inj.mp heq]) :
      (⟨2 * n - k₁.val, by omega⟩ : Fin (n + 1)) = ⟨2 * n - k₂.val, by omega⟩)
    ext; omega

/-- Injectivity of `Lagrange.mirroredEvenGrid ρ` when `(2 : F) ≠ 0`, `i ↦ ρ i ^ 2` is injective,
and `∀ i, ρ i ≠ 0`. -/
theorem mirroredEvenGrid_injective {n : ℕ} {ρ : Fin (n + 1) → F} (h2 : (2 : F) ≠ 0)
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρ0 : ∀ i, ρ i ≠ 0) :
    Function.Injective (mirroredEvenGrid ρ) := by
  intro k₁ k₂ heq
  rw [mirroredEvenGrid_def, mirroredEvenGrid_def] at heq; split_ifs at heq with hk1 hk2 hk2'
  · ext; exact Fin.mk.inj (hρ (by dsimp; rw [heq]))
  · have hij : (⟨k₁.val, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) =
      ⟨2 * n + 1 - k₂.val, by omega⟩ := hρ (by dsimp; rw [heq, neg_sq])
    exact False.elim (self_ne_neg_of_ne_zero h2 (hρ0 _) (by rwa [← hij] at heq))
  · have hij : (⟨2 * n + 1 - k₁.val, by omega⟩ : Fin (n + 1)) =
      ⟨k₂.val, Nat.lt_succ_of_le hk2'⟩ := hρ (by dsimp; rw [← heq, neg_sq])
    exact False.elim (self_ne_neg_of_ne_zero h2 (hρ0 _) (by rw [hij] at heq; exact heq.symm))
  · have hv := Fin.mk.inj (hρ (by dsimp; rw [neg_inj.mp heq]) :
      (⟨2 * n + 1 - k₁.val, by omega⟩ : Fin (n + 1)) = ⟨2 * n + 1 - k₂.val, by omega⟩)
    ext; omega

private lemma nodalWeight_rev_of_neg {m : ℕ} {v : Fin m → F} (hv : ∀ k, v k.rev = -v k)
    (k : Fin m) :
    nodalWeight Finset.univ v k.rev = (-1 : F) ^ (m - 1) * nodalWeight Finset.univ v k := by
  simp only [nodalWeight]
  have hbij : (Finset.univ : Finset (Fin m)).erase k.rev =
      ((Finset.univ : Finset (Fin m)).erase k).map ⟨Fin.rev, Fin.rev_injective⟩ := by
    ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ha ↦ ⟨a.rev, fun h ↦ ha (by rw [← h, Fin.rev_rev]), Fin.rev_rev a⟩,
      by rintro ⟨b, hb, rfl⟩; exact fun h ↦ hb (Fin.rev_injective h)⟩
  rw [hbij, Finset.prod_map]; dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin m)).erase k,
      (v k.rev - v a.rev)⁻¹ = (-1 : F) * (v k - v a)⁻¹ := fun a _ ↦ by
    rw [hv k, hv a, show -v k - -v a = -(v k - v a) by ring, ← neg_one_mul, mul_inv, inv_neg,
      inv_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- Even symmetry `w (2n - k) = w k` of the full nodal weights on `Lagrange.mirroredOddGrid ρ`. -/
theorem nodalWeight_mirroredOddGrid_rev {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) (k : Fin (2 * n + 1)) :
    nodalWeight Finset.univ (mirroredOddGrid ρ) k.rev =
      nodalWeight Finset.univ (mirroredOddGrid ρ) k := by
  rw [nodalWeight_rev_of_neg (mirroredOddGrid_rev hρn) k, Nat.add_sub_cancel, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- Odd symmetry `w (2n + 1 - k) = -w k` of the full nodal weights on
`Lagrange.mirroredEvenGrid ρ`. -/
theorem nodalWeight_mirroredEvenGrid_rev {n : ℕ} (ρ : Fin (n + 1) → F) (k : Fin (2 * n + 2)) :
    nodalWeight Finset.univ (mirroredEvenGrid ρ) k.rev =
      -nodalWeight Finset.univ (mirroredEvenGrid ρ) k := by
  rw [nodalWeight_rev_of_neg (mirroredEvenGrid_rev ρ) k, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

private lemma prod_univ_erase_eq {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (a : α) (f : α → M) :
    ∏ x ∈ Finset.univ.erase a, f x = ∏ x : α, if x = a then 1 else f x := by
  rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ if x = a then 1 else f x) (Finset.mem_univ a)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
  simp only [hxa, ↓reduceIte]

private lemma prod_fin_even {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin (2 * n + 2) → M) :
    ∏ k : Fin (2 * n + 2), g k =
      ∏ i : Fin (n + 1), (g ⟨i.val, by omega⟩ * g ⟨2 * n + 1 - i.val, by omega⟩) := by
  let eL : Fin (n + 1) ↪ Fin (2 * n + 2) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let eR : Fin (n + 1) ↪ Fin (2 * n + 2) :=
    ⟨fun i ↦ ⟨2 * n + 1 - i.val, by omega⟩, fun a b h ↦ by
      have hv := Fin.mk.inj h; have := a.isLt; have := b.isLt; ext; omega⟩
  have hL : ∀ i, (eL i).val = i.val := fun _ ↦ rfl
  have hR : ∀ i, (eR i).val = 2 * n + 1 - i.val := fun _ ↦ rfl
  have hdisj : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, hL, hR]
    rintro k ⟨a, ha⟩ ⟨b, hb⟩; have := a.isLt; have := b.isLt; omega
  have huniv : (Finset.univ : Finset (Fin (2 * n + 2))) =
      Finset.univ.map eL ∪ Finset.univ.map eR := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
      Fin.ext_iff, hL, hR]
    by_cases hk : k.val < n + 1
    · exact Or.inl ⟨⟨k.val, hk⟩, rfl⟩
    · exact Or.inr ⟨⟨2 * n + 1 - k.val, by omega⟩, by dsimp; omega⟩
  rw [huniv, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
  rfl

private lemma prod_fin_odd {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin (2 * n + 1) → M) :
    ∏ k : Fin (2 * n + 1), g k =
      g ⟨n, by omega⟩ * ∏ i : Fin n, (g ⟨i.val, by omega⟩ * g ⟨2 * n - i.val, by omega⟩) := by
  let mid : Fin (2 * n + 1) := ⟨n, by omega⟩
  let eL : Fin n ↪ Fin (2 * n + 1) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let eR : Fin n ↪ Fin (2 * n + 1) :=
    ⟨fun i ↦ ⟨2 * n - i.val, by omega⟩, fun a b h ↦ by
      have hv := Fin.mk.inj h; have := a.isLt; have := b.isLt; ext; omega⟩
  have hL : ∀ i, (eL i).val = i.val := fun _ ↦ rfl
  have hR : ∀ i, (eR i).val = 2 * n - i.val := fun _ ↦ rfl
  have hmid_not : mid ∉ Finset.univ.map eL ∪ Finset.univ.map eR := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
      hL, hR, mid]
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> (have := a.isLt; omega)
  have hdisj : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, hL, hR]
    rintro k ⟨a, ha⟩ ⟨b, hb⟩; have := a.isLt; have := b.isLt; omega
  have huniv : (Finset.univ : Finset (Fin (2 * n + 1))) =
      insert mid (Finset.univ.map eL ∪ Finset.univ.map eR) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      true_and, true_iff, Fin.ext_iff, hL, hR, mid]
    rcases lt_trichotomy k.val n with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨⟨k.val, hlt⟩, rfl⟩)
    · exact Or.inl heq
    · exact Or.inr (Or.inr ⟨⟨2 * n - k.val, by omega⟩, by dsimp; omega⟩)
  rw [huniv, Finset.prod_insert hmid_not, Finset.prod_union hdisj, Finset.prod_map,
    Finset.prod_map, ← Finset.prod_mul_distrib]
  rfl

private lemma mirroredOddGrid_left {n : ℕ} (ρ : Fin (n + 1) → F) (i : Fin n) :
    mirroredOddGrid ρ ⟨i.val, by omega⟩ = ρ i.castSucc := by
  rw [mirroredOddGrid_def]; split_ifs with h
  · rfl
  · exact absurd (by omega : i.val ≤ n) h

private lemma mirroredOddGrid_right {n : ℕ} (ρ : Fin (n + 1) → F) (i : Fin n) :
    mirroredOddGrid ρ ⟨2 * n - i.val, by omega⟩ = -ρ i.castSucc := by
  rw [mirroredOddGrid_def]; split_ifs with h
  · dsimp at h; omega
  · congr 2; ext; dsimp; omega

private lemma mirroredOddGrid_mid {n : ℕ} {ρ : Fin (n + 1) → F} (hρn : ρ (Fin.last n) = 0) :
    mirroredOddGrid ρ ⟨n, by omega⟩ = 0 := by
  rw [mirroredOddGrid_def]; split_ifs with h
  · exact hρn
  · exact absurd le_rfl h

/-- Explicit half-grid factorization of the full nodal weights on `Lagrange.mirroredOddGrid ρ` for
`j < n`: `w j = 2⁻¹ * evenBarycentricWeight ρ j.castSucc`. -/
theorem nodalWeight_mirroredOddGrid_lt {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) (j : Fin n) :
    nodalWeight Finset.univ (mirroredOddGrid ρ) ⟨j.val, by omega⟩ =
      2⁻¹ * evenBarycentricWeight ρ j.castSucc := by
  rw [nodalWeight, prod_univ_erase_eq, prod_fin_odd,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hmid_ne : (⟨n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  have hrj_ne : (⟨2 * n - j.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  simp only [hmid_ne, hrj_ne, ↓reduceIte, one_mul, mirroredOddGrid_left,
    mirroredOddGrid_mid hρn, mirroredOddGrid_right, sub_zero, sub_neg_eq_add, ← two_mul]
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase j,
      (if (⟨i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨j.val, by omega⟩ then 1
        else (ρ j.castSucc - ρ i.castSucc)⁻¹) *
      (if (⟨2 * n - i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨j.val, by omega⟩ then 1
        else (ρ j.castSucc + ρ i.castSucc)⁻¹) = (ρ j.castSucc ^ 2 - ρ i.castSucc ^ 2)⁻¹ := by
    intro i hi
    have hij : i.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.val, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; exact hij
    have h2 : (⟨2 * n - i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.val, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; omega
    simp only [h1, h2, ↓reduceIte, ← mul_inv, mul_comm (ρ j.castSucc - _), ← sq_sub_sq]
  rw [Finset.prod_congr rfl hpair, evenBarycentricWeight_castSucc_of_last_eq_zero hρn j,
    evenBarycentricWeight_def, ← mul_assoc, ← mul_assoc]
  congr 1; rw [mul_inv, sq, mul_inv]; ring

/-- Explicit half-grid factorization of the full nodal weight at the midpoint `n` of
`Lagrange.mirroredOddGrid ρ`: `w n = (-1) ^ n * (∏ i : Fin n, ρ i.castSucc ^ 2)⁻¹`, which equals
`evenBarycentricWeight ρ (Fin.last n)`. -/
theorem nodalWeight_mirroredOddGrid_last {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρn : ρ (Fin.last n) = 0) :
    nodalWeight Finset.univ (mirroredOddGrid ρ) ⟨n, by omega⟩ =
      (-1) ^ n * (∏ i : Fin n, ρ i.castSucc ^ 2)⁻¹ ∧
    nodalWeight Finset.univ (mirroredOddGrid ρ) ⟨n, by omega⟩ =
      evenBarycentricWeight ρ (Fin.last n) := by
  have hmain : nodalWeight Finset.univ (mirroredOddGrid ρ) ⟨n, by omega⟩ =
      evenBarycentricWeight ρ (Fin.last n) := by
    rw [nodalWeight, prod_univ_erase_eq, prod_fin_odd]
    simp only [↓reduceIte, one_mul, mirroredOddGrid_mid hρn, mirroredOddGrid_left,
      mirroredOddGrid_right, zero_sub, sub_neg_eq_add, zero_add]
    have hpair : ∀ i : Fin n,
        (if (⟨i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨n, by omega⟩ then 1 else (-ρ i.castSucc)⁻¹) *
        (if (⟨2 * n - i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨n, by omega⟩ then 1
          else (ρ i.castSucc)⁻¹) = (-1 : F) * (ρ i.castSucc ^ 2)⁻¹ := fun i ↦ by
      have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      have h2 : (⟨2 * n - i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      simp only [h1, h2, ↓reduceIte]
      rw [← mul_inv, neg_mul, ← sq, ← neg_one_mul, mul_inv, inv_neg, inv_one]
    simp_rw [hpair]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, evenBarycentricWeight_last_of_eq_zero hρn]
  exact ⟨hmain.trans (evenBarycentricWeight_last_of_eq_zero hρn), hmain⟩

/-- Explicit half-grid factorization of the full nodal weights on `Lagrange.mirroredEvenGrid ρ`:
`w j = (2 * ρ j)⁻¹ * evenBarycentricWeight ρ j` for every `j : Fin (n + 1)`. -/
theorem nodalWeight_mirroredEvenGrid_left {n : ℕ} (ρ : Fin (n + 1) → F) (j : Fin (n + 1)) :
    nodalWeight Finset.univ (mirroredEvenGrid ρ) ⟨j.val, by omega⟩ =
      (2 * ρ j)⁻¹ * evenBarycentricWeight ρ j := by
  have hL_grid : ∀ i : Fin (n + 1), mirroredEvenGrid ρ ⟨i.val, by omega⟩ = ρ i := fun i ↦ by
    rw [mirroredEvenGrid_def]; split_ifs with h
    · rfl
    · exact absurd (Nat.le_of_lt_succ i.isLt) h
  have hR_grid : ∀ i : Fin (n + 1),
      mirroredEvenGrid ρ ⟨2 * n + 1 - i.val, by omega⟩ = -ρ i := fun i ↦ by
    rw [mirroredEvenGrid_def]; split_ifs with h
    · dsimp at h; omega
    · congr 2; ext; dsimp; omega
  rw [nodalWeight, prod_univ_erase_eq, prod_fin_even,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrj_ne : (⟨2 * n + 1 - j.val, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨j.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  simp only [hrj_ne, ↓reduceIte, one_mul, hL_grid, hR_grid, sub_neg_eq_add, ← two_mul]
  congr 1; rw [evenBarycentricWeight_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hij : i.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨j.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; exact hij
  have h2 : (⟨2 * n + 1 - i.val, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨j.val, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  simp only [h1, h2, ↓reduceIte, ← mul_inv, mul_comm (ρ j - _), ← sq_sub_sq]

private lemma degree_comp_X_sq_le {m : ℕ} {v : Fin (m + 1) → F} (hv : Function.Injective v)
    (r : Fin (m + 1) → F) :
    ((Lagrange.interpolate Finset.univ v r).comp (X ^ 2)).degree ≤ ((2 * m : ℕ) : WithBot ℕ) := by
  have hdeg : (Lagrange.interpolate Finset.univ v r).degree ≤ (m : WithBot ℕ) := by
    convert Lagrange.degree_interpolate_le r hv.injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hnat : (Lagrange.interpolate Finset.univ v r).natDegree ≤ m :=
    Polynomial.natDegree_le_iff_degree_le.mpr hdeg
  have hcomp_nat : ((Lagrange.interpolate Finset.univ v r).comp (X ^ 2)).natDegree ≤ 2 * m := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; omega
  exact Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hcomp_nat)

private lemma degree_comp_X_sq_lt {m k : ℕ} {v : Fin (m + 1) → F} (hv : Function.Injective v)
    (r : Fin (m + 1) → F) (hk : 2 * m < k) :
    ((Lagrange.interpolate Finset.univ v r).comp (X ^ 2)).degree < (k : WithBot ℕ) :=
  (degree_comp_X_sq_le hv r).trans_lt (Nat.cast_lt.mpr hk)

private lemma eval_eq_eval_interpolate_fin {m : ℕ} {v : Fin m → F} (hv : Function.Injective v)
    {d : Fin m → F} {P : F[X]} (hdeg : P.degree < (m : WithBot ℕ))
    (hnodes : ∀ k, P.eval (v k) = d k) (x : F) :
    P.eval x = (Lagrange.interpolate Finset.univ v d).eval x := by
  have hcard : P.degree < #(Finset.univ : Finset (Fin m)) := by
    rwa [Finset.card_univ, Fintype.card_fin]
  rw [← Lagrange.eq_interpolate_of_eval_eq d hv.injOn hcard fun k _ ↦ hnodes k]

/-- Exact agreement of `Lagrange.evenWeightedBarycentricEval` (with scaled half-grid weights) and
the full `(2n + 1)`-point Lagrange interpolant on `Lagrange.mirroredOddGrid ρ` at every `x : F`. -/
theorem evenWeightedBarycentricEval_eq_eval_interpolate_odd {n : ℕ} {ρ w : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0)
    {c : F} (hc : c ≠ 0) (hw : ∀ j, w j = c * evenBarycentricWeight ρ j)
    (f : Fin (n + 1) → F) (x : F) :
    evenWeightedBarycentricEval ρ w f x =
      (Lagrange.interpolate Finset.univ (mirroredOddGrid ρ) (mirroredEvenDataOdd f)).eval x := by
  have hP_eval : ∀ y : F,
      ((Lagrange.interpolate Finset.univ (fun i ↦ ρ i ^ 2) f).comp (X ^ 2)).eval y =
        evenWeightedBarycentricEval ρ w f y := fun y ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
      evenWeightedBarycentricEval_eq_eval_interpolate_sq hρ hc hw f y]
  rw [← hP_eval x]
  refine eval_eq_eval_interpolate_fin (mirroredOddGrid_injective h2 hρ hρn)
    (degree_comp_X_sq_lt hρ f (by omega)) (fun k ↦ ?_) x
  rw [hP_eval, mirroredOddGrid_def, mirroredEvenDataOdd_def]; split_ifs with hk
  · exact evenWeightedBarycentricEval_node hρ w f ⟨k.val, Nat.lt_succ_of_le hk⟩
  · exact evenWeightedBarycentricEval_neg_node hρ w f ⟨2 * n - k.val, by omega⟩

/-- Specialization of `Lagrange.evenWeightedBarycentricEval_eq_eval_interpolate_odd` to
`Lagrange.evenBarycentricEval`. -/
theorem evenBarycentricEval_eq_eval_interpolate_odd {n : ℕ} {ρ : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0)
    (f : Fin (n + 1) → F) (x : F) :
    evenBarycentricEval ρ f x =
      (Lagrange.interpolate Finset.univ (mirroredOddGrid ρ) (mirroredEvenDataOdd f)).eval x :=
  evenWeightedBarycentricEval_eq_eval_interpolate_odd h2 hρ hρn one_ne_zero
    (fun _ ↦ (one_mul _).symm) f x

/-- Exact agreement of `Lagrange.evenWeightedBarycentricEval` (with scaled half-grid weights) and
the full `(2n + 2)`-point Lagrange interpolant on `Lagrange.mirroredEvenGrid ρ` at every `x : F`. -/
theorem evenWeightedBarycentricEval_eq_eval_interpolate_even {n : ℕ} {ρ w : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρ0 : ∀ i, ρ i ≠ 0)
    {c : F} (hc : c ≠ 0) (hw : ∀ j, w j = c * evenBarycentricWeight ρ j)
    (f : Fin (n + 1) → F) (x : F) :
    evenWeightedBarycentricEval ρ w f x =
      (Lagrange.interpolate Finset.univ (mirroredEvenGrid ρ) (mirroredEvenDataEven f)).eval x := by
  have hP_eval : ∀ y : F,
      ((Lagrange.interpolate Finset.univ (fun i ↦ ρ i ^ 2) f).comp (X ^ 2)).eval y =
        evenWeightedBarycentricEval ρ w f y := fun y ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
      evenWeightedBarycentricEval_eq_eval_interpolate_sq hρ hc hw f y]
  rw [← hP_eval x]
  refine eval_eq_eval_interpolate_fin (mirroredEvenGrid_injective h2 hρ hρ0)
    (degree_comp_X_sq_lt hρ f (by omega)) (fun k ↦ ?_) x
  rw [hP_eval, mirroredEvenGrid_def, mirroredEvenDataEven_def]; split_ifs with hk
  · exact evenWeightedBarycentricEval_node hρ w f ⟨k.val, Nat.lt_succ_of_le hk⟩
  · exact evenWeightedBarycentricEval_neg_node hρ w f ⟨2 * n + 1 - k.val, by omega⟩

/-- Specialization of `Lagrange.evenWeightedBarycentricEval_eq_eval_interpolate_even` to
`Lagrange.evenBarycentricEval`. -/
theorem evenBarycentricEval_eq_eval_interpolate_even {n : ℕ} {ρ : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρ0 : ∀ i, ρ i ≠ 0)
    (f : Fin (n + 1) → F) (x : F) :
    evenBarycentricEval ρ f x =
      (Lagrange.interpolate Finset.univ (mirroredEvenGrid ρ) (mirroredEvenDataEven f)).eval x :=
  evenWeightedBarycentricEval_eq_eval_interpolate_even h2 hρ hρ0 one_ne_zero
    (fun _ ↦ (one_mul _).symm) f x

end MirroredField

end MirroredGrids

/-! ### 4. Odd Symmetric Half-Grid Barycentric Evaluators -/

section OddSymmetric

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Half-grid weighted barycentric evaluator for odd functions on origin-excluding grids. -/
noncomputable def oddNoOriginWeightedBarycentricEval {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E)
    (x : F) : E :=
  x • evenWeightedBarycentricEval ρ w (fun i ↦ (ρ i)⁻¹ • f i) x

theorem oddNoOriginWeightedBarycentricEval_def {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E)
    (x : F) :
    oddNoOriginWeightedBarycentricEval ρ w f x =
      x • evenWeightedBarycentricEval ρ w (fun i ↦ (ρ i)⁻¹ • f i) x := rfl

/-- Half-grid polynomial barycentric evaluator for odd functions on origin-excluding grids with
canonical weights `Lagrange.evenBarycentricWeight`. -/
noncomputable abbrev oddNoOriginBarycentricEval {m : ℕ} (ρ : Fin m → F) (f : Fin m → E)
    (x : F) : E :=
  oddNoOriginWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x

theorem oddNoOriginBarycentricEval_def {m : ℕ} (ρ : Fin m → F) (f : Fin m → E) (x : F) :
    oddNoOriginBarycentricEval ρ f x =
      oddNoOriginWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x := rfl

/-- Quotient formula for `Lagrange.oddNoOriginWeightedBarycentricEval` away from `±ρ j`. -/
theorem oddNoOriginWeightedBarycentricEval_of_forall_sq_ne {m : ℕ} {ρ : Fin m → F} (w : Fin m → F)
    (f : Fin m → E) {x : F} (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    oddNoOriginWeightedBarycentricEval ρ w f x =
      x • (∑ j, w j / (x ^ 2 - ρ j ^ 2))⁻¹ •
        ∑ j, (w j / (ρ j * (x ^ 2 - ρ j ^ 2))) • f j := by
  rw [oddNoOriginWeightedBarycentricEval_def, evenWeightedBarycentricEval_of_forall_sq_ne w _ hx]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (x ^ 2 - ρ j ^ 2)⁻¹]

/-- Scalar quotient formula for `Lagrange.oddNoOriginWeightedBarycentricEval` away from `±ρ j`. -/
theorem oddNoOriginWeightedBarycentricEval_field_of_forall_sq_ne {m : ℕ} {ρ : Fin m → F}
    (w f : Fin m → F) {x : F} (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    oddNoOriginWeightedBarycentricEval ρ w f x =
      x * ((∑ j, w j / (ρ j * (x ^ 2 - ρ j ^ 2)) * f j) / ∑ j, w j / (x ^ 2 - ρ j ^ 2)) := by
  rw [oddNoOriginWeightedBarycentricEval_of_forall_sq_ne w f hx]
  simp only [smul_eq_mul, inv_mul_eq_div]

@[simp, grind =]
theorem oddNoOriginWeightedBarycentricEval_zero {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E) :
    oddNoOriginWeightedBarycentricEval ρ w f 0 = 0 := by
  rw [oddNoOriginWeightedBarycentricEval_def, zero_smul]

@[simp, grind =]
theorem oddNoOriginWeightedBarycentricEval_neg {m : ℕ} (ρ w : Fin m → F) (f : Fin m → E) (x : F) :
    oddNoOriginWeightedBarycentricEval ρ w f (-x) =
      -oddNoOriginWeightedBarycentricEval ρ w f x := by
  rw [oddNoOriginWeightedBarycentricEval_def, oddNoOriginWeightedBarycentricEval_def,
    evenWeightedBarycentricEval_neg, neg_smul]

@[simp]
theorem oddNoOriginWeightedBarycentricEval_node {m : ℕ} {ρ : Fin m → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (w : Fin m → F) (f : Fin m → E) {j : Fin m}
    (hρj : ρ j ≠ 0) :
    oddNoOriginWeightedBarycentricEval ρ w f (ρ j) = f j := by
  rw [oddNoOriginWeightedBarycentricEval_def, evenWeightedBarycentricEval_node hρ,
    smul_inv_smul₀ hρj]

/-- Evaluation of `Lagrange.oddNoOriginWeightedBarycentricEval` at `-ρ j`. -/
theorem oddNoOriginWeightedBarycentricEval_neg_node {m : ℕ} {ρ : Fin m → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (w : Fin m → F) (f : Fin m → E) {j : Fin m}
    (hρj : ρ j ≠ 0) :
    oddNoOriginWeightedBarycentricEval ρ w f (-ρ j) = -f j := by
  rw [oddNoOriginWeightedBarycentricEval_neg, oddNoOriginWeightedBarycentricEval_node hρ w f hρj]

/-- Weight scale invariance of `Lagrange.oddNoOriginWeightedBarycentricEval`. -/
theorem oddNoOriginWeightedBarycentricEval_const_mul_weights {m : ℕ} {ρ w w' : Fin m → F} {c : F}
    (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin m → E) (x : F) :
    oddNoOriginWeightedBarycentricEval ρ w' f x = oddNoOriginWeightedBarycentricEval ρ w f x := by
  rw [oddNoOriginWeightedBarycentricEval_def, oddNoOriginWeightedBarycentricEval_def,
    evenWeightedBarycentricEval_const_mul_weights hc hw]

private lemma degree_X_mul_comp_X_sq_lt {m k : ℕ} {v : Fin (m + 1) → F} (hv : Function.Injective v)
    (r : Fin (m + 1) → F) (hk : 2 * m + 1 < k) :
    (X * (Lagrange.interpolate Finset.univ v r).comp (X ^ 2)).degree < (k : WithBot ℕ) := by
  refine (Polynomial.degree_mul_le X _).trans_lt ?_
  rw [Polynomial.degree_X, ← Nat.cast_one]
  refine (add_le_add le_rfl (degree_comp_X_sq_le hv r)).trans_lt ?_
  rw [← Nat.cast_add]; exact Nat.cast_lt.mpr (by omega)

/-- Exact agreement of `Lagrange.oddNoOriginWeightedBarycentricEval` (with scaled half-grid
weights) and the full `(2n + 2)`-point Lagrange interpolant on `Lagrange.mirroredEvenGrid ρ` at
every `x : F`. -/
theorem oddNoOriginWeightedBarycentricEval_eq_eval_interpolate {n : ℕ} {ρ w : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρ0 : ∀ i, ρ i ≠ 0) {c : F}
    (hc : c ≠ 0) (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → F) (x : F) :
    oddNoOriginWeightedBarycentricEval ρ w f x =
      (Lagrange.interpolate Finset.univ (mirroredEvenGrid ρ) (mirroredOddDataEven f)).eval x := by
  have hP_eval : ∀ y : F,
      (X * (Lagrange.interpolate Finset.univ (fun i ↦ ρ i ^ 2)
        (fun i ↦ (ρ i)⁻¹ * f i)).comp (X ^ 2)).eval y =
        oddNoOriginWeightedBarycentricEval ρ w f y := fun y ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, oddNoOriginWeightedBarycentricEval_def, smul_eq_mul,
      evenWeightedBarycentricEval_eq_eval_interpolate_sq hρ hc hw _ y]; rfl
  rw [← hP_eval x]
  refine eval_eq_eval_interpolate_fin (mirroredEvenGrid_injective h2 hρ hρ0)
    (degree_X_mul_comp_X_sq_lt hρ _ (by omega)) (fun k ↦ ?_) x
  rw [hP_eval, mirroredEvenGrid_def, mirroredOddDataEven_def]; split_ifs with hk
  · exact oddNoOriginWeightedBarycentricEval_node hρ w f (hρ0 ⟨k.val, Nat.lt_succ_of_le hk⟩)
  · exact oddNoOriginWeightedBarycentricEval_neg_node hρ w f (hρ0 ⟨2 * n + 1 - k.val, by omega⟩)

/-- Specialization of `Lagrange.oddNoOriginWeightedBarycentricEval_eq_eval_interpolate` to
`Lagrange.oddNoOriginBarycentricEval`. -/
theorem oddNoOriginBarycentricEval_eq_eval_interpolate {n : ℕ} {ρ : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρ0 : ∀ i, ρ i ≠ 0)
    (f : Fin (n + 1) → F) (x : F) :
    oddNoOriginBarycentricEval ρ f x =
      (Lagrange.interpolate Finset.univ (mirroredEvenGrid ρ) (mirroredOddDataEven f)).eval x :=
  oddNoOriginWeightedBarycentricEval_eq_eval_interpolate h2 hρ hρ0 one_ne_zero
    (fun _ ↦ (one_mul _).symm) f x

/-- Half-grid weighted barycentric evaluator for odd functions on origin-including grids
(`ρ n = 0`, `f n = 0`). -/
noncomputable def oddOriginWeightedBarycentricEval {n : ℕ} (ρ w : Fin (n + 1) → F)
    (f : Fin (n + 1) → E) (x : F) : E := by
  classical
  exact if x = 0 then 0
    else if h : ∃ j : Fin (n + 1), x ^ 2 = ρ j ^ 2 then
      (if x = ρ h.choose then f h.choose else -f h.choose)
    else
      x • (∑ j, w j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2))⁻¹ •
        ∑ j, (w j * ρ j / (x ^ 2 - ρ j ^ 2)) • f j

theorem oddOriginWeightedBarycentricEval_def {n : ℕ} (ρ w : Fin (n + 1) → F) (f : Fin (n + 1) → E)
    (x : F) :
    oddOriginWeightedBarycentricEval ρ w f x =
      by classical exact if x = 0 then 0
        else if h : ∃ j : Fin (n + 1), x ^ 2 = ρ j ^ 2 then
          (if x = ρ h.choose then f h.choose else -f h.choose)
        else
          x • (∑ j, w j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2))⁻¹ •
            ∑ j, (w j * ρ j / (x ^ 2 - ρ j ^ 2)) • f j := rfl

/-- Half-grid polynomial barycentric evaluator for odd functions on origin-including grids with
canonical weights `Lagrange.evenBarycentricWeight`. -/
noncomputable abbrev oddOriginBarycentricEval {n : ℕ} (ρ : Fin (n + 1) → F) (f : Fin (n + 1) → E)
    (x : F) : E :=
  oddOriginWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x

theorem oddOriginBarycentricEval_def {n : ℕ} (ρ : Fin (n + 1) → F) (f : Fin (n + 1) → E)
    (x : F) :
    oddOriginBarycentricEval ρ f x =
      oddOriginWeightedBarycentricEval ρ (evenBarycentricWeight ρ) f x := rfl

@[simp, grind =]
theorem oddOriginWeightedBarycentricEval_zero {n : ℕ} (ρ w : Fin (n + 1) → F)
    (f : Fin (n + 1) → E) :
    oddOriginWeightedBarycentricEval ρ w f 0 = 0 := by
  rw [oddOriginWeightedBarycentricEval_def]; simp

@[simp, grind =]
theorem oddOriginWeightedBarycentricEval_neg {n : ℕ} (ρ w : Fin (n + 1) → F) (f : Fin (n + 1) → E)
    (x : F) :
    oddOriginWeightedBarycentricEval ρ w f (-x) = -oddOriginWeightedBarycentricEval ρ w f x := by
  classical
  by_cases hchar : (2 : F) = 0
  · have h1 : (-1 : F) = 1 := by linear_combination -hchar
    have hnegF : -x = x := by rw [← neg_one_mul, h1, one_mul]
    have hnegE : ∀ y : E, -y = y := fun y ↦ by rw [← neg_one_smul F y, h1, one_smul]
    rw [hnegF, hnegE]
  · by_cases hx0 : x = 0
    · subst hx0; simp
    · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
      rw [oddOriginWeightedBarycentricEval_def, oddOriginWeightedBarycentricEval_def]
      simp only [hx0, hnx0, ↓reduceIte, neg_sq]
      split_ifs with hex h1 h2 h2'
      · have h2x : (2 : F) * x = 0 := by linear_combination h2 - h1
        exact absurd ((mul_eq_zero.mp h2x).resolve_left hchar) hx0
      · rw [neg_neg]
      · rfl
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hex.choose_spec with hpos | hneg
        · exact absurd hpos h2'
        · exact absurd (by linear_combination -hneg) h1
      · rw [neg_smul]

/-- Quotient formula for `Lagrange.oddOriginWeightedBarycentricEval` away from `0` and `±ρ j`. -/
theorem oddOriginWeightedBarycentricEval_of_forall_sq_ne {n : ℕ} {ρ : Fin (n + 1) → F}
    (w : Fin (n + 1) → F) (f : Fin (n + 1) → E) {x : F} (hx0 : x ≠ 0)
    (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    oddOriginWeightedBarycentricEval ρ w f x =
      x • (∑ j, w j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2))⁻¹ •
        ∑ j, (w j * ρ j / (x ^ 2 - ρ j ^ 2)) • f j := by
  classical
  rw [oddOriginWeightedBarycentricEval_def]; split_ifs with h0 hex hxr
  · exact absurd h0 hx0
  · rcases hex with ⟨j, hj⟩; exact absurd hj (hx j)
  · rcases hex with ⟨j, hj⟩; exact absurd hj (hx j)
  · rfl

/-- Scalar quotient formula for `Lagrange.oddOriginWeightedBarycentricEval` away from `0` and
`±ρ j`. -/
theorem oddOriginWeightedBarycentricEval_field_of_forall_sq_ne {n : ℕ} {ρ : Fin (n + 1) → F}
    (w f : Fin (n + 1) → F) {x : F} (hx0 : x ≠ 0) (hx : ∀ j, x ^ 2 ≠ ρ j ^ 2) :
    oddOriginWeightedBarycentricEval ρ w f x =
      x * ((∑ j, w j * ρ j / (x ^ 2 - ρ j ^ 2) * f j) /
        ∑ j, w j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2)) := by
  rw [oddOriginWeightedBarycentricEval_of_forall_sq_ne w f hx0 hx]
  simp only [smul_eq_mul, inv_mul_eq_div]

private lemma oddOriginWeightedBarycentricEval_node_of_ne_zero {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (w : Fin (n + 1) → F) (f : Fin (n + 1) → E)
    {j : Fin (n + 1)} (hρj : ρ j ≠ 0) :
    oddOriginWeightedBarycentricEval ρ w f (ρ j) = f j := by
  classical
  rw [oddOriginWeightedBarycentricEval_def]; split_ifs with h0 hex hxr
  · exact absurd h0 hρj
  · exact congrArg f (hρ hex.choose_spec.symm)
  · exact absurd (congrArg ρ (hρ hex.choose_spec)) hxr
  · exact absurd ⟨j, rfl⟩ hex

@[simp]
theorem oddOriginWeightedBarycentricEval_node {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0) (w : Fin (n + 1) → F)
    {f : Fin (n + 1) → E} (hfn : f (Fin.last n) = 0) (j : Fin (n + 1)) :
    oddOriginWeightedBarycentricEval ρ w f (ρ j) = f j := by
  by_cases hρj : ρ j = 0
  · have hj : j = Fin.last n := hρ (by dsimp; rw [hρj, hρn])
    rw [hρj, oddOriginWeightedBarycentricEval_zero, hj, hfn]
  · exact oddOriginWeightedBarycentricEval_node_of_ne_zero hρ w f hρj

/-- Evaluation of `Lagrange.oddOriginWeightedBarycentricEval` at `-ρ j`. -/
theorem oddOriginWeightedBarycentricEval_neg_node {n : ℕ} {ρ : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0) (w : Fin (n + 1) → F)
    {f : Fin (n + 1) → E} (hfn : f (Fin.last n) = 0) (j : Fin (n + 1)) :
    oddOriginWeightedBarycentricEval ρ w f (-ρ j) = -f j := by
  rw [oddOriginWeightedBarycentricEval_neg, oddOriginWeightedBarycentricEval_node hρ hρn w hfn j]

/-- Weight scale invariance of `Lagrange.oddOriginWeightedBarycentricEval`. -/
theorem oddOriginWeightedBarycentricEval_const_mul_weights {n : ℕ} {ρ w w' : Fin (n + 1) → F}
    {c : F} (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin (n + 1) → E) (x : F) :
    oddOriginWeightedBarycentricEval ρ w' f x = oddOriginWeightedBarycentricEval ρ w f x := by
  classical
  rw [oddOriginWeightedBarycentricEval_def, oddOriginWeightedBarycentricEval_def]
  split_ifs with hx0 hex hxr
  · rfl
  · rfl
  · rfl
  · have hden : ∑ j, w' j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2) =
        c * ∑ j, w j * ρ j ^ 2 / (x ^ 2 - ρ j ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j, mul_assoc, mul_div_assoc]
    have hnum : ∑ j, (w' j * ρ j / (x ^ 2 - ρ j ^ 2)) • f j =
        c • ∑ j, (w j * ρ j / (x ^ 2 - ρ j ^ 2)) • f j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j, mul_assoc, mul_div_assoc, mul_smul]
    rw [hden, hnum, inv_mul_smul_smul hc]

/-- Key half-grid bridge identity: when `ρ (Fin.last n) = 0`, `i ↦ ρ i ^ 2` is injective, and `w`
is a nonzero multiple of `Lagrange.evenBarycentricWeight ρ`,
`Lagrange.oddOriginWeightedBarycentricEval ρ w f x` equals
`x • evenBarycentricEval (fun i : Fin n ↦ ρ i.castSucc) (fun i ↦ (ρ i.castSucc)⁻¹ • f i.castSucc) x`
for every `x : F`. -/
theorem oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval {n : ℕ}
    {ρ w : Fin (n + 1) → F} (hρ : Function.Injective fun i ↦ ρ i ^ 2)
    (hρn : ρ (Fin.last n) = 0) {c : F} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) (x : F) :
    oddOriginWeightedBarycentricEval ρ w f x =
      x • evenBarycentricEval (fun i : Fin n ↦ ρ i.castSucc)
        (fun i : Fin n ↦ (ρ i.castSucc)⁻¹ • f i.castSucc) x := by
  have hρ'_inj : Function.Injective fun i : Fin n ↦ ρ i.castSucc ^ 2 := fun a b hab ↦
    Fin.castSucc_inj.mp (hρ hab)
  have hρ'_ne : ∀ i : Fin n, ρ i.castSucc ≠ 0 := fun i hi0 ↦
    Fin.castSucc_ne_last i <| hρ <| by dsimp; rw [hi0, hρn]
  rw [oddOriginWeightedBarycentricEval_const_mul_weights hc hw, evenBarycentricEval_def]
  by_cases hx0 : x = 0
  · subst hx0; rw [oddOriginWeightedBarycentricEval_zero, zero_smul]
  · by_cases hex : ∃ j : Fin (n + 1), x ^ 2 = ρ j ^ 2
    · rcases hex with ⟨j, hj_sq⟩
      have hj_ne : j ≠ Fin.last n := fun hjl ↦ hx0 <| sq_eq_zero_iff.mp <| by
        rw [hj_sq, hjl, hρn, zero_pow two_ne_zero]
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj_ne
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj_sq with rfl | rfl
      · rw [oddOriginWeightedBarycentricEval_node_of_ne_zero hρ _ f (hρ'_ne i),
          evenWeightedBarycentricEval_node hρ'_inj _ _ i, smul_inv_smul₀ (hρ'_ne i)]
      · rw [oddOriginWeightedBarycentricEval_neg,
          oddOriginWeightedBarycentricEval_node_of_ne_zero hρ _ f (hρ'_ne i),
          evenWeightedBarycentricEval_neg_node hρ'_inj _ _ i, neg_smul, smul_inv_smul₀ (hρ'_ne i)]
    · have hx_all : ∀ j : Fin (n + 1), x ^ 2 ≠ ρ j ^ 2 := fun j hj ↦ hex ⟨j, hj⟩
      have hx_sub : ∀ i : Fin n, x ^ 2 ≠ ρ i.castSucc ^ 2 := fun i ↦ hx_all i.castSucc
      rw [oddOriginWeightedBarycentricEval_of_forall_sq_ne _ f hx0 hx_all,
        evenWeightedBarycentricEval_of_forall_sq_ne _ _ hx_sub]
      congr 1
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hρn, zero_pow two_ne_zero, mul_zero,
        zero_div, zero_smul, add_zero, add_zero]
      have hden_eq : ∀ i : Fin n,
          evenBarycentricWeight ρ i.castSucc * ρ i.castSucc ^ 2 / (x ^ 2 - ρ i.castSucc ^ 2) =
            evenBarycentricWeight (fun k : Fin n ↦ ρ k.castSucc) i /
              (x ^ 2 - ρ i.castSucc ^ 2) := fun i ↦ by
        rw [evenBarycentricWeight_castSucc_of_last_eq_zero hρn i, mul_right_comm,
          inv_mul_cancel₀ (pow_ne_zero 2 (hρ'_ne i)), one_mul]
      have hnum_eq : ∀ i : Fin n,
          (evenBarycentricWeight ρ i.castSucc * ρ i.castSucc / (x ^ 2 - ρ i.castSucc ^ 2)) •
            f i.castSucc =
            (evenBarycentricWeight (fun k : Fin n ↦ ρ k.castSucc) i /
              (x ^ 2 - ρ i.castSucc ^ 2)) • ((ρ i.castSucc)⁻¹ • f i.castSucc) := fun i ↦ by
        rw [evenBarycentricWeight_castSucc_of_last_eq_zero hρn i, smul_smul]
        congr 1; have hne := hρ'_ne i; field_simp
      simp_rw [hden_eq, hnum_eq]

private lemma oddOriginWeightedBarycentricEval_eq_zero_of_zero {ρ w : Fin 1 → F}
    (hρ0 : ρ (Fin.last 0) = 0) (f : Fin 1 → E) (x : F) :
    oddOriginWeightedBarycentricEval ρ w f x = 0 := by
  have hρ_all : ∀ j : Fin 1, ρ j = 0 := fun j ↦ by rw [show j = Fin.last 0 by ext; omega, hρ0]
  by_cases hx0 : x = 0
  · subst hx0; exact oddOriginWeightedBarycentricEval_zero ρ w f
  · rw [oddOriginWeightedBarycentricEval_of_forall_sq_ne w f hx0]
    · simp [hρ_all]
    · intro j; rw [hρ_all j, zero_pow two_ne_zero]; exact pow_ne_zero 2 hx0

/-- Equivalence between `Lagrange.oddOriginWeightedBarycentricEval` and
`x⁻¹ • evenWeightedBarycentricEval ρ w (fun j ↦ ρ j • f j) x` for all `x ≠ 0` and all `n : ℕ`. -/
theorem oddOriginWeightedBarycentricEval_eq_inv_smul_even {n : ℕ} {ρ w : Fin (n + 1) → F}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0) {c : F} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) {x : F} (hx : x ≠ 0) :
    oddOriginWeightedBarycentricEval ρ w f x =
      x⁻¹ • evenWeightedBarycentricEval ρ w (fun j ↦ ρ j • f j) x := by
  cases n with
  | zero =>
    rw [oddOriginWeightedBarycentricEval_eq_zero_of_zero hρn f x]
    have hrf : (fun j : Fin 1 ↦ ρ j • f j) = 0 := by
      ext j; rw [show j = Fin.last 0 by ext; omega, hρn, zero_smul, Pi.zero_apply]
    rw [hrf, evenWeightedBarycentricEval_zero, smul_zero]
  | succ m =>
    rw [oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval hρ hρn hc hw f x,
      evenBarycentricEval_def]
    have hρ'_inj : Function.Injective fun i : Fin (m + 1) ↦ ρ i.castSucc ^ 2 := fun a b hab ↦
      Fin.castSucc_inj.mp (hρ hab)
    have hρ'_ne : ∀ i : Fin (m + 1), ρ i.castSucc ≠ 0 := fun i hi0 ↦
      Fin.castSucc_ne_last i <| hρ <| by dsimp; rw [hi0, hρn]
    suffices hmul : evenWeightedBarycentricEval ρ w (fun j ↦ ρ j • f j) x =
        x ^ 2 • evenWeightedBarycentricEval (fun i : Fin (m + 1) ↦ ρ i.castSucc)
          (evenBarycentricWeight fun i : Fin (m + 1) ↦ ρ i.castSucc)
          (fun i ↦ (ρ i.castSucc)⁻¹ • f i.castSucc) x by
      rw [hmul, sq, mul_smul, inv_smul_smul₀ hx]
    rw [evenWeightedBarycentricEval_eq_sum_basis hρ hc hw, Fin.sum_univ_castSucc, hρn, zero_smul,
      smul_zero, add_zero, evenWeightedBarycentricEval_eq_sum_basis hρ'_inj one_ne_zero
        (fun _ ↦ (one_mul _).symm), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbasis : (Lagrange.basis Finset.univ (fun k ↦ ρ k ^ 2) i.castSucc).eval (x ^ 2) =
        (x ^ 2 * (ρ i.castSucc ^ 2)⁻¹) *
          (Lagrange.basis Finset.univ (fun k : Fin (m + 1) ↦ ρ k.castSucc ^ 2) i).eval (x ^ 2) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have hlast_mem : Fin.last (m + 1) ∈
          (Finset.univ : Finset (Fin (m + 2))).erase i.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hlast_mem, hρn, zero_pow two_ne_zero, sub_zero, sub_zero,
        mul_comm ((ρ i.castSucc ^ 2)⁻¹), erase_castSucc_erase_last i, Finset.prod_map]
      rfl
    rw [hbasis, smul_smul, smul_smul, smul_smul]
    congr 1; have hne := hρ'_ne i; field_simp

/-- Exact agreement of `Lagrange.oddOriginWeightedBarycentricEval` (with scaled half-grid weights)
and the full `(2n + 1)`-point Lagrange interpolant on `Lagrange.mirroredOddGrid ρ` at every `x : F`
for all `n : ℕ`. -/
theorem oddOriginWeightedBarycentricEval_eq_eval_interpolate {n : ℕ} {ρ w : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0)
    {c : F} (hc : c ≠ 0) (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) {f : Fin (n + 1) → F}
    (hfn : f (Fin.last n) = 0) (x : F) :
    oddOriginWeightedBarycentricEval ρ w f x =
      (Lagrange.interpolate Finset.univ (mirroredOddGrid ρ) (mirroredOddDataOdd f)).eval x := by
  cases n with
  | zero =>
    rw [oddOriginWeightedBarycentricEval_eq_zero_of_zero hρn f x]
    have hdata0 : mirroredOddDataOdd f = 0 := by
      ext k; rw [mirroredOddDataOdd_def]; split_ifs with hk0
      · rw [show (⟨k.val, Nat.lt_succ_of_le hk0⟩ : Fin 1) = Fin.last 0 by ext; omega, hfn]; rfl
      · omega
    rw [hdata0, map_zero, Polynomial.eval_zero]
  | succ m =>
    have hρ'_inj : Function.Injective fun i : Fin (m + 1) ↦ ρ i.castSucc ^ 2 := fun a b hab ↦
      Fin.castSucc_inj.mp (hρ hab)
    have hP_eval : ∀ y : F,
        (X * (Lagrange.interpolate Finset.univ (fun i : Fin (m + 1) ↦ ρ i.castSucc ^ 2)
          (fun i : Fin (m + 1) ↦ (ρ i.castSucc)⁻¹ * f i.castSucc)).comp (X ^ 2)).eval y =
          oddOriginWeightedBarycentricEval ρ w f y := fun y ↦ by
      rw [oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval hρ hρn hc hw f y,
        evenBarycentricEval_def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
        evenWeightedBarycentricEval_eq_eval_interpolate_sq hρ'_inj one_ne_zero
          (fun _ ↦ (one_mul _).symm) _ y]; rfl
    rw [← hP_eval x]
    refine eval_eq_eval_interpolate_fin (mirroredOddGrid_injective h2 hρ hρn)
      (degree_X_mul_comp_X_sq_lt hρ'_inj _ (by omega)) (fun k ↦ ?_) x
    rw [hP_eval, mirroredOddGrid_def, mirroredOddDataOdd_def]; split_ifs with hk
    · exact oddOriginWeightedBarycentricEval_node hρ hρn w hfn ⟨k.val, Nat.lt_succ_of_le hk⟩
    · exact oddOriginWeightedBarycentricEval_neg_node hρ hρn w hfn
        ⟨2 * (m + 1) - k.val, by omega⟩

/-- Specialization of `Lagrange.oddOriginWeightedBarycentricEval_eq_eval_interpolate` to
`Lagrange.oddOriginBarycentricEval`. -/
theorem oddOriginBarycentricEval_eq_eval_interpolate {n : ℕ} {ρ : Fin (n + 1) → F}
    (h2 : (2 : F) ≠ 0) (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0)
    {f : Fin (n + 1) → F} (hfn : f (Fin.last n) = 0) (x : F) :
    oddOriginBarycentricEval ρ f x =
      (Lagrange.interpolate Finset.univ (mirroredOddGrid ρ) (mirroredOddDataOdd f)).eval x :=
  oddOriginWeightedBarycentricEval_eq_eval_interpolate h2 hρ hρn one_ne_zero
    (fun _ ↦ (one_mul _).symm) hfn x

end OddSymmetric

section OddSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth (`ContDiff ℝ ⊤`) regularity of `Lagrange.oddNoOriginWeightedBarycentricEval` over `ℝ`. -/
theorem contDiff_oddNoOriginWeightedBarycentricEval {n : ℕ} {ρ w : Fin (n + 1) → ℝ}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (oddNoOriginWeightedBarycentricEval ρ w f) :=
  contDiff_id.smul (contDiff_evenWeightedBarycentricEval hρ hc hw _)

/-- Smooth (`ContDiff ℝ ⊤`) regularity of `Lagrange.oddOriginWeightedBarycentricEval` over `ℝ` for
all `n : ℕ`. -/
theorem contDiff_oddOriginWeightedBarycentricEval {n : ℕ} {ρ w : Fin (n + 1) → ℝ}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (hρn : ρ (Fin.last n) = 0) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * evenBarycentricWeight ρ j) (f : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (oddOriginWeightedBarycentricEval ρ w f) := by
  cases n with
  | zero =>
    rw [show oddOriginWeightedBarycentricEval ρ w f = fun _ : ℝ ↦ (0 : E) from
      funext (oddOriginWeightedBarycentricEval_eq_zero_of_zero hρn f)]
    exact contDiff_const
  | succ m =>
    rw [show oddOriginWeightedBarycentricEval ρ w f =
        fun x : ℝ ↦ x • evenBarycentricEval (fun i : Fin (m + 1) ↦ ρ i.castSucc)
          (fun i : Fin (m + 1) ↦ (ρ i.castSucc)⁻¹ • f i.castSucc) x from
      funext (oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval hρ hρn hc hw f)]
    have hρ'_inj : Function.Injective fun i : Fin (m + 1) ↦ ρ i.castSucc ^ 2 := fun a b hab ↦
      Fin.castSucc_inj.mp (hρ hab)
    exact contDiff_id.smul
      (contDiff_evenWeightedBarycentricEval hρ'_inj one_ne_zero (fun _ ↦ (one_mul _).symm) _)

end OddSmooth

/-! ### 5. Concrete Non-Vacuity Benchmarks -/

section Benchmarks

private lemma degree_quadratic_add_lt {m : ℕ} (hm : 2 < m) (a b : ℝ) :
    (C a * X ^ 2 + C b : ℝ[X]).degree < (m : WithBot ℕ) := by
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])).trans_lt ?_
    rw [zero_add]; exact Nat.cast_lt.mpr hm
  · exact Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr (by omega))

private lemma degree_cubic_sub_X_lt {m : ℕ} (hm : 3 < m) (a : ℝ) :
    (C a * X ^ 3 - X : ℝ[X]).degree < (m : WithBot ℕ) := by
  refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])).trans_lt ?_
    rw [zero_add]; exact Nat.cast_lt.mpr hm
  · rw [Polynomial.degree_X, ← Nat.cast_one]; exact Nat.cast_lt.mpr (by omega)

/-- On `ρ = ![1, 0]` (`n = 1`), `Lagrange.evenBarycentricEval` reproduces `3 * x ^ 2 + 2` at every
`x : ℝ`. -/
theorem evenBarycentricEval_quadratic_origin (x : ℝ) :
    evenBarycentricEval ![1, (0 : ℝ)] ![5, (2 : ℝ)] x = 3 * x ^ 2 + 2 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hρ : Function.Injective fun i : Fin 2 ↦ (![1, (0 : ℝ)] i) ^ 2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hρn : (![1, (0 : ℝ)] : Fin 2 → ℝ) (Fin.last 1) = 0 := rfl
  rw [evenBarycentricEval_eq_eval_interpolate_odd h2 hρ hρn]
  symm; trans (C 3 * X ^ 2 + C 2 : ℝ[X]).eval x
  · simp
  · refine eval_eq_eval_interpolate_fin (mirroredOddGrid_injective h2 hρ hρn)
      (degree_quadratic_add_lt (by omega) 3 2) (fun k ↦ ?_) x
    fin_cases k <;> norm_num [mirroredOddGrid, mirroredEvenDataOdd]

/-- On `ρ = ![1, 1 / 2]` (`n = 1`), `Lagrange.evenBarycentricEval` reproduces `3 * x ^ 2 - 1` at
every `x : ℝ`. -/
theorem evenBarycentricEval_quadratic_noOrigin (x : ℝ) :
    evenBarycentricEval ![1, (1 / 2 : ℝ)] ![2, (-1 / 4 : ℝ)] x = 3 * x ^ 2 - 1 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hρ : Function.Injective fun i : Fin 2 ↦ (![1, (1 / 2 : ℝ)] i) ^ 2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hρ0 : ∀ i : Fin 2, (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num
  rw [evenBarycentricEval_eq_eval_interpolate_even h2 hρ hρ0]
  symm; trans (C 3 * X ^ 2 + C (-1) : ℝ[X]).eval x
  · simp [sub_eq_add_neg]
  · refine eval_eq_eval_interpolate_fin (mirroredEvenGrid_injective h2 hρ hρ0)
      (degree_quadratic_add_lt (by omega) 3 (-1)) (fun k ↦ ?_) x
    fin_cases k <;> norm_num [mirroredEvenGrid, mirroredEvenDataEven]

/-- On `ρ = ![1, 1 / 2]` (`n = 1`), `Lagrange.oddNoOriginBarycentricEval` reproduces
`4 * x ^ 3 - x` at every `x : ℝ`. -/
theorem oddNoOriginBarycentricEval_cubic (x : ℝ) :
    oddNoOriginBarycentricEval ![1, (1 / 2 : ℝ)] ![3, (0 : ℝ)] x = 4 * x ^ 3 - x := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hρ : Function.Injective fun i : Fin 2 ↦ (![1, (1 / 2 : ℝ)] i) ^ 2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hρ0 : ∀ i : Fin 2, (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num
  rw [oddNoOriginBarycentricEval_eq_eval_interpolate h2 hρ hρ0]
  symm; trans (C 4 * X ^ 3 - X : ℝ[X]).eval x
  · simp
  · refine eval_eq_eval_interpolate_fin (mirroredEvenGrid_injective h2 hρ hρ0)
      (degree_cubic_sub_X_lt (by omega) 4) (fun k ↦ ?_) x
    fin_cases k <;> norm_num [mirroredEvenGrid, mirroredOddDataEven]

/-- On `ρ = ![1, 1 / 2, 0]` (`n = 2`), `Lagrange.oddOriginBarycentricEval` reproduces
`4 * x ^ 3 - x` at every `x : ℝ`. -/
theorem oddOriginBarycentricEval_cubic (x : ℝ) :
    oddOriginBarycentricEval ![1, (1 / 2 : ℝ), 0] ![3, (0 : ℝ), 0] x = 4 * x ^ 3 - x := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hρ : Function.Injective fun i : Fin 3 ↦ (![1, (1 / 2 : ℝ), 0] i) ^ 2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hρn : (![1, (1 / 2 : ℝ), 0] : Fin 3 → ℝ) (Fin.last 2) = 0 := rfl
  have hfn : (![3, (0 : ℝ), 0] : Fin 3 → ℝ) (Fin.last 2) = 0 := rfl
  rw [oddOriginBarycentricEval_eq_eval_interpolate h2 hρ hρn hfn]
  symm; trans (C 4 * X ^ 3 - X : ℝ[X]).eval x
  · simp
  · refine eval_eq_eval_interpolate_fin (mirroredOddGrid_injective h2 hρ hρn)
      (degree_cubic_sub_X_lt (by omega) 4) (fun k ↦ ?_) x
    fin_cases k <;> norm_num [mirroredOddGrid, mirroredOddDataOdd]

/-- Concrete check of the midpoint nodal weight on `mirroredOddGrid ![1, 0]` (`n = 1`),
confirming `w_1 = -1 = (-1) ^ 1`. -/
theorem nodalWeight_mirroredOddGrid_one_zero_mid :
    nodalWeight Finset.univ (mirroredOddGrid ![1, (0 : ℝ)]) ⟨1, by decide⟩ = -1 := by
  simpa using (nodalWeight_mirroredOddGrid_last (n := 1) (ρ := ![1, (0 : ℝ)]) rfl).1

end Benchmarks

end Lagrange
