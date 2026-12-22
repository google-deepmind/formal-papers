module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Brakhage–Atkinson Perturbation Theory and Projected Nyström–Collocation Equivalence

This module develops the functional-analytic perturbation theory of Brakhage and Atkinson for
second-kind operator equations `(I - X) u = g` on Banach spaces together with the algebraic and
finite-dimensional matrix reductions connecting Nyström quadrature discretizations and projected
cardinal collocation schemes:

1. **Preconditioning factorizations and Brakhage–Atkinson compact perturbation theory**
   (`namespace ContinuousLinearMap`): exact operator factorizations for left and right inverses,
   compact Fredholm invertibility `ContinuousLinearMap.oneSubCLEOfCompactInjective`, the
   Brakhage–Atkinson isomorphism `ContinuousLinearMap.atkinsonPerturbationCLE` with inverse norm
   bound, a posteriori error estimates, `[Nontrivial E]` reciprocal threshold equivalence, and
   asymptotic sequence convergence `ContinuousLinearMap.exists_atkinsonPerturbation_of_tendsto`.
2. **Projected Nyström–collocation equivalence** (`namespace ContinuousLinearMap`): under
   `Kn.comp P = Kn`, explicit solution-set bijection
   `ContinuousLinearMap.nystromCollocationSolEquiv`, equivalence of unique solvability, mutual
   reconstruction `v = P w` and `w = g + Kn v`, and `‖u - v‖ ≤ ‖u - P u‖ + ‖P‖ * ‖u - w‖`.
3. **Square matrix unique solvability and cardinal collocation reduction** (`namespace Matrix`,
   `namespace IntegralEquation`): `Matrix.existsUnique_mulVec_iff_isUnit` over any field `𝕜`, and
   on `C(Ω, 𝕜)` (`[RCLike 𝕜]`) cardinal interpolation `IntegralEquation.cardinalProjectorCLM`,
   synthesis `IntegralEquation.cardinalExpand`, compactness of `P` and `Kn`, solution-set bijection
   `IntegralEquation.cardinalCollocationSolEquiv`, and equivalences with `IsUnit (1 - A)`.
4. **Concrete positive and boundary-sharpness witnesses on `C([0, 1], ℝ)`**
   (`namespace IntegralEquation`): non-degenerate positive witness with
   `0 < ‖R‖ * ‖(X - Xn) ∘ Xn‖ = 1 / 8 < 1` and sharpness counterexample at threshold `1`.

## Main declarations

* `ContinuousLinearMap.add_comp_one_sub_eq_of_comp_one_sub_eq_id`,
  `ContinuousLinearMap.oneSubCLEOfCompactInjective`, `ContinuousLinearMap.atkinsonPerturbationCLE`,
  `ContinuousLinearMap.opNorm_atkinsonPerturbationCLE_symm_le`,
  `ContinuousLinearMap.norm_sub_le_of_atkinsonPerturbation`,
  `ContinuousLinearMap.exists_atkinsonPerturbation_of_tendsto`.
* `ContinuousLinearMap.nystromCollocationSolEquiv`,
  `ContinuousLinearMap.existsUnique_sub_eq_iff_collocation`,
  `ContinuousLinearMap.collocation_eq_proj_and_nystrom_eq_of_existsUnique`,
  `ContinuousLinearMap.norm_sub_collocation_le`.
* `Matrix.existsUnique_mulVec_iff_isUnit`, `Matrix.mulVec_eq_iff_eq_nonsing_inv_mulVec`.
* `IntegralEquation.cardinalExpand`, `IntegralEquation.cardinalProjectorCLM`,
  `IntegralEquation.isCompactOperator_cardinalProjectorCLM`,
  `IntegralEquation.comp_cardinalProjectorCLM_eq`,
  `IntegralEquation.isCompactOperator_of_nodal_invariance`,
  `IntegralEquation.cardinalCollocationSolEquiv`,
  `IntegralEquation.existsUnique_collocation_iff_isUnit`,
  `IntegralEquation.existsUnique_nystrom_iff_isUnit`.
* `IntegralEquation.atkinsonWitnessExactCLM`, `IntegralEquation.atkinsonWitnessApproxCLM`,
  `IntegralEquation.atkinsonWitnessOneSubExactCLE`, `IntegralEquation.atkinsonSharpnessCLM`,
  `IntegralEquation.exists_atkinson_threshold_one_not_isUnit`.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace ContinuousLinearMap

/-! ### 1. Algebraic Preconditioning Factorizations and Brakhage–Atkinson Perturbation -/

section AlgebraicFactorization
variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module 𝕜 E]
/-- **Left-preconditioned Brakhage–Atkinson factorization**: if `R ∘ (I - X) = I`, then
`(I + R ∘ Xn) ∘ (I - Xn) = I + R ∘ ((X - Xn) ∘ Xn)` for every `Xn : E →L[𝕜] E`. -/
theorem add_comp_one_sub_eq_of_comp_one_sub_eq_id {X Xn R : E →L[𝕜] E}
    (hR : R.comp (ContinuousLinearMap.id 𝕜 E - X) = ContinuousLinearMap.id 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E + R.comp Xn).comp (ContinuousLinearMap.id 𝕜 E - Xn) =
      ContinuousLinearMap.id 𝕜 E + R.comp ((X - Xn).comp Xn) := by
  have hR_eq : R = ContinuousLinearMap.id 𝕜 E + R.comp X :=
    eq_add_of_sub_eq (by simpa [comp_sub] using hR)
  calc (ContinuousLinearMap.id 𝕜 E + R.comp Xn).comp (ContinuousLinearMap.id 𝕜 E - Xn)
      = ContinuousLinearMap.id 𝕜 E - Xn + R.comp Xn - (R.comp Xn).comp Xn := by
          simp only [add_comp, comp_sub, id_comp, comp_id]; abel
    _ = ContinuousLinearMap.id 𝕜 E - Xn +
          (ContinuousLinearMap.id 𝕜 E + R.comp X).comp Xn - R.comp (Xn.comp Xn) := by
          nth_rw 1 [hR_eq]; rw [comp_assoc]
    _ = ContinuousLinearMap.id 𝕜 E + R.comp ((X - Xn).comp Xn) := by
          simp only [add_comp, id_comp, sub_comp, comp_sub, comp_assoc]; abel

/-- **Right-preconditioned Brakhage–Atkinson factorization**: if `(I - X) ∘ R = I`, then
`(I - Xn) ∘ (I + Xn ∘ R) = I + (Xn ∘ (X - Xn)) ∘ R` for every `Xn : E →L[𝕜] E`. -/
theorem one_sub_comp_add_eq_of_one_sub_comp_eq_id {X Xn R : E →L[𝕜] E}
    (hR : (ContinuousLinearMap.id 𝕜 E - X).comp R = ContinuousLinearMap.id 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E - Xn).comp (ContinuousLinearMap.id 𝕜 E + Xn.comp R) =
      ContinuousLinearMap.id 𝕜 E + (Xn.comp (X - Xn)).comp R := by
  have hR_eq : R = ContinuousLinearMap.id 𝕜 E + X.comp R :=
    eq_add_of_sub_eq (by simpa [sub_comp] using hR)
  calc (ContinuousLinearMap.id 𝕜 E - Xn).comp (ContinuousLinearMap.id 𝕜 E + Xn.comp R)
      = ContinuousLinearMap.id 𝕜 E + Xn.comp R - Xn - Xn.comp (Xn.comp R) := by
          simp only [sub_comp, comp_add, id_comp, comp_id]; abel
    _ = ContinuousLinearMap.id 𝕜 E +
          Xn.comp (ContinuousLinearMap.id 𝕜 E + X.comp R) - Xn - (Xn.comp Xn).comp R := by
          nth_rw 1 [hR_eq]; rw [comp_assoc]
    _ = ContinuousLinearMap.id 𝕜 E + (Xn.comp (X - Xn)).comp R := by
          simp only [comp_add, comp_id, comp_sub, sub_comp, comp_assoc]; abel

/-- **Brakhage–Atkinson factorization for a continuous linear equivalence**: when `e : E ≃L[𝕜] E`
has forward map `I - X`, `(I + e.symm ∘ Xn) ∘ (I - Xn) = I + e.symm ∘ ((X - Xn) ∘ Xn)`. -/
theorem add_symm_comp_one_sub_eq (e : E ≃L[𝕜] E) {X : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (Xn : E →L[𝕜] E) :
    (ContinuousLinearMap.id 𝕜 E + e.symm.toContinuousLinearMap.comp Xn).comp
        (ContinuousLinearMap.id 𝕜 E - Xn) =
      ContinuousLinearMap.id 𝕜 E + e.symm.toContinuousLinearMap.comp ((X - Xn).comp Xn) :=
  add_comp_one_sub_eq_of_comp_one_sub_eq_id (by ext x; simp [← he])
end AlgebraicFactorization

section CompactFredholm
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- On a nontrivial normed space `E`, `e.symm` has strictly positive operator norm. -/
theorem opNorm_symm_pos [Nontrivial E] (e : E ≃L[𝕜] E) : 0 < ‖e.symm.toContinuousLinearMap‖ := by
  rw [norm_pos_iff]; intro hzero; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 : e.symm (e x) = x := e.symm_apply_apply x
  have h2 : e.symm (e x) = 0 := by
    change e.symm.toContinuousLinearMap (e x) = 0; rw [hzero, zero_apply]
  exact hx (h1.symm.trans h2)

/-- On a nontrivial normed space `E`, `‖(X - Xn).comp Xn‖ < 1 / ‖e.symm.toContinuousLinearMap‖`
is equivalent to `‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1`. -/
theorem opNorm_sub_comp_lt_one_div_iff [Nontrivial E] (e : E ≃L[𝕜] E) (X Xn : E →L[𝕜] E) :
    ‖(X - Xn).comp Xn‖ < 1 / ‖e.symm.toContinuousLinearMap‖ ↔
      ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1 := by
  rw [lt_div_iff₀ (opNorm_symm_pos e), mul_comm]

variable [CompleteSpace E]
/-- Fredholm alternative bijectivity: if `T : E →L[𝕜] E` is compact on a Banach space `E` and
`I - T` has trivial kernel, then `I - T` is bijective. -/
theorem bijective_id_sub_of_isCompactOperator_injective (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hinj : ∀ f : E, f - T f = 0 → f = 0) :
    Function.Bijective (ContinuousLinearMap.id 𝕜 E - T) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : 𝕜) ≠ 0) with heig | hres
  · exfalso; obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hTv : T v = v := by simpa using hv.apply_eq_smul
    exact hv.2 (hinj v (sub_eq_zero.mpr hTv.symm))
  · rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul] at hres
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hres

/-- **Fredholm alternative isomorphism for compact operators**: if `T : E →L[𝕜] E` is compact on a
Banach space `E` over a nontrivially normed field `𝕜` and `I - T` has trivial kernel, then `I - T`
is a continuous `𝕜`-linear equivalence `E ≃L[𝕜] E`. -/
noncomputable def oneSubCLEOfCompactInjective (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hinj : ∀ f : E, f - T f = 0 → f = 0) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id 𝕜 E - T)
    (LinearMap.ker_eq_bot.mpr (bijective_id_sub_of_isCompactOperator_injective T hT hinj).1)
    (LinearMap.range_eq_top.mpr (bijective_id_sub_of_isCompactOperator_injective T hT hinj).2)

/-- Definitional expansion of `ContinuousLinearMap.oneSubCLEOfCompactInjective`. -/
theorem oneSubCLEOfCompactInjective_def (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hinj : ∀ f : E, f - T f = 0 → f = 0) :
    oneSubCLEOfCompactInjective T hT hinj =
      ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id 𝕜 E - T)
        (LinearMap.ker_eq_bot.mpr (bijective_id_sub_of_isCompactOperator_injective T hT hinj).1)
        (LinearMap.range_eq_top.mpr
          (bijective_id_sub_of_isCompactOperator_injective T hT hinj).2) := rfl

@[simp, grind =] theorem oneSubCLEOfCompactInjective_apply (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hinj : ∀ f : E, f - T f = 0 → f = 0) (f : E) :
    oneSubCLEOfCompactInjective T hT hinj f = f - T f := by simp [oneSubCLEOfCompactInjective]

@[simp, grind =] theorem oneSubCLEOfCompactInjective_toContinuousLinearMap (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hinj : ∀ f : E, f - T f = 0 → f = 0) :
    (oneSubCLEOfCompactInjective T hT hinj : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E - T := by
  ext f; simp

/-- Under compactness of `T` and triviality of `ker (I - T)`, every equation `u - T u = g` has a
unique solution `u : E`. -/
theorem existsUnique_sub_eq_of_isCompactOperator_injective (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hinj : ∀ f : E, f - T f = 0 → f = 0) (g : E) :
    ∃! u : E, u - T u = g := by
  let e := oneSubCLEOfCompactInjective T hT hinj
  have hsol : e.symm g - T (e.symm g) = g := by
    have h := e.apply_symm_apply g; rwa [oneSubCLEOfCompactInjective_apply] at h
  refine ⟨e.symm g, hsol, fun u hu ↦ e.injective ?_⟩
  rw [oneSubCLEOfCompactInjective_apply, hu, e.apply_symm_apply]

/-- Solution formula: `u - T u = g ↔ u = (oneSubCLEOfCompactInjective T hT hinj).symm g`. -/
theorem sub_eq_iff_eq_oneSubCLEOfCompactInjective_symm (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hinj : ∀ f : E, f - T f = 0 → f = 0) (u g : E) :
    u - T u = g ↔ u = (oneSubCLEOfCompactInjective T hT hinj).symm g := by
  rw [← oneSubCLEOfCompactInjective_apply T hT hinj u]
  exact (oneSubCLEOfCompactInjective T hT hinj).toEquiv.eq_symm_apply.symm

/-- Under `‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1`, `I - Xn` has trivial kernel. -/
theorem injective_sub_of_atkinsonPerturbation (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1)
    (f : E) (hf : f - Xn f = 0) : f = 0 := by
  set R : E →L[𝕜] E := e.symm.toContinuousLinearMap
  set B : E →L[𝕜] E := R.comp ((X - Xn).comp Xn)
  have hB_lt : ‖-B‖ < 1 := (norm_neg B).trans_lt ((opNorm_comp_le R _).trans_lt hsmall)
  let U : (E →L[𝕜] E)ˣ := Units.oneSub (-B) hB_lt
  have hU_val : (U : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + B := by
    change 1 - -B = ContinuousLinearMap.id 𝕜 E + B; rw [sub_neg_eq_add]; rfl
  have happ : ((ContinuousLinearMap.id 𝕜 E + R.comp Xn).comp
      (ContinuousLinearMap.id 𝕜 E - Xn)) f = 0 := by
    rw [comp_apply, sub_apply, id_apply, hf, map_zero]
  rw [add_symm_comp_one_sub_eq e he Xn, ← hU_val] at happ
  have hinv : (((U⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp (U : E →L[𝕜] E)) f = 0 := by
    rw [comp_apply, happ, map_zero]
  have hmul : ((U⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp (U : E →L[𝕜] E) =
      ContinuousLinearMap.id 𝕜 E := U.inv_val
  simpa [hmul] using hinv

/-- **Brakhage–Atkinson perturbation continuous linear equivalence**: if `e : E ≃L[𝕜] E` has
forward map `I - X`, `Xn : E →L[𝕜] E` is compact, and
`‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1`, then `I - Xn` is a continuous `𝕜`-linear
equivalence `E ≃L[𝕜] E`. -/
noncomputable def atkinsonPerturbationCLE (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) : E ≃L[𝕜] E :=
  oneSubCLEOfCompactInjective Xn hXn (injective_sub_of_atkinsonPerturbation e he hsmall)

/-- Definitional expansion of `ContinuousLinearMap.atkinsonPerturbationCLE`. -/
theorem atkinsonPerturbationCLE_def (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) :
    atkinsonPerturbationCLE e he hXn hsmall =
      oneSubCLEOfCompactInjective Xn hXn (injective_sub_of_atkinsonPerturbation e he hsmall) := rfl

@[simp, grind =] theorem atkinsonPerturbationCLE_apply (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) (f : E) :
    atkinsonPerturbationCLE e he hXn hsmall f = f - Xn f := by simp [atkinsonPerturbationCLE]

@[simp, grind =] theorem atkinsonPerturbationCLE_toContinuousLinearMap (e : E ≃L[𝕜] E)
    {X Xn : E →L[𝕜] E} (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X)
    (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) :
    (atkinsonPerturbationCLE e he hXn hsmall : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E - Xn :=
  oneSubCLEOfCompactInjective_toContinuousLinearMap Xn hXn _

/-- **Brakhage–Atkinson inverse operator-norm bound**:
`‖(I - Xn)⁻¹‖ ≤ (1 + ‖(I - X)⁻¹‖ * ‖Xn‖) / (1 - ‖(I - X)⁻¹‖ * ‖(X - Xn) Xn‖)`. -/
theorem opNorm_atkinsonPerturbationCLE_symm_le (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) :
    ‖(atkinsonPerturbationCLE e he hXn hsmall).symm.toContinuousLinearMap‖ ≤
      (1 + ‖e.symm.toContinuousLinearMap‖ * ‖Xn‖) /
        (1 - ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖) := by
  set R : E →L[𝕜] E := e.symm.toContinuousLinearMap
  set B : E →L[𝕜] E := R.comp ((X - Xn).comp Xn)
  set eN := atkinsonPerturbationCLE e he hXn hsmall
  have hB_le : ‖B‖ ≤ ‖R‖ * ‖(X - Xn).comp Xn‖ := opNorm_comp_le R ((X - Xn).comp Xn)
  have hB_lt : ‖-B‖ < 1 := (norm_neg B).trans_lt (hB_le.trans_lt hsmall)
  let U : (E →L[𝕜] E)ˣ := Units.oneSub (-B) hB_lt
  set W : E →L[𝕜] E := ((U⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E)
  have hW_def : W = ∑' k : ℕ, (-B) ^ k := rfl
  have hdenom_pos : 0 < 1 - ‖R‖ * ‖(X - Xn).comp Xn‖ := sub_pos.mpr hsmall
  have hW_norm : ‖W‖ ≤ (1 - ‖R‖ * ‖(X - Xn).comp Xn‖)⁻¹ := by
    rw [hW_def]
    have htsum := tsum_geometric_le_of_norm_lt_one (-B) hB_lt
    have hid_le : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := norm_id_le
    have hinv_le : (1 - ‖-B‖)⁻¹ ≤ (1 - ‖R‖ * ‖(X - Xn).comp Xn‖)⁻¹ := by
      rw [norm_neg]; exact inv_anti₀ hdenom_pos (sub_le_sub_left hB_le 1)
    linarith
  have hleft : (W.comp (ContinuousLinearMap.id 𝕜 E + R.comp Xn)).comp
      eN.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E := by
    rw [atkinsonPerturbationCLE_toContinuousLinearMap, comp_assoc, add_symm_comp_one_sub_eq e he Xn]
    have hU_val : (U : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + B := by
      change 1 - -B = ContinuousLinearMap.id 𝕜 E + B; rw [sub_neg_eq_add]; rfl
    rw [← hU_val]; exact U.inv_val
  have hcomp_id : eN.toContinuousLinearMap.comp eN.symm.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 E := by ext x; simp
  have hsymm_eq : eN.symm.toContinuousLinearMap =
      W.comp (ContinuousLinearMap.id 𝕜 E + R.comp Xn) := by
    calc eN.symm.toContinuousLinearMap
        = (ContinuousLinearMap.id 𝕜 E).comp eN.symm.toContinuousLinearMap := (id_comp _).symm
      _ = ((W.comp (ContinuousLinearMap.id 𝕜 E + R.comp Xn)).comp
            eN.toContinuousLinearMap).comp eN.symm.toContinuousLinearMap := by rw [hleft]
      _ = (W.comp (ContinuousLinearMap.id 𝕜 E + R.comp Xn)).comp
            (eN.toContinuousLinearMap.comp eN.symm.toContinuousLinearMap) := comp_assoc _ _ _
      _ = W.comp (ContinuousLinearMap.id 𝕜 E + R.comp Xn) := by rw [hcomp_id, comp_id]
  have hadd_norm : ‖ContinuousLinearMap.id 𝕜 E + R.comp Xn‖ ≤ 1 + ‖R‖ * ‖Xn‖ :=
    (norm_add_le _ _).trans (add_le_add norm_id_le (opNorm_comp_le R Xn))
  rw [hsymm_eq, div_eq_inv_mul]
  exact (opNorm_comp_le W _).trans
    (mul_le_mul hW_norm hadd_norm (norm_nonneg _) (inv_nonneg.mpr hdenom_pos.le))

/-- Under the Brakhage–Atkinson hypotheses, every equation `w - Xn w = g` has a unique solution. -/
theorem existsUnique_sub_eq_of_atkinsonPerturbation (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1) (g : E) :
    ∃! w : E, w - Xn w = g :=
  existsUnique_sub_eq_of_isCompactOperator_injective Xn hXn
    (injective_sub_of_atkinsonPerturbation e he hsmall) g

/-- Exact error identity `u - w = (I - Xn)⁻¹ ((X - Xn) u)` when `u - X u = g` and `w - Xn w = g`. -/
theorem atkinsonPerturbationCLE_sub_eq_symm_sub (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1)
    {u w g : E} (hu : u - X u = g) (hw : w - Xn w = g) :
    u - w = (atkinsonPerturbationCLE e he hXn hsmall).symm ((X - Xn) u) := by
  apply (atkinsonPerturbationCLE e he hXn hsmall).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, atkinsonPerturbationCLE_apply, map_sub, sub_apply]
  have hdiff : (u - X u) - (w - Xn w) = 0 := by rw [hu, hw, sub_self]
  calc u - w - (Xn u - Xn w) = (u - X u) - (w - Xn w) + (X u - Xn u) := by abel
    _ = X u - Xn u := by rw [hdiff, zero_add]

/-- **Brakhage–Atkinson a posteriori error bound**: `‖u - w‖ ≤ ‖(I - Xn)⁻¹‖ * ‖(X - Xn) u‖`. -/
theorem norm_sub_le_of_atkinsonPerturbation (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1)
    {u w g : E} (hu : u - X u = g) (hw : w - Xn w = g) :
    ‖u - w‖ ≤
      ‖(atkinsonPerturbationCLE e he hXn hsmall).symm.toContinuousLinearMap‖ * ‖(X - Xn) u‖ := by
  rw [atkinsonPerturbationCLE_sub_eq_symm_sub e he hXn hsmall hu hw]
  exact le_opNorm (atkinsonPerturbationCLE e he hXn hsmall).symm.toContinuousLinearMap ((X - Xn) u)

/-- **Combined explicit Brakhage–Atkinson error bound**:
`‖u - w‖ ≤ ((1 + ‖(I - X)⁻¹‖ * ‖Xn‖) / (1 - ‖(I - X)⁻¹‖ * ‖(X - Xn) Xn‖)) * ‖(X - Xn) u‖`. -/
theorem norm_sub_le_explicit_of_atkinsonPerturbation (e : E ≃L[𝕜] E) {X Xn : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X) (hXn : IsCompactOperator Xn)
    (hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1)
    {u w g : E} (hu : u - X u = g) (hw : w - Xn w = g) :
    ‖u - w‖ ≤
      (1 + ‖e.symm.toContinuousLinearMap‖ * ‖Xn‖) /
        (1 - ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖) * ‖(X - Xn) u‖ :=
  (norm_sub_le_of_atkinsonPerturbation e he hXn hsmall hu hw).trans
    (mul_le_mul_of_nonneg_right (opNorm_atkinsonPerturbationCLE_symm_le e he hXn hsmall)
      (norm_nonneg _))

/-- **Asymptotic Brakhage–Atkinson sequence stability and convergence**: if `(Xseq N)` is a
sequence of compact operators with `‖(X - Xseq N) ∘ Xseq N‖ → 0` and eventually `‖Xseq N‖ ≤ B`,
then there exist `N₀ ≥ 1` and `C > 0` such that for all `N ≥ N₀`, `I - Xseq N` is a continuous
linear equivalence `eN : E ≃L[𝕜] E` with `‖eN.symm‖ ≤ C`, unique solvability of `w - Xseq N w = g`,
and error bound `‖u - eN.symm g‖ ≤ C * ‖(X - Xseq N) u‖`. -/
theorem exists_atkinsonPerturbation_of_tendsto (e : E ≃L[𝕜] E) {X : E →L[𝕜] E}
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - X)
    {Xseq : ℕ → E →L[𝕜] E} (hXseq : ∀ N, IsCompactOperator (Xseq N))
    (htend : Tendsto (fun N ↦ ‖(X - Xseq N).comp (Xseq N)‖) atTop (𝓝 0))
    (hbdd : ∃ B : ℝ, ∀ᶠ N in atTop, ‖Xseq N‖ ≤ B) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ N ≥ N₀, ∃ eN : E ≃L[𝕜] E,
      eN.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E - Xseq N ∧
        ‖eN.symm.toContinuousLinearMap‖ ≤ C ∧
          ∀ (g u : E), u - X u = g →
            (∃! w : E, w - Xseq N w = g) ∧ ‖u - eN.symm g‖ ≤ C * ‖(X - Xseq N) u‖ := by
  obtain ⟨B, hB⟩ := hbdd; set Bpos : ℝ := max B 0
  have hBpos_nonneg : 0 ≤ Bpos := le_max_right B 0
  have htendR :
      Tendsto (fun N ↦ ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xseq N).comp (Xseq N)‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul ‖e.symm.toContinuousLinearMap‖
  have hev_both : ∀ᶠ N in atTop,
      ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xseq N).comp (Xseq N)‖ < 1 / 2 ∧ ‖Xseq N‖ ≤ Bpos :=
    (htendR.eventually (gt_mem_nhds (by norm_num))).and
      (hB.mono fun _ hN ↦ hN.trans (le_max_left B 0))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_both
  refine ⟨max M₀ 1, le_max_right M₀ 1, 2 * (1 + ‖e.symm.toContinuousLinearMap‖ * Bpos),
    by positivity, fun N hN ↦ ?_⟩
  obtain ⟨hN_half, hN_bdd⟩ := hM₀ N ((le_max_left M₀ 1).trans hN)
  have hsmall : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xseq N).comp (Xseq N)‖ < 1 := by linarith
  let eN := atkinsonPerturbationCLE e he (hXseq N) hsmall
  have hC_bound :
      ‖eN.symm.toContinuousLinearMap‖ ≤ 2 * (1 + ‖e.symm.toContinuousLinearMap‖ * Bpos) := by
    have hnum : 1 + ‖e.symm.toContinuousLinearMap‖ * ‖Xseq N‖ ≤
        1 + ‖e.symm.toContinuousLinearMap‖ * Bpos :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left hN_bdd (norm_nonneg e.symm.toContinuousLinearMap)) 1
    have hden : 1 / 2 ≤ 1 - ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xseq N).comp (Xseq N)‖ := by
      linarith
    calc ‖eN.symm.toContinuousLinearMap‖
        ≤ (1 + ‖e.symm.toContinuousLinearMap‖ * ‖Xseq N‖) /
            (1 - ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xseq N).comp (Xseq N)‖) :=
          opNorm_atkinsonPerturbationCLE_symm_le e he (hXseq N) hsmall
      _ ≤ (1 + ‖e.symm.toContinuousLinearMap‖ * Bpos) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 2 * (1 + ‖e.symm.toContinuousLinearMap‖ * Bpos) := by ring
  refine ⟨eN, atkinsonPerturbationCLE_toContinuousLinearMap e he (hXseq N) hsmall, hC_bound,
    fun g u hu ↦ ⟨existsUnique_sub_eq_of_atkinsonPerturbation e he (hXseq N) hsmall g, ?_⟩⟩
  have hw : eN.symm g - Xseq N (eN.symm g) = g := by
    have h := eN.apply_symm_apply g; rwa [atkinsonPerturbationCLE_apply] at h
  exact (norm_sub_le_of_atkinsonPerturbation e he (hXseq N) hsmall hu hw).trans
    (mul_le_mul_of_nonneg_right hC_bound (norm_nonneg _))
end CompactFredholm

/-! ### 2. Projected Nyström–Collocation Equivalence -/

section NystromCollocationAlgebraic
variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
/-- Forward projection identity: if `Kn ∘ P = Kn` and `w - Kn w = g`, then
`P w - P (Kn (P w)) = P g`. -/
theorem proj_sub_proj_comp_eq_of_sub_eq {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn)
    {w g : E} (hw : w - Kn w = g) : P w - P (Kn (P w)) = P g := by
  have hKnP : Kn (P w) = Kn w := DFunLike.congr_fun hPK w; rw [hKnP, ← map_sub, hw]

/-- Left-inverse Nyström reconstruction: if `Kn ∘ P = Kn` and `w - Kn w = g`, `g + Kn (P w) = w`. -/
theorem add_comp_proj_eq_of_sub_eq {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn)
    {w g : E} (hw : w - Kn w = g) : g + Kn (P w) = w := by
  have hKnP : Kn (P w) = Kn w := DFunLike.congr_fun hPK w; rw [hKnP, ← hw, sub_add_cancel]

/-- Right-inverse projection identity: if `v - P (Kn v) = P g`, then `P (g + Kn v) = v`. -/
theorem proj_add_eq_of_sub_proj_eq {P Kn : E →L[𝕜] E} {v g : E} (hv : v - P (Kn v) = P g) :
    P (g + Kn v) = v := by rw [map_add, ← hv, sub_add_cancel]

/-- Backward Nyström interpolation identity: if `Kn ∘ P = Kn` and `v - P (Kn v) = P g`, then
`(g + Kn v) - Kn (g + Kn v) = g`. -/
theorem nystrom_interp_sub_eq_of_sub_proj_eq {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn)
    {v g : E} (hv : v - P (Kn v) = P g) : (g + Kn v) - Kn (g + Kn v) = g := by
  have hKn : Kn (g + Kn v) = Kn v := by
    calc Kn (g + Kn v) = (Kn.comp P) (g + Kn v) := (DFunLike.congr_fun hPK _).symm
      _ = Kn (P (g + Kn v)) := rfl
      _ = Kn v := by rw [proj_add_eq_of_sub_proj_eq hv]
  rw [hKn, add_sub_cancel_right]

/-- **Nyström–collocation solution-set bijection**: under `Kn ∘ P = Kn`, `w ↦ P w` and
`v ↦ g + Kn v` form mutually inverse bijections between `{w // w - Kn w = g}` and
`{v // v - P (Kn v) = P g}`. -/
def nystromCollocationSolEquiv {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn) (g : E) :
    {w : E // w - Kn w = g} ≃ {v : E // v - P (Kn v) = P g} where
  toFun w := ⟨P w.val, proj_sub_proj_comp_eq_of_sub_eq hPK w.property⟩
  invFun v := ⟨g + Kn v.val, nystrom_interp_sub_eq_of_sub_proj_eq hPK v.property⟩
  left_inv w := Subtype.ext (add_comp_proj_eq_of_sub_eq hPK w.property)
  right_inv v := Subtype.ext (proj_add_eq_of_sub_proj_eq v.property)

/-- Definitional characterization of `ContinuousLinearMap.nystromCollocationSolEquiv`. -/
theorem nystromCollocationSolEquiv_def {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn) (g : E) :
    nystromCollocationSolEquiv hPK g =
      { toFun := fun w ↦ ⟨P w.val, proj_sub_proj_comp_eq_of_sub_eq hPK w.property⟩
        invFun := fun v ↦ ⟨g + Kn v.val, nystrom_interp_sub_eq_of_sub_proj_eq hPK v.property⟩
        left_inv := fun w ↦ Subtype.ext (add_comp_proj_eq_of_sub_eq hPK w.property)
        right_inv := fun v ↦ Subtype.ext (proj_add_eq_of_sub_proj_eq v.property) } := rfl

@[simp, grind =] theorem nystromCollocationSolEquiv_apply_coe {P Kn : E →L[𝕜] E}
    (hPK : Kn.comp P = Kn) (g : E) (w : {w : E // w - Kn w = g}) :
    (nystromCollocationSolEquiv hPK g w : E) = P w.val := rfl

@[simp, grind =] theorem nystromCollocationSolEquiv_symm_apply_coe {P Kn : E →L[𝕜] E}
    (hPK : Kn.comp P = Kn) (g : E) (v : {v : E // v - P (Kn v) = P g}) :
    ((nystromCollocationSolEquiv hPK g).symm v : E) = g + Kn v.val := rfl

/-- Solvability equivalence between `w - Kn w = g` and `v - P (Kn v) = P g` under `Kn ∘ P = Kn`. -/
theorem exists_sub_eq_iff_collocation {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn) (g : E) :
    (∃ w : E, w - Kn w = g) ↔ (∃ v : E, v - P (Kn v) = P g) :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨P w, proj_sub_proj_comp_eq_of_sub_eq hPK hw⟩,
   fun ⟨v, hv⟩ ↦ ⟨g + Kn v, nystrom_interp_sub_eq_of_sub_proj_eq hPK hv⟩⟩

/-- **Unique-solvability equivalence between Nyström and projected collocation equations**: under
`Kn ∘ P = Kn`, `(∃! w, w - Kn w = g) ↔ (∃! v, v - P (Kn v) = P g)`. -/
theorem existsUnique_sub_eq_iff_collocation {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn) (g : E) :
    (∃! w : E, w - Kn w = g) ↔ (∃! v : E, v - P (Kn v) = P g) := by
  constructor
  · rintro ⟨w₀, hw₀, huniq⟩
    refine ⟨P w₀, proj_sub_proj_comp_eq_of_sub_eq hPK hw₀, fun v hv ↦ ?_⟩
    have hw_eq : g + Kn v = w₀ := huniq (g + Kn v) (nystrom_interp_sub_eq_of_sub_proj_eq hPK hv)
    exact (proj_add_eq_of_sub_proj_eq hv).symm.trans (congrArg P hw_eq)
  · rintro ⟨v₀, hv₀, huniq⟩
    refine ⟨g + Kn v₀, nystrom_interp_sub_eq_of_sub_proj_eq hPK hv₀, fun w hw ↦ ?_⟩
    have hv_eq : P w = v₀ := huniq (P w) (proj_sub_proj_comp_eq_of_sub_eq hPK hw)
    exact (add_comp_proj_eq_of_sub_eq hPK hw).symm.trans (congrArg (fun z ↦ g + Kn z) hv_eq)

/-- Under `Kn ∘ P = Kn` and unique solvability, `v = P w` and `w = g + Kn v`. -/
theorem collocation_eq_proj_and_nystrom_eq_of_existsUnique {P Kn : E →L[𝕜] E}
    (hPK : Kn.comp P = Kn) {g w v : E} (huniq : ∃! w' : E, w' - Kn w' = g)
    (hw : w - Kn w = g) (hv : v - P (Kn v) = P g) : v = P w ∧ w = g + Kn v := by
  have hw_eq : g + Kn v = w := huniq.unique (nystrom_interp_sub_eq_of_sub_proj_eq hPK hv) hw
  exact ⟨(proj_add_eq_of_sub_proj_eq hv).symm.trans (congrArg P hw_eq), hw_eq.symm⟩
end NystromCollocationAlgebraic

section NystromCollocationNormed
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- **Projected collocation error bound**: if `v = P w`, `‖u - v‖ ≤ ‖u - P u‖ + ‖P‖ * ‖u - w‖`. -/
theorem norm_sub_collocation_le (P : E →L[𝕜] E) (u : E) {w v : E} (hv : v = P w) :
    ‖u - v‖ ≤ ‖u - P u‖ + ‖P‖ * ‖u - w‖ := by
  have hsplit : u - v = (u - P u) + P (u - w) := by rw [hv, map_sub]; abel
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right (le_opNorm P (u - w)) _)

/-- Combined Nyström–collocation error estimate under `Kn ∘ P = Kn` and unique solvability. -/
theorem norm_sub_collocation_le_of_existsUnique {P Kn : E →L[𝕜] E} (hPK : Kn.comp P = Kn)
    {g w v : E} (huniq : ∃! w' : E, w' - Kn w' = g) (hw : w - Kn w = g)
    (hv : v - P (Kn v) = P g) (u : E) : ‖u - v‖ ≤ ‖u - P u‖ + ‖P‖ * ‖u - w‖ :=
  norm_sub_collocation_le P u
    (collocation_eq_proj_and_nystrom_eq_of_existsUnique hPK huniq hw hv).1
end NystromCollocationNormed

end ContinuousLinearMap

/-! ### 3. Square Matrix Unique Solvability Criterion -/

namespace Matrix

section UniqueSolvability
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
/-- When `M : Matrix ι ι 𝕜` is invertible, `M *ᵥ c = b` holds if and only if `c = M⁻¹ *ᵥ b`. -/
theorem mulVec_eq_iff_eq_nonsing_inv_mulVec {M : Matrix ι ι 𝕜} (hM : IsUnit M)
    (c b : ι → 𝕜) : M *ᵥ c = b ↔ c = M⁻¹ *ᵥ b := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  constructor
  · rintro rfl; rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- **Unique solvability criterion for finite square linear systems**: over any field `𝕜` and
finite index set `ι`, for a fixed `b : ι → 𝕜`, `(∃! c : ι → 𝕜, M *ᵥ c = b) ↔ IsUnit M`. -/
theorem existsUnique_mulVec_iff_isUnit {M : Matrix ι ι 𝕜} (b : ι → 𝕜) :
    (∃! c : ι → 𝕜, M *ᵥ c = b) ↔ IsUnit M := by
  constructor
  · rintro ⟨c₀, hc₀, huniq⟩
    rw [← mulVec_injective_iff_isUnit]; intro x y hxy
    have hdiff : M *ᵥ (c₀ + (x - y)) = b := by
      rw [mulVec_add, hc₀, mulVec_sub, hxy, sub_self, add_zero]
    exact sub_eq_zero.mp (by simpa using huniq (c₀ + (x - y)) hdiff)
  · intro hM
    refine ⟨M⁻¹ *ᵥ b, (mulVec_eq_iff_eq_nonsing_inv_mulVec hM _ b).mpr rfl, fun c hc ↦ ?_⟩
    exact (mulVec_eq_iff_eq_nonsing_inv_mulVec hM c b).mp hc
end UniqueSolvability

end Matrix

/-! ### 4. Cardinal Interpolation Operators and Finite Matrix Collocation Reduction -/

namespace IntegralEquation

section CardinalOperators
variable {Ω 𝕜 ι : Type*} [TopologicalSpace Ω] [RCLike 𝕜] [Fintype ι]
/-- Synthesis map `c ↦ ∑ j, c j • φ j` expanding `c : ι → 𝕜` along `φ : ι → C(Ω, 𝕜)`. -/
def cardinalExpand (φ : ι → C(Ω, 𝕜)) (c : ι → 𝕜) : C(Ω, 𝕜) := ∑ j, c j • φ j

/-- Definitional formula for `IntegralEquation.cardinalExpand`. -/
theorem cardinalExpand_def (φ : ι → C(Ω, 𝕜)) (c : ι → 𝕜) :
    cardinalExpand φ c = ∑ j, c j • φ j := rfl

@[simp, grind =] theorem cardinalExpand_apply (φ : ι → C(Ω, 𝕜)) (c : ι → 𝕜) (x : Ω) :
    cardinalExpand φ c x = ∑ j, c j * φ j x := by simp [cardinalExpand]

@[simp] theorem cardinalExpand_zero (φ : ι → C(Ω, 𝕜)) :
    cardinalExpand φ (0 : ι → 𝕜) = 0 := by ext x; simp

/-- Cardinal nodal interpolation operator `f ↦ ∑ j, f (t j) • φ j` on `C(Ω, 𝕜)`. -/
def cardinalProjectorCLM (t : ι → Ω) (φ : ι → C(Ω, 𝕜)) : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜) :=
  ∑ j, (ContinuousMap.evalCLM 𝕜 (t j)).smulRight (φ j)

/-- Definitional expansion of `IntegralEquation.cardinalProjectorCLM`. -/
theorem cardinalProjectorCLM_def (t : ι → Ω) (φ : ι → C(Ω, 𝕜)) :
    cardinalProjectorCLM t φ = ∑ j, (ContinuousMap.evalCLM 𝕜 (t j)).smulRight (φ j) := rfl

/-- `cardinalProjectorCLM t φ f` expands the nodal values `fun j ↦ f (t j)` via `cardinalExpand`. -/
theorem cardinalProjectorCLM_eq_cardinalExpand (t : ι → Ω) (φ : ι → C(Ω, 𝕜)) (f : C(Ω, 𝕜)) :
    cardinalProjectorCLM t φ f = cardinalExpand φ (fun j ↦ f (t j)) := by
  ext x; simp [cardinalProjectorCLM]

@[simp, grind =] theorem cardinalProjectorCLM_apply (t : ι → Ω) (φ : ι → C(Ω, 𝕜))
    (f : C(Ω, 𝕜)) (x : Ω) : cardinalProjectorCLM t φ f x = ∑ j, f (t j) * φ j x := by
  rw [cardinalProjectorCLM_eq_cardinalExpand, cardinalExpand_apply]

/-- Every finite-rank cardinal interpolation operator `cardinalProjectorCLM t φ` over `𝕜`
(`[RCLike 𝕜]`) is a compact operator on `C(Ω, 𝕜)`. -/
theorem isCompactOperator_cardinalProjectorCLM (t : ι → Ω) (φ : ι → C(Ω, 𝕜)) :
    IsCompactOperator (cardinalProjectorCLM t φ) := by
  have hfn : (⇑(cardinalProjectorCLM t φ) : C(Ω, 𝕜) → C(Ω, 𝕜)) =
      ∑ j, ⇑(ContinuousLinearMap.toSpanSingleton 𝕜 (φ j)) ∘
        ⇑(ContinuousMap.evalCLM 𝕜 (t j)) := by ext f x; simp [cardinalProjectorCLM]
  rw [hfn]
  exact Finset.sum_induction _ IsCompactOperator (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero
    fun j _ ↦ (isCompactOperator_of_locallyCompactSpace_dom
      (ContinuousMap.evalCLM 𝕜 (t j))).clm_comp (ContinuousLinearMap.toSpanSingleton 𝕜 (φ j))

/-- Coarse operator-norm bound `‖cardinalProjectorCLM t φ‖ ≤ ∑ j, ‖φ j‖` on compact `Ω`. -/
theorem opNorm_cardinalProjectorCLM_le [CompactSpace Ω] (t : ι → Ω) (φ : ι → C(Ω, 𝕜)) :
    ‖cardinalProjectorCLM t φ‖ ≤ ∑ j, ‖φ j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ norm_nonneg (φ j))
    fun f ↦ (ContinuousMap.norm_le _
      (mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg (φ j)) (norm_nonneg f))).mpr fun x ↦ ?_
  rw [cardinalProjectorCLM_apply]
  calc ‖∑ j, f (t j) * φ j x‖ ≤ ∑ j, ‖f (t j) * φ j x‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖f‖ * ‖φ j‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f (t j))
          (ContinuousMap.norm_coe_le_norm (φ j) x) (norm_nonneg _) (norm_nonneg f)
    _ = (∑ j, ‖φ j‖) * ‖f‖ := by rw [← Finset.mul_sum, mul_comm]
end CardinalOperators

section CardinalCompactness
variable {Ω 𝕜 ι : Type*} [TopologicalSpace Ω] [RCLike 𝕜] [Finite ι] [DecidableEq ι]
/-- **Automatic compactness of nodal quadrature operators**: if `Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)`
depends only on nodal values at `t : ι → Ω` (admitting a cardinal family `φ`), then `Kn` is
compact. -/
theorem isCompactOperator_of_nodal_invariance {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    (hKn_nodes : ∀ f₁ f₂ : C(Ω, 𝕜), (∀ j, f₁ (t j) = f₂ (t j)) → Kn f₁ = Kn f₂) :
    IsCompactOperator Kn := by
  cases nonempty_fintype ι
  have hcomp : (⇑Kn : C(Ω, 𝕜) → C(Ω, 𝕜)) = ⇑Kn ∘ ⇑(cardinalProjectorCLM t φ) := by
    ext f x
    have hnod : Kn (cardinalProjectorCLM t φ f) = Kn f :=
      hKn_nodes (cardinalProjectorCLM t φ f) f fun j ↦ by simp [cardinalProjectorCLM_apply, hφ]
    exact (congrArg (fun g : C(Ω, 𝕜) ↦ g x) hnod).symm
  rw [hcomp]; exact (isCompactOperator_cardinalProjectorCLM t φ).clm_comp Kn
end CardinalCompactness

section CardinalCollocation
variable {Ω 𝕜 ι : Type*} [TopologicalSpace Ω] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
/-- Under `φ j (t i) = if i = j then 1 else 0`, `cardinalExpand φ c` evaluates to `c i` at `t i`. -/
theorem cardinalExpand_node {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) (c : ι → 𝕜) (i : ι) :
    cardinalExpand φ c (t i) = c i := by simp [hφ]

/-- Under `φ j (t i) = if i = j then 1 else 0`, `cardinalProjectorCLM t φ` interpolates `f` at
every node `t i`. -/
theorem cardinalProjectorCLM_node {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) (f : C(Ω, 𝕜)) (i : ι) :
    cardinalProjectorCLM t φ f (t i) = f (t i) := by
  rw [cardinalProjectorCLM_eq_cardinalExpand, cardinalExpand_node hφ]

/-- Under the Kronecker relation, `cardinalProjectorCLM t φ` fixes `cardinalExpand φ c`. -/
theorem cardinalProjectorCLM_cardinalExpand {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) (c : ι → 𝕜) :
    cardinalProjectorCLM t φ (cardinalExpand φ c) = cardinalExpand φ c := by
  rw [cardinalProjectorCLM_eq_cardinalExpand]
  exact congrArg (cardinalExpand φ) (funext fun j ↦ cardinalExpand_node hφ c j)

/-- Under the Kronecker relation, `cardinalProjectorCLM t φ` is idempotent (`P ∘ P = P`). -/
theorem cardinalProjectorCLM_comp_self {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) :
    (cardinalProjectorCLM t φ).comp (cardinalProjectorCLM t φ) = cardinalProjectorCLM t φ := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, cardinalProjectorCLM_eq_cardinalExpand t φ f,
    cardinalProjectorCLM_cardinalExpand hφ]

/-- **Nodal right-invariance (`Kn ∘ P = Kn`)**: if `Kn` depends on `f` only through `(f (t j))_j`
and `φ` is cardinal at `t`, then `Kn.comp (cardinalProjectorCLM t φ) = Kn`. -/
theorem comp_cardinalProjectorCLM_eq {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    (hKn_nodes : ∀ f₁ f₂ : C(Ω, 𝕜), (∀ j, f₁ (t j) = f₂ (t j)) → Kn f₁ = Kn f₂) :
    Kn.comp (cardinalProjectorCLM t φ) = Kn := by
  ext f x
  rw [ContinuousLinearMap.comp_apply,
    hKn_nodes (cardinalProjectorCLM t φ f) f (cardinalProjectorCLM_node hφ f)]

/-- Any solution `v` of `v - P (Kn v) = P g` equals `cardinalExpand φ (fun i ↦ v (t i))`. -/
theorem cardinalExpand_nodal_of_collocation {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {v g : C(Ω, 𝕜)}
    (hv : v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g) :
    cardinalExpand φ (fun i ↦ v (t i)) = v := by
  rw [← cardinalProjectorCLM_eq_cardinalExpand]
  have hv_eq : v = cardinalProjectorCLM t φ (g + Kn v) := by rw [map_add, ← hv, sub_add_cancel]
  conv_lhs => rw [hv_eq]
  rw [← ContinuousLinearMap.comp_apply, cardinalProjectorCLM_comp_self hφ, ← hv_eq]

/-- Evaluating a collocation solution `v - P (Kn v) = P g` at `t i` produces a solution
`c i := v (t i)` of `(1 - A) *ᵥ c = fun i ↦ g (t i)`. -/
theorem one_sub_mulVec_nodal_of_collocation {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    {v g : C(Ω, 𝕜)}
    (hv : v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g) :
    (1 - A) *ᵥ (fun i ↦ v (t i)) = fun i ↦ g (t i) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]; ext i
  have hev := congrArg (fun f : C(Ω, 𝕜) ↦ f (t i)) hv
  simp only [sub_apply, cardinalProjectorCLM_node hφ, hKn_eval] at hev
  simpa [Matrix.mulVec, dotProduct] using hev

/-- Expanding any discrete solution `c : ι → 𝕜` of `(1 - A) *ᵥ c = fun i ↦ g (t i)` via
`cardinalExpand φ c` solves `v - P (Kn v) = P g`. -/
theorem collocation_cardinalExpand_of_one_sub_mulVec {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    {c : ι → 𝕜} {g : C(Ω, 𝕜)} (hc : (1 - A) *ᵥ c = fun i ↦ g (t i)) :
    cardinalExpand φ c - cardinalProjectorCLM t φ (Kn (cardinalExpand φ c)) =
      cardinalProjectorCLM t φ g := by
  nth_rw 1 [← cardinalProjectorCLM_cardinalExpand hφ c]
  rw [← map_sub, cardinalProjectorCLM_eq_cardinalExpand, cardinalProjectorCLM_eq_cardinalExpand]
  refine congrArg (cardinalExpand φ) (funext fun i ↦ ?_)
  have hci := congrFun hc i; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hci
  simp only [sub_apply, cardinalExpand_node hφ, hKn_eval]
  simpa [Matrix.mulVec, dotProduct, cardinalExpand_node hφ] using hci

/-- **Cardinal collocation–matrix solution-set bijection** between `v - P (Kn v) = P g` and
`(1 - A) *ᵥ c = fun i ↦ g (t i)`. -/
def cardinalCollocationSolEquiv {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜)) :
    {v : C(Ω, 𝕜) // v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g} ≃
      {c : ι → 𝕜 // (1 - A) *ᵥ c = fun i ↦ g (t i)} where
  toFun v := ⟨fun i ↦ v.val (t i), one_sub_mulVec_nodal_of_collocation hφ hKn_eval v.property⟩
  invFun c := ⟨cardinalExpand φ c.val,
    collocation_cardinalExpand_of_one_sub_mulVec hφ hKn_eval c.property⟩
  left_inv v := Subtype.ext (cardinalExpand_nodal_of_collocation hφ v.property)
  right_inv c := Subtype.ext (funext fun i ↦ cardinalExpand_node hφ c.val i)

/-- Definitional formula for `IntegralEquation.cardinalCollocationSolEquiv`. -/
theorem cardinalCollocationSolEquiv_def {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜)) :
    cardinalCollocationSolEquiv hφ hKn_eval g =
      { toFun := fun v ↦ ⟨fun i ↦ v.val (t i),
        one_sub_mulVec_nodal_of_collocation hφ hKn_eval v.property⟩
        invFun := fun c ↦
          ⟨cardinalExpand φ c.val,
            collocation_cardinalExpand_of_one_sub_mulVec hφ hKn_eval c.property⟩
        left_inv := fun v ↦ Subtype.ext (cardinalExpand_nodal_of_collocation hφ v.property)
        right_inv := fun c ↦ Subtype.ext (funext fun i ↦ cardinalExpand_node hφ c.val i) } := rfl

@[simp, grind =] theorem cardinalCollocationSolEquiv_apply_coe {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜))
    (v : {v : C(Ω, 𝕜) // v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g})
    (i : ι) : (cardinalCollocationSolEquiv hφ hKn_eval g v : ι → 𝕜) i = v.val (t i) := rfl

@[simp, grind =] theorem cardinalCollocationSolEquiv_symm_apply_coe {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜)) (c : {c : ι → 𝕜 // (1 - A) *ᵥ c = fun i ↦ g (t i)}) :
    ((cardinalCollocationSolEquiv hφ hKn_eval g).symm c : C(Ω, 𝕜)) = cardinalExpand φ c.val := rfl

/-- Unique solvability of the projected cardinal collocation equation in `C(Ω, 𝕜)` is equivalent
to unique solvability of `(1 - A) *ᵥ c = fun i ↦ g (t i)`. -/
theorem existsUnique_collocation_iff_existsUnique_mulVec {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜)) :
    (∃! v : C(Ω, 𝕜), v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g) ↔
      (∃! c : ι → 𝕜, (1 - A) *ᵥ c = fun i ↦ g (t i)) := by
  constructor
  · rintro ⟨v₀, hv₀, huniq⟩
    refine ⟨fun i ↦ v₀ (t i), one_sub_mulVec_nodal_of_collocation hφ hKn_eval hv₀, fun c hc ↦ ?_⟩
    have hv_eq : cardinalExpand φ c = v₀ :=
      huniq (cardinalExpand φ c) (collocation_cardinalExpand_of_one_sub_mulVec hφ hKn_eval hc)
    ext i; rw [← cardinalExpand_node hφ c i, hv_eq]
  · rintro ⟨c₀, hc₀, huniq⟩
    refine ⟨cardinalExpand φ c₀, collocation_cardinalExpand_of_one_sub_mulVec hφ hKn_eval hc₀,
      fun v hv ↦ ?_⟩
    have hc_eq : (fun i ↦ v (t i)) = c₀ :=
      huniq (fun i ↦ v (t i)) (one_sub_mulVec_nodal_of_collocation hφ hKn_eval hv)
    exact (cardinalExpand_nodal_of_collocation hφ hv).symm.trans (congrArg (cardinalExpand φ) hc_eq)

/-- Unique solvability of `v - P (Kn v) = P g` in `C(Ω, 𝕜)` is equivalent to `IsUnit (1 - A)`. -/
theorem existsUnique_collocation_iff_isUnit {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (g : C(Ω, 𝕜)) :
    (∃! v : C(Ω, 𝕜), v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g) ↔
      IsUnit (1 - A) :=
  (existsUnique_collocation_iff_existsUnique_mulVec hφ hKn_eval g).trans
    (Matrix.existsUnique_mulVec_iff_isUnit (fun i ↦ g (t i)))

/-- **Full Nyström–matrix unique-solvability equivalence**: when `Kn` is nodally determined at `t`
with matrix `A`, `(∃! w : C(Ω, 𝕜), w - Kn w = g) ↔ IsUnit (1 - A)`. -/
theorem existsUnique_nystrom_iff_isUnit {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜}
    (hKn_nodes : ∀ f₁ f₂ : C(Ω, 𝕜), (∀ j, f₁ (t j) = f₂ (t j)) → Kn f₁ = Kn f₂)
    (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j)) (g : C(Ω, 𝕜)) :
    (∃! w : C(Ω, 𝕜), w - Kn w = g) ↔ IsUnit (1 - A) :=
  (ContinuousLinearMap.existsUnique_sub_eq_iff_collocation
    (comp_cardinalProjectorCLM_eq hφ hKn_nodes) g).trans
    (existsUnique_collocation_iff_isUnit hφ hKn_eval g)

/-- Under `IsUnit (1 - A)`, any collocation solution `v` and matrix solution `c` satisfy
`v = cardinalExpand φ c` and `∀ i, c i = v (t i)`. -/
theorem collocation_eq_cardinalExpand_and_nodal_eq {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜} (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (hA : IsUnit (1 - A)) {g v : C(Ω, 𝕜)} {c : ι → 𝕜}
    (hv : v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g)
    (hc : (1 - A) *ᵥ c = fun i ↦ g (t i)) : v = cardinalExpand φ c ∧ ∀ i, c i = v (t i) := by
  have hc_eq : c = fun i ↦ v (t i) :=
    ((Matrix.existsUnique_mulVec_iff_isUnit (fun i ↦ g (t i))).mpr hA).unique hc
      (one_sub_mulVec_nodal_of_collocation hφ hKn_eval hv)
  exact ⟨(cardinalExpand_nodal_of_collocation hφ hv).symm.trans
    (congrArg (cardinalExpand φ) hc_eq.symm), fun i ↦ congrFun hc_eq i⟩

/-- **Explicit reconstruction of collocation and Nyström solutions from `(1 - A)⁻¹`**. -/
theorem collocation_and_nystrom_eq_of_isUnit {t : ι → Ω} {φ : ι → C(Ω, 𝕜)}
    (hφ : ∀ i j, φ j (t i) = if i = j then 1 else 0) {Kn : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)}
    {A : Matrix ι ι 𝕜}
    (hKn_nodes : ∀ f₁ f₂ : C(Ω, 𝕜), (∀ j, f₁ (t j) = f₂ (t j)) → Kn f₁ = Kn f₂)
    (hKn_eval : ∀ (f : C(Ω, 𝕜)) (i : ι), (Kn f) (t i) = ∑ j, A i j * f (t j))
    (hA : IsUnit (1 - A)) (g : C(Ω, 𝕜)) :
    let c := (1 - A)⁻¹ *ᵥ fun i ↦ g (t i)
    let v := cardinalExpand φ c
    let w := g + Kn v
    (v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g ∧ ∀ i, v (t i) = c i) ∧
      w - Kn w = g ∧ cardinalProjectorCLM t φ w = v := by
  intro c v w
  have hc : (1 - A) *ᵥ c = fun i ↦ g (t i) :=
    (Matrix.mulVec_eq_iff_eq_nonsing_inv_mulVec hA c (fun i ↦ g (t i))).mpr rfl
  have hv : v - cardinalProjectorCLM t φ (Kn v) = cardinalProjectorCLM t φ g :=
    collocation_cardinalExpand_of_one_sub_mulVec hφ hKn_eval hc
  have hPK := comp_cardinalProjectorCLM_eq hφ hKn_nodes
  exact ⟨⟨hv, fun i ↦ cardinalExpand_node hφ c i⟩,
    ContinuousLinearMap.nystrom_interp_sub_eq_of_sub_proj_eq hPK hv,
    ContinuousLinearMap.proj_add_eq_of_sub_proj_eq hv⟩
end CardinalCollocation

/-! ### 5. Concrete Positive and Boundary-Sharpness Witnesses on `C([0, 1], ℝ)` -/

section UnitIntervalWitnesses
private lemma norm_one_unitIcc : ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ))‖ = 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨(0 : Set.Icc (0 : ℝ) 1)⟩; simp

/-- Exact reference rank-one operator `(X f)(s) = (1 / 2) * f(0)` on `C([0, 1], ℝ)`. -/
noncomputable def atkinsonWitnessExactCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ((1 / 2 : ℝ) • ContinuousMap.evalCLM ℝ (0 : Set.Icc (0 : ℝ) 1)).smulRight
    (1 : C(Set.Icc (0 : ℝ) 1, ℝ))

@[simp, grind =] theorem atkinsonWitnessExactCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (s : Set.Icc (0 : ℝ) 1) : atkinsonWitnessExactCLM f s = (1 / 2 : ℝ) * f 0 := by
  simp [atkinsonWitnessExactCLM]

/-- Perturbed rank-one operator `(Xn f)(s) = (1 / 4) * f(1)` on `C([0, 1], ℝ)`. -/
noncomputable def atkinsonWitnessApproxCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ((1 / 4 : ℝ) • ContinuousMap.evalCLM ℝ (1 : Set.Icc (0 : ℝ) 1)).smulRight
    (1 : C(Set.Icc (0 : ℝ) 1, ℝ))

@[simp, grind =] theorem atkinsonWitnessApproxCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (s : Set.Icc (0 : ℝ) 1) : atkinsonWitnessApproxCLM f s = (1 / 4 : ℝ) * f 1 := by
  simp [atkinsonWitnessApproxCLM]

/-- Explicit continuous linear equivalence `I - atkinsonWitnessExactCLM` on `C([0, 1], ℝ)` with
inverse `g ↦ g + g(0) • 1`. -/
noncomputable def atkinsonWitnessOneSubExactCLE :
    C(Set.Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonWitnessExactCLM)
    (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) +
      (ContinuousMap.evalCLM ℝ (0 : Set.Icc (0 : ℝ) 1)).smulRight (1 : C(Set.Icc (0 : ℝ) 1, ℝ)))
    (by ext g s; simp; ring) (by ext f s; simp; ring)

@[simp, grind =] theorem atkinsonWitnessOneSubExactCLE_toContinuousLinearMap :
    (atkinsonWitnessOneSubExactCLE :
      C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) =
      ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonWitnessExactCLM := rfl

@[simp, grind =] theorem atkinsonWitnessOneSubExactCLE_symm_apply
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Set.Icc (0 : ℝ) 1) :
    atkinsonWitnessOneSubExactCLE.symm g s = g s + g 0 := by simp [atkinsonWitnessOneSubExactCLE]

/-- Exact operator norm `‖(I - X)⁻¹‖ = 2` on `C([0, 1], ℝ)`. -/
theorem atkinsonWitness_opNorm_symm :
    ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ = 2 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    change ‖atkinsonWitnessOneSubExactCLE.symm g s‖ ≤ 2 * ‖g‖
    rw [atkinsonWitnessOneSubExactCLE_symm_apply]
    calc ‖g s + g 0‖ ≤ ‖g s‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g s)
          (ContinuousMap.norm_coe_le_norm g 0)
      _ = 2 * ‖g‖ := (two_mul ‖g‖).symm
  · have hle := ContinuousLinearMap.le_opNorm
      atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
    have hev : atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap 1 =
        (2 : ℝ) • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by
      ext s; change atkinsonWitnessOneSubExactCLE.symm 1 s = _; simp; norm_num
    rw [hev, norm_smul, norm_one_unitIcc, Real.norm_eq_abs] at hle; norm_num at hle; exact hle

/-- Exact operator norm `‖(X - Xn) ∘ Xn‖ = 1 / 16` for the positive witness on `C([0, 1], ℝ)`. -/
theorem atkinsonWitness_opNorm_sub_comp :
    ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ =
      1 / 16 := by
  set D := (atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM
  have hD_eval : ∀ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Set.Icc (0 : ℝ) 1),
      D f s = (1 / 16 : ℝ) * f 1 := fun f s ↦ by simp [D]; ring
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    rw [hD_eval, norm_mul, Real.norm_eq_abs]
    calc |(1 / 16 : ℝ)| * ‖f 1‖ = (1 / 16 : ℝ) * ‖f 1‖ := by norm_num
      _ ≤ (1 / 16 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm f 1) (by norm_num)
  · have hle := ContinuousLinearMap.le_opNorm D (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
    have hD1 : D 1 = (1 / 16 : ℝ) • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by ext s; rw [hD_eval]; simp
    rw [hD1, norm_smul, norm_one_unitIcc, Real.norm_eq_abs] at hle; norm_num at hle; exact hle

/-- Exact non-degenerate Brakhage–Atkinson product `‖R‖ * ‖(X - Xn) ∘ Xn‖ = 1 / 8`. -/
theorem atkinsonWitness_threshold_eq_one_eighth :
    ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ *
      ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ =
        1 / 8 := by rw [atkinsonWitness_opNorm_symm, atkinsonWitness_opNorm_sub_comp]; norm_num

/-- **Non-vacuity summary on `C([0, 1], ℝ)`**: `C([0, 1], ℝ)` is nontrivial, `X` and `Xn` are
distinct nonzero operators with `Xn` compact, and `0 < ‖R‖ * ‖(X - Xn) ∘ Xn‖ < 1`, so
`ContinuousLinearMap.atkinsonPerturbationCLE` applies and `I - Xn` is invertible. -/
theorem atkinsonWitness_positive_summary :
    Nontrivial C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      atkinsonWitnessExactCLM ≠ 0 ∧ atkinsonWitnessApproxCLM ≠ 0 ∧
      atkinsonWitnessExactCLM ≠ atkinsonWitnessApproxCLM ∧
      IsCompactOperator atkinsonWitnessApproxCLM ∧
      0 < ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ *
        ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ ∧
      ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ *
        ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ < 1 ∧
      IsUnit (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonWitnessApproxCLM) := by
  have hnt : Nontrivial C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨0, 1, fun h ↦ by have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f 0) h; simp at hev⟩
  have hX_ne : atkinsonWitnessExactCLM ≠ 0 := fun h ↦ by
    have hev := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T 1 0) h; simp at hev
  have hXn_ne : atkinsonWitnessApproxCLM ≠ 0 := fun h ↦ by
    have hev := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T 1 0) h; simp at hev
  have hne : atkinsonWitnessExactCLM ≠ atkinsonWitnessApproxCLM := fun h ↦ by
    have hev := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T 1 0) h
    simp only [atkinsonWitnessExactCLM_apply, atkinsonWitnessApproxCLM_apply,
      one_apply, mul_one] at hev; norm_num at hev
  have hcomp : IsCompactOperator atkinsonWitnessApproxCLM := by
    have hfn : (⇑atkinsonWitnessApproxCLM :
        C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ)) =
        ⇑(ContinuousLinearMap.toSpanSingleton ℝ (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) ∘
          ⇑((1 / 4 : ℝ) • ContinuousMap.evalCLM ℝ (1 : Set.Icc (0 : ℝ) 1)) := by ext f s; simp
    rw [hfn]; exact (isCompactOperator_of_locallyCompactSpace_dom _).clm_comp _
  have hlt : ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ *
      ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ < 1 := by
    rw [atkinsonWitness_threshold_eq_one_eighth]; norm_num
  have hpos : 0 < ‖atkinsonWitnessOneSubExactCLE.symm.toContinuousLinearMap‖ *
      ‖(atkinsonWitnessExactCLM - atkinsonWitnessApproxCLM).comp atkinsonWitnessApproxCLM‖ := by
    rw [atkinsonWitness_threshold_eq_one_eighth]; norm_num
  let ePert := ContinuousLinearMap.atkinsonPerturbationCLE
    atkinsonWitnessOneSubExactCLE rfl hcomp hlt
  have hunit :
      IsUnit (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonWitnessApproxCLM) := by
    rw [← ContinuousLinearMap.atkinsonPerturbationCLE_toContinuousLinearMap
      atkinsonWitnessOneSubExactCLE rfl hcomp hlt]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr ePert.bijective
  exact ⟨hnt, hX_ne, hXn_ne, hne, hcomp, hpos, hlt, hunit⟩

/-- Boundary rank-one operator `(Xn f)(s) = f(0)` on `C([0, 1], ℝ)` witnessing sharpness of
`‖R‖ * ‖(X - Xn) ∘ Xn‖ < 1` at `X = 0`. -/
noncomputable def atkinsonSharpnessCLM :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousMap.evalCLM ℝ (0 : Set.Icc (0 : ℝ) 1)).smulRight (1 : C(Set.Icc (0 : ℝ) 1, ℝ))

@[simp, grind =] theorem atkinsonSharpnessCLM_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (s : Set.Icc (0 : ℝ) 1) : atkinsonSharpnessCLM f s = f 0 := by simp [atkinsonSharpnessCLM]

/-- Exact operator norm `‖atkinsonSharpnessCLM‖ = 1` on `C([0, 1], ℝ)`. -/
theorem atkinsonSharpness_opNorm : ‖atkinsonSharpnessCLM‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]; refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s ↦ ?_
    rw [atkinsonSharpnessCLM_apply]; exact ContinuousMap.norm_coe_le_norm f 0
  · have hle := ContinuousLinearMap.le_opNorm atkinsonSharpnessCLM (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
    have h1 : atkinsonSharpnessCLM 1 = 1 := by ext s; simp
    simpa [h1, norm_one_unitIcc] using hle

/-- At `X = 0` (`e = refl`) and `Xn = atkinsonSharpnessCLM`, the Brakhage–Atkinson product equals
`1` precisely. -/
theorem atkinsonSharpness_threshold_eq_one :
    ‖(ContinuousLinearEquiv.refl ℝ C(Set.Icc (0 : ℝ) 1, ℝ)).symm.toContinuousLinearMap‖ *
      ‖((0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) -
        atkinsonSharpnessCLM).comp atkinsonSharpnessCLM‖ = 1 := by
  have hnt : Nontrivial C(Set.Icc (0 : ℝ) 1, ℝ) := atkinsonWitness_positive_summary.1
  have hrefl :
      (ContinuousLinearEquiv.refl ℝ C(Set.Icc (0 : ℝ) 1, ℝ)).symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := rfl
  have hcomp_eq :
      ((0 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) -
        atkinsonSharpnessCLM).comp atkinsonSharpnessCLM = -atkinsonSharpnessCLM := by ext f s; simp
  rw [hrefl, ContinuousLinearMap.norm_id, hcomp_eq, norm_neg, atkinsonSharpness_opNorm, mul_one]

/-- `I - atkinsonSharpnessCLM` is not injective on `C([0, 1], ℝ)` (`1` lies in its kernel). -/
theorem not_injective_id_sub_atkinsonSharpnessCLM :
    ¬ Function.Injective
      (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonSharpnessCLM) := by
  intro hinj
  have h10 : (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonSharpnessCLM) 1 =
      (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonSharpnessCLM) 0 := by ext s; simp
  have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f 0) (hinj h10); simp at hev

/-- `I - atkinsonSharpnessCLM` is not surjective on `C([0, 1], ℝ)` (`1` is outside its range). -/
theorem not_surjective_id_sub_atkinsonSharpnessCLM :
    ¬ Function.Surjective
      (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonSharpnessCLM) := by
  intro hsurj; obtain ⟨w, hw⟩ := hsurj 1
  have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f 0) hw; simp at hev

/-- `I - atkinsonSharpnessCLM` is not invertible in `C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)`. -/
theorem not_isUnit_id_sub_atkinsonSharpnessCLM :
    ¬ IsUnit (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - atkinsonSharpnessCLM) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact fun h ↦ not_injective_id_sub_atkinsonSharpnessCLM h.1

/-- **Sharpness of the strict Brakhage–Atkinson threshold `< 1`**: on `C([0, 1], ℝ)`, weakening
`‖R‖ * ‖(X - Xn) ∘ Xn‖ < 1` to `≤ 1` fails to guarantee invertibility or unique solvability of
`I - Xn`. -/
theorem exists_atkinson_threshold_one_not_isUnit :
    ∃ (e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))
      (X Xn : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)),
      e.toContinuousLinearMap = ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - X ∧
      IsCompactOperator Xn ∧
      ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ ≤ 1 ∧
      ¬ IsUnit (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) - Xn) ∧
      ¬ (∃! w : C(Set.Icc (0 : ℝ) 1, ℝ), w - Xn w = 0) := by
  have hcomp : IsCompactOperator atkinsonSharpnessCLM := by
    have hfn : (⇑atkinsonSharpnessCLM :
        C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ)) =
        ⇑(ContinuousLinearMap.toSpanSingleton ℝ (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) ∘
          ⇑(ContinuousMap.evalCLM ℝ (0 : Set.Icc (0 : ℝ) 1)) := by ext f s; simp
    rw [hfn]; exact (isCompactOperator_of_locallyCompactSpace_dom _).clm_comp _
  refine ⟨ContinuousLinearEquiv.refl ℝ C(Set.Icc (0 : ℝ) 1, ℝ), 0, atkinsonSharpnessCLM, ?_, hcomp,
    atkinsonSharpness_threshold_eq_one.le, not_isUnit_id_sub_atkinsonSharpnessCLM, ?_⟩
  · ext f s; simp
  · rintro ⟨w₀, _, huniq⟩
    have h0 : w₀ = 0 := (huniq 0 (by simp)).symm
    have h1 : (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) = w₀ := huniq 1 (by ext s; simp)
    have hev := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f 0) (h1.trans h0); simp at hev
end UnitIntervalWitnesses

end IntegralEquation
