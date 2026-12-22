/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Variable-Metric Proximal Operators and Extended-Real Strong Convexity

This module develops two closely linked tools of finite-dimensional and Hilbert-space convex
optimization:

1. **Variable-metric proximal operators** on `EuclideanSpace ℝ ι`: for a matrix `M : Matrix ι ι ℝ`
   and an extended-real functional `φ : EuclideanSpace ℝ ι → EReal`, the weighted proximal
   objective `variableMetricProxObj M φ y x := φ x + ((1 / 2) * Matrix.weightedNorm M (x - y) ^ 2)`
   defines the minimizer set `variableMetricProxSet M φ y` and chosen operator
   `variableMetricProx M φ y`. For positive-definite `M`, changing variables via a Gram factor
   `Aᵀ * A = M` reduces global existence, uniqueness, and the subdifferential characterization
   `x ∈ variableMetricProxSet M φ y ↔ M.toEuclideanLin (y - x) ∈ ∂φ(x)` directly to the standard
   Hilbert resolvent in `PaperLib.Analysis.Variational.MoreauDecomposition`.
2. **Extended-real strong convexity and conjugate reciprocity** on general real normed and inner
   product spaces `H`: `IsStrongConvexEReal μ φ` requires `∀ x, φ x ≠ ⊥` together with
   `StrongConvexOn {x | φ x ≠ ⊤} μ (fun x ↦ (φ x).toReal)`. Every subgradient of a `μ`-strongly
   convex extended-real functional satisfies the quadratic lower bound
   `(φ x).toReal + ⟪y - x, u⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (φ y).toReal`, yielding disjoint
   subdifferentials for `μ > 0`, while Fenchel–Moreau biconjugation yields full subgradient
   reciprocity `u ∈ ∂φ(x) ↔ x ∈ ∂φ⋆(u)` on complete real inner product spaces.

## Main declarations

* `TauCeti.variableMetricProxObj`, `TauCeti.variableMetricProxSet`, `TauCeti.variableMetricProx`:
  variable-metric proximal objective, minimizer set, and chosen proximal operator on
  `EuclideanSpace ℝ ι`, with `variableMetricProxObj_def`, `mem_variableMetricProxSet_iff`,
  `variableMetricProx_def`, and identity-metric reduction `variableMetricProx_one_eq_proximalMap`.
* `TauCeti.existsUnique_mem_variableMetricProxSet`,
  `TauCeti.variableMetricProx_mem_variableMetricProxSet`,
  `TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet`,
  `TauCeti.mem_variableMetricProxSet_iff_mem_subdifferential`,
  `TauCeti.eq_variableMetricProx_iff_mem_subdifferential`,
  `TauCeti.apply_variableMetricProx_ne_top`, `TauCeti.apply_variableMetricProx_ne_bot`,
  `TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential`: existence, uniqueness,
  subdifferential characterization, and finiteness of the variable-metric proximal operator for
  positive-definite `M`.
* `TauCeti.IsStrongConvexEReal`, `TauCeti.isStrongConvexEReal_def`,
  `TauCeti.isStrongConvexEReal_iff`, `TauCeti.isStrongConvexEReal_zero_of_convex_epigraph`:
  extended-real strong convexity on real normed spaces.
* `TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential`,
  `TauCeti.eq_of_mem_subdifferential_of_isStrongConvexEReal`,
  `TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate`: subgradient quadratic
  lower bound, subgradient separation under positive strong convexity, and Fenchel-conjugate
  subgradient reciprocity on real inner product / Hilbert spaces.
* `TauCeti.variableMetricProx_diagonal_fin_two`,
  `TauCeti.exists_isStrongConvexEReal_and_not_isStrongConvexEReal`: nontrivial `Fin 2` and
  `[Nontrivial]` non-vacuity and sharpness witnesses.

## References

* Yi Wei, Xufeng Cai, Jelena Diakonikolas, *Adaptive Delayed-Update Cyclic Algorithm for
  Variational Inequalities*, arXiv:2603.29128 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace TauCeti

/-! ### Variable-Metric Proximal Objective, Resolvent Set, and Operator -/

section VariableMetricProxDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The variable-metric proximal objective
`x ↦ φ x + (1 / 2) * Matrix.weightedNorm M (x - y) ^ 2` anchored at `y` with metric matrix `M`. -/
def variableMetricProxObj (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y x : EuclideanSpace ℝ ι) : EReal :=
  φ x + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - y) ^ 2 : ℝ) : EReal)

/-- Unfolded formula for `TauCeti.variableMetricProxObj`. -/
theorem variableMetricProxObj_def (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y x : EuclideanSpace ℝ ι) :
    variableMetricProxObj M φ y x =
      φ x + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - y) ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem variableMetricProxObj_self (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) : variableMetricProxObj M φ y y = φ y := by
  simp [variableMetricProxObj_def]

@[simp, grind =]
theorem variableMetricProxObj_one (φ : EuclideanSpace ℝ ι → EReal) (y x : EuclideanSpace ℝ ι) :
    variableMetricProxObj (1 : Matrix ι ι ℝ) φ y x =
      φ x + (((1 / 2 : ℝ) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  simp [variableMetricProxObj_def]

/-- The set of global minimizers of `variableMetricProxObj M φ y`. -/
def variableMetricProxSet (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ z, variableMetricProxObj M φ y x ≤ variableMetricProxObj M φ y z}

/-- Unfolded formula for `TauCeti.variableMetricProxSet`. -/
theorem variableMetricProxSet_def (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) :
    variableMetricProxSet M φ y =
      {x | ∀ z, variableMetricProxObj M φ y x ≤ variableMetricProxObj M φ y z} := rfl

@[simp, grind =]
theorem mem_variableMetricProxSet_iff {M : Matrix ι ι ℝ} {φ : EuclideanSpace ℝ ι → EReal}
    {y x : EuclideanSpace ℝ ι} :
    x ∈ variableMetricProxSet M φ y ↔
      ∀ z, variableMetricProxObj M φ y x ≤ variableMetricProxObj M φ y z := Iff.rfl

/-- The variable-metric proximal operator `prox_{M, φ}(y)`, selecting a minimizer from
`variableMetricProxSet M φ y` when nonempty and defaulting to `y` otherwise. -/
def variableMetricProx (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical exact if h : (variableMetricProxSet M φ y).Nonempty then h.choose else y

/-- Unfolded `dite` formula for `TauCeti.variableMetricProx`. -/
theorem variableMetricProx_def (M : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) :
    variableMetricProx M φ y =
      @dite (EuclideanSpace ℝ ι) (variableMetricProxSet M φ y).Nonempty (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ y) := rfl

/-- Whenever `variableMetricProxSet M φ y` is nonempty, `variableMetricProx M φ y` lies in it. -/
theorem variableMetricProx_mem_of_nonempty {M : Matrix ι ι ℝ} {φ : EuclideanSpace ℝ ι → EReal}
    {y : EuclideanSpace ℝ ι} (h : (variableMetricProxSet M φ y).Nonempty) :
    variableMetricProx M φ y ∈ variableMetricProxSet M φ y := by
  rw [variableMetricProx_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- For the identity metric `M = 1`, `variableMetricProxSet 1 φ y` coincides with the standard
unit-step resolvent `moreauYosidaResolvent φ 1 y`. -/
@[simp, grind =]
theorem variableMetricProxSet_one_eq_moreauYosidaResolvent (φ : EuclideanSpace ℝ ι → EReal)
    (y : EuclideanSpace ℝ ι) :
    variableMetricProxSet (1 : Matrix ι ι ℝ) φ y = moreauYosidaResolvent φ 1 y := by
  ext x
  rw [mem_variableMetricProxSet_iff, mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hpen (w : EuclideanSpace ℝ ι) :
      ((edist y w ^ 2 / (2 * (1 : NNReal)) : ENNReal) : EReal) =
        (((1 / 2 : ℝ) * ‖w - y‖ ^ 2 : ℝ) : EReal) := by
    rw [coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, norm_sub_rev]
    congr 1; push_cast; ring
  simp only [variableMetricProxObj_one, hpen]

/-- For the identity metric `M = 1` and proper `φ` with convex real epigraph,
`variableMetricProx 1 φ y` equals `proximalMap φ 1 y`. -/
theorem variableMetricProx_one_eq_proximalMap {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (y : EuclideanSpace ℝ ι) :
    variableMetricProx (1 : Matrix ι ι ℝ) φ y = proximalMap φ 1 y := by
  by_cases hne : (moreauYosidaResolvent φ 1 y).Nonempty
  · have hsub := subsingleton_moreauYosidaResolvent hφ hconv zero_lt_one y
    have hmem₁ : variableMetricProx (1 : Matrix ι ι ℝ) φ y ∈ moreauYosidaResolvent φ 1 y := by
      rw [← variableMetricProxSet_one_eq_moreauYosidaResolvent]
      exact variableMetricProx_mem_of_nonempty
        (by rwa [variableMetricProxSet_one_eq_moreauYosidaResolvent])
    exact hsub hmem₁ (proximalMap_mem_of_nonempty hne)
  · have hne' : ¬ (variableMetricProxSet (1 : Matrix ι ι ℝ) φ y).Nonempty := by
      rwa [variableMetricProxSet_one_eq_moreauYosidaResolvent]
    rw [variableMetricProx_def, proximalMap_def]
    simp only [hne', hne, ↓reduceDIte]

end VariableMetricProxDefs

/-! ### Existence, Uniqueness, and Subdifferential Characterization -/

section VariableMetricProxTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma variableMetricProxObj_eq_pullback {A M : Matrix ι ι ℝ} (hAT : Aᵀ * A = M)
    (hdet : A.det ≠ 0) (φ : EuclideanSpace ℝ ι → EReal) (y x : EuclideanSpace ℝ ι) :
    variableMetricProxObj M φ y x =
      variableMetricProxObj (1 : Matrix ι ι ℝ) (φ ∘ (A.toEuclideanCLE hdet).symm)
        (A.toEuclideanCLE hdet y) (A.toEuclideanCLE hdet x) := by
  rw [variableMetricProxObj_def, variableMetricProxObj_one, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply, Matrix.weightedNorm_eq_norm_toEuclideanLin hAT,
    map_sub, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]

private lemma mem_variableMetricProxSet_iff_mem_moreauYosidaResolvent_comp {A M : Matrix ι ι ℝ}
    (hAT : Aᵀ * A = M) (hdet : A.det ≠ 0) (φ : EuclideanSpace ℝ ι → EReal)
    (y x : EuclideanSpace ℝ ι) :
    x ∈ variableMetricProxSet M φ y ↔
      A.toEuclideanCLE hdet x ∈
        moreauYosidaResolvent (φ ∘ (A.toEuclideanCLE hdet).symm) 1 (A.toEuclideanCLE hdet y) := by
  rw [← variableMetricProxSet_one_eq_moreauYosidaResolvent, mem_variableMetricProxSet_iff,
    mem_variableMetricProxSet_iff]
  constructor
  · intro hx w
    have := hx ((A.toEuclideanCLE hdet).symm w)
    rw [variableMetricProxObj_eq_pullback hAT hdet φ y x,
      variableMetricProxObj_eq_pullback hAT hdet φ y ((A.toEuclideanCLE hdet).symm w),
      ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  · intro hx z
    rw [variableMetricProxObj_eq_pullback hAT hdet φ y x,
      variableMetricProxObj_eq_pullback hAT hdet φ y z]
    exact hx (A.toEuclideanCLE hdet z)

private lemma isProper_comp_toEuclideanCLE_symm {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ) :
    IsProper (φ ∘ (A.toEuclideanCLE hdet).symm) := by
  rw [isProper_iff]
  refine ⟨fun u ↦ hφ.ne_bot _, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  exact ⟨A.toEuclideanCLE hdet x₀, by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hx₀⟩

private lemma convex_epigraph_comp_toEuclideanCLE_symm {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0)
    {φ : EuclideanSpace ℝ ι → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (φ ∘ (A.toEuclideanCLE hdet).symm) p.1 ≤ p.2} := by
  let L : EuclideanSpace ℝ ι × ℝ →ₗ[ℝ] EuclideanSpace ℝ ι × ℝ :=
    ((A.toEuclideanCLE hdet).symm.toLinearMap).prodMap LinearMap.id
  convert hconv.linear_preimage L using 1
  ext ⟨u, r⟩
  simp [L]

private lemma mem_subdifferential_comp_toEuclideanCLE_symm_iff {A M : Matrix ι ι ℝ}
    (hAT : Aᵀ * A = M) (hdet : A.det ≠ 0) {φ : EuclideanSpace ℝ ι → EReal}
    {y x : EuclideanSpace ℝ ι} :
    A.toEuclideanCLE hdet y - A.toEuclideanCLE hdet x ∈
        subdifferential (innerₗ (EuclideanSpace ℝ ι)) (φ ∘ (A.toEuclideanCLE hdet).symm)
          (A.toEuclideanCLE hdet x) ↔
      M.toEuclideanLin (y - x) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x := by
  let e := A.toEuclideanCLE hdet
  have hinner (z : EuclideanSpace ℝ ι) :
      ⟪e z - e x, e y - e x⟫_ℝ = ⟪z - x, M.toEuclideanLin (y - x)⟫_ℝ := by
    have h1 : e z - e x = A.toEuclideanLin (z - x) := by simp [e, map_sub]
    have h2 : e y - e x = A.toEuclideanLin (y - x) := by simp [e, map_sub]
    rw [h1, h2, real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      ← Matrix.mul_toEuclideanLin_apply, hAT, real_inner_comm]
  rw [mem_subdifferential_iff, mem_subdifferential_iff]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, innerₗ_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z
    have hz := h (e z)
    simp only [ContinuousLinearEquiv.symm_apply_apply, e] at hz
    rwa [hinner z] at hz
  · intro h w
    have hw := h (e.symm w)
    have hwin := hinner (e.symm w)
    simp only [ContinuousLinearEquiv.apply_symm_apply, e] at hwin
    rwa [hwin]

/-- **Subdifferential characterization of the variable-metric proximal minimizer set.** For a
positive-definite real matrix `M` and a proper functional `φ : EuclideanSpace ℝ ι → EReal` with
convex real epigraph, `x ∈ variableMetricProxSet M φ y` if and only if
`M.toEuclideanLin (y - x) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x`. -/
theorem mem_variableMetricProxSet_iff_mem_subdifferential {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2}) (y x : EuclideanSpace ℝ ι) :
    x ∈ variableMetricProxSet M φ y ↔
      M.toEuclideanLin (y - x) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM.posSemidef
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hunit : IsUnit A := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hM
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  rw [mem_variableMetricProxSet_iff_mem_moreauYosidaResolvent_comp hAT hdet φ y x,
    mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_comp_toEuclideanCLE_symm hdet hφ)
      (convex_epigraph_comp_toEuclideanCLE_symm hdet hconv) zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul]
  exact mem_subdifferential_comp_toEuclideanCLE_symm_iff hAT hdet

/-- **Existence and uniqueness of the variable-metric proximal minimizer.** For `M.PosDef` and a
proper lower semicontinuous functional `φ : EuclideanSpace ℝ ι → EReal` with convex real epigraph,
every `y` admits a unique minimizer `x ∈ variableMetricProxSet M φ y`. -/
theorem existsUnique_mem_variableMetricProxSet {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    ∃! x : EuclideanSpace ℝ ι, x ∈ variableMetricProxSet M φ y := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM.posSemidef
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hunit : IsUnit A := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hM
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  let e := A.toEuclideanCLE hdet
  have hlsc' : LowerSemicontinuous (φ ∘ e.symm) :=
    fun u ↦ (hlsc (e.symm u)).comp e.symm.continuousAt
  obtain ⟨u, hu, huniq⟩ := existsUnique_mem_moreauYosidaResolvent
    (isProper_comp_toEuclideanCLE_symm hdet hφ)
    (convex_epigraph_comp_toEuclideanCLE_symm hdet hconv) hlsc' zero_lt_one (e y)
  refine ⟨e.symm u, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [mem_variableMetricProxSet_iff_mem_moreauYosidaResolvent_comp hAT hdet]
    simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hu
  · dsimp only at hz
    rw [mem_variableMetricProxSet_iff_mem_moreauYosidaResolvent_comp hAT hdet] at hz
    have heq := huniq (e z) hz
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]

/-- Under `M.PosDef` and proper convex l.s.c. hypotheses on `φ`, `variableMetricProx M φ y` belongs
to `variableMetricProxSet M φ y`. -/
theorem variableMetricProx_mem_variableMetricProxSet {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    variableMetricProx M φ y ∈ variableMetricProxSet M φ y :=
  variableMetricProx_mem_of_nonempty
    (existsUnique_mem_variableMetricProxSet hM hφ hconv hlsc y).exists

/-- Any minimizer `x ∈ variableMetricProxSet M φ y` equals `variableMetricProx M φ y`. -/
theorem eq_variableMetricProx_of_mem_variableMetricProxSet {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {y x : EuclideanSpace ℝ ι}
    (hx : x ∈ variableMetricProxSet M φ y) :
    x = variableMetricProx M φ y :=
  (existsUnique_mem_variableMetricProxSet hM hφ hconv hlsc y).unique hx
    (variableMetricProx_mem_variableMetricProxSet hM hφ hconv hlsc y)

/-- Subdifferential characterization of `variableMetricProx M φ y`:
`x = variableMetricProx M φ y` iff
`M.toEuclideanLin (y - x) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x`. -/
theorem eq_variableMetricProx_iff_mem_subdifferential {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {y x : EuclideanSpace ℝ ι} :
    x = variableMetricProx M φ y ↔
      M.toEuclideanLin (y - x) ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x := by
  rw [← mem_variableMetricProxSet_iff_mem_subdifferential hM hφ hconv y x]
  exact ⟨fun h ↦ h ▸ variableMetricProx_mem_variableMetricProxSet hM hφ hconv hlsc y,
    eq_variableMetricProx_of_mem_variableMetricProxSet hM hφ hconv hlsc⟩

/-- The variable-metric proximal step satisfies the subdifferential inclusion
`M.toEuclideanLin (y - variableMetricProx M φ y) ∈ ∂φ(variableMetricProx M φ y)`. -/
theorem toEuclideanLin_sub_variableMetricProx_mem_subdifferential {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (y - variableMetricProx M φ y) ∈
      subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ (variableMetricProx M φ y) :=
  (eq_variableMetricProx_iff_mem_subdifferential hM hφ hconv hlsc).mp rfl

/-- Under `M.PosDef` and proper convex l.s.c. hypotheses, `φ` is never `⊤` at
`variableMetricProx M φ y`. -/
theorem apply_variableMetricProx_ne_top {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    φ (variableMetricProx M φ y) ≠ ⊤ :=
  ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (toEuclideanLin_sub_variableMetricProx_mem_subdifferential hM hφ hconv hlsc y)

/-- For any proper functional `φ`, `φ` is never `⊥` at `variableMetricProx M φ y`. -/
theorem apply_variableMetricProx_ne_bot (M : Matrix ι ι ℝ)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ) (y : EuclideanSpace ℝ ι) :
    φ (variableMetricProx M φ y) ≠ ⊥ :=
  hφ.ne_bot _

end VariableMetricProxTheory

/-! ### Extended-Real Strong Convexity, Subgradient Inequality, and Conjugate Reciprocity -/

section StrongConvexEReal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An extended-real functional `φ : H → EReal` is `μ`-strongly convex if it never takes the value
`⊥` and its real representative `x ↦ (φ x).toReal` is `μ`-strongly convex on the effective domain
`{x | φ x ≠ ⊤}`. -/
def IsStrongConvexEReal (μ : ℝ) (φ : H → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧ StrongConvexOn {x | φ x ≠ ⊤} μ (fun x ↦ (φ x).toReal)

/-- Unfolded definition of `TauCeti.IsStrongConvexEReal`. -/
theorem isStrongConvexEReal_def (μ : ℝ) (φ : H → EReal) :
    IsStrongConvexEReal μ φ =
      ((∀ x, φ x ≠ ⊥) ∧ StrongConvexOn {x | φ x ≠ ⊤} μ (fun x ↦ (φ x).toReal)) := rfl

@[simp, grind =]
theorem isStrongConvexEReal_iff {μ : ℝ} {φ : H → EReal} :
    IsStrongConvexEReal μ φ ↔
      (∀ x, φ x ≠ ⊥) ∧ StrongConvexOn {x | φ x ≠ ⊤} μ (fun x ↦ (φ x).toReal) := Iff.rfl

/-- Monotonicity of `IsStrongConvexEReal` in the strong-convexity modulus: if `μ₁ ≤ μ₂` and `φ` is
`μ₂`-strongly convex, then `φ` is `μ₁`-strongly convex. -/
theorem IsStrongConvexEReal.mono {μ₁ μ₂ : ℝ} {φ : H → EReal} (hφ : IsStrongConvexEReal μ₂ φ)
    (hμ : μ₁ ≤ μ₂) : IsStrongConvexEReal μ₁ φ :=
  ⟨hφ.1, hφ.2.mono hμ⟩

/-- A functional `φ : H → EReal` that never takes `⊥` and has convex real epigraph is `0`-strongly
convex in the extended-real sense. -/
theorem isStrongConvexEReal_zero_of_convex_epigraph {φ : H → EReal} (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) : IsStrongConvexEReal 0 φ :=
  ⟨hbot, strongConvexOn_zero.mpr (convexOn_toReal hconv hbot)⟩

/-- A `μ`-strongly convex real-valued function coerced to `EReal` satisfies
`IsStrongConvexEReal`. -/
theorem isStrongConvexEReal_coe {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn univ μ f) :
    IsStrongConvexEReal μ (fun x ↦ (f x : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_ne_bot (f x), ?_⟩
  have hdom : {x : H | (f x : EReal) ≠ ⊤} = univ := by ext x; simp
  simpa only [hdom, EReal.toReal_coe] using hf

end StrongConvexEReal

section SubgradientStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Subgradient inequality for extended-real strongly convex functionals.** If
`IsStrongConvexEReal μ φ` (for arbitrary `μ : ℝ`), `u ∈ subdifferential (innerₗ H) φ x`, and
`φ y ≠ ⊤`, then `(φ x).toReal + ⟪y - x, u⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (φ y).toReal`. -/
theorem toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential {μ : ℝ} {φ : H → EReal}
    (hφ : IsStrongConvexEReal μ φ) {x y u : H} (hu : u ∈ subdifferential (innerₗ H) φ x)
    (hy : φ y ≠ ⊤) :
    (φ x).toReal + ⟪y - x, u⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ (φ y).toReal := by
  have hx : φ x ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ H) hu
  have hle (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      t * ⟪y - x, u⟫_ℝ + (1 - t) * t * (μ / 2 * ‖y - x‖ ^ 2) ≤
        t * ((φ y).toReal - (φ x).toReal) := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    set z := (1 - t) • x + t • y
    have hz_dom : φ z ≠ ⊤ := hφ.2.1 hx hy h1t ht.1.le (sub_add_cancel 1 t)
    have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hz_dom
    have hzx : z - x = t • (y - x) := by simp only [z]; module
    rw [innerₗ_apply_apply, hzx, real_inner_smul_left] at hsub
    have hsc := hφ.2.2 hx hy h1t ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc
    linarith
  have hdiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪y - x, u⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) ≤ (φ y).toReal - (φ x).toReal := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hmul : t * (⟪y - x, u⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) ≤
        t * ((φ y).toReal - (φ x).toReal) := by
      have := hle t ht; linarith
    exact le_of_mul_le_mul_left hmul ht0
  have hlim : Tendsto (fun t : ℝ ↦ ⟪y - x, u⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (⟪y - x, u⟫_ℝ + (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hbound := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hdiv)
  linarith

/-- **Subdifferential separation under positive strong convexity.** If `IsStrongConvexEReal μ φ`
with `0 < μ`, then two points sharing a subgradient coincide. -/
theorem eq_of_mem_subdifferential_of_isStrongConvexEReal {μ : ℝ} {φ : H → EReal}
    (hφ : IsStrongConvexEReal μ φ) (hμ : 0 < μ) {x₁ x₂ u : H}
    (h₁ : u ∈ subdifferential (innerₗ H) φ x₁) (h₂ : u ∈ subdifferential (innerₗ H) φ x₂) :
    x₁ = x₂ := by
  have h12 := toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ h₁
    (ne_top_of_mem_subdifferential (innerₗ H) h₂)
  have h21 := toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ h₂
    (ne_top_of_mem_subdifferential (innerₗ H) h₁)
  rw [← neg_sub x₂ x₁, inner_neg_left, norm_neg] at h21
  have hsq : ‖x₂ - x₁‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖x₂ - x₁‖ = 0 := by nlinarith [norm_nonneg (x₂ - x₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- **Conjugate-subgradient reciprocity on a real Hilbert space.** For proper lower semicontinuous
`φ : H → EReal` with convex real epigraph on a complete real inner product space `H`,
`u ∈ subdifferential (innerₗ H) φ x` if and only if
`x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) u`. -/
theorem mem_subdifferential_iff_mem_subdifferential_fenchelConjugate [CompleteSpace H]
    {φ : H → EReal} (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {x u : H} :
    u ∈ subdifferential (innerₗ H) φ x ↔
      x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) u := by
  have hbiconj : fenchelConjugate (innerₗ H).flip (fenchelConjugate (innerₗ H) φ) x = φ x := by
    rw [flip_innerₗ]
    exact congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hφ.ne_bot) x
  simpa only [flip_innerₗ] using (mem_subdifferential_fenchelConjugate_iff (innerₗ H) hbiconj).symm

end SubgradientStrongConvexity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active `Fin 2` non-vacuity and anisotropic witness for `variableMetricProx`: with
`M = diag(1, 4)` and `φ(x) = (1 / 2) * ‖x‖ ^ 2`, `variableMetricProx M φ y` rescales the first
coordinate by `1 / 2` and the second coordinate by `4 / 5`, separating it from the Euclidean
identity-metric proximal map `proximalMap φ 1 y = (1 / 2) • y`. -/
theorem variableMetricProx_diagonal_fin_two (y : EuclideanSpace ℝ (Fin 2)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let φ : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![((1 / 2 : ℝ) * y 0), ((4 / 5 : ℝ) * y 1)]
    Nontrivial (Fin 2) ∧ M.PosDef ∧ IsProper φ ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      variableMetricProx M φ y = xStar := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let φ : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((1 / 2 : ℝ) * y 0), ((4 / 5 : ℝ) * y 1)]
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hφ_eq : φ = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext x; dsimp only [φ]; congr 1; ring
  have hprop : IsProper φ := hφ_eq ▸ isProper_half_norm_sq
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | φ p.1 ≤ p.2} :=
    hφ_eq ▸ convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φ := hφ_eq ▸ lowerSemicontinuous_half_norm_sq
  refine ⟨inferInstance, hM, hprop, hconv, hlsc, ?_⟩
  symm
  rw [eq_variableMetricProx_iff_mem_subdifferential hM hprop hconv hlsc]
  have hMx : M.toEuclideanLin (y - xStar) = xStar := by
    ext i
    simp only [M, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.sub_apply, WithLp.ofLp_toLp]
    fin_cases i <;> simp <;> ring
  rw [hMx, mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  have hsq : 0 ≤ ‖z - xStar‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hcomm : ⟪z - xStar, xStar⟫_ℝ = ⟪z, xStar⟫_ℝ - ‖xStar‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Positive and negative non-tautology witnesses for `IsStrongConvexEReal` on any nontrivial real
inner product space `H`: `x ↦ ‖x‖ ^ 2 / 2` is `1`-strongly convex, whereas the constant `0`
functional is not `μ`-strongly convex for any `0 < μ`. -/
theorem exists_isStrongConvexEReal_and_not_isStrongConvexEReal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ φ : H → EReal, IsProper φ ∧ IsStrongConvexEReal 1 φ) ∧
    (∃ ψ : H → EReal, IsProper ψ ∧ ∀ μ : ℝ, 0 < μ → ¬ IsStrongConvexEReal μ ψ) := by
  refine ⟨⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), isProper_half_norm_sq, ?_⟩,
    ⟨fun _ ↦ ((0 : ℝ) : EReal), isProper_coe (fun _ ↦ (0 : ℝ)), fun μ hμ hsc ↦ ?_⟩⟩
  · refine isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
    have hconst : (fun x : H ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext x; ring
    rw [hconst]
    exact convexOn_const 0 convex_univ
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h0 : (0 : H) ∈ subdifferential (innerₗ H) (fun _ ↦ ((0 : ℝ) : EReal)) 0 := by
      rw [mem_subdifferential_coe_iff]; intro z; simp
    have hx_sub : (0 : H) ∈ subdifferential (innerₗ H) (fun _ ↦ ((0 : ℝ) : EReal)) x := by
      rw [mem_subdifferential_coe_iff]; intro z; simp
    exact hx (eq_of_mem_subdifferential_of_isStrongConvexEReal hsc hμ hx_sub h0)

end Witnesses

end TauCeti

end

end
