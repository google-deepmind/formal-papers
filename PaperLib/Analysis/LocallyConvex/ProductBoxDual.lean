/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PaperLib.Analysis.LocallyConvex.ProductConstraintDual
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Weak-\* Transposes, Weak-\* Duals of Products, and Product-Box Support Functions

This module complements `PaperLib.Analysis.LocallyConvex.ProductConstraintDual` and
`PaperLib.Analysis.Convex.WeakStarEpigraph` with weak-\* functoriality, family evaluation,
and closed-form support functions of Tychonoff product boxes under standard Lean axioms:

1. **Weak-\* continuous transpose (`ContinuousLinearMap.weakDualMap`)**: every continuous linear map
   `A : E →L[𝕜] F` between topological `𝕜`-modules induces a continuous linear map
   `A.weakDualMap : WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` for the weak-\* topologies, satisfying
   `(A.weakDualMap y') x = y' (A x)`, contravariant functoriality
   `(B.comp A).weakDualMap = A.weakDualMap.comp B.weakDualMap`, and full `𝕜`-linearity in `A`.
2. **Weak-\* dual of an arbitrary Cartesian product `ι → ℝ`
   (`LocallyConvex.finsuppWeakDualEquiv`)**: composing `LocallyConvex.finsuppEquivStrongDualPi ι`
   with `StrongDual.toWeakDual` yields `(ι →₀ ℝ) ≃ₗ[ℝ] WeakDual ℝ (ι → ℝ)`. Under this
   identification, the weak-\* transpose of the coordinate evaluation map
   `evalFamilyCLM a : E →L[ℝ] (ι → ℝ)` induced by `a : ι → WeakDual ℝ E` evaluates at
   `finsuppWeakDualEquiv ι μ` to `∑ i ∈ μ.support, μ i • a i`.
3. **Support functions of Tychonoff product boxes (`LocallyConvex.iSup_finsupp_sum_mem_pi_Icc`)**:
   for bounds `α β : ι → ℝ` with `∀ i, α i ≤ β i`, the product box
   `Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` is nonempty, convex, and compact in `ι → ℝ`, and
   its extended-real support function at any `μ : ι →₀ ℝ` evaluates in closed form to
   `∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i)`, equivalently
   `∑ i ∈ μ.support, (μ i * α i + (β i - α i) * max (μ i) 0)`.

## References

* H. H. Schaefer, *Topological Vector Spaces*, 2nd ed., Springer, 1999, Ch. IV, §4.3 (duality of
  topological products and direct sums, weak-\* transpose).
* G. Köthe, *Topological Vector Spaces I*, Springer, 1969, §22.5 (the topological dual of
  $\prod_{i \in \iota} \mathbb{R}$ as $\bigoplus_{i \in \iota} \mathbb{R}$).
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §13 (support functions of
  Cartesian products and intervals).
* Nguyen Dinh, Miguel A. Goberna, Michel Volle, *Primal and Dual Characterizations for Farkas
  type Lemmas in Terms of Closedness Criteria*, arXiv:2503.04226 (2025) (source licensed under
  CC BY 4.0).

## Main declarations

* `ContinuousLinearMap.weakDualMap`: weak-\* continuous transpose
  `WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` of `A : E →L[𝕜] F`.
* `LocallyConvex.finsuppWeakDualEquiv`: linear isomorphism `(ι →₀ ℝ) ≃ₗ[ℝ] WeakDual ℝ (ι → ℝ)`.
* `LocallyConvex.evalFamilyCLM` and `LocallyConvex.weakDualMap_evalFamilyCLM_finsupp`: continuous
  linear evaluation of a family `a : ι → WeakDual ℝ E` and its weak-\* transpose on `ι →₀ ℝ`.
* `LocallyConvex.weakDualPairing_flip_surjective`,
  `LocallyConvex.supportFun_weakDualPairing_image`, and `LocallyConvex.piFinsuppPairing`:
  representation and image pullback for `(WeakDual.pairing ℝ E).flip`, plus the canonical
  pairing on `(ι → ℝ, ι →₀ ℝ)`.
* `LocallyConvex.iSup_finsupp_sum_mem_pi_Icc`,
  `LocallyConvex.supportFun_weakDualPairing_pi_Icc`, and
  `LocallyConvex.supportFun_piFinsuppPairing_pi_Icc`: closed-form support functions of compact
  Tychonoff product boxes in `ι → ℝ`.
-/

public section

open Filter Set Topology

/-! ### Weak-\* continuous transpose of a continuous linear map -/

namespace ContinuousLinearMap

section Semiring

variable {𝕜 E F G : Type*}
  [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]

/-- The weak-\* continuous transpose `WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E` of a continuous linear map
`A : E →L[𝕜] F`, sending `y'` to `x ↦ y' (A x)`. -/
noncomputable def weakDualMap (A : E →L[𝕜] F) : WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 E where
  toFun y' := StrongDual.toWeakDual ((WeakDual.toStrongDual y').comp A)
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  cont := WeakDual.continuous_of_continuous_eval fun x ↦
    WeakDual.continuous_eval continuous_id (A x)

/-- Definitional characterization of `ContinuousLinearMap.weakDualMap` on elements. -/
theorem weakDualMap_def (A : E →L[𝕜] F) (y' : WeakDual 𝕜 F) :
    A.weakDualMap y' = StrongDual.toWeakDual ((WeakDual.toStrongDual y').comp A) := by
  rfl

@[simp, grind =]
theorem weakDualMap_apply (A : E →L[𝕜] F) (y' : WeakDual 𝕜 F) (x : E) :
    A.weakDualMap y' x = y' (A x) := by
  rfl

@[simp]
theorem toStrongDual_weakDualMap_apply (A : E →L[𝕜] F) (y' : WeakDual 𝕜 F) :
    WeakDual.toStrongDual (A.weakDualMap y') = (WeakDual.toStrongDual y').comp A := by
  rfl

@[simp]
theorem weakDualMap_id :
    (ContinuousLinearMap.id 𝕜 E).weakDualMap = ContinuousLinearMap.id 𝕜 (WeakDual 𝕜 E) := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  rfl

/-- Contravariant functoriality of `ContinuousLinearMap.weakDualMap` under composition. -/
theorem weakDualMap_comp (B : F →L[𝕜] G) (A : E →L[𝕜] F) :
    (B.comp A).weakDualMap = A.weakDualMap.comp B.weakDualMap := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  rfl

@[simp]
theorem weakDualMap_zero : (0 : E →L[𝕜] F).weakDualMap = 0 := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  simp

/-- Additivity of `ContinuousLinearMap.weakDualMap` in the operator argument. -/
theorem weakDualMap_add [ContinuousAdd F] (A B : E →L[𝕜] F) :
    (A + B).weakDualMap = A.weakDualMap + B.weakDualMap := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  simp

/-- Scalar-multiplication compatibility of `ContinuousLinearMap.weakDualMap`. -/
theorem weakDualMap_smul [ContinuousConstSMul 𝕜 F] (c : 𝕜) (A : E →L[𝕜] F) :
    (c • A).weakDualMap = c • A.weakDualMap := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  simp

end Semiring

section Ring

variable {𝕜 E F : Type*}
  [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]

@[simp]
theorem weakDualMap_neg (A : E →L[𝕜] F) : (-A).weakDualMap = -A.weakDualMap := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  simp

/-- Subtraction compatibility of `ContinuousLinearMap.weakDualMap`. -/
theorem weakDualMap_sub (A B : E →L[𝕜] F) :
    (A - B).weakDualMap = A.weakDualMap - B.weakDualMap := by
  ext y'
  apply WeakDual.toStrongDual.injective
  ext x
  simp

end Ring

end ContinuousLinearMap

/-! ### Weak-\* dual of an arbitrary product `ι → ℝ` and coordinate evaluation -/

namespace LocallyConvex

section WeakDualProduct

/-- The canonical linear isomorphism `(ι →₀ ℝ) ≃ₗ[ℝ] WeakDual ℝ (ι → ℝ)` onto the weak-\* dual of
an arbitrary product `ι → ℝ`. -/
noncomputable def finsuppWeakDualEquiv (ι : Type*) :
    (ι →₀ ℝ) ≃ₗ[ℝ] WeakDual ℝ (ι → ℝ) :=
  (finsuppEquivStrongDualPi ι).trans StrongDual.toWeakDual

/-- Definitional decomposition of `LocallyConvex.finsuppWeakDualEquiv`. -/
theorem finsuppWeakDualEquiv_def (ι : Type*) :
    finsuppWeakDualEquiv ι = (finsuppEquivStrongDualPi ι).trans StrongDual.toWeakDual := by
  rfl

@[simp, grind =]
theorem finsuppWeakDualEquiv_apply {ι : Type*} (μ : ι →₀ ℝ) (x : ι → ℝ) :
    finsuppWeakDualEquiv ι μ x = ∑ i ∈ μ.support, μ i * x i := by
  rfl

@[simp]
theorem toStrongDual_finsuppWeakDualEquiv {ι : Type*} (μ : ι →₀ ℝ) :
    WeakDual.toStrongDual (finsuppWeakDualEquiv ι μ) = finsuppEquivStrongDualPi ι μ := by
  rfl

@[simp]
theorem finsuppWeakDualEquiv_symm_toWeakDual {ι : Type*} (ℓ : StrongDual ℝ (ι → ℝ)) :
    (finsuppWeakDualEquiv ι).symm (StrongDual.toWeakDual ℓ) =
      strongDualPiEquivFinsupp ι ℓ := by
  rfl

@[simp]
theorem sum_finsuppWeakDualEquiv_symm_mul {ι : Type*} (y' : WeakDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∑ i ∈ ((finsuppWeakDualEquiv ι).symm y').support,
      ((finsuppWeakDualEquiv ι).symm y') i * x i = y' x := by
  rw [← finsuppWeakDualEquiv_apply]
  exact DFunLike.congr_fun ((finsuppWeakDualEquiv ι).apply_symm_apply y') x

@[simp]
theorem finsuppWeakDualEquiv_symm_apply {ι : Type*} [DecidableEq ι]
    (y' : WeakDual ℝ (ι → ℝ)) (i : ι) :
    (finsuppWeakDualEquiv ι).symm y' i = y' (Pi.single i 1) :=
  strongDualPiEquivFinsupp_apply ι (WeakDual.toStrongDual y') i

@[simp]
theorem finsuppWeakDualEquiv_single {ι : Type*} (i : ι) (c : ℝ) :
    finsuppWeakDualEquiv ι (Finsupp.single i c) =
      c • StrongDual.toWeakDual
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i : StrongDual ℝ (ι → ℝ)) := by
  apply WeakDual.toStrongDual.injective
  ext x
  simp [smul_eq_mul]

end WeakDualProduct

/-! ### Coordinate evaluation of families in `WeakDual ℝ E` -/

section EvalFamily

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The continuous linear evaluation map `E →L[ℝ] (ι → ℝ)` induced by an indexed family
`a : ι → WeakDual ℝ E`, sending `x` to `fun i ↦ a i x`. -/
noncomputable def evalFamilyCLM (a : ι → WeakDual ℝ E) : E →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ WeakDual.toStrongDual (a i)

/-- Definitional formula for `LocallyConvex.evalFamilyCLM`. -/
theorem evalFamilyCLM_def (a : ι → WeakDual ℝ E) :
    evalFamilyCLM a = ContinuousLinearMap.pi fun i ↦ WeakDual.toStrongDual (a i) := by
  rfl

@[simp, grind =]
theorem evalFamilyCLM_apply (a : ι → WeakDual ℝ E) (x : E) (i : ι) :
    evalFamilyCLM a x i = a i x := by
  rfl

/-- Under `finsuppWeakDualEquiv`, the weak-\* transpose of `evalFamilyCLM a` sends any finitely
supported weight `μ : ι →₀ ℝ` to the finite linear combination `∑ i ∈ μ.support, μ i • a i`. -/
@[simp]
theorem weakDualMap_evalFamilyCLM_finsupp (a : ι → WeakDual ℝ E) (μ : ι →₀ ℝ) :
    (evalFamilyCLM a).weakDualMap (finsuppWeakDualEquiv ι μ) =
      ∑ i ∈ μ.support, μ i • a i := by
  apply WeakDual.toStrongDual.injective
  ext x
  simp [Finsupp.sum, map_sum, smul_eq_mul]

/-- Every element in the range of `(evalFamilyCLM a).weakDualMap` expands as a finite linear
combination of the generators `a i` indexed by the support of
`(finsuppWeakDualEquiv ι).symm y'`. -/
theorem weakDualMap_evalFamilyCLM_apply (a : ι → WeakDual ℝ E) (y' : WeakDual ℝ (ι → ℝ)) :
    (evalFamilyCLM a).weakDualMap y' =
      ∑ i ∈ ((finsuppWeakDualEquiv ι).symm y').support,
        ((finsuppWeakDualEquiv ι).symm y') i • a i := by
  conv_lhs => rw [← (finsuppWeakDualEquiv ι).apply_symm_apply y']
  exact weakDualMap_evalFamilyCLM_finsupp a ((finsuppWeakDualEquiv ι).symm y')

end EvalFamily

/-! ### Weak-\* pairing representation, image pullback, and compact product boxes -/

section ProductBoxSupport

/-- Every continuous linear functional `ℓ : E →L[ℝ] ℝ` is represented on `E` by
`StrongDual.toWeakDual ℓ` under `(WeakDual.pairing ℝ E).flip`. -/
theorem weakDualPairing_flip_surjective {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] :
    ∀ ℓ : E →L[ℝ] ℝ,
      ∃ y' : WeakDual ℝ E, ∀ x : E, (WeakDual.pairing ℝ E).flip x y' = ℓ x :=
  fun ℓ ↦ ⟨StrongDual.toWeakDual ℓ, fun _ ↦ rfl⟩

/-- Pullback identity for support functions along a continuous linear map: the support function of
the image `A '' S` at `y'` equals the support function of `S` at `A.weakDualMap y'`. -/
theorem supportFun_weakDualPairing_image {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (A : E →L[ℝ] F) (S : Set E) (y' : WeakDual ℝ F) :
    VariationalAnalysis.supportFun (WeakDual.pairing ℝ F).flip (A '' S) y' =
      VariationalAnalysis.supportFun (WeakDual.pairing ℝ E).flip S
        (A.weakDualMap y') := by
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [LinearMap.flip_apply, WeakDual.pairing_apply_apply] using
      VariationalAnalysis.le_supportFun (WeakDual.pairing ℝ E).flip hx (A.weakDualMap y')
  · refine (VariationalAnalysis.supportFun_le_iff _).mpr fun x hx ↦ ?_
    simpa [LinearMap.flip_apply, WeakDual.pairing_apply_apply] using
      VariationalAnalysis.le_supportFun (WeakDual.pairing ℝ F).flip
        (Set.mem_image_of_mem A hx) y'

/-- The canonical coordinate bilinear pairing `(ι → ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ` between the full
Cartesian product `ι → ℝ` and the finitely supported direct sum `ι →₀ ℝ`. -/
noncomputable def piFinsuppPairing (ι : Type*) : (ι → ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  (topDualPairing ℝ (ι → ℝ)).flip.compl₂ (finsuppToStrongDualPi ι)

/-- Definitional formula for `LocallyConvex.piFinsuppPairing`. -/
theorem piFinsuppPairing_def (ι : Type*) :
    piFinsuppPairing ι = (topDualPairing ℝ (ι → ℝ)).flip.compl₂ (finsuppToStrongDualPi ι) := by
  rfl

@[simp, grind =]
theorem piFinsuppPairing_apply {ι : Type*} (x : ι → ℝ) (μ : ι →₀ ℝ) :
    piFinsuppPairing ι x μ = ∑ i ∈ μ.support, μ i * x i := by
  rfl

/-- Fenchel–Moreau indicator–support biconjugation on the locally convex product space `ι → ℝ`
paired with `ι →₀ ℝ` via `piFinsuppPairing ι`. -/
theorem fenchelConjugate_flip_supportFun_piFinsuppPairing {ι : Type*} {S : Set (ι → ℝ)}
    (hSconv : Convex ℝ S) (hScl : IsClosed S) :
    TauCeti.fenchelConjugate (piFinsuppPairing ι).flip
      (VariationalAnalysis.supportFun (piFinsuppPairing ι) S) =
      VariationalAnalysis.charIndicator S := by
  refine VariationalAnalysis.fenchelConjugate_flip_supportFun_eq_charIndicator
    (fun ℓ ↦ ⟨strongDualPiEquivFinsupp ι ℓ, fun x ↦ ?_⟩) hSconv hScl
  rw [piFinsuppPairing_apply]
  simpa [Finsupp.sum] using strongDualPiEquivFinsupp_sum_mul ι ℓ x

/-- For bounds `α β : ι → ℝ` satisfying `∀ i, α i ≤ β i`, the product box
`Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` is nonempty. -/
theorem nonempty_pi_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : ∀ i, α i ≤ β i) :
    (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)).Nonempty :=
  ⟨α, fun i _ ↦ ⟨le_rfl, hαβ i⟩⟩

/-- Any product of closed real intervals `Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` is convex
in `ι → ℝ`. -/
theorem convex_pi_Icc {ι : Type*} (α β : ι → ℝ) :
    Convex ℝ (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)) :=
  convex_pi fun i _ ↦ convex_Icc (α i) (β i)

/-- By Tychonoff's theorem, any product of closed bounded intervals
`Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_pi_Icc {ι : Type*} (α β : ι → ℝ) :
    IsCompact (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every product box `Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` is closed in `ι → ℝ`. -/
theorem isClosed_pi_Icc {ι : Type*} (α β : ι → ℝ) :
    IsClosed (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)) :=
  (isCompact_pi_Icc α β).isClosed

/-- Positive- and negative-part decomposition for interval maximization:
`max c 0 * β - max (-c) 0 * α = c * α + (β - α) * max c 0`. -/
theorem posPart_mul_sub_negPart_mul (c α β : ℝ) :
    max c 0 * β - max (-c) 0 * α = c * α + (β - α) * max c 0 := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]
    ring
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]
    ring

private lemma mul_le_posPart_mul_sub_negPart_mul {c a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    c * t ≤ max c 0 * b - max (-c) 0 * a := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left htb hc
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), zero_mul, zero_sub, neg_mul, neg_neg]
    exact mul_le_mul_of_nonpos_left hat hc

/-- Exact extended-real supremum of a finitely supported linear form
`x ↦ ∑ i ∈ μ.support, μ i * x i` over a nonempty Tychonoff product box
`Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)`. -/
theorem iSup_finsupp_sum_mem_pi_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ : ι →₀ ℝ) :
    (⨆ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (α i) (β i)),
      ((∑ i ∈ μ.support, μ i * x i : ℝ) : EReal)) =
      ((∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := hx i (Set.mem_univ i)
    exact mul_le_posPart_mul_sub_negPart_mul hxi.1 hxi.2
  · let xStar : ι → ℝ := fun i ↦ if 0 ≤ μ i then β i else α i
    have hxStar : xStar ∈ Set.pi Set.univ (fun i ↦ Set.Icc (α i) (β i)) := by
      intro i _
      dsimp only [xStar]
      split_ifs with h
      · exact ⟨hαβ i, le_rfl⟩
      · exact ⟨le_rfl, hαβ i⟩
    have hval : ∑ i ∈ μ.support, μ i * xStar i =
        ∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [xStar]
      split_ifs with h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
      · have hle : μ i ≤ 0 := le_of_not_ge h
        rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        ring
    rw [← hval]
    exact le_biSup (fun x ↦ ((∑ i ∈ μ.support, μ i * x i : ℝ) : EReal)) hxStar

/-- Equivalent lower-endpoint plus width form of `LocallyConvex.iSup_finsupp_sum_mem_pi_Icc`. -/
theorem iSup_finsupp_sum_mem_pi_Icc_eq_add {ι : Type*} {α β : ι → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ : ι →₀ ℝ) :
    (⨆ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (α i) (β i)),
      ((∑ i ∈ μ.support, μ i * x i : ℝ) : EReal)) =
      ((∑ i ∈ μ.support, (μ i * α i + (β i - α i) * max (μ i) 0) : ℝ) : EReal) := by
  rw [iSup_finsupp_sum_mem_pi_Icc hαβ μ]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ posPart_mul_sub_negPart_mul (μ i) (α i) (β i)

/-- Support function of a nonempty product order interval `Set.Icc α β` in `ι → ℝ` with respect to
`piFinsuppPairing ι`. -/
@[simp]
theorem supportFun_piFinsuppPairing_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : α ≤ β)
    (μ : ι →₀ ℝ) :
    VariationalAnalysis.supportFun (piFinsuppPairing ι) (Set.Icc α β) μ =
      ((∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) : ℝ) : EReal) := by
  rw [← Set.pi_univ_Icc, VariationalAnalysis.supportFun_apply]
  simp only [piFinsuppPairing_apply]
  exact iSup_finsupp_sum_mem_pi_Icc hαβ μ

/-- Support function of a nonempty product box `Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` with
respect to `piFinsuppPairing ι`. -/
theorem supportFun_piFinsuppPairing_pi_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ : ι →₀ ℝ) :
    VariationalAnalysis.supportFun (piFinsuppPairing ι)
      (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)) μ =
      ((∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) : ℝ) : EReal) := by
  rw [Set.pi_univ_Icc]
  exact supportFun_piFinsuppPairing_Icc hαβ μ

/-- Support function of a nonempty product order interval `Set.Icc α β` in `ι → ℝ` with respect to
`(WeakDual.pairing ℝ (ι → ℝ)).flip` evaluated at `finsuppWeakDualEquiv ι μ`. -/
@[simp]
theorem supportFun_weakDualPairing_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : α ≤ β)
    (μ : ι →₀ ℝ) :
    VariationalAnalysis.supportFun (WeakDual.pairing ℝ (ι → ℝ)).flip
      (Set.Icc α β) (finsuppWeakDualEquiv ι μ) =
      ((∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) : ℝ) : EReal) := by
  rw [← Set.pi_univ_Icc, VariationalAnalysis.supportFun_apply]
  simp only [LinearMap.flip_apply, WeakDual.pairing_apply_apply, finsuppWeakDualEquiv_apply]
  exact iSup_finsupp_sum_mem_pi_Icc hαβ μ

/-- Support function of a nonempty product box `Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)` with
respect to `(WeakDual.pairing ℝ (ι → ℝ)).flip` evaluated at
`finsuppWeakDualEquiv ι μ`. -/
theorem supportFun_weakDualPairing_pi_Icc {ι : Type*} {α β : ι → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (μ : ι →₀ ℝ) :
    VariationalAnalysis.supportFun (WeakDual.pairing ℝ (ι → ℝ)).flip
      (Set.pi Set.univ fun i ↦ Set.Icc (α i) (β i)) (finsuppWeakDualEquiv ι μ) =
      ((∑ i ∈ μ.support, (max (μ i) 0 * β i - max (-μ i) 0 * α i) : ℝ) : EReal) := by
  rw [Set.pi_univ_Icc]
  exact supportFun_weakDualPairing_Icc hαβ μ

/-- Concrete example on the infinite-dimensional product space `ℕ → ℝ`: the Tychonoff box
`∏_{n ∈ ℕ} [-1, 2]` is compact, convex, and nonempty, and the mixed-sign functional
`3 e₀* - 2 e₁*` is nonzero and attains support value `3 · 2 + (-2) · (-1) = 8`. -/
theorem exists_nontrivial_product_box_supportFun :
    ∃ (α β : ℕ → ℝ) (μ : ℕ →₀ ℝ),
      Nontrivial (ℕ → ℝ) ∧
      (∀ n, α n ≤ β n) ∧
      IsCompact (Set.pi Set.univ fun n ↦ Set.Icc (α n) (β n)) ∧
      Convex ℝ (Set.pi Set.univ fun n ↦ Set.Icc (α n) (β n)) ∧
      finsuppWeakDualEquiv ℕ μ ≠ 0 ∧
      VariationalAnalysis.supportFun (WeakDual.pairing ℝ (ℕ → ℝ)).flip
        (Set.pi Set.univ fun n ↦ Set.Icc (α n) (β n)) (finsuppWeakDualEquiv ℕ μ) =
        ((8 : ℝ) : EReal) := by
  refine ⟨fun _ ↦ -1, fun _ ↦ 2, Finsupp.single 0 3 + Finsupp.single 1 (-2),
    inferInstance, fun _ ↦ by norm_num, isCompact_pi_Icc _ _, convex_pi_Icc _ _, ?_, ?_⟩
  · intro hzero
    have h0 := congrArg (fun f ↦ WeakDual.toStrongDual f (Pi.single 0 1)) hzero
    simp at h0
  · rw [supportFun_weakDualPairing_pi_Icc (fun _ ↦ by norm_num)]
    have hsupp : (Finsupp.single 0 (3 : ℝ) + Finsupp.single 1 (-2 : ℝ)).support = {0, 1} := by
      ext n
      simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply, Finset.mem_insert,
        Finset.mem_singleton]
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · rcases eq_or_ne n 1 with rfl | hn1
        · norm_num
        · simp [hn0, hn1]
    rw [hsupp, Finset.sum_pair (by decide)]
    norm_num

end ProductBoxSupport

end LocallyConvex
