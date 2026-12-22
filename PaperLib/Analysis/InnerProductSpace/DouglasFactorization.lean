module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Douglas's Factorization and Range-Inclusion Theorems

This module develops Douglas's (1966) operator majorization, bounded factorization, and algebraic
range-inclusion theorems on complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`).

For bounded operators `A : E →L[𝕜] F` and `B : E →L[𝕜] G` sharing a Hilbert domain `E` and any
nonnegative real constant `c ≥ 0`, pointwise norm majorization `∀ x, ‖A x‖ ≤ c * ‖B x‖` is
equivalent to squared norm majorization, to Loewner Gram majorization
`A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B)`, and to the existence of a bounded left
factor `C : G →L[𝕜] F` satisfying `C ∘L B = A` and `‖C‖ ≤ c`. Moreover, there is a unique bounded
left factor `C` vanishing on `(B.range)ᗮ = B.adjoint.ker`.

Dualizing to bounded operators `A : E →L[𝕜] G` and `B : F →L[𝕜] G` sharing a Hilbert codomain `G`,
we construct the canonical reduced right Douglas factor
`ContinuousLinearMap.rightFactorThru A B : E →L[𝕜] F` via orthogonal projection onto `(B.ker)ᗮ`
and the Closed Graph Theorem when `A.range ≤ B.range` (defaulting to `0` otherwise). We establish
both the fixed-constant adjoint/Loewner/right-factorization equivalence and the five-way
equivalence between algebraic range inclusion `A.range ≤ B.range`, adjoint norm majorization,
Loewner majorization `A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint)`, and bounded right
factorization `B ∘L D = A`, without any closed-range assumption. We exhibit an explicit diagonal
multiplier `ContinuousLinearMap.invSuccDiagLp` on `lp (fun _ : ℕ ↦ 𝕜) 2` whose range is dense and
not closed while satisfying range inclusion and Loewner majorization for its square, alongside a
negative witness on `EuclideanSpace 𝕜 (Fin 2)`. Finally, we prove the support, kernel, uniqueness,
Pythagorean norm decomposition, and operator-norm minimality properties of `rightFactorThru A B`.

## Main declarations

* `ContinuousLinearMap.douglas_domain_tfae`,
  `ContinuousLinearMap.forall_norm_le_iff_adjoint_comp_self_le`,
  `ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq`,
  `ContinuousLinearMap.existsUnique_comp_eq_and_orthogonal_range_le_ker`: Douglas's domain
  factorization equivalence and canonical left-factor uniqueness.
* `ContinuousLinearMap.rightFactorThru`: canonical reduced right Douglas factor through `(B.ker)ᗮ`
  constructed via the Closed Graph Theorem.
* `ContinuousLinearMap.douglas_range_le_tfae`, `ContinuousLinearMap.douglas_range_tfae`,
  `ContinuousLinearMap.range_le_iff_exists_comp_eq`,
  `ContinuousLinearMap.range_le_iff_exists_adjoint_norm_le`: Douglas's fixed-constant and five-way
  range-inclusion and right-factorization equivalences.
* `ContinuousLinearMap.invSuccDiagLp`, `ContinuousLinearMap.dense_range_invSuccDiagLp`,
  `ContinuousLinearMap.not_isClosed_range_invSuccDiagLp`,
  `ContinuousLinearMap.range_invSuccDiagLp_comp_self_le`,
  `ContinuousLinearMap.invSuccDiagLp_comp_self_comp_adjoint_le`,
  `ContinuousLinearMap.exists_not_range_le_euclideanSpace_fin_two`: non-closed-range diagonal
  witness on `ℓ²(ℕ, 𝕜)` and non-inclusion witness on `EuclideanSpace 𝕜 (Fin 2)`.
* `ContinuousLinearMap.comp_rightFactorThru`,
  `ContinuousLinearMap.range_rightFactorThru_le_orthogonal_ker`,
  `ContinuousLinearMap.range_rightFactorThru_le_topologicalClosure_range_adjoint`,
  `ContinuousLinearMap.ker_rightFactorThru`,
  `ContinuousLinearMap.starProjection_orthogonal_ker_comp_eq_rightFactorThru`,
  `ContinuousLinearMap.eq_rightFactorThru_iff`,
  `ContinuousLinearMap.existsUnique_comp_eq_and_range_le_orthogonal_ker`,
  `ContinuousLinearMap.norm_apply_sq_eq_rightFactorThru_add`,
  `ContinuousLinearMap.norm_rightFactorThru_apply_le`,
  `ContinuousLinearMap.opNorm_rightFactorThru_le`,
  `ContinuousLinearMap.opNorm_rightFactorThru_eq_sInf`: support, uniqueness, and minimum-norm
  properties of the reduced right Douglas factor.

## References

* Seppo Hassi, Henk de Snoo, *Lebesgue type decompositions and Radon-Nikodym derivatives for
  pairs of bounded linear operators*, arXiv:2103.15699 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal lp

namespace ContinuousLinearMap

/-! ### Domain factorization equivalence and canonical left-factor uniqueness -/

section DomainUniqueness

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Under `∀ x, ‖A x‖ ≤ c * ‖B x‖` with `0 ≤ c`, there exists a unique bounded operator
`C : G →L[𝕜] F` satisfying `C ∘L B = A` and `(LinearMap.range B)ᗮ ≤ C.ker` (equivalently
`B.adjoint.ker ≤ C.ker` when `E` is complete), and this canonical factor has operator norm at most
`c`. -/
theorem existsUnique_comp_eq_and_orthogonal_range_le_ker
    {A : E →L[𝕜] F} {B : E →L[𝕜] G} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : E, ‖A x‖ ≤ c * ‖B x‖) :
    (∃! C : G →L[𝕜] F, C ∘L B = A ∧ (LinearMap.range (B : E →ₗ[𝕜] G))ᗮ ≤ C.ker) ∧
      ∀ C : G →L[𝕜] F, C ∘L B = A → (LinearMap.range (B : E →ₗ[𝕜] G))ᗮ ≤ C.ker → ‖C‖ ≤ c := by
  have hcomp : A.factorThru B ∘L B = A := A.factorThru_comp ⟨c, h⟩
  have hker : (LinearMap.range (B : E →ₗ[𝕜] G))ᗮ ≤ (A.factorThru B).ker :=
    fun y hy ↦ A.factorThru_apply_of_mem_orthogonal hy
  have hnorm : ‖A.factorThru B‖ ≤ c := A.norm_factorThru_le hc h
  have huniq : ∀ C : G →L[𝕜] F,
      C ∘L B = A → (LinearMap.range (B : E →ₗ[𝕜] G))ᗮ ≤ C.ker → C = A.factorThru B :=
    fun C hCB hCker ↦ eq_factorThru hCB fun y hy ↦ hCker hy
  exact ⟨⟨A.factorThru B, ⟨hcomp, hker⟩, fun C ⟨hCB, hCker⟩ ↦ huniq C hCB hCker⟩,
    fun C hCB hCker ↦ (huniq C hCB hCker).symm ▸ hnorm⟩

end DomainUniqueness

section DomainFactorization

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Pointwise squared-norm majorization `∀ x, ‖A x‖ ^ 2 ≤ c ^ 2 * ‖B x‖ ^ 2` is equivalent to
Loewner Gram majorization `A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B)`. -/
theorem forall_norm_sq_le_iff_adjoint_comp_self_le
    (A : E →L[𝕜] F) (B : E →L[𝕜] G) (c : ℝ) :
    (∀ x : E, ‖A x‖ ^ 2 ≤ c ^ 2 * ‖B x‖ ^ 2) ↔
      A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B) := by
  have hsa : IsSelfAdjoint (((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B) - A.adjoint ∘L A) := by
    have hc : (((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B)).IsPositive :=
      (isPositive_adjoint_comp_self B).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sq_nonneg c))
    exact hc.isSelfAdjoint.sub (isPositive_adjoint_comp_self A).isSelfAdjoint
  rw [le_def, isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  simp only [reApplyInnerSelf, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, map_sub,
    ← apply_norm_sq_eq_inner_adjoint_left, sub_nonneg]

/-- **Douglas's Domain Factorization Equivalence.** For bounded operators `A : E →L[𝕜] F` and
`B : E →L[𝕜] G` between complete Hilbert spaces and `c ≥ 0`, the following are equivalent:
1. `‖A x‖ ≤ c * ‖B x‖` for every `x : E`;
2. `‖A x‖ ^ 2 ≤ c ^ 2 * ‖B x‖ ^ 2` for every `x : E`;
3. `A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B)` in the Loewner order on `E →L[𝕜] E`;
4. there exists `C : G →L[𝕜] F` such that `C ∘L B = A` and `‖C‖ ≤ c`. -/
theorem douglas_domain_tfae (A : E →L[𝕜] F) (B : E →L[𝕜] G) {c : ℝ} (hc : 0 ≤ c) :
    [∀ x : E, ‖A x‖ ≤ c * ‖B x‖,
      ∀ x : E, ‖A x‖ ^ 2 ≤ c ^ 2 * ‖B x‖ ^ 2,
      A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B),
      ∃ C : G →L[𝕜] F, C ∘L B = A ∧ ‖C‖ ≤ c].TFAE := by
  tfae_have 1 ↔ 2 := forall_congr' fun x ↦ by
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))]
  tfae_have 2 ↔ 3 := forall_norm_sq_le_iff_adjoint_comp_self_le A B c
  tfae_have 1 → 4 := fun h ↦
    ⟨A.factorThru B, A.factorThru_comp ⟨c, h⟩, A.norm_factorThru_le hc h⟩
  tfae_have 4 → 1 := by
    rintro ⟨C, rfl, hC⟩ x
    exact (C.le_opNorm (B x)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  tfae_finish

/-- For `c ≥ 0`, pointwise norm majorization `∀ x, ‖A x‖ ≤ c * ‖B x‖` is equivalent to Loewner
majorization `A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B)`. -/
theorem forall_norm_le_iff_adjoint_comp_self_le
    (A : E →L[𝕜] F) (B : E →L[𝕜] G) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x : E, ‖A x‖ ≤ c * ‖B x‖) ↔
      A.adjoint ∘L A ≤ ((c ^ 2 : ℝ) : 𝕜) • (B.adjoint ∘L B) :=
  (douglas_domain_tfae A B hc).out 1 3

/-- For `c ≥ 0`, pointwise norm majorization `∀ x, ‖A x‖ ≤ c * ‖B x‖` is equivalent to the
existence of a bounded left factor `C : G →L[𝕜] F` with `C ∘L B = A` and `‖C‖ ≤ c`. -/
theorem forall_norm_le_iff_exists_comp_eq
    (A : E →L[𝕜] F) (B : E →L[𝕜] G) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x : E, ‖A x‖ ≤ c * ‖B x‖) ↔ ∃ C : G →L[𝕜] F, C ∘L B = A ∧ ‖C‖ ≤ c :=
  (douglas_domain_tfae A B hc).out 1 4

end DomainFactorization

/-! ### Reduced right Douglas factor via `(B.ker)ᗮ` and the Closed Graph Theorem -/

section RightFactorConstruction

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Under `A.range ≤ B.range`, the algebraic linear map `E →ₗ[𝕜] ↥(B.kerᗮ)` sending `x` to the
orthogonal projection onto `B.kerᗮ` of any preimage `z` with `B z = A x`. -/
private def rightFactorThruLinear (A : E →L[𝕜] G) (B : F →L[𝕜] G)
    (h : A.range ≤ B.range) : E →ₗ[𝕜] ↥(B.kerᗮ) where
  toFun x := (B.kerᗮ).orthogonalProjectionOnto (Classical.choose (h ⟨x, rfl⟩))
  map_add' x₁ x₂ := by
    let z₁ := Classical.choose (h ⟨x₁, rfl⟩)
    let z₂ := Classical.choose (h ⟨x₂, rfl⟩)
    let z₁₂ := Classical.choose (h ⟨x₁ + x₂, rfl⟩)
    have hz₁ : B z₁ = A x₁ := Classical.choose_spec (h ⟨x₁, rfl⟩)
    have hz₂ : B z₂ = A x₂ := Classical.choose_spec (h ⟨x₂, rfl⟩)
    have hz₁₂ : B z₁₂ = A (x₁ + x₂) := Classical.choose_spec (h ⟨x₁ + x₂, rfl⟩)
    have hdiff : z₁₂ - (z₁ + z₂) ∈ B.ker := by
      change B (z₁₂ - (z₁ + z₂)) = 0
      rw [map_sub, map_add, hz₁₂, map_add, hz₁, hz₂, sub_self]
    have hproj : (B.kerᗮ).orthogonalProjectionOnto (z₁₂ - (z₁ + z₂)) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (B.ker.le_orthogonal_orthogonal hdiff)
    rwa [map_sub, sub_eq_zero, map_add] at hproj
  map_smul' r x := by
    let z := Classical.choose (h ⟨x, rfl⟩)
    let zr := Classical.choose (h ⟨r • x, rfl⟩)
    have hz : B z = A x := Classical.choose_spec (h ⟨x, rfl⟩)
    have hzr : B zr = A (r • x) := Classical.choose_spec (h ⟨r • x, rfl⟩)
    have hdiff : zr - r • z ∈ B.ker := by
      change B (zr - r • z) = 0
      rw [map_sub, map_smul, hzr, map_smul, hz, sub_self]
    have hproj : (B.kerᗮ).orthogonalProjectionOnto (zr - r • z) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (B.ker.le_orthogonal_orthogonal hdiff)
    rwa [map_sub, sub_eq_zero, map_smul] at hproj

private theorem apply_rightFactorThruLinear (A : E →L[𝕜] G) (B : F →L[𝕜] G)
    (h : A.range ≤ B.range) (x : E) :
    B (rightFactorThruLinear A B h x : F) = A x := by
  let z := Classical.choose (h ⟨x, rfl⟩)
  have hz : B z = A x := Classical.choose_spec (h ⟨x, rfl⟩)
  have : CompleteSpace ↥B.ker := B.isClosed_ker.completeSpace_coe
  have hmem : z - (B.kerᗮ).starProjection z ∈ B.ker := by
    have h1 : z - (B.kerᗮ).starProjection z ∈ (B.kerᗮ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal z
    rwa [B.ker.orthogonal_orthogonal] at h1
  have hB0 : B (z - (B.kerᗮ).starProjection z) = 0 := hmem
  rw [map_sub, sub_eq_zero] at hB0
  change B ((B.kerᗮ).orthogonalProjectionOnto z : F) = A x
  rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hB0, hz]

private theorem isClosed_graph_rightFactorThruLinear (A : E →L[𝕜] G) (B : F →L[𝕜] G)
    (h : A.range ≤ B.range) :
    IsClosed ((rightFactorThruLinear A B h).graph : Set (E × ↥(B.kerᗮ))) := by
  have heq : ((rightFactorThruLinear A B h).graph : Set (E × ↥(B.kerᗮ))) =
      {p : E × ↥(B.kerᗮ) | B (p.2 : F) = A p.1} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact apply_rightFactorThruLinear A B h x
    · intro hBy
      ext
      have hdiff : (y : F) - (rightFactorThruLinear A B h x : F) ∈ B.ker ⊓ B.kerᗮ := by
        refine ⟨?_, Submodule.sub_mem _ y.property (rightFactorThruLinear A B h x).property⟩
        change B ((y : F) - (rightFactorThruLinear A B h x : F)) = 0
        rw [map_sub, hBy, apply_rightFactorThruLinear, sub_self]
      rw [B.ker.orthogonal_disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
      exact hdiff
  rw [heq]
  exact isClosed_eq (B.continuous.comp (continuous_subtypeVal.comp continuous_snd))
    (A.continuous.comp continuous_fst)

variable [CompleteSpace E]

/-- The **reduced right Douglas factor** `A.rightFactorThru B : E →L[𝕜] F` of `A : E →L[𝕜] G`
through `B : F →L[𝕜] G`. When `A.range ≤ B.range`, it sends each `x : E` to the unique vector
`y ∈ B.kerᗮ` satisfying `B y = A x`, shown to be continuous by the Closed Graph Theorem; when
`¬ A.range ≤ B.range`, it is `0`. -/
def rightFactorThru (A : E →L[𝕜] G) (B : F →L[𝕜] G) : E →L[𝕜] F := by
  classical
  exact if h : A.range ≤ B.range then
    (B.kerᗮ).subtypeL ∘L ofIsClosedGraph (isClosed_graph_rightFactorThruLinear A B h)
  else 0

/-- Defining characterization of `rightFactorThru`: if `A.range ≤ B.range`, then
`(A.rightFactorThru B x)` lies in `B.kerᗮ` and satisfies `B (A.rightFactorThru B x) = A x`;
otherwise `A.rightFactorThru B = 0`. -/
theorem rightFactorThru_def (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    (A.range ≤ B.range →
        (∀ x : E, A.rightFactorThru B x ∈ B.kerᗮ) ∧ B ∘L A.rightFactorThru B = A) ∧
      (¬ A.range ≤ B.range → A.rightFactorThru B = 0) := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [rightFactorThru, dite_eq_left_of_eq_true (eq_true h)]
    exact (rightFactorThruLinear A B h x).property
  · ext x
    rw [comp_apply, rightFactorThru, dite_eq_left_of_eq_true (eq_true h)]
    exact apply_rightFactorThruLinear A B h x
  · rw [rightFactorThru, dite_eq_right_of_eq_false (eq_false h)]

/-- When `¬ A.range ≤ B.range`, the reduced right Douglas factor defaults to `0`. -/
theorem rightFactorThru_of_not_range_le {A : E →L[𝕜] G} {B : F →L[𝕜] G}
    (h : ¬ A.range ≤ B.range) : A.rightFactorThru B = 0 :=
  (rightFactorThru_def A B).2 h

/-- When `A.range ≤ B.range`, `B` composed with `A.rightFactorThru B` recovers `A`. -/
theorem comp_rightFactorThru {A : E →L[𝕜] G} {B : F →L[𝕜] G}
    (h : A.range ≤ B.range) : B ∘L A.rightFactorThru B = A :=
  ((rightFactorThru_def A B).1 h).2

/-- Pointwise factorization `B (A.rightFactorThru B x) = A x` under `A.range ≤ B.range`. -/
@[simp, grind =]
theorem apply_rightFactorThru {A : E →L[𝕜] G} {B : F →L[𝕜] G}
    (h : A.range ≤ B.range) (x : E) : B (A.rightFactorThru B x) = A x :=
  DFunLike.congr_fun (comp_rightFactorThru h) x

/-- Every value of `A.rightFactorThru B` lies in `B.kerᗮ`. -/
@[simp]
theorem rightFactorThru_apply_mem_orthogonal_ker (A : E →L[𝕜] G) (B : F →L[𝕜] G) (x : E) :
    A.rightFactorThru B x ∈ B.kerᗮ := by
  by_cases h : A.range ≤ B.range
  · exact ((rightFactorThru_def A B).1 h).1 x
  · rw [rightFactorThru_of_not_range_le h, zero_apply]
    exact Submodule.zero_mem _

/-- The range of `A.rightFactorThru B` is always contained in `B.kerᗮ`. -/
theorem range_rightFactorThru_le_orthogonal_ker (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    (A.rightFactorThru B).range ≤ B.kerᗮ := by
  rintro _ ⟨x, rfl⟩
  exact rightFactorThru_apply_mem_orthogonal_ker A B x

/-- Under `A.range ≤ B.range`, the kernel of `A.rightFactorThru B` equals `A.ker`. -/
theorem ker_rightFactorThru {A : E →L[𝕜] G} {B : F →L[𝕜] G}
    (h : A.range ≤ B.range) : (A.rightFactorThru B).ker = A.ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← apply_rightFactorThru h x, hx, map_zero]
  · have hker : A.rightFactorThru B x ∈ B.ker ⊓ B.kerᗮ := by
      refine ⟨?_, rightFactorThru_apply_mem_orthogonal_ker A B x⟩
      change B (A.rightFactorThru B x) = 0
      rw [apply_rightFactorThru h x, hx]
    rwa [B.ker.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hker

/-- For any right factor `D : E →L[𝕜] F` satisfying `B ∘L D = A`, projecting `D` onto `B.kerᗮ`
yields `A.rightFactorThru B`. -/
theorem starProjection_orthogonal_ker_comp_eq_rightFactorThru
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} {D : E →L[𝕜] F} (hD : B ∘L D = A) :
    (B.kerᗮ).starProjection ∘L D = A.rightFactorThru B := by
  have hle : A.range ≤ B.range := by
    rw [← hD]
    rintro _ ⟨x, rfl⟩
    exact ⟨D x, rfl⟩
  have : CompleteSpace ↥B.ker := B.isClosed_ker.completeSpace_coe
  ext x
  rw [comp_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (rightFactorThru_apply_mem_orthogonal_ker A B x) ?_
  rw [B.ker.orthogonal_orthogonal]
  change B (D x - A.rightFactorThru B x) = 0
  rw [map_sub, ← comp_apply, hD, apply_rightFactorThru hle x, sub_self]

/-- Evaluating `B.rightFactorThru B` yields the orthogonal projection onto `B.kerᗮ`. -/
@[simp, grind =]
theorem rightFactorThru_self (B : F →L[𝕜] G) :
    B.rightFactorThru B = (B.kerᗮ).starProjection := by
  simpa only [comp_id] using
    (starProjection_orthogonal_ker_comp_eq_rightFactorThru (B := B) (D := .id 𝕜 F) (comp_id B)).symm

/-- When `A.range ≤ B.range`, an operator `D : E →L[𝕜] F` equals `A.rightFactorThru B` if and only
if `B ∘L D = A` and `D.range ≤ B.kerᗮ`. -/
theorem eq_rightFactorThru_iff {A : E →L[𝕜] G} {B : F →L[𝕜] G} {D : E →L[𝕜] F}
    (h : A.range ≤ B.range) :
    D = A.rightFactorThru B ↔ B ∘L D = A ∧ D.range ≤ B.kerᗮ := by
  refine ⟨?_, fun ⟨hBD, hDrange⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨comp_rightFactorThru h, range_rightFactorThru_le_orthogonal_ker A B⟩
  · rw [← starProjection_orthogonal_ker_comp_eq_rightFactorThru hBD]
    ext x
    exact (Submodule.starProjection_eq_self_iff.mpr (hDrange ⟨x, rfl⟩)).symm

/-- Under `A.range ≤ B.range`, `A.rightFactorThru B` is the unique bounded operator `D : E →L[𝕜] F`
satisfying `B ∘L D = A` and `D.range ≤ B.kerᗮ`. -/
theorem existsUnique_comp_eq_and_range_le_orthogonal_ker
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} (h : A.range ≤ B.range) :
    ∃! D : E →L[𝕜] F, B ∘L D = A ∧ D.range ≤ B.kerᗮ :=
  ⟨A.rightFactorThru B,
    ⟨comp_rightFactorThru h, range_rightFactorThru_le_orthogonal_ker A B⟩,
    fun _ hD ↦ (eq_rightFactorThru_iff h).mpr hD⟩

/-- The reduced right factor of `0` through any `B` is `0`. -/
@[simp, grind =]
theorem rightFactorThru_zero_left (B : F →L[𝕜] G) :
    (0 : E →L[𝕜] G).rightFactorThru B = 0 := by
  have h0 : (0 : E →L[𝕜] G).range ≤ B.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨0, by simp⟩
  exact ((eq_rightFactorThru_iff h0).mpr ⟨comp_zero B, by simp⟩).symm

/-- The reduced right factor through `0` is always `0`. -/
@[simp, grind =]
theorem rightFactorThru_zero_right (A : E →L[𝕜] G) :
    A.rightFactorThru (0 : F →L[𝕜] G) = 0 := by
  by_cases h : A.range ≤ (0 : F →L[𝕜] G).range
  · symm
    refine (eq_rightFactorThru_iff h).mpr ⟨?_, by simp⟩
    ext x
    have hx : A x ∈ (0 : F →L[𝕜] G).range := h ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    simpa using hy
  · exact rightFactorThru_of_not_range_le h

/-- **Pythagorean pointwise norm identity.** For every right factor `D : E →L[𝕜] F` satisfying
`B ∘L D = A` and every `x : E`,
`‖D x‖ ^ 2 = ‖A.rightFactorThru B x‖ ^ 2 + ‖(D - A.rightFactorThru B) x‖ ^ 2`. -/
theorem norm_apply_sq_eq_rightFactorThru_add
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} {D : E →L[𝕜] F} (hD : B ∘L D = A) (x : E) :
    ‖D x‖ ^ 2 = ‖A.rightFactorThru B x‖ ^ 2 + ‖(D - A.rightFactorThru B) x‖ ^ 2 := by
  have hle : A.range ≤ B.range := by
    rw [← hD]
    rintro _ ⟨z, rfl⟩
    exact ⟨D z, rfl⟩
  have hker : (D - A.rightFactorThru B) x ∈ B.ker := by
    change B (D x - A.rightFactorThru B x) = 0
    rw [map_sub, ← comp_apply, hD, apply_rightFactorThru hle x, sub_self]
  have horth : ⟪A.rightFactorThru B x, (D - A.rightFactorThru B) x⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' B.ker _).mp
      (rightFactorThru_apply_mem_orthogonal_ker A B x) _ hker
  have hsum : D x = A.rightFactorThru B x + (D - A.rightFactorThru B) x := by
    rw [sub_apply, add_sub_cancel]
  conv_lhs => rw [hsum]
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]

/-- **Pointwise minimum-norm property.** Every right factor `D` with `B ∘L D = A` dominates
`A.rightFactorThru B` pointwise in norm: `‖A.rightFactorThru B x‖ ≤ ‖D x‖`. -/
theorem norm_rightFactorThru_apply_le
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} {D : E →L[𝕜] F} (hD : B ∘L D = A) (x : E) :
    ‖A.rightFactorThru B x‖ ≤ ‖D x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_apply_sq_eq_rightFactorThru_add hD x]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Operator minimum-norm property.** Every right factor `D` with `B ∘L D = A` has operator norm
at least `‖A.rightFactorThru B‖`. -/
theorem opNorm_rightFactorThru_le
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} {D : E →L[𝕜] F} (hD : B ∘L D = A) :
    ‖A.rightFactorThru B‖ ≤ ‖D‖ :=
  opNorm_le_bound _ (norm_nonneg D) fun x ↦
    (norm_rightFactorThru_apply_le hD x).trans (D.le_opNorm x)

/-- Under `A.range ≤ B.range`, `‖A.rightFactorThru B‖` equals the infimum of `‖D‖` over all bounded
right factors `D : E →L[𝕜] F` satisfying `B ∘L D = A`. -/
theorem opNorm_rightFactorThru_eq_sInf
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} (h : A.range ≤ B.range) :
    ‖A.rightFactorThru B‖ = sInf (norm '' {D : E →L[𝕜] F | B ∘L D = A}) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖A.rightFactorThru B‖, A.rightFactorThru B, comp_rightFactorThru h, rfl⟩ ?_
    rintro _ ⟨D, hD, rfl⟩
    exact opNorm_rightFactorThru_le hD
  · exact csInf_le ⟨0, by rintro _ ⟨D, -, rfl⟩; exact norm_nonneg D⟩
      ⟨A.rightFactorThru B, comp_rightFactorThru h, rfl⟩

end RightFactorConstruction

/-! ### Douglas's range-inclusion and right-factorization equivalences -/

section RangeFactorization

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- The range of `A.rightFactorThru B` is contained in the closure of `B.adjoint.range`. -/
theorem range_rightFactorThru_le_topologicalClosure_range_adjoint
    (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    (A.rightFactorThru B).range ≤ B.adjoint.range.topologicalClosure :=
  B.orthogonal_ker ▸ range_rightFactorThru_le_orthogonal_ker A B

/-- **Douglas's Fixed-Constant Right-Factorization Equivalence.** For bounded operators
`A : E →L[𝕜] G` and `B : F →L[𝕜] G` between complete Hilbert spaces and `c ≥ 0`, the following are
equivalent:
1. `‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖` for every `z : G`;
2. `A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint)` in the Loewner order on `G →L[𝕜] G`;
3. there exists `D : E →L[𝕜] F` such that `B ∘L D = A` and `‖D‖ ≤ c`. -/
theorem douglas_range_le_tfae (A : E →L[𝕜] G) (B : F →L[𝕜] G) {c : ℝ} (hc : 0 ≤ c) :
    [∀ z : G, ‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖,
      A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint),
      ∃ D : E →L[𝕜] F, B ∘L D = A ∧ ‖D‖ ≤ c].TFAE := by
  have h12 : (∀ z : G, ‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖) ↔
      A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint) := by
    simpa only [adjoint_adjoint] using
      forall_norm_le_iff_adjoint_comp_self_le A.adjoint B.adjoint hc
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := by
    refine (forall_norm_le_iff_exists_comp_eq A.adjoint B.adjoint hc).trans ⟨?_, ?_⟩
    · rintro ⟨C, hC, hCnorm⟩
      refine ⟨C.adjoint, ?_, by rwa [LinearIsometryEquiv.norm_map]⟩
      simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint hC
    · rintro ⟨D, hD, hDnorm⟩
      refine ⟨D.adjoint, ?_, by rwa [LinearIsometryEquiv.norm_map]⟩
      simpa only [adjoint_comp] using congrArg adjoint hD
  tfae_finish

/-- **Douglas's Five-Way Range-Inclusion Theorem.** For bounded operators `A : E →L[𝕜] G` and
`B : F →L[𝕜] G` between complete Hilbert spaces, the following five conditions are equivalent:
1. `A.range ≤ B.range`;
2. `∃ c ≥ 0, ∀ z : G, ‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖`;
3. `∃ c ≥ 0, ∀ z : G, ‖A.adjoint z‖ ^ 2 ≤ c ^ 2 * ‖B.adjoint z‖ ^ 2`;
4. `∃ c ≥ 0, A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint)`;
5. `∃ D : E →L[𝕜] F, B ∘L D = A`. -/
theorem douglas_range_tfae (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    [A.range ≤ B.range,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z : G, ‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z : G, ‖A.adjoint z‖ ^ 2 ≤ c ^ 2 * ‖B.adjoint z‖ ^ 2,
      ∃ c : ℝ, 0 ≤ c ∧ A ∘L A.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (B ∘L B.adjoint),
      ∃ D : E →L[𝕜] F, B ∘L D = A].TFAE := by
  tfae_have 1 → 5 := fun h ↦ ⟨A.rightFactorThru B, comp_rightFactorThru h⟩
  tfae_have 5 → 1 := by
    rintro ⟨D, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨D x, rfl⟩
  tfae_have 2 ↔ 3 := exists_congr fun c ↦ and_congr_right fun hc ↦
    (douglas_domain_tfae A.adjoint B.adjoint hc).out 1 2
  tfae_have 2 ↔ 4 := exists_congr fun c ↦ and_congr_right fun hc ↦
    (douglas_range_le_tfae A B hc).out 1 2
  tfae_have 2 → 5 := by
    rintro ⟨c, hc, h⟩
    obtain ⟨D, hBD, -⟩ := ((douglas_range_le_tfae A B hc).out 1 3).mp h
    exact ⟨D, hBD⟩
  tfae_have 5 → 2 := by
    rintro ⟨D, hBD⟩
    have hex : ∃ D' : E →L[𝕜] F, B ∘L D' = A ∧ ‖D'‖ ≤ ‖D‖ := ⟨D, hBD, le_rfl⟩
    exact ⟨‖D‖, norm_nonneg D, ((douglas_range_le_tfae A B (norm_nonneg D)).out 3 1).mp hex⟩
  tfae_finish

/-- Algebraic range inclusion `A.range ≤ B.range` holds if and only if `A` factors through `B` on
the right via a bounded linear operator `D : E →L[𝕜] F`. -/
theorem range_le_iff_exists_comp_eq (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    A.range ≤ B.range ↔ ∃ D : E →L[𝕜] F, B ∘L D = A :=
  (douglas_range_tfae A B).out 1 5

/-- Algebraic range inclusion `A.range ≤ B.range` holds if and only if `A.adjoint` is majorized in
norm by a nonnegative multiple of `B.adjoint`. -/
theorem range_le_iff_exists_adjoint_norm_le (A : E →L[𝕜] G) (B : F →L[𝕜] G) :
    A.range ≤ B.range ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ z : G, ‖A.adjoint z‖ ≤ c * ‖B.adjoint z‖ :=
  (douglas_range_tfae A B).out 1 2

end RangeFactorization

/-! ### Non-closed-range diagonal witness on `ℓ²(ℕ)` and finite-dimensional non-inclusion witness -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem antitone_inv_succ_nnreal : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- The bounded diagonal operator `B` on `lp (fun _ : ℕ ↦ 𝕜) 2` multiplying the `n`-th coordinate
by `(n + 1)⁻¹`. Its range is dense and non-closed, yet `A := B ∘L B` satisfies `A.range ≤ B.range`
and `A ∘L A.adjoint ≤ B ∘L B.adjoint`. -/
def invSuccDiagLp : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_inv_succ_nnreal)

/-- Coordinatewise characterization of `invSuccDiagLp`. -/
@[simp, grind =]
theorem invSuccDiagLp_apply (u : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    invSuccDiagLp u n = ((n + 1 : 𝕜)⁻¹) * u n := by
  simp [invSuccDiagLp]

@[simp, grind =]
theorem invSuccDiagLp_single (n : ℕ) (a : 𝕜) :
    invSuccDiagLp (lp.single 2 n a) = lp.single 2 n (((n + 1 : 𝕜)⁻¹) * a) := by
  simp [invSuccDiagLp]

/-- The diagonal multiplier `invSuccDiagLp` is self-adjoint on `ℓ²(ℕ, 𝕜)`. -/
@[simp]
theorem isSelfAdjoint_invSuccDiagLp : IsSelfAdjoint (invSuccDiagLp (𝕜 := 𝕜)) :=
  (lp.isPositive_diagonalCLM_ofAntitone antitone_inv_succ_nnreal).isSelfAdjoint

/-- The range of `invSuccDiagLp` is dense in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem dense_range_invSuccDiagLp :
    Dense ((invSuccDiagLp (𝕜 := 𝕜)).range : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    orthogonal_range, isSelfAdjoint_invSuccDiagLp.adjoint_eq, Submodule.eq_bot_iff]
  intro u hu
  ext n
  have hn : invSuccDiagLp u n = 0 := by
    rw [LinearMap.mem_ker, coe_coe] at hu
    rw [hu, FunLike.coe_zero, Pi.zero_apply]
  rw [invSuccDiagLp_apply, mul_eq_zero] at hn
  have hne : ((n + 1 : 𝕜)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  exact hn.resolve_left hne

/-- The range of `invSuccDiagLp` is not closed in `lp (fun _ : ℕ ↦ 𝕜) 2`: the harmonic sequence
`v_n = (n + 1)⁻¹` belongs to `ℓ²(ℕ, 𝕜)` while its formal preimage `u_n = 1` does not. -/
theorem not_isClosed_range_invSuccDiagLp :
    ¬ IsClosed ((invSuccDiagLp (𝕜 := 𝕜)).range : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  intro hclosed
  have htop : (invSuccDiagLp (𝕜 := 𝕜)).range = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq,
      ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact dense_range_invSuccDiagLp
  have hmem : Memℓp (fun n : ℕ ↦ ((n + 1 : 𝕜)⁻¹)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine ((Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two).congr fun n ↦ ?_
    have hnorm : ‖(n + 1 : 𝕜)‖ = (n : ℝ) + 1 := by
      have hcast : ((n + 1 : ℕ) : 𝕜) = (n + 1 : 𝕜) := by push_cast; rfl
      rw [← hcast, RCLike.norm_natCast]
      push_cast
      rfl
    rw [norm_inv, hnorm, one_div, Real.inv_rpow (by positivity), Real.rpow_two, Real.rpow_two,
      abs_of_pos (by positivity)]
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n ↦ ((n + 1 : 𝕜)⁻¹), hmem⟩
  obtain ⟨u, hu⟩ : v ∈ (invSuccDiagLp (𝕜 := 𝕜)).range := htop ▸ Submodule.mem_top
  have hu_coord (n : ℕ) : u n = 1 := by
    have hn := congr_arg (fun w : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ w n) hu
    simp only [coe_coe, invSuccDiagLp_apply, v] at hn
    have hne : (n + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_left_cancel₀ (inv_ne_zero hne) (by simpa using hn)
  have hconst : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
    mt Summable.tendsto_atTop_zero (by simp)
  apply hconst
  have hsum := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hsum.congr fun n ↦ ?_
  simp [hu_coord n]

/-- Algebraic range inclusion `(B ∘L B).range ≤ B.range` for the non-closed-range operator
`B = invSuccDiagLp`. -/
theorem range_invSuccDiagLp_comp_self_le :
    (invSuccDiagLp (𝕜 := 𝕜) ∘L invSuccDiagLp).range ≤ (invSuccDiagLp (𝕜 := 𝕜)).range := by
  rintro _ ⟨u, rfl⟩
  exact ⟨invSuccDiagLp u, rfl⟩

/-- Loewner majorization `(B ∘L B) ∘L (B ∘L B).adjoint ≤ B ∘L B.adjoint` for `B = invSuccDiagLp`. -/
theorem invSuccDiagLp_comp_self_comp_adjoint_le :
    (invSuccDiagLp (𝕜 := 𝕜) ∘L invSuccDiagLp) ∘L
        (invSuccDiagLp (𝕜 := 𝕜) ∘L invSuccDiagLp).adjoint ≤
      invSuccDiagLp ∘L (invSuccDiagLp (𝕜 := 𝕜)).adjoint := by
  have hnorm : ‖invSuccDiagLp (𝕜 := 𝕜)‖ ≤ 1 := by
    rw [invSuccDiagLp, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    rw [lp.norm_ofAntitone_apply]
    exact_mod_cast inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hex : ∃ D : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2,
      invSuccDiagLp ∘L D = invSuccDiagLp ∘L invSuccDiagLp ∧ ‖D‖ ≤ 1 :=
    ⟨invSuccDiagLp, rfl, hnorm⟩
  have hle := ((douglas_range_le_tfae (invSuccDiagLp (𝕜 := 𝕜) ∘L invSuccDiagLp)
    invSuccDiagLp zero_le_one).out 3 2).mp hex
  simpa only [one_pow, RCLike.ofReal_one, one_smul] using hle

/-- Negative range-inclusion witness on `EuclideanSpace 𝕜 (Fin 2)`: the identity operator does not
have range contained in the zero operator's range. -/
theorem exists_not_range_le_euclideanSpace_fin_two :
    ∃ A B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ¬ A.range ≤ B.range := by
  refine ⟨.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)), 0, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ∈ (0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).range :=
    h ⟨e₀, rfl⟩
  rcases he₀ with ⟨y, hy⟩
  have h0 : (1 : 𝕜) = 0 := by
    have := congr_arg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hy
    simpa [e₀] using this.symm
  exact one_ne_zero h0

end Witnesses

end ContinuousLinearMap
