/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Hilbert-Space Unitarization of Compact Group Representations and Fuglede–Putnam Rigidity

This module proves infinite-dimensional Hilbert-space unitarization for strongly continuous
(and orbit-continuous) representations of compact topological groups, together with the two-space
Fuglede–Putnam–Rosenblum theorem and polar unitary equivalence for boundedly similar tuples of
normal operators.

## Main declarations

* `PaperLib.ContRepresentation.exists_opNorm_le_of_forall_continuous_apply`,
  `PaperLib.ContRepresentation.exists_pos_mul_norm_le_norm_map_of_forall_continuous_apply`,
  `PaperLib.ContRepresentation.IsJointlyContinuous.exists_opNorm_le`,
  `PaperLib.ContRepresentation.IsJointlyContinuous.exists_pos_mul_norm_le_norm_map`:
  Banach–Steinhaus uniform upper and lower bounds for orbit-continuous compact-group
  representations.
* `PaperLib.ContRepresentation.haarAvgForm`, `PaperLib.ContRepresentation.strongGramOperator`,
  `PaperLib.ContRepresentation.inner_strongGramOperator_left`,
  `PaperLib.ContRepresentation.exists_pos_smul_one_le_strongGramOperator`,
  `PaperLib.ContRepresentation.isStrictlyPositive_strongGramOperator`,
  `PaperLib.ContRepresentation.adjoint_comp_strongGramOperator_comp`,
  `PaperLib.ContRepresentation.strongGramOperator_eq_one`: scalar Haar sesquilinear averaging and
  its strictly positive Riesz Gram operator on arbitrary complex Hilbert spaces.
* `PaperLib.ContRepresentation.unitarizeEquiv`,
  `PaperLib.ContRepresentation.isUnitary_congr_unitarizeEquiv`,
  `PaperLib.ContRepresentation.unitarizeEquiv_eq_refl`,
  `PaperLib.ContRepresentation.exists_isUnitary_congr_of_forall_continuous_apply`,
  `PaperLib.ContRepresentation.exists_isUnitary_congr_of_forall_continuous_apply'`,
  `PaperLib.ContRepresentation.IsJointlyContinuous.exists_isUnitary_congr`: canonical CFC
  square-root unitarization `R_π = S_π^{1/2}` on `H`.
* `PaperLib.ContinuousLinearMap.isStarNormal_finset_sum_smul`,
  `PaperLib.ContinuousLinearMap.isStarNormal_sum_smul`,
  `PaperLib.ContinuousLinearMap.semiconj_adjoint_of_isStarNormal`,
  `PaperLib.ContinuousLinearMap.exists_unitaryEquiv_of_similar_isStarNormal_tuple`,
  `PaperLib.ContRepresentation.IsUnitary.exists_linearIsometryEquiv_of_equiv`: normality of
  commuting combinations, Berberian two-space Fuglede–Putnam–Rosenblum, and polar unitary
  equivalence.
* `PaperLib.ContRepresentation.circleShearRep`,
  `PaperLib.ContRepresentation.not_isUnitary_circleShearRep`,
  `PaperLib.ContRepresentation.unitarizedCircleShearRep`,
  `PaperLib.ContRepresentation.isUnitary_unitarizedCircleShearRep`,
  `PaperLib.ContRepresentation.unitarizedCircleShearRep_neg_one_ne_one`,
  `PaperLib.ContinuousLinearMap.upperNilpotentFinTwo`,
  `PaperLib.ContinuousLinearMap.similar_and_not_unitaryEquiv_upperNilpotentFinTwo`: concrete shear
  `Circle` unitarization witness and non-normal nilpotent similarity counterexample.

## References

* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory RCLike Set TauCeti
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### Banach–Steinhaus uniform bounds for strongly continuous compact actions -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

section UniformBounds

variable {𝕜 G H : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]

/-- Every orbit-continuous representation of a compact topological monoid `G` on a Banach space `H`
is uniformly bounded in operator norm: `∃ C > 0, ∀ g : G, ‖π g‖ ≤ C`. -/
theorem exists_opNorm_le_of_forall_continuous_apply [Monoid G]
    (π : ContRepresentation 𝕜 G H) (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ‖π g‖ ≤ C := by
  have hpt : ∀ v : H, ∃ M : ℝ, ∀ g : G, ‖π g v‖ ≤ M := fun v ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨M, fun g ↦ hM g (mem_univ g)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun g : G ↦ π g) hpt
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun g ↦ (hC g).trans (le_max_left C 1)⟩

omit [TopologicalSpace G] [CompactSpace G] [CompleteSpace H] in
private lemma inv_self_apply_cont [Group G] (π : ContRepresentation 𝕜 G H) (g : G) (v : H) :
    π g⁻¹ (π g v) = v :=
  Representation.inv_self_apply π.toRepresentation g v

/-- Every orbit-continuous representation of a compact group `G` on a Banach space `H` admits a
uniform positive lower norm bound `c * ‖v‖ ≤ ‖π g v‖` across all `g : G` and `v : H`. -/
theorem exists_pos_mul_norm_le_norm_map_of_forall_continuous_apply [Group G]
    (π : ContRepresentation 𝕜 G H) (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (v : H), c * ‖v‖ ≤ ‖π g v‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_opNorm_le_of_forall_continuous_apply π hπ
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun g v ↦ ?_⟩
  rw [inv_mul_le_iff₀ hC_pos]
  calc
    ‖v‖ = ‖π g⁻¹ (π g v)‖ := by rw [inv_self_apply_cont]
    _ ≤ ‖π g⁻¹‖ * ‖π g v‖ := (π g⁻¹).le_opNorm (π g v)
    _ ≤ C * ‖π g v‖ := mul_le_mul_of_nonneg_right (hC g⁻¹) (norm_nonneg _)

/-- Every strongly (jointly) continuous representation of a compact topological monoid `G` on a
Banach space `H` is uniformly bounded in operator norm. -/
theorem IsJointlyContinuous.exists_opNorm_le [Monoid G]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsJointlyContinuous) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ‖π g‖ ≤ C :=
  exists_opNorm_le_of_forall_continuous_apply π hπ.continuous_apply

/-- Every strongly (jointly) continuous representation of a compact group `G` on a Banach space `H`
satisfies a uniform positive lower norm bound `c * ‖v‖ ≤ ‖π g v‖`. -/
theorem IsJointlyContinuous.exists_pos_mul_norm_le_norm_map [Group G]
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsJointlyContinuous) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (v : H), c * ‖v‖ ≤ ‖π g v‖ :=
  exists_pos_mul_norm_le_norm_map_of_forall_continuous_apply π hπ.continuous_apply

end UniformBounds

/-! ### Haar-averaged sesquilinear form, strong Gram operator, and CFC square-root unitarization -/

section StrongGramAndUnitarization

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma integrable_inner_orbit (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x y : H) :
    Integrable (fun g : G ↦ ⟪π g x, π g y⟫_ℂ) (haarProb G) :=
  ((hπ x).inner (hπ y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace H] in
private lemma integrable_norm_sq_orbit (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x : H) :
    Integrable (fun g : G ↦ ‖π g x‖ ^ 2) (haarProb G) :=
  ((continuous_norm.comp (hπ x)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The Haar-averaged bounded sesquilinear form `(x, y) ↦ ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G`
associated to an orbit-continuous representation `π` of a compact group `G` on a complex Hilbert
space `H`. -/
@[expose]
noncomputable def haarAvgForm (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  let C := (exists_opNorm_le_of_forall_continuous_apply π hπ).choose
  have hC : ∀ g : G, ‖π g‖ ≤ C :=
    (exists_opNorm_le_of_forall_continuous_apply π hπ).choose_spec.2
  let B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun x y ↦ ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G)
      (fun x₁ x₂ y ↦ by
        simp only [map_add, inner_add_left]
        exact integral_add (integrable_inner_orbit π hπ x₁ y) (integrable_inner_orbit π hπ x₂ y))
      (fun c x y ↦ by simp only [map_smul, inner_smul_left, integral_const_mul, smul_eq_mul])
      (fun x y₁ y₂ ↦ by
        simp only [map_add, inner_add_right]
        exact integral_add (integrable_inner_orbit π hπ x y₁) (integrable_inner_orbit π hπ x y₂))
      (fun c x y ↦ by
        simp only [map_smul, inner_smul_right, RingHom.id_apply, integral_const_mul, smul_eq_mul])
  LinearMap.mkContinuous₂ B (C ^ 2) fun x y ↦ by
    have hpt : ∀ g : G, ‖⟪π g x, π g y⟫_ℂ‖ ≤ C ^ 2 * ‖x‖ * ‖y‖ := fun g ↦ by
      calc
        ‖⟪π g x, π g y⟫_ℂ‖ ≤ ‖π g x‖ * ‖π g y‖ := norm_inner_le_norm _ _
        _ ≤ (C * ‖x‖) * (C * ‖y‖) := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _)
            (mul_nonneg (le_trans (norm_nonneg _) (hC g)) (norm_nonneg _))
          · exact ((π g).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _))
          · exact ((π g).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _))
        _ = C ^ 2 * ‖x‖ * ‖y‖ := by ring
    calc
      ‖B x y‖ = ‖∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G‖ := rfl
      _ ≤ ∫ g : G, ‖⟪π g x, π g y⟫_ℂ‖ ∂haarProb G := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, C ^ 2 * ‖x‖ * ‖y‖ ∂haarProb G :=
        integral_mono (integrable_inner_orbit π hπ x y).norm (integrable_const _) hpt
      _ = C ^ 2 * ‖x‖ * ‖y‖ := by simp

/-- Pointwise evaluation of `PaperLib.ContRepresentation.haarAvgForm` as a Haar integral. -/
lemma haarAvgForm_def (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x y : H) :
    haarAvgForm π hπ x y = ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G :=
  rfl

@[simp, grind =]
lemma haarAvgForm_apply (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x y : H) :
    haarAvgForm π hπ x y = ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G :=
  rfl

/-- The Riesz–Fréchet Gram operator `S_π : H →L[ℂ] H` representing the Haar-averaged inner product
`⟪S_π x, y⟫_ℂ = ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G` of an orbit-continuous representation `π`
of a compact group `G` on a complex Hilbert space `H`. -/
@[expose]
noncomputable def strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (haarAvgForm π hπ)

/-- Definitional unfolding of `PaperLib.ContRepresentation.strongGramOperator`. -/
lemma strongGramOperator_def (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    strongGramOperator π hπ = InnerProductSpace.continuousLinearMapOfBilin (haarAvgForm π hπ) :=
  rfl

/-- Defining Riesz identity for `strongGramOperator` in the left inner-product slot. -/
@[simp, grind =]
theorem inner_strongGramOperator_left (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x y : H) :
    ⟪strongGramOperator π hπ x, y⟫_ℂ = ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G := by
  rw [strongGramOperator_def, InnerProductSpace.continuousLinearMapOfBilin_apply,
    haarAvgForm_apply]

/-- Riesz identity for `strongGramOperator` in the right inner-product slot. -/
theorem inner_strongGramOperator_right (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x y : H) :
    ⟪x, strongGramOperator π hπ y⟫_ℂ = ∫ g : G, ⟪π g x, π g y⟫_ℂ ∂haarProb G := by
  rw [← inner_conj_symm, inner_strongGramOperator_left, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ inner_conj_symm _ _)

/-- Diagonal quadratic form of `strongGramOperator` as the Haar average of `‖π g x‖ ^ 2`. -/
theorem inner_strongGramOperator_self (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x : H) :
    ⟪strongGramOperator π hπ x, x⟫_ℂ = ((∫ g : G, ‖π g x‖ ^ 2 ∂haarProb G : ℝ) : ℂ) := by
  rw [inner_strongGramOperator_left, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by simp [inner_self_eq_norm_sq_to_K])

/-- The strong Gram operator `strongGramOperator π hπ` is symmetric. -/
theorem isSymmetric_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    (strongGramOperator π hπ : H →ₗ[ℂ] H).IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_strongGramOperator_left, inner_strongGramOperator_right]

/-- The strong Gram operator `strongGramOperator π hπ` is self-adjoint. -/
theorem isSelfAdjoint_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    IsSelfAdjoint (strongGramOperator π hπ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_strongGramOperator π hπ)

/-- The strong Gram operator `strongGramOperator π hπ` is a positive operator. -/
theorem isPositive_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    (strongGramOperator π hπ).IsPositive := by
  refine ⟨isSymmetric_strongGramOperator π hπ, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_strongGramOperator_self]
  simpa using integral_nonneg fun _ ↦ sq_nonneg _

/-- The strong Gram operator satisfies `0 ≤ strongGramOperator π hπ` in the Loewner order. -/
theorem nonneg_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    0 ≤ strongGramOperator π hπ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_strongGramOperator π hπ)

/-- Uniform coercive Loewner lower bound: there exists `c > 0` such that
`(c : ℂ) • 1 ≤ strongGramOperator π hπ`. -/
theorem exists_pos_smul_one_le_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    ∃ c : ℝ, 0 < c ∧ (c : ℂ) • (1 : H →L[ℂ] H) ≤ strongGramOperator π hπ := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_mul_norm_le_norm_map_of_forall_continuous_apply π hπ
  refine ⟨c₀ ^ 2, sq_pos_of_pos hc₀, ContinuousLinearMap.le_def.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [inner_strongGramOperator_left, inner_strongGramOperator_right]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_strongGramOperator_self,
      inner_self_eq_norm_sq_to_K, map_sub]
    have hre1 : RCLike.re ((∫ g : G, ‖π g x‖ ^ 2 ∂haarProb G : ℝ) : ℂ) =
        ∫ g : G, ‖π g x‖ ^ 2 ∂haarProb G := by simp
    have hre2 : RCLike.re (((c₀ ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) = c₀ ^ 2 * ‖x‖ ^ 2 := by
      have hcast : ((c₀ ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 = ((c₀ ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]
    rw [hre1]
    change 0 ≤ ∫ g : G, ‖π g x‖ ^ 2 ∂haarProb G -
      RCLike.re (((c₀ ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2)
    rw [hre2, sub_nonneg, ← mul_pow]
    have hint := integral_mono (integrable_const ((c₀ * ‖x‖) ^ 2))
      (integrable_norm_sq_orbit π hπ x) fun g ↦
        pow_le_pow_left₀ (mul_nonneg hc₀.le (norm_nonneg x)) (hbound g x) 2
    simpa [mul_pow] using hint

/-- The strong Gram operator `strongGramOperator π hπ` is strictly positive in the unital
C⋆-algebra `H →L[ℂ] H`. -/
theorem isStrictlyPositive_strongGramOperator (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    IsStrictlyPositive (strongGramOperator π hπ) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_smul_one_le_strongGramOperator π hπ
  have hc_pos : ((c : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, one_apply_eq_self,
        inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      have hcast : ((c : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 = ((c * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      change 0 ≤ RCLike.re (((c : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2)
      rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]
      positivity
  have hc_unit : IsUnit ((c : ℂ) • (1 : H →L[ℂ] H)) := by
    refine isUnit_iff_exists.mpr ⟨((c⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H), ?_, ?_⟩
    · ext x
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
        one_apply_eq_self, one_apply_eq_self, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    · ext x
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
        one_apply_eq_self, one_apply_eq_self, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  exact (IsStrictlyPositive.iff_of_unital.mpr
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr hc_pos, hc_unit⟩).of_le hle

/-- Right-translation Haar invariance of the inner product represented by `strongGramOperator`. -/
theorem inner_strongGramOperator_map_map (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (g : G) (x y : H) :
    ⟪strongGramOperator π hπ (π g x), π g y⟫_ℂ = ⟪strongGramOperator π hπ x, y⟫_ℂ := by
  rw [inner_strongGramOperator_left, inner_strongGramOperator_left]
  simpa only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
    integral_mul_right_eq_self (μ := haarProb G) (fun h ↦ ⟪π h x, π h y⟫_ℂ) g

/-- Operator form of `G`-invariance of `strongGramOperator`:
`(π g).adjoint ∘L strongGramOperator π hπ ∘L π g = strongGramOperator π hπ`. -/
@[simp]
theorem adjoint_comp_strongGramOperator_comp (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (g : G) :
    (π g).adjoint ∘L strongGramOperator π hπ ∘L π g = strongGramOperator π hπ := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_strongGramOperator_map_map]

/-- For an already unitary representation `π`, `strongGramOperator π hπ = 1`. -/
@[simp]
theorem strongGramOperator_eq_one (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (hunit : π.IsUnitary) :
    strongGramOperator π hπ = 1 := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [inner_strongGramOperator_left, one_apply_eq_self]
  simp [hunit.inner_map_map]

/-- Canonical positive square-root unitarizer `R_π = (strongGramOperator π hπ)^{1/2}` as a
continuous linear automorphism `H ≃L[ℂ] H`. -/
@[expose]
noncomputable def unitarizeEquiv (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofUnit (isStrictlyPositive_strongGramOperator π hπ).isUnit_cfcSqrt.unit

/-- Definitional unfolding of `PaperLib.ContRepresentation.unitarizeEquiv`. -/
lemma unitarizeEquiv_def (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    unitarizeEquiv π hπ =
      ContinuousLinearEquiv.ofUnit
        (isStrictlyPositive_strongGramOperator π hπ).isUnit_cfcSqrt.unit :=
  rfl

/-- Coercion of `unitarizeEquiv π hπ` to `H →L[ℂ] H` is `CFC.sqrt (strongGramOperator π hπ)`. -/
@[simp]
theorem coe_unitarizeEquiv_toContinuousLinearMap (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    (unitarizeEquiv π hπ : H →L[ℂ] H) = CFC.sqrt (strongGramOperator π hπ) := by
  ext x
  exact congrArg (fun T : H →L[ℂ] H ↦ T x)
    (isStrictlyPositive_strongGramOperator π hπ).isUnit_cfcSqrt.unit_spec

@[simp, grind =]
lemma unitarizeEquiv_apply (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (x : H) :
    unitarizeEquiv π hπ x = CFC.sqrt (strongGramOperator π hπ) x := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_unitarizeEquiv_toContinuousLinearMap]

/-- Conjugating an orbit-continuous representation `π` of a compact group `G` on a complex Hilbert
space `H` by `unitarizeEquiv π hπ` produces a unitary representation. -/
theorem isUnitary_congr_unitarizeEquiv (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    (ContinuousLinearEquiv.congr (unitarizeEquiv π hπ) π).IsUnitary := by
  let S : H →L[ℂ] H := strongGramOperator π hπ
  let R : H →L[ℂ] H := CFC.sqrt S
  have hR_adj : R.adjoint = R := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hR_sq : R ∘L R = S := by
    rw [← ContinuousLinearMap.mul_def]
    exact CFC.sqrt_mul_sqrt_self S (nonneg_strongGramOperator π hπ)
  have hR_inner : ∀ u v : H, ⟪R u, R v⟫_ℂ = ⟪S u, v⟫_ℂ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, hR_adj, ← ContinuousLinearMap.comp_apply, hR_sq]
  refine (isUnitary_iff_norm_map _).mpr fun g ↦
    (LinearMap.norm_map_iff_inner_map_map _).mpr fun x y ↦ ?_
  rw [ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.congr_apply]
  change ⟪R (π g ((unitarizeEquiv π hπ).symm x)), R (π g ((unitarizeEquiv π hπ).symm y))⟫_ℂ =
    ⟪x, y⟫_ℂ
  rw [hR_inner, inner_strongGramOperator_map_map, ← hR_inner]
  change ⟪unitarizeEquiv π hπ ((unitarizeEquiv π hπ).symm x),
    unitarizeEquiv π hπ ((unitarizeEquiv π hπ).symm y)⟫_ℂ = ⟪x, y⟫_ℂ
  simp

/-- If `π` is already unitary, `unitarizeEquiv π hπ` is the identity equivalence. -/
@[simp]
theorem unitarizeEquiv_eq_refl (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) (hunit : π.IsUnitary) :
    unitarizeEquiv π hπ = ContinuousLinearEquiv.refl ℂ H := by
  ext x; simp [hunit]

/-- Every orbit-continuous representation of a compact Borel topological group `G` on a complex
Hilbert space `H` is conjugate via a continuous linear automorphism to a unitary representation. -/
theorem exists_isUnitary_congr_of_forall_continuous_apply (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    ∃ e : H ≃L[ℂ] H, (ContinuousLinearEquiv.congr e π).IsUnitary :=
  ⟨unitarizeEquiv π hπ, isUnitary_congr_unitarizeEquiv π hπ⟩

end StrongGramAndUnitarization

section BorelifyUnitarization

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Measure-free version of `exists_isUnitary_congr_of_forall_continuous_apply`: every
orbit-continuous representation of a compact topological group `G` on a complex Hilbert space `H`
is conjugate via `e : H ≃L[ℂ] H` to a unitary representation. -/
theorem exists_isUnitary_congr_of_forall_continuous_apply' (π : ContRepresentation ℂ G H)
    (hπ : ∀ v : H, Continuous fun g : G ↦ π g v) :
    ∃ e : H ≃L[ℂ] H, (ContinuousLinearEquiv.congr e π).IsUnitary := by
  borelize G
  exact exists_isUnitary_congr_of_forall_continuous_apply π hπ

/-- Every strongly (jointly) continuous representation `π` of a compact topological group `G` on a
complex Hilbert space `H` is conjugate via `e : H ≃L[ℂ] H` to a strongly continuous unitary
representation. -/
theorem IsJointlyContinuous.exists_isUnitary_congr {π : ContRepresentation ℂ G H}
    (hπ : π.IsJointlyContinuous) :
    ∃ e : H ≃L[ℂ] H,
      (ContinuousLinearEquiv.congr e π).IsUnitary ∧
        (ContinuousLinearEquiv.congr e π).IsJointlyContinuous := by
  borelize G
  exact ⟨unitarizeEquiv π hπ.continuous_apply,
    isUnitary_congr_unitarizeEquiv π hπ.continuous_apply,
    hπ.congr (unitarizeEquiv π hπ.continuous_apply)⟩

end BorelifyUnitarization

end PaperLib.ContRepresentation

/-! ### Fuglede–Putnam–Rosenblum adjoint intertwining and similarity of normal tuples -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section CommutingNormalLinearCombinations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any `ℂ`-linear combination `∑ k ∈ s, c k • T k` over a finite set `s` of pairwise commuting
normal bounded operators on a complex Hilbert space `H` is normal (`IsStarNormal`). -/
theorem isStarNormal_finset_sum_smul {ι : Type*} (s : Finset ι) {T : ι → (H →L[ℂ] H)}
    (hnorm : ∀ k ∈ s, IsStarNormal (T k))
    (hcomm : (s : Set ι).Pairwise fun j k ↦ Commute (T j) (T k)) (c : ι → ℂ) :
    IsStarNormal (∑ k ∈ s, c k • T k) := by
  refine ⟨?_⟩
  rw [star_sum]
  refine Commute.sum_left s _ _ fun j hj ↦ Commute.sum_right s _ _ fun k hk ↦ ?_
  have hstar_T : Commute (star (T j)) (T k) := by
    by_cases hjk : j = k
    · subst hjk; exact (hnorm j hj).star_comm_self
    · exact (hnorm j hj).commute_star_left (hcomm hj hk hjk)
  rw [star_smul]
  exact (hstar_T.smul_left (star (c j))).smul_right (c k)

/-- Any `ℂ`-linear combination `∑ k, c k • T k` of a finite commuting tuple of normal bounded
operators on a complex Hilbert space `H` is normal (`IsStarNormal`). -/
theorem isStarNormal_sum_smul {ι : Type*} [Fintype ι] {T : ι → (H →L[ℂ] H)}
    (hnorm : ∀ k, IsStarNormal (T k)) (hcomm : ∀ j k, Commute (T j) (T k)) (c : ι → ℂ) :
    IsStarNormal (∑ k, c k • T k) :=
  isStarNormal_finset_sum_smul Finset.univ (fun k _ ↦ hnorm k) (fun j _ k _ _ ↦ hcomm j k) c

end CommutingNormalLinearCombinations

section FugledePutnamSimilarity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private noncomputable def blockDiagL2 (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    A.prodMap B ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma blockDiagL2_apply (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    blockDiagL2 A B (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (A x, B y) :=
  rfl

private lemma adjoint_blockDiagL2 (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    (blockDiagL2 A B).adjoint = blockDiagL2 A.adjoint B.adjoint := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp [blockDiagL2_apply, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma blockDiagL2_mul (A₁ A₂ : H₁ →L[ℂ] H₁) (B₁ B₂ : H₂ →L[ℂ] H₂) :
    blockDiagL2 A₁ B₁ * blockDiagL2 A₂ B₂ = blockDiagL2 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨x, y⟩; rfl

private lemma isStarNormal_blockDiagL2 {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : IsStarNormal A) (hB : IsStarNormal B) : IsStarNormal (blockDiagL2 A B) := by
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, adjoint_blockDiagL2,
    blockDiagL2_mul, blockDiagL2_mul, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, hA.star_comm_self.eq, hB.star_comm_self.eq]

private noncomputable def blockLowerLeftL2 (X : H₁ →L[ℂ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ H₁ H₂ ∘L X ∘L WithLp.fstL 2 ℂ H₁ H₂

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma blockLowerLeftL2_apply (X : H₁ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    blockLowerLeftL2 X (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (0, X x) :=
  rfl

/-- **Two-Hilbert-space Fuglede–Putnam–Rosenblum theorem**: if `A : H₁ →L[ℂ] H₁` and
`B : H₂ →L[ℂ] H₂` are normal operators on complex Hilbert spaces and `X : H₁ →L[ℂ] H₂` satisfies
`X ∘L A = B ∘L X`, then `X ∘L A.adjoint = B.adjoint ∘L X`. -/
theorem semiconj_adjoint_of_isStarNormal {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂} {X : H₁ →L[ℂ] H₂}
    (hA : IsStarNormal A) (hB : IsStarNormal B) (hX : X ∘L A = B ∘L X) :
    X ∘L A.adjoint = B.adjoint ∘L X := by
  have hcomm : Commute (blockLowerLeftL2 X) (blockDiagL2 A B) := by
    rw [Commute, SemiconjBy]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rcases u with ⟨x, y⟩
    have hxy : X (A x) = B (X x) := congrArg (fun T : H₁ →L[ℂ] H₂ ↦ T x) hX
    change blockLowerLeftL2 X (blockDiagL2 A B (WithLp.toLp 2 (x, y))) =
      blockDiagL2 A B (blockLowerLeftL2 X (WithLp.toLp 2 (x, y)))
    rw [blockDiagL2_apply, blockLowerLeftL2_apply, blockLowerLeftL2_apply, blockDiagL2_apply,
      map_zero, hxy]
  have hcomm_star := (isStarNormal_blockDiagL2 hA hB).commute_star_right hcomm
  rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, adjoint_blockDiagL2] at hcomm_star
  ext x
  have hx := congrArg (fun u : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp u).2)
    (congrArg (fun T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) ↦
      T (WithLp.toLp 2 (x, 0))) hcomm_star)
  simpa [ContinuousLinearMap.mul_def, blockDiagL2_apply, blockLowerLeftL2_apply] using hx

/-- **Polar similarity-to-unitary-equivalence theorem for normal tuples**: if two indexed families
`T₁ : ι → (H₁ →L[ℂ] H₁)` and `T₂ : ι → (H₂ →L[ℂ] H₂)` of normal operators on complex Hilbert spaces
are intertwined by a continuous linear equivalence `X : H₁ ≃L[ℂ] H₂`, then the polar unitary factor
`U = X ∘ (X^* X)^{-1/2} : H₁ ≃ₗᵢ[ℂ] H₂` is a surjective linear isometry intertwining `T₁` and
`T₂`. -/
theorem exists_unitaryEquiv_of_similar_isStarNormal_tuple {ι : Type*}
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)}
    (hT₁ : ∀ i, IsStarNormal (T₁ i)) (hT₂ : ∀ i, IsStarNormal (T₂ i))
    (X : H₁ ≃L[ℂ] H₂)
    (hX : ∀ i, X.toContinuousLinearMap ∘L T₁ i = T₂ i ∘L X.toContinuousLinearMap) :
    ∃ U : H₁ ≃ₗᵢ[ℂ] H₂,
      ∀ i, (U : H₁ →L[ℂ] H₂) ∘L T₁ i = T₂ i ∘L (U : H₁ →L[ℂ] H₂) := by
  let X₀ : H₁ →L[ℂ] H₂ := X.toContinuousLinearMap
  let Y₀ : H₂ →L[ℂ] H₁ := X.symm.toContinuousLinearMap
  let P : H₁ →L[ℂ] H₁ := X₀.adjoint ∘L X₀
  have hYX : Y₀ ∘L X₀ = 1 := by ext v; simp [X₀, Y₀]
  have hXY : X₀ ∘L Y₀ = 1 := by ext v; simp [X₀, Y₀]
  have hP_nonneg : 0 ≤ P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X₀)
  have hadj_one : (1 : H₂ →L[ℂ] H₂).adjoint = 1 := by rw [← star_eq_adjoint, star_one]
  have hadj_one₁ : (1 : H₁ →L[ℂ] H₁).adjoint = 1 := by rw [← star_eq_adjoint, star_one]
  have hP_unit : IsUnit P := by
    refine isUnit_iff_exists.mpr ⟨Y₀ ∘L Y₀.adjoint, ?_, ?_⟩
    · rw [mul_def]
      calc (X₀.adjoint ∘L X₀) ∘L (Y₀ ∘L Y₀.adjoint)
          = X₀.adjoint ∘L ((X₀ ∘L Y₀) ∘L Y₀.adjoint) := rfl
        _ = X₀.adjoint ∘L Y₀.adjoint := by rw [hXY]; rfl
        _ = (Y₀ ∘L X₀).adjoint := (adjoint_comp Y₀ X₀).symm
        _ = 1 := by rw [hYX, hadj_one₁]
    · rw [mul_def]
      calc (Y₀ ∘L Y₀.adjoint) ∘L (X₀.adjoint ∘L X₀)
          = Y₀ ∘L ((X₀ ∘L Y₀).adjoint ∘L X₀) := by rw [adjoint_comp]; rfl
        _ = Y₀ ∘L X₀ := by rw [hXY, hadj_one]; rfl
        _ = 1 := hYX
  have hP_strict : IsStrictlyPositive P := IsStrictlyPositive.iff_of_unital.mpr ⟨hP_nonneg, hP_unit⟩
  let Q : H₁ →L[ℂ] H₁ := CFC.sqrt P
  let uQ : (H₁ →L[ℂ] H₁)ˣ := hP_strict.isUnit_cfcSqrt.unit
  have huQ_coe : (uQ : H₁ →L[ℂ] H₁) = Q := hP_strict.isUnit_cfcSqrt.unit_spec
  let eQ : H₁ ≃L[ℂ] H₁ := ContinuousLinearEquiv.ofUnit uQ
  have heQ_apply : ∀ v : H₁, eQ v = Q v := fun v ↦ congrArg (fun L : H₁ →L[ℂ] H₁ ↦ L v) huQ_coe
  have hQ_symm : ∀ v : H₁, Q (eQ.symm v) = v := fun v ↦ by
    rw [← heQ_apply]; exact eQ.apply_symm_apply v
  have hQ_adj : Q.adjoint = Q := by rw [← star_eq_adjoint]; exact (CFC.sqrt_nonneg P).isSelfAdjoint
  have hQ_sq : Q ∘L Q = P := by rw [← mul_def]; exact CFC.sqrt_mul_sqrt_self P hP_nonneg
  let U₀ : H₁ ≃L[ℂ] H₂ := eQ.symm.trans X
  have hU₀_inner : ∀ v w : H₁, ⟪U₀ v, U₀ w⟫_ℂ = ⟪v, w⟫_ℂ := fun v w ↦ by
    change ⟪X₀ (eQ.symm v), X₀ (eQ.symm w)⟫_ℂ = ⟪v, w⟫_ℂ
    calc
      ⟪X₀ (eQ.symm v), X₀ (eQ.symm w)⟫_ℂ
        = ⟪(X₀.adjoint ∘L X₀) (eQ.symm v), eQ.symm w⟫_ℂ := by
          rw [comp_apply, adjoint_inner_left]
      _ = ⟪(Q ∘L Q) (eQ.symm v), eQ.symm w⟫_ℂ := by rw [show X₀.adjoint ∘L X₀ = P from rfl, ← hQ_sq]
      _ = ⟪Q (eQ.symm v), Q.adjoint (eQ.symm w)⟫_ℂ := by rw [comp_apply, adjoint_inner_right]
      _ = ⟪Q (eQ.symm v), Q (eQ.symm w)⟫_ℂ := by rw [hQ_adj]
      _ = ⟪v, w⟫_ℂ := by rw [hQ_symm, hQ_symm]
  let U : H₁ ≃ₗᵢ[ℂ] H₂ := U₀.toLinearEquiv.isometryOfInner hU₀_inner
  have hU_coe : (U : H₁ →L[ℂ] H₂) = X₀ ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by ext v; rfl
  refine ⟨U, fun i ↦ ?_⟩
  have hX_adj : X₀ ∘L (T₁ i).adjoint = (T₂ i).adjoint ∘L X₀ :=
    semiconj_adjoint_of_isStarNormal (hT₁ i) (hT₂ i) (hX i)
  have hX_star : T₁ i ∘L X₀.adjoint = X₀.adjoint ∘L T₂ i := by
    ext y; refine ext_inner_left ℂ fun x ↦ ?_
    calc
      ⟪x, (T₁ i ∘L X₀.adjoint) y⟫_ℂ = ⟪(T₁ i).adjoint x, X₀.adjoint y⟫_ℂ := by
          rw [comp_apply, ← adjoint_inner_right, adjoint_adjoint]
      _ = ⟪(X₀ ∘L (T₁ i).adjoint) x, y⟫_ℂ := by rw [comp_apply, adjoint_inner_right]
      _ = ⟪((T₂ i).adjoint ∘L X₀) x, y⟫_ℂ := by rw [hX_adj]
      _ = ⟪X₀ x, T₂ i y⟫_ℂ := by rw [comp_apply, adjoint_inner_left]
      _ = ⟪x, (X₀.adjoint ∘L T₂ i) y⟫_ℂ := by rw [comp_apply, ← adjoint_inner_right]
  have hcomm_P : Commute P (T₁ i) := by
    rw [Commute, SemiconjBy, mul_def, mul_def]
    calc (X₀.adjoint ∘L X₀) ∘L T₁ i = X₀.adjoint ∘L (X₀ ∘L T₁ i) := rfl
      _ = X₀.adjoint ∘L (T₂ i ∘L X₀) := by rw [hX i]
      _ = (X₀.adjoint ∘L T₂ i) ∘L X₀ := rfl
      _ = (T₁ i ∘L X₀.adjoint) ∘L X₀ := by rw [← hX_star]
      _ = T₁ i ∘L (X₀.adjoint ∘L X₀) := rfl
  have hcomm_Q : Commute (uQ : H₁ →L[ℂ] H₁) (T₁ i) := by
    rw [huQ_coe, show Q = CFC.sqrt P from rfl, CFC.sqrt_eq_cfc]
    exact hcomm_P.cfc_nnreal NNReal.sqrt
  have hcomm_Qinv : (↑uQ⁻¹ : H₁ →L[ℂ] H₁) ∘L T₁ i = T₁ i ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by
    rw [← mul_def, ← mul_def]
    calc (↑uQ⁻¹ : H₁ →L[ℂ] H₁) * T₁ i
        = (↑uQ⁻¹ : H₁ →L[ℂ] H₁) * T₁ i * ((uQ : H₁ →L[ℂ] H₁) * (↑uQ⁻¹ : H₁ →L[ℂ] H₁)) := by
          rw [Units.mul_inv, mul_one]
      _ = (↑uQ⁻¹ : H₁ →L[ℂ] H₁) * (T₁ i * (uQ : H₁ →L[ℂ] H₁)) * (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by
          simp only [mul_assoc]
      _ = (↑uQ⁻¹ : H₁ →L[ℂ] H₁) * ((uQ : H₁ →L[ℂ] H₁) * T₁ i) * (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by
          rw [hcomm_Q.eq]
      _ = T₁ i * (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hU_coe]
  calc (X₀ ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁)) ∘L T₁ i
      = X₀ ∘L ((↑uQ⁻¹ : H₁ →L[ℂ] H₁) ∘L T₁ i) := rfl
    _ = X₀ ∘L (T₁ i ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁)) := by rw [hcomm_Qinv]
    _ = (X₀ ∘L T₁ i) ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := rfl
    _ = (T₂ i ∘L X₀) ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁) := by rw [hX i]
    _ = T₂ i ∘L (X₀ ∘L (↑uQ⁻¹ : H₁ →L[ℂ] H₁)) := rfl

end FugledePutnamSimilarity

end PaperLib.ContinuousLinearMap

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

/-- **Unitary equivalence of continuously linearly equivalent unitary representations**: if two
unitary group representations `π₁` and `π₂` on complex Hilbert spaces `H₁` and `H₂` are equivalent
via `e : π₁.Equiv π₂`, then there exists a surjective linear isometry `U : H₁ ≃ₗᵢ[ℂ] H₂`
intertwining `π₁` and `π₂`. -/
theorem IsUnitary.exists_linearIsometryEquiv_of_equiv {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary) (e : π₁.Equiv π₂) :
    ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ g : G, (U : H₁ →L[ℂ] H₂) ∘L π₁ g = π₂ g ∘L (U : H₁ →L[ℂ] H₂) := by
  have hnorm₁ : ∀ g : G, IsStarNormal (π₁ g) := fun g ↦
    ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem (hπ₁.mem_unitary g),
      Unitary.mul_star_self_of_mem (hπ₁.mem_unitary g)]⟩
  have hnorm₂ : ∀ g : G, IsStarNormal (π₂ g) := fun g ↦
    ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem (hπ₂.mem_unitary g),
      Unitary.mul_star_self_of_mem (hπ₂.mem_unitary g)]⟩
  exact PaperLib.ContinuousLinearMap.exists_unitaryEquiv_of_similar_isStarNormal_tuple hnorm₁ hnorm₂
    e.toContinuousLinearEquiv fun g ↦ e.toContIntertwiningMap.isIntertwining' g

end PaperLib.ContRepresentation

/-! ### Concrete witnesses and hypothesis-sharpness counterexamples on `EuclideanSpace ℂ (Fin 2)` -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

section CircleShearWitness

/-- Diagonal unitary `Circle` representation `z ↦ diag(z, 1)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose]
noncomputable def circleDiagRep : ContRepresentation ℂ Circle (EuclideanSpace ℂ (Fin 2)) :=
  .ofMonoidHom
    { toFun z :=
        (z : ℂ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
            (EuclideanSpace.single 0 1) +
          ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
            (EuclideanSpace.single 1 1)
      map_one' := by ext v i; fin_cases i <;> simp
      map_mul' z w := by
        ext v i; fin_cases i
        · simp [ContinuousLinearMap.mul_def]; ring
        · simp [ContinuousLinearMap.mul_def] }

/-- Definitional unfolding of `PaperLib.ContRepresentation.circleDiagRep`. -/
lemma circleDiagRep_def (z : Circle) :
    circleDiagRep z =
      (z : ℂ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
          (EuclideanSpace.single 0 1) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
          (EuclideanSpace.single 1 1) :=
  rfl

@[simp, grind =]
lemma circleDiagRep_apply_zero (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    circleDiagRep z v 0 = (z : ℂ) * v 0 := by rw [circleDiagRep_def]; simp

@[simp, grind =]
lemma circleDiagRep_apply_one (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    circleDiagRep z v 1 = v 1 := by rw [circleDiagRep_def]; simp

/-- `circleDiagRep` is operator-norm continuous on `Circle`. -/
theorem continuous_circleDiagRep : Continuous circleDiagRep :=
  ((continuous_subtypeVal.smul continuous_const).add continuous_const).congr
    fun z ↦ (circleDiagRep_def z).symm

/-- Non-orthogonal upper-triangular shear `(v₀, v₁) ↦ (v₀ + v₁, v₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
@[expose]
noncomputable def shearEquivFinTwo :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℂ _ +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single 0 1))
    (ContinuousLinearMap.id ℂ _ -
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single 0 1))
    (by ext v i; fin_cases i <;> simp)
    (by ext v i; fin_cases i <;> simp)

/-- Definitional unfolding of `PaperLib.ContRepresentation.shearEquivFinTwo` on vectors. -/
lemma shearEquivFinTwo_def (v : EuclideanSpace ℂ (Fin 2)) :
    shearEquivFinTwo v = v + v 1 • EuclideanSpace.single 0 1 :=
  rfl

@[simp, grind =]
lemma shearEquivFinTwo_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    shearEquivFinTwo v 0 = v 0 + v 1 := by simp [shearEquivFinTwo_def]

@[simp, grind =]
lemma shearEquivFinTwo_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    shearEquivFinTwo v 1 = v 1 := by simp [shearEquivFinTwo_def]

@[simp, grind =]
lemma shearEquivFinTwo_symm_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    shearEquivFinTwo.symm v 0 = v 0 - v 1 := by
  change (v - v 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 = v 0 - v 1; simp

@[simp, grind =]
lemma shearEquivFinTwo_symm_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    shearEquivFinTwo.symm v 1 = v 1 := by
  change (v - v 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = v 1; simp

/-- Concrete bounded non-unitary `Circle` representation on `EuclideanSpace ℂ (Fin 2)` obtained by
conjugating `circleDiagRep` with `shearEquivFinTwo`. -/
@[expose]
noncomputable def circleShearRep : ContRepresentation ℂ Circle (EuclideanSpace ℂ (Fin 2)) :=
  ContinuousLinearEquiv.congr shearEquivFinTwo circleDiagRep

/-- Definitional unfolding of `PaperLib.ContRepresentation.circleShearRep`. -/
lemma circleShearRep_def :
    circleShearRep = ContinuousLinearEquiv.congr shearEquivFinTwo circleDiagRep :=
  rfl

@[simp, grind =]
lemma circleShearRep_apply_zero (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    circleShearRep z v 0 = (z : ℂ) * (v 0 - v 1) + v 1 := by
  rw [circleShearRep_def, ContinuousLinearEquiv.congr_apply]; simp

@[simp, grind =]
lemma circleShearRep_apply_one (z : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    circleShearRep z v 1 = v 1 := by
  rw [circleShearRep_def, ContinuousLinearEquiv.congr_apply]; simp

/-- `circleShearRep` is strongly continuous on `Circle × EuclideanSpace ℂ (Fin 2)`. -/
theorem isJointlyContinuous_circleShearRep : circleShearRep.IsJointlyContinuous :=
  (IsJointlyContinuous.of_continuous continuous_circleDiagRep).congr shearEquivFinTwo

/-- Positive non-vacuity witness: `circleShearRep` is genuinely *not* unitary with respect to the
standard inner product on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isUnitary_circleShearRep : ¬ circleShearRep.IsUnitary := by
  intro hunit
  have h := hunit.inner_map_map (-1 : Circle) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp at h

/-- The canonical Hilbert-space unitarization of `circleShearRep` produced by `unitarizeEquiv`. -/
@[expose]
noncomputable def unitarizedCircleShearRep :
    ContRepresentation ℂ Circle (EuclideanSpace ℂ (Fin 2)) :=
  ContinuousLinearEquiv.congr
    (unitarizeEquiv circleShearRep isJointlyContinuous_circleShearRep.continuous_apply)
    circleShearRep

/-- Definitional unfolding of `PaperLib.ContRepresentation.unitarizedCircleShearRep`. -/
lemma unitarizedCircleShearRep_def :
    unitarizedCircleShearRep =
      ContinuousLinearEquiv.congr
        (unitarizeEquiv circleShearRep isJointlyContinuous_circleShearRep.continuous_apply)
        circleShearRep :=
  rfl

/-- `unitarizedCircleShearRep` is unitary on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnitary_unitarizedCircleShearRep : unitarizedCircleShearRep.IsUnitary :=
  isUnitary_congr_unitarizeEquiv circleShearRep
    isJointlyContinuous_circleShearRep.continuous_apply

/-- Non-degeneracy witness: `unitarizedCircleShearRep` acts non-trivially at `-1 : Circle` and is
continuously linearly equivalent to the non-unitary `circleShearRep`. -/
theorem unitarizedCircleShearRep_neg_one_ne_one :
    unitarizedCircleShearRep (-1 : Circle) ≠ 1 ∧
      Nonempty (circleShearRep.Equiv unitarizedCircleShearRep) := by
  refine ⟨fun h1 ↦ ?_, ⟨circleShearRep.congrEquiv _⟩⟩
  let u := unitarizeEquiv circleShearRep isJointlyContinuous_circleShearRep.continuous_apply
  have hcongr : circleShearRep (-1 : Circle) = 1 := by
    ext v i
    have hv := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      L (u v)) h1
    rw [unitarizedCircleShearRep_def] at hv
    change ContinuousLinearEquiv.congr u circleShearRep (-1 : Circle) (u v) = u v at hv
    rw [ContinuousLinearEquiv.congr_apply, u.symm_apply_apply] at hv
    exact congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i) (u.injective hv)
  have heval := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    L (EuclideanSpace.single 0 1) 0) hcongr
  simp at heval
  norm_num at heval

end CircleShearWitness

end PaperLib.ContRepresentation

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section NonNormalSimilarityCounterexample

/-- Strictly upper-triangular nilpotent operator `[[0, c], [0, 0]]` on
`EuclideanSpace ℂ (Fin 2)`, sending `v` to `(c * v 1) • e₀`. -/
@[expose]
noncomputable def upperNilpotentFinTwo (c : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
    (c • EuclideanSpace.single (0 : Fin 2) (1 : ℂ))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.upperNilpotentFinTwo`. -/
lemma upperNilpotentFinTwo_def (c : ℂ) :
    upperNilpotentFinTwo c =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
        (c • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) :=
  rfl

@[simp, grind =]
lemma upperNilpotentFinTwo_apply (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    upperNilpotentFinTwo c v = (v 1 * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  rw [upperNilpotentFinTwo_def, ContinuousLinearMap.smulRight_apply, smul_smul]; rfl

/-- `upperNilpotentFinTwo 1` (`[[0, 1], [0, 0]]`) is *not* normal (`¬ IsStarNormal`). -/
theorem not_isStarNormal_upperNilpotentFinTwo_one :
    ¬ IsStarNormal (upperNilpotentFinTwo 1) := by
  intro hnorm
  let T := upperNilpotentFinTwo 1
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hTe₀ : T e₀ = 0 := by simp [T, e₀]
  have hTe₁ : T e₁ = e₀ := by simp [T, e₀, e₁]
  have hcomm := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    ⟪L e₀, e₀⟫_ℂ) hnorm.star_comm_self.eq
  simp only [mul_def, comp_apply, star_eq_adjoint] at hcomm
  rw [show T.adjoint (T e₀) = 0 by rw [hTe₀, map_zero], inner_zero_left,
    ← adjoint_inner_right] at hcomm
  have hzero : T.adjoint e₀ = 0 := inner_self_eq_zero.mp hcomm.symm
  have h1 : ⟪T.adjoint e₀, e₁⟫_ℂ = 1 := by
    rw [adjoint_inner_left, hTe₁, EuclideanSpace.inner_single_right]; simp [e₀]
  rw [hzero, inner_zero_left] at h1
  exact zero_ne_one h1

/-- Invertible diagonal scaling `(v₀, v₁) ↦ (2 * v₀, v₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose]
noncomputable def diagScaleTwoEquivFinTwo :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((2 : ℂ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
        (EuclideanSpace.single 0 1) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.single 1 1))
    ((2⁻¹ : ℂ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
        (EuclideanSpace.single 0 1) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.single 1 1))
    (by ext v i; fin_cases i <;> simp)
    (by ext v i; fin_cases i <;> simp)

/-- Definitional evaluation of `diagScaleTwoEquivFinTwo`. -/
lemma diagScaleTwoEquivFinTwo_def (v : EuclideanSpace ℂ (Fin 2)) :
    diagScaleTwoEquivFinTwo v =
      (2 * v 0) • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [diagScaleTwoEquivFinTwo, mul_comm]

@[simp, grind =]
lemma diagScaleTwoEquivFinTwo_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    diagScaleTwoEquivFinTwo v 0 = 2 * v 0 := by rw [diagScaleTwoEquivFinTwo_def]; simp

@[simp, grind =]
lemma diagScaleTwoEquivFinTwo_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    diagScaleTwoEquivFinTwo v 1 = v 1 := by rw [diagScaleTwoEquivFinTwo_def]; simp

/-- `upperNilpotentFinTwo 1` (`[[0, 1], [0, 0]]`) and `upperNilpotentFinTwo 2` (`[[0, 2], [0, 0]]`)
are boundedly similar via `diagScaleTwoEquivFinTwo`. -/
theorem similar_upperNilpotentFinTwo_one_two :
    diagScaleTwoEquivFinTwo.toContinuousLinearMap ∘L upperNilpotentFinTwo 1 =
      upperNilpotentFinTwo 2 ∘L diagScaleTwoEquivFinTwo.toContinuousLinearMap := by
  ext v i; fin_cases i <;> simp [mul_comm]

/-- `upperNilpotentFinTwo 1` (`[[0, 1], [0, 0]]`) and `upperNilpotentFinTwo 2` (`[[0, 2], [0, 0]]`)
are *not* unitarily equivalent on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_exists_unitaryEquiv_upperNilpotentFinTwo_one_two :
    ¬ ∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L upperNilpotentFinTwo 1 =
        upperNilpotentFinTwo 2 ∘L
          (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rintro ⟨U, hU⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let x : EuclideanSpace ℂ (Fin 2) := U.symm e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx_norm : ‖x‖ = 1 := by simp [x, e₁]
  have heq : U (upperNilpotentFinTwo 1 x) = upperNilpotentFinTwo 2 e₁ := by
    have h := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ L x) hU
    simpa [x] using h
  have hnorm_rhs : ‖upperNilpotentFinTwo 2 e₁‖ = 2 := by
    rw [upperNilpotentFinTwo_apply, show e₁ 1 = 1 by simp [e₁], one_mul, norm_smul, he₀_norm]
    norm_num
  have hnorm_lhs : ‖U (upperNilpotentFinTwo 1 x)‖ ≤ 1 := by
    rw [U.norm_map, upperNilpotentFinTwo_apply, mul_one, norm_smul, he₀_norm, mul_one]
    exact (PiLp.norm_apply_le x 1).trans_eq hx_norm
  linarith [heq ▸ hnorm_lhs]

/-- **Sharpness of `IsStarNormal` in `exists_unitaryEquiv_of_similar_isStarNormal_tuple`**:
on `EuclideanSpace ℂ (Fin 2)`, `upperNilpotentFinTwo 1` and `upperNilpotentFinTwo 2` are
boundedly similar via `diagScaleTwoEquivFinTwo`, yet no unitary equivalence intertwines them
because normality fails. -/
theorem similar_and_not_unitaryEquiv_upperNilpotentFinTwo :
    ¬ IsStarNormal (upperNilpotentFinTwo 1) ∧
      (∃ X : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
        X.toContinuousLinearMap ∘L upperNilpotentFinTwo 1 =
          upperNilpotentFinTwo 2 ∘L X.toContinuousLinearMap) ∧
      ¬ ∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
        (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L upperNilpotentFinTwo 1 =
          upperNilpotentFinTwo 2 ∘L
            (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨not_isStarNormal_upperNilpotentFinTwo_one,
    ⟨diagScaleTwoEquivFinTwo, similar_upperNilpotentFinTwo_one_two⟩,
    not_exists_unitaryEquiv_upperNilpotentFinTwo_one_two⟩

end NonNormalSimilarityCounterexample

end PaperLib.ContinuousLinearMap
