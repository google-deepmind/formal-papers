module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.Finsupp.Defs
public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Lp.Reflexive
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Factors of the Identity, Factorization Property, and Strategically Reproducible Bases

This module develops the operator-factorization and strategic-reproducibility framework for
Schauder bases in Banach spaces:
1. Factors of the identity (`ContinuousLinearMap.IsFactorOfId`, `IsKFactorOfId`),
   `NormedSpace.HasPrimaryFactorizationProperty`, isomorphism invariance, Banach-adjoint duality,
   and quantitative Neumann-series perturbation stability.
2. Large-diagonal operators (`GeneralSchauderBasis.HasLargeDiagonal`), the factorization property
   of Schauder bases (`GeneralSchauderBasis.HasFactorizationProperty`), equivalence invariance,
   and reflexive duality (`SchauderBasis.hasFactorizationProperty_dualBasis_iff`).
3. Impartial `C`-equivalence (`NormedSpace.AreImpartiallyEquivalent`) and bounded linear extension
   (`GeneralSchauderBasis.extendOfImpartiallyEquivalent`) of operator norm at most `√C`.
4. Strategic reproducibility (`UnconditionalSchauderBasis.IsStrategicallyReproducible`) and the
   Lechner–Motakis–Müller–Schlumprecht theorem (*Israel J. Math.* 238 (2020), Theorem 3.12):
   every strategically reproducible unconditional shrinking Schauder basis of a real Banach space
   has the factorization property.
5. Concrete witnesses on `ℓ^p(ℕ, ℝ)` (`1 < p < ∞`) and `ℓ^2(ℕ, ℝ)` (with dual basis).

## Main declarations

- `ContinuousLinearMap.IsFactorOfId`, `ContinuousLinearMap.IsKFactorOfId`,
  `ContinuousLinearMap.isKFactorOfId_of_norm_comp_sub_id_le`,
  `ContinuousLinearMap.isKFactorOfId_of_norm_comp_sub_id_lt`,
  `ContinuousLinearMap.isFactorOfId_of_norm_comp_sub_id_lt_one`,
  `ContinuousLinearMap.isFactorOfId_precomp_iff`
- `NormedSpace.HasPrimaryFactorizationProperty`,
  `NormedSpace.HasPrimaryFactorizationProperty.of_continuousLinearEquiv`,
  `NormedSpace.hasPrimaryFactorizationProperty_congr`,
  `NormedSpace.hasPrimaryFactorizationProperty_self`
- `GeneralSchauderBasis.HasLargeDiagonal`, `GeneralSchauderBasis.hasLargeDiagonal_iff_iInf_pos`,
  `GeneralSchauderBasis.HasFactorizationProperty`,
  `GeneralSchauderBasis.hasFactorizationProperty_map_iff`,
  `GeneralSchauderBasis.hasFactorizationProperty_congr_of_isEquivalent`,
  `UnconditionalSchauderBasis.hasFactorizationProperty_toSchauderBasis_iff`,
  `SchauderBasis.hasFactorizationProperty_dualBasis_iff`
- `NormedSpace.AreImpartiallyEquivalent`, `NormedSpace.AreImpartiallyEquivalent.refl`,
  `NormedSpace.AreImpartiallyEquivalent.mono`, `NormedSpace.AreImpartiallyEquivalent.symm`,
  `NormedSpace.AreImpartiallyEquivalent.trans`, `NormedSpace.areImpartiallyEquivalent_iff_fin`,
  `GeneralSchauderBasis.extendOfImpartiallyEquivalent`,
  `GeneralSchauderBasis.norm_extendOfImpartiallyEquivalent_le`,
  `GeneralSchauderBasis.inv_sqrt_mul_norm_le_extendOfImpartiallyEquivalent`
- `UnconditionalSchauderBasis.IsStrategicallyReproducible`,
  `UnconditionalSchauderBasis.hasFactorizationProperty_of_isStrategicallyReproducible`
- `lp.isStrategicallyReproducible_unconditionalBasis`,
  `lp.hasFactorizationProperty_unconditionalBasis`,
  `lp.isStrategicallyReproducible_unconditionalBasis_two`,
  `lp.hasFactorizationProperty_unconditionalBasis_two`,
  `lp.hasFactorizationProperty_dualBasis_unconditionalBasis_two`

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Part 1: Factors of the identity and the primary factorization property -/

namespace ContinuousLinearMap

section Topological

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X]
  [AddCommMonoid Y] [TopologicalSpace Y] [Module 𝕜 Y]

/-- A continuous linear operator `T : X →L[𝕜] X` is a **factor of the identity** if there exist
continuous linear operators `A, B : X →L[𝕜] X` with `A ∘ T ∘ B = id`. -/
def IsFactorOfId (T : X →L[𝕜] X) : Prop :=
  ∃ A B : X →L[𝕜] X, A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X

/-- Defining formula for `ContinuousLinearMap.IsFactorOfId`. -/
theorem isFactorOfId_def (T : X →L[𝕜] X) :
    T.IsFactorOfId = (∃ A B : X →L[𝕜] X, A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X) := (rfl)

/-- Equivalence characterization of `ContinuousLinearMap.IsFactorOfId`. -/
@[simp, grind =]
theorem isFactorOfId_iff (T : X →L[𝕜] X) :
    T.IsFactorOfId ↔ ∃ A B : X →L[𝕜] X, A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X := Iff.rfl

/-- The identity operator is a factor of the identity. -/
theorem isFactorOfId_id : (ContinuousLinearMap.id 𝕜 X).IsFactorOfId :=
  ⟨ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id 𝕜 X, by simp⟩

/-- Every invertible continuous linear operator is a factor of the identity. -/
theorem IsFactorOfId.of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) : T.IsFactorOfId := by
  obtain ⟨u, rfl⟩ := hT
  exact ⟨u.inv, ContinuousLinearMap.id 𝕜 X, by rw [comp_id]; exact u.inv_mul⟩

/-- The zero operator on a nontrivial space is not a factor of the identity. -/
theorem not_isFactorOfId_zero [Nontrivial X] : ¬ (0 : X →L[𝕜] X).IsFactorOfId := by
  rintro ⟨A, B, hAB⟩; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h := DFunLike.congr_fun hAB x; simp at h; exact hx h.symm

/-- Conjugation by a continuous linear equivalence preserves being a factor of the identity. -/
theorem IsFactorOfId.conj {T : X →L[𝕜] X} (hT : T.IsFactorOfId) (e : X ≃L[𝕜] Y) :
    ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))).IsFactorOfId := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨(e : X →L[𝕜] Y).comp (A.comp (e.symm : Y →L[𝕜] X)),
    (e : X →L[𝕜] Y).comp (B.comp (e.symm : Y →L[𝕜] X)), ?_⟩
  ext y; have h := DFunLike.congr_fun hAB (e.symm y)
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, id_apply] at h ⊢
  rw [e.symm_apply_apply, e.symm_apply_apply, h, e.apply_symm_apply]

/-- An operator is a factor of the identity if and only if its conjugate by a continuous linear
equivalence is a factor of the identity. -/
theorem isFactorOfId_conj_iff (T : X →L[𝕜] X) (e : X ≃L[𝕜] Y) :
    ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))).IsFactorOfId ↔ T.IsFactorOfId := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have heq : (e.symm : Y →L[𝕜] X).comp
      (((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))).comp (e : X →L[𝕜] Y)) = T := by
    ext x; simp
  simpa only [ContinuousLinearEquiv.symm_symm, heq] using h'

end Topological

section Precomp

variable {𝕜 X : Type*} [NormedField 𝕜]
  [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]

/-- The Banach adjoint of a factor of the identity is a factor of the identity on the strong
dual. -/
theorem IsFactorOfId.precomp {T : X →L[𝕜] X} (hT : T.IsFactorOfId) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).IsFactorOfId := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨ContinuousLinearMap.precomp 𝕜 B, ContinuousLinearMap.precomp 𝕜 A, ?_⟩
  rw [← ContinuousLinearMap.precomp_comp, ← ContinuousLinearMap.precomp_comp,
    ContinuousLinearMap.comp_assoc, hAB, ContinuousLinearMap.precomp_id]

end Precomp

section Quantitative

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator `T : X →L[𝕜] X` is a **`K`-factor of the identity** if there
exist `A, B : X →L[𝕜] X` with `‖A‖ * ‖B‖ ≤ K` and `A ∘ T ∘ B = id`. -/
def IsKFactorOfId (K : ℝ) (T : X →L[𝕜] X) : Prop :=
  ∃ A B : X →L[𝕜] X, ‖A‖ * ‖B‖ ≤ K ∧ A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X

/-- Defining formula for `ContinuousLinearMap.IsKFactorOfId`. -/
theorem isKFactorOfId_def (K : ℝ) (T : X →L[𝕜] X) :
    T.IsKFactorOfId K =
      (∃ A B : X →L[𝕜] X, ‖A‖ * ‖B‖ ≤ K ∧ A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X) :=
  (rfl)

/-- Equivalence characterization of `ContinuousLinearMap.IsKFactorOfId`. -/
@[simp, grind =]
theorem isKFactorOfId_iff (K : ℝ) (T : X →L[𝕜] X) :
    T.IsKFactorOfId K ↔
      ∃ A B : X →L[𝕜] X, ‖A‖ * ‖B‖ ≤ K ∧ A.comp (T.comp B) = ContinuousLinearMap.id 𝕜 X :=
  Iff.rfl

/-- Every `K`-factor of the identity is a factor of the identity. -/
theorem IsKFactorOfId.isFactorOfId {K : ℝ} {T : X →L[𝕜] X} (h : T.IsKFactorOfId K) :
    T.IsFactorOfId :=
  let ⟨A, B, _, hAB⟩ := h; ⟨A, B, hAB⟩

/-- Monotonicity of `IsKFactorOfId` in the factorization constant `K`. -/
theorem IsKFactorOfId.mono {K₁ K₂ : ℝ} {T : X →L[𝕜] X} (h : T.IsKFactorOfId K₁)
    (hK : K₁ ≤ K₂) : T.IsKFactorOfId K₂ :=
  let ⟨A, B, hnorm, hAB⟩ := h; ⟨A, B, hnorm.trans hK, hAB⟩

/-- The identity operator is a `1`-factor of the identity. -/
theorem isKFactorOfId_id : (ContinuousLinearMap.id 𝕜 X).IsKFactorOfId 1 := by
  refine ⟨ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id 𝕜 X, ?_, by simp⟩
  have h1 : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1 := norm_id_le
  nlinarith [norm_nonneg (ContinuousLinearMap.id 𝕜 X)]

end Quantitative

section QuantitativeDual

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Over `ℝ` or `ℂ`, taking the Banach adjoint preserves being a `K`-factor of the identity. -/
theorem IsKFactorOfId.precomp {K : ℝ} {T : X →L[𝕜] X} (hT : T.IsKFactorOfId K) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).IsKFactorOfId K := by
  obtain ⟨A, B, hnorm, hAB⟩ := hT
  refine ⟨ContinuousLinearMap.precomp 𝕜 B, ContinuousLinearMap.precomp 𝕜 A, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.norm_precomp, mul_comm] using hnorm
  · rw [← ContinuousLinearMap.precomp_comp, ← ContinuousLinearMap.precomp_comp,
      ContinuousLinearMap.comp_assoc, hAB, ContinuousLinearMap.precomp_id]

end QuantitativeDual

section Perturbation

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Quantitative Neumann-series perturbation lemma.** If `‖A ∘ T ∘ B - id‖ ≤ ε` with `ε < 1`
in a Banach space, then `T` is a `(‖A‖ * ‖B‖ / (1 - ε))`-factor of the identity. -/
theorem isKFactorOfId_of_norm_comp_sub_id_le {T A B : X →L[𝕜] X} {ε : ℝ}
    (hε : ε < 1) (h : ‖A.comp (T.comp B) - ContinuousLinearMap.id 𝕜 X‖ ≤ ε) :
    T.IsKFactorOfId (‖A‖ * ‖B‖ / (1 - ε)) := by
  let R : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - A.comp (T.comp B)
  have hR_le : ‖R‖ ≤ ε := by simpa only [R, norm_sub_rev] using h
  have hR_lt : ‖R‖ < 1 := lt_of_le_of_lt hR_le hε
  let u : (X →L[𝕜] X)ˣ := Units.oneSub R hR_lt
  have hu_val : (u : X →L[𝕜] X) = A.comp (T.comp B) := by
    change (1 : X →L[𝕜] X) - R = A.comp (T.comp B); simp [R, ContinuousLinearMap.one_def]
  have hu_inv_norm : ‖(↑u⁻¹ : X →L[𝕜] X)‖ ≤ (1 - ε)⁻¹ := by
    change ‖∑' n : ℕ, R ^ n‖ ≤ (1 - ε)⁻¹
    have hgeom := tsum_geometric_le_of_norm_lt_one R hR_lt
    have h1 : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.one_def] using
        ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X)
    have hinv : (1 - ‖R‖)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (sub_pos.mpr hε) (sub_le_sub_left hR_le 1)
    linarith
  refine ⟨(↑u⁻¹ : X →L[𝕜] X).comp A, B, ?_, ?_⟩
  · calc ‖(↑u⁻¹ : X →L[𝕜] X).comp A‖ * ‖B‖
        ≤ (‖(↑u⁻¹ : X →L[𝕜] X)‖ * ‖A‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg B)
      _ = ‖(↑u⁻¹ : X →L[𝕜] X)‖ * (‖A‖ * ‖B‖) := mul_assoc _ _ _
      _ ≤ (1 - ε)⁻¹ * (‖A‖ * ‖B‖) :=
          mul_le_mul_of_nonneg_right hu_inv_norm (mul_nonneg (norm_nonneg A) (norm_nonneg B))
      _ = ‖A‖ * ‖B‖ / (1 - ε) := by rw [div_eq_inv_mul]
  · calc ((↑u⁻¹ : X →L[𝕜] X).comp A).comp (T.comp B)
        = (↑u⁻¹ : X →L[𝕜] X).comp (A.comp (T.comp B)) := by rw [comp_assoc]
      _ = (↑u⁻¹ : X →L[𝕜] X) * (u : X →L[𝕜] X) := by rw [← hu_val]; rfl
      _ = ContinuousLinearMap.id 𝕜 X := by simpa only [ContinuousLinearMap.one_def] using u.inv_mul

/-- Strict-inequality form of the quantitative Neumann-series perturbation lemma. -/
theorem isKFactorOfId_of_norm_comp_sub_id_lt {T A B : X →L[𝕜] X} {ε : ℝ}
    (hε : ε < 1) (h : ‖A.comp (T.comp B) - ContinuousLinearMap.id 𝕜 X‖ < ε) :
    T.IsKFactorOfId (‖A‖ * ‖B‖ / (1 - ε)) :=
  isKFactorOfId_of_norm_comp_sub_id_le hε h.le

/-- Qualitative Neumann-series perturbation criterion: if `‖A ∘ T ∘ B - id‖ < 1` in a Banach space,
then `T` is a factor of the identity. -/
theorem isFactorOfId_of_norm_comp_sub_id_lt_one {T A B : X →L[𝕜] X}
    (h : ‖A.comp (T.comp B) - ContinuousLinearMap.id 𝕜 X‖ < 1) :
    T.IsFactorOfId :=
  (isKFactorOfId_of_norm_comp_sub_id_le h le_rfl).isFactorOfId

end Perturbation

section ReflexivePrecomp

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a reflexive Banach space over `ℝ` or `ℂ`, an operator `T` is a factor of the identity if
and only if its Banach adjoint `precomp 𝕜 T` is a factor of the identity on the strong dual. -/
theorem isFactorOfId_precomp_iff (hX : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (T : X →L[𝕜] X) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).IsFactorOfId ↔
      T.IsFactorOfId := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ hT.precomp⟩
  let J : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  have hTT : ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) =
      (J.toContinuousLinearEquiv : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)).comp
        (T.comp (J.toContinuousLinearEquiv.symm : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X)) := by
    ext Φ f
    obtain ⟨x, rfl⟩ := hX Φ
    have hx : J.toContinuousLinearEquiv.symm (NormedSpace.inclusionInDoubleDual 𝕜 X x) = x :=
      J.symm_apply_apply x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, hx, precomp_apply]; rfl
  exact (isFactorOfId_conj_iff T J.toContinuousLinearEquiv).mp (hTT ▸ hT.precomp)

end ReflexivePrecomp

end ContinuousLinearMap

namespace NormedSpace

section PrimaryFactorization

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A seminormed space `X` over `𝕜` has the **primary factorization property** if for every
continuous linear operator `T : X →L[𝕜] X`, either `T` or `id - T` is a factor of the identity. -/
def HasPrimaryFactorizationProperty : Prop :=
  ∀ T : X →L[𝕜] X, T.IsFactorOfId ∨ (ContinuousLinearMap.id 𝕜 X - T).IsFactorOfId

end PrimaryFactorization

section PrimaryFactorizationAPI

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Defining formula for `NormedSpace.HasPrimaryFactorizationProperty`. -/
theorem hasPrimaryFactorizationProperty_def :
    HasPrimaryFactorizationProperty 𝕜 X =
      ∀ T : X →L[𝕜] X, T.IsFactorOfId ∨ (ContinuousLinearMap.id 𝕜 X - T).IsFactorOfId :=
  (rfl)

/-- Equivalence characterization of `NormedSpace.HasPrimaryFactorizationProperty`. -/
@[simp, grind =]
theorem hasPrimaryFactorizationProperty_iff :
    HasPrimaryFactorizationProperty 𝕜 X ↔
      ∀ T : X →L[𝕜] X, T.IsFactorOfId ∨ (ContinuousLinearMap.id 𝕜 X - T).IsFactorOfId :=
  Iff.rfl

/-- The primary factorization property transfers across topological linear equivalences. -/
theorem HasPrimaryFactorizationProperty.of_continuousLinearEquiv
    (hX : HasPrimaryFactorizationProperty 𝕜 X) (e : X ≃L[𝕜] Y) :
    HasPrimaryFactorizationProperty 𝕜 Y := by
  intro S
  let T : X →L[𝕜] X := (e.symm : Y →L[𝕜] X).comp (S.comp (e : X →L[𝕜] Y))
  have hS : S = (e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X)) := by ext y; simp [T]
  have hidS : ContinuousLinearMap.id 𝕜 Y - S =
      (e : X →L[𝕜] Y).comp
        ((ContinuousLinearMap.id 𝕜 X - T).comp (e.symm : Y →L[𝕜] X)) := by ext y; simp [T]
  rcases hX T with hT | hT
  · exact Or.inl (hS ▸ hT.conj e)
  · exact Or.inr (hidS ▸ hT.conj e)

/-- The primary factorization property is invariant under topological linear equivalences. -/
theorem hasPrimaryFactorizationProperty_congr (e : X ≃L[𝕜] Y) :
    HasPrimaryFactorizationProperty 𝕜 X ↔ HasPrimaryFactorizationProperty 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every one-dimensional scalar field `𝕜` over itself has the primary factorization property. -/
theorem hasPrimaryFactorizationProperty_self : HasPrimaryFactorizationProperty 𝕜 𝕜 := by
  intro T
  by_cases h0 : T 1 = 0
  · refine Or.inr ⟨ContinuousLinearMap.id 𝕜 𝕜, ContinuousLinearMap.id 𝕜 𝕜, ?_⟩
    ext; simp [h0]
  · refine Or.inl ⟨(T 1)⁻¹ • ContinuousLinearMap.id 𝕜 𝕜, ContinuousLinearMap.id 𝕜 𝕜, ?_⟩
    ext; simp [inv_mul_cancel₀ h0]

end PrimaryFactorizationAPI

end NormedSpace

/-! ### Part 2: Large diagonal, factorization property of a Schauder basis, and duality -/

namespace GeneralSchauderBasis

section FactorizationProperty

variable {β 𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {L : SummationFilter β}

/-- An operator `T : X →L[𝕜] X` has **large diagonal** with respect to a generalized Schauder
basis `b` if there exists `δ > 0` such that `δ ≤ ‖b.coord i (T (b i))‖` for every `i`. -/
def HasLargeDiagonal (b : GeneralSchauderBasis β 𝕜 X L) (T : X →L[𝕜] X) : Prop :=
  ∃ δ > 0, ∀ i, δ ≤ ‖b.coord i (T (b i))‖

/-- Defining formula for `GeneralSchauderBasis.HasLargeDiagonal`. -/
theorem hasLargeDiagonal_def (b : GeneralSchauderBasis β 𝕜 X L) (T : X →L[𝕜] X) :
    b.HasLargeDiagonal T = (∃ δ > 0, ∀ i, δ ≤ ‖b.coord i (T (b i))‖) := (rfl)

/-- Equivalence characterization of `GeneralSchauderBasis.HasLargeDiagonal`. -/
@[simp, grind =]
theorem hasLargeDiagonal_iff (b : GeneralSchauderBasis β 𝕜 X L) (T : X →L[𝕜] X) :
    b.HasLargeDiagonal T ↔ ∃ δ > 0, ∀ i, δ ≤ ‖b.coord i (T (b i))‖ := Iff.rfl

/-- On a nonempty index type, having large diagonal is equivalent to strict positivity of the
infimum `⨅ i, ‖b.coord i (T (b i))‖`. -/
theorem hasLargeDiagonal_iff_iInf_pos [Nonempty β] (b : GeneralSchauderBasis β 𝕜 X L)
    (T : X →L[𝕜] X) :
    b.HasLargeDiagonal T ↔ 0 < ⨅ i, ‖b.coord i (T (b i))‖ := by
  have hbdd : BddBelow (range fun i ↦ ‖b.coord i (T (b i))‖) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ lt_of_lt_of_le hδ (le_ciInf h),
    fun hpos ↦ ⟨⨅ i, ‖b.coord i (T (b i))‖, hpos, fun i ↦ ciInf_le hbdd i⟩⟩

/-- The identity operator has large diagonal with respect to every generalized Schauder basis. -/
theorem hasLargeDiagonal_id (b : GeneralSchauderBasis β 𝕜 X L) :
    b.HasLargeDiagonal (ContinuousLinearMap.id 𝕜 X) :=
  ⟨1, zero_lt_one, fun i ↦ by simp [b.ortho]⟩

/-- Transporting a basis along `e : X ≃L[𝕜] Y` preserves the large-diagonal condition under
conjugation of operators. -/
theorem hasLargeDiagonal_map_iff (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y)
    (T : X →L[𝕜] X) :
    (b.map e).HasLargeDiagonal
        ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))) ↔ b.HasLargeDiagonal T := by
  simp only [hasLargeDiagonal_iff, map_coord_apply, map_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

/-- A generalized Schauder basis `b` has the **factorization property** if every continuous linear
operator `T : X →L[𝕜] X` with large diagonal with respect to `b` is a factor of the identity. -/
def HasFactorizationProperty (b : GeneralSchauderBasis β 𝕜 X L) : Prop :=
  ∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.IsFactorOfId

/-- Defining formula for `GeneralSchauderBasis.HasFactorizationProperty`. -/
theorem hasFactorizationProperty_def (b : GeneralSchauderBasis β 𝕜 X L) :
    b.HasFactorizationProperty = (∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.IsFactorOfId) := (rfl)

/-- Equivalence characterization of `GeneralSchauderBasis.HasFactorizationProperty`. -/
@[simp, grind =]
theorem hasFactorizationProperty_iff (b : GeneralSchauderBasis β 𝕜 X L) :
    b.HasFactorizationProperty ↔ ∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.IsFactorOfId := Iff.rfl

/-- Transporting a generalized Schauder basis along a topological linear equivalence preserves the
factorization property. -/
theorem HasFactorizationProperty.map {b : GeneralSchauderBasis β 𝕜 X L}
    (hb : b.HasFactorizationProperty) (e : X ≃L[𝕜] Y) :
    (b.map e).HasFactorizationProperty := by
  intro S hS
  let T : X →L[𝕜] X := (e.symm : Y →L[𝕜] X).comp (S.comp (e : X →L[𝕜] Y))
  have hS_eq : S = (e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X)) := by ext y; simp [T]
  rw [hS_eq] at hS ⊢
  exact (hb T ((b.hasLargeDiagonal_map_iff e T).mp hS)).conj e

/-- The factorization property is invariant under transporting a basis along a topological linear
equivalence. -/
theorem hasFactorizationProperty_map_iff (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) :
    (b.map e).HasFactorizationProperty ↔ b.HasFactorizationProperty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  simpa only [map_map, ContinuousLinearEquiv.self_trans_symm, map_refl] using h.map e.symm

/-- Equivalent generalized Schauder bases (along a nontrivial summation filter) have the
factorization property simultaneously. -/
theorem hasFactorizationProperty_congr_of_isEquivalent [L.NeBot]
    {b₁ : GeneralSchauderBasis β 𝕜 X L} {b₂ : GeneralSchauderBasis β 𝕜 Y L}
    (h : b₁.IsEquivalent b₂) :
    b₁.HasFactorizationProperty ↔ b₂.HasFactorizationProperty := by
  rw [← h.map_equiv_eq, b₁.hasFactorizationProperty_map_iff h.equiv]

end FactorizationProperty

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Viewing an unconditional basis indexed by `ℕ` as a classical Schauder basis preserves the
large-diagonal predicate. -/
theorem hasLargeDiagonal_toSchauderBasis_iff (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (T : X →L[𝕜] X) :
    b.toSchauderBasis.HasLargeDiagonal T ↔ b.HasLargeDiagonal T := by
  simp only [GeneralSchauderBasis.hasLargeDiagonal_iff, toSchauderBasis_coord, coe_toSchauderBasis]

/-- Viewing an unconditional basis indexed by `ℕ` as a classical Schauder basis preserves the
factorization property. -/
theorem hasFactorizationProperty_toSchauderBasis_iff (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    b.toSchauderBasis.HasFactorizationProperty ↔ b.HasFactorizationProperty := by
  simp only [GeneralSchauderBasis.hasFactorizationProperty_iff,
    hasLargeDiagonal_toSchauderBasis_iff]

end UnconditionalSchauderBasis

namespace SchauderBasis

section DualFactorization

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- For a shrinking Schauder basis `b`, the Banach adjoint `precomp 𝕜 T` has large diagonal with
respect to the dual basis `hb.dualBasis` if and only if `T` has large diagonal with respect to
`b`. -/
theorem hasLargeDiagonal_dualBasis_precomp_iff {b : SchauderBasis 𝕜 X} (hb : b.IsShrinking)
    (T : X →L[𝕜] X) :
    hb.dualBasis.HasLargeDiagonal
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) ↔
      b.HasLargeDiagonal T := by
  simp only [GeneralSchauderBasis.hasLargeDiagonal_iff, IsShrinking.dualBasis_coord_apply,
    IsShrinking.dualBasis_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]

/-- **Reflexive duality of the factorization property.** In a reflexive Banach space over `ℝ` or
`ℂ`, a Schauder basis has the factorization property if and only if its biorthogonal dual basis
on the continuous dual has the factorization property. -/
theorem hasFactorizationProperty_dualBasis_iff (b : SchauderBasis 𝕜 X)
    (hX : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    b.HasFactorizationProperty ↔
      GeneralSchauderBasis.HasFactorizationProperty
        (b.isShrinking_of_surjective_inclusionInDoubleDual hX).dualBasis := by
  set hb := b.isShrinking_of_surjective_inclusionInDoubleDual hX
  let J : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  constructor
  · intro hfac S hS
    let T : X →L[𝕜] X :=
      (J.toContinuousLinearEquiv.symm : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X).comp
        ((ContinuousLinearMap.precomp 𝕜 S).comp
          (J.toContinuousLinearEquiv : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)))
    have hpre : ContinuousLinearMap.precomp 𝕜 T = S := by
      ext f x
      have hTJ : J (T x) = ContinuousLinearMap.precomp 𝕜 S (J x) :=
        J.apply_symm_apply (ContinuousLinearMap.precomp 𝕜 S (J x))
      calc
        ContinuousLinearMap.precomp 𝕜 T f x = (J (T x)) f := rfl
        _ = (ContinuousLinearMap.precomp 𝕜 S (J x)) f := by rw [hTJ]
        _ = S f x := rfl
    rw [← hpre] at hS ⊢
    exact (hfac T ((hasLargeDiagonal_dualBasis_precomp_iff hb T).mp hS)).precomp
  · intro hfacDual T hT
    exact (ContinuousLinearMap.isFactorOfId_precomp_iff hX T).mp
      (hfacDual _ ((hasLargeDiagonal_dualBasis_precomp_iff hb T).mpr hT))

end DualFactorization

end SchauderBasis

/-! ### Part 3: Impartial `C`-equivalence and bounded linear extension -/

section ImpartialEquivalence

namespace NormedSpace

/-- Two sequences `x : ℕ → X` and `y : ℕ → Y` in seminormed `𝕜`-modules are **impartially
`C`-equivalent** (`C ≥ 1`) if every finitely supported linear combination satisfies
`(√C)⁻¹ ‖∑ n, a n • y n‖ ≤ ‖∑ n, a n • x n‖ ≤ √C ‖∑ n, a n • y n‖`. -/
def AreImpartiallyEquivalent (𝕜 : Type*) {X Y : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (C : ℝ) (x : ℕ → X) (y : ℕ → Y) : Prop :=
  1 ≤ C ∧ ∀ a : ℕ →₀ 𝕜,
    (Real.sqrt C)⁻¹ * ‖a.sum fun n c ↦ c • y n‖ ≤ ‖a.sum fun n c ↦ c • x n‖ ∧
      ‖a.sum fun n c ↦ c • x n‖ ≤ Real.sqrt C * ‖a.sum fun n c ↦ c • y n‖

section ImpartialAPI

variable {𝕜 X Y Z : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup X] [Module 𝕜 X]
  [SeminormedAddCommGroup Y] [Module 𝕜 Y]
  [SeminormedAddCommGroup Z] [Module 𝕜 Z]

/-- Defining formula for `NormedSpace.AreImpartiallyEquivalent`. -/
theorem areImpartiallyEquivalent_def (C : ℝ) (x : ℕ → X) (y : ℕ → Y) :
    AreImpartiallyEquivalent 𝕜 C x y = (1 ≤ C ∧ ∀ a : ℕ →₀ 𝕜,
      (Real.sqrt C)⁻¹ * ‖a.sum fun n c ↦ c • y n‖ ≤ ‖a.sum fun n c ↦ c • x n‖ ∧
        ‖a.sum fun n c ↦ c • x n‖ ≤ Real.sqrt C * ‖a.sum fun n c ↦ c • y n‖) := (rfl)

/-- Equivalence characterization of `NormedSpace.AreImpartiallyEquivalent`. -/
@[simp, grind =]
theorem areImpartiallyEquivalent_iff (C : ℝ) (x : ℕ → X) (y : ℕ → Y) :
    AreImpartiallyEquivalent 𝕜 C x y ↔ 1 ≤ C ∧ ∀ a : ℕ →₀ 𝕜,
      (Real.sqrt C)⁻¹ * ‖a.sum fun n c ↦ c • y n‖ ≤ ‖a.sum fun n c ↦ c • x n‖ ∧
        ‖a.sum fun n c ↦ c • x n‖ ≤ Real.sqrt C * ‖a.sum fun n c ↦ c • y n‖ := Iff.rfl

/-- An impartial equivalence constant satisfies `1 ≤ C`. -/
theorem AreImpartiallyEquivalent.one_le {C : ℝ} {x : ℕ → X} {y : ℕ → Y}
    (h : AreImpartiallyEquivalent 𝕜 C x y) : 1 ≤ C := h.1

/-- Reflexivity of impartial equivalence (with constant `1`). -/
theorem AreImpartiallyEquivalent.refl (x : ℕ → X) : AreImpartiallyEquivalent 𝕜 1 x x :=
  ⟨le_rfl, fun _ ↦ by simp⟩

/-- Monotonicity of impartial equivalence in the constant `C`. -/
theorem AreImpartiallyEquivalent.mono {C₁ C₂ : ℝ} {x : ℕ → X} {y : ℕ → Y}
    (h : AreImpartiallyEquivalent 𝕜 C₁ x y) (hC : C₁ ≤ C₂) :
    AreImpartiallyEquivalent 𝕜 C₂ x y := by
  have h1 : 0 < Real.sqrt C₁ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one h.1)
  have hsq : Real.sqrt C₁ ≤ Real.sqrt C₂ := Real.sqrt_le_sqrt hC
  refine ⟨h.1.trans hC, fun a ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ h1 hsq) (norm_nonneg _)).trans (h.2 a).1
  · exact (h.2 a).2.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))

/-- Symmetry of impartial `C`-equivalence (with the exact same constant `C`). -/
theorem AreImpartiallyEquivalent.symm {C : ℝ} {x : ℕ → X} {y : ℕ → Y}
    (h : AreImpartiallyEquivalent 𝕜 C x y) : AreImpartiallyEquivalent 𝕜 C y x := by
  have hsq : 0 < Real.sqrt C := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one h.1)
  refine ⟨h.1, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hsq]; exact (h.2 a).2
  · rw [← inv_mul_le_iff₀ hsq]; exact (h.2 a).1

/-- Transitivity of impartial equivalence (multiplying constants). -/
theorem AreImpartiallyEquivalent.trans {C₁ C₂ : ℝ} {x : ℕ → X} {y : ℕ → Y} {z : ℕ → Z}
    (h₁₂ : AreImpartiallyEquivalent 𝕜 C₁ x y) (h₂₃ : AreImpartiallyEquivalent 𝕜 C₂ y z) :
    AreImpartiallyEquivalent 𝕜 (C₁ * C₂) x z := by
  have hC₁ : 0 ≤ C₁ := zero_le_one.trans h₁₂.1
  have hmul : Real.sqrt (C₁ * C₂) = Real.sqrt C₁ * Real.sqrt C₂ := Real.sqrt_mul hC₁ C₂
  refine ⟨by nlinarith [h₁₂.1, h₂₃.1], fun a ↦ ⟨?_, ?_⟩⟩
  · rw [hmul, mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h₂₃.2 a).1 (inv_nonneg.mpr (Real.sqrt_nonneg C₁))).trans
      (h₁₂.2 a).1
  · rw [hmul, mul_assoc]
    exact (h₁₂.2 a).2.trans (mul_le_mul_of_nonneg_left (h₂₃.2 a).2 (Real.sqrt_nonneg C₁))

/-- Single-term upper norm bound from impartial `C`-equivalence. -/
theorem AreImpartiallyEquivalent.norm_le {C : ℝ} {x : ℕ → X} {y : ℕ → Y}
    (h : AreImpartiallyEquivalent 𝕜 C x y) (k : ℕ) :
    ‖x k‖ ≤ Real.sqrt C * ‖y k‖ := by
  simpa [Finsupp.sum_single_index] using (h.2 (Finsupp.single k 1)).2

/-- Single-term lower norm bound from impartial `C`-equivalence. -/
theorem AreImpartiallyEquivalent.inv_sqrt_mul_norm_le {C : ℝ} {x : ℕ → X} {y : ℕ → Y}
    (h : AreImpartiallyEquivalent 𝕜 C x y) (k : ℕ) :
    (Real.sqrt C)⁻¹ * ‖y k‖ ≤ ‖x k‖ := by
  simpa [Finsupp.sum_single_index] using (h.2 (Finsupp.single k 1)).1

/-- Impartial `C`-equivalence can be checked on all finite tuples `a : Fin N → 𝕜`. -/
theorem areImpartiallyEquivalent_iff_fin (C : ℝ) (x : ℕ → X) (y : ℕ → Y) :
    AreImpartiallyEquivalent 𝕜 C x y ↔
      1 ≤ C ∧ ∀ (N : ℕ) (a : Fin N → 𝕜),
        (Real.sqrt C)⁻¹ * ‖∑ i : Fin N, a i • y i.val‖ ≤ ‖∑ i : Fin N, a i • x i.val‖ ∧
          ‖∑ i : Fin N, a i • x i.val‖ ≤ Real.sqrt C * ‖∑ i : Fin N, a i • y i.val‖ := by
  classical
  constructor
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun N a ↦ ?_⟩
    let f : ℕ →₀ 𝕜 := ∑ i : Fin N, Finsupp.single i.val (a i)
    have hsum_x : f.sum (fun n c ↦ c • x n) = ∑ i : Fin N, a i • x i.val := by
      rw [← Finsupp.linearCombination_apply (R := 𝕜) (v := x) f]
      simp only [f, map_sum, Finsupp.linearCombination_single]
    have hsum_y : f.sum (fun n c ↦ c • y n) = ∑ i : Fin N, a i • y i.val := by
      rw [← Finsupp.linearCombination_apply (R := 𝕜) (v := y) f]
      simp only [f, map_sum, Finsupp.linearCombination_single]
    simpa only [hsum_x, hsum_y] using h f
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun a ↦ ?_⟩
    let N : ℕ := a.support.sup id + 1
    have hsub : a.support ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    let c : Fin N → 𝕜 := fun i ↦ a i.val
    have hsum_x : a.sum (fun n r ↦ r • x n) = ∑ i : Fin N, c i • x i.val := by
      rw [Finsupp.sum, Finset.sum_subset hsub (fun n _ hn ↦ by
        simp [Finsupp.notMem_support_iff.mp hn]), ← Fin.sum_univ_eq_sum_range (fun n ↦ a n • x n) N]
    have hsum_y : a.sum (fun n r ↦ r • y n) = ∑ i : Fin N, c i • y i.val := by
      rw [Finsupp.sum, Finset.sum_subset hsub (fun n _ hn ↦ by
        simp [Finsupp.notMem_support_iff.mp hn]), ← Fin.sum_univ_eq_sum_range (fun n ↦ a n • y n) N]
    simpa only [hsum_x, hsum_y] using h N c

end ImpartialAPI

end NormedSpace

end ImpartialEquivalence

namespace GeneralSchauderBasis

section ImpartialExtension

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {L : SummationFilter ℕ}

/-- Bounded linear extension of an impartially `C`-equivalent sequence `v` along a generalized
Schauder basis `b` into a Banach space `Y`, sending `b n` to `v n` with operator norm at most
`√C`. -/
def extendOfImpartiallyEquivalent (b : GeneralSchauderBasis ℕ 𝕜 X L)
    {C : ℝ} {v : ℕ → Y} (_hv : NormedSpace.AreImpartiallyEquivalent 𝕜 C v b) : X →L[𝕜] Y :=
  (Finsupp.linearCombination 𝕜 v).extendOfNorm (Finsupp.linearCombination 𝕜 b)

private theorem denseRange_linearCombination [L.NeBot] (b : GeneralSchauderBasis ℕ 𝕜 X L) :
    DenseRange (Finsupp.linearCombination 𝕜 b) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  exact b.dense_span

/-- The extension `b.extendOfImpartiallyEquivalent hv` maps every basis vector `b n` to `v n`. -/
@[simp, grind =]
theorem extendOfImpartiallyEquivalent_apply [L.NeBot] (b : GeneralSchauderBasis ℕ 𝕜 X L)
    {C : ℝ} {v : ℕ → Y} (hv : NormedSpace.AreImpartiallyEquivalent 𝕜 C v b) (n : ℕ) :
    b.extendOfImpartiallyEquivalent hv (b n) = v n := by
  have hnorm : ∃ K, ∀ a : ℕ →₀ 𝕜,
      ‖Finsupp.linearCombination 𝕜 v a‖ ≤ K * ‖Finsupp.linearCombination 𝕜 b a‖ :=
    ⟨Real.sqrt C, fun a ↦ by simpa only [Finsupp.linearCombination_apply] using (hv.2 a).2⟩
  have h := LinearMap.extendOfNorm_eq b.denseRange_linearCombination hnorm (Finsupp.single n 1)
  simpa [extendOfImpartiallyEquivalent, Finsupp.linearCombination_single] using h

/-- The operator norm of `b.extendOfImpartiallyEquivalent hv` is at most `√C`. -/
theorem norm_extendOfImpartiallyEquivalent_le [L.NeBot] (b : GeneralSchauderBasis ℕ 𝕜 X L)
    {C : ℝ} {v : ℕ → Y} (hv : NormedSpace.AreImpartiallyEquivalent 𝕜 C v b) :
    ‖b.extendOfImpartiallyEquivalent hv‖ ≤ Real.sqrt C :=
  LinearMap.opNorm_extendOfNorm_le b.denseRange_linearCombination (Real.sqrt_nonneg C) fun a ↦ by
    simpa only [Finsupp.linearCombination_apply] using (hv.2 a).2

/-- The extension `b.extendOfImpartiallyEquivalent hv` is bounded below by `(√C)⁻¹`. -/
theorem inv_sqrt_mul_norm_le_extendOfImpartiallyEquivalent [L.NeBot]
    (b : GeneralSchauderBasis ℕ 𝕜 X L) {C : ℝ} {v : ℕ → Y}
    (hv : NormedSpace.AreImpartiallyEquivalent 𝕜 C v b) (x : X) :
    (Real.sqrt C)⁻¹ * ‖x‖ ≤ ‖b.extendOfImpartiallyEquivalent hv x‖ := by
  have hnorm : ∃ K, ∀ a : ℕ →₀ 𝕜,
      ‖Finsupp.linearCombination 𝕜 v a‖ ≤ K * ‖Finsupp.linearCombination 𝕜 b a‖ :=
    ⟨Real.sqrt C, fun a ↦ by simpa only [Finsupp.linearCombination_apply] using (hv.2 a).2⟩
  refine b.denseRange_linearCombination.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro _ ⟨a, rfl⟩
  rw [extendOfImpartiallyEquivalent, LinearMap.extendOfNorm_eq b.denseRange_linearCombination hnorm]
  simpa only [Finsupp.linearCombination_apply] using (hv.2 a).1

end ImpartialExtension

end GeneralSchauderBasis

/-! ### Part 4: Strategic reproducibility and the LMMS factorization theorem -/

namespace UnconditionalSchauderBasis

section StrategicReproducibilityDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An unconditional Schauder basis `b` of a real normed space `X` is **strategically
reproducible** if there exist `C ≥ 1` and a strategy `σ` for Player (II) in the two-player
reproducibility game such that for every infinite move sequence `n : ℕ → ℕ` of Player (I), the
resulting responses `(v k, vDual k) := σ k (fun i : Fin (k + 1) ↦ n i.1)` satisfy:
1. `v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))` and
   `vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))`,
2. `NormedSpace.AreImpartiallyEquivalent ℝ C v b`,
3. `NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord`, and
4. `vDual k (v l) = if k = l then 1 else 0` for all `k, l : ℕ`. -/
def IsStrategicallyReproducible (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  ∃ (C : ℝ) (σ : (k : ℕ) → (Fin (k + 1) → ℕ) → X × StrongDual ℝ X), 1 ≤ C ∧
    ∀ n : ℕ → ℕ,
      let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
      let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
      (∀ k, v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))) ∧
      (∀ k, vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))) ∧
      NormedSpace.AreImpartiallyEquivalent ℝ C v b ∧
      NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord ∧
      ∀ k l, vDual k (v l) = if k = l then 1 else 0

/-- Defining formula for `UnconditionalSchauderBasis.IsStrategicallyReproducible`. -/
theorem isStrategicallyReproducible_def (b : UnconditionalSchauderBasis ℕ ℝ X) :
    b.IsStrategicallyReproducible =
      (∃ (C : ℝ) (σ : (k : ℕ) → (Fin (k + 1) → ℕ) → X × StrongDual ℝ X), 1 ≤ C ∧
        ∀ n : ℕ → ℕ,
          let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
          let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
          (∀ k, v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))) ∧
          (∀ k, vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))) ∧
          NormedSpace.AreImpartiallyEquivalent ℝ C v b ∧
          NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord ∧
          ∀ k l, vDual k (v l) = if k = l then 1 else 0) := (rfl)

/-- Equivalence characterization of `UnconditionalSchauderBasis.IsStrategicallyReproducible`. -/
@[simp, grind =]
theorem isStrategicallyReproducible_iff (b : UnconditionalSchauderBasis ℕ ℝ X) :
    b.IsStrategicallyReproducible ↔
      ∃ (C : ℝ) (σ : (k : ℕ) → (Fin (k + 1) → ℕ) → X × StrongDual ℝ X), 1 ≤ C ∧
        ∀ n : ℕ → ℕ,
          let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
          let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
          (∀ k, v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))) ∧
          (∀ k, vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))) ∧
          NormedSpace.AreImpartiallyEquivalent ℝ C v b ∧
          NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord ∧
          ∀ k l, vDual k (v l) = if k = l then 1 else 0 := Iff.rfl

end StrategicReproducibilityDef

section LMMSProof

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem exists_Ico_sum_of_mem_span_Ici {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {g : ℕ → Y} {N : ℕ} {x : Y} (hx : x ∈ Submodule.span ℝ (g '' Set.Ici N)) :
    ∃ (M : ℕ) (a : ℕ → ℝ), N < M ∧ x = ∑ m ∈ Finset.Ico N M, a m • g m := by
  classical
  have hmem : x ∈ Submodule.span ℝ (Set.range fun m : {m : ℕ // N ≤ m} ↦ g m.val) := by
    convert hx using 2; ext y; simp
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let M : ℕ := max (N + 1) (c.support.sup (fun i ↦ i.val) + 1)
  refine ⟨M, fun m ↦ if h : N ≤ m then c ⟨m, h⟩ else 0,
    lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _), ?_⟩
  rw [Finsupp.sum]
  have hsub : c.support.image Subtype.val ⊆ Finset.Ico N M := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_Ico.mpr ⟨i.property, lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun j : {m : ℕ // N ≤ m} ↦ j.val) hi)) (le_max_right _ _)⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property]
  · intro m _ hm
    by_cases hNm : N ≤ m
    · have hnot : ⟨m, hNm⟩ ∉ c.support := fun h ↦
        hm (Finset.mem_image.mpr ⟨⟨m, hNm⟩, h, rfl⟩)
      simp [hNm, Finsupp.notMem_support_iff.mp hnot]
    · simp [hNm]

private theorem exists_common_Ico_of_mem_span_tail (b : UnconditionalSchauderBasis ℕ ℝ X)
    {N : ℕ} {v : X} {f : StrongDual ℝ X}
    (hv : v ∈ Submodule.span ℝ (b '' Set.Ici N))
    (hf : f ∈ Submodule.span ℝ (b.coord '' Set.Ici N)) :
    ∃ M : ℕ, N < M ∧
      v = ∑ m ∈ Finset.Ico N M, b.coord m v • b m ∧
      f = ∑ m ∈ Finset.Ico N M, f (b m) • b.coord m := by
  classical
  obtain ⟨M₁, a₁, hM₁, hv₁⟩ := exists_Ico_sum_of_mem_span_Ici hv
  obtain ⟨M₂, a₂, hM₂, hf₂⟩ := exists_Ico_sum_of_mem_span_Ici hf
  let M := max M₁ M₂
  refine ⟨M, lt_of_lt_of_le hM₁ (le_max_left _ _), ?_, ?_⟩
  · conv_lhs => rw [hv₁]
    have h1 : (∑ m ∈ Finset.Ico N M₁, a₁ m • b m) = ∑ m ∈ Finset.Ico N M₁, b.coord m v • b m :=
      Finset.sum_congr rfl fun m hm ↦ by rw [hv₁, b.coord_sum a₁ hm]
    rw [h1]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left _ _)) fun m _ hm ↦ ?_
    have h0 : b.coord m v = 0 := by
      rw [hv₁, map_sum]; exact Finset.sum_eq_zero fun i hi ↦ by
        have him : i ≠ m := fun h ↦ hm (h ▸ hi); simp [b.ortho, Ne.symm him]
    rw [h0, zero_smul]
  · conv_lhs => rw [hf₂]
    have h2 : (∑ m ∈ Finset.Ico N M₂, a₂ m • b.coord m) =
        ∑ m ∈ Finset.Ico N M₂, f (b m) • b.coord m :=
      Finset.sum_congr rfl fun m hm ↦ by
        have : f (b m) = a₂ m := by
          rw [hf₂]; simp only [sum_apply, smul_apply, smul_eq_mul, b.ortho, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hm, ↓reduceIte]
        rw [this]
    rw [h2]
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_right _ _)) fun m _ hm ↦ ?_
    have h0 : f (b m) = 0 := by
      rw [hf₂]; simp only [sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have him : i ≠ m := fun h ↦ hm (h ▸ hi); simp [b.ortho, him]
    rw [h0, zero_smul]

private theorem exists_sign_le_apply_T (b : UnconditionalSchauderBasis ℕ ℝ X)
    (T : X →L[ℝ] X) (I : Finset ℕ) (hdiag : ∀ m ∈ I, b.coord m (T (b m)) = 1)
    (v : X) (f : StrongDual ℝ X) (hv : v = ∑ m ∈ I, b.coord m v • b m) :
    ∃ ε : ℕ → ℝ, (∀ m, ε m = 1 ∨ ε m = -1) ∧
      f v ≤ (∑ m ∈ I, (ε m * f (b m)) • b.coord m)
        (T (∑ m ∈ I, (ε m * b.coord m v) • b m)) := by
  classical
  let sgn : Bool → ℝ := fun s ↦ if s then 1 else -1
  let F : (I → Bool) → ℝ := fun σ ↦
    (∑ m : I, (sgn (σ m) * f (b m.val)) • b.coord m.val)
      (T (∑ n : I, (sgn (σ n) * b.coord n.val v) • b n.val))
  have hF_expand : ∀ σ : I → Bool, F σ = ∑ m : I, ∑ n : I,
      (sgn (σ m) * sgn (σ n)) * (f (b m.val) * b.coord n.val v * b.coord m.val (T (b n.val))) :=
          fun σ ↦ by
    simp only [F, sum_apply, smul_apply, smul_eq_mul, map_sum, map_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hortho : ∀ m n : I,
      ∑ σ : I → Bool, sgn (σ m) * sgn (σ n) =
        if m = n then (Fintype.card (I → Bool) : ℝ) else 0 := fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn
      simp [show ∀ σ : I → Bool, sgn (σ m) * sgn (σ m) = 1 from
        fun σ ↦ by cases σ m <;> norm_num [sgn]]
    · simp only [hmn, ↓reduceIte]
      let flip : (I → Bool) ≃ (I → Bool) :=
        { toFun := fun σ i ↦ if i = m then !σ m else σ i
          invFun := fun σ i ↦ if i = m then !σ m else σ i
          left_inv := fun σ ↦ by ext i; by_cases h : i = m <;> simp [h]
          right_inv := fun σ ↦ by ext i; by_cases h : i = m <;> simp [h] }
      have hsum_eq : ∑ σ : I → Bool, sgn (σ m) * sgn (σ n) =
          -(∑ σ : I → Bool, sgn (σ m) * sgn (σ n)) := calc
        _ = ∑ σ : I → Bool, sgn (flip σ m) * sgn (flip σ n) :=
              (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
        _ = ∑ σ : I → Bool, -(sgn (σ m) * sgn (σ n)) := Finset.sum_congr rfl fun σ _ ↦ by
              have h1 : flip σ m = !σ m := by simp [flip]
              have h2 : flip σ n = σ n := by simp [flip, Ne.symm hmn]
              rw [h1, h2]; cases σ m <;> cases σ n <;> norm_num [sgn]
        _ = -(∑ σ : I → Bool, sgn (σ m) * sgn (σ n)) := Finset.sum_neg_distrib _
      linarith
  have hsumF : ∑ σ : I → Bool, F σ = (Fintype.card (I → Bool) : ℝ) * f v := calc
    _ = ∑ σ : I → Bool, ∑ m : I, ∑ n : I, (sgn (σ m) * sgn (σ n)) *
          (f (b m.val) * b.coord n.val v * b.coord m.val (T (b n.val))) :=
          Finset.sum_congr rfl fun σ _ ↦ hF_expand σ
    _ = ∑ m : I, ∑ n : I, (∑ σ : I → Bool, sgn (σ m) * sgn (σ n)) *
          (f (b m.val) * b.coord n.val v * b.coord m.val (T (b n.val))) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ m : I, (Fintype.card (I → Bool) : ℝ) *
          (f (b m.val) * b.coord m.val v * b.coord m.val (T (b m.val))) :=
          Finset.sum_congr rfl fun m _ ↦ by simp [hortho]
    _ = (Fintype.card (I → Bool) : ℝ) * ∑ m : I, f (b m.val) * b.coord m.val v := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hdiag m.val m.property,
              mul_one]
    _ = (Fintype.card (I → Bool) : ℝ) * f v := by
          congr 1; conv_rhs => rw [hv]
          rw [map_sum, ← Finset.sum_coe_sort I]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hex : ∃ σ : I → Bool, f v ≤ F σ := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ h σ
    rw [hsumF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨fun m ↦ if hm : m ∈ I then sgn (σ ⟨m, hm⟩) else 1, fun m ↦ ?_, ?_⟩
  · by_cases hm : m ∈ I
    · simp only [hm, ↓reduceDIte]; cases σ ⟨m, hm⟩ <;> simp [sgn]
    · simp [hm]
  · have h1 : (∑ m ∈ I, ((if hm : m ∈ I then sgn (σ ⟨m, hm⟩) else 1) * f (b m)) • b.coord m) =
        ∑ m : I, (sgn (σ m) * f (b m.val)) • b.coord m.val := by
      rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun m _ ↦ by simp [m.property]
    have h2 : (∑ m ∈ I, ((if hm : m ∈ I then sgn (σ ⟨m, hm⟩) else 1) * b.coord m v) • b m) =
        ∑ m : I, (sgn (σ m) * b.coord m.val v) • b m.val := by
      rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun m _ ↦ by simp [m.property]
    simpa only [h1, h2] using hσ

private theorem exists_lmms_next_index [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hshrink : b.toSchauderBasis.IsShrinking)
    (T₁ : X →L[ℝ] X) (M_sign sC : ℝ) (k : ℕ)
    (M_prev : Fin k → ℕ) (w_prev : Fin k → X) (wDual_prev : Fin k → StrongDual ℝ X) :
    ∃ N : ℕ, k ≤ N ∧ (∀ j : Fin k, M_prev j ≤ N) ∧
      (∀ j : Fin k, (M_sign * sC * ‖b.coord k‖) *
        ‖(ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N) (T₁ (w_prev j))‖ *
        ‖b.coord j.val‖ * ‖b k‖ ≤ (2 : ℝ)⁻¹ ^ (k + j.val + 4)) ∧
      (∀ j : Fin k,
        ‖((wDual_prev j).comp T₁).comp (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N)‖ *
        (M_sign * sC * ‖b k‖) * ‖b.coord k‖ * ‖b j.val‖ ≤ (2 : ℝ)⁻¹ ^ (j.val + k + 4)) := by
  have h1 : ∀ᶠ N in atTop, k ≤ N := eventually_ge_atTop k
  have h2 : ∀ᶠ N in atTop, ∀ j : Fin k, M_prev j ≤ N :=
    Filter.eventually_all.mpr fun j ↦ eventually_ge_atTop (M_prev j)
  have h3 : ∀ᶠ N in atTop, ∀ j : Fin k, (M_sign * sC * ‖b.coord k‖) *
      ‖(ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N) (T₁ (w_prev j))‖ *
      ‖b.coord j.val‖ * ‖b k‖ ≤ (2 : ℝ)⁻¹ ^ (k + j.val + 4) :=
    Filter.eventually_all.mpr fun j ↦ by
      have hlim : Tendsto (fun N ↦ ‖T₁ (w_prev j) - b.toSchauderBasis.proj N (T₁ (w_prev j))‖)
          atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          ((tendsto_const_nhds (x := T₁ (w_prev j))).sub
            (b.toSchauderBasis.tendsto_proj (T₁ (w_prev j)))).norm
      have hmul : Tendsto (fun N ↦ (M_sign * sC * ‖b.coord k‖) *
          ‖T₁ (w_prev j) - b.toSchauderBasis.proj N (T₁ (w_prev j))‖ *
          ‖b.coord j.val‖ * ‖b k‖) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (((hlim.const_mul (M_sign * sC * ‖b.coord k‖)).mul_const ‖b.coord j.val‖).mul_const ‖b k‖)
      filter_upwards [hmul.eventually
        (ge_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + j.val + 4)))] with N hN
      simpa only [sub_apply, ContinuousLinearMap.id_apply] using hN
  have h4 : ∀ᶠ N in atTop, ∀ j : Fin k,
      ‖((wDual_prev j).comp T₁).comp (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N)‖ *
        (M_sign * sC * ‖b k‖) * ‖b.coord k‖ * ‖b j.val‖ ≤ (2 : ℝ)⁻¹ ^ (j.val + k + 4) :=
    Filter.eventually_all.mpr fun j ↦ by
      have hsh := (b.toSchauderBasis.isShrinking_iff_tendsto_comp_proj.mp hshrink)
        ((wDual_prev j).comp T₁)
      have hlim : Tendsto (fun N ↦ ‖((wDual_prev j).comp T₁).comp
          (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N)‖) atTop (𝓝 0) := by
        have heq : ∀ N, ((wDual_prev j).comp T₁).comp
            (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N) =
            (wDual_prev j).comp T₁ - ((wDual_prev j).comp T₁).comp (b.toSchauderBasis.proj N) :=
          fun N ↦ by ext x; simp
        simp_rw [heq]
        simpa only [sub_self, norm_zero] using
          ((tendsto_const_nhds (x := (wDual_prev j).comp T₁)).sub hsh).norm
      have hmul : Tendsto (fun N ↦ ‖((wDual_prev j).comp T₁).comp
          (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj N)‖ *
          (M_sign * sC * ‖b k‖) * ‖b.coord k‖ * ‖b j.val‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (((hlim.mul_const (M_sign * sC * ‖b k‖)).mul_const ‖b.coord k‖).mul_const ‖b j.val‖)
      exact hmul.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j.val + k + 4)))
  exact (h1.and (h2.and (h3.and h4))).exists

private theorem exists_lmms_reconstruct_R [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (wDual : ℕ → StrongDual ℝ X)
    (Q₀ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X) (hQ₀ : ∀ k, Q₀ (b.coord k) = wDual k)
    (hvanish : ∀ k m, m < k → wDual k (b m) = 0) :
    ∃ R : X →L[ℝ] X, ∀ k x, b.coord k (R x) = wDual k x := by
  classical
  let R_fin : ℕ → X →L[ℝ] X := fun N ↦ ∑ k ∈ Finset.range N, (wDual k).smulRight (b k)
  let C_R : ℝ := ‖Q₀‖ * (b.nnNormProjBound : ℝ)
  have hCR_nonneg : 0 ≤ C_R := by positivity
  have hR_bound : ∀ N, ‖R_fin N‖ ≤ C_R := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hCR_nonneg fun x ↦
      NormedSpace.norm_le_dual_bound ℝ _ (mul_nonneg hCR_nonneg (norm_nonneg x)) fun f ↦ ?_
    have hpair : f (R_fin N x) = (Q₀ (f.comp (b.toSchauderBasis.proj N))) x := by
      have h1 : f (R_fin N x) = ∑ k ∈ Finset.range N, wDual k x * f (b k) := by
        simp [R_fin, sum_apply, map_sum, map_smul, smul_eq_mul]
      have h2 : Q₀ (f.comp (b.toSchauderBasis.proj N)) =
          ∑ k ∈ Finset.range N, f (b k) • wDual k := by
        rw [b.toSchauderBasis.comp_proj_eq_sum f N, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, b.coe_toSchauderBasis, b.toSchauderBasis_coord, hQ₀ k]
      rw [h1, h2]; simp [sum_apply, mul_comm]
    rw [hpair]
    calc ‖(Q₀ (f.comp (b.toSchauderBasis.proj N))) x‖
        ≤ ‖Q₀ (f.comp (b.toSchauderBasis.proj N))‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ (‖Q₀‖ * ‖f.comp (b.toSchauderBasis.proj N)‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (Q₀.le_opNorm _) (norm_nonneg x)
      _ ≤ (‖Q₀‖ * (‖f‖ * (b.nnNormProjBound : ℝ))) * ‖x‖ := by
            gcongr; rw [b.toSchauderBasis_proj N]
            exact (ContinuousLinearMap.opNorm_comp_le f (b.proj (Finset.range N))).trans
              (mul_le_mul_of_nonneg_left
                (b.norm_proj_le_nnNormProjBound (Finset.range N)) (norm_nonneg f))
      _ = C_R * ‖x‖ * ‖f‖ := by simp only [C_R]; ring
  have hR_const : ∀ m N, m < N → R_fin N (b m) = R_fin (m + 1) (b m) := fun m N hN ↦ by
    simp only [R_fin, sum_apply, ContinuousLinearMap.smulRight_apply]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun k _ hk ↦ ?_).symm
    have hmk : m < k := by rw [Finset.mem_range] at hk; omega
    simp [hvanish k m hmk]
  let r₀ : (ℕ →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ (fun m ↦ R_fin (m + 1) (b m))
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ b
  have hr₀_norm : ∀ a : ℕ →₀ ℝ, ‖r₀ a‖ ≤ C_R * ‖e a‖ := fun a ↦ by
    let N : ℕ := a.support.sup id + 1
    have hN : ∀ m ∈ a.support, m < N := fun m hm ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
    have heq : r₀ a = R_fin N (e a) := by
      simp only [r₀, e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hR_const m N (hN m hm)]
    rw [heq]; exact (R_fin N).le_of_opNorm_le (hR_bound N) (e a)
  have hdense : DenseRange e := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]; exact b.dense_span
  let R : X →L[ℝ] X := r₀.extendOfNorm e
  have hR_basis : ∀ m, R (b m) = R_fin (m + 1) (b m) := fun m ↦ by
    simpa [R, r₀, e, Finsupp.linearCombination_single] using
      LinearMap.extendOfNorm_eq hdense ⟨C_R, hr₀_norm⟩ (Finsupp.single m 1)
  have hR_tendsto : ∀ x : X, Tendsto (fun N ↦ R_fin N x) atTop (𝓝 (R x)) := fun x ↦
    ContinuousLinearMap.tendsto_apply_of_dense b.dense_span (Eventually.of_forall hR_bound)
      (fun y hy ↦ by
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨m, rfl⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop m] with N hN; rw [hR_basis m, hR_const m N hN]
        | zero => simp
        | add _ _ _ _ hz₁ hz₂ => simpa only [map_add] using hz₁.add hz₂
        | smul c _ _ hz => simpa only [map_smul] using hz.const_smul c) x
  refine ⟨R, fun k x ↦ tendsto_nhds_unique (((b.coord k).continuous.tendsto (R x)).comp
    (hR_tendsto x)) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop k] with N hN
  simp only [R_fin, sum_apply, ContinuousLinearMap.smulRight_apply]
  exact (b.coord_sum (fun j ↦ wDual j x) (Finset.mem_range.mpr hN)).symm

private theorem opNorm_lt_one_of_matrix_decay [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (E_op : X →L[ℝ] X)
    (hE_entry : ∀ k l, |b.coord k (E_op (b l))| * ‖b.coord l‖ * ‖b k‖ ≤ (2 : ℝ)⁻¹ ^ (k + l + 4)) :
    ‖E_op‖ < 1 := by
  have hg : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    rwa [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] at h
  have hcol_bound : ∀ l : ℕ, ‖b.coord l‖ * ‖E_op (b l)‖ ≤ (2 : ℝ)⁻¹ ^ (l + 3) := fun l ↦ by
    have hcl_pos : 0 < ‖b.coord l‖ := b.norm_coord_pos l
    have hgeom : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + l + 4) / ‖b.coord l‖)
        ((2 : ℝ)⁻¹ ^ (l + 3) / ‖b.coord l‖) := by
      have hpow : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + l + 4) / ‖b.coord l‖) =
          fun k ↦ (2 : ℝ)⁻¹ ^ k * ((2 : ℝ)⁻¹ ^ (l + 4) / ‖b.coord l‖) := by
        ext k; rw [add_assoc, pow_add, mul_div_assoc]
      rw [hpow, show (2 : ℝ)⁻¹ ^ (l + 3) / ‖b.coord l‖ =
        (2 : ℝ) * ((2 : ℝ)⁻¹ ^ (l + 4) / ‖b.coord l‖) by
        rw [show l + 4 = (l + 3) + 1 by omega, pow_succ, mul_div_assoc]; ring]
      exact hg.mul_right _
    have hnorm_Ebl : ‖E_op (b l)‖ ≤ (2 : ℝ)⁻¹ ^ (l + 3) / ‖b.coord l‖ :=
      le_of_tendsto_of_tendsto' (b.expansion (E_op (b l))).norm hgeom fun A ↦
        (norm_sum_le A _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, le_div_iff₀ hcl_pos]; linarith [hE_entry k l])
    have hmul := (le_div_iff₀ hcl_pos).mp hnorm_Ebl
    rwa [mul_comm] at hmul
  have hgeom_l : HasSum (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 3)) (1 / 4 : ℝ) := by
    rw [show (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 3)) = fun l ↦ (2 : ℝ)⁻¹ ^ l * (2 : ℝ)⁻¹ ^ 3 from
      funext fun l ↦ pow_add _ _ _]
    convert hg.mul_right ((2 : ℝ)⁻¹ ^ 3) using 1; norm_num
  have hsumm : Summable (fun l : ℕ ↦ ‖b.coord l‖ * ‖E_op (b l)‖) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hcol_bound hgeom_l.summable
  have hE_eq_tsum : E_op = ∑' l, (b.coord l).smulRight (E_op (b l)) :=
    ContinuousLinearMap.ext_on b.dense_span fun _ ⟨l, hl⟩ ↦ hl ▸
      (b.tsum_coord_smulRight_apply_basis (fun m ↦ E_op (b m))
        (b.summable_coord_smulRight (fun m ↦ E_op (b m)) hsumm) l).symm
  calc ‖E_op‖ = ‖∑' l, (b.coord l).smulRight (E_op (b l))‖ := congrArg norm hE_eq_tsum
    _ ≤ ∑' l, ‖b.coord l‖ * ‖E_op (b l)‖ :=
          b.norm_tsum_coord_smulRight_le (fun m ↦ E_op (b m)) hsumm
    _ ≤ ∑' l, (2 : ℝ)⁻¹ ^ (l + 3) := hsumm.tsum_le_tsum hcol_bound hgeom_l.summable
    _ = 1 / 4 := hgeom_l.tsum_eq
    _ < 1 := by norm_num

/-- Inductive construction of Player (I)'s counter-strategy and local sign blocks in the LMMS
proof. -/
private theorem exists_lmms_counter_play [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hshrink : b.toSchauderBasis.IsShrinking)
    (T₁ : X →L[ℝ] X) (hT₁_diag : ∀ m, b.coord m (T₁ (b m)) = 1)
    {C : ℝ} {σ : (k : ℕ) → (Fin (k + 1) → ℕ) → X × StrongDual ℝ X}
    (hσ : ∀ n : ℕ → ℕ,
      let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
      let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
      (∀ k, v k ∈ Submodule.span ℝ (b '' Set.Ici (n k))) ∧
      (∀ k, vDual k ∈ Submodule.span ℝ (b.coord '' Set.Ici (n k))) ∧
      NormedSpace.AreImpartiallyEquivalent ℝ C v b ∧
      NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord ∧
      ∀ k l, vDual k (v l) = if k = l then 1 else 0) :
    ∃ (n M : ℕ → ℕ) (w : ℕ → X) (wDual : ℕ → StrongDual ℝ X) (ε_loc : ℕ → ℕ → ℝ),
      let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
      let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
      NormedSpace.AreImpartiallyEquivalent ℝ C v b ∧
      NormedSpace.AreImpartiallyEquivalent ℝ C vDual b.coord ∧
      ∀ k : ℕ, k ≤ n k ∧ n k < M k ∧ (∀ j < k, M j ≤ n k) ∧
        (v k = ∑ m ∈ Finset.Ico (n k) (M k), b.coord m (v k) • b m) ∧
        (vDual k = ∑ m ∈ Finset.Ico (n k) (M k), vDual k (b m) • b.coord m) ∧
        (∀ m, ε_loc k m = 1 ∨ ε_loc k m = -1) ∧
        (w k = ∑ m ∈ Finset.Ico (n k) (M k), (ε_loc k m * b.coord m (v k)) • b m) ∧
        (wDual k = ∑ m ∈ Finset.Ico (n k) (M k), (ε_loc k m * vDual k (b m)) • b.coord m) ∧
        1 ≤ wDual k (T₁ (w k)) ∧
        (∀ j < k, (4 * (b.nnNormProjBound : ℝ) * Real.sqrt C * ‖b.coord k‖) *
            ‖(ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n k)) (T₁ (w j))‖ *
            ‖b.coord j‖ * ‖b k‖ ≤ (2 : ℝ)⁻¹ ^ (k + j + 4)) ∧
        (∀ j < k,
          ‖((wDual j).comp T₁).comp (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n k))‖ *
            (4 * (b.nnNormProjBound : ℝ) * Real.sqrt C * ‖b k‖) *
            ‖b.coord k‖ * ‖b j‖ ≤ (2 : ℝ)⁻¹ ^ (j + k + 4)) := by
  classical
  let M_sign : ℝ := 4 * (b.nnNormProjBound : ℝ)
  let sC : ℝ := Real.sqrt C
  have hprefix_spec : ∀ (k : ℕ) (p : Fin (k + 1) → ℕ),
      (σ k p).1 ∈ Submodule.span ℝ (b '' Set.Ici (p (Fin.last k))) ∧
      (σ k p).2 ∈ Submodule.span ℝ (b.coord '' Set.Ici (p (Fin.last k))) ∧
      (σ k p).2 (σ k p).1 = 1 := fun k p ↦ by
    let n_ext : ℕ → ℕ := fun i ↦ if h : i < k + 1 then p ⟨i, h⟩ else 0
    have hpeq : (fun i : Fin (k + 1) ↦ n_ext i.val) = p := by
      ext i; simp only [n_ext, i.isLt, ↓reduceDIte]
    have hn_k : n_ext k = p (Fin.last k) := by simp [n_ext, Fin.last]
    obtain ⟨hv_sp, hvd_sp, _, _, hbi⟩ := hσ n_ext
    exact ⟨by simpa only [hpeq, hn_k] using hv_sp k, by simpa only [hpeq, hn_k] using hvd_sp k,
      by simpa only [hpeq, ↓reduceIte] using hbi k k⟩
  let Entry := ℕ × ℕ × X × StrongDual ℝ X × (ℕ → ℝ)
  let step : (k : ℕ) → (Fin k → Entry) → Entry := fun k H ↦
    let n_k := Classical.choose (exists_lmms_next_index b hshrink T₁ M_sign sC k
      (fun j ↦ (H j).2.1) (fun j ↦ (H j).2.2.1) (fun j ↦ (H j).2.2.2.1))
    let p : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) (fun j ↦ (H j).1) n_k
    have hpk : p (Fin.last k) = n_k := Fin.snoc_last (α := fun _ ↦ ℕ) n_k (fun j ↦ (H j).1)
    have hsp := hprefix_spec k p
    have hIco := exists_common_Ico_of_mem_span_tail b (hpk ▸ hsp.1) (hpk ▸ hsp.2.1)
    let M_k := Classical.choose hIco
    let ε_k := Classical.choose (exists_sign_le_apply_T b T₁ (Finset.Ico n_k M_k)
      (fun m _ ↦ hT₁_diag m) (σ k p).1 (σ k p).2 (Classical.choose_spec hIco).2.1)
    (n_k, M_k, ∑ m ∈ Finset.Ico n_k M_k, (ε_k m * b.coord m (σ k p).1) • b m,
      ∑ m ∈ Finset.Ico n_k M_k, (ε_k m * (σ k p).2 (b m)) • b.coord m, ε_k)
  let hist : (k : ℕ) → (Fin k → Entry) :=
    Nat.rec Fin.elim0 fun k H ↦ Fin.snoc (α := fun _ ↦ Entry) H (step k H)
  have hhist_coh : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (j : ℕ) (hj : j < k₁),
      hist k₂ ⟨j, lt_of_lt_of_le hj hk⟩ = hist k₁ ⟨j, hj⟩ := by
    intro k₁ k₂ hk
    induction hk with
    | refl => intro _ _; rfl
    | @step m hm ih =>
      intro j hj
      change Fin.snoc (α := fun _ ↦ Entry) (hist m) (step m (hist m))
        (Fin.castSucc ⟨j, lt_of_lt_of_le hj hm⟩) = _
      rw [Fin.snoc_castSucc]; exact ih j hj
  let entry : ℕ → Entry := fun k ↦ step k (hist k)
  have hhist_eq : ∀ (k : ℕ) (j : Fin k), hist k j = entry j.val := fun k j ↦
    (hhist_coh (j.val + 1) k j.isLt j.val (Nat.lt_succ_self j.val)).trans
      (Fin.snoc_last (α := fun _ ↦ Entry) (step j.val (hist j.val)) (hist j.val))
  let n : ℕ → ℕ := fun k ↦ (entry k).1; let M : ℕ → ℕ := fun k ↦ (entry k).2.1
  let w : ℕ → X := fun k ↦ (entry k).2.2.1; let wDual : ℕ → StrongDual ℝ X :=
    fun k ↦ (entry k).2.2.2.1
  let ε_loc : ℕ → ℕ → ℝ := fun k ↦ (entry k).2.2.2.2
  have hsnoc_eq : ∀ k : ℕ, Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k) =
      fun i : Fin (k + 1) ↦ n i.val := fun k ↦ by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i; rw [Fin.snoc_castSucc, hhist_eq k j]
  obtain ⟨_, _, hv_imp, hvd_imp, _⟩ := hσ n
  refine ⟨n, M, w, wDual, ε_loc, hv_imp, hvd_imp, fun k ↦ ?_⟩
  have hidx := Classical.choose_spec (exists_lmms_next_index b hshrink T₁ M_sign sC k
    (fun j : Fin k ↦ (hist k j).2.1) (fun j : Fin k ↦ (hist k j).2.2.1)
    (fun j : Fin k ↦ (hist k j).2.2.2.1))
  have hp_eq := hsnoc_eq k
  have hsp := hprefix_spec k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))
  have hpk : Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k) (Fin.last k) = n k :=
    Fin.snoc_last (α := fun _ ↦ ℕ) (n k) (fun j : Fin k ↦ (hist k j).1)
  have hM_spec : n k < M k ∧
      (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).1 =
        ∑ m ∈ Finset.Ico (n k) (M k),
          b.coord m (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).1 • b m ∧
      (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).2 =
        ∑ m ∈ Finset.Ico (n k) (M k),
          (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).2 (b m) •
            b.coord m :=
    Classical.choose_spec (exists_common_Ico_of_mem_span_tail b (hpk ▸ hsp.1) (hpk ▸ hsp.2.1))
  have hsign_spec : (∀ m, ε_loc k m = 1 ∨ ε_loc k m = -1) ∧
      (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).2
        (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).1 ≤
      wDual k (T₁ (w k)) :=
    Classical.choose_spec (exists_sign_le_apply_T b T₁ (Finset.Ico (n k) (M k))
      (fun m _ ↦ hT₁_diag m)
      (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).1
      (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).2 hM_spec.2.1)
  refine ⟨hidx.1, hM_spec.1,
    fun j hj ↦ by simpa only [M, hhist_eq k ⟨j, hj⟩] using hidx.2.1 ⟨j, hj⟩,
    by simpa only [hp_eq] using hM_spec.2.1, by simpa only [hp_eq] using hM_spec.2.2,
    hsign_spec.1,
    by change ∑ m ∈ Finset.Ico (n k) (M k), (ε_loc k m * b.coord m
        (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).1) • b m = _
       rw [hp_eq],
    by change ∑ m ∈ Finset.Ico (n k) (M k), (ε_loc k m *
        (σ k (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin k ↦ (hist k j).1) (n k))).2 (b m)) •
          b.coord m = _
       rw [hp_eq],
    hsp.2.2.symm.trans_le hsign_spec.2,
    fun j hj ↦ by simpa only [w, hhist_eq k ⟨j, hj⟩] using hidx.2.2.1 ⟨j, hj⟩,
    fun j hj ↦ by simpa only [wDual, hhist_eq k ⟨j, hj⟩] using hidx.2.2.2 ⟨j, hj⟩⟩

/-- **Lechner–Motakis–Müller–Schlumprecht Theorem** (Israel J. Math. 238 (2020), Theorem 3.12).
Every strategically reproducible unconditional shrinking Schauder basis of a real Banach space
has the factorization property. -/
theorem hasFactorizationProperty_of_isStrategicallyReproducible [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hshrink : b.toSchauderBasis.IsShrinking)
    (hsr : b.IsStrategicallyReproducible) :
    b.HasFactorizationProperty := by
  classical
  intro T ⟨δ, hδ, hdiagT⟩
  -- Step 1: Normalize the diagonal of `T` via an `ℓ^∞` coordinate multiplier.
  have hdiag_ne : ∀ m, b.coord m (T (b m)) ≠ 0 := fun m hm ↦ by
    have := hdiagT m; simp [hm] at this; linarith
  let D_diag : X →L[ℝ] X := b.unconditional_toProjectionFamily.multiplier
    ⟨fun m ↦ (b.coord m (T (b m)))⁻¹,
      memℓp_infty ⟨δ⁻¹, by rintro _ ⟨m, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_inv]
                           exact inv_anti₀ hδ (by simpa only [Real.norm_eq_abs] using hdiagT m)⟩⟩
  let T₁ : X →L[ℝ] X := D_diag.comp T
  have hT₁_diag : ∀ m, b.coord m (T₁ (b m)) = 1 := fun m ↦ by
    simp [T₁, D_diag, inv_mul_cancel₀ (hdiag_ne m)]
  -- Step 2: Execute Player (I)'s counter-strategy against `σ`.
  obtain ⟨C, σ, hC, hσ⟩ := hsr
  obtain ⟨n, M, w, wDual, ε_loc, hv_imp, hvd_imp, hstep⟩ :=
    exists_lmms_counter_play b hshrink T₁ hT₁_diag hσ
  let v : ℕ → X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).1
  let vDual : ℕ → StrongDual ℝ X := fun k ↦ (σ k fun i : Fin (k + 1) ↦ n i.val).2
  let M_sign : ℝ := 4 * (b.nnNormProjBound : ℝ); let sC : ℝ := Real.sqrt C
  -- Step 3: Stitch disjoint sign blocks into a global sign multiplier `S_ε`, build `J`, `Q₀`, `R`.
  have hdisj : ∀ j k, j ≠ k → Disjoint (Finset.Ico (n j) (M j)) (Finset.Ico (n k) (M k)) :=
    fun j k hjk ↦ Finset.disjoint_left.mpr fun m hmj hmk ↦ by
      rcases Finset.mem_Ico.mp hmj with ⟨_, _⟩; rcases Finset.mem_Ico.mp hmk with ⟨_, _⟩
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have := (hstep k).2.2.1 j hlt; omega
      · have := (hstep j).2.2.1 k hgt; omega
  let E_fun : ℕ → ℝ := fun m ↦
    if h : ∃ k, m ∈ Finset.Ico (n k) (M k) then ε_loc h.choose m else 1
  have hE_pm : ∀ m, E_fun m = 1 ∨ E_fun m = -1 := fun m ↦ by
    by_cases h : ∃ k, m ∈ Finset.Ico (n k) (M k)
    · simp only [E_fun, h, ↓reduceDIte]; exact (hstep h.choose).2.2.2.2.2.1 m
    · left; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc h
  have hE_eq : ∀ k m, m ∈ Finset.Ico (n k) (M k) → E_fun m = ε_loc k m := fun k m hm ↦ by
    have hex : ∃ j, m ∈ Finset.Ico (n j) (M j) := ⟨k, hm⟩
    simp only [E_fun, hex, ↓reduceDIte]
    have hch : hex.choose = k := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hex.choose k hne) hex.choose_spec hm
    rw [hch]
  let E_inf : ℓ^∞(ℕ, ℝ) := ⟨E_fun, memℓp_infty ⟨1, by
    rintro _ ⟨m, rfl⟩; dsimp only; rcases hE_pm m with h | h <;> simp [h]⟩⟩
  let S_ε : X →L[ℝ] X := b.unconditional_toProjectionFamily.multiplier E_inf
  have hS_norm : ‖S_ε‖ ≤ M_sign := by
    have hE_norm : ‖E_inf‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun m ↦ by
      change ‖E_fun m‖ ≤ 1; rcases hE_pm m with h | h <;> simp [h]
    exact (b.norm_multiplier_le E_inf).trans
      ((mul_le_mul_of_nonneg_left hE_norm (by positivity)).trans (by simp [M_sign]))
  have hSv : ∀ k, S_ε (v k) = w k := fun k ↦ by
    have hv_k : v k = ∑ m ∈ Finset.Ico (n k) (M k), b.coord m (v k) • b m := (hstep k).2.2.2.1
    rw [(hstep k).2.2.2.2.2.2.1, hv_k, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul, b.multiplier_apply_basis, smul_smul, mul_comm]
    change (E_fun m * b.coord m (v k)) • b m = _; rw [hE_eq k m hm]
  have hSvd : ∀ k, (vDual k).comp S_ε = wDual k := fun k ↦ by
    have hvd_k : vDual k = ∑ m ∈ Finset.Ico (n k) (M k), vDual k (b m) • b.coord m :=
      (hstep k).2.2.2.2.1
    ext x; rw [(hstep k).2.2.2.2.2.2.2.1, ContinuousLinearMap.comp_apply, hvd_k]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [b.coord_multiplier]
    change vDual k (b m) * (E_fun m * b.coord m x) = (ε_loc k m * vDual k (b m)) * b.coord m x
    rw [hE_eq k m hm]; ring
  have hw_norm : ∀ k, ‖w k‖ ≤ M_sign * sC * ‖b k‖ := fun k ↦ by
    rw [← hSv k, mul_assoc]
    exact (S_ε.le_opNorm (v k)).trans
      (mul_le_mul hS_norm (hv_imp.norm_le k) (norm_nonneg _) (by positivity))
  have hwd_norm : ∀ k, ‖wDual k‖ ≤ M_sign * sC * ‖b.coord k‖ := fun k ↦ by
    rw [← hSvd k]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hvd_imp.norm_le k) hS_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
  let J : X →L[ℝ] X := S_ε.comp (b.extendOfImpartiallyEquivalent hv_imp)
  have hJ_basis : ∀ k, J (b k) = w k := fun k ↦ by
    change S_ε (b.extendOfImpartiallyEquivalent hv_imp (b k)) = w k
    rw [b.extendOfImpartiallyEquivalent_apply hv_imp k]; exact hSv k
  have hvd_imp_dual : NormedSpace.AreImpartiallyEquivalent ℝ C vDual hshrink.dualBasis := by
    have hcoe : (⇑hshrink.dualBasis : ℕ → StrongDual ℝ X) = b.coord :=
      funext fun k ↦ (hshrink.dualBasis_apply k).trans (congrFun b.toSchauderBasis_coord k)
    rw [hcoe]; exact hvd_imp
  let Q₀ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.precomp ℝ S_ε).comp
      (hshrink.dualBasis.extendOfImpartiallyEquivalent hvd_imp_dual)
  have hQ₀_basis : ∀ k, Q₀ (b.coord k) = wDual k := fun k ↦ by
    have h1 : hshrink.dualBasis.extendOfImpartiallyEquivalent hvd_imp_dual (b.coord k) =
        vDual k := by
      have hk : hshrink.dualBasis k = b.coord k :=
        (hshrink.dualBasis_apply k).trans (congrFun b.toSchauderBasis_coord k)
      rw [← hk]; exact hshrink.dualBasis.extendOfImpartiallyEquivalent_apply hvd_imp_dual k
    change (hshrink.dualBasis.extendOfImpartiallyEquivalent hvd_imp_dual (b.coord k)).comp S_ε = _
    rw [h1]; exact hSvd k
  obtain ⟨R, hR_coord⟩ := exists_lmms_reconstruct_R b wDual Q₀ hQ₀_basis fun k m hmk ↦ by
    have hkn : k ≤ n k := (hstep k).1
    rw [(hstep k).2.2.2.2.2.2.2.1]; simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have him : i ≠ m := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [b.ortho, him]
  -- Step 4: Normalize the diagonal of `U = R ∘ T₁ ∘ J` and invert by Neumann series.
  let U : X →L[ℝ] X := R.comp (T₁.comp J)
  have hU_entry : ∀ k l, b.coord k (U (b l)) = wDual k (T₁ (w l)) := fun k l ↦ by
    simp only [U, ContinuousLinearMap.comp_apply, hR_coord, hJ_basis]
  have hd₀_pos : ∀ k, 1 ≤ wDual k (T₁ (w k)) := fun k ↦ (hstep k).2.2.2.2.2.2.2.2.1
  have hd₀_inv_le : ∀ k, |(wDual k (T₁ (w k)))⁻¹| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hd₀_pos k)))]
    exact inv_le_one_of_one_le₀ (hd₀_pos k)
  let d₀_inf : ℓ^∞(ℕ, ℝ) := ⟨fun k ↦ (wDual k (T₁ (w k)))⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp only; simpa only [Real.norm_eq_abs] using hd₀_inv_le k⟩⟩
  let D₀ : X →L[ℝ] X := b.unconditional_toProjectionFamily.multiplier d₀_inf
  let E_op : X →L[ℝ] X := D₀.comp U - ContinuousLinearMap.id ℝ X
  have hE_norm : ‖E_op‖ < 1 := opNorm_lt_one_of_matrix_decay b E_op fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl
      have hne : wDual k (T₁ (w k)) ≠ 0 := (lt_of_lt_of_le zero_lt_one (hd₀_pos k)).ne'
      have h0 : b.coord k (E_op (b k)) = 0 := by
        rw [show E_op (b k) = D₀ (U (b k)) - b k from rfl, map_sub, b.coord_multiplier, hU_entry]
        have ho : b.coord k (b k) = 1 := by simp [b.ortho]
        change (wDual k (T₁ (w k)))⁻¹ * wDual k (T₁ (w k)) - b.coord k (b k) = 0
        rw [inv_mul_cancel₀ hne, ho, sub_self]
      rw [h0]; simp only [abs_zero, zero_mul]; positivity
    · have hE_kl : |b.coord k (E_op (b l))| ≤ |wDual k (T₁ (w l))| := by
        have hval : b.coord k (E_op (b l)) = (wDual k (T₁ (w k)))⁻¹ * wDual k (T₁ (w l)) := by
          rw [show E_op (b l) = D₀ (U (b l)) - b l from rfl, map_sub, b.coord_multiplier, hU_entry]
          have ho : b.coord k (b l) = 0 := by simp [b.ortho, hkl]
          rw [ho, sub_zero]
          rfl
        rw [hval, abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hd₀_inv_le k) (abs_nonneg _)).trans (by rw [mul_one])
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hE_kl (norm_nonneg _)) (norm_nonneg _)).trans ?_
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have htail_wl :
            (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n l)) (w l) = w l := by
          simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_self]
          rw [(hstep l).2.2.2.2.2.2.1, map_sum]
          exact Finset.sum_eq_zero fun m hm ↦ by
            rw [map_smul]
            have h0 : b.toSchauderBasis.proj (n l) (b m) = 0 := by
              rw [← b.coe_toSchauderBasis, b.toSchauderBasis.proj_apply_basis_mem]
              simp [not_lt.mpr (Finset.mem_Ico.mp hm).1]
            rw [h0, smul_zero]
        have habs : |wDual k (T₁ (w l))| ≤
            ‖((wDual k).comp T₁).comp (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n l))‖ *
              (M_sign * sC * ‖b l‖) := by
          have heq : wDual k (T₁ (w l)) = (((wDual k).comp T₁).comp
              (ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n l))) (w l) := by
            simp only [ContinuousLinearMap.comp_apply, htail_wl]
          rw [heq, ← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ (w l)).trans
            (mul_le_mul_of_nonneg_left (hw_norm l) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
          (norm_nonneg _)).trans ((hstep l).2.2.2.2.2.2.2.2.2.2 k hlt)
      · have htail_wdk : ∀ y : X, wDual k (b.toSchauderBasis.proj (n k) y) = 0 := fun y ↦ by
          rw [b.toSchauderBasis.proj_apply, map_sum]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [map_smul, b.coe_toSchauderBasis, (hstep k).2.2.2.2.2.2.2.1]
          simp only [sum_apply, smul_apply, smul_eq_mul]
          have hsum0 : ∑ i ∈ Finset.Ico (n k) (M k),
              ε_loc k i * vDual k (b i) * b.coord i (b m) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have him : i ≠ m := by
                have := Finset.mem_range.mp hm; have := (Finset.mem_Ico.mp hi).1; omega
              simp [b.ortho, him]
          rw [hsum0, mul_zero]
        have habs : |wDual k (T₁ (w l))| ≤ (M_sign * sC * ‖b.coord k‖) *
            ‖(ContinuousLinearMap.id ℝ X - b.toSchauderBasis.proj (n k)) (T₁ (w l))‖ := by
          have heq : wDual k (T₁ (w l)) = wDual k ((ContinuousLinearMap.id ℝ X -
              b.toSchauderBasis.proj (n k)) (T₁ (w l))) := by
            simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, htail_wdk, sub_zero]
          rw [heq, ← Real.norm_eq_abs]
          exact ((wDual k).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hwd_norm k) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
          (norm_nonneg _)).trans ((hstep k).2.2.2.2.2.2.2.2.2.1 l hgt)
  obtain ⟨A₁, B₁, hAB₁⟩ := ContinuousLinearMap.isFactorOfId_of_norm_comp_sub_id_lt_one
    (A := D₀.comp R) (B := J)
    (by simpa only [E_op, U, ContinuousLinearMap.comp_assoc] using hE_norm)
  exact ⟨A₁.comp D_diag, B₁, by simpa only [T₁, ContinuousLinearMap.comp_assoc] using hAB₁⟩

end LMMSProof

end UnconditionalSchauderBasis

/-! ### Part 5: Concrete witnesses (`ℓ^p(ℕ, ℝ)` and `ℓ^2(ℕ, ℝ)`) -/

namespace lp

section StrategicWitness

/-- For every `1 < p < ∞`, the canonical unconditional basis of `ℓ^p(ℕ, ℝ)` is strategically
reproducible (with impartial constant `C = 1`). -/
theorem isStrategicallyReproducible_unconditionalBasis {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hp).IsStrategicallyReproducible := by
  classical
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hp
  let idx : (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ := fun k p_seq ↦ (∑ i : Fin (k + 1), p_seq i) + k
  let σ : (k : ℕ) → (Fin (k + 1) → ℕ) →
      lp (fun _ : ℕ ↦ ℝ) p × StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) :=
    fun k p_seq ↦ (b (idx k p_seq), b.coord (idx k p_seq))
  refine ⟨1, σ, le_rfl, fun n ↦ ?_⟩
  let m : ℕ → ℕ := fun k ↦ idx k (fun i : Fin (k + 1) ↦ n i.val)
  have hm_ge : ∀ k, n k ≤ m k := fun k ↦
    (Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ n i.val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last k))).trans (Nat.le_add_right _ _)
  have hm_inj : Injective m := (strictMono_nat_of_lt_succ fun k ↦ by
    have hsum : ∑ i : Fin (k + 2), n i.val = (∑ i : Fin (k + 1), n i.val) + n (k + 1) := by
      simpa [Fin.val_castSucc, Fin.val_last] using
        Fin.sum_univ_castSucc (fun i : Fin (k + 2) ↦ n i.val)
    change (∑ i : Fin (k + 1), n i.val) + k < (∑ i : Fin (k + 2), n i.val) + (k + 1)
    rw [hsum]; omega).injective
  have hnorm_shift : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (a : ℕ →₀ ℝ),
      ‖a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) r (m k) 1‖ =
        ‖a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) r k 1‖ := fun {r} _ hr a ↦ by
    have hr₀ : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
    have h1 : (a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) r (m k) 1) =
        ∑ j ∈ a.support.image m,
          lp.single (E := fun _ : ℕ ↦ ℝ) r j (if h : ∃ k, m k = j then a h.choose else 0) := by
      rw [Finsupp.sum, Finset.sum_image (fun _ _ _ _ h ↦ hm_inj h)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hex : ∃ j, m j = m k := ⟨k, rfl⟩
        simp [hex, hm_inj hex.choose_spec, ← lp.single_smul]
    have h2 : (a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) r k 1) =
        ∑ k ∈ a.support, lp.single (E := fun _ : ℕ ↦ ℝ) r k (a k) := by
      rw [Finsupp.sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [← lp.single_smul]
    refine Real.rpow_left_injOn hr₀.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [h1, h2, lp.norm_sum_single hr₀, lp.norm_sum_single hr₀,
      Finset.sum_image (fun _ _ _ _ h ↦ hm_inj h)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hex : ∃ j, m j = m k := ⟨k, rfl⟩; simp [hex, hm_inj hex.choose_spec]
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  let D := lp.dualEquiv ℝ ℕ p.conjExponent p hp
  have hD_single : ∀ j, D (lp.single p.conjExponent j (1 : ℝ)) = b.coord j := fun j ↦ by
    ext x; simp only [D, lp.dualEquiv_apply, b, lp.unconditionalBasis_coord, lp.evalCLM_apply,
      lp.single_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  refine ⟨fun k ↦ Submodule.subset_span ⟨m k, hm_ge k, rfl⟩,
    fun k ↦ Submodule.subset_span ⟨m k, hm_ge k, rfl⟩,
    ⟨le_rfl, fun a ↦ by have h := hnorm_shift hp a
                        simp only [Real.sqrt_one, inv_one, one_mul, σ, b,
                          lp.unconditionalBasis_apply]
                        exact ⟨h.symm.le, h.le⟩⟩,
    ⟨le_rfl, fun a ↦ by
      have h : ‖a.sum fun k c ↦ c • b.coord (m k)‖ = ‖a.sum fun k c ↦ c • b.coord k‖ := by
        rw [show (a.sum fun k c ↦ c • b.coord (m k)) =
            D (a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) p.conjExponent (m k) 1) by
              simp only [Finsupp.sum, map_sum, map_smul, hD_single],
          show (a.sum fun k c ↦ c • b.coord k) =
            D (a.sum fun k c ↦ c • lp.single (E := fun _ : ℕ ↦ ℝ) p.conjExponent k 1) by
              simp only [Finsupp.sum, map_sum, map_smul, hD_single],
          D.norm_map, D.norm_map]; exact hnorm_shift hq a
      simp only [Real.sqrt_one, inv_one, one_mul, σ]; exact ⟨h.symm.le, h.le⟩⟩,
    fun k l ↦ by change (b.coord (m k)) (b (m l)) = if k = l then 1 else 0
                 simp only [b.ortho, Pi.single_apply, hm_inj.eq_iff]⟩

/-- For every `1 < p < ∞`, the canonical unconditional basis of `ℓ^p(ℕ, ℝ)` has the factorization
property. -/
theorem hasFactorizationProperty_unconditionalBasis {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hp).HasFactorizationProperty :=
  UnconditionalSchauderBasis.hasFactorizationProperty_of_isStrategicallyReproducible _
    (SchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual _
      (lp.surjective_inclusionInDoubleDual hp₁ hp))
    (lp.isStrategicallyReproducible_unconditionalBasis hp₁ hp)

/-- The canonical unconditional basis of `ℓ^2(ℕ, ℝ)` is strategically reproducible. -/
theorem isStrategicallyReproducible_unconditionalBasis_two :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).IsStrategicallyReproducible :=
  lp.isStrategicallyReproducible_unconditionalBasis (by norm_num) (by norm_num)

/-- The canonical unconditional basis of `ℓ^2(ℕ, ℝ)` has the factorization property. -/
theorem hasFactorizationProperty_unconditionalBasis_two :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).HasFactorizationProperty :=
  lp.hasFactorizationProperty_unconditionalBasis (by norm_num) (by norm_num)

/-- By reflexive duality, the biorthogonal dual basis of the canonical Schauder basis of
`ℓ^2(ℕ, ℝ)` on `StrongDual ℝ ℓ^2(ℕ, ℝ)` has the factorization property. -/
theorem hasFactorizationProperty_dualBasis_unconditionalBasis_two :
    GeneralSchauderBasis.HasFactorizationProperty
      (((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2)
          (by norm_num)).toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual
        (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2)
          (by norm_num) (by norm_num))).dualBasis) :=
  (SchauderBasis.hasFactorizationProperty_dualBasis_iff _
    (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2)
      (by norm_num) (by norm_num))).mp
    ((UnconditionalSchauderBasis.hasFactorizationProperty_toSchauderBasis_iff _).mpr
      lp.hasFactorizationProperty_unconditionalBasis_two)

end StrategicWitness

end lp
