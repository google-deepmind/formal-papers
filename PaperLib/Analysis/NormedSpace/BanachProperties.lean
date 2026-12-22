module

public import PaperLib.Analysis.Normed.AsymptoticConvexity.Daugavet
public import PaperLib.Analysis.C0DirectSum.Defs
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.CantorBendixson
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Topology.Baire.Perfect

/-!
# Subspace Copies, Saturation, Schur Inheritance, `C(K, ℝ)` Saturation, and Universal Bases

This module develops structural Banach-space properties centered on Schur-property inheritance,
isometric and isomorphic subspace containment, `c₀`- and `ℓ¹`-saturation, weakly null selection and
`c₀`-block extraction for unconditional Schauder bases, the Pełczyński–Semadeni `c₀`-saturation
theorem for `C(K, ℝ)` on countable compact Hausdorff spaces `K`, and Pełczyński's universal basis
theorem:

1. **Schur property inheritance and sequence-space witnesses (`HasSchurProperty`)**:
   bounded-below pullback, topological linear isomorphism invariance, submodule inheritance,
   `lp.instHasSchurPropertyOne` for `ℓ^1(ι, 𝕜)` over `RCLike 𝕜`, and
   `ZeroAtInftyContinuousMap.not_hasSchurProperty` for `C₀(ℕ, 𝕜)`.
2. **Subspace containment and saturation (`NormedSpace.ContainsCopy`,
   `NormedSpace.IsSaturatedBy`)**: bounded-below continuous linear embeddings and
   infinite-dimensional closed-subspace saturation; characterization via closed isomorphic
   subspaces for Banach `Y`, congruence invariance, transitivity, closed-submodule inheritance,
   incompatibility of `c₀`-copy with Schur, mutual exclusion between `c₀`- and
   `ℓ¹`-saturation/copies, and `ℓ¹`-saturation of Banach spaces with `ℕ`-indexed unconditional
   basis and the Schur property.
3. **Weakly null selection & `c₀`-block extraction**: Bessaga–Pełczyński block extraction along a
   weakly null sequence bounded away from zero
   (`UnconditionalSchauderBasis.exists_subseq_block_equiv_of_tendsto_weak`), and normalized
   `c₀`-equivalent block extraction
   (`UnconditionalSchauderBasis.exists_normalized_block_equiv_zeroAtInfty_of_containsCopy`).
4. **Pełczyński–Semadeni theorem (`ContinuousMap.isSaturatedBy_zeroAtInfty_of_countable_compact`)**:
   for every countable compact Hausdorff space `K`, `C(K, ℝ)` is `c₀`-saturated.
5. **Complemented universality & Pełczyński's universal basis theorem**: Pełczyński uniqueness of
   complemented-universal Banach spaces with an `ℕ`-indexed unconditional basis
   (`ContinuousLinearMap.nonempty_continuousLinearEquiv_of_complemented_universal`), universal
   bases (`UnconditionalSchauderBasis.IsUniversal`), and non-permutative-equivalence to a universal
   normalized unconditional basis
   (`UnconditionalSchauderBasis.not_isPermutativelyEquivalent_of_forall_subseq_copy_or_saturated`).

## Main declarations

- `NormedSpace.HasSchurProperty.of_bounded_below`, `NormedSpace.HasSchurProperty.submodule`,
  `ContinuousLinearEquiv.hasSchurProperty_iff`, `lp.instHasSchurPropertyOne`,
  `ZeroAtInftyContinuousMap.not_hasSchurProperty`.
- `NormedSpace.ContainsCopy`, `NormedSpace.containsCopy_def`, `NormedSpace.containsCopy_iff`,
  `NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv`, `NormedSpace.ContainsCopy.trans`,
  `NormedSpace.ContainsCopy.congr`, `NormedSpace.IsSaturatedBy`, `NormedSpace.isSaturatedBy_def`,
  `NormedSpace.isSaturatedBy_iff`, `NormedSpace.IsSaturatedBy.submodule`,
  `NormedSpace.IsSaturatedBy.congr`,
  `NormedSpace.ContainsCopy.not_hasSchurProperty_of_zeroAtInfty`,
  `NormedSpace.IsSaturatedBy.not_containsCopy_of_zeroAtInfty_lp_one`,
  `NormedSpace.IsSaturatedBy.not_containsCopy_of_lp_one_zeroAtInfty`,
  `NormedSpace.HasSchurProperty.isSaturatedBy_lp_one_of_unconditionalBasis`.
- `UnconditionalSchauderBasis.exists_subseq_block_equiv_of_tendsto_weak`,
  `UnconditionalSchauderBasis.exists_normalized_block_equiv_zeroAtInfty_of_containsCopy`.
- `ContinuousMap.isSaturatedBy_zeroAtInfty_of_countable_compact`.
- `ContinuousLinearMap.nonempty_continuousLinearEquiv_of_complemented_universal`,
  `UnconditionalSchauderBasis.IsUniversal`, `UnconditionalSchauderBasis.isUniversal_def`,
  `UnconditionalSchauderBasis.isUniversal_iff`,
  `UnconditionalSchauderBasis.not_isPermutativelyEquivalent_of_forall_subseq_copy_or_saturated`.

## References

* Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian Jachimek, Anna Pelczar-Barwacz, *The zoo
  of combinatorial Banach spaces*, arXiv:2404.01733 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Metric PaperLib.NormedSpace.AsymptoticConvexity Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### Section 1: Schur Property Inheritance (`HasSchurProperty`) -/

namespace NormedSpace

section SchurBasic

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `T : X →L[𝕜] Y` is bounded below (`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖`) and `Y` has the Schur
property, then `X` has the Schur property. -/
theorem HasSchurProperty.of_bounded_below (hY : HasSchurProperty 𝕜 Y) (T : X →L[𝕜] Y) {c : ℝ}
    (hc : 0 < c) (hT : ∀ x : X, c * ‖x‖ ≤ ‖T x‖) : HasSchurProperty 𝕜 X := by
  rw [hasSchurProperty_iff_tendsto_zero] at hY ⊢
  intro x hx
  have hTx : Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
    refine hY ?_
    change Tendsto (fun n ↦ toWeakSpace 𝕜 Y (T (x n))) atTop (𝓝 (toWeakSpace 𝕜 Y 0))
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hx' : Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X 0)) := hx
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx'
    simpa [ContinuousLinearMap.comp_apply, map_zero] using hx' (f.comp T)
  rw [tendsto_zero_iff_norm_tendsto_zero] at hTx ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hTx.const_mul c⁻¹)
  calc ‖x n‖ = c⁻¹ * (c * ‖x n‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖T (x n)‖ := mul_le_mul_of_nonneg_left (hT (x n)) (inv_nonneg.2 hc.le)

/-- Submodules inherit the Schur property. -/
theorem HasSchurProperty.submodule (hX : HasSchurProperty 𝕜 X) (M : Submodule 𝕜 X) :
    HasSchurProperty 𝕜 M :=
  HasSchurProperty.of_bounded_below hX M.subtypeL zero_lt_one fun _ ↦ by simp

/-- Typeclass instance propagating `HasSchurProperty` to submodules. -/
instance instHasSchurPropertySubmodule [hX : HasSchurProperty 𝕜 X] (M : Submodule 𝕜 X) :
    HasSchurProperty 𝕜 M :=
  HasSchurProperty.submodule hX M

end SchurBasic

end NormedSpace

namespace ContinuousLinearEquiv

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma hasSchurProperty_of_equiv (e : X ≃L[𝕜] Y)
    (hX : HasSchurProperty 𝕜 X) : HasSchurProperty 𝕜 Y := by
  set K := max ‖(e : X →L[𝕜] Y)‖ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine NormedSpace.HasSchurProperty.of_bounded_below hX (e.symm : Y →L[𝕜] X) (inv_pos.2 hK)
    fun y ↦ ?_
  rw [inv_mul_le_iff₀ hK]
  calc ‖y‖ = ‖e (e.symm y)‖ := by rw [e.apply_symm_apply]
    _ ≤ ‖(e : X →L[𝕜] Y)‖ * ‖e.symm y‖ := (e : X →L[𝕜] Y).le_opNorm _
    _ ≤ K * ‖(e.symm : Y →L[𝕜] X) y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- The Schur property is invariant under continuous linear equivalences. -/
theorem hasSchurProperty_iff (e : X ≃L[𝕜] Y) :
    HasSchurProperty 𝕜 X ↔ HasSchurProperty 𝕜 Y :=
  ⟨hasSchurProperty_of_equiv e, hasSchurProperty_of_equiv e.symm⟩

end ContinuousLinearEquiv

namespace lp

/-- Over `ℝ` or `ℂ`, `ℓ¹(ι, 𝕜)` has the Schur property for any index type `ι`. -/
instance instHasSchurPropertyOne (𝕜 ι : Type*) [RCLike 𝕜] :
    HasSchurProperty 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) where
  tendsto_of_tendsto_toWeakSpace _ _ hx := lp.tendsto_of_tendsto_toWeakSpace_one hx

end lp

namespace ZeroAtInftyContinuousMap

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜)` does not have the Schur property (witnessed by the coordinate unit
vectors `single n 1`, which are weakly null but have norm `1`). -/
theorem not_hasSchurProperty (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasSchurProperty 𝕜 C₀(ℕ, 𝕜) := by
  intro hschur
  have hweak : Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 C₀(ℕ, 𝕜) (single n 1)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 C₀(ℕ, 𝕜) (single n 1)) atTop
      (𝓝 (toWeakSpace 𝕜 C₀(ℕ, 𝕜) 0))
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro Λ
    simpa [map_zero] using tendsto_zero_iff_norm_tendsto_zero.2 <|
      Nat.cofinite_eq_atTop ▸ (summable_norm_apply_single_one Λ).tendsto_cofinite_zero
  have hnorm1 : Tendsto (fun n : ℕ ↦ ‖single n (1 : 𝕜)‖) atTop (𝓝 0) := by
    simpa [norm_zero] using
      ((hasSchurProperty_iff_tendsto_zero.mp hschur) hweak).norm
  simp [norm_single] at hnorm1

end ZeroAtInftyContinuousMap

/-! ### Section 2: Subspace Copies and Saturation (`ContainsCopy`, `IsSaturatedBy`) -/

namespace NormedSpace

section CopiesDefs

variable (𝕜 Y X : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed `𝕜`-space `X` **contains an isomorphic copy** of `Y` (`ContainsCopy 𝕜 Y X`) if there
exists a bounded-below continuous `𝕜`-linear operator `T : Y →L[𝕜] X`. -/
def ContainsCopy : Prop :=
  ∃ T : Y →L[𝕜] X, ∃ c > 0, ∀ y : Y, c * ‖y‖ ≤ ‖T y‖

/-- Definitional equality for `NormedSpace.ContainsCopy`. -/
theorem containsCopy_def :
    ContainsCopy 𝕜 Y X = ∃ T : Y →L[𝕜] X, ∃ c > 0, ∀ y : Y, c * ‖y‖ ≤ ‖T y‖ :=
  rfl

/-- Characterization of `NormedSpace.ContainsCopy`. -/
@[simp, grind =]
theorem containsCopy_iff :
    ContainsCopy 𝕜 Y X ↔ ∃ T : Y →L[𝕜] X, ∃ c > 0, ∀ y : Y, c * ‖y‖ ≤ ‖T y‖ :=
  Iff.rfl

/-- A normed `𝕜`-space `X` is **`Y`-saturated** (`IsSaturatedBy 𝕜 Y X`) if every closed
infinite-dimensional subspace `M ≤ X` contains an isomorphic copy of `Y`. -/
def IsSaturatedBy : Prop :=
  ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M → ContainsCopy 𝕜 Y M

/-- Definitional equality for `NormedSpace.IsSaturatedBy`. -/
theorem isSaturatedBy_def :
    IsSaturatedBy 𝕜 Y X =
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M → ContainsCopy 𝕜 Y M :=
  rfl

/-- Characterization of `NormedSpace.IsSaturatedBy`. -/
@[simp, grind =]
theorem isSaturatedBy_iff :
    IsSaturatedBy 𝕜 Y X ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M → ContainsCopy 𝕜 Y M :=
  Iff.rfl

end CopiesDefs

section CopiesBasic

variable {𝕜 X Y Z X' Y' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

/-- Every space contains a copy of itself. -/
theorem containsCopy_self : ContainsCopy 𝕜 X X :=
  ⟨ContinuousLinearMap.id 𝕜 X, 1, zero_lt_one, fun x ↦ by simp⟩

/-- Containment of isomorphic copies is transitive. -/
theorem ContainsCopy.trans (hXY : ContainsCopy 𝕜 X Y) (hYZ : ContainsCopy 𝕜 Y Z) :
    ContainsCopy 𝕜 X Z := by
  obtain ⟨T₁, c₁, hc₁, hT₁⟩ := hXY
  obtain ⟨T₂, c₂, hc₂, hT₂⟩ := hYZ
  refine ⟨T₂.comp T₁, c₂ * c₁, mul_pos hc₂ hc₁, fun x ↦ ?_⟩
  calc c₂ * c₁ * ‖x‖ = c₂ * (c₁ * ‖x‖) := mul_assoc _ _ _
    _ ≤ c₂ * ‖T₁ x‖ := mul_le_mul_of_nonneg_left (hT₁ x) hc₂.le
    _ ≤ ‖T₂ (T₁ x)‖ := hT₂ (T₁ x)

/-- Containment of isomorphic copies lifts from a submodule to the ambient space. -/
theorem ContainsCopy.of_submodule {M : Submodule 𝕜 X} (hYM : ContainsCopy 𝕜 Y M) :
    ContainsCopy 𝕜 Y X :=
  hYM.trans ⟨M.subtypeL, 1, zero_lt_one, fun m ↦ by simp⟩

/-- A continuous linear equivalence yields containment of a copy in both directions. -/
theorem ContainsCopy.of_continuousLinearEquiv (e : Y ≃L[𝕜] X) : ContainsCopy 𝕜 Y X := by
  set K := max ‖(e.symm : X →L[𝕜] Y)‖ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(e : Y →L[𝕜] X), K⁻¹, inv_pos.2 hK, fun y ↦ ?_⟩
  rw [inv_mul_le_iff₀ hK]
  calc ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : X →L[𝕜] Y)‖ * ‖e y‖ := (e.symm : X →L[𝕜] Y).le_opNorm _
    _ ≤ K * ‖e y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Isomorphic invariance of `ContainsCopy` in both arguments. -/
theorem ContainsCopy.congr (eY : Y ≃L[𝕜] Y') (eX : X ≃L[𝕜] X') :
    ContainsCopy 𝕜 Y X ↔ ContainsCopy 𝕜 Y' X' :=
  ⟨fun h ↦ (ContainsCopy.of_continuousLinearEquiv eY.symm).trans
      (h.trans (ContainsCopy.of_continuousLinearEquiv eX)),
   fun h ↦ (ContainsCopy.of_continuousLinearEquiv eY).trans
      (h.trans (ContainsCopy.of_continuousLinearEquiv eX.symm))⟩

private lemma continuousLinearEquiv_range_of_bounded_below [CompleteSpace Y]
    (T : Y →L[𝕜] X) {c : ℝ} (hc : 0 < c) (hT : ∀ y : Y, c * ‖y‖ ≤ ‖T y‖) :
    IsClosed (T.range : Set X) ∧ Nonempty (T.range ≃L[𝕜] Y) := by
  have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ T :=
    ContinuousLinearMap.antilipschitz_of_bound T fun y ↦ (le_inv_mul_iff₀ hc).2 (hT y)
  have hcl : IsClosed (T.range : Set X) := hanti.isClosed_range T.uniformContinuous
  let eLin : Y ≃ₗ[𝕜] T.range := LinearEquiv.ofInjective T.toLinearMap hanti.injective
  let e : Y ≃L[𝕜] T.range :=
    { eLin with
      continuous_toFun :=
        (T.continuous.codRestrict fun y ↦ T.mem_range_self y).congr fun _ ↦ rfl
      continuous_invFun := AddMonoidHomClass.continuous_of_bound eLin.symm.toLinearMap c⁻¹ <| by
        rintro ⟨_, y, rfl⟩
        have hsy : eLin.symm ⟨T y, ⟨y, rfl⟩⟩ = y := eLin.symm_apply_apply y
        change ‖eLin.symm ⟨T y, ⟨y, rfl⟩⟩‖ ≤ c⁻¹ * ‖T y‖
        rw [hsy]; exact (le_inv_mul_iff₀ hc).2 (hT y) }
  exact ⟨hcl, ⟨e.symm⟩⟩

/-- When `Y` is a Banach space (`CompleteSpace Y`), `ContainsCopy 𝕜 Y X` holds if and only if
`X` contains a closed submodule `M` continuously linearly equivalent to `Y`. -/
theorem ContainsCopy.iff_exists_closedSubmodule_equiv [CompleteSpace Y] :
    ContainsCopy 𝕜 Y X ↔
      ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ Nonempty (M ≃L[𝕜] Y) := by
  constructor
  · rintro ⟨T, c, hc, hT⟩
    obtain ⟨hcl, he⟩ := continuousLinearEquiv_range_of_bounded_below T hc hT
    exact ⟨T.range, hcl, he⟩
  · rintro ⟨M, -, ⟨e⟩⟩
    exact (ContainsCopy.of_continuousLinearEquiv e.symm).trans
      ⟨M.subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- Saturation is inherited by closed submodules. -/
theorem IsSaturatedBy.submodule (hX : IsSaturatedBy 𝕜 Y X) {M : Submodule 𝕜 X}
    (hM_cl : IsClosed (M : Set X)) : IsSaturatedBy 𝕜 Y M := by
  intro N hN_cl hN_inf
  let N' : Submodule 𝕜 X := N.map M.subtype
  have hN'_cl : IsClosed (N' : Set X) := hM_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hN_cl
  let f : N →L[𝕜] N' := (M.subtypeL.comp N.subtypeL).codRestrict N' fun x ↦ ⟨x.val, x.property, rfl⟩
  let hequiv : N ≃ₗᵢ[𝕜] N' :=
    { LinearEquiv.ofBijective f.toLinearMap
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : N' ↦ (z : X)) h)),
         fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩ with norm_map' := fun _ ↦ rfl }
  obtain ⟨T, c, hc, hT⟩ := hX N' hN'_cl fun _ ↦
    hN_inf (Module.Finite.equiv (hequiv.symm.toLinearEquiv : N' ≃ₗ[𝕜] N))
  exact ⟨(hequiv.symm.toContinuousLinearEquiv : N' →L[𝕜] N).comp T, c, hc, fun y ↦ by
    simpa [LinearIsometryEquiv.norm_map] using hT y⟩

private lemma isSaturatedBy_of_equiv {A B A' B' : Type*}
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup A'] [NormedSpace 𝕜 A'] [NormedAddCommGroup B'] [NormedSpace 𝕜 B']
    (eA : A ≃L[𝕜] A') (eB : B ≃L[𝕜] B') (hAB : IsSaturatedBy 𝕜 A B) :
    IsSaturatedBy 𝕜 A' B' := by
  intro M' hM'_cl hM'_inf
  let M : Submodule 𝕜 B := M'.comap eB.toLinearMap
  let eMM' : M ≃L[𝕜] M' := ContinuousLinearEquiv.ofContinuousLinearMap
    ((eB.toContinuousLinearMap.comp M.subtypeL).codRestrict M' fun x ↦ x.property)
    ((eB.symm.toContinuousLinearMap.comp M'.subtypeL).codRestrict M fun y ↦ by simp [M])
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (eB.apply_symm_apply y.val))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (eB.symm_apply_apply x.val))
  exact (ContainsCopy.congr eA eMM').1 <| hAB M (hM'_cl.preimage eB.continuous) fun _ ↦
    hM'_inf (Module.Finite.equiv (eMM'.toLinearEquiv : M ≃ₗ[𝕜] M'))

/-- Isomorphic invariance of `IsSaturatedBy` in both arguments. -/
theorem IsSaturatedBy.congr (eY : Y ≃L[𝕜] Y') (eX : X ≃L[𝕜] X') :
    IsSaturatedBy 𝕜 Y X ↔ IsSaturatedBy 𝕜 Y' X' :=
  ⟨isSaturatedBy_of_equiv (𝕜 := 𝕜) eY eX, isSaturatedBy_of_equiv (𝕜 := 𝕜) eY.symm eX.symm⟩

end CopiesBasic

section SaturationIncompatibilities

/-- If a normed space `X` over `ℝ` or `ℂ` contains a copy of `C₀(ℕ, 𝕜)`, then `X` does not have
the Schur property. -/
theorem ContainsCopy.not_hasSchurProperty_of_zeroAtInfty {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hcopy : ContainsCopy 𝕜 C₀(ℕ, 𝕜) X) : ¬ HasSchurProperty 𝕜 X := by
  intro hX
  obtain ⟨T, c, hc, hT⟩ := hcopy
  exact ZeroAtInftyContinuousMap.not_hasSchurProperty 𝕜
    (HasSchurProperty.of_bounded_below hX T hc hT)

/-- An `ℓ^1(ℕ, 𝕜)` or `C₀(ℕ, 𝕜)` module is not finite-dimensional. -/
private lemma not_moduleFinite_of_infinite_basis {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    ¬ Module.Finite 𝕜 X := fun _ ↦ by
  have hli : LinearIndependent 𝕜 (b : ℕ → X) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (b.coord i) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [b.ortho, hji.symm])
      (fun hni ↦ (hni hi).elim)] at h1
    simpa [b.ortho] using h1
  exact Module.Finite.not_linearIndependent_of_infinite (R := 𝕜) (v := (b : ℕ → X)) hli

/-- A normed space over `ℝ` or `ℂ` that is `C₀(ℕ, 𝕜)`-saturated cannot contain a copy of
`ℓ^1(ℕ, 𝕜)`. -/
theorem IsSaturatedBy.not_containsCopy_of_zeroAtInfty_lp_one {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hsat : IsSaturatedBy 𝕜 C₀(ℕ, 𝕜) X) : ¬ ContainsCopy 𝕜 ℓ^1(ℕ, 𝕜) X := by
  intro hcopy
  obtain ⟨M, hM_cl, ⟨eM⟩⟩ := ContainsCopy.iff_exists_closedSubmodule_equiv.1 hcopy
  have hM_inf : ¬ Module.Finite 𝕜 M := not_moduleFinite_of_infinite_basis
    ((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).map eM.symm)
  exact ((ContainsCopy.congr (ContinuousLinearEquiv.refl 𝕜 C₀(ℕ, 𝕜)) eM).1
    (hsat M hM_cl hM_inf)).not_hasSchurProperty_of_zeroAtInfty (lp.instHasSchurPropertyOne 𝕜 ℕ)

/-- A normed space over `ℝ` or `ℂ` that is `ℓ^1(ℕ, 𝕜)`-saturated cannot contain a copy of
`C₀(ℕ, 𝕜)`. -/
theorem IsSaturatedBy.not_containsCopy_of_lp_one_zeroAtInfty {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hsat : IsSaturatedBy 𝕜 ℓ^1(ℕ, 𝕜) X) : ¬ ContainsCopy 𝕜 C₀(ℕ, 𝕜) X := by
  intro hcopy
  obtain ⟨M, hM_cl, ⟨eM⟩⟩ := ContainsCopy.iff_exists_closedSubmodule_equiv.1 hcopy
  have hM_inf : ¬ Module.Finite 𝕜 M := not_moduleFinite_of_infinite_basis
    ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).map eM.symm)
  obtain ⟨S, c, hc, hS⟩ :=
    (ContainsCopy.congr (ContinuousLinearEquiv.refl 𝕜 ℓ^1(ℕ, 𝕜)) eM).1 (hsat M hM_cl hM_inf)
  have hfin : Module.Finite 𝕜 (⊤ : Submodule 𝕜 ℓ^1(ℕ, 𝕜)) :=
    lp.moduleFinite_of_closed_of_embed_zeroAtInfty ENNReal.one_ne_top isClosed_univ
      (S.comp (⊤ : Submodule 𝕜 ℓ^1(ℕ, 𝕜)).subtypeL) hc fun x ↦ by simpa using hS x.val
  exact not_moduleFinite_of_infinite_basis
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top)
    (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := ℓ^1(ℕ, 𝕜))))

/-- Every Banach space over `ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis and
the Schur property is `ℓ^1(ℕ, 𝕜)`-saturated. -/
theorem HasSchurProperty.isSaturatedBy_lp_one_of_unconditionalBasis {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hschur : HasSchurProperty 𝕜 X) :
    IsSaturatedBy 𝕜 ℓ^1(ℕ, 𝕜) X := by
  intro M hM_cl hM_inf
  obtain ⟨N, hNM, hN_cl, _, ⟨bN, hbN_norm⟩⟩ :=
    b.exists_closed_infinite_unconditionalBasis hM_cl hM_inf
  have : CompleteSpace N := hN_cl.completeSpace_coe
  have hN_schur : HasSchurProperty 𝕜 N := HasSchurProperty.submodule hschur N
  have hbN_norm' : ∀ k, ‖bN k‖ = 1 := by simpa using hbN_norm
  have hN_nrefl : ¬ Surjective (inclusionInDoubleDual 𝕜 N) := fun hrefl ↦ by
    have hweak0 : Tendsto (fun k ↦ toWeakSpace 𝕜 N (bN k)) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ toWeakSpace 𝕜 N (bN k)) atTop (𝓝 (toWeakSpace 𝕜 N 0))
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      have htend := bN.toSchauderBasis.isShrinking_iff_tendsto_comp_proj.1
        (bN.toSchauderBasis.isShrinking_of_surjective_inclusionInDoubleDual hrefl) f
      have hsub : ∀ᶠ k in atTop, ‖f (bN k)‖ ≤ ‖f - f.comp (bN.toSchauderBasis.proj k)‖ :=
        eventually_atTop.2 ⟨0, fun k _ ↦ by
          have hproj0 : bN.toSchauderBasis.proj k (bN k) = 0 := by
            rw [UnconditionalSchauderBasis.toSchauderBasis_proj, GeneralSchauderBasis.proj_apply]
            exact Finset.sum_eq_zero fun i hi ↦ by
              simp [bN.ortho, (Finset.mem_range.1 hi).ne]
          have hval : (f - f.comp (bN.toSchauderBasis.proj k)) (bN k) = f (bN k) := by
            change f (bN k) - f (bN.toSchauderBasis.proj k (bN k)) = f (bN k)
            rw [hproj0, map_zero, sub_zero]
          rw [← hval]
          simpa [hbN_norm' k] using (f - f.comp (bN.toSchauderBasis.proj k)).le_opNorm (bN k)⟩
      simpa [map_zero] using tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub
          (by simpa [norm_sub_rev, dist_eq_norm] using (htend.sub_const f).norm)
    have hnorm_lim : Tendsto (fun k ↦ ‖bN k‖) atTop (𝓝 0) := by
      simpa [norm_zero] using ((hasSchurProperty_iff_tendsto_zero.mp hN_schur) hweak0).norm
    simp [hbN_norm'] at hnorm_lim
  have hN_nc0 : ∀ P : Submodule 𝕜 N, IsClosed (P : Set N) → IsEmpty (P ≃L[𝕜] C₀(ℕ, 𝕜)) :=
    fun P _ ↦ ⟨fun eP ↦ ((ContainsCopy.of_continuousLinearEquiv eP.symm).trans
      ⟨P.subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩).not_hasSchurProperty_of_zeroAtInfty hN_schur⟩
  have hN_l1 : ∃ L : Submodule 𝕜 N, IsClosed (L : Set N) ∧ Nonempty (L ≃L[𝕜] ℓ^1(ℕ, 𝕜)) := by
    by_contra hnot; push Not at hnot
    exact hN_nrefl (bN.surjective_inclusionInDoubleDual_iff_no_zeroAtInfty_no_lp_one.2
      ⟨hN_nc0, hnot⟩)
  obtain ⟨L, _, ⟨eL⟩⟩ := hN_l1
  exact ((ContainsCopy.of_continuousLinearEquiv eL.symm).trans
      ⟨L.subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩).trans
    ⟨(Submodule.inclusion hNM).mkContinuous 1 fun _ ↦ by rw [one_mul]; rfl,
      1, zero_lt_one, fun _ ↦ by simp⟩

end SaturationIncompatibilities

end NormedSpace

/-! ### Section 3: Weakly Null Selection Principle & `c₀`-Block Extraction -/

namespace UnconditionalSchauderBasis

section WeakNullSelection

private lemma c0_sum_single_apply {𝕜 : Type*} [RCLike 𝕜] (A : Finset ℕ) (a : ℕ → 𝕜) (i : ℕ) :
    (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)) i =
      if i ∈ A then a i else 0 := by
  classical
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) i, map_sum]
  simp [ZeroAtInftyContinuousMap.single_apply]

private lemma c0_sum_single_comp_apply {𝕜 : Type*} [RCLike 𝕜] (A : Finset ℕ) (a : ℕ → 𝕜)
    {φ : ℕ → ℕ} (hφ : Injective φ) (k : ℕ) :
    (∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single (φ j) (1 : 𝕜)) (φ k) =
      if k ∈ A then a k else 0 := by
  classical
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) (φ k), map_sum]
  by_cases hk : k ∈ A
  · rw [ite_eq_left_iff.2 (fun h ↦ (h hk).elim), Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [ZeroAtInftyContinuousMap.single_apply, (hφ.ne hjk).symm])
      (fun hni ↦ (hni hk).elim)]
    simp
  · rw [ite_eq_right_iff.2 (fun h ↦ (hk h).elim), Finset.sum_eq_zero]
    intro j hj
    have hne : φ k ≠ φ j := fun h ↦ hk (hφ h ▸ hj)
    simp [ZeroAtInftyContinuousMap.single_apply, hne]

private lemma norm_c0_sum_comp {𝕜 : Type*} [RCLike 𝕜] (A : Finset ℕ) (a : ℕ → 𝕜)
    {φ : ℕ → ℕ} (hφ : Injective φ) :
    ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)‖ =
      ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖ := by
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun i ↦ ?_
    by_cases hex : ∃ k ∈ A, φ k = i
    · obtain ⟨k, hkA, rfl⟩ := hex
      rw [c0_sum_single_comp_apply A a hφ k, ite_eq_left_iff.2 (fun h ↦ (h hkA).elim)]
      simpa [c0_sum_single_apply A a k, hkA] using ZeroAtInftyContinuousMap.norm_coe_le_norm
        (∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)) k
    · push Not at hex
      have h0 : (∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single (φ j) (1 : 𝕜)) i = 0 := by
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) i, map_sum]
        exact Finset.sum_eq_zero fun k hk ↦ by
          simp [ZeroAtInftyContinuousMap.single_apply, Ne.symm (hex k hk)]
      rw [h0, norm_zero]; exact norm_nonneg _
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun k ↦ ?_
    rw [c0_sum_single_apply A a k]
    split_ifs with hk
    · simpa [c0_sum_single_comp_apply A a hφ k, hk] using ZeroAtInftyContinuousMap.norm_coe_le_norm
        (∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single (φ j) (1 : 𝕜)) (φ k)
    · simp

/-- **Weakly Null Selection Principle**: given a Banach space `X` over `ℝ` or `ℂ` with an
`ℕ`-indexed unconditional Schauder basis `b` and a weakly null sequence `x : ℕ → X` bounded below
in norm (`∀ n, δ ≤ ‖x n‖` with `0 < δ`), there exist a strictly increasing subsequence `φ : ℕ → ℕ`,
a strictly increasing block partition `m : ℕ → ℕ`, and block vectors
`z k = b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k))` with `δ / 2 ≤ ‖z k‖` such that
`(x (φ k))_k` is equivalent to `(z k)_k` via a topological linear isomorphism between their closed
spans sending `z k` to `x (φ k)`. -/
theorem exists_subseq_block_equiv_of_tendsto_weak {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) {x : ℕ → X}
    (hx_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hx_low : ∀ n, δ ≤ ‖x n‖) :
    ∃ (φ m : ℕ → ℕ) (e :
        (Submodule.span 𝕜 (Set.range fun k ↦
          b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k)))).topologicalClosure ≃L[𝕜]
        (Submodule.span 𝕜 (Set.range (x ∘ φ))).topologicalClosure),
      StrictMono φ ∧ (∀ k, m k < m (k + 1)) ∧
      (∀ k, δ / 2 ≤ ‖b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k))‖) ∧
      (∀ k, (e ⟨b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k)),
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩ : X) =
        x (φ k)) := by
  classical
  have hKpos : 0 < (δ / 2)⁻¹ * (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / ((δ / 2)⁻¹ * (b.nnNormProjBound : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hweak_proj (n : ℕ) : Tendsto (fun j ↦ b.proj (Finset.range n) (x j)) atTop (𝓝 0) := by
    simp_rw [GeneralSchauderBasis.proj_apply]
    have hcoord (i : ℕ) : Tendsto (fun j ↦ b.coord i (x j)) atTop (𝓝 0) := by
      have h' : Tendsto (fun j ↦ toWeakSpace 𝕜 X (x j)) atTop (𝓝 (toWeakSpace 𝕜 X 0)) := hx_weak
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at h'; simpa using h' (b.coord i)
    simpa using tendsto_finsetSum (Finset.range n) fun i _ ↦ (hcoord i).smul_const (b i)
  have hstep : ∀ (k prev_φ m_cur : ℕ), ∃ (φ_next m_next : ℕ),
      prev_φ < φ_next ∧ m_cur < m_next ∧
      ‖x φ_next - b.proj (Finset.Ico m_cur m_next) (x φ_next)‖ < ε k ∧
      δ / 2 ≤ ‖b.proj (Finset.Ico m_cur m_next) (x φ_next)‖ := by
    intro k prev_φ m_cur
    let η : ℝ := min (ε k) (δ / 2)
    have hη : 0 < η := lt_min (hε_pos k) (by positivity)
    obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.1 (hweak_proj m_cur) (η / 2) (by positivity)
    let φ_next := max (prev_φ + 1) j₀
    have hhead : ‖b.proj (Finset.range m_cur) (x φ_next)‖ < η / 2 := by
      simpa [dist_zero_right] using hj₀ φ_next (le_max_right _ _)
    have htend : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) (x φ_next))
        atTop (𝓝 (x φ_next)) := by
      simpa [GeneralSchauderBasis.proj_apply] using (b.expansion (x φ_next)).tendsto_sum_nat
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend (η / 2) (by positivity)
    let m_next := max (m_cur + 1) m₀
    have htail : ‖x φ_next - b.proj (Finset.range m_next) (x φ_next)‖ < η / 2 := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hm₀ m_next (le_max_right _ _)
    have hsplit : b.proj (Finset.range m_next) (x φ_next) -
        b.proj (Finset.range m_cur) (x φ_next) =
        b.proj (Finset.Ico m_cur m_next) (x φ_next) := by
      simp only [GeneralSchauderBasis.proj_apply]
      have hdisj : Disjoint (Finset.range m_cur) (Finset.Ico m_cur m_next) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      have hunion : Finset.range m_next = Finset.range m_cur ∪ Finset.Ico m_cur m_next := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    let z := b.proj (Finset.Ico m_cur m_next) (x φ_next)
    have hdiff : ‖x φ_next - z‖ < η := by
      have heq : x φ_next - z =
          (x φ_next - b.proj (Finset.range m_next) (x φ_next)) +
          b.proj (Finset.range m_cur) (x φ_next) := by dsimp only [z]; rw [← hsplit]; abel
      rw [heq]; exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨φ_next, m_next, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      hdiff.trans_le (min_le_left _ _), ?_⟩
    linarith [hx_low φ_next, norm_le_norm_sub_add (x φ_next) z, min_le_right (ε k) (δ / 2)]
  let step (k : ℕ) (st : ℕ × ℕ) : { p : ℕ × ℕ // st.1 < p.1 ∧ st.2 < p.2 ∧
      ‖x p.1 - b.proj (Finset.Ico st.2 p.2) (x p.1)‖ < ε k ∧
      δ / 2 ≤ ‖b.proj (Finset.Ico st.2 p.2) (x p.1)‖ } :=
    ⟨((hstep k st.1 st.2).choose, (hstep k st.1 st.2).choose_spec.choose),
      (hstep k st.1 st.2).choose_spec.choose_spec⟩
  let state : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun k st ↦ (step k st).val
  let φ : ℕ → ℕ := fun k ↦ (state (k + 1)).1; let m : ℕ → ℕ := fun k ↦ (state k).2
  have hstep_spec (k : ℕ) := (step k (state k)).property
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstep_spec (k + 1)).1
  have hm_mono : ∀ k, m k < m (k + 1) := fun k ↦ (hstep_spec k).2.1
  let z : ℕ → X := fun k ↦ b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k))
  have hz_proj (k : ℕ) : b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := by
    dsimp only [z]; simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by congr 1; simp [b.ortho, Pi.single_apply, hi]
  obtain ⟨bz, hbz_coe, hbz_coord⟩ :=
    b.exists_block hm_mono hz_proj (by positivity : 0 < δ / 2) fun k ↦ (hstep_spec k).2.2.2
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] X := Z.subtypeₗᵢ
  have hterm_le (k : ℕ) : ‖bz.coord k‖ * ‖(x ∘ φ) k - jZ (bz k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    rw [show jZ (bz k) = z k from hbz_coe k]
    calc ‖bz.coord k‖ * ‖(x ∘ φ) k - z k‖
        ≤ ((δ / 2)⁻¹ * (b.nnNormProjBound : ℝ) + 1) * ε k :=
          (mul_le_mul (hbz_coord k) (hstep_spec k).2.2.1.le (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (hε_pos k).le)
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hgeom_bp : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ 3) using 1
    · ext k; ring
    · norm_num
  have hs : Summable fun k ↦ ‖bz.coord k‖ * ‖(x ∘ φ) k - jZ (bz k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom_bp.summable
  have hθ : (∑' k, ‖bz.coord k‖ * ‖(x ∘ φ) k - jZ (bz k)‖) < 1 :=
    lt_of_le_of_lt (hs.tsum_le_tsum hterm_le hgeom_bp.summable)
      (by rw [hgeom_bp.tsum_eq]; norm_num)
  let e := bz.ambientSmallPerturbationEquiv jZ (x ∘ φ) hs hθ
  refine ⟨φ, m, e, hφ_mono, hm_mono, fun k ↦ (hstep_spec k).2.2.2, fun k ↦ ?_⟩
  have hbz_k : bz k = ⟨z k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩ :=
    Subtype.ext (hbz_coe k)
  rw [← hbz_k]
  simp only [e, GeneralSchauderBasis.coe_ambientSmallPerturbationEquiv_apply,
    GeneralSchauderBasis.ambientPerturbationMap_apply_basis _ _ _
      (bz.summable_coord_smulRight _ hs), Function.comp_apply]

private lemma c0_equiv_of_z_bounds {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {z y : ℕ → X}
    {c cz Cz Mz : ℝ} (hc : 0 < c) (hcz : 0 < cz) (hCz : 0 < Cz) (hMz : 0 < Mz)
    (hz_ge : ∀ k, c / 2 ≤ ‖z k‖) (hz_upp : ∀ k, ‖z k‖ ≤ Mz)
    (hy_eq : ∀ k, y k = ((‖z k‖ : ℝ) : 𝕜)⁻¹ • z k)
    (hz_bounds : ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      cz * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖ ≤ ‖∑ k ∈ A, a k • z k‖ ∧
      ‖∑ k ∈ A, a k • z k‖ ≤
        Cz * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖)
    {by_ : UnconditionalSchauderBasis ℕ 𝕜 (Submodule.span 𝕜 (Set.range y)).topologicalClosure}
    (hby_coe : ∀ k, (by_ k : X) = y k) :
    by_.IsEquivalent (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  have _ : CompleteSpace (Submodule.span 𝕜 (Set.range y)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  let cy := (Cz * (c / 2)⁻¹)⁻¹
  let Cy := Mz * cz⁻¹
  refine ⟨cy, inv_pos.2 (mul_pos hCz (by positivity)),
    Cy, mul_pos hMz (inv_pos.2 hcz), fun A a ↦ ?_⟩
  have hnorm_by : ‖∑ i ∈ A, a i • by_ i‖ = ‖∑ i ∈ A, a i • y i‖ := by
    rw [← Submodule.norm_coe]; simp [hby_coe]
  rw [hnorm_by]
  have hu_eq (g : ℕ → 𝕜) :
      ∑ i ∈ A, g i • (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) i) =
        ∑ i ∈ A, g i • ZeroAtInftyContinuousMap.single i (1 : 𝕜) := by
    simp [ZeroAtInftyContinuousMap.unconditionalBasis_apply]
  simp only [hu_eq]
  have hsum_y_as_z : ∑ i ∈ A, a i • y i = ∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) • z i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hy_eq i, smul_smul]
  have ha_inv_u : ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) •
      ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ ≤
      (c / 2)⁻¹ * ‖∑ i ∈ A, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ := by
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun k ↦ ?_
    rw [c0_sum_single_apply A (fun i ↦ a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) k]
    split_ifs with hk
    · have hak : ‖a k‖ ≤ ‖∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ := by
        simpa [c0_sum_single_apply A a k, hk] using
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (∑ j ∈ A, a j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)) k
      have hz_pos : 0 < ‖z k‖ := lt_of_lt_of_le (half_pos hc) (hz_ge k)
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, mul_comm]
      exact mul_le_mul (inv_anti₀ (half_pos hc) (hz_ge k)) hak (norm_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  have hu_le_inv : ‖∑ i ∈ A, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ ≤
      Mz * ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) •
        ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ := by
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun k ↦ ?_
    rw [c0_sum_single_apply A a k]
    split_ifs with hk
    · have hz_pos : 0 < ‖z k‖ := lt_of_lt_of_le (half_pos hc) (hz_ge k)
      have hak : ‖a k‖ * ‖z k‖⁻¹ ≤
          ‖∑ j ∈ A, (a j * ((‖z j‖ : ℝ) : 𝕜)⁻¹) •
            ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ := by
        have hbd := ZeroAtInftyContinuousMap.norm_coe_le_norm
          (∑ j ∈ A, (a j * ((‖z j‖ : ℝ) : 𝕜)⁻¹) •
            ZeroAtInftyContinuousMap.single j (1 : 𝕜)) k
        simpa [c0_sum_single_apply A (fun i ↦ a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) k, hk,
          norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos] using hbd
      calc ‖a k‖ = ‖z k‖ * (‖a k‖ * ‖z k‖⁻¹) := by
            rw [mul_left_comm, mul_inv_cancel₀ hz_pos.ne', mul_one]
        _ ≤ Mz * ‖∑ j ∈ A, (a j * ((‖z j‖ : ℝ) : 𝕜)⁻¹) •
            ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ :=
            mul_le_mul (hz_upp k) hak (by positivity) hMz.le
    · rw [norm_zero]; positivity
  rw [hsum_y_as_z]
  constructor
  · rw [inv_mul_le_iff₀ (mul_pos hCz (by positivity))]
    calc ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) • z i‖
          ≤ Cz * ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) •
              ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ :=
            (hz_bounds A (fun i ↦ a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹)).2
      _ ≤ Cz * ((c / 2)⁻¹ * ‖∑ i ∈ A, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖) :=
            mul_le_mul_of_nonneg_left ha_inv_u hCz.le
      _ = (Cz * (c / 2)⁻¹) * ‖∑ i ∈ A, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ := by ring
  · calc ‖∑ i ∈ A, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖
          ≤ Mz * ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) •
              ZeroAtInftyContinuousMap.single i (1 : 𝕜)‖ := hu_le_inv
      _ ≤ Mz * (cz⁻¹ * ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) • z i‖) := by
            gcongr
            rw [← mul_one cz⁻¹, ← div_eq_inv_mul, div_mul_comm, mul_one, le_div_iff₀ hcz]
            exact (mul_comm _ _).trans_le ((hz_bounds A (fun i ↦ a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹)).1)
      _ = Cy * ‖∑ i ∈ A, (a i * ((‖z i‖ : ℝ) : 𝕜)⁻¹) • z i‖ := by ring

private lemma z_bounds_of_equiv_subseq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : C₀(ℕ, 𝕜) →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hT : ∀ y : C₀(ℕ, 𝕜), c * ‖y‖ ≤ ‖T y‖)
    {φ : ℕ → ℕ} (hφ : Injective φ) (z : ℕ → X)
    (e : (Submodule.span 𝕜 (Set.range z)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (Set.range (fun k ↦
        T (ZeroAtInftyContinuousMap.single (φ k) 1)))).topologicalClosure)
    (he : ∀ k, (e ⟨z k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩ : X) =
      T (ZeroAtInftyContinuousMap.single (φ k) 1)) :
    ∃ cz > 0, ∃ Cz > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      cz * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖ ≤ ‖∑ k ∈ A, a k • z k‖ ∧
      ‖∑ k ∈ A, a k • z k‖ ≤
        Cz * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖ := by
  let Zcl := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  let Xcl := (Submodule.span 𝕜 (Set.range (fun k ↦
    T (ZeroAtInftyContinuousMap.single (φ k) 1)))).topologicalClosure
  set C₁ := max ‖(e : Zcl →L[𝕜] Xcl)‖ 1
  set C₂ := max ‖(e.symm : Xcl →L[𝕜] Zcl)‖ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c / C₁, div_pos hc hC₁, C₂ * max ‖T‖ 1, mul_pos hC₂ (by positivity), fun A a ↦ ?_⟩
  let zvec (k : ℕ) : Zcl :=
    ⟨z k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have he_sum : (e (∑ k ∈ A, a k • zvec k) : X) =
      T (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)) := by
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [he k]
  have hnorm_zvec : ‖∑ k ∈ A, a k • zvec k‖ = ‖∑ k ∈ A, a k • z k‖ := by
    rw [← Submodule.norm_coe]; simp [zvec]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC₁]
    calc c * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖
        = c * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)‖ := by
            rw [norm_c0_sum_comp A a hφ]
      _ ≤ ‖T (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜))‖ := hT _
      _ = ‖e (∑ k ∈ A, a k • zvec k)‖ := by rw [← he_sum, Submodule.norm_coe]
      _ ≤ ‖(e : Zcl →L[𝕜] Xcl)‖ * ‖∑ k ∈ A, a k • zvec k‖ := (e : Zcl →L[𝕜] Xcl).le_opNorm _
      _ ≤ C₁ * ‖∑ k ∈ A, a k • z k‖ := by
          rw [hnorm_zvec]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = ‖∑ k ∈ A, a k • z k‖ * C₁ := mul_comm _ _
  · have he_symm : ∑ k ∈ A, a k • zvec k =
        e.symm ⟨T (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)), by
          rw [← he_sum]; exact Submodule.coe_mem _⟩ := by
      rw [ContinuousLinearEquiv.eq_symm_apply]
      exact Subtype.ext he_sum
    calc ‖∑ k ∈ A, a k • z k‖ = ‖∑ k ∈ A, a k • zvec k‖ := hnorm_zvec.symm
      _ = ‖e.symm ⟨T (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)), _⟩‖ := by
          rw [he_symm]
      _ ≤ ‖(e.symm : Xcl →L[𝕜] Zcl)‖ *
            ‖T (∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜))‖ :=
          (e.symm : Xcl →L[𝕜] Zcl).le_opNorm _
      _ ≤ C₂ * (‖T‖ * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)‖) :=
          mul_le_mul (le_max_left _ _) (T.le_opNorm _) (norm_nonneg _) hC₂.le
      _ = C₂ * (‖T‖ * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖) := by
          rw [norm_c0_sum_comp A a hφ]
      _ ≤ C₂ * max ‖T‖ 1 * ‖∑ k ∈ A, a k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hC₂.le

/-- **Normalized `c₀`-Block Extraction**: if a Banach space `X` over `ℝ` or `ℂ` admits an
`ℕ`-indexed unconditional Schauder basis `b` and contains an isomorphic copy of `C₀(ℕ, 𝕜)`, then
`X` contains a normalized block basic sequence `(y k)` (with
`b.proj (Ico (m k) (m (k + 1))) (y k) = y k` and `‖y k‖ = 1`) whose partial sums
`‖∑ i ∈ Finset.range N, y i‖` are uniformly bounded above and which forms an unconditional basis
of its closed span equivalent to the canonical unit basis of `C₀(ℕ, 𝕜)`. -/
theorem exists_normalized_block_equiv_zeroAtInfty_of_containsCopy {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hcopy : NormedSpace.ContainsCopy 𝕜 C₀(ℕ, 𝕜) X) :
    ∃ (m : ℕ → ℕ) (y : ℕ → X)
      (by_ : UnconditionalSchauderBasis ℕ 𝕜 (Submodule.span 𝕜 (Set.range y)).topologicalClosure),
      (∀ k, m k < m (k + 1)) ∧ (∀ k, ‖y k‖ = 1) ∧
      (∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (y k) = y k) ∧
      (∀ k, (by_ k : X) = y k) ∧
      (∃ K : ℝ, ∀ N : ℕ, ‖∑ i ∈ Finset.range N, y i‖ ≤ K) ∧
      by_.IsEquivalent (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) := by
  classical
  obtain ⟨T, c, hc, hT⟩ := hcopy
  let x : ℕ → X := fun n ↦ T (ZeroAtInftyContinuousMap.single n 1)
  have hx_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X 0))
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hsumm : Summable fun n : ℕ ↦ ‖(f.comp T) (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ :=
      ZeroAtInftyContinuousMap.summable_norm_apply_single_one (f.comp T)
    have hlim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simpa [x, ContinuousLinearMap.comp_apply] using
        (Nat.cofinite_eq_atTop ▸ hsumm.tendsto_cofinite_zero)
    simpa [map_zero] using hlim
  have hx_low (n : ℕ) : c ≤ ‖x n‖ := by
    have h := hT (ZeroAtInftyContinuousMap.single n 1)
    have hnorm : ‖ZeroAtInftyContinuousMap.single n (1 : 𝕜)‖ = 1 := by simp
    rwa [hnorm, mul_one] at h
  obtain ⟨φ, m, e, hφ_mono, hm_mono, hz_ge, he_apply⟩ :=
    b.exists_subseq_block_equiv_of_tendsto_weak hx_weak hc hx_low
  let z : ℕ → X := fun k ↦ b.proj (Finset.Ico (m k) (m (k + 1))) (x (φ k))
  have hz_proj (k : ℕ) : b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := by
    dsimp only [z]
    simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by congr 1; simp [b.ortho, Pi.single_apply, hi]
  let y : ℕ → X := fun k ↦ ((‖z k‖ : ℝ) : 𝕜)⁻¹ • z k
  have hy_norm (k : ℕ) : ‖y k‖ = 1 := by
    have hz_pos : 0 < ‖z k‖ := lt_of_lt_of_le (half_pos hc) (hz_ge k)
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
  have hy_proj (k : ℕ) : b.proj (Finset.Ico (m k) (m (k + 1))) (y k) = y k := by
    dsimp only [y]; rw [map_smul, hz_proj k]
  obtain ⟨by_, hby_coe, _⟩ := b.exists_block hm_mono hy_proj zero_lt_one fun k ↦ (hy_norm k).ge
  let Mz := max (b.nnNormProjBound * ‖T‖) 1
  have hMz : 0 < Mz := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz_upp (k : ℕ) : ‖z k‖ ≤ Mz := by
    have hux : ‖ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)‖ = 1 := by simp
    calc ‖z k‖ ≤ ‖b.proj (Finset.Ico (m k) (m (k + 1)))‖ * ‖x (φ k)‖ :=
          (b.proj (Finset.Ico (m k) (m (k + 1)))).le_opNorm _
      _ ≤ b.nnNormProjBound * (‖T‖ * ‖ZeroAtInftyContinuousMap.single (φ k) (1 : 𝕜)‖) :=
          mul_le_mul (b.norm_proj_le_nnNormProjBound _) (T.le_opNorm _) (norm_nonneg _)
            (by positivity)
      _ = b.nnNormProjBound * ‖T‖ := by rw [hux, mul_one]
      _ ≤ Mz := le_max_left _ _
  obtain ⟨cz, hcz, Cz, hCz, hz_bounds⟩ :=
    z_bounds_of_equiv_subseq T hc hT hφ_mono.injective z e he_apply
  have hy_equiv :
      by_.IsEquivalent (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) :=
    c0_equiv_of_z_bounds hc hcz hCz hMz hz_ge hz_upp (fun _ ↦ rfl) hz_bounds hby_coe
  obtain ⟨c₁, hc₁, C₁', hC₁', hbounds⟩ :=
    (UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds by_
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))).1 hy_equiv
  refine ⟨m, y, by_, hm_mono, hy_norm, hy_proj, hby_coe, ⟨c₁⁻¹, fun N ↦ ?_⟩, hy_equiv⟩
  have hnorm_y : ‖∑ i ∈ Finset.range N, y i‖ = ‖∑ i ∈ Finset.range N, (1 : 𝕜) • by_ i‖ := by
    rw [← Submodule.norm_coe]; simp [hby_coe]
  rw [hnorm_y]
  have h1 := (hbounds (Finset.range N) (fun _ ↦ 1)).1
  have hu_le1 : ‖∑ i ∈ Finset.range N, (1 : 𝕜) •
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) i)‖ ≤ 1 := by
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ ?_
    have heq : (∑ i ∈ Finset.range N, (1 : 𝕜) •
        (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) i)) =
        ∑ i ∈ Finset.range N, (1 : 𝕜) • ZeroAtInftyContinuousMap.single i (1 : 𝕜) := by
      simp [ZeroAtInftyContinuousMap.unconditionalBasis_apply]
    rw [heq, c0_sum_single_apply (Finset.range N) (fun _ ↦ (1 : 𝕜)) k]
    split_ifs <;> simp
  have hle : c₁ * ‖∑ i ∈ Finset.range N, (1 : 𝕜) • by_ i‖ ≤ 1 := h1.trans hu_le1
  rw [← mul_one c₁⁻¹, ← div_eq_inv_mul, le_div_iff₀ hc₁]
  simpa [mul_comm] using hle

end WeakNullSelection

end UnconditionalSchauderBasis

/-! ### Section 4: Pełczyński–Semadeni Theorem (`C(K, ℝ)` is `c₀`-saturated) -/

namespace ContinuousMap

section PelczynskiSemadeni

open scoped CantorBendixson

private def vanishSubmodule (K : Type*) [TopologicalSpace K] (S : Set K) :
    Submodule ℝ C(K, ℝ) where
  carrier := { g : C(K, ℝ) | ∀ p ∈ S, g p = 0 }
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' p _ := rfl
  smul_mem' c _ ha p hp := by simp [ha p hp]

private lemma isClosed_vanishSubmodule {K : Type*} [TopologicalSpace K]
    (S : Set K) : IsClosed (vanishSubmodule K S : Set C(K, ℝ)) := by
  have heq : (vanishSubmodule K S : Set C(K, ℝ)) =
      ⋂ p ∈ S, (fun g : C(K, ℝ) ↦ g p) ⁻¹' {0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_biInter fun p _ ↦
    isClosed_singleton.preimage (ContinuousMap.evalCLM ℝ p).continuous

private lemma exists_isolated_in_compact_countable {K : Type*} [TopologicalSpace K] [T2Space K]
    {F : Set K} (hFc : IsCompact F) (hFne : F.Nonempty) (hFcnt : F.Countable) :
    ∃ x ∈ F, ∃ U : Set K, IsOpen U ∧ U ∩ F = {x} := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc
  have : Nonempty F := hFne.to_subtype
  have : Countable F := hFcnt.to_subtype
  have : T2Space F := inferInstance
  have : BaireSpace F := BaireSpace.of_t2Space_locallyCompactSpace
  by_contra hnot
  push Not at hnot
  have : PerfectSpace F := ⟨fun ⟨x, hx⟩ _ ↦ by
    rw [accPt_iff_nhds]
    intro N hN
    obtain ⟨W, hWN, hWo, hxW⟩ := mem_nhds_iff.1 hN
    obtain ⟨A, hAo, hWA⟩ := isOpen_induced_iff.1 hWo
    have hxA : x ∈ A := by
      have : (⟨x, hx⟩ : F) ∈ Subtype.val ⁻¹' A := hWA.symm ▸ hxW
      exact this
    have hne : A ∩ F ≠ {x} := fun h ↦ hnot x hx A hAo h
    have hsub : {x} ⊆ A ∩ F := Set.singleton_subset_iff.2 ⟨hxA, hx⟩
    obtain ⟨_, y, hyAF, hyx⟩ := Set.ssubset_iff_exists.1 (ssubset_of_subset_of_ne hsub hne.symm)
    have hyW : (⟨y, hyAF.2⟩ : F) ∈ W := by rw [← hWA]; exact hyAF.1
    exact ⟨⟨y, hyAF.2⟩, ⟨hWN hyW, Set.mem_univ _⟩, fun h ↦ hyx (congrArg Subtype.val h)⟩⟩
  exact TauCeti.not_countable_of_mem_residual (s := (Set.univ : Set F)) Filter.univ_mem
    Set.countable_univ

private lemma exists_abs_eq_norm_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] (f : C(K, ℝ)) : ∃ x : K, |f x| = ‖f‖ := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.abs.continuousOn
  refine ⟨x, le_antisymm (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) ?_⟩
  refine (ContinuousMap.norm_le f (abs_nonneg _)).2 fun y ↦ ?_
  simpa [Real.norm_eq_abs] using hx (Set.mem_univ y)

private lemma finite_of_isCompact_derivedSet_eq_empty {K : Type*} [TopologicalSpace K]
    {F : Set K} (hFc : IsCompact F) (hFder : derivedSet F = ∅) : F.Finite := by
  classical
  have hcov : ∀ x ∈ F, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ U ∩ F = {x} := by
    intro x hx
    have hnotacc : ¬ AccPt x (𝓟 F) := fun h ↦ Set.notMem_empty x (hFder ▸ h)
    rw [accPt_iff_nhds] at hnotacc
    push Not at hnotacc
    obtain ⟨N, hN, hNF⟩ := hnotacc
    obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.1 hN
    refine ⟨U, hUo, hxU, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
    intro y ⟨hyU, hyF⟩
    exact hNF y ⟨hUN hyU, hyF⟩
  choose U hUo hxU hUF using hcov
  obtain ⟨t, htcov⟩ := hFc.elim_nhds_subcover' (fun x hx ↦ U x hx)
    (fun x hx ↦ (hUo x hx).mem_nhds (hxU x hx))
  refine (t.image Subtype.val).finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨⟨x, hx⟩, hxt, hyU⟩ := Set.mem_iUnion₂.1 (htcov hy)
  have hy_eq : y = x := by
    have hy_in : y ∈ U x hx ∩ F := ⟨hyU, hy⟩
    rwa [hUF x hx, Set.mem_singleton_iff] at hy_in
  subst hy_eq
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hx⟩, hxt, rfl⟩)

private lemma image_iteratedDerivedSet_subtype_subset.{u} {K : Type u} [TopologicalSpace K]
    (A : Set K) (β : Ordinal.{u}) :
    ((↑) : A → K) '' ((Set.univ : Set A)ᵈ[β]) ⊆ (Set.univ : Set K)ᵈ[β] := by
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ,
      relDerivedSet_apply, relDerivedSet_apply]
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hder : ((↑) : A → K) x ∈ derivedSet (((↑) : A → K) '' ((Set.univ : Set A)ᵈ[γ])) :=
      continuous_subtypeVal.image_derivedSet (A := (Set.univ : Set A)ᵈ[γ])
        (Subtype.val_injective) ⟨x, hx1, rfl⟩
    exact ⟨derivedSet_mono _ _ ih hder, ih ⟨x, hx2, rfl⟩⟩
  | limit γ hγ ih =>
    rw [iteratedDerivedSet_limit hγ, iteratedDerivedSet_limit hγ]
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_iInter₂] at hx ⊢
    exact fun δ hδ ↦ ih δ hδ ⟨x, hx δ hδ, rfl⟩

private lemma containsCopy_zeroAtInfty_of_almost_disjoint {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {M : Submodule ℝ C(K, ℝ)} (hM_cl : IsClosed (M : Set C(K, ℝ)))
    (f : ℕ → C(K, ℝ)) (hfM : ∀ n, f n ∈ M) (hfnorm : ∀ n, ‖f n‖ = 1)
    (hdisj : ∀ (p : K) (j n : ℕ), j < n →
      (1 / 2 : ℝ) ^ (j + 3) ≤ |f j p| → |f n p| < (1 / 2 : ℝ) ^ (n + 3)) :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) M := by
  classical
  have hKne : Nonempty K := by
    by_contra hKempty; rw [not_nonempty_iff] at hKempty
    have h0 : f 0 = 0 := by ext x; exact (IsEmpty.false x).elim
    have h1 := hfnorm 0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3)) (1 / 4 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 / 2 : ℝ) ^ 3) using 1
    · ext k; ring
    · norm_num
  have hsum_le_quarter (A : Finset ℕ) : ∑ n ∈ A, (1 / 2 : ℝ) ^ (n + 3) ≤ 1 / 4 :=
    hgeom.tsum_eq ▸ hgeom.summable.sum_le_tsum A fun _ _ ↦ by positivity
  have hpair_lt (p : K) {j n : ℕ} (hjn : j ≠ n) (hj : (1 / 2 : ℝ) ^ (j + 3) ≤ |f j p|) :
      |f n p| < (1 / 2 : ℝ) ^ (n + 3) := by
    rcases lt_or_gt_of_ne hjn with hlt | hgt
    · exact hdisj p j n hlt hj
    · by_contra hge; push Not at hge; exact (hdisj p n j hgt hge).not_ge hj
  have hrest_le (A : Finset ℕ) (a : ℕ → ℝ) (p : K) (n₀ : ℕ)
      (hn₀ : (1 / 2 : ℝ) ^ (n₀ + 3) ≤ |f n₀ p|) :
      ∑ j ∈ A.erase n₀, |a j * f j p| ≤
        (1 / 4 : ℝ) * ‖∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)‖ := by
    let u : C₀(ℕ, ℝ) := ∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)
    have ha_le (n : ℕ) (hn : n ∈ A) : |a n| ≤ ‖u‖ := by
      have hu_n : u n = a n := by
        dsimp only [u]; rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) n, map_sum]
        simp [ZeroAtInftyContinuousMap.single_apply, hn]
      simpa [hu_n, Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u n
    calc ∑ j ∈ A.erase n₀, |a j * f j p|
        = ∑ j ∈ A.erase n₀, |a j| * |f j p| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ A.erase n₀, ‖u‖ * (1 / 2 : ℝ) ^ (j + 3) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul (ha_le j (Finset.mem_of_mem_erase hj))
            (hpair_lt p (Finset.ne_of_mem_erase hj).symm hn₀).le (abs_nonneg _) (norm_nonneg _)
      _ = ‖u‖ * ∑ j ∈ A.erase n₀, (1 / 2 : ℝ) ^ (j + 3) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖u‖ * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (hsum_le_quarter _) (norm_nonneg _)
      _ = (1 / 4 : ℝ) * ‖u‖ := mul_comm _ _
  have hfin_upp (A : Finset ℕ) (a : ℕ → ℝ) :
      ‖∑ n ∈ A, a n • f n‖ ≤
        (5 / 4 : ℝ) * ‖∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)‖ := by
    let u : C₀(ℕ, ℝ) := ∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)
    have ha_le (n : ℕ) (hn : n ∈ A) : |a n| ≤ ‖u‖ := by
      have hu_n : u n = a n := by
        dsimp only [u]; rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) n, map_sum]
        simp [ZeroAtInftyContinuousMap.single_apply, hn]
      simpa [hu_n, Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u n
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun p ↦ ?_
    rw [Real.norm_eq_abs, FunLike.coe_sum, Finset.sum_apply]
    have hpoint : ∑ n ∈ A, |a n * f n p| ≤ (5 / 4 : ℝ) * ‖u‖ := by
      by_cases hex : ∃ n ∈ A, (1 / 2 : ℝ) ^ (n + 3) ≤ |f n p|
      · obtain ⟨n₀, hn₀A, hn₀⟩ := hex
        rw [← Finset.add_sum_erase _ _ hn₀A]
        have hf0 : |f n₀ p| ≤ 1 := by
          simpa [Real.norm_eq_abs, hfnorm n₀] using (f n₀).norm_coe_le_norm p
        have h0 : |a n₀ * f n₀ p| ≤ ‖u‖ := by
          rw [abs_mul]
          exact (mul_le_mul (ha_le n₀ hn₀A) hf0 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
        linarith [hrest_le A a p n₀ hn₀]
      · push Not at hex
        calc ∑ n ∈ A, |a n * f n p|
            = ∑ n ∈ A, |a n| * |f n p| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ n ∈ A, ‖u‖ * (1 / 2 : ℝ) ^ (n + 3) :=
              Finset.sum_le_sum fun n hn ↦ mul_le_mul (ha_le n hn) (hex n hn).le
                (abs_nonneg _) (norm_nonneg _)
          _ = ‖u‖ * ∑ n ∈ A, (1 / 2 : ℝ) ^ (n + 3) := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖u‖ * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (hsum_le_quarter _) (norm_nonneg _)
          _ ≤ (5 / 4 : ℝ) * ‖u‖ := by linarith [norm_nonneg u]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [smul_eq_mul] using hpoint)
  have hfin_low (A : Finset ℕ) (a : ℕ → ℝ) :
      (3 / 4 : ℝ) * ‖∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)‖ ≤
        ‖∑ n ∈ A, a n • f n‖ := by
    let u : C₀(ℕ, ℝ) := ∑ n ∈ A, a n • ZeroAtInftyContinuousMap.single n (1 : ℝ)
    have hu_le : ‖u‖ ≤ ‖∑ n ∈ A, a n • f n‖ + (1 / 4 : ℝ) * ‖u‖ := by
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ ?_
      have hu_n : u n = if n ∈ A then a n else 0 := by
        dsimp only [u]; rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) n, map_sum]
        simp [ZeroAtInftyContinuousMap.single_apply]
      rw [hu_n]; split_ifs with hn
      · obtain ⟨xn, hxn⟩ := exists_abs_eq_norm_of_compact (f n)
        rw [hfnorm n] at hxn
        have hxn_ge : (1 / 2 : ℝ) ^ (n + 3) ≤ |f n xn| := by
          rw [hxn]
          exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.zero_le _)).trans_eq
            (pow_zero _)
        have heval : (∑ j ∈ A, a j • f j) xn =
            a n * f n xn + ∑ j ∈ A.erase n, a j * f j xn := by
          rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.add_sum_erase _ _ hn]; simp
        have h1 : |a n * f n xn| ≤ |(∑ j ∈ A, a j • f j) xn| +
            |∑ j ∈ A.erase n, a j * f j xn| := by
          have : a n * f n xn = (∑ j ∈ A, a j • f j) xn -
              ∑ j ∈ A.erase n, a j * f j xn := by linarith [heval]
          rw [this]; exact abs_sub _ _
        have h2 : |a n * f n xn| = |a n| := by rw [abs_mul, hxn, mul_one]
        have h3 : |(∑ j ∈ A, a j • f j) xn| ≤ ‖∑ j ∈ A, a j • f j‖ := by
          simpa [Real.norm_eq_abs] using (∑ j ∈ A, a j • f j).norm_coe_le_norm xn
        have h4 : |∑ j ∈ A.erase n, a j * f j xn| ≤ (1 / 4 : ℝ) * ‖u‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (hrest_le A a xn n hxn_ge)
        rw [Real.norm_eq_abs]; linarith
      · rw [norm_zero]; positivity
    linarith
  have : CompleteSpace M := hM_cl.completeSpace_coe
  let g (n : ℕ) : M := ⟨f n, hfM n⟩
  have hsumm (u : C₀(ℕ, ℝ)) : Summable fun n ↦ u n • g n := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨A₀, hA₀⟩ := summable_iff_vanishing_norm.1
      (ZeroAtInftyContinuousMap.hasSum_smul_single_one u).summable ((4 / 5 : ℝ) * ε) (by positivity)
    refine ⟨A₀, fun B hB ↦ ?_⟩
    rw [show ‖∑ n ∈ B, u n • g n‖ = ‖∑ n ∈ B, u n • f n‖ by rw [← Submodule.norm_coe]; simp [g]]
    calc ‖∑ n ∈ B, u n • f n‖
        ≤ (5 / 4 : ℝ) * ‖∑ n ∈ B, u n • ZeroAtInftyContinuousMap.single n (1 : ℝ)‖ := hfin_upp B u
      _ < (5 / 4 : ℝ) * ((4 / 5 : ℝ) * ε) := mul_lt_mul_of_pos_left (hA₀ B hB) (by norm_num)
      _ = ε := by ring
  let Tlin : C₀(ℕ, ℝ) →ₗ[ℝ] M :=
    { toFun := fun u ↦ ∑' n, u n • g n
      map_add' := fun u v ↦ by
        have h : (fun n ↦ (u + v) n • g n) = fun n ↦ u n • g n + v n • g n :=
          funext fun n ↦ add_smul (u n) (v n) (g n)
        rw [h]; exact (hsumm u).tsum_add (hsumm v)
      map_smul' := fun c u ↦ by
        have h : (fun n ↦ (c • u) n • g n) = fun n ↦ c • (u n • g n) :=
          funext fun n ↦ mul_smul c (u n) (g n)
        rw [h, RingHom.id_apply]; exact (hsumm u).tsum_const_smul c }
  have hT_upp (u : C₀(ℕ, ℝ)) : ‖Tlin u‖ ≤ (5 / 4 : ℝ) * ‖u‖ := by
    refine le_of_tendsto_of_tendsto (hsumm u).hasSum.tendsto_sum_nat.norm
      (((ZeroAtInftyContinuousMap.hasSum_smul_single_one u).tendsto_sum_nat.norm).const_mul _)
      (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [show ‖∑ i ∈ Finset.range N, u i • g i‖ = ‖∑ i ∈ Finset.range N, u i • f i‖ by
      rw [← Submodule.norm_coe]; simp [g]]
    exact hfin_upp (Finset.range N) u
  have hT_low (u : C₀(ℕ, ℝ)) : (3 / 4 : ℝ) * ‖u‖ ≤ ‖Tlin u‖ := by
    refine le_of_tendsto_of_tendsto
      (((ZeroAtInftyContinuousMap.hasSum_smul_single_one u).tendsto_sum_nat.norm).const_mul _)
      (hsumm u).hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [show ‖∑ i ∈ Finset.range N, u i • g i‖ = ‖∑ i ∈ Finset.range N, u i • f i‖ by
      rw [← Submodule.norm_coe]; simp [g]]
    exact hfin_low (Finset.range N) u
  exact ⟨Tlin.mkContinuous (5 / 4 : ℝ) hT_upp, 3 / 4, by norm_num, hT_low⟩

private lemma isSaturatedBy_zeroAtInfty_of_iteratedDerivedSet_eq_empty.{u} (α : Ordinal.{u}) :
    ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CompactSpace K],
      (Set.univ : Set K)ᵈ[α] = ∅ → NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) C(K, ℝ) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro K _ _ _ hK M _ hM_inf
    rw [iteratedDerivedSet_zero] at hK
    have : IsEmpty K := Set.univ_eq_empty_iff.1 hK
    have : Subsingleton C(K, ℝ) := ⟨fun f g ↦ by ext x; exact (IsEmpty.false x).elim⟩
    exact (hM_inf inferInstance).elim
  | limit γ hγ ih =>
    intro K _ _ _ hK
    rw [iteratedDerivedSet_limit hγ] at hK
    have hcl : ∀ β : Set.Iio γ, IsClosed ((Set.univ : Set K)ᵈ[β.val]) :=
      fun β ↦ isClosed_iteratedDerivedSet isClosed_univ β.val
    have hdisj : Disjoint (Set.univ : Set K) (⋂ β : Set.Iio γ, (Set.univ : Set K)ᵈ[β.val]) := by
      have hInt : (⋂ β : Set.Iio γ, (Set.univ : Set K)ᵈ[β.val]) = ∅ := by
        simpa [Set.iInter_subtype] using hK
      rw [hInt]; exact Set.disjoint_empty _
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun β : Set.Iio γ ↦ (Set.univ : Set K)ᵈ[β.val]) hcl hdisj
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] at hs
      have h0eq : (Set.univ : Set K) = ∅ := disjoint_self.1 hs
      exact ih 0 hγ.bot_lt K (by rwa [iteratedDerivedSet_zero])
    · let β₀ : Set.Iio γ := s.max' hsne
      have hβ₀_eq : (Set.univ : Set K)ᵈ[β₀.val] = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        exact Set.disjoint_left.1 hs (Set.mem_univ x) <|
          Set.mem_iInter₂.2 fun β hβ ↦
            iteratedDerivedSet_antitone (Set.univ : Set K)
              (Finset.le_max' s β hβ) hx
      exact ih β₀.val β₀.property K hβ₀_eq
  | add_one γ ih =>
    intro K _ _ _ hK M hM_cl hM_inf
    classical
    let F : Set K := (Set.univ : Set K)ᵈ[γ]
    have hF_cl : IsClosed F := isClosed_iteratedDerivedSet isClosed_univ γ
    have hF_der : derivedSet F = ∅ := by
      rw [← hF_cl.relDerivedSet_eq, ← iteratedDerivedSet_succ]; exact hK
    have hF_fin : F.Finite := finite_of_isCompact_derivedSet_eq_empty hF_cl.isCompact hF_der
    let M_F : Submodule ℝ C(K, ℝ) := M ⊓ vanishSubmodule K F
    have hMF_cl : IsClosed (M_F : Set C(K, ℝ)) := hM_cl.inter (isClosed_vanishSubmodule F)
    have hMF_inf : ¬ Module.Finite ℝ M_F := by
      intro hfin
      let res : M →ₗ[ℝ] (F → ℝ) :=
        { toFun := fun g p ↦ g.val p.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have : Finite F := hF_fin.to_subtype
      have hker_eq : LinearMap.ker res = M_F.comap M.subtype := by
        ext ⟨g, hg⟩
        simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun h ↦ ⟨hg, fun p hp ↦ congrFun h ⟨p, hp⟩⟩,
          fun ⟨_, h⟩ ↦ funext fun ⟨p, hp⟩ ↦ h p hp⟩
      have hker_fin : Module.Finite ℝ (LinearMap.ker res) := by
        rw [hker_eq]
        let eKer : M_F.comap M.subtype ≃ₗ[ℝ] M_F :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, hx⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact Module.Finite.equiv eKer.symm
      have : Module.Finite ℝ (LinearMap.range res) := inferInstance
      have : Module.Finite ℝ (LinearMap.ker res.rangeRestrict) :=
        (LinearMap.ker_codRestrict _ _ _ : LinearMap.ker res.rangeRestrict = LinearMap.ker res) ▸
          hker_fin
      exact hM_inf (Module.Finite.of_exact (LinearMap.exact_subtype_ker_map res.rangeRestrict)
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
    by_cases hcase : ∃ (U : Set K), IsOpen U ∧ F ⊆ U ∧
        ∃ c > 0, ∀ g : M_F, ∃ p ∈ Uᶜ, c * ‖g‖ ≤ |g.val p|
    · obtain ⟨U, hUo, hFU, c, hc, hlow⟩ := hcase
      have : CompactSpace (Uᶜ : Set K) := isCompact_iff_compactSpace.1 hUo.isClosed_compl.isCompact
      have hUc_der : (Set.univ : Set (Uᶜ : Set K))ᵈ[γ] = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        exact fun x hx ↦ x.property (hFU
            (image_iteratedDerivedSet_subtype_subset Uᶜ γ ⟨x, hx, rfl⟩))
      let resCLM : M_F →L[ℝ] C((Uᶜ : Set K), ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun g ↦ g.val.restrict Uᶜ
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          1 fun g ↦ by
            rw [one_mul]
            exact (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun p ↦ g.val.norm_coe_le_norm p.val
      have hres_low (g : M_F) : c * ‖g‖ ≤ ‖resCLM g‖ := by
        obtain ⟨p, hp, hle⟩ := hlow g
        have hcoe : |g.val p| ≤ ‖resCLM g‖ := by
          have h := (resCLM g).norm_coe_le_norm ⟨p, hp⟩
          rw [Real.norm_eq_abs] at h
          exact h
        exact hle.trans hcoe
      have : CompleteSpace M_F := hMF_cl.completeSpace_coe
      have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ resCLM :=
        ContinuousLinearMap.antilipschitz_of_bound resCLM fun g ↦
          (le_inv_mul_iff₀ hc).2 (hres_low g)
      have hrange_cl : IsClosed (resCLM.range : Set C((Uᶜ : Set K), ℝ)) :=
        hanti.isClosed_range resCLM.uniformContinuous
      let eRange : M_F ≃L[ℝ] resCLM.range := resCLM.equivRange hanti.injective hrange_cl
      have hrange_inf : ¬ Module.Finite ℝ resCLM.range := fun _ ↦
        hMF_inf (Module.Finite.equiv eRange.symm.toLinearEquiv)
      have hcopy_MF : NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) M_F :=
        (NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) eRange.symm).1
          (ih (Uᶜ : Set K) hUc_der resCLM.range hrange_cl hrange_inf)
      exact hcopy_MF.trans ⟨(Submodule.inclusion inf_le_left).mkContinuous 1 fun _ ↦ by
        rw [one_mul]; rfl, 1, zero_lt_one, fun _ ↦ by simp⟩
    · push Not at hcase
      have hMF_ne : ∃ g : C(K, ℝ), g ∈ M_F ∧ ‖g‖ = 1 := by
        have hne : ∃ x : M_F, x ≠ 0 := by
          by_contra hall; push Not at hall
          have : Subsingleton M_F := ⟨fun a b ↦ by rw [hall a, hall b]⟩
          exact hMF_inf inferInstance
        obtain ⟨⟨g, hgMF⟩, hgne⟩ := hne
        have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 fun h ↦ hgne (Subtype.ext h)
        exact ⟨(‖g‖⁻¹ : ℝ) • g, M_F.smul_mem _ hgMF,
          by simp [norm_smul, inv_mul_cancel₀ hg_pos.ne']⟩
      have hstep : ∀ (U : Set K) (_hUo : IsOpen U) (_hFU : F ⊆ U) (ε : ℝ) (_hε : 0 < ε),
          ∃ g : C(K, ℝ), g ∈ M_F ∧ ‖g‖ = 1 ∧ ∀ p ∈ Uᶜ, |g p| < ε := by
        intro U hUo hFU ε hε
        by_cases hne : Uᶜ.Nonempty
        · obtain ⟨⟨g, hgMF⟩, hlt⟩ := hcase U hUo hFU ε hε
          have hg_pos : 0 < ‖g‖ := by
            by_contra hle; push Not at hle
            have hg0 : g = 0 := norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
            obtain ⟨p, hp⟩ := hne
            have h1 := hlt p hp; simp [hg0] at h1
          let g1 : C(K, ℝ) := (‖g‖⁻¹ : ℝ) • g
          refine ⟨g1, M_F.smul_mem _ hgMF, by simp [g1, norm_smul, inv_mul_cancel₀ hg_pos.ne'],
            fun p hp ↦ ?_⟩
          have hcalc : |g1 p| = ‖g‖⁻¹ * |g p| := by simp [g1, abs_mul, abs_of_pos hg_pos]
          rw [hcalc, inv_mul_lt_iff₀ hg_pos, mul_comm]; exact hlt p hp
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          obtain ⟨g, hgMF, hgnorm⟩ := hMF_ne
          exact ⟨g, hgMF, hgnorm, fun p hp ↦ (hne ▸ hp : p ∈ (∅ : Set K)).elim⟩
      let step (n : ℕ) (st : { U : Set K // IsOpen U ∧ F ⊆ U }) :
          { p : C(K, ℝ) × { U : Set K // IsOpen U ∧ F ⊆ U } //
            p.1 ∈ M_F ∧ ‖p.1‖ = 1 ∧ (∀ q ∈ st.valᶜ, |p.1 q| < (1 / 2 : ℝ) ^ (n + 3)) ∧
            p.2.val = st.val ∩ { q : K | |p.1 q| < (1 / 2 : ℝ) ^ (n + 3) } } :=
        let h := hstep st.val st.property.1 st.property.2 ((1 / 2 : ℝ) ^ (n + 3)) (by positivity)
        let fn := h.choose; let hfn := h.choose_spec
        let Unext : Set K := st.val ∩ { q : K | |fn q| < (1 / 2 : ℝ) ^ (n + 3) }
        ⟨(fn, ⟨Unext, st.property.1.inter (isOpen_lt fn.continuous.abs continuous_const), fun p hp ↦
          ⟨st.property.2 hp, by change |fn p| < _; rw [hfn.1.2 p hp, abs_zero]; positivity⟩⟩),
          hfn.1, hfn.2.1, hfn.2.2, rfl⟩
      let state : ℕ → { U : Set K // IsOpen U ∧ F ⊆ U } :=
        Nat.rec ⟨Set.univ, isOpen_univ, Set.subset_univ _⟩ fun n st ↦ (step n st).val.2
      let f : ℕ → C(K, ℝ) := fun n ↦ (step n (state n)).val.1
      have hspec (n : ℕ) : f n ∈ M_F ∧ ‖f n‖ = 1 ∧
          (∀ q ∈ (state n).valᶜ, |f n q| < (1 / 2 : ℝ) ^ (n + 3)) ∧
          (state (n + 1)).val = (state n).val ∩ { q : K | |f n q| < (1 / 2 : ℝ) ^ (n + 3) } :=
        (step n (state n)).property
      have hstate_anti : Antitone (fun n ↦ (state n).val) :=
        antitone_nat_of_succ_le fun n ↦ by rw [(hspec n).2.2.2]; exact Set.inter_subset_left
      have hdisj : ∀ (p : K) (j n : ℕ), j < n →
          (1 / 2 : ℝ) ^ (j + 3) ≤ |f j p| → |f n p| < (1 / 2 : ℝ) ^ (n + 3) := by
        intro p j n hjn hj
        have hp_not_j1 : p ∉ (state (j + 1)).val := by
          rw [(hspec j).2.2.2]; exact fun hmem ↦ hmem.2.not_ge hj
        exact (hspec n).2.2.1 p fun hmem ↦ hp_not_j1 (hstate_anti (Nat.succ_le_of_lt hjn) hmem)
      exact containsCopy_zeroAtInfty_of_almost_disjoint hM_cl f
        (fun n ↦ (hspec n).1.1) (fun n ↦ (hspec n).2.1) hdisj

/-- **Pełczyński–Semadeni theorem (1959)**: if `K` is a countable compact Hausdorff space, then
`C(K, ℝ)` is `C₀(ℕ, ℝ)`-saturated (`IsSaturatedBy ℝ C₀(ℕ, ℝ) C(K, ℝ)`). -/
theorem isSaturatedBy_zeroAtInfty_of_countable_compact.{u} (K : Type u) [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [Countable K] :
    NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) C(K, ℝ) := by
  have hP_empty : perfectKernel (Set.univ : Set K) = ∅ := by
    by_contra hne
    have hP_ne : (perfectKernel (Set.univ : Set K)).Nonempty :=
      Set.ne_empty_iff_nonempty.1 hne
    have hP_perf : Perfect (perfectKernel (Set.univ : Set K)) :=
      perfect_perfectKernel isClosed_univ
    obtain ⟨x, hxP, U, hUo, hUP⟩ :=
      exists_isolated_in_compact_countable hP_perf.isClosed.isCompact hP_ne (Set.to_countable _)
    have hacc := hP_perf.preperfect x hxP
    rw [accPt_iff_nhds] at hacc
    obtain ⟨y, ⟨hyU, hyP⟩, hyx⟩ := hacc U (hUo.mem_nhds (by
      have hsub : {x} ⊆ U ∩ perfectKernel (Set.univ : Set K) := hUP ▸ Subset.rfl
      exact (hsub rfl).1))
    have hy_in : y ∈ U ∩ perfectKernel (Set.univ : Set K) := ⟨hyU, hyP⟩
    rw [hUP, Set.mem_singleton_iff] at hy_in
    exact hyx hy_in
  obtain ⟨α, hα⟩ := iteratedDerivedSet_mem_fixedPoints (Set.univ : Set K)
  refine isSaturatedBy_zeroAtInfty_of_iteratedDerivedSet_eq_empty α K ?_
  rw [← perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints hα]
  exact hP_empty

end PelczynskiSemadeni

end ContinuousMap

/-! ### Section 5: Complemented Universality & Pełczyński's Universal Basis Theorem -/

namespace ContinuousLinearMap

/-- **Pełczyński uniqueness of complemented-universal unconditional spaces**: if `X` and `Y` are
normed spaces over a nontrivially normed field `𝕜` such that `X` embeds complementably in `Y`,
`Y` embeds complementably in `X`, and `Y` is `c₀`-stable (`Y ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ Y)`),
then `X ≃L[𝕜] Y`. -/
theorem nonempty_continuousLinearEquiv_of_complemented_universal {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXY : IsComplementedSubspaceIso 𝕜 X Y)
    (hYX : IsComplementedSubspaceIso 𝕜 Y X)
    (hY_stab : Nonempty (Y ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ Y))) :
    Nonempty (X ≃L[𝕜] Y) :=
  C0DirectSum.nonempty_continuousLinearEquiv_of_c0_pelczynski hXY hYX hY_stab

end ContinuousLinearMap

namespace UnconditionalSchauderBasis

section Universal

/-- An `ℕ`-indexed unconditional Schauder basis `u` of a `𝕜`-normed space `U` is **universal**
(for normalized unconditional Schauder bases of Banach spaces over `𝕜` in the same universe as `𝕜`)
if every normalized `ℕ`-indexed unconditional Schauder basis `b` of any Banach space `X` over `𝕜`
is equivalent to a subsequence of `u`. -/
def IsUniversal.{u} {𝕜 : Type u} {U : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    (u : UnconditionalSchauderBasis ℕ 𝕜 U) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X), b.IsNormalized →
      ∃ (φ : ℕ → ℕ) (T : X ≃L[𝕜] (Submodule.span 𝕜 (Set.range (u ∘ φ))).topologicalClosure),
        StrictMono φ ∧ ∀ n : ℕ, (T (b n) : U) = u (φ n)

/-- Definitional equality for `UnconditionalSchauderBasis.IsUniversal`. -/
theorem isUniversal_def.{u} {𝕜 : Type u} {U : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] (u : UnconditionalSchauderBasis ℕ 𝕜 U) :
    u.IsUniversal =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (b : UnconditionalSchauderBasis ℕ 𝕜 X), b.IsNormalized →
          ∃ (φ : ℕ → ℕ) (T : X ≃L[𝕜] (Submodule.span 𝕜 (Set.range (u ∘ φ))).topologicalClosure),
            StrictMono φ ∧ ∀ n : ℕ, (T (b n) : U) = u (φ n) :=
  rfl

/-- Characterization of `UnconditionalSchauderBasis.IsUniversal`. -/
@[simp, grind =]
theorem isUniversal_iff.{u} {𝕜 : Type u} {U : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] (u : UnconditionalSchauderBasis ℕ 𝕜 U) :
    u.IsUniversal ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (b : UnconditionalSchauderBasis ℕ 𝕜 X), b.IsNormalized →
          ∃ (φ : ℕ → ℕ) (T : X ≃L[𝕜] (Submodule.span 𝕜 (Set.range (u ∘ φ))).topologicalClosure),
            StrictMono φ ∧ ∀ n : ℕ, (T (b n) : U) = u (φ n) :=
  Iff.rfl

/-- **Non-equivalence to a universal unconditional basis** (Pełczyński's Problem 4 pattern):
if `b` is an `ℕ`-indexed unconditional Schauder basis of a Banach space `X` over `ℝ` or `ℂ` such
that every infinite subsequence closed span `[(b_n)_{n ∈ H}]` either contains a copy of
`ℓ^1(ℕ, 𝕜)` or is `C₀(ℕ, 𝕜)`-saturated, then `b` is **not** permutatively equivalent to any
universal unconditional basis `u`. -/
theorem not_isPermutativelyEquivalent_of_forall_subseq_copy_or_saturated.{u}
    {𝕜 : Type u} {X : Type*} {U : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (u : UnconditionalSchauderBasis ℕ 𝕜 U) (hu : u.IsUniversal)
    (hdich : ∀ (φ : ℕ → ℕ), StrictMono φ →
      NormedSpace.ContainsCopy 𝕜 ℓ^1(ℕ, 𝕜)
        (Submodule.span 𝕜 (Set.range (b ∘ φ))).topologicalClosure ∨
      NormedSpace.IsSaturatedBy 𝕜 C₀(ℕ, 𝕜)
        (Submodule.span 𝕜 (Set.range (b ∘ φ))).topologicalClosure) :
    ¬ b.IsPermutativelyEquivalent u := by
  intro hperm
  rw [UnconditionalSchauderBasis.isPermutativelyEquivalent_def] at hperm
  obtain ⟨π, heq⟩ := hperm
  rw [GeneralSchauderBasis.isEquivalent_def] at heq
  obtain ⟨S, hS⟩ := heq
  let b₂ := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top
  have hb₂_norm : b₂.IsNormalized := lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top
  obtain ⟨ψ, T, hψ, _⟩ := hu ℓ^2(ℕ, 𝕜) b₂ hb₂_norm
  let H : Set ℕ := Set.range (π.symm ∘ ψ)
  have : Infinite H := (Set.infinite_range_of_injective
    (π.symm.injective.comp hψ.injective)).to_subtype
  let eH : ℕ ≃ H := (Nat.Subtype.orderIsoOfNat H).toEquiv
  let φ : ℕ → ℕ := fun n ↦ (eH n : ℕ)
  have hφ : StrictMono φ :=
    fun i j hij ↦ Subtype.coe_lt_coe.2 ((Nat.Subtype.orderIsoOfNat H).strictMono hij)
  let M_u : Submodule 𝕜 U := (Submodule.span 𝕜 (Set.range (u ∘ ψ))).topologicalClosure
  let M_b : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range (b ∘ φ))).topologicalClosure
  have hrange_eq : Set.range (b ∘ π.symm ∘ ψ) = Set.range (b ∘ φ) := by
    ext x; constructor
    · rintro ⟨k, rfl⟩; exact ⟨eH.symm ⟨(π.symm ∘ ψ) k, ⟨k, rfl⟩⟩, by simp [φ]⟩
    · rintro ⟨n, rfl⟩; obtain ⟨k, hk⟩ := (eH n).property
      exact ⟨k, congrArg b hk⟩
  have hspan_map : (Submodule.span 𝕜 (Set.range (b ∘ π.symm ∘ ψ))).map S.toLinearMap =
      Submodule.span 𝕜 (Set.range (u ∘ ψ)) := by
    rw [Submodule.map_span]; congr 1; ext y; constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (by simpa using hS (ψ k) : S (b (π.symm (ψ k))) = u (ψ k)).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨b (π.symm (ψ k)), ⟨k, rfl⟩, by simpa using hS (ψ k)⟩
  have hcl_map : (M_b : Set X) = S.symm '' (M_u : Set U) := by
    have hcl1 : (M_b : Set X) =
        closure (Submodule.span 𝕜 (Set.range (b ∘ π.symm ∘ ψ)) : Set X) := by
      simp [M_b, hrange_eq]
    have himg : (Submodule.span 𝕜 (Set.range (b ∘ π.symm ∘ ψ)) : Set X) =
        S.symm '' (Submodule.span 𝕜 (Set.range (u ∘ ψ)) : Set U) := by
      rw [← hspan_map]; ext x; constructor
      · intro hx; exact ⟨S x, ⟨x, hx, rfl⟩, S.symm_apply_apply x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
    rw [hcl1, himg]
    exact (S.symm.toHomeomorph.image_closure _).symm
  have hmem_Mb (y : M_u) : S.symm y.val ∈ M_b := by
    rw [← SetLike.mem_coe, hcl_map]; exact ⟨y.val, y.property, rfl⟩
  have hmem_Mu (x : M_b) : S x.val ∈ M_u := by
    have hx : x.val ∈ S.symm '' (M_u : Set U) := by rw [← hcl_map]; exact x.property
    obtain ⟨y, hy, hyx⟩ := hx; simpa [← hyx] using hy
  let e_b_u : M_b ≃L[𝕜] M_u := ContinuousLinearEquiv.ofContinuousLinearMap
    ((S.toContinuousLinearMap.comp M_b.subtypeL).codRestrict M_u hmem_Mu)
    ((S.symm.toContinuousLinearMap.comp M_u.subtypeL).codRestrict M_b hmem_Mb)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (S.apply_symm_apply y.val))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (S.symm_apply_apply x.val))
  let e_l2_Mb : ℓ^2(ℕ, 𝕜) ≃L[𝕜] M_b := T.trans e_b_u.symm
  have hl2_l1_not : ¬ NormedSpace.ContainsCopy 𝕜 ℓ^1(ℕ, 𝕜) ℓ^2(ℕ, 𝕜) := by
    intro hcopy
    obtain ⟨L, hL_cl, ⟨eL⟩⟩ := NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.1 hcopy
    exact lp.not_surjective_inclusionInDoubleDual_one <|
      eL.surjective_inclusionInDoubleDual_iff.1 <|
        Submodule.surjective_inclusionInDoubleDual L hL_cl
          (lp.surjective_inclusionInDoubleDual (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top)
  have hl2_c0_not : ¬ NormedSpace.IsSaturatedBy 𝕜 C₀(ℕ, 𝕜) ℓ^2(ℕ, 𝕜) := by
    intro hsat
    have hcopy : NormedSpace.ContainsCopy 𝕜 C₀(ℕ, 𝕜) ℓ^2(ℕ, 𝕜) :=
      (hsat ⊤ isClosed_univ fun _ ↦ by
        have : Module.Finite 𝕜 ℓ^2(ℕ, 𝕜) :=
          Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := ℓ^2(ℕ, 𝕜)))
        exact Module.Finite.not_linearIndependent_of_infinite (R := 𝕜)
          (v := fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
          (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := 2))).trans
        ⟨(⊤ : Submodule 𝕜 ℓ^2(ℕ, 𝕜)).subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩
    obtain ⟨M₀, hM₀_cl, ⟨eM₀⟩⟩ := NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.1 hcopy
    exact ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual <|
      eM₀.surjective_inclusionInDoubleDual_iff.1 <|
        Submodule.surjective_inclusionInDoubleDual M₀ hM₀_cl
          (lp.surjective_inclusionInDoubleDual (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top)
  rcases hdich φ hφ with hL1 | hC0
  · exact hl2_l1_not ((NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl 𝕜 ℓ^1(ℕ, 𝕜))
      e_l2_Mb.symm).1 hL1)
  · exact hl2_c0_not ((NormedSpace.IsSaturatedBy.congr (ContinuousLinearEquiv.refl 𝕜 C₀(ℕ, 𝕜))
      e_l2_Mb.symm).1 hC0)

end Universal

end UnconditionalSchauderBasis

