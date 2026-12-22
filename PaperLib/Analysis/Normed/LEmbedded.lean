module

public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# $L$-Embedded Banach Spaces, Hereditary Weak-$*$ Retraction, and $L^1(\mu, \mathbb{R})$

This module develops the theory of $L$-embedded normed and Banach spaces (Harmand, Werner, and
Werner, *M-Ideals in Banach Spaces and Banach Algebras*, Chapter IV): spaces whose canonical image
`LinearMap.range (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap` is an $L$-summand of their
continuous bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`.

Given `hX : NormedSpace.IsLEmbedded 𝕜 X`, uniqueness of bounded linear $L$-projections yields a
canonical $L$-projection `hX.bidualProj` on `StrongDual 𝕜 (StrongDual 𝕜 X)` and a canonical
contractive linear retraction `hX.bidualRetr : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X` satisfying
the $\ell^1$ bidual norm decomposition
`‖Φ - J x‖ = ‖hX.bidualRetr Φ - x‖ + ‖Φ - J (hX.bidualRetr Φ)‖`. We establish completeness of
$L$-embedded spaces, permanence under surjective linear isometries and $1$-complemented subspaces
(Harmand--Werner--Werner Proposition IV.1.5), and hereditary weak-$*$ invariance of the canonical
retraction onto $L$-embedded subspaces `Y ≤ X` (`hX.bidualRetr Φ ∈ Y` whenever `Φ` lies in the
weak-$*$ closure of `J '' Y`, equivalently `Φ ∈ Y^{⊥⊥}`). Finally, we prove that every real
finite-measure $L^1(\mu, \mathbb{R})$ space is $L$-embedded via Yosida--Hewitt extraction of the
countably additive part and Radon--Nikodym differentiation, whereas `C₀(ℕ, ℝ)` is not $L$-embedded.

## Main declarations

* `NormedSpace.IsLEmbedded`, `NormedSpace.isLEmbedded_def`, `NormedSpace.isLEmbedded_iff`,
  `LinearIsometryEquiv.isLEmbedded_iff`,
  `NormedSpace.IsLEmbedded.of_surjective_inclusionInDoubleDual`, `NormedSpace.isLEmbedded_self`
* `NormedSpace.IsLEmbedded.completeSpace`, `NormedSpace.IsLEmbedded.isClosed_submodule`,
  `NormedSpace.IsLEmbedded.bidualProj`, `NormedSpace.IsLEmbedded.bidualRetr`,
  `NormedSpace.IsLEmbedded.bidualRetr_inclusionInDoubleDual`,
  `NormedSpace.IsLEmbedded.inclusionInDoubleDual_bidualRetr`,
  `NormedSpace.IsLEmbedded.norm_bidual_decomp`,
  `NormedSpace.IsLEmbedded.of_isIdempotentElem_norm_le_one`,
  `NormedSpace.IsLEmbedded.of_one_complemented`
* `Submodule.toWeakDual_mem_closure_image_inclusionInDoubleDual_iff`,
  `NormedSpace.IsLEmbedded.bidualRetr_mem_of_forall_dual_eq_zero`,
  `NormedSpace.IsLEmbedded.bidualRetr_mem_of_toWeakDual_mem_closure`
* `MeasureTheory.Lp.isLEmbedded_one_real`,
  `ZeroAtInftyContinuousMap.not_isLEmbedded`,
  `NormedSpace.not_isLEmbedded_zeroAtInftyContinuousMap_nat_real`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal ZeroAtInfty

/-! ### Conjugation of $L$-Summands and Biduals Across Surjective Linear Isometries -/

section LinearIsometryTransfer

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugating an $L$-summand by a `LinearIsometryEquiv` produces an $L$-summand. -/
theorem Submodule.IsLSummand.map_linearIsometryEquiv {S : Submodule 𝕜 E} (hS : S.IsLSummand)
    (e : E ≃ₗᵢ[𝕜] F) : (S.map e.toLinearEquiv.toLinearMap).IsLSummand := by
  rw [Submodule.isLSummand_iff] at hS ⊢
  obtain ⟨P, hP, rfl⟩ := hS
  let Q : F →L[𝕜] F := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨Q, ⟨?_, fun y ↦ ?_⟩, ?_⟩
  · ext y
    have hPP : P (P (e.symm y)) = P (e.symm y) := DFunLike.congr_fun hP.proj.eq (e.symm y)
    change e (P (e.symm (e (P (e.symm y))))) = e (P (e.symm y))
    rw [e.symm_apply_apply, hPP]
  · have h1 : Q • y = e (P (e.symm y)) := rfl
    have h2 : (1 - Q) • y = e ((1 - P) (e.symm y)) := by
      change y - e (P (e.symm y)) = e (e.symm y - P (e.symm y))
      rw [map_sub, e.apply_symm_apply]
    have hPy : ‖e.symm y‖ = ‖P (e.symm y)‖ + ‖(1 - P) (e.symm y)‖ := hP.Lnorm (e.symm y)
    rw [h1, h2, e.norm_map, e.norm_map, ← hPy, e.symm.norm_map]
  · ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨P (e.symm z), ⟨e.symm z, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩; refine ⟨e x, ?_⟩
      change e (P (e.symm (e x))) = e (P x); rw [e.symm_apply_apply]

/-- A `LinearIsometryEquiv` preserves $L$-summands in both directions. -/
theorem LinearIsometryEquiv.isLSummand_map_iff (e : E ≃ₗᵢ[𝕜] F) {S : Submodule 𝕜 E} :
    (S.map e.toLinearEquiv.toLinearMap).IsLSummand ↔ S.IsLSummand := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearIsometryEquiv e⟩
  have h' := h.map_linearIsometryEquiv e.symm
  rwa [← Submodule.map_comp,
    show e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap = LinearMap.id by
      ext x; simp,
    Submodule.map_id] at h'

end LinearIsometryTransfer

private noncomputable def dualLinearIsometryEquiv {𝕜 : Type*} {E : Type*} {F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) : StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 E where
  toFun f := f.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun g := g.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  left_inv f := by ext y; simp
  right_inv g := by ext x; simp
  norm_map' f := le_antisymm
    ((f.opNorm_comp_le _).trans <| (mul_le_mul_of_nonneg_left
      e.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg f)).trans_eq (mul_one _))
    (by
      have hle := (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).opNorm_comp_le
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      rw [show (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap = f by ext y; simp] at hle
      exact hle.trans <| (mul_le_mul_of_nonneg_left
        e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)).trans_eq (mul_one _))

/-! ### Definition of $L$-Embedded Spaces, Canonical Retraction, and $1$-Complemented Subspaces -/

namespace NormedSpace

section Defs

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed vector space `X` over `𝕜` is **$L$-embedded** if its canonical image
`LinearMap.range (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap` is an $L$-summand of its
continuous bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
def IsLEmbedded : Prop :=
  (LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap).IsLSummand

/-- Definitional unfolding of `NormedSpace.IsLEmbedded`. -/
theorem isLEmbedded_def :
    IsLEmbedded 𝕜 X ↔ (LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap).IsLSummand :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsLEmbedded 𝕜 X` as `IsLSummand` of the canonical image in the
bidual. -/
@[simp, grind =]
theorem isLEmbedded_iff :
    IsLEmbedded 𝕜 X ↔ (LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap).IsLSummand :=
  Iff.rfl

/-- Explicit $L$-projection characterization of `NormedSpace.IsLEmbedded`. -/
theorem isLEmbedded_iff_exists :
    IsLEmbedded 𝕜 X ↔
      ∃ P : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X),
        IsLprojection (StrongDual 𝕜 (StrongDual 𝕜 X)) P ∧
          LinearMap.range P.toLinearMap = LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap :=
  (isLEmbedded_def 𝕜 X).trans Submodule.isLSummand_iff

variable {𝕜 X}

/-- Every reflexive space (where `inclusionInDoubleDual 𝕜 X` is surjective) is $L$-embedded. -/
theorem IsLEmbedded.of_surjective_inclusionInDoubleDual
    (h : Surjective (inclusionInDoubleDual 𝕜 X)) : IsLEmbedded 𝕜 X := by
  rw [isLEmbedded_def, LinearMap.range_eq_top.mpr h]
  exact Submodule.isLSummand_top

variable (𝕜) in
/-- The ground field `𝕜` (`ℝ` or `ℂ`) is $L$-embedded over itself. -/
theorem isLEmbedded_self : IsLEmbedded 𝕜 𝕜 :=
  IsLEmbedded.of_surjective_inclusionInDoubleDual fun Φ ↦
    ⟨Φ (ContinuousLinearMap.id 𝕜 𝕜), ContinuousLinearMap.ext fun ψ ↦ by
      have hψ : ψ = ψ 1 • ContinuousLinearMap.id 𝕜 𝕜 :=
        ContinuousLinearMap.ext fun z ↦ by
          change ψ z = ψ 1 * z
          calc ψ z = ψ (z • 1) := by rw [smul_eq_mul, mul_one]
            _ = z * ψ 1 := by rw [map_smul, smul_eq_mul]
            _ = ψ 1 * z := mul_comm _ _
      conv_rhs => rw [hψ]
      rw [map_smul, smul_eq_mul, mul_comm, dual_def]
      conv_lhs => rw [hψ]
      simp [smul_eq_mul, mul_comm]⟩

end Defs

end NormedSpace

/-- Being $L$-embedded is invariant under surjective linear isometries (`LinearIsometryEquiv`). -/
theorem LinearIsometryEquiv.isLEmbedded_iff {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) : NormedSpace.IsLEmbedded 𝕜 X ↔ NormedSpace.IsLEmbedded 𝕜 Y := by
  let e₂ : StrongDual 𝕜 (StrongDual 𝕜 X) ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    dualLinearIsometryEquiv (dualLinearIsometryEquiv e)
  rw [NormedSpace.isLEmbedded_def, NormedSpace.isLEmbedded_def, ← e₂.isLSummand_map_iff]
  suffices Submodule.map e₂.toLinearEquiv.toLinearMap
      (LinearMap.range (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap) =
      LinearMap.range (NormedSpace.inclusionInDoubleDual 𝕜 Y).toLinearMap by rw [this]
  ext Ψ
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨Φ, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, ContinuousLinearMap.ext fun g ↦ congrArg g (e.symm_symm_apply x)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨NormedSpace.inclusionInDoubleDual 𝕜 X (e.symm y), ⟨e.symm y, rfl⟩,
      ContinuousLinearMap.ext fun g ↦ congrArg g (e.apply_symm_apply y)⟩

namespace NormedSpace

namespace IsLEmbedded

section CanonicalRetraction

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every $L$-embedded normed space is automatically complete (`CompleteSpace X`), because
`inclusionInDoubleDualLi` embeds `X` isometrically onto an $L$-summand (hence closed subspace) of
the complete bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
theorem completeSpace (hX : IsLEmbedded 𝕜 X) : CompleteSpace X := by
  have hclosed : IsClosed (range (inclusionInDoubleDual 𝕜 X)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      Submodule.IsLSummand.isClosed hX
  exact (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.completeSpace
    hclosed.isComplete

/-- Every $L$-embedded subspace `Y` of a normed space `X` is norm closed in `X`. -/
theorem isClosed_submodule {Y : Submodule 𝕜 X} (hY : IsLEmbedded 𝕜 Y) : IsClosed (Y : Set X) :=
  (completeSpace_coe_iff_isComplete.mp hY.completeSpace).isClosed

/-- The unique bounded linear $L$-projection on `StrongDual 𝕜 (StrongDual 𝕜 X)` onto the canonical
image of `X`. -/
noncomputable def bidualProj (hX : IsLEmbedded 𝕜 X) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  hX.existsUnique.choose

/-- `hX.bidualProj` is an $L$-projection on `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
theorem isLProjection_bidualProj (hX : IsLEmbedded 𝕜 X) :
    IsLprojection (StrongDual 𝕜 (StrongDual 𝕜 X)) hX.bidualProj :=
  hX.existsUnique.choose_spec.1.1

/-- The range of `hX.bidualProj` is `LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap`. -/
theorem range_bidualProj (hX : IsLEmbedded 𝕜 X) :
    LinearMap.range hX.bidualProj.toLinearMap =
      LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap :=
  hX.existsUnique.choose_spec.1.2

/-- Uniqueness of `hX.bidualProj`: any $L$-projection on `X**` with range equal to the canonical
image of `X` coincides with `hX.bidualProj`. -/
theorem bidualProj_eq_of_isLProjection (hX : IsLEmbedded 𝕜 X)
    {P : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hP : IsLprojection (StrongDual 𝕜 (StrongDual 𝕜 X)) P)
    (hrange : LinearMap.range P.toLinearMap =
      LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap) :
    P = hX.bidualProj :=
  hX.existsUnique.unique ⟨hP, hrange⟩ hX.existsUnique.choose_spec.1

/-- `hX.bidualProj` fixes every element of the canonical bidual image. -/
@[simp, grind =]
theorem bidualProj_inclusionInDoubleDual (hX : IsLEmbedded 𝕜 X) (x : X) :
    hX.bidualProj (inclusionInDoubleDual 𝕜 X x) = inclusionInDoubleDual 𝕜 X x := by
  have hx : inclusionInDoubleDual 𝕜 X x ∈ LinearMap.range hX.bidualProj.toLinearMap := by
    rw [hX.range_bidualProj]
    exact ⟨x, rfl⟩
  exact (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap
      hX.isLProjection_bidualProj.proj)).mp hx

/-- Idempotence of `hX.bidualProj` on elements of the bidual. -/
@[simp]
theorem bidualProj_idem (hX : IsLEmbedded 𝕜 X) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    hX.bidualProj (hX.bidualProj Φ) = hX.bidualProj Φ :=
  DFunLike.congr_fun hX.isLProjection_bidualProj.proj.eq Φ

/-- Operator-norm contractivity `‖hX.bidualProj‖ ≤ 1`. -/
theorem opNorm_bidualProj_le_one (hX : IsLEmbedded 𝕜 X) : ‖hX.bidualProj‖ ≤ 1 :=
  hX.isLProjection_bidualProj.opNorm_le_one

/-- The canonical contractive linear retraction `StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X` of an
$L$-embedded space `X`, characterized by `inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ) =
hX.bidualProj Φ`. -/
noncomputable def bidualRetr (hX : IsLEmbedded 𝕜 X) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] X :=
  let r_lin := LinearMap.codRestrictOfInjective hX.bidualProj.toLinearMap
    (inclusionInDoubleDual 𝕜 X).toLinearMap (inclusionInDoubleDualLi 𝕜 (E := X)).injective
    fun Φ ↦ hX.range_bidualProj ▸ LinearMap.mem_range_self hX.bidualProj.toLinearMap Φ
  r_lin.mkContinuous 1 fun Φ ↦ by
    have heq : inclusionInDoubleDual 𝕜 X (r_lin Φ) = hX.bidualProj Φ :=
      LinearMap.codRestrictOfInjective_comp_apply hX.bidualProj.toLinearMap
        (inclusionInDoubleDual 𝕜 X).toLinearMap (inclusionInDoubleDualLi 𝕜 (E := X)).injective _ Φ
    rw [one_mul, ← (inclusionInDoubleDualLi 𝕜 (E := X)).norm_map]
    change ‖inclusionInDoubleDual 𝕜 X (r_lin Φ)‖ ≤ ‖Φ‖
    exact heq ▸ hX.isLProjection_bidualProj.norm_smul_le Φ

/-- Embedding `hX.bidualRetr Φ` back into the bidual recovers `hX.bidualProj Φ`. -/
@[simp, grind =]
theorem inclusionInDoubleDual_bidualRetr (hX : IsLEmbedded 𝕜 X)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ) = hX.bidualProj Φ :=
  LinearMap.codRestrictOfInjective_comp_apply hX.bidualProj.toLinearMap
    (inclusionInDoubleDual 𝕜 X).toLinearMap (inclusionInDoubleDualLi 𝕜 (E := X)).injective _ Φ

/-- `hX.bidualRetr` is a left inverse to `inclusionInDoubleDual 𝕜 X`. -/
@[simp, grind =]
theorem bidualRetr_inclusionInDoubleDual (hX : IsLEmbedded 𝕜 X) (x : X) :
    hX.bidualRetr (inclusionInDoubleDual 𝕜 X x) = x :=
  (inclusionInDoubleDualLi 𝕜 (E := X)).injective <| by
    change inclusionInDoubleDual 𝕜 X _ = inclusionInDoubleDual 𝕜 X x
    rw [hX.inclusionInDoubleDual_bidualRetr, hX.bidualProj_inclusionInDoubleDual]

/-- `hX.bidualRetr` absorbs `hX.bidualProj`. -/
@[simp]
theorem bidualRetr_bidualProj (hX : IsLEmbedded 𝕜 X) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    hX.bidualRetr (hX.bidualProj Φ) = hX.bidualRetr Φ :=
  (inclusionInDoubleDualLi 𝕜 (E := X)).injective <| by
    change inclusionInDoubleDual 𝕜 X _ = inclusionInDoubleDual 𝕜 X _
    rw [hX.inclusionInDoubleDual_bidualRetr, hX.bidualProj_idem,
      hX.inclusionInDoubleDual_bidualRetr]

/-- Operator-norm contractivity `‖hX.bidualRetr‖ ≤ 1`. -/
theorem opNorm_bidualRetr_le_one (hX : IsLEmbedded 𝕜 X) : ‖hX.bidualRetr‖ ≤ 1 :=
  hX.bidualRetr.opNorm_le_bound zero_le_one fun Φ ↦ by
    rw [one_mul, ← (inclusionInDoubleDualLi 𝕜 (E := X)).norm_map]
    change ‖inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ)‖ ≤ ‖Φ‖
    rw [hX.inclusionInDoubleDual_bidualRetr]
    exact hX.isLProjection_bidualProj.norm_smul_le Φ

/-- **Bidual $\ell^1$ norm decomposition**: for every `Φ : StrongDual 𝕜 (StrongDual 𝕜 X)` and every
`x : X`, `‖Φ - J x‖ = ‖hX.bidualRetr Φ - x‖ + ‖Φ - J (hX.bidualRetr Φ)‖`. -/
theorem norm_bidual_decomp (hX : IsLEmbedded 𝕜 X) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (x : X) :
    ‖Φ - inclusionInDoubleDual 𝕜 X x‖ =
      ‖hX.bidualRetr Φ - x‖ + ‖Φ - inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ)‖ := by
  have h1 : hX.bidualProj • (Φ - inclusionInDoubleDual 𝕜 X x) =
      inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ - x) := by
    change hX.bidualProj (Φ - inclusionInDoubleDual 𝕜 X x) = _
    rw [map_sub, hX.bidualProj_inclusionInDoubleDual, ← hX.inclusionInDoubleDual_bidualRetr,
      map_sub]
  have h2 : (1 - hX.bidualProj) • (Φ - inclusionInDoubleDual 𝕜 X x) =
      Φ - inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ) := by
    change (Φ - inclusionInDoubleDual 𝕜 X x) - hX.bidualProj (Φ - inclusionInDoubleDual 𝕜 X x) = _
    rw [map_sub, hX.bidualProj_inclusionInDoubleDual, ← hX.inclusionInDoubleDual_bidualRetr]; abel
  rw [hX.isLProjection_bidualProj.Lnorm (Φ - inclusionInDoubleDual 𝕜 X x), h1, h2]
  exact congrArg (· + _) ((inclusionInDoubleDualLi 𝕜 (E := X)).norm_map (hX.bidualRetr Φ - x))

/-- Norm decomposition of a bidual element `Φ`:
`‖Φ‖ = ‖hX.bidualRetr Φ‖ + ‖Φ - inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ)‖`. -/
theorem norm_bidual_eq (hX : IsLEmbedded 𝕜 X) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ‖Φ‖ = ‖hX.bidualRetr Φ‖ + ‖Φ - inclusionInDoubleDual 𝕜 X (hX.bidualRetr Φ)‖ := by
  simpa using hX.norm_bidual_decomp Φ 0

/-- **Harmand--Werner--Werner Proposition IV.1.5** (explicit projection form): every
$1$-complemented subspace `Y` of an $L$-embedded space `X` (the range of an idempotent bounded
linear projection `Q : X →L[𝕜] X` with `‖Q‖ ≤ 1`) is itself $L$-embedded. -/
theorem of_isIdempotentElem_norm_le_one (hX : IsLEmbedded 𝕜 X) {Y : Submodule 𝕜 X}
    {Q : X →L[𝕜] X} (hQ_idem : IsIdempotentElem Q) (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_range : LinearMap.range Q.toLinearMap = Y) : IsLEmbedded 𝕜 Y := by
  rw [isLEmbedded_iff_exists]
  let qY : X →L[𝕜] Y := Q.codRestrict Y fun x ↦ hQ_range ▸ LinearMap.mem_range_self Q.toLinearMap x
  let ι : Y →L[𝕜] X := Y.subtypeL
  have hιq : ι.comp qY = Q := by ext x; rfl
  have hqι : qY.comp ι = ContinuousLinearMap.id 𝕜 Y := by
    ext y
    exact (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ_idem)).mp (hQ_range.symm ▸ y.property)
  let ι2 : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 ι)
  let qY2 : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 qY)
  let Q2 : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Q)
  have hqι2 : qY2.comp ι2 = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 Y)) := by
    ext Ψ φ; change Ψ (φ.comp (qY.comp ι)) = Ψ φ; rw [hqι]; rfl
  have hιq2 : ι2.comp qY2 = Q2 := by
    ext Φ ψ; change Φ (ψ.comp (ι.comp qY)) = Φ (ψ.comp Q); rw [hιq]
  have hQ2_norm : ‖Q2‖ ≤ 1 := by
    dsimp only [Q2]; rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp]
    exact hQ_norm
  have hqY_norm : ‖qY‖ ≤ 1 := qY.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖Q x‖ ≤ 1 * ‖x‖
    exact (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg x))
  have hι2_norm (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) : ‖ι2 Ψ‖ = ‖Ψ‖ := by
    refine le_antisymm ?_ ?_
    · have hι_le : ‖ι2‖ ≤ 1 := by
        dsimp only [ι2]; rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp]
        exact Y.norm_subtypeL_le
      exact (ι2.le_opNorm Ψ).trans ((mul_le_mul_of_nonneg_right hι_le (norm_nonneg Ψ)).trans_eq
        (one_mul _))
    · have hq2_le : ‖qY2‖ ≤ 1 := by
        dsimp only [qY2]; rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp]
        exact hqY_norm
      calc ‖Ψ‖ = ‖qY2 (ι2 Ψ)‖ := by rw [← ContinuousLinearMap.comp_apply, hqι2]; rfl
        _ ≤ ‖qY2‖ * ‖ι2 Ψ‖ := qY2.le_opNorm (ι2 Ψ)
        _ ≤ ‖ι2 Ψ‖ := (mul_le_mul_of_nonneg_right hq2_le (norm_nonneg _)).trans_eq (one_mul _)
  let P := hX.bidualProj
  let PY : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    qY2.comp (P.comp ι2)
  have hcomm (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
      P (ι2 Ψ) = inclusionInDoubleDual 𝕜 X (ι (qY (hX.bidualRetr (ι2 Ψ)))) ∧
        ι2 (PY Ψ) = P (ι2 Ψ) := by
    set Φ := ι2 Ψ
    set x := hX.bidualRetr Φ
    set xs := Φ - inclusionInDoubleDual 𝕜 X x
    have hQ2Φ : Q2 Φ = Φ := by
      rw [← hιq2]; change ι2 (qY2 (ι2 Ψ)) = ι2 Ψ
      rw [← ContinuousLinearMap.comp_apply qY2 ι2 Ψ, hqι2]; rfl
    have hPxs : P xs = 0 := by
      change P (Φ - inclusionInDoubleDual 𝕜 X x) = 0
      rw [map_sub, hX.bidualProj_inclusionInDoubleDual, hX.inclusionInDoubleDual_bidualRetr,
        sub_self]
    have h1Pxs : (1 : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] _) xs - P xs = xs := by
      rw [hPxs, sub_zero]; rfl
    have hQ2_jx : Q2 (inclusionInDoubleDual 𝕜 X x) = inclusionInDoubleDual 𝕜 X (Q x) :=
      ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual Q x
    have hxs_eq : xs = (1 - P) (Q2 xs) := by
      have hsub : Φ = inclusionInDoubleDual 𝕜 X x + xs := by simp [xs]
      have h1 : (1 - P) Φ = (1 - P) (Q2 Φ) := congrArg (fun Θ ↦ (1 - P) Θ) hQ2Φ.symm
      have h1P_jx (z : X) : (1 - P) (inclusionInDoubleDual 𝕜 X z) = 0 := by
        change inclusionInDoubleDual 𝕜 X z - P (inclusionInDoubleDual 𝕜 X z) = 0
        rw [hX.bidualProj_inclusionInDoubleDual, sub_self]
      have h1Pxs' : (1 - P) xs = xs := h1Pxs
      rw [hsub, map_add, map_add Q2, hQ2_jx, map_add, h1P_jx x, h1P_jx (Q x), zero_add, zero_add,
        h1Pxs'] at h1
      exact h1
    have hQ2xs_le : ‖Q2 xs‖ ≤ ‖xs‖ :=
      (Q2.le_opNorm xs).trans ((mul_le_mul_of_nonneg_right hQ2_norm (norm_nonneg xs)).trans_eq
        (one_mul _))
    have hdecomp := hX.isLProjection_bidualProj.Lnorm (Q2 xs)
    change ‖Q2 xs‖ = ‖P (Q2 xs)‖ + ‖(1 - P) (Q2 xs)‖ at hdecomp
    rw [← hxs_eq] at hdecomp
    have hPQ2xs : P (Q2 xs) = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    have hx_eq : P Φ = inclusionInDoubleDual 𝕜 X (Q x) := by
      have hsub : Φ = inclusionInDoubleDual 𝕜 X x + xs := by simp [xs]
      have h1 : P Φ = P (Q2 Φ) := congrArg P hQ2Φ.symm
      rw [h1, hsub, map_add, hQ2_jx, map_add, hX.bidualProj_inclusionInDoubleDual, hPQ2xs, add_zero]
    have hPΦ : P Φ = inclusionInDoubleDual 𝕜 X (ι (qY x)) := by rwa [← hιq] at hx_eq
    refine ⟨hPΦ, ?_⟩
    change ι2 (qY2 (P Φ)) = P Φ
    have hQ2_iq : Q2 (inclusionInDoubleDual 𝕜 X (ι (qY x))) =
        inclusionInDoubleDual 𝕜 X (Q (ι (qY x))) :=
      ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual Q _
    rw [← ContinuousLinearMap.comp_apply ι2 qY2 (P Φ), hιq2, hPΦ, hQ2_iq,
      ← ContinuousLinearMap.comp_apply Q, ← hιq, ContinuousLinearMap.comp_assoc, hqι,
      ContinuousLinearMap.comp_id]
  refine ⟨PY, ⟨?_, fun Ψ ↦ ?_⟩, ?_⟩
  · ext Ψ φ
    change qY2 (P (ι2 (PY Ψ))) φ = PY Ψ φ
    rw [(hcomm Ψ).2, hX.bidualProj_idem]; rfl
  · have h1 : ι2 (PY • Ψ) = P • (ι2 Ψ) := (hcomm Ψ).2
    have h2 : ι2 ((1 - PY) • Ψ) = (1 - P) • (ι2 Ψ) := by
      change ι2 (Ψ - PY Ψ) = ι2 Ψ - P (ι2 Ψ)
      rw [map_sub, (hcomm Ψ).2]
    rw [← hι2_norm Ψ, ← hι2_norm (PY • Ψ), ← hι2_norm ((1 - PY) • Ψ), h1, h2]
    exact hX.isLProjection_bidualProj.Lnorm (ι2 Ψ)
  · ext Ψ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨Θ, rfl⟩
      refine ⟨qY (hX.bidualRetr (ι2 Θ)), ?_⟩
      change inclusionInDoubleDual 𝕜 Y _ = qY2 (P (ι2 Θ))
      rw [(hcomm Θ).1]
      have hq_j : qY2 (inclusionInDoubleDual 𝕜 X (ι (qY (hX.bidualRetr (ι2 Θ))))) =
          inclusionInDoubleDual 𝕜 Y (qY (ι (qY (hX.bidualRetr (ι2 Θ))))) :=
        ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual qY _
      rw [hq_j, ← ContinuousLinearMap.comp_apply qY ι, hqι, ContinuousLinearMap.id_apply]
    · rintro ⟨y, rfl⟩
      refine ⟨inclusionInDoubleDual 𝕜 Y y, ?_⟩
      change qY2 (P (ι2 (inclusionInDoubleDual 𝕜 Y y))) = inclusionInDoubleDual 𝕜 Y y
      have hι_j : ι2 (inclusionInDoubleDual 𝕜 Y y) = inclusionInDoubleDual 𝕜 X (ι y) :=
        ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual ι y
      have hq_j : qY2 (inclusionInDoubleDual 𝕜 X (ι y)) = inclusionInDoubleDual 𝕜 Y (qY (ι y)) :=
        ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual qY (ι y)
      rw [hι_j, hX.bidualProj_inclusionInDoubleDual, hq_j,
        ← ContinuousLinearMap.comp_apply qY ι y, hqι, ContinuousLinearMap.id_apply]

/-- **Harmand--Werner--Werner Proposition IV.1.5** ($1$-complemented existential form): if `X` is
$L$-embedded and `Y ≤ X` is $1$-complemented (`∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ ‖Q‖ ≤ 1 ∧
LinearMap.range Q.toLinearMap = Y`), then `Y` is $L$-embedded. -/
theorem of_one_complemented (hX : IsLEmbedded 𝕜 X) {Y : Submodule 𝕜 X}
    (hY : ∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ ‖Q‖ ≤ 1 ∧ LinearMap.range Q.toLinearMap = Y) :
    IsLEmbedded 𝕜 Y := by
  obtain ⟨Q, hQi, hQn, hQr⟩ := hY
  exact hX.of_isIdempotentElem_norm_le_one hQi hQn hQr

end CanonicalRetraction

end IsLEmbedded

end NormedSpace

/-! ### Hereditary Weak-$*$ Invariance of the Canonical Bidual Retraction -/

namespace Submodule

section WeakStarClosure

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Bipolar characterization of the weak-$*$ closure of a subspace `Y ≤ X` inside the bidual:
`StrongDual.toWeakDual Φ` lies in the weak-$*$ closure of `J '' Y` if and only if `Φ` annihilates
every `ψ : StrongDual 𝕜 X` vanishing on `Y` (`Φ ∈ Y^{⊥⊥}`). -/
theorem toWeakDual_mem_closure_image_inclusionInDoubleDual_iff (Y : Submodule 𝕜 X)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    StrongDual.toWeakDual Φ ∈
        closure (StrongDual.toWeakDual '' (NormedSpace.inclusionInDoubleDual 𝕜 X '' (Y : Set X))) ↔
      ∀ ψ : StrongDual 𝕜 X, (∀ y ∈ Y, ψ y = 0) → Φ ψ = 0 := by
  let G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    Y.map (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap
  have himg : StrongDual.toWeakDual '' (NormedSpace.inclusionInDoubleDual 𝕜 X '' (Y : Set X)) =
      ((G.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 (StrongDual 𝕜 X))) :
        Set (WeakDual 𝕜 (StrongDual 𝕜 X))) := by
    ext w
    simp [G, Set.mem_image]
  have hpre : G.orthogonalBilin (topDualPairing 𝕜 (StrongDual 𝕜 X)) =
      Y.orthogonalBilin (topDualPairing 𝕜 X).flip := by
    ext ψ
    simp only [mem_orthogonalBilin, topDualPairing_apply, LinearMap.flip_apply, G, mem_map,
      ContinuousLinearMap.coe_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      NormedSpace.dual_def]
  rw [himg, ← Submodule.topologicalClosure_coe, SetLike.mem_coe,
    ← Submodule.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure, hpre, mem_map]
  refine ⟨?_, fun h ↦ ⟨Φ, mem_orthogonalBilin.mpr fun ψ hψ ↦ h ψ (mem_orthogonalBilin.mp hψ), rfl⟩⟩
  rintro ⟨Ψ, hΨ, hΨeq⟩
  have hΦΨ : Ψ = Φ := StrongDual.toWeakDual.injective hΨeq
  subst hΦΨ
  exact fun ψ hψ ↦ mem_orthogonalBilin.mp hΨ ψ (mem_orthogonalBilin.mpr hψ)

end WeakStarClosure

end Submodule

namespace NormedSpace.IsLEmbedded

section HereditaryWeakStar

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Isometric identification of `StrongDual 𝕜 (StrongDual 𝕜 Y)` with `Y^{⊥⊥}` inside
`StrongDual 𝕜 (StrongDual 𝕜 X)` via the bitranspose of `Y.subtypeL` and Hahn--Banach extension. -/
private lemma bidual_subtypeL_isometry_and_surjective_on_bipolar (Y : Submodule 𝕜 X) :
    let ι2 : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)
    (∀ Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y), ‖ι2 Ψ‖ = ‖Ψ‖) ∧
      ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
        (∀ ψ : StrongDual 𝕜 X, (∀ y ∈ Y, ψ y = 0) → Φ ψ = 0) →
          ∃ Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y), ι2 Ψ = Φ := by
  intro ι2
  refine ⟨fun Ψ ↦ le_antisymm ?_ ?_, fun Φ hΦ ↦ ?_⟩
  · have hle : ‖ι2‖ ≤ 1 := by
      dsimp only [ι2]
      rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp]
      exact Y.norm_subtypeL_le
    exact (ι2.le_opNorm Ψ).trans
      ((mul_le_mul_of_nonneg_right hle (norm_nonneg Ψ)).trans_eq (one_mul _))
  · refine Ψ.opNorm_le_bound (norm_nonneg (ι2 Ψ)) fun φ ↦ ?_
    obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq Y φ
    have heval : Ψ φ = (ι2 Ψ) ψ := by
      change Ψ φ = Ψ (ψ.comp Y.subtypeL); congr 1; ext y; exact (hψ_ext y).symm
    rw [heval, ← hψ_norm]; exact (ι2 Ψ).le_opNorm ψ
  · let Yperp : Submodule 𝕜 (StrongDual 𝕜 X) := Y.orthogonalBilin (topDualPairing 𝕜 X).flip
    let Φq_lin : (StrongDual 𝕜 X ⧸ Yperp) →ₗ[𝕜] 𝕜 :=
      Yperp.liftQ Φ.toLinearMap fun ψ hψ ↦ hΦ ψ (Submodule.mem_orthogonalBilin.mp hψ)
    have hΦq_bound : ∀ q : StrongDual 𝕜 X ⧸ Yperp, ‖Φq_lin q‖ ≤ ‖Φ‖ * ‖q‖ := fun q ↦ by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      by_cases hΦ0 : ‖Φ‖ = 0
      · obtain ⟨ψ, rfl⟩ := Yperp.mkQ_surjective q
        have h0 : Φq_lin (Yperp.mkQ ψ) = 0 := by simp [Φq_lin, norm_eq_zero.mp hΦ0]
        rw [h0, norm_zero, hΦ0, zero_mul, zero_add]; exact hε
      · have hΦpos : 0 < ‖Φ‖ := lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm hΦ0)
        obtain ⟨ψ, hψq, hψ_lt⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hΦpos)
        calc ‖Φq_lin q‖ = ‖Φ ψ‖ := by rw [← hψq]; rfl
          _ ≤ ‖Φ‖ * ‖ψ‖ := Φ.le_opNorm ψ
          _ < ‖Φ‖ * (‖q‖ + ε / ‖Φ‖) := mul_lt_mul_of_pos_left hψ_lt hΦpos
          _ = ‖Φ‖ * ‖q‖ + ε := by field_simp
    let Φq : StrongDual 𝕜 (StrongDual 𝕜 X ⧸ Yperp) := Φq_lin.mkContinuous ‖Φ‖ hΦq_bound
    let eqY := Y.quotientAnnihilatorEquivDual.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨Φq.comp eqY, ContinuousLinearMap.ext fun ψ ↦ ?_⟩
    change Φq (Y.quotientAnnihilatorEquivDual.symm (ψ.comp Y.subtypeL)) = Φ ψ
    rw [Submodule.quotientAnnihilatorEquivDual_symm_comp_subtypeL]; rfl

private lemma norm_add_smul_eq_of_unit_singular (hX : IsLEmbedded 𝕜 X) {Y : Submodule 𝕜 X}
    (hY : IsLEmbedded 𝕜 Y) {ys : StrongDual 𝕜 (StrongDual 𝕜 Y)} (hys_norm : ‖ys‖ = 1)
    (hPY_ys : hY.bidualProj ys = 0)
    (hι2_norm : ∀ Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y),
      ‖(ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)) Ψ‖ = ‖Ψ‖)
    (y : Y) (c : 𝕜) :
    let ι2 : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)
    let x₀ : X := hX.bidualRetr (ι2 ys)
    ‖(y : X) + c • x₀‖ = ‖(y : X)‖ + ‖c‖ * ‖x₀‖ := by
  intro ι2 x₀
  set xs : StrongDual 𝕜 (StrongDual 𝕜 X) := ι2 ys - inclusionInDoubleDual 𝕜 X x₀
  have hxs_norm : ‖xs‖ = 1 - ‖x₀‖ := by
    have h1 := hX.norm_bidual_eq (ι2 ys); rw [hι2_norm ys, hys_norm] at h1
    linarith [show ‖ι2 ys - inclusionInDoubleDual 𝕜 X x₀‖ = ‖xs‖ from rfl]
  have hPX_xs : hX.bidualProj xs = 0 := by
    change hX.bidualProj (ι2 ys - inclusionInDoubleDual 𝕜 X x₀) = 0
    rw [map_sub, hX.bidualProj_inclusionInDoubleDual, hX.inclusionInDoubleDual_bidualRetr, sub_self]
  have hnormJY (w : Y) : ‖inclusionInDoubleDual 𝕜 Y w‖ = ‖(w : X)‖ :=
    ((inclusionInDoubleDualLi 𝕜 (E := Y)).norm_map w).trans (Submodule.norm_coe w)
  have hnormJX (z : X) : ‖inclusionInDoubleDual 𝕜 X z‖ = ‖z‖ :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).norm_map z
  have hY_eq : ‖inclusionInDoubleDual 𝕜 Y y + c • ys‖ = ‖(y : X)‖ + ‖c‖ := by
    set uY := inclusionInDoubleDual 𝕜 Y y
    have hd := hY.isLProjection_bidualProj.Lnorm (uY + c • ys)
    have hp1 : hY.bidualProj • (uY + c • ys) = uY := by
      change hY.bidualProj (uY + c • ys) = uY
      rw [map_add, map_smul, hY.bidualProj_inclusionInDoubleDual, hPY_ys, smul_zero, add_zero]
    have hp2 : (1 - hY.bidualProj) • (uY + c • ys) = c • ys := by
      change (uY + c • ys) - hY.bidualProj (uY + c • ys) = c • ys
      rw [map_add, map_smul, hY.bidualProj_inclusionInDoubleDual, hPY_ys, smul_zero, add_zero,
        add_sub_cancel_left]
    rwa [hp1, hp2, hnormJY, norm_smul, hys_norm, mul_one] at hd
  have hX_id : ι2 (inclusionInDoubleDual 𝕜 Y y + c • ys) =
      inclusionInDoubleDual 𝕜 X ((y : X) + c • x₀) + c • xs := by
    have hι_y : ι2 (inclusionInDoubleDual 𝕜 Y y) = inclusionInDoubleDual 𝕜 X (y : X) :=
      ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual Y.subtypeL y
    rw [map_add, map_smul, hι_y, show ι2 ys = inclusionInDoubleDual 𝕜 X x₀ + xs by simp [xs],
      smul_add, ← add_assoc, ← map_smul (inclusionInDoubleDual 𝕜 X),
      ← map_add (inclusionInDoubleDual 𝕜 X)]
  have hX_eq : ‖inclusionInDoubleDual 𝕜 X ((y : X) + c • x₀) + c • xs‖ =
      ‖(y : X) + c • x₀‖ + ‖c‖ * (1 - ‖x₀‖) := by
    set u := inclusionInDoubleDual 𝕜 X ((y : X) + c • x₀)
    have hd := hX.isLProjection_bidualProj.Lnorm (u + c • xs)
    have hp1 : hX.bidualProj • (u + c • xs) = u := by
      change hX.bidualProj (u + c • xs) = u
      rw [map_add, map_smul, hX.bidualProj_inclusionInDoubleDual, hPX_xs, smul_zero, add_zero]
    have hp2 : (1 - hX.bidualProj) • (u + c • xs) = c • xs := by
      change (u + c • xs) - hX.bidualProj (u + c • xs) = c • xs
      rw [map_add, map_smul, hX.bidualProj_inclusionInDoubleDual, hPX_xs, smul_zero, add_zero,
        add_sub_cancel_left]
    rwa [hp1, hp2, hnormJX, norm_smul, hxs_norm] at hd
  have heq := (hι2_norm (inclusionInDoubleDual 𝕜 Y y + c • ys)).symm.trans
    (congrArg norm hX_id |>.trans hX_eq)
  rw [hY_eq] at heq; linarith

/-- **Hereditary weak-$*$ invariance of the bidual retraction** (annihilator / bipolar form): if
`X` is an $L$-embedded normed space over `𝕜` (`ℝ` or `ℂ`), `Y ≤ X` is an $L$-embedded subspace,
and `Φ : StrongDual 𝕜 (StrongDual 𝕜 X)` annihilates `Y^⊥` (`∀ ψ : StrongDual 𝕜 X,
(∀ y ∈ Y, ψ y = 0) → Φ ψ = 0`), then `hX.bidualRetr Φ ∈ Y`. -/
theorem bidualRetr_mem_of_forall_dual_eq_zero (hX : IsLEmbedded 𝕜 X) {Y : Submodule 𝕜 X}
    (hY : IsLEmbedded 𝕜 Y) {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΦ : ∀ ψ : StrongDual 𝕜 X, (∀ y ∈ Y, ψ y = 0) → Φ ψ = 0) :
    hX.bidualRetr Φ ∈ Y := by
  let ι2 : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)
  obtain ⟨hι2_norm, hι2_surj⟩ := bidual_subtypeL_isometry_and_surjective_on_bipolar Y
  obtain ⟨Ψ, rfl⟩ := hι2_surj Φ hΦ
  set y₀ : Y := hY.bidualRetr Ψ
  set ys₀ : StrongDual 𝕜 (StrongDual 𝕜 Y) := Ψ - inclusionInDoubleDual 𝕜 Y y₀
  have hΨ_split : ι2 Ψ = inclusionInDoubleDual 𝕜 X y₀.val + ι2 ys₀ := by
    have h1 : Ψ = inclusionInDoubleDual 𝕜 Y y₀ + ys₀ := by simp [ys₀]
    have hι_y₀ : ι2 (inclusionInDoubleDual 𝕜 Y y₀) = inclusionInDoubleDual 𝕜 X y₀.val :=
      ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual Y.subtypeL y₀
    rw [h1, map_add, hι_y₀]
  rw [hΨ_split, map_add, hX.bidualRetr_inclusionInDoubleDual]
  suffices hzero : hX.bidualRetr (ι2 ys₀) = 0 by
    rw [hzero, add_zero]; exact y₀.property
  by_contra hne
  have hys₀_ne : ys₀ ≠ 0 := fun hz ↦ hne (by rw [hz, map_zero, map_zero])
  have hys₀_pos : 0 < ‖ys₀‖ := norm_pos_iff.mpr hys₀_ne
  set ys : StrongDual 𝕜 (StrongDual 𝕜 Y) := ((‖ys₀‖⁻¹ : ℝ) : 𝕜) • ys₀
  have hys_norm : ‖ys‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hys₀_pos.le),
      inv_mul_cancel₀ hys₀_pos.ne']
  have hPY_ys : hY.bidualProj ys = 0 := by
    have h0 : hY.bidualProj ys₀ = 0 := by
      change hY.bidualProj (Ψ - inclusionInDoubleDual 𝕜 Y y₀) = 0
      rw [map_sub, hY.bidualProj_inclusionInDoubleDual, hY.inclusionInDoubleDual_bidualRetr,
        sub_self]
    rw [map_smul, h0, smul_zero]
  set x₀ : X := hX.bidualRetr (ι2 ys)
  have hx₀_ne : x₀ ≠ 0 := by
    dsimp [x₀, ys]
    rw [map_smul, map_smul]
    exact smul_ne_zero (by exact_mod_cast inv_ne_zero hys₀_pos.ne') hne
  set r : ℝ := ‖x₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx₀_ne
  set xs : StrongDual 𝕜 (StrongDual 𝕜 X) := ι2 ys - inclusionInDoubleDual 𝕜 X x₀
  have hxs_norm : ‖xs‖ = 1 - r := by
    have h1 := hX.norm_bidual_eq (ι2 ys)
    rw [hι2_norm ys, hys_norm] at h1
    linarith [show ‖x₀‖ = r from rfl, show ‖ι2 ys - inclusionInDoubleDual 𝕜 X x₀‖ = ‖xs‖ from rfl]
  have hl1_line (y : Y) (c : 𝕜) : ‖(y : X) + c • x₀‖ = ‖(y : X)‖ + ‖c‖ * r :=
    norm_add_smul_eq_of_unit_singular hX hY hys_norm hPY_ys hι2_norm y c
  have hex_ψ₁ : ∃ ψ₁ : StrongDual 𝕜 Y, ‖ψ₁‖ ≤ 1 ∧ RCLike.re (ys ψ₁) < -1 + r / 2 := by
    by_contra hall; push Not at hall
    have hbound := (StrongDual.re_apply_add_mul_norm_le_iff (f := -ys) (x := 0) (r := 1)
      (u := 1 - r / 2) zero_le_one).mpr fun φ hφ ↦ by
        have h1 := hall φ (mem_closedBall_zero_iff.mp hφ)
        simp only [neg_apply, map_neg]
        linarith
    simp only [map_zero, zero_add, one_mul, norm_neg, hys_norm] at hbound
    linarith
  obtain ⟨ψ₁, hψ₁_norm, hψ₁_re⟩ := hex_ψ₁
  let mapW : (Y × 𝕜) →ₗ[𝕜] X :=
    { toFun p := (p.1 : X) + p.2 • x₀
      map_add' p q := by simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, add_smul]; abel
      map_smul' c p := by
        simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add] }
  have hmapW_inj : Injective mapW := fun p q hpq ↦ by
    have hdiff : ((p.1 - q.1 : Y) : X) + (p.2 - q.2) • x₀ = 0 := by
      calc ((p.1 - q.1 : Y) : X) + (p.2 - q.2) • x₀
          = ((p.1 : X) + p.2 • x₀) - ((q.1 : X) + q.2 • x₀) := by simp [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hpq
    have hnorm0 := hl1_line (p.1 - q.1) (p.2 - q.2)
    rw [hdiff, norm_zero] at hnorm0
    have h1 : ‖((p.1 - q.1 : Y) : X)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (p.2 - q.2)]) (norm_nonneg _)
    have h2 : ‖p.2 - q.2‖ = 0 :=
      (mul_eq_zero.mp (by linarith : ‖p.2 - q.2‖ * r = 0)).resolve_right hr_pos.ne'
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)))
      (sub_eq_zero.mp (norm_eq_zero.mp h2))
  let W : Submodule 𝕜 X := LinearMap.range mapW
  let equivW : (Y × 𝕜) ≃ₗ[𝕜] W := LinearEquiv.ofInjective mapW hmapW_inj
  let fW_lin : W →ₗ[𝕜] 𝕜 :=
    ({ toFun p := ψ₁ p.1 + p.2 * (r : 𝕜)
       map_add' p q := by simp only [Prod.fst_add, map_add, Prod.snd_add, add_mul]; ring
       map_smul' c p := by
         simp only [Prod.smul_fst, map_smul, smul_eq_mul, Prod.smul_snd, RingHom.id_apply]
         ring } : (Y × 𝕜) →ₗ[𝕜] 𝕜).comp equivW.symm.toLinearMap
  have hfW_bound : ∀ w : W, ‖fW_lin w‖ ≤ 1 * ‖w‖ := fun w ↦ by
    set p := equivW.symm w
    have hw : (w : X) = (p.1 : X) + p.2 • x₀ :=
      (congrArg Subtype.val (equivW.apply_symm_apply w)).symm
    have hwn : ‖w‖ = ‖(w : X)‖ := (Submodule.norm_coe w).symm
    have hf : fW_lin w = ψ₁ p.1 + p.2 * (r : 𝕜) := rfl
    rw [one_mul, hf, hwn, hw, hl1_line p.1 p.2]
    have hb1 : ‖ψ₁ p.1‖ ≤ ‖(p.1 : X)‖ :=
      (ψ₁.le_opNorm p.1).trans <|
        (mul_le_mul_of_nonneg_right hψ₁_norm (norm_nonneg p.1)).trans_eq
          ((one_mul _).trans (Submodule.norm_coe p.1).symm)
    have hb2 : ‖p.2 * (r : 𝕜)‖ = ‖p.2‖ * r := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hr_pos.le]
    exact (norm_add_le _ _).trans (by linarith)
  let fW : StrongDual 𝕜 W := fW_lin.mkContinuous 1 hfW_bound
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq W fW
  have hψ_le_one : ‖ψ‖ ≤ 1 := hψ_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hψ_on_Y : ψ.comp Y.subtypeL = ψ₁ := by
    ext y
    have hyW : (y : X) ∈ W := ⟨(y, 0), by simp [mapW]⟩
    have hsymm : equivW.symm ⟨(y : X), hyW⟩ = (y, 0) :=
      equivW.injective <| Subtype.ext <| by
        rw [equivW.apply_symm_apply]; change (y : X) = (y : X) + (0 : 𝕜) • x₀; simp
    change ψ (y : X) = ψ₁ y
    rw [hψ_ext ⟨(y : X), hyW⟩]
    change ψ₁ (equivW.symm ⟨(y : X), hyW⟩).1 + (equivW.symm ⟨(y : X), hyW⟩).2 * (r : 𝕜) = ψ₁ y
    rw [hsymm]; simp
  have hψ_x₀ : ψ x₀ = (r : 𝕜) := by
    have hxW : x₀ ∈ W := ⟨(0, 1), by simp [mapW]⟩
    have hsymm : equivW.symm ⟨x₀, hxW⟩ = (0, 1) :=
      equivW.injective <| Subtype.ext <| by
        rw [equivW.apply_symm_apply]; change x₀ = ((0 : Y) : X) + (1 : 𝕜) • x₀; simp
    rw [hψ_ext ⟨x₀, hxW⟩]
    change ψ₁ (equivW.symm ⟨x₀, hxW⟩).1 + (equivW.symm ⟨x₀, hxW⟩).2 * (r : 𝕜) = (r : 𝕜)
    rw [hsymm]; simp
  have hlhs : (ι2 ys) ψ = ys ψ₁ := by
    change ys (ψ.comp Y.subtypeL) = ys ψ₁; rw [hψ_on_Y]
  have hrhs : (ι2 ys) ψ = (r : 𝕜) + xs ψ := by
    have hys_id : ι2 ys = inclusionInDoubleDual 𝕜 X x₀ + xs := by simp [xs]
    rw [hys_id, add_apply, dual_def, hψ_x₀]
  have hxs_re : -(1 - r) ≤ RCLike.re (xs ψ) := by
    have h1 : ‖xs ψ‖ ≤ 1 - r :=
      (xs.le_opNorm ψ).trans <|
        (mul_le_mul_of_nonneg_left hψ_le_one (norm_nonneg xs)).trans_eq (by rw [mul_one, hxs_norm])
    have h2 : RCLike.re (-xs ψ) ≤ ‖xs ψ‖ := (RCLike.re_le_norm (-xs ψ)).trans_eq (norm_neg _)
    rw [map_neg] at h2
    linarith
  have hre_eq : RCLike.re (ys ψ₁) = r + RCLike.re (xs ψ) := by
    rw [← hlhs, hrhs, map_add, RCLike.ofReal_re]
  linarith

/-- **Hereditary weak-$*$ invariance of the bidual retraction** (topological weak-$*$ closure form):
if `X` is an $L$-embedded normed space over `𝕜` (`ℝ` or `ℂ`), `Y ≤ X` is an $L$-embedded subspace,
and `StrongDual.toWeakDual Φ` belongs to the weak-$*$ closure of `J '' Y` in
`WeakDual 𝕜 (StrongDual 𝕜 X)`, then `hX.bidualRetr Φ ∈ Y`. -/
theorem bidualRetr_mem_of_toWeakDual_mem_closure (hX : IsLEmbedded 𝕜 X) {Y : Submodule 𝕜 X}
    (hY : IsLEmbedded 𝕜 Y) {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΦ : StrongDual.toWeakDual Φ ∈
      closure (StrongDual.toWeakDual '' (inclusionInDoubleDual 𝕜 X '' (Y : Set X)))) :
    hX.bidualRetr Φ ∈ Y :=
  hX.bidualRetr_mem_of_forall_dual_eq_zero hY
    ((Y.toWeakDual_mem_closure_image_inclusionInDoubleDual_iff Φ).mp hΦ)

end HereditaryWeakStar

end NormedSpace.IsLEmbedded

/-! ### Real $L^1(\mu)$ Spaces Are $L$-Embedded -/

namespace MeasureTheory.Lp

section L1LEmbedded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded linear multiplication operator `f ↦ 1_E * f` on `Lp ℝ ∞ μ` (zero when `E` is not
measurable, so its signature has no dependent `MeasurableSet E` argument). -/
private noncomputable def lpTopMulInd (μ : Measure Ω) (E : Set Ω) :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ := by
  classical
  exact if hE : MeasurableSet E then
    ContinuousLinearMap.mul ℝ (Lp ℝ ∞ μ) (TauCeti.linftyIndicator μ ℝ E hE)
  else 0

private lemma lpTopMulInd_eq (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    lpTopMulInd μ E =
      ContinuousLinearMap.mul ℝ (Lp ℝ ∞ μ) (TauCeti.linftyIndicator μ ℝ E hE) := by
  unfold lpTopMulInd; exact dite_eq_left hE

private lemma lpTopMulInd_empty : lpTopMulInd μ (∅ : Set Ω) = 0 := by
  rw [lpTopMulInd_eq μ MeasurableSet.empty, TauCeti.linftyIndicator_empty, map_zero]

private lemma lpTopMulInd_coeFn {E : Set Ω} (hE : MeasurableSet E) (f : Lp ℝ ∞ μ) :
    lpTopMulInd μ E f =ᵐ[μ] E.indicator f := by
  rw [lpTopMulInd_eq μ hE]
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator μ ℝ E hE) f,
    TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) hE] with x hmul hind
  change (TauCeti.linftyIndicator μ ℝ E hE * f) x = E.indicator f x
  rw [hmul, Pi.mul_apply, hind]
  by_cases hx : x ∈ E <;> simp [hx]

private lemma lpTopMulInd_mul {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    lpTopMulInd μ A * lpTopMulInd μ B = lpTopMulInd μ (A ∩ B) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [lpTopMulInd_coeFn hA (lpTopMulInd μ B f), lpTopMulInd_coeFn hB f,
    lpTopMulInd_coeFn (hA.inter hB) f] with x h1 h2 h3
  change (lpTopMulInd μ A (lpTopMulInd μ B f)) x = (lpTopMulInd μ (A ∩ B) f) x
  rw [h1, h3]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, h2]

private lemma lpTopMulInd_one_sub {E : Set Ω} (hE : MeasurableSet E) :
    1 - lpTopMulInd μ E = lpTopMulInd μ Eᶜ := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub f (lpTopMulInd μ E f), lpTopMulInd_coeFn hE f,
    lpTopMulInd_coeFn hE.compl f] with x hsub h1 h2
  change (f - lpTopMulInd μ E f) x = (lpTopMulInd μ Eᶜ f) x
  rw [hsub, Pi.sub_apply, h1, h2]
  by_cases hx : x ∈ E <;> simp [hx]

private lemma lpTopMulInd_disjoint_union {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    lpTopMulInd μ (A ∪ B) = lpTopMulInd μ A + lpTopMulInd μ B := by
  rw [lpTopMulInd_eq μ (hA.union hB), lpTopMulInd_eq μ hA, lpTopMulInd_eq μ hB,
    TauCeti.linftyIndicator_union hA hB hAB, map_add]

private lemma isMProjection_lpTopMulInd {E : Set Ω} (hE : MeasurableSet E) :
    IsMprojection (Lp ℝ ∞ μ) (lpTopMulInd μ E) := by
  refine ⟨by rw [IsIdempotentElem, lpTopMulInd_mul hE hE, Set.inter_self],
    fun f ↦ le_antisymm ?_ ?_⟩
  · refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [lpTopMulInd_coeFn hE f, lpTopMulInd_coeFn hE.compl f,
      Lp.ae_norm_le_norm_top (lpTopMulInd μ E f),
      Lp.ae_norm_le_norm_top (lpTopMulInd μ Eᶜ f)] with x h1 h2 hb1 hb2
    rw [show ((1 - lpTopMulInd μ E) • f : Lp ℝ ∞ μ) = lpTopMulInd μ Eᶜ f by
      rw [lpTopMulInd_one_sub hE]; rfl]
    change ‖f x‖ ≤ max ‖lpTopMulInd μ E f‖ ‖lpTopMulInd μ Eᶜ f‖
    by_cases hx : x ∈ E
    · rw [h1, Set.indicator_of_mem hx] at hb1; exact hb1.trans (le_max_left _ _)
    · rw [h2, Set.indicator_of_mem hx] at hb2; exact hb2.trans (le_max_right _ _)
  · rw [show ((1 - lpTopMulInd μ E) • f : Lp ℝ ∞ μ) = lpTopMulInd μ Eᶜ f by
      rw [lpTopMulInd_one_sub hE]; rfl]
    refine max_le (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
    · filter_upwards [lpTopMulInd_coeFn hE f] with x hx
      change ‖lpTopMulInd μ E f x‖ ≤ ‖f x‖; rw [hx]; by_cases hm : x ∈ E <;> simp [hm]
    · filter_upwards [lpTopMulInd_coeFn hE.compl f] with x hx
      change ‖lpTopMulInd μ Eᶜ f x‖ ≤ ‖f x‖; rw [hx]; by_cases hm : x ∈ E <;> simp [hm]

private lemma norm_comp_lpTopMulInd_union (Ψ : StrongDual ℝ (Lp ℝ ∞ μ)) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    ‖Ψ.comp (lpTopMulInd μ (A ∪ B))‖ =
      ‖Ψ.comp (lpTopMulInd μ A)‖ + ‖Ψ.comp (lpTopMulInd μ B)‖ := by
  have hL := (isMProjection_lpTopMulInd (μ := μ) hA).precomp
  have hdecomp := hL.Lnorm (Ψ.comp (lpTopMulInd μ (A ∪ B)))
  have hp1 : (ContinuousLinearMap.precomp ℝ (lpTopMulInd μ A) :
      StrongDual ℝ (Lp ℝ ∞ μ) →L[ℝ] StrongDual ℝ (Lp ℝ ∞ μ)) •
      (Ψ.comp (lpTopMulInd μ (A ∪ B))) = Ψ.comp (lpTopMulInd μ A) := by
    change Ψ.comp (lpTopMulInd μ (A ∪ B) * lpTopMulInd μ A) = _
    rw [lpTopMulInd_mul (hA.union hB) hA, Set.union_inter_cancel_left]
  have hp2 : (1 - (ContinuousLinearMap.precomp ℝ (lpTopMulInd μ A) :
      StrongDual ℝ (Lp ℝ ∞ μ) →L[ℝ] StrongDual ℝ (Lp ℝ ∞ μ))) •
      (Ψ.comp (lpTopMulInd μ (A ∪ B))) = Ψ.comp (lpTopMulInd μ B) := by
    change Ψ.comp (lpTopMulInd μ (A ∪ B)) -
      Ψ.comp (lpTopMulInd μ (A ∪ B) * lpTopMulInd μ A) = _
    rw [lpTopMulInd_mul (hA.union hB) hA, Set.union_inter_cancel_left,
      lpTopMulInd_disjoint_union hA hB hAB, ContinuousLinearMap.comp_add, add_sub_cancel_left]
  rwa [hp1, hp2] at hdecomp

private lemma abs_apply_linftyIndicator_le (Ψ : StrongDual ℝ (Lp ℝ ∞ μ)) {E : Set Ω}
    (hE : MeasurableSet E) :
    |Ψ (TauCeti.linftyIndicator μ ℝ E hE)| ≤ ‖Ψ.comp (lpTopMulInd μ E)‖ := by
  have hind : lpTopMulInd μ E 1 = TauCeti.linftyIndicator μ ℝ E hE := by
    rw [lpTopMulInd_eq μ hE]; exact mul_one (TauCeti.linftyIndicator μ ℝ E hE)
  rw [← hind, ← ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
  have h1 : ‖(1 : Lp ℝ ∞ μ)‖ ≤ 1 := Lp.norm_le_of_ae_bound_top zero_le_one <| by
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := μ)] with x hx; simp [hx]
  exact ((Ψ.comp (lpTopMulInd μ E)).le_opNorm 1).trans
    (mul_le_of_le_one_right (norm_nonneg _) h1)

/-- Canonical isometric embedding `Lp ℝ 1 μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ)` sending `g` to
`h ↦ ∫ x, h x * g x ∂μ`. -/
private noncomputable def l1ToDualTop (μ : Measure Ω) [IsFiniteMeasure μ] :
    Lp ℝ 1 μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ) where
  toFun g := (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) g).comp
    (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap
  map_add' g₁ g₂ := by ext h; simp
  map_smul' c g := by ext h; simp
  norm_map' g := by
    let e' : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ) :=
      dualLinearIsometryEquiv (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top)
    change ‖e' (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) g)‖ = ‖g‖
    rw [e'.norm_map]
    exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp ℝ 1 μ)).norm_map g

private lemma l1ToDualTop_apply [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) (h : Lp ℝ ∞ μ) :
    l1ToDualTop μ g h = ∫ x, h x * g x ∂μ := by
  change (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top h) g = ∫ x, h x * g x ∂μ
  exact dualEquiv_apply ENNReal.one_ne_top h g

private lemma l1ToDualTop_apply_linftyIndicator [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) {E : Set Ω}
    (hE : MeasurableSet E) :
    l1ToDualTop μ g (TauCeti.linftyIndicator μ ℝ E hE) = ∫ x in E, g x ∂μ := by
  rw [l1ToDualTop_apply, ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) hE] with x hx
  rw [hx]; by_cases hm : x ∈ E <;> simp [hm]

private lemma norm_l1ToDualTop_comp_lpTopMulInd_le [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) {E : Set Ω}
    (hE : MeasurableSet E) :
    ‖(l1ToDualTop μ g).comp (lpTopMulInd μ E)‖ ≤ ∫ x in E, ‖g x‖ ∂μ := by
  have hint : Integrable g μ := L1.integrable_coeFn g
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun h ↦ ?_
  have heval : ((l1ToDualTop μ g).comp (lpTopMulInd μ E)) h = ∫ x in E, h x * g x ∂μ := by
    rw [ContinuousLinearMap.comp_apply, l1ToDualTop_apply, ← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [lpTopMulInd_coeFn hE h] with x hx
    rw [hx]; by_cases hm : x ∈ E <;> simp [hm]
  rw [heval, ← integral_indicator hE]
  have hprod_int : Integrable (fun y ↦ h y * g y) μ :=
    hint.bdd_mul (Lp.aestronglyMeasurable h) (Lp.ae_norm_le_norm_top h)
  have hdom :
      ∀ᵐ x ∂μ, ‖E.indicator (fun y ↦ h y * g y) x‖ ≤ ‖h‖ * E.indicator (fun y ↦ ‖g y‖) x := by
    filter_upwards [Lp.ae_norm_le_norm_top h] with x hx
    by_cases hm : x ∈ E
    · simp only [Set.indicator_of_mem hm, norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · simp [hm]
  calc ‖∫ x, E.indicator (fun y ↦ h y * g y) x ∂μ‖
      ≤ ∫ x, ‖E.indicator (fun y ↦ h y * g y) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖h‖ * E.indicator (fun y ↦ ‖g y‖) x ∂μ :=
        integral_mono_ae (hprod_int.indicator hE).norm
          ((hint.norm.indicator hE).const_mul ‖h‖) hdom
    _ = ‖h‖ * ∫ x in E, ‖g x‖ ∂μ := by rw [integral_const_mul, integral_indicator hE]
    _ = (∫ x in E, ‖g x‖ ∂μ) * ‖h‖ := mul_comm _ _

private lemma exists_pos_setIntegral_norm_lt [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {E : Set Ω}, MeasurableSet E → μ.real E < δ → ∫ x in E, ‖g x‖ ∂μ < ε := by
  set u : Ω → ℝ := fun x ↦ ‖g x‖
  have hu_int : Integrable u μ := (L1.integrable_coeFn g).norm
  let a : ℕ → Ω → ℝ := fun n x ↦ min (u x) (n : ℝ)
  have ha_meas (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    hu_int.aestronglyMeasurable.inf aestronglyMeasurable_const
  have ha_le (n : ℕ) (x : Ω) : 0 ≤ a n x ∧ a n x ≤ u x :=
    ⟨le_min (norm_nonneg _) (Nat.cast_nonneg n), min_le_left _ _⟩
  have ha_int (n : ℕ) : Integrable (a n) μ :=
    hu_int.mono' (ha_meas n) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (ha_le n x).1]; exact (ha_le n x).2)
  have htend : Tendsto (fun n : ℕ ↦ ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence u ha_meas hu_int
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (ha_le n x).1]; exact (ha_le n x).2
    · obtain ⟨N, hN⟩ := exists_nat_ge (u x)
      exact tendsto_atTop_of_eventually_const fun n hn ↦
        min_eq_left (hN.trans (Nat.cast_le.mpr hn))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  have htail : ∫ x, (u x - a N x) ∂μ < ε / 2 := by
    have hd := hN N le_rfl
    rwa [dist_comm, Real.dist_eq, ← integral_sub hu_int (ha_int N),
      abs_of_nonneg (integral_nonneg fun x ↦ sub_nonneg.mpr (ha_le N x).2)] at hd
  refine ⟨(ε / 2) / ((N : ℝ) + 1), by positivity, fun {E} hE hμE ↦ ?_⟩
  have hsub_int : Integrable (fun x ↦ u x - a N x) μ := hu_int.sub (ha_int N)
  have hsplit : ∫ x in E, u x ∂μ ≤ ∫ x in E, (N : ℝ) ∂μ + ∫ x, (u x - a N x) ∂μ := by
    have h1 : ∫ x in E, u x ∂μ ≤ ∫ x in E, ((N : ℝ) + (u x - a N x)) ∂μ :=
      setIntegral_mono_on hu_int.integrableOn
        ((integrable_const (N : ℝ)).add hsub_int).integrableOn hE fun x _ ↦ by
          linarith [min_le_right (u x) (N : ℝ)]
    have h2 : ∫ x in E, (u x - a N x) ∂μ ≤ ∫ x, (u x - a N x) ∂μ := by
      rw [← integral_indicator hE]
      refine integral_mono (hsub_int.indicator hE) hsub_int fun x ↦ ?_
      by_cases hx : x ∈ E <;> simp [hx, sub_nonneg.mpr (ha_le N x).2]
    rw [integral_add (integrable_const (N : ℝ)).integrableOn hsub_int.integrableOn] at h1
    linarith
  have hconst : ∫ _x in E, (N : ℝ) ∂μ < ε / 2 := by
    rw [setIntegral_const, smul_eq_mul]
    have h1 := mul_lt_mul_of_pos_right hμE (show (0 : ℝ) < (N : ℝ) + 1 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    nlinarith [measureReal_nonneg (μ := μ) (s := E)]
  linarith

/-- Submodule of singular functionals on `Lp ℝ ∞ μ`: those supported up to arbitrarily small
operator norm on measurable sets of arbitrarily small `μ`-measure. -/
private noncomputable def lpTopDualSingular (μ : Measure Ω) :
    Submodule ℝ (StrongDual ℝ (Lp ℝ ∞ μ)) where
  carrier := { Θ | ∀ ε > 0, ∃ E : Set Ω, MeasurableSet E ∧
    μ.real E < ε ∧ ‖Θ.comp (lpTopMulInd μ Eᶜ)‖ < ε }
  zero_mem' ε hε := ⟨∅, MeasurableSet.empty, by simp [hε], by simp [hε]⟩
  add_mem' {Θ₁ Θ₂} h₁ h₂ ε hε := by
    obtain ⟨E₁, hE₁, hμ₁, hn₁⟩ := h₁ (ε / 2) (half_pos hε)
    obtain ⟨E₂, hE₂, hμ₂, hn₂⟩ := h₂ (ε / 2) (half_pos hε)
    refine ⟨E₁ ∪ E₂, hE₁.union hE₂, (measureReal_union_le E₁ E₂).trans_lt (by linarith), ?_⟩
    have hc1 : lpTopMulInd μ (E₁ ∪ E₂)ᶜ = lpTopMulInd μ E₁ᶜ * lpTopMulInd μ E₂ᶜ := by
      rw [Set.compl_union, lpTopMulInd_mul hE₁.compl hE₂.compl]
    have hc2 : lpTopMulInd μ (E₁ ∪ E₂)ᶜ = lpTopMulInd μ E₂ᶜ * lpTopMulInd μ E₁ᶜ := by
      rw [Set.compl_union, Set.inter_comm, lpTopMulInd_mul hE₂.compl hE₁.compl]
    have hb₁ : ‖Θ₁.comp (lpTopMulInd μ (E₁ ∪ E₂)ᶜ)‖ < ε / 2 := by
      rw [hc1]
      exact ((Θ₁.comp (lpTopMulInd μ E₁ᶜ)).opNorm_comp_le (lpTopMulInd μ E₂ᶜ)).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _)
          (isMProjection_lpTopMulInd hE₂.compl).opNorm_le_one).trans_lt hn₁)
    have hb₂ : ‖Θ₂.comp (lpTopMulInd μ (E₁ ∪ E₂)ᶜ)‖ < ε / 2 := by
      rw [hc2]
      exact ((Θ₂.comp (lpTopMulInd μ E₂ᶜ)).opNorm_comp_le (lpTopMulInd μ E₁ᶜ)).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _)
          (isMProjection_lpTopMulInd hE₁.compl).opNorm_le_one).trans_lt hn₂)
    rw [ContinuousLinearMap.add_comp]
    exact (norm_add_le _ _).trans_lt (by linarith)
  smul_mem' c {Θ} hΘ ε hε := by
    by_cases hc : c = 0
    · subst hc; exact ⟨∅, MeasurableSet.empty, by simp [hε], by simp [hε]⟩
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨E, hE, hμE, hn⟩ := hΘ (min ε (ε / |c|)) (lt_min hε (div_pos hε hc_pos))
      refine ⟨E, hE, hμE.trans_le (min_le_left _ _), ?_⟩
      rw [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]
      calc |c| * ‖Θ.comp (lpTopMulInd μ Eᶜ)‖
          < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hn.trans_le (min_le_right _ _)) hc_pos
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma norm_l1ToDualTop_add_singular [IsFiniteMeasure μ] (g : Lp ℝ 1 μ)
    {Θ : StrongDual ℝ (Lp ℝ ∞ μ)} (hΘ : Θ ∈ lpTopDualSingular μ) :
    ‖l1ToDualTop μ g + Θ‖ = ‖l1ToDualTop μ g‖ + ‖Θ‖ := by
  refine le_antisymm (norm_add_le _ _) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  set η : ℝ := ε / 5
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hgδ⟩ := exists_pos_setIntegral_norm_lt g hη
  have hΘ_mem : ∀ r > 0, ∃ E : Set Ω, MeasurableSet E ∧
      μ.real E < r ∧ ‖Θ.comp (lpTopMulInd μ Eᶜ)‖ < r := hΘ
  obtain ⟨E, hE, hμE, hΘEc⟩ := hΘ_mem (min δ η) (lt_min hδ hη)
  have hgE : ‖(l1ToDualTop μ g).comp (lpTopMulInd μ E)‖ < η :=
    (norm_l1ToDualTop_comp_lpTopMulInd_le g hE).trans_lt (hgδ hE (hμE.trans_le (min_le_left _ _)))
  have hΘEc' : ‖Θ.comp (lpTopMulInd μ Eᶜ)‖ < η := hΘEc.trans_le (min_le_right _ _)
  have hsplit (Φ : StrongDual ℝ (Lp ℝ ∞ μ)) :
      ‖Φ‖ = ‖Φ.comp (lpTopMulInd μ E)‖ + ‖Φ.comp (lpTopMulInd μ Eᶜ)‖ := by
    have hL := (isMProjection_lpTopMulInd (μ := μ) hE).precomp.Lnorm Φ
    have hp2 : (1 - (ContinuousLinearMap.precomp ℝ (lpTopMulInd μ E) :
        StrongDual ℝ (Lp ℝ ∞ μ) →L[ℝ] StrongDual ℝ (Lp ℝ ∞ μ))) • Φ =
        Φ.comp (lpTopMulInd μ Eᶜ) := by
      have h1 : 1 - (ContinuousLinearMap.precomp ℝ (lpTopMulInd μ E) :
          StrongDual ℝ (Lp ℝ ∞ μ) →L[ℝ] StrongDual ℝ (Lp ℝ ∞ μ)) =
          ContinuousLinearMap.precomp ℝ (1 - lpTopMulInd μ E) := by ext ψ f; simp
      rw [h1, lpTopMulInd_one_sub hE]; rfl
    rwa [hp2] at hL
  have hsum := hsplit (l1ToDualTop μ g + Θ)
  have hg_tot := hsplit (l1ToDualTop μ g)
  have hΘ_tot := hsplit Θ
  have htri1 : ‖Θ.comp (lpTopMulInd μ E)‖ ≤
      ‖(l1ToDualTop μ g + Θ).comp (lpTopMulInd μ E)‖ +
        ‖(l1ToDualTop μ g).comp (lpTopMulInd μ E)‖ := by
    have h := norm_sub_le ((l1ToDualTop μ g + Θ).comp (lpTopMulInd μ E))
      ((l1ToDualTop μ g).comp (lpTopMulInd μ E))
    rw [ContinuousLinearMap.add_comp] at h ⊢
    rw [add_sub_cancel_left] at h; linarith
  have htri2 : ‖(l1ToDualTop μ g).comp (lpTopMulInd μ Eᶜ)‖ ≤
      ‖(l1ToDualTop μ g + Θ).comp (lpTopMulInd μ Eᶜ)‖ +
        ‖Θ.comp (lpTopMulInd μ Eᶜ)‖ := by
    have h := norm_sub_le ((l1ToDualTop μ g + Θ).comp (lpTopMulInd μ Eᶜ))
      (Θ.comp (lpTopMulInd μ Eᶜ))
    rw [ContinuousLinearMap.add_comp] at h ⊢
    rw [add_sub_cancel_right] at h; linarith
  have h5 : 4 * η < ε := by simp [η]; linarith
  linarith

/-- Any functional `Ψac : StrongDual ℝ (Lp ℝ ∞ μ)` whose restriction norm `‖Ψac ∘ M_B‖` vanishes
uniformly as `μ.real B → 0` is induced by a Radon--Nikodym density `g ∈ Lp ℝ 1 μ`. -/
private lemma exists_l1_eq_of_uniform_small [IsFiniteMeasure μ] (Ψac : StrongDual ℝ (Lp ℝ ∞ μ))
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ {B : Set Ω}, MeasurableSet B → μ.real B < δ →
      ‖Ψac.comp (lpTopMulInd μ B)‖ < ε) :
    ∃ g : Lp ℝ 1 μ, l1ToDualTop μ g = Ψac := by
  classical
  let s : SignedMeasure Ω :=
    { measureOf' A := if hA : MeasurableSet A then Ψac (TauCeti.linftyIndicator μ ℝ A hA) else 0
      empty' := by simp [TauCeti.linftyIndicator_empty]
      not_measurable' A hA := dite_eq_right hA
      m_iUnion' f hf hdisj := by
        have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
        simp only [hf, hU, ↓reduceDIte]
        have hsum_abs : Summable fun i ↦ |Ψac (TauCeti.linftyIndicator μ ℝ (f i) (hf i))| := by
          refine summable_of_sum_le (c := ‖Ψac‖) (fun _ ↦ abs_nonneg _) fun F ↦ ?_
          have hle_sum : ∑ i ∈ F, |Ψac (TauCeti.linftyIndicator μ ℝ (f i) (hf i))| ≤
              ∑ i ∈ F, ‖Ψac.comp (lpTopMulInd μ (f i))‖ :=
            Finset.sum_le_sum fun i _ ↦ abs_apply_linftyIndicator_le Ψac (hf i)
          have hsum_norm : ∀ G : Finset ℕ, (MeasurableSet (⋃ i ∈ G, f i)) ∧
              ∑ i ∈ G, ‖Ψac.comp (lpTopMulInd μ (f i))‖ =
                ‖Ψac.comp (lpTopMulInd μ (⋃ i ∈ G, f i))‖ := fun G ↦ by
            induction G using Finset.induction_on with
            | empty => simp [lpTopMulInd_empty]
            | insert a G ha ih =>
              have hdisj_a : Disjoint (f a) (⋃ i ∈ G, f i) :=
                Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj (ne_of_mem_of_not_mem hb ha).symm
              refine ⟨Finset.measurableSet_biUnion _ fun i _ ↦ hf i, ?_⟩
              rw [Finset.sum_insert ha, ih.2, Finset.set_biUnion_insert,
                norm_comp_lpTopMulInd_union Ψac (hf a) ih.1 hdisj_a]
          exact hle_sum.trans <| (hsum_norm F).2.trans_le <| (Ψac.opNorm_comp_le _).trans
            (mul_le_of_le_one_right (norm_nonneg Ψac)
              (isMProjection_lpTopMulInd (hsum_norm F).1).opNorm_le_one)
        refine hsum_abs.of_abs.hasSum_iff_tendsto_nat.mpr ?_
        let UN : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
        have hUN_meas (N : ℕ) : MeasurableSet (UN N) :=
          Finset.measurableSet_biUnion _ fun i _ ↦ hf i
        let RN : ℕ → Set Ω := fun N ↦ (⋃ i, f i) \ UN N
        have hRN_meas (N : ℕ) : MeasurableSet (RN N) := hU.diff (hUN_meas N)
        have hfin_sum (N : ℕ) :
            ∑ i ∈ Finset.range N, Ψac (TauCeti.linftyIndicator μ ℝ (f i) (hf i)) =
            Ψac (TauCeti.linftyIndicator μ ℝ (UN N) (hUN_meas N)) := by
          induction N with
          | zero =>
            simp [TauCeti.linftyIndicator_of_measure_eq_zero (hUN_meas 0) (by simp [UN])]
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hdisjN : Disjoint (UN N) (f N) :=
              Set.disjoint_iUnion₂_left.mpr fun i hi ↦ hdisj (Finset.mem_range.mp hi).ne
            have hunionN : TauCeti.linftyIndicator μ ℝ (UN (N + 1)) (hUN_meas (N + 1)) =
                TauCeti.linftyIndicator μ ℝ (UN N) (hUN_meas N) +
                  TauCeti.linftyIndicator μ ℝ (f N) (hf N) := by
              rw [← TauCeti.linftyIndicator_union (hUN_meas N) (hf N) hdisjN]
              refine Lp.ext ?_
              filter_upwards [TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) (hUN_meas (N + 1)),
                TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) ((hUN_meas N).union (hf N))]
                with x hx1 hx2
              rw [hx1, hx2]
              have hset : UN (N + 1) = UN N ∪ f N := by
                ext y; simp only [UN, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
                exact ⟨fun ⟨i, hi, hy⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
                  (fun h ↦ Or.inl ⟨i, h, hy⟩) (fun h ↦ Or.inr (h ▸ hy)),
                  fun h ↦ h.elim (fun ⟨i, hi, hy⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hy⟩)
                    (fun hy ↦ ⟨N, Nat.lt_succ_self N, hy⟩)⟩
              rw [hset]
            rw [hunionN, map_add]
        have hsub_RN (N : ℕ) :
            Ψac (TauCeti.linftyIndicator μ ℝ (⋃ i, f i) hU) -
              ∑ i ∈ Finset.range N, Ψac (TauCeti.linftyIndicator μ ℝ (f i) (hf i)) =
              Ψac (TauCeti.linftyIndicator μ ℝ (RN N) (hRN_meas N)) := by
          rw [hfin_sum N, sub_eq_iff_eq_add', ← map_add,
            ← TauCeti.linftyIndicator_union (hUN_meas N) (hRN_meas N) disjoint_sdiff_right]
          congr 1; refine Lp.ext ?_
          filter_upwards [TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) hU,
            TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) ((hUN_meas N).union (hRN_meas N))]
            with x hx1 hx2
          rw [hx1, hx2, union_sdiff_cancel (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)]
        have hRN_anti : Antitone RN := fun m n hmn ↦
          sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hmn))
        have hRN_iInter : (⋂ N, RN N) = ∅ := by
          ext x
          simp only [RN, UN, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion,
            Set.mem_empty_iff_false, iff_false]
          intro hall; obtain ⟨i, hi⟩ := (hall 0).1
          exact (hall (i + 1)).2 ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩
        have hμ_RN : Tendsto (fun N ↦ μ.real (RN N)) atTop (𝓝 0) := by
          have ht := MeasureTheory.tendsto_measure_iInter_atTop
            (fun N ↦ (hRN_meas N).nullMeasurableSet) hRN_anti ⟨0, measure_ne_top μ _⟩
          rw [hRN_iInter, measure_empty] at ht
          exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hδ_small⟩ := hsmall ε hε
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hμ_RN δ hδ
        refine ⟨N₀, fun N hN ↦ ?_⟩
        have hμN : μ.real (RN N) < δ := by
          have hd := hN₀ N hN
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
        rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs, abs_sub_comm, hsub_RN N]
        exact (abs_apply_linftyIndicator_le Ψac (hRN_meas N)).trans_lt (hδ_small (hRN_meas N) hμN) }
  have hs_ac : s ≪ᵥ μ.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      have h0 : μ A = 0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hA] using hμA
      change (if h : MeasurableSet A then Ψac (TauCeti.linftyIndicator μ ℝ A h) else 0) = 0
      rw [dite_eq_left hA, TauCeti.linftyIndicator_of_measure_eq_zero hA h0, map_zero]
  have hs_rn : μ.withDensityᵥ (s.rnDeriv μ) = s := SignedMeasure.withDensityᵥ_rnDeriv_eq s μ hs_ac
  have hg_mem : MemLp (s.rnDeriv μ) 1 μ :=
    memLp_one_iff_integrable.mpr (SignedMeasure.integrable_rnDeriv s μ)
  let g : Lp ℝ 1 μ := hg_mem.toLp (s.rnDeriv μ)
  refine ⟨g, ContinuousLinearMap.coe_inj.mp ?_⟩
  refine LinearMap.ext_linftyIndicator (l1ToDualTop μ g).continuous Ψac.continuous fun A hA ↦ ?_
  change l1ToDualTop μ g (TauCeti.linftyIndicator μ ℝ A hA) =
    Ψac (TauCeti.linftyIndicator μ ℝ A hA)
  rw [l1ToDualTop_apply_linftyIndicator g hA]
  have hint_ae : ∫ x in A, g x ∂μ = ∫ x in A, s.rnDeriv μ x ∂μ := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx _
    exact hx
  rw [hint_ae, ← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv s μ) hA, hs_rn]
  exact dite_eq_left hA

/-- Yosida--Hewitt extraction of a uniformly `μ`-continuous part `Ψac` and singular remainder from
any `Ψ : StrongDual ℝ (Lp ℝ ∞ μ)` via small-measure sets maximizing variation. -/
private lemma exists_l1_add_singular [IsFiniteMeasure μ] (Ψ : StrongDual ℝ (Lp ℝ ∞ μ)) :
    ∃ g : Lp ℝ 1 μ, Ψ - l1ToDualTop μ g ∈ lpTopDualSingular μ := by
  let S : ℝ → Set ℝ := fun δ ↦
    { v | ∃ E : Set Ω, MeasurableSet E ∧ μ.real E < δ ∧ v = ‖Ψ.comp (lpTopMulInd μ E)‖ }
  have hS_ne {δ : ℝ} (hδ : 0 < δ) : (S δ).Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, by simp [hδ], by simp [lpTopMulInd_empty]⟩
  have hS_bdd (δ : ℝ) : BddAbove (S δ) := ⟨‖Ψ‖, by
    rintro _ ⟨E, hE, _, rfl⟩
    exact (Ψ.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg Ψ) (isMProjection_lpTopMulInd hE).opNorm_le_one)⟩
  let α : ℝ → ℝ := fun δ ↦ sSup (S δ)
  have hα_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ α δ :=
    Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hα_mono {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) : α δ₁ ≤ α δ₂ :=
    csSup_le_csSup (hS_bdd δ₂) (hS_ne hδ₁) fun _ ⟨E, hE, hμE, hr⟩ ↦ ⟨E, hE, hμE.trans_le hle, hr⟩
  set L : ℝ := ⨅ m : ℕ, α ((1 / 2 : ℝ) ^ m)
  have hα_bddBelow : BddBelow (range fun m : ℕ ↦ α ((1 / 2 : ℝ) ^ m)) :=
    ⟨0, forall_mem_range.mpr fun m ↦ hα_nonneg (by positivity)⟩
  have hL_le (m : ℕ) : L ≤ α ((1 / 2 : ℝ) ^ m) := ciInf_le hα_bddBelow m
  have hex_m (k : ℕ) : ∃ m : ℕ, α ((1 / 2 : ℝ) ^ m) < L + (1 / 2 : ℝ) ^ (k + 3) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right L (by positivity))
  choose m_fn hm_fn using hex_m
  let r : ℕ → ℕ := Nat.rec (m_fn 0) fun k rk ↦ max (rk + 1) (m_fn (k + 1))
  have hr_strict : StrictMono r :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hr_ge_m (k : ℕ) : m_fn k ≤ r k := by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hα_rk (k : ℕ) : α ((1 / 2 : ℝ) ^ r k) < L + (1 / 2 : ℝ) ^ (k + 3) :=
    (hα_mono (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (hr_ge_m k))).trans_lt (hm_fn k)
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (r k + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_anti : Antitone δ := fun j k hjk ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (hr_strict.monotone hjk) 1)
  have hδ_le_pow (k : ℕ) : δ k ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (hr_strict.id_le k) 1)
  have hex_E (k : ℕ) : ∃ E : Set Ω, MeasurableSet E ∧
      μ.real E < δ k ∧ L - (1 / 2 : ℝ) ^ (k + 3) < ‖Ψ.comp (lpTopMulInd μ E)‖ := by
    have hlt : L - (1 / 2 : ℝ) ^ (k + 3) < α (δ k) :=
      (sub_lt_self L (by positivity)).trans_le (hL_le (r k + 1))
    obtain ⟨_, ⟨E, hE, hμE, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hS_ne (hδ_pos k)) hlt
    exact ⟨E, hE, hμE, hv⟩
  choose E hE hμE hvE using hex_E
  have hdiff_lt (k j : ℕ) (hkj : k ≤ j) {B : Set Ω} (hB : MeasurableSet B) (hμB : μ.real B < δ k) :
      ‖Ψ.comp (lpTopMulInd μ (B \ E j))‖ < (1 / 2 : ℝ) ^ (k + 2) := by
    have h2δ : δ k + δ j ≤ (1 / 2 : ℝ) ^ r k := by
      have hle := hδ_anti hkj
      have hpow : 2 * δ k = (1 / 2 : ℝ) ^ r k := by dsimp [δ]; ring
      linarith
    have hμU : μ.real (B ∪ E j) < (1 / 2 : ℝ) ^ r k :=
      (measureReal_union_le B (E j)).trans_lt (by linarith [hμE j])
    have hvU : ‖Ψ.comp (lpTopMulInd μ (B ∪ E j))‖ ≤ α ((1 / 2 : ℝ) ^ r k) :=
      le_csSup (hS_bdd _) ⟨B ∪ E j, hB.union (hE j), hμU, rfl⟩
    have hadd : ‖Ψ.comp (lpTopMulInd μ (B \ E j))‖ + ‖Ψ.comp (lpTopMulInd μ (E j))‖ =
        ‖Ψ.comp (lpTopMulInd μ (B ∪ E j))‖ := by
      simpa only [Set.sdiff_union_self] using
        (norm_comp_lpTopMulInd_union Ψ (hB.diff (hE j)) (hE j) disjoint_sdiff_left).symm
    have hpow_kj : (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2 : ℝ) ^ (k + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hkj 3)
    have h2pow : (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) ^ (k + 2) := by ring
    linarith [hα_rk k, hvE j]
  let Ψn : ℕ → StrongDual ℝ (Lp ℝ ∞ μ) := fun n ↦ Ψ.comp (lpTopMulInd μ (E n)ᶜ)
  have hΨn_diff {k n : ℕ} (hkn : k ≤ n) : ‖Ψn n - Ψn k‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    have hop_eq : lpTopMulInd μ (E n)ᶜ - lpTopMulInd μ (E k)ᶜ =
        lpTopMulInd μ (E k \ E n) - lpTopMulInd μ (E n \ E k) := by
      ext f : 1; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (lpTopMulInd μ (E n)ᶜ f) (lpTopMulInd μ (E k)ᶜ f),
        Lp.coeFn_sub (lpTopMulInd μ (E k \ E n) f) (lpTopMulInd μ (E n \ E k) f),
        lpTopMulInd_coeFn (hE n).compl f, lpTopMulInd_coeFn (hE k).compl f,
        lpTopMulInd_coeFn ((hE k).diff (hE n)) f, lpTopMulInd_coeFn ((hE n).diff (hE k)) f]
        with x hs1 hs2 h1 h2 h3 h4
      change (lpTopMulInd μ (E n)ᶜ f - lpTopMulInd μ (E k)ᶜ f) x =
        (lpTopMulInd μ (E k \ E n) f - lpTopMulInd μ (E n \ E k) f) x
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4]
      by_cases hxn : x ∈ E n <;> by_cases hxk : x ∈ E k <;> simp [hxn, hxk]
    have hsub : Ψn n - Ψn k =
        Ψ.comp (lpTopMulInd μ (E k \ E n)) - Ψ.comp (lpTopMulInd μ (E n \ E k)) := by
      dsimp [Ψn]; rw [← ContinuousLinearMap.comp_sub, hop_eq, ContinuousLinearMap.comp_sub]
    rw [hsub]
    have hb1 := hdiff_lt k n hkn (hE k) (hμE k)
    have hb2 := hdiff_lt k k le_rfl (hE n) ((hμE n).trans_le (hδ_anti hkn))
    have h2pow : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hcauchy : CauchySeq Ψn := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [_root_.dist_eq_norm]
    exact (hΨn_diff hn).trans <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans_lt hK
  obtain ⟨Ψac, hΨac⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsing : Ψ - Ψac ∈ lpTopDualSingular μ := fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hΨac ε hε
    set n := max N₁ N₂
    refine ⟨E n, hE n, (hμE n).trans <| (hδ_le_pow n).trans_lt <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        ((le_max_left N₁ N₂).trans (Nat.le_succ n))).trans_lt hN₁, ?_⟩
    have hidem : (Ψ - Ψac).comp (lpTopMulInd μ (E n)ᶜ) =
        (Ψn n - Ψac).comp (lpTopMulInd μ (E n)ᶜ) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp]
      congr 1
      change Ψ.comp (lpTopMulInd μ (E n)ᶜ) = Ψ.comp (lpTopMulInd μ (E n)ᶜ * lpTopMulInd μ (E n)ᶜ)
      rw [lpTopMulInd_mul (hE n).compl (hE n).compl, Set.inter_self]
    rw [hidem]
    have hdist : ‖Ψn n - Ψac‖ < ε := by
      have hd := hN₂ n (le_max_right N₁ N₂)
      rwa [_root_.dist_eq_norm] at hd
    exact ((Ψn n - Ψac).opNorm_comp_le _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _)
        (isMProjection_lpTopMulInd (hE n).compl).opNorm_le_one).trans_lt hdist
  obtain ⟨g, hg_eq⟩ := exists_l1_eq_of_uniform_small Ψac fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨δ K, hδ_pos K, fun {B} hB hμB ↦ ?_⟩
    have htendB : Tendsto (fun n ↦ ‖(Ψn n).comp (lpTopMulInd μ B)‖) atTop
        (𝓝 ‖Ψac.comp (lpTopMulInd μ B)‖) :=
      ((ContinuousLinearMap.precomp ℝ (lpTopMulInd μ B)).continuous.tendsto Ψac).comp hΨac |>.norm
    have hle : ‖Ψac.comp (lpTopMulInd μ B)‖ ≤ (1 / 2 : ℝ) ^ (K + 2) := by
      refine le_of_tendsto htendB (eventually_atTop.mpr ⟨K, fun n hKn ↦ ?_⟩)
      have hcomm : (Ψn n).comp (lpTopMulInd μ B) = Ψ.comp (lpTopMulInd μ (B \ E n)) := by
        change Ψ.comp (lpTopMulInd μ (E n)ᶜ * lpTopMulInd μ B) = _
        rw [lpTopMulInd_mul (hE n).compl hB, Set.inter_comm]; rfl
      exact hcomm ▸ (hdiff_lt K n hKn hB hμB).le
    exact hle.trans_lt <|
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right K 2)).trans_lt hK
  exact ⟨g, hg_eq.symm ▸ hsing⟩

/-- **Every real $L^1(\mu)$ space on a finite measure space is $L$-embedded**:
`MeasureTheory.Lp ℝ 1 μ` is an $L$-summand of its continuous bidual via Yosida--Hewitt extraction
of the countably additive part and Radon--Nikodym differentiation. -/
theorem isLEmbedded_one_real (μ : Measure Ω) [IsFiniteMeasure μ] :
    NormedSpace.IsLEmbedded ℝ (Lp ℝ 1 μ) := by
  let R₁ : Submodule ℝ (StrongDual ℝ (Lp ℝ ∞ μ)) := LinearMap.range (l1ToDualTop μ).toLinearMap
  have hdisj : Disjoint R₁ (lpTopDualSingular μ) := by
    rw [Submodule.disjoint_def]
    intro Ψ hR hS
    obtain ⟨g, rfl⟩ := hR
    have h0 := norm_l1ToDualTop_add_singular (μ := μ) g ((lpTopDualSingular μ).neg_mem hS)
    change ‖l1ToDualTop μ g + -l1ToDualTop μ g‖ = ‖l1ToDualTop μ g‖ + ‖-l1ToDualTop μ g‖ at h0
    rw [add_neg_cancel, _root_.norm_zero, _root_.norm_neg] at h0
    have hg0 : l1ToDualTop μ g = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (l1ToDualTop μ g)]) (norm_nonneg _))
    exact hg0
  have hsup : R₁ ⊔ lpTopDualSingular μ = ⊤ := by
    rw [eq_top_iff]; intro Ψ _
    obtain ⟨g, hg⟩ := exists_l1_add_singular (μ := μ) Ψ
    rw [show Ψ = l1ToDualTop μ g + (Ψ - l1ToDualTop μ g) by abel]
    exact Submodule.add_mem_sup ⟨g, rfl⟩ hg
  have hcompl : IsCompl R₁ (lpTopDualSingular μ) := ⟨hdisj, codisjoint_iff.mpr hsup⟩
  let P_lin : StrongDual ℝ (Lp ℝ ∞ μ) →ₗ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ) :=
    R₁.projection (lpTopDualSingular μ) hcompl
  have hP_norm (Ψ : StrongDual ℝ (Lp ℝ ∞ μ)) : ‖Ψ‖ = ‖P_lin Ψ‖ + ‖Ψ - P_lin Ψ‖ := by
    obtain ⟨g, hgP⟩ : P_lin Ψ ∈ R₁ := Submodule.projection_apply_mem hcompl Ψ
    change l1ToDualTop μ g = P_lin Ψ at hgP
    have hker : Ψ - P_lin Ψ ∈ lpTopDualSingular μ :=
      (Submodule.projection_apply_eq_zero_iff hcompl).mp <| by
        rw [map_sub,
          Submodule.projection_apply_of_mem_left hcompl (Submodule.projection_apply_mem hcompl Ψ),
          sub_self]
    have hsum : l1ToDualTop μ g + (Ψ - P_lin Ψ) = Ψ := by rw [hgP]; abel
    have hn := norm_l1ToDualTop_add_singular g hker
    rwa [hsum, hgP] at hn
  let P_top : StrongDual ℝ (Lp ℝ ∞ μ) →L[ℝ] StrongDual ℝ (Lp ℝ ∞ μ) :=
    P_lin.mkContinuous 1 fun Ψ ↦ by
      rw [one_mul, hP_norm Ψ]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hR₁_L : R₁.IsLSummand :=
    Submodule.isLSummand_iff.mpr
      ⟨P_top, ⟨?_, fun Ψ ↦ hP_norm Ψ⟩, Submodule.range_projection hcompl⟩
  swap
  · ext Ψ h
    change P_lin (P_lin Ψ) h = P_lin Ψ h
    rw [Submodule.projection_apply_of_mem_left hcompl (Submodule.projection_apply_mem hcompl Ψ)]
  let e' : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ) :=
    dualLinearIsometryEquiv (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top)
  rw [NormedSpace.isLEmbedded_def, ← e'.isLSummand_map_iff]
  suffices Submodule.map e'.toLinearEquiv.toLinearMap
      (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ)).toLinearMap) = R₁ by
    rwa [this]
  ext Ψ
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe, R₁]
  constructor
  · rintro ⟨Φ, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) g, ⟨g, rfl⟩, rfl⟩

end L1LEmbedded

end MeasureTheory.Lp

/-! ### Negative Witness: `C₀(ι, 𝕜)` and `C₀(ℕ, ℝ)` Are Not $L$-Embedded -/

namespace ZeroAtInftyContinuousMap

/-- On any infinite discrete index type `ι`, the Banach space `C₀(ι, 𝕜)` of sequences vanishing at
infinity is **not** $L$-embedded over `𝕜` (`ℝ` or `ℂ`). -/
theorem not_isLEmbedded {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]
    [Infinite ι] : ¬ NormedSpace.IsLEmbedded 𝕜 C₀(ι, 𝕜) := by
  classical
  rintro hX
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 ≃ₗᵢ[𝕜] StrongDual 𝕜 C₀(ι, 𝕜) := dualEquiv 𝕜 ι
  let e₂ : lp (fun _ : ι ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) :=
    lp.dualEquiv 𝕜 ι ∞ 1 ENNReal.one_ne_top
  let iso : lp (fun _ : ι ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 C₀(ι, 𝕜)) :=
    e₂.trans (dualLinearIsometryEquiv e₁.symm)
  have hiso_inc (f : C₀(ι, 𝕜)) :
      iso (toLpInfty 𝕜 f) = NormedSpace.inclusionInDoubleDual 𝕜 C₀(ι, 𝕜) f := by
    ext Λ
    change (e₂ (toLpInfty 𝕜 f)) (e₁.symm Λ) = Λ f
    rw [lp.dualEquiv_apply]
    simpa only [e₁, dualEquiv_symm_apply, toLpInfty_apply, mul_comm] using
      (hasSum_apply_single_one_mul Λ f).tsum_eq
  let u : lp (fun _ : ι ↦ 𝕜) ∞ := 1
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 C₀(ι, 𝕜)) := iso u
  have hu_norm : ‖u‖ = 1 := norm_one
  have hΦ_norm : ‖Φ‖ = 1 := (iso.norm_map u).trans hu_norm
  have hsub_eval (g : C₀(ι, 𝕜)) (j : ι) : (u - toLpInfty 𝕜 g) j = 1 - g j := by
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply, toLpInfty_apply]
  have hdist_ge_one (g : C₀(ι, 𝕜)) : 1 ≤ ‖Φ - NormedSpace.inclusionInDoubleDual 𝕜 C₀(ι, 𝕜) g‖ := by
    rw [← hiso_inc g, ← map_sub, iso.norm_map]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have htend := g.tendsto_cofinite
    have hev : ∀ᶠ i in cofinite, ‖g i‖ < ε :=
      Metric.tendsto_nhds.mp htend ε hε |>.mono fun i hi ↦ by simpa [dist_zero_right] using hi
    obtain ⟨i₀, hi₀⟩ := hev.exists
    have hcoord : 1 - ε < ‖(u - toLpInfty 𝕜 g) i₀‖ := by
      have htri : (1 : ℝ) - ‖g i₀‖ ≤ ‖(1 : 𝕜) - g i₀‖ := by
        simpa using norm_sub_norm_le (1 : 𝕜) (g i₀)
      rw [hsub_eval]
      linarith
    have hle_sup : ‖(u - toLpInfty 𝕜 g) i₀‖ ≤ ‖u - toLpInfty 𝕜 g‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (u - toLpInfty 𝕜 g) i₀
    linarith
  set z : C₀(ι, 𝕜) := hX.bidualRetr Φ with hz_def
  have hz0 : z = 0 := by
    have hdecomp := hX.norm_bidual_eq Φ
    have hge := hdist_ge_one z
    rw [hΦ_norm, ← hz_def] at hdecomp
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg z))
  let i₀ : ι := Classical.arbitrary ι
  let e₀ : C₀(ι, 𝕜) := single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hΦ_sub_e₀ : ‖Φ - NormedSpace.inclusionInDoubleDual 𝕜 C₀(ι, 𝕜) e₀‖ ≤ 1 := by
    rw [← hiso_inc e₀, ← map_sub, iso.norm_map]
    refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
    rw [hsub_eval]
    by_cases hj : j = i₀ <;> simp [e₀, single_apply, hj]
  have hdecomp_e₀ := hX.norm_bidual_decomp Φ e₀
  rw [← hz_def, hz0, zero_sub, norm_neg, he₀_norm, map_zero, sub_zero, hΦ_norm] at hdecomp_e₀
  linarith

end ZeroAtInftyContinuousMap

namespace NormedSpace

/-- **Negative witness**: the real Banach space `C₀(ℕ, ℝ)` of real sequences vanishing at infinity
is **not** $L$-embedded. -/
theorem not_isLEmbedded_zeroAtInftyContinuousMap_nat_real :
    ¬ IsLEmbedded ℝ C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.not_isLEmbedded

end NormedSpace
