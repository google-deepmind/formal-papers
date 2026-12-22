module

public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Convex.Strict.Extreme
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Extreme Points of the Dual Ball and Bidual Splitting for $M$-Ideals

Dual $L$-summand lifting, dual unit-ball extreme-point decomposition, and bidual $M$-summand
splitting for $M$-ideals in normed spaces, building on `PaperLib.Analysis.Normed.MStructure`:
for an $M$-ideal `Z : Submodule 𝕜 Y` over `RCLike 𝕜`, `hZ.lProjection` yields the linear isometric
Hahn--Banach lift `hZ.dualLift : StrongDual 𝕜 Z →ₗᵢ[𝕜] StrongDual 𝕜 Y`, the $\ell^1$-splitting
`Y* = Z* ⊕₁ Z⊥`, the real dual extreme-point partition (for `Z ≠ ⊥`, `Z ≠ ⊤`), the bidual isometry
`Z.doubleDualEquivDoubleOrthogonal`, and the adjoint $M$-projection onto `Z.doubleOrthogonal`.

## Main declarations

* `Submodule.dualRestrictL`, `Submodule.IsMIdeal.lProjection`,
  `Submodule.IsMIdeal.lProjection_spec`, `Submodule.IsMIdeal.dualLift`,
  `Submodule.IsMIdeal.eq_dualLift_add_lProjection`,
  `Submodule.IsMIdeal.norm_eq_norm_dualRestrictL_add_norm_lProjection`,
  `Submodule.IsMIdeal.existsUnique_extension_norm_eq`: canonical dual $L$-projection, linear
  isometric Hahn--Banach lifting, dual $\ell^1$-decomposition, and unique norm-preserving
  extension.
* `Submodule.image_subtype_extremePoints_closedBall`,
  `Submodule.IsMIdeal.extremePoints_dual_closedBall`,
  `Submodule.IsMIdeal.extremePoints_dual_closedBall_subtype`,
  `Submodule.IsMIdeal.extremePoints_dual_closedBall_quotient`,
  `Submodule.IsMIdeal.extremePoints_dual_closedBall_inter_sphere`,
  `Submodule.IsMIdeal.disjoint_dualLift_extremePoints_orthogonalBilin`: extreme-point partition of
  the closed dual unit ball for an $M$-ideal.
* `Submodule.doubleOrthogonal`, `Submodule.doubleDualEquivDoubleOrthogonal`,
  `ContinuousLinearMap.norm_bidualMap`, `ContinuousLinearMap.bidual_range_le_doubleOrthogonal`,
  `Submodule.IsMIdeal.isMProjection_precomp_lProjection`,
  `Submodule.IsMIdeal.isMSummand_doubleOrthogonal`,
  `Submodule.IsMIdeal.norm_precomp_lProjection_inclusionInDoubleDual`: double-annihilator bidual
  isometry, adjoint $M$-projection onto `Z⊥⊥`, and exact distance formula to `Z`.
* `NormedSpace.withLpInfSndSubmodule_isMIdeal`,
  `NormedSpace.withLpInfSndSubmodule_extremePoints_dual_closedBall`,
  `NormedSpace.withLpInfSndSubmodule_bidual_infDist`,
  `NormedSpace.piLpOneCoord_not_isMIdeal_and_extremePoints_fail`,
  `NormedSpace.real_bot_top_extremePoints_sharpness`: non-vacuity and sharpness witnesses on
  `WithLp ∞ (ℝ × ℝ)`, `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, and `ℝ`.

## References

* Arpita Mal, *An approximation problem in the space of bounded operators*, arXiv:2203.10266
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace Submodule

section DualRestriction

variable {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Continuous linear restriction map `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Z` given by
precomposition with the submodule inclusion `Z.subtypeL`. -/
@[expose] def dualRestrictL (Z : Submodule 𝕜 Y) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Z :=
  ContinuousLinearMap.precomp 𝕜 Z.subtypeL

/-- Definitional unfolding of `Submodule.dualRestrictL`. -/
theorem dualRestrictL_def (Z : Submodule 𝕜 Y) :
    Z.dualRestrictL = ContinuousLinearMap.precomp 𝕜 Z.subtypeL := rfl

/-- Evaluation of the restricted continuous linear functional `Z.dualRestrictL f` on `z : Z`. -/
@[simp, grind =] theorem dualRestrictL_apply (Z : Submodule 𝕜 Y) (f : StrongDual 𝕜 Y) (z : Z) :
    Z.dualRestrictL f z = f z := rfl

/-- The kernel of `Z.dualRestrictL` is the continuous annihilator
`Z.orthogonalBilin (topDualPairing 𝕜 Y).flip`. -/
theorem ker_dualRestrictL (Z : Submodule 𝕜 Y) :
    LinearMap.ker Z.dualRestrictL.toLinearMap = Z.orthogonalBilin (topDualPairing 𝕜 Y).flip :=
  Z.ker_precomp_subtypeL

/-- A continuous linear functional vanishes on restriction to `Z` iff it lies in the continuous
annihilator of `Z`. -/
theorem mem_ker_dualRestrictL_iff (Z : Submodule 𝕜 Y) (f : StrongDual 𝕜 Y) :
    Z.dualRestrictL f = 0 ↔ f ∈ Z.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
  rw [← Z.ker_dualRestrictL, LinearMap.mem_ker]; rfl

/-- Operator norm contractivity `‖Z.dualRestrictL‖ ≤ 1`. -/
theorem opNorm_dualRestrictL_le (Z : Submodule 𝕜 Y) : ‖Z.dualRestrictL‖ ≤ 1 :=
  (ContinuousLinearMap.norm_precomp_le Z.subtypeL).trans Z.norm_subtypeL_le

/-- Restriction to a submodule does not increase functional norm: `‖Z.dualRestrictL f‖ ≤ ‖f‖`. -/
theorem norm_dualRestrictL_le (Z : Submodule 𝕜 Y) (f : StrongDual 𝕜 Y) :
    ‖Z.dualRestrictL f‖ ≤ ‖f‖ :=
  (Z.dualRestrictL.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) Z.opNorm_dualRestrictL_le)

/-- Hahn--Banach surjectivity of continuous restriction `Z.dualRestrictL`. -/
theorem surjective_dualRestrictL [IsRCLikeNormedField 𝕜] (Z : Submodule 𝕜 Y) :
    Function.Surjective Z.dualRestrictL :=
  Z.surjective_precomp_subtypeL

end DualRestriction

section MIdealDualDecomposition

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Existence and uniqueness of the canonical $L$-projection on `StrongDual 𝕜 Y` onto the
continuous annihilator `Z.orthogonalBilin (topDualPairing 𝕜 Y).flip` of an $M$-ideal `Z`. -/
theorem IsMIdeal.existsUnique_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    ∃! P : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y,
      IsLprojection (StrongDual 𝕜 Y) P ∧
        LinearMap.range P.toLinearMap = Z.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
  obtain ⟨P, hP, hPr⟩ := isLSummand_iff.mp (isMIdeal_iff.mp hZ).2
  have hle : ∀ {A B : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y},
      IsLprojection (StrongDual 𝕜 Y) A →
      IsLprojection (StrongDual 𝕜 Y) B →
      LinearMap.range B.toLinearMap ≤ LinearMap.range A.toLinearMap →
      ∀ f : StrongDual 𝕜 Y, A (B f) = B f ∧ ‖A f‖ = ‖B f‖ + ‖A ((1 - B) f)‖ := by
    intro A B hA hB hr f
    have hAB : A (B f) = B f :=
      (LinearMap.IsIdempotentElem.mem_range_iff
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hA.proj)).mp (hr ⟨f, rfl⟩)
    have hrem : (1 - A) ((1 - B) f) = (1 - A) f := by
      change (f - B f) - A (f - B f) = f - A f
      rw [map_sub, hAB]; abel
    have h1 : ‖f‖ = ‖B f‖ + ‖(1 - B) f‖ := hB.Lnorm f
    have h2 : ‖(1 - B) f‖ = ‖A ((1 - B) f)‖ + ‖(1 - A) ((1 - B) f)‖ := hA.Lnorm ((1 - B) f)
    have h3 : ‖f‖ = ‖A f‖ + ‖(1 - A) f‖ := hA.Lnorm f
    exact ⟨hAB, by linarith [hrem ▸ h2]⟩
  refine ⟨P, ⟨hP, hPr⟩, fun Q ⟨hQ, hQr⟩ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨hPQ, hnorm1⟩ := hle hP hQ (hQr.trans_le hPr.ge) f
  obtain ⟨_, hnorm2⟩ := hle hQ hP (hPr.trans_le hQr.ge) f
  have hzero_norm : ‖P ((1 - Q) f)‖ = 0 :=
    le_antisymm (by linarith [norm_nonneg (Q ((1 - P) f))]) (norm_nonneg _)
  have hzero : P ((1 - Q) f) = 0 := ContinuousLinearMap.ext fun y ↦
    norm_le_zero_iff.mp (((P ((1 - Q) f)).le_opNorm y).trans_eq (by rw [hzero_norm, zero_mul]))
  change Q f = P f
  have hsub : P f - P (Q f) = 0 := by simpa [map_sub] using hzero
  rw [← hPQ, sub_eq_zero.mp hsub]

/-- The canonical $L$-projection on `StrongDual 𝕜 Y` whose range is the continuous annihilator
`Z.orthogonalBilin (topDualPairing 𝕜 Y).flip` of an $M$-ideal `Z`. -/
@[expose] noncomputable def IsMIdeal.lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y :=
  Classical.choose hZ.existsUnique_lProjection

/-- Specification of `Submodule.IsMIdeal.lProjection`: it is a bounded linear $L$-projection on
`StrongDual 𝕜 Y` with range `Z.orthogonalBilin (topDualPairing 𝕜 Y).flip`. -/
theorem IsMIdeal.lProjection_spec {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    IsLprojection (StrongDual 𝕜 Y) hZ.lProjection ∧
      LinearMap.range hZ.lProjection.toLinearMap =
        Z.orthogonalBilin (topDualPairing 𝕜 Y).flip :=
  (Classical.choose_spec hZ.existsUnique_lProjection).1

/-- `hZ.lProjection` is a bounded linear $L$-projection on `StrongDual 𝕜 Y`. -/
theorem IsMIdeal.isLProjection_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    IsLprojection (StrongDual 𝕜 Y) hZ.lProjection :=
  hZ.lProjection_spec.1

/-- The range of `hZ.lProjection` equals the continuous annihilator of `Z`. -/
theorem IsMIdeal.range_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    LinearMap.range hZ.lProjection.toLinearMap = Z.orthogonalBilin (topDualPairing 𝕜 Y).flip :=
  hZ.lProjection_spec.2

/-- Uniqueness of the canonical dual $L$-projection: any $L$-projection on `StrongDual 𝕜 Y`
with range `Z.orthogonalBilin (topDualPairing 𝕜 Y).flip` equals `hZ.lProjection`. -/
theorem IsMIdeal.lProjection_unique {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    {Q : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y}
    (hQ : IsLprojection (StrongDual 𝕜 Y) Q)
    (hQr : LinearMap.range Q.toLinearMap = Z.orthogonalBilin (topDualPairing 𝕜 Y).flip) :
    Q = hZ.lProjection :=
  (Classical.choose_spec hZ.existsUnique_lProjection).2 Q ⟨hQ, hQr⟩

/-- Every value `hZ.lProjection f` lies in the continuous annihilator of `Z`. -/
theorem IsMIdeal.lProjection_mem_orthogonalBilin {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : hZ.lProjection f ∈ Z.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
  rw [← hZ.range_lProjection]; exact ⟨f, rfl⟩

/-- The canonical dual $L$-projection kills vectors in `Z`: `(hZ.lProjection f) y = 0` for
all `y ∈ Z`. -/
@[simp] theorem IsMIdeal.lProjection_apply_mem {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) {y : Y} (hy : y ∈ Z) : hZ.lProjection f y = 0 :=
  (mem_orthogonalBilin.mp (hZ.lProjection_mem_orthogonalBilin f)) y hy

/-- Fixed points of `hZ.lProjection` are precisely elements of the continuous annihilator of `Z`. -/
theorem IsMIdeal.lProjection_eq_self_iff {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) :
    hZ.lProjection f = f ↔ f ∈ Z.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
  rw [← hZ.range_lProjection]
  exact (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap
      hZ.isLProjection_lProjection.proj)).symm

/-- Any functional annihilating `Z` is fixed by `hZ.lProjection`. -/
theorem IsMIdeal.lProjection_eq_self {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) {f : StrongDual 𝕜 Y}
    (hf : f ∈ Z.orthogonalBilin (topDualPairing 𝕜 Y).flip) : hZ.lProjection f = f :=
  (hZ.lProjection_eq_self_iff f).mpr hf

/-- Idempotence of `hZ.lProjection` on elements. -/
@[simp] theorem IsMIdeal.lProjection_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : hZ.lProjection (hZ.lProjection f) = hZ.lProjection f :=
  DFunLike.congr_fun hZ.isLProjection_lProjection.proj.eq f

/-- Restricting `hZ.lProjection f` to `Z` yields `0`. -/
@[simp] theorem IsMIdeal.dualRestrictL_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : Z.dualRestrictL (hZ.lProjection f) = 0 := by
  ext z; exact hZ.lProjection_apply_mem f z.property

/-- Restricting `(1 - hZ.lProjection) f` to `Z` recovers `Z.dualRestrictL f`. -/
theorem IsMIdeal.dualRestrictL_one_sub_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : Z.dualRestrictL ((1 - hZ.lProjection) f) = Z.dualRestrictL f := by
  change Z.dualRestrictL (f - hZ.lProjection f) = Z.dualRestrictL f
  rw [map_sub, hZ.dualRestrictL_lProjection, sub_zero]

/-- If two functionals in `StrongDual 𝕜 Y` have the same restriction to `Z`, then they have the
same complementary component under `1 - hZ.lProjection`. -/
theorem IsMIdeal.one_sub_lProjection_eq_of_dualRestrictL_eq {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    {f₁ f₂ : StrongDual 𝕜 Y} (h : Z.dualRestrictL f₁ = Z.dualRestrictL f₂) :
    (1 - hZ.lProjection) f₁ = (1 - hZ.lProjection) f₂ := by
  have hker : f₁ - f₂ ∈ Z.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
    rw [← Z.mem_ker_dualRestrictL_iff, map_sub, h, sub_self]
  have hfix : hZ.lProjection (f₁ - f₂) = f₁ - f₂ := hZ.lProjection_eq_self hker
  rw [← sub_eq_zero, ← map_sub]
  change (f₁ - f₂) - hZ.lProjection (f₁ - f₂) = 0
  rw [hfix, sub_self]

/-- Contractivity `‖hZ.lProjection f‖ ≤ ‖f‖`. -/
theorem IsMIdeal.norm_lProjection_le {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : ‖hZ.lProjection f‖ ≤ ‖f‖ :=
  hZ.isLProjection_lProjection.norm_smul_le f

/-- Contractivity `‖(1 - hZ.lProjection) f‖ ≤ ‖f‖`. -/
theorem IsMIdeal.norm_one_sub_lProjection_le {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : ‖(1 - hZ.lProjection) f‖ ≤ ‖f‖ :=
  hZ.isLProjection_lProjection.norm_one_sub_smul_le f

/-- The $\ell^1$-norm decomposition `‖f‖ = ‖hZ.lProjection f‖ + ‖(1 - hZ.lProjection) f‖` on
`StrongDual 𝕜 Y`. -/
theorem IsMIdeal.norm_eq_lProjection_add_one_sub {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : ‖f‖ = ‖hZ.lProjection f‖ + ‖(1 - hZ.lProjection) f‖ :=
  hZ.isLProjection_lProjection.Lnorm f

/-- Canonical Hahn--Banach $L$-summand lifting `StrongDual 𝕜 Z →ₗᵢ[𝕜] StrongDual 𝕜 Y` for an
$M$-ideal `Z`: sends `g` to `(1 - hZ.lProjection) f` for any Hahn--Banach extension `f` of `g`. -/
@[expose] noncomputable def IsMIdeal.dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    StrongDual 𝕜 Z →ₗᵢ[𝕜] StrongDual 𝕜 Y where
  toFun g := (1 - hZ.lProjection) (Classical.choose (exists_extension_norm_eq Z g))
  map_add' g₁ g₂ := by
    let f₁ := Classical.choose (exists_extension_norm_eq Z g₁)
    let f₂ := Classical.choose (exists_extension_norm_eq Z g₂)
    refine (hZ.one_sub_lProjection_eq_of_dualRestrictL_eq
        (ContinuousLinearMap.ext fun z ↦ ?_)).trans (map_add _ f₁ f₂)
    have h1 : f₁ z = g₁ z := (Classical.choose_spec (exists_extension_norm_eq Z g₁)).1 z
    have h2 : f₂ z = g₂ z := (Classical.choose_spec (exists_extension_norm_eq Z g₂)).1 z
    have h12 := (Classical.choose_spec (exists_extension_norm_eq Z (g₁ + g₂))).1 z
    change (Classical.choose (exists_extension_norm_eq Z (g₁ + g₂))) z = f₁ z + f₂ z
    rw [h12, h1, h2]
    rfl
  map_smul' c g := by
    let f := Classical.choose (exists_extension_norm_eq Z g)
    refine (hZ.one_sub_lProjection_eq_of_dualRestrictL_eq
        (ContinuousLinearMap.ext fun z ↦ ?_)).trans (map_smul _ c f)
    have h1 : f z = g z := (Classical.choose_spec (exists_extension_norm_eq Z g)).1 z
    have h12 := (Classical.choose_spec (exists_extension_norm_eq Z (c • g))).1 z
    change (Classical.choose (exists_extension_norm_eq Z (c • g))) z = c • f z
    rw [h12, h1]
    rfl
  norm_map' g := by
    let f := Classical.choose (exists_extension_norm_eq Z g)
    have hspec := Classical.choose_spec (exists_extension_norm_eq Z g)
    have hf : Z.dualRestrictL f = g := ContinuousLinearMap.ext hspec.1
    refine le_antisymm ((hZ.norm_one_sub_lProjection_le f).trans_eq hspec.2) ?_
    have hres : Z.dualRestrictL ((1 - hZ.lProjection) f) = g := by
      rw [hZ.dualRestrictL_one_sub_lProjection, hf]
    calc ‖g‖ = ‖Z.dualRestrictL ((1 - hZ.lProjection) f)‖ := by rw [hres]
      _ ≤ ‖(1 - hZ.lProjection) f‖ := Z.norm_dualRestrictL_le _

/-- Independence of choice of extension: for any `f : StrongDual 𝕜 Y` with `Z.dualRestrictL f = g`,
`hZ.dualLift g = (1 - hZ.lProjection) f`. -/
theorem IsMIdeal.dualLift_eq_one_sub_of_dualRestrictL_eq {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    {g : StrongDual 𝕜 Z} {f : StrongDual 𝕜 Y} (hf : Z.dualRestrictL f = g) :
    hZ.dualLift g = (1 - hZ.lProjection) f := by
  let f₀ := Classical.choose (exists_extension_norm_eq Z g)
  have hf₀ : Z.dualRestrictL f₀ = g :=
    ContinuousLinearMap.ext (Classical.choose_spec (exists_extension_norm_eq Z g)).1
  exact hZ.one_sub_lProjection_eq_of_dualRestrictL_eq (hf₀.trans hf.symm)

/-- Restriction recovers any functional lifted via `hZ.dualLift`:
`Z.dualRestrictL (hZ.dualLift g) = g`. -/
@[simp, grind =] theorem IsMIdeal.dualRestrictL_dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (g : StrongDual 𝕜 Z) : Z.dualRestrictL (hZ.dualLift g) = g := by
  obtain ⟨f, hf, _⟩ := exists_extension_norm_eq Z g
  have hrf : Z.dualRestrictL f = g := ContinuousLinearMap.ext hf
  rw [hZ.dualLift_eq_one_sub_of_dualRestrictL_eq hrf, hZ.dualRestrictL_one_sub_lProjection, hrf]

/-- On `Z`, `hZ.dualLift g` agrees with `g`. -/
@[simp] theorem IsMIdeal.dualLift_apply_coe {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (g : StrongDual 𝕜 Z) (z : Z) : hZ.dualLift g (z : Y) = g z :=
  calc hZ.dualLift g (z : Y) = Z.dualRestrictL (hZ.dualLift g) z := rfl
    _ = g z := by rw [hZ.dualRestrictL_dualLift]

/-- `hZ.dualLift g` preserves norm: `‖hZ.dualLift g‖ = ‖g‖`. -/
theorem IsMIdeal.norm_dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) (g : StrongDual 𝕜 Z) :
    ‖hZ.dualLift g‖ = ‖g‖ :=
  hZ.dualLift.norm_map g

/-- The canonical dual $L$-projection vanishes on the image of `hZ.dualLift`. -/
@[simp] theorem IsMIdeal.lProjection_dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (g : StrongDual 𝕜 Z) : hZ.lProjection (hZ.dualLift g) = 0 := by
  obtain ⟨f, hf, _⟩ := exists_extension_norm_eq Z g
  rw [hZ.dualLift_eq_one_sub_of_dualRestrictL_eq (ContinuousLinearMap.ext hf)]
  exact DFunLike.congr_fun hZ.isLProjection_lProjection.proj.mul_one_sub_self f

/-- `1 - hZ.lProjection` fixes the image of `hZ.dualLift`. -/
theorem IsMIdeal.one_sub_lProjection_dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (g : StrongDual 𝕜 Z) : (1 - hZ.lProjection) (hZ.dualLift g) = hZ.dualLift g := by
  change hZ.dualLift g - hZ.lProjection (hZ.dualLift g) = hZ.dualLift g
  rw [hZ.lProjection_dualLift, sub_zero]

/-- Applying `hZ.dualLift` after restriction gives `(1 - hZ.lProjection) f`. -/
@[simp] theorem IsMIdeal.dualLift_dualRestrictL {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : hZ.dualLift (Z.dualRestrictL f) = (1 - hZ.lProjection) f :=
  hZ.dualLift_eq_one_sub_of_dualRestrictL_eq rfl

/-- Canonical dual $\ell^1$-splitting `Y* = Z* ⊕₁ Z⊥`: every `f : StrongDual 𝕜 Y` decomposes as
`hZ.dualLift (Z.dualRestrictL f) + hZ.lProjection f`. -/
theorem IsMIdeal.eq_dualLift_add_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : f = hZ.dualLift (Z.dualRestrictL f) + hZ.lProjection f := by
  rw [hZ.dualLift_dualRestrictL]
  change f = (f - hZ.lProjection f) + hZ.lProjection f
  rw [sub_add_cancel]

/-- Norm additivity for the canonical $M$-ideal dual decomposition `Y* = Z* ⊕₁ Z⊥`:
`‖f‖ = ‖Z.dualRestrictL f‖ + ‖hZ.lProjection f‖`. -/
theorem IsMIdeal.norm_eq_norm_dualRestrictL_add_norm_lProjection {Z : Submodule 𝕜 Y}
    (hZ : Z.IsMIdeal) (f : StrongDual 𝕜 Y) :
    ‖f‖ = ‖Z.dualRestrictL f‖ + ‖hZ.lProjection f‖ := by
  rw [hZ.norm_eq_lProjection_add_one_sub f, add_comm, ← hZ.dualLift_dualRestrictL f,
    hZ.norm_dualLift]

/-- Membership in the range of `hZ.dualLift` is characterized by `hZ.lProjection f = 0`. -/
theorem IsMIdeal.mem_range_dualLift_iff {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (f : StrongDual 𝕜 Y) : f ∈ Set.range hZ.dualLift ↔ hZ.lProjection f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩; exact hZ.lProjection_dualLift g
  · intro hf
    refine ⟨Z.dualRestrictL f, ?_⟩
    rw [hZ.dualLift_dualRestrictL]
    change f - hZ.lProjection f = f
    rw [hf, sub_zero]

/-- The range of `hZ.dualLift` equals the kernel of `hZ.lProjection`. -/
theorem IsMIdeal.range_dualLift {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    LinearMap.range hZ.dualLift.toLinearMap = LinearMap.ker hZ.lProjection.toLinearMap := by
  ext f
  simpa [LinearMap.mem_range, LinearMap.mem_ker] using hZ.mem_range_dualLift_iff f

/-- Uniqueness of norm-preserving Hahn--Banach extensions from an $M$-ideal: any extension `f`
of `g : StrongDual 𝕜 Z` with `‖f‖ = ‖g‖` equals `hZ.dualLift g`. -/
theorem IsMIdeal.eq_dualLift_of_dualRestrictL_eq_of_norm_eq {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    {g : StrongDual 𝕜 Z} {f : StrongDual 𝕜 Y} (hf : Z.dualRestrictL f = g)
    (hnorm : ‖f‖ = ‖g‖) : f = hZ.dualLift g := by
  have hsum := hZ.norm_eq_norm_dualRestrictL_add_norm_lProjection f
  rw [hf, hnorm] at hsum
  have h0n : ‖hZ.lProjection f‖ = 0 := by linarith [norm_nonneg (hZ.lProjection f)]
  have h0 : hZ.lProjection f = 0 := by
    ext y
    exact norm_eq_zero.mp (le_antisymm
      (((hZ.lProjection f).le_opNorm y).trans (by rw [h0n, zero_mul])) (norm_nonneg _))
  rw [hZ.eq_dualLift_add_lProjection f, hf, h0, add_zero]

/-- An $M$-ideal has the unique Hahn--Banach extension property: every `g : StrongDual 𝕜 Z` admits a
unique norm-preserving continuous extension to `Y`. -/
theorem IsMIdeal.existsUnique_extension_norm_eq {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (g : StrongDual 𝕜 Z) : ∃! f : StrongDual 𝕜 Y, Z.dualRestrictL f = g ∧ ‖f‖ = ‖g‖ :=
  ⟨hZ.dualLift g, ⟨hZ.dualRestrictL_dualLift g, hZ.norm_dualLift g⟩, fun _ ⟨hf, hn⟩ ↦
    hZ.eq_dualLift_of_dualRestrictL_eq_of_norm_eq hf hn⟩

end MIdealDualDecomposition

section ExtremePoints

/-- Pushing extreme points along a submodule inclusion `Subtype.val : S → E` equals taking extreme
points of the pushed set. -/
theorem image_subtype_extremePoints {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (S : Submodule 𝕜 E) (s : Set S) :
    ((Subtype.val : S → E) '' s.extremePoints 𝕜) =
      ((Subtype.val : S → E) '' s).extremePoints 𝕜 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem _ hx.1, ?_⟩
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hxy⟩
    rw [hx.2 hx₁ hx₂ ⟨a, b, ha, hb, hab, Subtype.ext (by simpa using hxy)⟩]
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hxx⟩ ↦ ?_⟩, rfl⟩
    exact Subtype.ext (hy (Set.mem_image_of_mem _ hx₁) (Set.mem_image_of_mem _ hx₂)
      ⟨a, b, ha, hb, hab, congrArg Subtype.val hxx⟩)

/-- Pushing extreme points of `Metric.closedBall (0 : S) r` along `Subtype.val : S → E` equals the
extreme points of `Metric.closedBall (0 : E) r ∩ S`. -/
theorem image_subtype_extremePoints_closedBall {𝕜 E : Type*} [NormedField 𝕜] [LinearOrder 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (S : Submodule 𝕜 E) (r : ℝ) :
    ((Subtype.val : S → E) '' (Metric.closedBall (0 : S) r).extremePoints 𝕜) =
      (Metric.closedBall (0 : E) r ∩ (S : Set E)).extremePoints 𝕜 := by
  have himg : (Subtype.val : S → E) '' Metric.closedBall (0 : S) r =
      Metric.closedBall (0 : E) r ∩ (S : Set E) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx, x.property⟩
    · rintro ⟨hy, hyS⟩
      exact ⟨⟨y, hyS⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy, rfl⟩
  rw [← himg]
  exact S.image_subtype_extremePoints (Metric.closedBall (0 : S) r)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Forward inclusion in the extreme-point characterization of the dual unit ball for an $M$-ideal:
every extreme point of `closedBall (0 : StrongDual ℝ Y) 1` belongs either to
`hZ.dualLift '' (closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ` or to
`(closedBall (0 : StrongDual ℝ Y) 1 ∩ Z⊥).extremePoints ℝ`. -/
theorem IsMIdeal.extremePoints_dual_closedBall_subset {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ⊆
      (hZ.dualLift '' (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ) ∪
        ((Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
          (Z.orthogonalBilin (topDualPairing ℝ Y).flip :
            Set (StrongDual ℝ Y))).extremePoints ℝ) := by
  intro y hy
  let P := hZ.lProjection
  by_cases hPy : P y = 0
  · left
    have hy_lift : hZ.dualLift (Z.dualRestrictL y) = y := by
      rw [hZ.dualLift_dualRestrictL]; change y - P y = y; rw [hPy, sub_zero]
    refine ⟨Z.dualRestrictL y, ⟨?_, fun g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, hy_lift⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (Z.norm_dualRestrictL_le y).trans (by simpa [dist_zero_right] using hy.1)
    · have hseg' : y ∈ openSegment ℝ (hZ.dualLift g₁) (hZ.dualLift g₂) :=
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb, hy_lift]⟩
      have hg₁' : hZ.dualLift g₁ ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, hZ.norm_dualLift] using hg₁
      have hg₂' : hZ.dualLift g₂ ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, hZ.norm_dualLift] using hg₂
      exact hZ.dualLift.injective ((hy.2 hg₁' hg₂' hseg').trans hy_lift.symm)
  · by_cases h1Py : (1 - P) y = 0
    · right
      have hy_mem : y ∈ Z.orthogonalBilin (topDualPairing ℝ Y).flip := by
        rw [← hZ.range_lProjection]; exact ⟨y, (sub_eq_zero.mp h1Py).symm⟩
      exact inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left
        ⟨⟨hy.1, hy_mem⟩, hy⟩
    · exfalso
      have : Nontrivial (StrongDual ℝ Y) := ⟨⟨P y, 0, hPy⟩⟩
      have hynorm : ‖y‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere hy
      set a : ℝ := ‖(1 - P) y‖
      set b : ℝ := ‖P y‖
      have ha : 0 < a := norm_pos_iff.mpr h1Py
      have hb : 0 < b := norm_pos_iff.mpr hPy
      have hab : a + b = 1 := by rw [← hynorm, hZ.norm_eq_lProjection_add_one_sub y, add_comm]
      let u : StrongDual ℝ Y := a⁻¹ • (1 - P) y
      let v : StrongDual ℝ Y := b⁻¹ • P y
      have hu : u ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
      have hv : v ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne']
      have hseg : y ∈ openSegment ℝ u v := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        simp only [u, v, smul_smul, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', one_smul]
        change (y - P y) + P y = y; rw [sub_add_cancel]
      have hPu : P u = 0 := by
        have hP1P : P ((1 - P) y) = 0 := by
          change (P * (1 - P)) y = 0
          rw [hZ.isLProjection_lProjection.proj.mul_one_sub_self]
          rfl
        rw [map_smul, hP1P, smul_zero]
      exact hPy (by rw [← hy.2 hu hv hseg, hPu])

/-- If `g` is an extreme point of `closedBall (0 : StrongDual ℝ Z) 1` with `‖g‖ = 1`, then
`hZ.dualLift g` is an extreme point of `closedBall (0 : StrongDual ℝ Y) 1`. -/
theorem IsMIdeal.dualLift_mem_extremePoints_of_norm_eq_one {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    {g : StrongDual ℝ Z} (hg : g ∈ (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ)
    (hgnorm : ‖g‖ = 1) :
    hZ.dualLift g ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ := by
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hZ.norm_dualLift] using hg.1, ?_⟩
  rintro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have hsegZ : g ∈ openSegment ℝ (Z.dualRestrictL y₁) (Z.dualRestrictL y₂) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add, hcomb, hZ.dualRestrictL_dualLift]
  have hy₁Z : Z.dualRestrictL y₁ ∈ Metric.closedBall (0 : StrongDual ℝ Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Z.norm_dualRestrictL_le y₁).trans (by simpa [dist_zero_right] using hy₁)
  have hy₂Z : Z.dualRestrictL y₂ ∈ Metric.closedBall (0 : StrongDual ℝ Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Z.norm_dualRestrictL_le y₂).trans (by simpa [dist_zero_right] using hy₂)
  have hres1 : Z.dualRestrictL y₁ = g := hg.2 hy₁Z hy₂Z hsegZ
  have hnorm1 : ‖y₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₁
  have hsplit1 := hZ.norm_eq_norm_dualRestrictL_add_norm_lProjection y₁
  rw [hres1, hgnorm] at hsplit1
  have hPy1 : hZ.lProjection y₁ = 0 :=
    norm_eq_zero.mp (by linarith [norm_nonneg (hZ.lProjection y₁)])
  rw [hZ.eq_dualLift_add_lProjection y₁, hres1, hPy1, add_zero]

/-- If `f` is an extreme point of `closedBall (0 : StrongDual ℝ Y) 1 ∩ Z⊥` with `‖f‖ = 1`, then
`f` is an extreme point of `closedBall (0 : StrongDual ℝ Y) 1`. -/
theorem IsMIdeal.mem_extremePoints_of_mem_extremePoints_inter_orthogonalBilin_of_norm_eq_one
    {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal) {f : StrongDual ℝ Y}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
      (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y))).extremePoints ℝ)
    (hfnorm : ‖f‖ = 1) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ := by
  refine ⟨hf.1.1, ?_⟩
  rintro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩
  let P := hZ.lProjection
  have hPf : P f = f := hZ.lProjection_eq_self hf.1.2
  have hy₁_norm : ‖y₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₁
  have hy₂_norm : ‖y₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₂
  have hP1_le : ‖P y₁‖ ≤ ‖y₁‖ := hZ.norm_lProjection_le y₁
  have hP2_le : ‖P y₂‖ ≤ ‖y₂‖ := hZ.norm_lProjection_le y₂
  have hnorm_chain : 1 ≤ a * ‖P y₁‖ + b * ‖P y₂‖ := by
    calc 1 = ‖f‖ := hfnorm.symm
      _ = ‖a • P y₁ + b • P y₂‖ := by rw [← map_smul, ← map_smul, ← map_add, hcomb, hPf]
      _ ≤ ‖a • P y₁‖ + ‖b • P y₂‖ := norm_add_le _ _
      _ = a * ‖P y₁‖ + b * ‖P y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hupper : a * ‖P y₁‖ + b * ‖P y₂‖ ≤ a * ‖y₁‖ + b * ‖y₂‖ :=
    add_le_add (mul_le_mul_of_nonneg_left hP1_le ha.le) (mul_le_mul_of_nonneg_left hP2_le hb.le)
  have hupper1 : a * ‖y₁‖ + b * ‖y₂‖ ≤ 1 := by
    calc a * ‖y₁‖ + b * ‖y₂‖ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁_norm ha.le)
          (mul_le_mul_of_nonneg_left hy₂_norm hb.le)
      _ = 1 := by rw [mul_one, mul_one, hab]
  have hn1 : 0 ≤ a * (‖y₁‖ - ‖P y₁‖) := mul_nonneg ha.le (sub_nonneg.mpr hP1_le)
  have hn2 : 0 ≤ b * (‖y₂‖ - ‖P y₂‖) := mul_nonneg hb.le (sub_nonneg.mpr hP2_le)
  have hP1_eq : ‖P y₁‖ = ‖y₁‖ := by linarith [(mul_eq_zero.mp (by linarith :
    a * (‖y₁‖ - ‖P y₁‖) = 0)).resolve_left ha.ne']
  have hP2_eq : ‖P y₂‖ = ‖y₂‖ := by linarith [(mul_eq_zero.mp (by linarith :
    b * (‖y₂‖ - ‖P y₂‖) = 0)).resolve_left hb.ne']
  have h1P1 : (1 - P) y₁ = 0 := norm_eq_zero.mp <| by
    linarith [show ‖y₁‖ = ‖P y₁‖ + ‖(1 - P) y₁‖ from hZ.norm_eq_lProjection_add_one_sub y₁]
  have h1P2 : (1 - P) y₂ = 0 := norm_eq_zero.mp <| by
    linarith [show ‖y₂‖ = ‖P y₂‖ + ‖(1 - P) y₂‖ from hZ.norm_eq_lProjection_add_one_sub y₂]
  refine hf.2 ⟨hy₁, ?_⟩ ⟨hy₂, ?_⟩ ⟨a, b, ha, hb, hab, hcomb⟩ <;> rw [← hZ.range_lProjection]
  · exact ⟨y₁, (sub_eq_zero.mp h1P1).symm⟩
  · exact ⟨y₂, (sub_eq_zero.mp h1P2).symm⟩

private theorem nontrivial_strongDual_of_ne_bot {Z : Submodule ℝ Y} (hbot : Z ≠ ⊥) :
    Nontrivial (StrongDual ℝ Z) := by
  have hsub : ∃ z : Y, z ∈ Z ∧ z ≠ 0 := by
    by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun z hz ↦ h z hz)
  obtain ⟨z, hz, hz0⟩ := hsub
  obtain ⟨g, hg, _⟩ :=
    exists_dual_vector ℝ (⟨z, hz⟩ : Z) (norm_ne_zero_iff.mpr (by simpa using hz0))
  exact ⟨⟨g, 0, fun h0 ↦ by simp [h0] at hg⟩⟩

private theorem nontrivial_orthogonalBilin_of_isClosed_of_ne_top {Z : Submodule ℝ Y}
    (hZc : IsClosed (Z : Set Y)) (htop : Z ≠ ⊤) :
    Nontrivial ↥(Z.orthogonalBilin (topDualPairing ℝ Y).flip) := by
  have hex : ∃ y : Y, y ∉ Z := by
    by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun y _ ↦ h y)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨f, hf, hfy⟩ := Z.exists_dual_forall_mem_eq_zero_eq_one hZc hy
  exact ⟨⟨⟨f, mem_orthogonalBilin.mpr hf⟩, 0, fun h0 ↦ by
    have h0' : f = 0 := congrArg Subtype.val h0; simp [h0'] at hfy⟩⟩

/-- **Harmand--Werner--Werner extreme-point characterization** of the closed dual unit ball for
a proper nonzero $M$-ideal `Z` (`Z ≠ ⊥`, `Z ≠ ⊤`):
`E_{B_{Y*}} = dualLift '' E_{B_{Z*}} ∪ E_{B_{Y*} ∩ Z⊥}`. -/
theorem IsMIdeal.extremePoints_dual_closedBall {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hbot : Z ≠ ⊥) (htop : Z ≠ ⊤) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ =
      (hZ.dualLift '' (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ) ∪
        ((Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
          (Z.orthogonalBilin (topDualPairing ℝ Y).flip :
            Set (StrongDual ℝ Y))).extremePoints ℝ) := by
  refine Set.Subset.antisymm hZ.extremePoints_dual_closedBall_subset ?_
  have : Nontrivial (StrongDual ℝ Z) := nontrivial_strongDual_of_ne_bot hbot
  have : Nontrivial ↥(Z.orthogonalBilin (topDualPairing ℝ Y).flip) :=
    nontrivial_orthogonalBilin_of_isClosed_of_ne_top (isMIdeal_iff.mp hZ).1 htop
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    have hgn : ‖g‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere hg
    exact hZ.dualLift_mem_extremePoints_of_norm_eq_one hg hgn
  · intro f hf
    rw [← image_subtype_extremePoints_closedBall] at hf
    rcases hf with ⟨⟨f₀, hf₀_mem⟩, hf₀, rfl⟩
    have hfn : ‖(f₀ : StrongDual ℝ Y)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere hf₀
    have hf' : f₀ ∈ (Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
        (Z.orthogonalBilin (topDualPairing ℝ Y).flip : Set (StrongDual ℝ Y))).extremePoints ℝ := by
      rw [← image_subtype_extremePoints_closedBall]
      exact ⟨⟨f₀, hf₀_mem⟩, hf₀, rfl⟩
    exact hZ.mem_extremePoints_of_mem_extremePoints_inter_orthogonalBilin_of_norm_eq_one hf' hfn

/-- Subtype form of the extreme-point decomposition of the dual unit ball for a proper nonzero
$M$-ideal `Z`: the second union piece is the `Subtype.val` image of the extreme points of the closed
unit ball of `Z⊥`. -/
theorem IsMIdeal.extremePoints_dual_closedBall_subtype {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hbot : Z ≠ ⊥) (htop : Z ≠ ⊤) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ =
      (hZ.dualLift '' (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ) ∪
        ((Subtype.val : ↥(Z.orthogonalBilin (topDualPairing ℝ Y).flip) → StrongDual ℝ Y) ''
          (Metric.closedBall (0 : ↥(Z.orthogonalBilin (topDualPairing ℝ Y).flip)) 1).extremePoints
            ℝ) := by
  rw [hZ.extremePoints_dual_closedBall hbot htop, image_subtype_extremePoints_closedBall]

/-- Quotient-duality form of the extreme-point decomposition of the dual unit ball for a proper
nonzero $M$-ideal `Z`: `E_{B_{Y*}} = dualLift '' E_{B_{Z*}} ∪ mkQL^* '' E_{B_{(Y ⧸ Z)*}}`. -/
theorem IsMIdeal.extremePoints_dual_closedBall_quotient {Z : Submodule ℝ Y} (hZ : Z.IsMIdeal)
    (hbot : Z ≠ ⊥) (htop : Z ≠ ⊤) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ =
      (hZ.dualLift '' (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ) ∪
        ((fun f : StrongDual ℝ (Y ⧸ Z) ↦ f.comp Z.mkQL) ''
          (Metric.closedBall (0 : StrongDual ℝ (Y ⧸ Z)) 1).extremePoints ℝ) := by
  rw [hZ.extremePoints_dual_closedBall_subtype hbot htop]
  congr 1
  let e := Z.quotientDualEquivAnnihilator
  have he : e '' Metric.closedBall (0 : StrongDual ℝ (Y ⧸ Z)) 1 =
      Metric.closedBall (0 : ↥(Z.orthogonalBilin (topDualPairing ℝ Y).flip)) 1 := by
    rw [e.image_closedBall, map_zero]
  rw [← he, ← image_extremePoints (f := e), Set.image_image]
  congr 1; funext f; exact Z.coe_quotientDualEquivAnnihilator f

/-- Unconditional sphere-filtered extreme-point characterization valid for every $M$-ideal `Z`
(including `Z = ⊥` and `Z = ⊤`) in a nontrivial normed space `Y`. -/
theorem IsMIdeal.extremePoints_dual_closedBall_inter_sphere [Nontrivial Y] {Z : Submodule ℝ Y}
    (hZ : Z.IsMIdeal) :
    (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ =
      (hZ.dualLift ''
        ((Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ ∩ Metric.sphere 0 1)) ∪
        (((Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
          (Z.orthogonalBilin (topDualPairing ℝ Y).flip :
            Set (StrongDual ℝ Y))).extremePoints ℝ) ∩ Metric.sphere 0 1) := by
  obtain ⟨y, hy0⟩ := exists_norm_ne_zero Y
  obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector ℝ y hy0
  have : Nontrivial (StrongDual ℝ Y) := ⟨⟨f₀, 0, fun h ↦ by simp [h] at hf₀⟩⟩
  ext y
  constructor
  · intro hy
    have hyn : y ∈ Metric.sphere (0 : StrongDual ℝ Y) 1 := extremePoints_closedBall_subset_sphere hy
    rcases hZ.extremePoints_dual_closedBall_subset hy with ⟨g, hg, rfl⟩ | hy_orth
    · left
      refine ⟨g, ⟨hg, ?_⟩, rfl⟩
      simpa [Metric.mem_sphere, dist_zero_right, hZ.norm_dualLift] using hyn
    · exact Or.inr ⟨hy_orth, hyn⟩
  · rintro (⟨g, ⟨hg, hgn⟩, rfl⟩ | ⟨hy_orth, hyn⟩)
    · exact hZ.dualLift_mem_extremePoints_of_norm_eq_one hg
        (by simpa [Metric.mem_sphere, dist_zero_right] using hgn)
    · exact hZ.mem_extremePoints_of_mem_extremePoints_inter_orthogonalBilin_of_norm_eq_one hy_orth
        (by simpa [Metric.mem_sphere, dist_zero_right] using hyn)

/-- The two branches in `Submodule.IsMIdeal.extremePoints_dual_closedBall` are disjoint whenever
`Z ≠ ⊥`. -/
theorem IsMIdeal.disjoint_dualLift_extremePoints_orthogonalBilin {Z : Submodule ℝ Y}
    (hZ : Z.IsMIdeal) (hbot : Z ≠ ⊥) :
    Disjoint (hZ.dualLift '' (Metric.closedBall (0 : StrongDual ℝ Z) 1).extremePoints ℝ)
      ((Metric.closedBall (0 : StrongDual ℝ Y) 1 ∩
        (Z.orthogonalBilin (topDualPairing ℝ Y).flip :
          Set (StrongDual ℝ Y))).extremePoints ℝ) := by
  have : Nontrivial (StrongDual ℝ Z) := nontrivial_strongDual_of_ne_bot hbot
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, rfl⟩ hf_orth
  have hgn : ‖g‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere hg
  have h0 : hZ.dualLift g = 0 :=
    (hZ.lProjection_eq_self hf_orth.1.2).symm.trans (hZ.lProjection_dualLift g)
  have : (0 : ℝ) = 1 := by rw [← hgn, ← hZ.norm_dualLift g, h0, norm_zero]
  norm_num at this

end ExtremePoints

section DoubleOrthogonal

variable {𝕜 Y : Type*}

section Basic

variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The double continuous annihilator `(Z⊥)⊥` of a submodule `Z : Submodule 𝕜 Y` inside the
bidual `StrongDual 𝕜 (StrongDual 𝕜 Y)`. -/
@[expose] def doubleOrthogonal (Z : Submodule 𝕜 Y) :
    Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 Y)) :=
  (Z.orthogonalBilin (topDualPairing 𝕜 Y).flip).orthogonalBilin
    (topDualPairing 𝕜 (StrongDual 𝕜 Y)).flip

/-- Definitional unfolding of `Submodule.doubleOrthogonal`. -/
theorem doubleOrthogonal_def (Z : Submodule 𝕜 Y) :
    Z.doubleOrthogonal =
      (Z.orthogonalBilin (topDualPairing 𝕜 Y).flip).orthogonalBilin
        (topDualPairing 𝕜 (StrongDual 𝕜 Y)).flip := rfl

/-- Characterization of membership in `Z.doubleOrthogonal`: a bidual functional `Φ` lies in
`Z.doubleOrthogonal` iff it vanishes on every functional in `StrongDual 𝕜 Y` vanishing on `Z`. -/
theorem mem_doubleOrthogonal_iff (Z : Submodule 𝕜 Y)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    Φ ∈ Z.doubleOrthogonal ↔ ∀ f : StrongDual 𝕜 Y, (∀ y ∈ Z, f y = 0) → Φ f = 0 := by
  simp [doubleOrthogonal_def]

/-- `Z.doubleOrthogonal` is norm closed in the bidual `StrongDual 𝕜 (StrongDual 𝕜 Y)`. -/
theorem isClosed_doubleOrthogonal (Z : Submodule 𝕜 Y) :
    IsClosed (Z.doubleOrthogonal : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) :=
  Submodule.isClosed_orthogonalBilin_topDualPairing_flip
    (Z.orthogonalBilin (topDualPairing 𝕜 Y).flip)

/-- The canonical image of every `y ∈ Z` in the bidual lies in `Z.doubleOrthogonal`. -/
theorem inclusionInDoubleDual_mem_doubleOrthogonal (Z : Submodule 𝕜 Y) {y : Y} (hy : y ∈ Z) :
    NormedSpace.inclusionInDoubleDual 𝕜 Y y ∈ Z.doubleOrthogonal :=
  (Z.mem_doubleOrthogonal_iff _).mpr fun _ hf ↦ hf y hy

end Basic

section BidualIsometry

variable [RCLike 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The canonical bidual evaluation of `y : Y` lies in `Z.doubleOrthogonal` iff `y` lies in the
norm closure of `Z`. -/
theorem inclusionInDoubleDual_mem_doubleOrthogonal_iff (Z : Submodule 𝕜 Y) (y : Y) :
    NormedSpace.inclusionInDoubleDual 𝕜 Y y ∈ Z.doubleOrthogonal ↔ y ∈ Z.topologicalClosure := by
  rw [Z.mem_doubleOrthogonal_iff, Z.mem_topologicalClosure_iff_forall_dual_eq_zero]
  rfl

/-- **Megginson bidual double-annihilator isometry**: for any submodule `Z : Submodule 𝕜 Y`,
the bidual `StrongDual 𝕜 (StrongDual 𝕜 Z)` is linearly isometrically isomorphic to
`Z.doubleOrthogonal` via precomposition with `Z.dualRestrictL`. -/
@[expose] noncomputable def doubleDualEquivDoubleOrthogonal (Z : Submodule 𝕜 Y) :
    StrongDual 𝕜 (StrongDual 𝕜 Z) ≃ₗᵢ[𝕜] ↥(Z.doubleOrthogonal) where
  toFun Φ := ⟨Φ.comp Z.dualRestrictL, (Z.mem_doubleOrthogonal_iff _).mpr fun f hf ↦ by
    have h0 : Z.dualRestrictL f = 0 := by ext z; exact hf z z.property
    simp [h0]⟩
  invFun Ψ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦
          (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) (Classical.choose (exists_extension_norm_eq Z g))
        map_add' := fun g₁ g₂ ↦ by
          let f₁ := Classical.choose (exists_extension_norm_eq Z g₁)
          let f₂ := Classical.choose (exists_extension_norm_eq Z g₂)
          let f₁₂ := Classical.choose (exists_extension_norm_eq Z (g₁ + g₂))
          have hdiff : ∀ y ∈ Z, (f₁₂ - (f₁ + f₂)) y = 0 := fun y hy ↦ by
            have h1 : f₁ y = g₁ ⟨y, hy⟩ :=
              (Classical.choose_spec (exists_extension_norm_eq Z g₁)).1 ⟨y, hy⟩
            have h2 : f₂ y = g₂ ⟨y, hy⟩ :=
              (Classical.choose_spec (exists_extension_norm_eq Z g₂)).1 ⟨y, hy⟩
            have h12 : f₁₂ y = (g₁ + g₂) ⟨y, hy⟩ :=
              (Classical.choose_spec (exists_extension_norm_eq Z (g₁ + g₂))).1 ⟨y, hy⟩
            change f₁₂ y - (f₁ y + f₂ y) = 0
            rw [h12, h1, h2]
            exact sub_self _
          have hzero := (Z.mem_doubleOrthogonal_iff _).mp Ψ.property (f₁₂ - (f₁ + f₂)) hdiff
          rw [map_sub, map_add, sub_eq_zero] at hzero
          exact hzero
        map_smul' := fun c g ↦ by
          let f := Classical.choose (exists_extension_norm_eq Z g)
          let fcg := Classical.choose (exists_extension_norm_eq Z (c • g))
          have hdiff : ∀ y ∈ Z, (fcg - c • f) y = 0 := fun y hy ↦ by
            have h1 : f y = g ⟨y, hy⟩ :=
              (Classical.choose_spec (exists_extension_norm_eq Z g)).1 ⟨y, hy⟩
            have h2 : fcg y = (c • g) ⟨y, hy⟩ :=
              (Classical.choose_spec (exists_extension_norm_eq Z (c • g))).1 ⟨y, hy⟩
            change fcg y - c • f y = 0
            rw [h2, h1]
            exact sub_self _
          have hzero := (Z.mem_doubleOrthogonal_iff _).mp Ψ.property (fcg - c • f) hdiff
          rw [map_sub, map_smul, sub_eq_zero] at hzero
          exact hzero }
      ‖(Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y))‖
      fun g ↦ by
        let f := Classical.choose (exists_extension_norm_eq Z g)
        calc ‖(Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) f‖
            ≤ ‖(Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y))‖ * ‖f‖ :=
              (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)).le_opNorm f
          _ = ‖(Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y))‖ * ‖g‖ := by
              rw [(Classical.choose_spec (exists_extension_norm_eq Z g)).2]
  left_inv Φ := by
    ext g
    let f := Classical.choose (exists_extension_norm_eq Z g)
    have hf : f.comp Z.subtypeL = g :=
      ContinuousLinearMap.ext (Classical.choose_spec (exists_extension_norm_eq Z g)).1
    change Φ (Z.dualRestrictL f) = Φ g
    rw [Z.dualRestrictL_def]; change Φ (f.comp Z.subtypeL) = Φ g; rw [hf]
  right_inv Ψ := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ by
    let f₀ := Classical.choose (exists_extension_norm_eq Z (Z.dualRestrictL f))
    have hdiff : ∀ y ∈ Z, (f₀ - f) y = 0 := fun y hy ↦ by
      have h0 : f₀ y = Z.dualRestrictL f ⟨y, hy⟩ :=
        (Classical.choose_spec (exists_extension_norm_eq Z (Z.dualRestrictL f))).1 ⟨y, hy⟩
      change f₀ y - f y = 0
      rw [h0]
      exact sub_self _
    have hzero := (Z.mem_doubleOrthogonal_iff _).mp Ψ.property (f₀ - f) hdiff
    rw [map_sub, sub_eq_zero] at hzero; exact hzero
  map_add' _ _ := Subtype.ext (by ext f; simp)
  map_smul' _ _ := Subtype.ext (by ext f; simp)
  norm_map' Φ := le_antisymm
    ((Φ.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg Φ) Z.opNorm_dualRestrictL_le))
    (Φ.opNorm_le_bound (norm_nonneg _) fun g ↦ by
      obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq Z g
      have hres : Z.dualRestrictL f = g := ContinuousLinearMap.ext hf
      calc ‖Φ g‖ = ‖(Φ.comp Z.dualRestrictL) f‖ := by simp [hres]
        _ ≤ ‖Φ.comp Z.dualRestrictL‖ * ‖f‖ := (Φ.comp Z.dualRestrictL).le_opNorm f
        _ = ‖Φ.comp Z.dualRestrictL‖ * ‖g‖ := by rw [hfn])

/-- Evaluation formula for `Submodule.doubleDualEquivDoubleOrthogonal` at `f : StrongDual 𝕜 Y`. -/
@[simp, grind =] theorem coe_doubleDualEquivDoubleOrthogonal_apply (Z : Submodule 𝕜 Y)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 Z)) (f : StrongDual 𝕜 Y) :
    (Z.doubleDualEquivDoubleOrthogonal Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)) f =
      Φ (f.comp Z.subtypeL) := rfl

/-- Underlying functional of `Z.doubleDualEquivDoubleOrthogonal Φ` as `Φ.comp Z.dualRestrictL`. -/
theorem doubleDualEquivDoubleOrthogonal_apply_coe (Z : Submodule 𝕜 Y)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 Z)) :
    (Z.doubleDualEquivDoubleOrthogonal Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)) =
      Φ.comp Z.dualRestrictL := rfl

/-- Inverse evaluation formula: `Z.doubleDualEquivDoubleOrthogonal.symm Ψ` evaluated on the
restriction `f.comp Z.subtypeL` recovers `(Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) f`. -/
@[simp] theorem doubleDualEquivDoubleOrthogonal_symm_comp_subtypeL (Z : Submodule 𝕜 Y)
    (Ψ : ↥(Z.doubleOrthogonal)) (f : StrongDual 𝕜 Y) :
    Z.doubleDualEquivDoubleOrthogonal.symm Ψ (f.comp Z.subtypeL) =
      (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) f := by
  simpa using (Z.coe_doubleDualEquivDoubleOrthogonal_apply
    (Z.doubleDualEquivDoubleOrthogonal.symm Ψ) f).symm

/-- Inverse evaluation formula for any extension `f` of `g : StrongDual 𝕜 Z`. -/
theorem doubleDualEquivDoubleOrthogonal_symm_apply_of_dualRestrictL_eq (Z : Submodule 𝕜 Y)
    (Ψ : ↥(Z.doubleOrthogonal)) {g : StrongDual 𝕜 Z} {f : StrongDual 𝕜 Y}
    (hf : Z.dualRestrictL f = g) :
    Z.doubleDualEquivDoubleOrthogonal.symm Ψ g = (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) f := by
  rw [← hf]; exact Z.doubleDualEquivDoubleOrthogonal_symm_comp_subtypeL Ψ f

/-- Compatibility of `Z.doubleDualEquivDoubleOrthogonal` with the canonical bidual inclusions. -/
@[simp] theorem doubleDualEquivDoubleOrthogonal_inclusionInDoubleDual (Z : Submodule 𝕜 Y)
    (z : Z) :
    (Z.doubleDualEquivDoubleOrthogonal (NormedSpace.inclusionInDoubleDual 𝕜 Z z) :
        StrongDual 𝕜 (StrongDual 𝕜 Y)) =
      NormedSpace.inclusionInDoubleDual 𝕜 Y z := by
  ext f; rfl

end BidualIsometry

end DoubleOrthogonal

end Submodule

namespace ContinuousLinearMap

/-- Taking the bidual transpose `precomp 𝕜 (precomp 𝕜 T)` preserves the operator norm:
`‖precomp 𝕜 (precomp 𝕜 T)‖ = ‖T‖`. -/
theorem norm_bidualMap {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    ‖(precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
        StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))‖ = ‖T‖ := by
  rw [norm_precomp, norm_precomp]

/-- Factoring `Z.subtypeL.comp A` yields a bidual map whose range is contained in
`Z.doubleOrthogonal`. -/
theorem bidual_range_le_doubleOrthogonal {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (Z : Submodule 𝕜 Y) (A : X →L[𝕜] Z) :
    LinearMap.range (precomp 𝕜 (precomp 𝕜 (Z.subtypeL.comp A) :
        StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :
        StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).toLinearMap ≤
      Z.doubleOrthogonal := by
  rintro _ ⟨Φ, rfl⟩
  refine (Z.mem_doubleOrthogonal_iff _).mpr fun f hf ↦ ?_
  have h0 : (precomp 𝕜 (Z.subtypeL.comp A) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) f = 0 := by
    ext x; exact hf (A x) (A x).property
  change Φ ((precomp 𝕜 (Z.subtypeL.comp A) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) f) = 0
  rw [h0, map_zero]

/-- Factoring the bidual map of `Z.subtypeL.comp A` through `Z.doubleDualEquivDoubleOrthogonal`. -/
theorem precomp_precomp_comp_subtypeL_eq_doubleDualEquivDoubleOrthogonal {𝕜 X Y : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (Z : Submodule 𝕜 Y) (A : X →L[𝕜] Z) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    precomp 𝕜 (precomp 𝕜 (Z.subtypeL.comp A) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) Φ =
      (Z.doubleDualEquivDoubleOrthogonal
        (precomp 𝕜 (precomp 𝕜 A : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 X) Φ) :
          StrongDual 𝕜 (StrongDual 𝕜 Y)) := by
  ext f; rfl

end ContinuousLinearMap

namespace Submodule

section BidualMProjection

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For an $M$-ideal `Z`, the dual adjoint `ContinuousLinearMap.precomp 𝕜 hZ.lProjection` is an
$M$-projection on the bidual `StrongDual 𝕜 (StrongDual 𝕜 Y)`. -/
theorem IsMIdeal.isMProjection_precomp_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    IsMprojection (StrongDual 𝕜 (StrongDual 𝕜 Y))
      (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) :=
  hZ.isLProjection_lProjection.precomp

/-- Complementary $M$-projection `1 - ContinuousLinearMap.precomp 𝕜 hZ.lProjection` on the
bidual `StrongDual 𝕜 (StrongDual 𝕜 Y)`. -/
theorem IsMIdeal.isMProjection_one_sub_precomp_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    IsMprojection (StrongDual 𝕜 (StrongDual 𝕜 Y))
      (1 - (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :=
  hZ.isMProjection_precomp_lProjection.one_sub

/-- The range of `1 - ContinuousLinearMap.precomp 𝕜 hZ.lProjection` on the bidual equals
`Z.doubleOrthogonal`. -/
theorem IsMIdeal.range_one_sub_precomp_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    LinearMap.range (1 - (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))).toLinearMap =
      Z.doubleOrthogonal := by
  let Q : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 hZ.lProjection
  have hid : IsIdempotentElem Q := hZ.isMProjection_precomp_lProjection.proj
  have h1 := LinearMap.IsIdempotentElem.range_eq_ker
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hid.one_sub)
  have h2 : LinearMap.id - (1 - Q).toLinearMap = Q.toLinearMap := by ext u f; simp
  change LinearMap.range (1 - Q).toLinearMap = Z.doubleOrthogonal
  rw [h1, h2]
  change Q.ker = Z.doubleOrthogonal
  rw [ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range hZ.lProjection]
  change (LinearMap.range hZ.lProjection.toLinearMap).orthogonalBilin _ = Z.doubleOrthogonal
  rw [hZ.range_lProjection, doubleOrthogonal_def]

/-- For an $M$-ideal `Z`, `Z.doubleOrthogonal` is an $M$-summand of
`StrongDual 𝕜 (StrongDual 𝕜 Y)`. -/
theorem IsMIdeal.isMSummand_doubleOrthogonal {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) :
    Z.doubleOrthogonal.IsMSummand :=
  Submodule.isMSummand_iff.mpr
    ⟨1 - ContinuousLinearMap.precomp 𝕜 hZ.lProjection,
      hZ.isMProjection_one_sub_precomp_lProjection, hZ.range_one_sub_precomp_lProjection⟩

/-- The $\ell^\infty$ bidual norm decomposition induced by an $M$-ideal `Z`:
`‖u‖ = max ‖precomp 𝕜 hZ.lProjection u‖ ‖(1 - precomp 𝕜 hZ.lProjection) u‖`. -/
theorem IsMIdeal.norm_eq_max_precomp_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (u : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    ‖u‖ = max ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) u‖
      ‖(1 - (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) u‖ :=
  hZ.isMProjection_precomp_lProjection.Mnorm u

/-- Identifying the `(1 - precomp 𝕜 hZ.lProjection)`-component of `u` inside `Z.doubleOrthogonal`
with `u.comp hZ.dualLift.toContinuousLinearMap` via `Z.doubleDualEquivDoubleOrthogonal`. -/
theorem IsMIdeal.one_sub_precomp_lProjection_apply_eq_doubleDualEquivDoubleOrthogonal
    {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal) (u : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    (1 - (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) u =
      (Z.doubleDualEquivDoubleOrthogonal (u.comp hZ.dualLift.toContinuousLinearMap) :
        StrongDual 𝕜 (StrongDual 𝕜 Y)) := by
  ext f
  change u f - u (hZ.lProjection f) = u (hZ.dualLift (f.comp Z.subtypeL))
  rw [← map_sub]
  change u ((1 - hZ.lProjection) f) = u (hZ.dualLift (Z.dualRestrictL f))
  rw [hZ.dualLift_dualRestrictL]

/-- Norm identity for the `Z⊥⊥`-component in the bidual:
`‖(1 - precomp 𝕜 hZ.lProjection) u‖ = ‖u.comp hZ.dualLift.toContinuousLinearMap‖`. -/
theorem IsMIdeal.norm_one_sub_precomp_lProjection {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (u : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    ‖(1 - (ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) u‖ =
      ‖u.comp hZ.dualLift.toContinuousLinearMap‖ := by
  rw [hZ.one_sub_precomp_lProjection_apply_eq_doubleDualEquivDoubleOrthogonal]
  exact Z.doubleDualEquivDoubleOrthogonal.norm_map _

/-- Exact quotient-distance identity in the bidual for an $M$-ideal `Z`: for every `y : Y`,
`‖precomp 𝕜 hZ.lProjection (NormedSpace.inclusionInDoubleDual 𝕜 Y y)‖ = Metric.infDist y Z`. -/
theorem IsMIdeal.norm_precomp_lProjection_inclusionInDoubleDual {Z : Submodule 𝕜 Y}
    (hZ : Z.IsMIdeal) (y : Y) :
    ‖(ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
        (NormedSpace.inclusionInDoubleDual 𝕜 Y y)‖ =
      Metric.infDist y (Z : Set Y) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ Metric.infDist_nonneg fun f ↦ ?_
    by_cases hf : ‖f‖ = 0
    · have hPf : ‖hZ.lProjection f‖ = 0 :=
        le_antisymm ((hZ.norm_lProjection_le f).trans_eq hf) (norm_nonneg _)
      have h0 : hZ.lProjection f = 0 := by
        ext z; exact norm_eq_zero.mp (le_antisymm
          (((hZ.lProjection f).le_opNorm z).trans (by rw [hPf, zero_mul])) (norm_nonneg _))
      change ‖(hZ.lProjection f) y‖ ≤ _; rw [h0, zero_apply, norm_zero, hf, mul_zero]
    · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      refine (div_le_iff₀ hfpos).mp ((Metric.le_infDist Z.nonempty).mpr fun z hz ↦ ?_)
      have hval : (hZ.lProjection f) y = (hZ.lProjection f) (y - z) := by
        rw [map_sub, hZ.lProjection_apply_mem f hz, sub_zero]
      have hle : ‖(hZ.lProjection f) y‖ ≤ ‖f‖ * dist y z :=
        hval ▸ ((hZ.lProjection f).le_opNorm (y - z)).trans (by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hZ.norm_lProjection_le f)
            (norm_nonneg _))
      exact (div_le_iff₀ hfpos).mpr (by simpa [mul_comm] using hle)
  · obtain ⟨f, hfZ, hf1, hfy⟩ := Z.exists_dual_eq_infDist y
    have hPf : hZ.lProjection f = f := hZ.lProjection_eq_self (mem_orthogonalBilin.mpr hfZ)
    have heval : ((ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
        StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
        (NormedSpace.inclusionInDoubleDual 𝕜 Y y)) f = (Metric.infDist y (Z : Set Y) : 𝕜) := by
      change (hZ.lProjection f) y = _; rw [hPf, hfy]
    calc Metric.infDist y (Z : Set Y)
        = ‖(Metric.infDist y (Z : Set Y) : 𝕜)‖ := by
          simp [abs_of_nonneg Metric.infDist_nonneg]
      _ = ‖((ContinuousLinearMap.precomp 𝕜 hZ.lProjection :
          StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
          (NormedSpace.inclusionInDoubleDual 𝕜 Y y)) f‖ := by rw [heval]
      _ ≤ _ := (ContinuousLinearMap.le_opNorm _ f).trans
          (mul_le_of_le_one_right (norm_nonneg _) hf1)

/-- For any `y : Y` and $M$-ideal `Z`, the norm splits as
`‖y‖ = max (Metric.infDist y Z) ‖(inclusionInDoubleDual 𝕜 Y y).comp hZ.dualLift‖`. -/
theorem IsMIdeal.norm_eq_max_infDist_one_sub_precomp {Z : Submodule 𝕜 Y} (hZ : Z.IsMIdeal)
    (y : Y) :
    ‖y‖ = max (Metric.infDist y (Z : Set Y))
      ‖(NormedSpace.inclusionInDoubleDual 𝕜 Y y).comp hZ.dualLift.toContinuousLinearMap‖ := by
  have hnorm := hZ.norm_eq_max_precomp_lProjection (NormedSpace.inclusionInDoubleDual 𝕜 Y y)
  have hincl : ‖NormedSpace.inclusionInDoubleDual 𝕜 Y y‖ = ‖y‖ :=
    (NormedSpace.inclusionInDoubleDualLi (E := Y) 𝕜).norm_map y
  rw [hincl, hZ.norm_precomp_lProjection_inclusionInDoubleDual y,
    hZ.norm_one_sub_precomp_lProjection] at hnorm
  exact hnorm

end BidualMProjection

end Submodule

namespace NormedSpace

section Witnesses

/-- First-coordinate functional `(a, b) ↦ a` on `WithLp ∞ (ℝ × ℝ)`. -/
@[expose] noncomputable def withLpInfFst : WithLp ∞ (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (WithLp.prodEquivₗᵢ (𝕜 := ℝ) (α := ℝ) (β := ℝ)).toContinuousLinearMap

/-- Second-coordinate functional `(a, b) ↦ b` on `WithLp ∞ (ℝ × ℝ)`. -/
@[expose] noncomputable def withLpInfSnd : WithLp ∞ (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (WithLp.prodEquivₗᵢ (𝕜 := ℝ) (α := ℝ) (β := ℝ)).toContinuousLinearMap

/-- Second-coordinate projection `(a, b) ↦ (0, b)` on `WithLp ∞ (ℝ × ℝ)`. -/
@[expose] noncomputable def withLpInfSndProj : WithLp ∞ (ℝ × ℝ) →L[ℝ] WithLp ∞ (ℝ × ℝ) :=
  (WithLp.prodEquivₗᵢ (𝕜 := ℝ) (α := ℝ) (β := ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp withLpInfSnd)

/-- The closed second-axis submodule `LinearMap.ker withLpInfFst` inside `WithLp ∞ (ℝ × ℝ)`. -/
@[expose] noncomputable def withLpInfSndSubmodule : Submodule ℝ (WithLp ∞ (ℝ × ℝ)) :=
  LinearMap.ker withLpInfFst.toLinearMap

@[simp] theorem withLpInfFst_apply (x : WithLp ∞ (ℝ × ℝ)) : withLpInfFst x = x.fst := rfl

@[simp] theorem withLpInfSnd_apply (x : WithLp ∞ (ℝ × ℝ)) : withLpInfSnd x = x.snd := rfl

@[simp] theorem withLpInfSndProj_apply (x : WithLp ∞ (ℝ × ℝ)) :
    withLpInfSndProj x = WithLp.toLp ∞ (0, x.snd) := rfl

theorem mem_withLpInfSndSubmodule_iff (x : WithLp ∞ (ℝ × ℝ)) :
    x ∈ withLpInfSndSubmodule ↔ x.fst = 0 := Iff.rfl

/-- `withLpInfSndProj` is an $M$-projection on `WithLp ∞ (ℝ × ℝ)` with range
`withLpInfSndSubmodule`. -/
theorem isMProjection_withLpInfSndProj :
    IsMprojection (WithLp ∞ (ℝ × ℝ)) withLpInfSndProj := by
  refine ⟨by ext x; simp, fun x ↦ ?_⟩
  change ‖x‖ = max ‖withLpInfSndProj x‖ ‖x - withLpInfSndProj x‖
  have h2 : x - withLpInfSndProj x = WithLp.toLp ∞ (x.fst, 0) :=
    WithLp.ofLp_injective ∞ (Prod.ext (by simp) (by simp))
  rw [h2, withLpInfSndProj_apply, WithLp.prod_norm_eq_sup,
    WithLp.norm_toLp_snd, WithLp.norm_toLp_fst]
  exact max_comm _ _

theorem range_withLpInfSndProj :
    LinearMap.range withLpInfSndProj.toLinearMap = withLpInfSndSubmodule := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mem_withLpInfSndSubmodule_iff]
  constructor
  · rintro ⟨u, rfl⟩; simp
  · intro hx
    exact ⟨x, WithLp.ofLp_injective ∞ (Prod.ext (by simpa using hx.symm) (by simp))⟩

/-- Positive non-vacuity witness: `withLpInfSndSubmodule` is a proper nonzero $M$-ideal in
`WithLp ∞ (ℝ × ℝ)`. -/
theorem withLpInfSndSubmodule_isMIdeal :
    withLpInfSndSubmodule.IsMIdeal ∧
      withLpInfSndSubmodule ≠ ⊥ ∧ withLpInfSndSubmodule ≠ ⊤ := by
  have hM : withLpInfSndSubmodule.IsMSummand :=
    Submodule.isMSummand_iff.mpr
      ⟨withLpInfSndProj, isMProjection_withLpInfSndProj, range_withLpInfSndProj⟩
  refine ⟨hM.isMIdeal, ?_, ?_⟩
  · intro hbot
    have hmem : WithLp.toLp ∞ ((0 : ℝ), (1 : ℝ)) ∈ withLpInfSndSubmodule := by
      simp [mem_withLpInfSndSubmodule_iff]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg WithLp.snd hmem
  · intro htop
    have hmem : WithLp.toLp ∞ ((1 : ℝ), (0 : ℝ)) ∈ withLpInfSndSubmodule := by rw [htop]; trivial
    rw [mem_withLpInfSndSubmodule_iff] at hmem
    simp at hmem

private lemma withLpInf_decomp (x : WithLp ∞ (ℝ × ℝ)) :
    x = x.fst • WithLp.toLp ∞ (1, 0) + x.snd • WithLp.toLp ∞ (0, 1) :=
  WithLp.ofLp_injective ∞ (Prod.ext (by simp) (by simp))

private lemma norm_dual_withLpInf (f : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) :
    ‖f‖ = |f (WithLp.toLp ∞ (1, 0))| + |f (WithLp.toLp ∞ (0, 1))| := by
  set a : ℝ := f (WithLp.toLp ∞ (1, 0))
  set b : ℝ := f (WithLp.toLp ∞ (0, 1))
  have hf_eval (x : WithLp ∞ (ℝ × ℝ)) : f x = x.fst * a + x.snd * b := by
    conv_lhs => rw [withLpInf_decomp x]
    simp [a, b, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine f.opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [hf_eval x, WithLp.prod_norm_eq_sup, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |x.fst * a + x.snd * b| ≤ |x.fst| * |a| + |x.snd| * |b| := by
          simpa [abs_mul] using abs_add_le (x.fst * a) (x.snd * b)
      _ ≤ (|x.fst| ⊔ |x.snd|) * |a| + (|x.fst| ⊔ |x.snd|) * |b| :=
        add_le_add (mul_le_mul_of_nonneg_right le_sup_left (abs_nonneg _))
          (mul_le_mul_of_nonneg_right le_sup_right (abs_nonneg _))
      _ = (|a| + |b|) * (|x.fst| ⊔ |x.snd|) := by ring
  · let sa : ℝ := if 0 ≤ a then 1 else -1
    let sb : ℝ := if 0 ≤ b then 1 else -1
    have hsa : sa * a = |a| := by
      by_cases h : 0 ≤ a
      · simp [sa, h, abs_of_nonneg]
      · simp [sa, h, abs_of_neg (lt_of_not_ge h)]
    have hsb : sb * b = |b| := by
      by_cases h : 0 ≤ b
      · simp [sb, h, abs_of_nonneg]
      · simp [sb, h, abs_of_neg (lt_of_not_ge h)]
    let u : WithLp ∞ (ℝ × ℝ) := WithLp.toLp ∞ (sa, sb)
    have hunorm : ‖u‖ = 1 := by
      rw [WithLp.prod_norm_eq_sup]
      by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [u, sa, sb, ha, hb]
    calc |a| + |b| = ‖sa * a + sb * b‖ := by rw [hsa, hsb, Real.norm_of_nonneg (by positivity)]
      _ = ‖f u‖ := by rw [hf_eval u]; rfl
      _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
      _ = ‖f‖ := by rw [hunorm, mul_one]

/-- On `WithLp ∞ (ℝ × ℝ)`, the $M$-ideal `withLpInfSndSubmodule` explicitly verifies the
dual extreme-point decomposition, matching the four diamond vertices
`{withLpInfFst, -withLpInfFst, withLpInfSnd, -withLpInfSnd}`. -/
theorem withLpInfSndSubmodule_extremePoints_dual_closedBall :
    let hZ := withLpInfSndSubmodule_isMIdeal.1
    (Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1).extremePoints ℝ =
      (hZ.dualLift ''
        (Metric.closedBall (0 : StrongDual ℝ withLpInfSndSubmodule) 1).extremePoints ℝ) ∪
        ((Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1 ∩
          (withLpInfSndSubmodule.orthogonalBilin (topDualPairing ℝ _).flip :
            Set (StrongDual ℝ (WithLp ∞ (ℝ × ℝ))))).extremePoints ℝ) ∧
    (Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1).extremePoints ℝ =
      {withLpInfFst, -withLpInfFst, withLpInfSnd, -withLpInfSnd} := by
  have hZ := withLpInfSndSubmodule_isMIdeal.1
  have hpart := hZ.extremePoints_dual_closedBall
    withLpInfSndSubmodule_isMIdeal.2.1 withLpInfSndSubmodule_isMIdeal.2.2
  refine ⟨hpart, ?_⟩
  have hPeq : hZ.lProjection = ContinuousLinearMap.precomp ℝ (1 - withLpInfSndProj) := by
    refine (hZ.lProjection_unique isMProjection_withLpInfSndProj.one_sub.precomp ?_).symm
    have hker := ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range (𝕜 := ℝ) withLpInfSndProj
    rw [range_withLpInfSndProj] at hker
    rw [← hker, LinearMap.IsIdempotentElem.range_eq_ker_one_sub
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        isMProjection_withLpInfSndProj.one_sub.precomp.proj)]
    congr 1; ext f x; simp
  have hnorm_fst : ‖withLpInfFst‖ = 1 := by rw [norm_dual_withLpInf]; simp
  have hnorm_snd : ‖withLpInfSnd‖ = 1 := by rw [norm_dual_withLpInf]; simp
  have hbasis (f g : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)))
      (h10 : f (WithLp.toLp ∞ (1, 0)) = g (WithLp.toLp ∞ (1, 0)))
      (h01 : f (WithLp.toLp ∞ (0, 1)) = g (WithLp.toLp ∞ (0, 1))) : f = g := by
    ext x; conv_lhs => rw [withLpInf_decomp x]
    conv_rhs => rw [withLpInf_decomp x]
    simp [h10, h01]
  have hextr_pair : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      s • withLpInfFst ∈
        (Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1).extremePoints ℝ ∧
      s • withLpInfSnd ∈
        (Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1).extremePoints ℝ := by
    intro s hs
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hbd1 (f : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)))
        (hf : f ∈ Metric.closedBall (0 : StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) 1) :
        |f (WithLp.toLp ∞ (1, 0))| ≤ 1 ∧ |f (WithLp.toLp ∞ (0, 1))| ≤ 1 := by
      have h := norm_dual_withLpInf f
      have hle : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      exact ⟨by linarith [abs_nonneg (f (WithLp.toLp ∞ (0, 1)))],
             by linarith [abs_nonneg (f (WithLp.toLp ∞ (1, 0)))]⟩
    constructor
    · refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hsabs, hnorm_fst],
        fun f₁ hf₁ f₂ hf₂ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ?_⟩
      have heval : α * f₁ (WithLp.toLp ∞ (1, 0)) + β * f₂ (WithLp.toLp ∞ (1, 0)) = s := by
        simpa using congrArg (fun g : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)) ↦ g (WithLp.toLp ∞ (1, 0)))
          hcomb
      have h10 : f₁ (WithLp.toLp ∞ (1, 0)) = s := by
        rcases hs with rfl | rfl <;>
          nlinarith [abs_le.mp (hbd1 f₁ hf₁).1, abs_le.mp (hbd1 f₂ hf₂).1]
      have h01 : f₁ (WithLp.toLp ∞ (0, 1)) = 0 := by
        have h := norm_dual_withLpInf f₁
        have hle : ‖f₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf₁
        rw [h10, hsabs] at h
        exact abs_eq_zero.mp (by linarith [abs_nonneg (f₁ (WithLp.toLp ∞ (0, 1)))])
      exact hbasis f₁ (s • withLpInfFst) (by simpa using h10) (by simpa using h01)
    · refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hsabs, hnorm_snd],
        fun f₁ hf₁ f₂ hf₂ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ?_⟩
      have heval : α * f₁ (WithLp.toLp ∞ (0, 1)) + β * f₂ (WithLp.toLp ∞ (0, 1)) = s := by
        simpa using congrArg (fun g : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)) ↦ g (WithLp.toLp ∞ (0, 1)))
          hcomb
      have h01 : f₁ (WithLp.toLp ∞ (0, 1)) = s := by
        rcases hs with rfl | rfl <;>
          nlinarith [abs_le.mp (hbd1 f₁ hf₁).2, abs_le.mp (hbd1 f₂ hf₂).2]
      have h10 : f₁ (WithLp.toLp ∞ (1, 0)) = 0 := by
        have h := norm_dual_withLpInf f₁
        have hle : ‖f₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf₁
        rw [h01, hsabs] at h
        exact abs_eq_zero.mp (by linarith [abs_nonneg (f₁ (WithLp.toLp ∞ (1, 0)))])
      exact hbasis f₁ (s • withLpInfSnd) (by simpa using h10) (by simpa using h01)
  ext f
  constructor
  · intro hf
    have hf_sphere : ‖f‖ = 1 := by
      have : Nontrivial (StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) :=
        ⟨⟨withLpInfFst, 0, fun h ↦ by simp [h] at hnorm_fst⟩⟩
      simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere hf
    have hP_or : hZ.lProjection f = 0 ∨ (1 - hZ.lProjection) f = 0 := by
      rcases hpart ▸ hf with ⟨g, _, rfl⟩ | hf_orth
      · exact Or.inl (hZ.lProjection_dualLift g)
      · right; change f - hZ.lProjection f = 0; rw [hZ.lProjection_eq_self hf_orth.1.2, sub_self]
    have h1p10 : (1 - withLpInfSndProj) (WithLp.toLp ∞ ((1 : ℝ), (0 : ℝ))) =
        WithLp.toLp ∞ (1, 0) := WithLp.ofLp_injective ∞ (Prod.ext (by simp) (by simp))
    have h1p01 : (1 - withLpInfSndProj) (WithLp.toLp ∞ ((0 : ℝ), (1 : ℝ))) = 0 :=
      WithLp.ofLp_injective ∞ (Prod.ext (by simp) (by simp))
    rcases hP_or with h0 | h0
    · have ha0 : f (WithLp.toLp ∞ (1, 0)) = 0 := by
        have h := congrArg (fun g : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)) ↦ g (WithLp.toLp ∞ (1, 0))) h0
        rwa [hPeq, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, h1p10] at h
      have hbn : |f (WithLp.toLp ∞ (0, 1))| = 1 := by
        have h := norm_dual_withLpInf f; rw [hf_sphere, ha0, abs_zero, zero_add] at h; exact h.symm
      rcases abs_eq zero_le_one |>.mp hbn with hb | hb
      · right; right; left
        ext x; conv_lhs => rw [withLpInf_decomp x]; simp [ha0, hb]
        exact (withLpInfSnd_apply x).symm
      · right; right; right
        ext x; conv_lhs => rw [withLpInf_decomp x]; simp [ha0, hb]
        exact (congrArg Neg.neg (withLpInfSnd_apply x)).symm
    · have hb0 : f (WithLp.toLp ∞ (0, 1)) = 0 := by
        have h := congrArg (fun g : StrongDual ℝ (WithLp ∞ (ℝ × ℝ)) ↦ g (WithLp.toLp ∞ (0, 1))) h0
        change f (WithLp.toLp ∞ (0, 1)) - hZ.lProjection f (WithLp.toLp ∞ (0, 1)) = 0 at h
        rwa [hPeq, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, h1p01,
          map_zero, sub_zero] at h
      have han : |f (WithLp.toLp ∞ (1, 0))| = 1 := by
        have h := norm_dual_withLpInf f; rw [hf_sphere, hb0, abs_zero, add_zero] at h; exact h.symm
      rcases abs_eq zero_le_one |>.mp han with ha | ha
      · left; ext x; conv_lhs => rw [withLpInf_decomp x]; simp [ha, hb0]
        exact (withLpInfFst_apply x).symm
      · right; left; ext x; conv_lhs => rw [withLpInf_decomp x]; simp [ha, hb0]
        exact (congrArg Neg.neg (withLpInfFst_apply x)).symm
  · rintro (rfl | rfl | rfl | rfl)
    · simpa using (hextr_pair 1 (Or.inl rfl)).1
    · simpa using (hextr_pair (-1) (Or.inr rfl)).1
    · simpa using (hextr_pair 1 (Or.inl rfl)).2
    · simpa using (hextr_pair (-1) (Or.inr rfl)).2

/-- On `WithLp ∞ (ℝ × ℝ)`, the bidual double-annihilator isometry and adjoint $M$-projection
compute the exact distance `Metric.infDist y withLpInfSndSubmodule = |y.fst|`. -/
theorem withLpInfSndSubmodule_bidual_infDist (y : WithLp ∞ (ℝ × ℝ)) :
    let hZ := withLpInfSndSubmodule_isMIdeal.1
    Metric.infDist y (withLpInfSndSubmodule : Set (WithLp ∞ (ℝ × ℝ))) = |y.fst| ∧
    ‖(ContinuousLinearMap.precomp ℝ hZ.lProjection :
        StrongDual ℝ (StrongDual ℝ (WithLp ∞ (ℝ × ℝ))) →L[ℝ]
        StrongDual ℝ (StrongDual ℝ (WithLp ∞ (ℝ × ℝ))))
        (NormedSpace.inclusionInDoubleDual ℝ (WithLp ∞ (ℝ × ℝ)) y)‖ = |y.fst| ∧
    (withLpInfSndSubmodule.doubleDualEquivDoubleOrthogonal
        (NormedSpace.inclusionInDoubleDual ℝ withLpInfSndSubmodule
          ⟨withLpInfSndProj y, by simp [mem_withLpInfSndSubmodule_iff]⟩) :
        StrongDual ℝ (StrongDual ℝ (WithLp ∞ (ℝ × ℝ)))) =
      NormedSpace.inclusionInDoubleDual ℝ (WithLp ∞ (ℝ × ℝ)) (withLpInfSndProj y) := by
  have hZ := withLpInfSndSubmodule_isMIdeal.1
  have hinf : Metric.infDist y (withLpInfSndSubmodule : Set (WithLp ∞ (ℝ × ℝ))) = |y.fst| := by
    refine le_antisymm ?_ ?_
    · calc Metric.infDist y (withLpInfSndSubmodule : Set (WithLp ∞ (ℝ × ℝ)))
          ≤ dist y (withLpInfSndProj y) :=
            Metric.infDist_le_dist_of_mem (by simp [mem_withLpInfSndSubmodule_iff])
        _ = ‖y - withLpInfSndProj y‖ := dist_eq_norm _ _
        _ = |y.fst| := by
          have hsub : y - withLpInfSndProj y = WithLp.toLp ∞ (y.fst, 0) :=
            WithLp.ofLp_injective ∞ (Prod.ext (by simp) (by simp))
          rw [hsub, WithLp.norm_toLp_fst, Real.norm_eq_abs]
    · refine (Metric.le_infDist withLpInfSndSubmodule.nonempty).mpr fun z hz ↦ ?_
      rw [SetLike.mem_coe, mem_withLpInfSndSubmodule_iff] at hz
      rw [dist_eq_norm, WithLp.prod_norm_eq_sup, WithLp.sub_fst, hz, sub_zero, Real.norm_eq_abs]
      exact le_sup_left
  exact ⟨hinf, by rw [hZ.norm_precomp_lProjection_inclusionInDoubleDual y, hinf], by simp⟩

/-- Negative witness on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (`ℓ¹₂(ℝ)`): the first-coordinate subspace is
closed, proper, and nonzero, yet it is **not** an $M$-ideal, and its dual annihilator ball has
extreme points that are **not** extreme points of the ambient dual unit ball. -/
theorem piLpOneCoord_not_isMIdeal_and_extremePoints_fail :
    let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let Z : Submodule ℝ E := LinearMap.range piLpOneCoordProj.toLinearMap
    Z ≠ ⊥ ∧ Z ≠ ⊤ ∧ IsClosed (Z : Set E) ∧ ¬ Z.IsMIdeal ∧
      ∃ f ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1 ∩
        (Z.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E))).extremePoints ℝ,
        f ∉ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ := by
  let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  let Z : Submodule ℝ E := LinearMap.range piLpOneCoordProj.toLinearMap
  let e₀ : E := PiLp.single 1 0 1
  let e₁ : E := PiLp.single 1 1 1
  let φ₀ : StrongDual ℝ E := PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) 0
  let φ₁ : StrongDual ℝ E := PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) 1
  have hφ0_apply (x : E) : φ₀ x = x 0 := rfl
  have hφ1_apply (x : E) : φ₁ x = x 1 := rfl
  have he00 : e₀ 0 = 1 := PiLp.single_eq_same 1 (0 : Fin 2) 1
  have he01 : e₀ 1 = 0 :=
    PiLp.single_eq_of_ne 1 (i := (0 : Fin 2)) (i' := 1) (by decide) 1
  have he10 : e₁ 0 = 0 :=
    PiLp.single_eq_of_ne 1 (i := (1 : Fin 2)) (i' := 0) (by decide) 1
  have he11 : e₁ 1 = 1 := PiLp.single_eq_same 1 (1 : Fin 2) 1
  have hdecomp (x : E) : x = x 0 • e₀ + x 1 • e₁ := PiLp.ext fun i ↦ by
    fin_cases i
    · change x 0 = (x 0 • e₀ + x 1 • e₁) 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he00, he10]; simp
    · change x 1 = (x 0 • e₀ + x 1 • e₁) 1
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, he01, he11]; simp
  have hZne_bot : Z ≠ ⊥ := fun hbot ↦ piLpOneCoordProj_ne_zero (by
    ext x i
    have hx : piLpOneCoordProj x ∈ Z := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx
    exact congrArg (fun v : E ↦ v i) hx)
  have hZne_top : Z ≠ ⊤ := fun htop ↦ by
    obtain ⟨u, hu⟩ := (show (WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Z by rw [htop]; trivial)
    simpa using congrArg (fun v : E ↦ v 1) hu
  have hZclosed : IsClosed (Z : Set E) := Submodule.IsLSummand.isClosed
    (Submodule.isLSummand_iff.mpr ⟨piLpOneCoordProj, isLProjection_piLpOneCoordProj, rfl⟩)
  have hnorm_dual (g : StrongDual ℝ E) : ‖g‖ = max |g e₀| |g e₁| := by
    have heval (x : E) : g x = x 0 * g e₀ + x 1 * g e₁ := by
      conv_lhs => rw [hdecomp x]; simp [smul_eq_mul]
    have he0 : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, he00, he01]; simp
    have he1 : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, he10, he11]; simp
    refine le_antisymm ?_ (max_le
      (by simpa [he0, Real.norm_eq_abs] using g.le_opNorm e₀)
      (by simpa [he1, Real.norm_eq_abs] using g.le_opNorm e₁))
    refine g.opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [heval x, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |x 0 * g e₀ + x 1 * g e₁| ≤ |x 0| * |g e₀| + |x 1| * |g e₁| := by
          simpa [abs_mul] using abs_add_le (x 0 * g e₀) (x 1 * g e₁)
      _ ≤ |x 0| * max |g e₀| |g e₁| + |x 1| * max |g e₀| |g e₁| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = max |g e₀| |g e₁| * (|x 0| + |x 1|) := by ring
  have he₀Z : e₀ ∈ Z := ⟨e₀, PiLp.ext fun i ↦ by fin_cases i <;> simp [he00, he01]⟩
  have hφ1_orth : φ₁ ∈ Z.orthogonalBilin (topDualPairing ℝ E).flip := by
    rw [Submodule.mem_orthogonalBilin]; rintro _ ⟨x, rfl⟩
    change φ₁ (piLpOneCoordProj x) = 0; rw [hφ1_apply]; simp
  have hφ0_e0 : φ₀ e₀ = 1 := by rw [hφ0_apply, he00]
  have hφ0_e1 : φ₀ e₁ = 0 := by rw [hφ0_apply, he10]
  have hφ1_e0 : φ₁ e₀ = 0 := by rw [hφ1_apply, he01]
  have hφ1_e1 : φ₁ e₁ = 1 := by rw [hφ1_apply, he11]
  have hnorm0 : ‖φ₀‖ = 1 := by rw [hnorm_dual, hφ0_e0, hφ0_e1]; simp
  have hnorm1 : ‖φ₁‖ = 1 := by rw [hnorm_dual, hφ1_e0, hφ1_e1]; simp
  have hnot_MIdeal : ¬ Z.IsMIdeal := by
    intro hMI
    obtain ⟨P, hPL, hPr⟩ := Submodule.isLSummand_iff.mp (Submodule.isMIdeal_iff.mp hMI).2
    have hPφ1 : P φ₁ = φ₁ := (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hPL.proj)).mp
      (hPr.symm ▸ hφ1_orth)
    have hPφ0_mem : P φ₀ ∈ Z.orthogonalBilin (topDualPairing ℝ E).flip := by
      rw [← hPr]; exact ⟨φ₀, rfl⟩
    have hPφ0_e0 : (P φ₀) e₀ = 0 := Submodule.mem_orthogonalBilin.mp hPφ0_mem e₀ he₀Z
    set c : ℝ := (P φ₀) e₁ with hc_def
    have h1Pφ0_e0 : ((1 - P) φ₀) e₀ = 1 := by
      change φ₀ e₀ - (P φ₀) e₀ = 1; rw [hPφ0_e0, hφ0_e0, sub_zero]
    have h1Pφ0_e1 : ((1 - P) φ₀) e₁ = -c := by
      change φ₀ e₁ - (P φ₀) e₁ = -c; rw [hφ0_e1, zero_sub]
    have hL0 : ‖φ₀‖ = ‖P φ₀‖ + ‖(1 - P) φ₀‖ := hPL.Lnorm φ₀
    rw [hnorm0, hnorm_dual (P φ₀), hnorm_dual ((1 - P) φ₀), hPφ0_e0, ← hc_def,
      h1Pφ0_e0, h1Pφ0_e1] at hL0
    have hc0 : c = 0 := abs_eq_zero.mp (by
      simp only [abs_zero, abs_neg, abs_one] at hL0
      linarith [abs_nonneg c, le_max_left (1 : ℝ) |c|, le_max_right (0 : ℝ) |c|])
    have hPφ0_zero : P φ₀ = 0 := by
      ext x
      conv_lhs => rw [hdecomp x]
      simp [hPφ0_e0, show (P φ₀) e₁ = 0 from hc0]
    have hL_sum : ‖φ₀ + φ₁‖ = ‖P (φ₀ + φ₁)‖ + ‖(1 - P) (φ₀ + φ₁)‖ := hPL.Lnorm (φ₀ + φ₁)
    have hnorm01 : ‖φ₀ + φ₁‖ = 1 := by rw [hnorm_dual]; simp [hφ0_e0, hφ0_e1, hφ1_e0, hφ1_e1]
    have hP01 : P (φ₀ + φ₁) = φ₁ := by rw [map_add, hPφ0_zero, hPφ1, zero_add]
    have h1P01 : (1 - P) (φ₀ + φ₁) = φ₀ := by
      change (φ₀ + φ₁) - P (φ₀ + φ₁) = φ₀; rw [hP01, add_sub_cancel_right]
    rw [hnorm01, hP01, h1P01, hnorm1, hnorm0] at hL_sum; norm_num at hL_sum
  have hφ1_extr_orth : φ₁ ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1 ∩
      (Z.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E))).extremePoints ℝ := by
    refine ⟨⟨by simp [Metric.mem_closedBall, dist_zero_right, hnorm1], hφ1_orth⟩,
      fun g₁ ⟨hg₁, hg₁_orth⟩ g₂ ⟨hg₂, _⟩ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ?_⟩
    have hg₁_e0 : g₁ e₀ = 0 := Submodule.mem_orthogonalBilin.mp hg₁_orth e₀ he₀Z
    have hg₁_e1_le : |g₁ e₁| ≤ 1 := (le_max_right _ _).trans
      ((hnorm_dual g₁).symm.trans_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hg₁))
    have hg₂_e1_le : |g₂ e₁| ≤ 1 := (le_max_right _ _).trans
      ((hnorm_dual g₂).symm.trans_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hg₂))
    have heval : α * g₁ e₁ + β * g₂ e₁ = 1 := by
      simpa [hφ1_e1] using congrArg (fun g : StrongDual ℝ E ↦ g e₁) hcomb
    have hg₁_e1 : g₁ e₁ = 1 := by nlinarith [abs_le.mp hg₁_e1_le, abs_le.mp hg₂_e1_le]
    ext x
    conv_lhs => rw [hdecomp x]
    conv_rhs => rw [hdecomp x]
    simp [hg₁_e0, hg₁_e1, hφ1_e0, hφ1_e1]
  have hφ1_not_extr : φ₁ ∉ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ := by
    intro h
    have hu : φ₁ + φ₀ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_dual]; simp [hφ0_e0, hφ0_e1, hφ1_e0, hφ1_e1]
    have hv : φ₁ - φ₀ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_dual]; simp [hφ0_e0, hφ0_e1, hφ1_e0, hφ1_e1]
    have hseg : φ₁ ∈ openSegment ℝ (φ₁ + φ₀) (φ₁ - φ₀) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by ext x; simp; ring⟩
    have h0 := congrArg (fun g : StrongDual ℝ E ↦ g e₀) (h.2 hu hv hseg)
    simp [hφ0_e0, hφ1_e0] at h0
  exact ⟨hZne_bot, hZne_top, hZclosed, hnot_MIdeal, φ₁, hφ1_extr_orth, hφ1_not_extr⟩

/-- Sharpness of `Z ≠ ⊥` and `Z ≠ ⊤` in `Submodule.IsMIdeal.extremePoints_dual_closedBall` on
`Y = ℝ`: both `⊥` and `⊤` are $M$-ideals in `ℝ`, yet `0` belongs to the corresponding extreme-point
union while `0 ∉ (closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ`. -/
theorem real_bot_top_extremePoints_sharpness :
    let hbot : (⊥ : Submodule ℝ ℝ).IsMIdeal := Submodule.isMIdeal_bot
    (0 : StrongDual ℝ ℝ) ∉ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ ∧
    (0 : StrongDual ℝ ℝ) ∈ hbot.dualLift ''
      (Metric.closedBall (0 : StrongDual ℝ (⊥ : Submodule ℝ ℝ)) 1).extremePoints ℝ ∧
    (0 : StrongDual ℝ ℝ) ∈ (Metric.closedBall (0 : StrongDual ℝ ℝ) 1 ∩
      ((⊤ : Submodule ℝ ℝ).orthogonalBilin (topDualPairing ℝ ℝ).flip :
        Set (StrongDual ℝ ℝ))).extremePoints ℝ := by
  have hbot : (⊥ : Submodule ℝ ℝ).IsMIdeal := Submodule.isMIdeal_bot
  refine ⟨fun h0 ↦ ?_, ⟨0, ?_, map_zero _⟩, ?_⟩
  · have : ‖(0 : StrongDual ℝ ℝ)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using extremePoints_closedBall_subset_sphere h0
    simp at this
  · have hball : Metric.closedBall (0 : StrongDual ℝ (⊥ : Submodule ℝ ℝ)) 1 = {0} := by
      ext g; simp [Subsingleton.elim g 0]
    rw [hball, extremePoints_singleton]; rfl
  · have hball : Metric.closedBall (0 : StrongDual ℝ ℝ) 1 ∩
        ((⊤ : Submodule ℝ ℝ).orthogonalBilin (topDualPairing ℝ ℝ).flip :
          Set (StrongDual ℝ ℝ)) = {0} := by
      ext f
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, SetLike.mem_coe,
        Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
        Submodule.mem_top, forall_const, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hf⟩ ↦ by ext; simp [hf 1], fun h ↦ by subst h; simp⟩
    rw [hball, extremePoints_singleton]; rfl

end Witnesses

end NormedSpace
