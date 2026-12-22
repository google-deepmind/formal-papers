/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MassNorm
public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hodge Star Invariance, Wedge Duality, and Fiberwise Calibration Cones

This module develops Hodge star invariance of the comass and mass norms, wedge–comass–mass duality,
and the geometry of fiberwise calibration cones on an oriented finite-dimensional real inner
product space `E` under standard Lean axioms.

Given an orientation `o : Orientation ℝ E (Fin n)`, complementary degrees `k + l = finrank ℝ E`,
and a continuous alternating $k$-form `α` of operator (comass) norm `‖α‖ ≤ 1`, the fiberwise
calibration cone `o.calibrationPointedCone hkl α hα` consists of all continuous alternating
$l$-forms `β` calibrated by `α`, i.e., `ExteriorCalculus.topFormCoeff o hkl (α.wedge β) =
β.massNorm`. We prove that this cone is a closed, convex, salient pointed cone, collapses to `⊥`
whenever `‖α‖ < 1`, admits the wedge evaluation functional `β ↦ topFormCoeff o hkl (α.wedge β)` as
a strictly positive continuous linear functional cutting out a compact unit-level base, and is
nontrivial on the self-dual Kähler $2$-form in `ℝ⁴`.

## Main declarations

* `Orientation.comassNorm_hodgeStar`, `Orientation.norm_formHodgeStar`,
  `Orientation.massNorm_hodgeStar`, `Orientation.massNorm_formHodgeStar`:
  Hodge star invariance of comass and mass on exterior powers and alternating forms.
* `Orientation.abs_topFormCoeff_wedge_le_comass_mul_massNorm`,
  `Orientation.topFormCoeff_wedge_le_massNorm_of_opNorm_le_one`:
  wedge–comass–mass duality bounds.
* `Orientation.calibrationPointedCone`, `Orientation.mem_calibrationPointedCone`,
  `Orientation.coe_calibrationPointedCone`, `Orientation.convex_calibrationPointedCone`,
  `Orientation.isClosed_calibrationPointedCone`,
  `Orientation.eq_zero_of_mem_of_neg_mem_calibrationPointedCone`,
  `Orientation.salient_calibrationPointedCone`,
  `Orientation.calibrationPointedCone_eq_bot_of_norm_lt_one`,
  `Orientation.calibrationPointedCone_zero`.
* `Orientation.topFormCoeff_pos_of_mem_calibrationPointedCone_of_ne_zero`,
  `Orientation.isCompact_calibrationPointedCone_inter_topFormCoeff_eq_one`,
  `Orientation.topFormCoeff_pos_and_isCompact_calibrationPointedCone`,
  `Orientation.exists_strongDual_pos_and_isCompact_calibrationPointedCone`:
  strict positivity of the wedge functional and compactness of the unit-level calibration base.
* `Orientation.exists_mem_calibrationPointedCone_four`,
  `Orientation.calibrationPointedCone_half_eq_bot_four`:
  four-dimensional active calibration and subcritical collapse witnesses.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace Orientation

/-! ### Hodge star invariance of comass and mass -/

section HodgeStarInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))

private lemma comassNorm_hodgeStar_le {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (ξ : ⋀[ℝ]^k E) :
    exteriorPower.comassNorm (o.hodgeStar hkl ξ) ≤ exteriorPower.comassNorm ξ := by
  have hlk : l + k = Module.finrank ℝ E := by omega
  rw [exteriorPower.comassNorm_def]
  refine (ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti
    (exteriorPower.comassNorm_nonneg ξ)).mpr fun w ↦ ?_
  rw [TauCeti.alternatingFormEquiv_apply, Real.norm_eq_abs, ← o.inner_hodgeStar_hodgeStar hlk,
    o.hodgeStar_hodgeStar hkl hlk ξ, real_inner_smul_left, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  obtain ⟨c, u, hu⟩ := (exteriorPower.isSimple_ιMulti w).hodgeStar o hlk
  rw [hu, real_inner_smul_right, abs_mul, ← TauCeti.alternatingFormEquiv_apply]
  calc |c| * |TauCeti.alternatingFormEquiv E k ξ u|
      ≤ |c| * (‖TauCeti.alternatingFormEquiv E k ξ‖ * ‖exteriorPower.ιMulti ℝ k u‖) := by
        gcongr
        simpa only [Real.norm_eq_abs] using
          (TauCeti.alternatingFormEquiv E k ξ).le_opNorm_mul_norm_ιMulti u
    _ = exteriorPower.comassNorm ξ * ‖c • exteriorPower.ιMulti ℝ k u‖ := by
        rw [exteriorPower.comassNorm_def, norm_smul, Real.norm_eq_abs]; ring
    _ = exteriorPower.comassNorm ξ * ‖exteriorPower.ιMulti ℝ l w‖ := by
        rw [← hu, o.norm_hodgeStar]

/-- The Hodge star preserves the comass norm of $k$-vectors. -/
@[simp] theorem comassNorm_hodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    exteriorPower.comassNorm (o.hodgeStar hkl ξ) = exteriorPower.comassNorm ξ := by
  have hlk : l + k = Module.finrank ℝ E := by omega
  refine le_antisymm (comassNorm_hodgeStar_le o hkl ξ) ?_
  have h1 := comassNorm_hodgeStar_le o hlk (o.hodgeStar hkl ξ)
  rwa [o.hodgeStar_hodgeStar hkl hlk ξ, exteriorPower.comassNorm_smul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul] at h1

/-- The Hodge star preserves the operator norm (comass) of continuous alternating forms. -/
theorem norm_formHodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) : ‖o.formHodgeStar hkl α‖ = ‖α‖ := by
  obtain ⟨ξ, rfl⟩ := (TauCeti.alternatingFormEquiv E k).surjective α
  rw [o.formHodgeStar_alternatingFormEquiv, ← exteriorPower.comassNorm_def,
    ← exteriorPower.comassNorm_def]
  exact o.comassNorm_hodgeStar hkl ξ

private lemma massNorm_hodgeStar_le {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (ξ : ⋀[ℝ]^k E) : exteriorPower.massNorm (o.hodgeStar hkl ξ) ≤ exteriorPower.massNorm ξ := by
  have hlk : l + k = Module.finrank ℝ E := by omega
  rw [exteriorPower.massNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (exteriorPower.massNorm_nonneg ξ) fun β ↦ ?_
  obtain ⟨η, rfl⟩ := (TauCeti.alternatingFormEquiv E l).surjective β
  rw [exteriorPower.formDualEquiv_alternatingFormEquiv,
    ← o.inner_hodgeStar_hodgeStar hlk, o.hodgeStar_hodgeStar hkl hlk ξ, real_inner_smul_right,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← exteriorPower.formDualEquiv_alternatingFormEquiv, ← o.formHodgeStar_alternatingFormEquiv]
  exact ((exteriorPower.formDualEquiv ℝ E k ξ).le_opNorm _).trans_eq
    (by rw [exteriorPower.massNorm_def, o.norm_formHodgeStar hlk])

/-- The Hodge star preserves the mass norm of $k$-vectors. -/
@[simp] theorem massNorm_hodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    exteriorPower.massNorm (o.hodgeStar hkl ξ) = exteriorPower.massNorm ξ := by
  have hlk : l + k = Module.finrank ℝ E := by omega
  refine le_antisymm (massNorm_hodgeStar_le o hkl ξ) ?_
  have h1 := massNorm_hodgeStar_le o hlk (o.hodgeStar hkl ξ)
  rwa [o.hodgeStar_hodgeStar hkl hlk ξ, exteriorPower.massNorm_smul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul] at h1

/-- The Hodge star preserves the mass norm of continuous alternating forms. -/
@[simp] theorem massNorm_formHodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) : (o.formHodgeStar hkl α).massNorm = α.massNorm := by
  obtain ⟨ξ, rfl⟩ := (TauCeti.alternatingFormEquiv E k).surjective α
  rw [o.formHodgeStar_alternatingFormEquiv, ContinuousAlternatingMap.massNorm_alternatingFormEquiv,
    ContinuousAlternatingMap.massNorm_alternatingFormEquiv, o.massNorm_hodgeStar hkl]

end HodgeStarInvariance

/-! ### Wedge–comass–mass duality and fiberwise calibration cones -/

section WedgeDualityAndCone

private lemma wedge_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) : α.wedge (0 : E [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : E [⋀^Fin l]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right, zero_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))

/-- **Wedge–comass–mass duality**: `|topFormCoeff o hkl (α.wedge β)| ≤ ‖α‖ * β.massNorm`. -/
theorem abs_topFormCoeff_wedge_le_comass_mul_massNorm {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (β : E [⋀^Fin l]→L[ℝ] ℝ) :
    |ExteriorCalculus.topFormCoeff o hkl (α.wedge β)| ≤ ‖α‖ * β.massNorm := by
  rw [ExteriorCalculus.topFormCoeff_wedge_eq_inner_formHodgeStar]
  obtain ⟨ξ, rfl⟩ := (TauCeti.alternatingFormEquiv E l).surjective β
  obtain ⟨η, hη⟩ := (TauCeti.alternatingFormEquiv E l).surjective (o.formHodgeStar hkl α)
  rw [← hη, TauCeti.alternatingFormInner_alternatingFormEquiv,
    ← exteriorPower.formDualEquiv_alternatingFormEquiv, hη, ← Real.norm_eq_abs]
  calc ‖exteriorPower.formDualEquiv ℝ E l ξ (o.formHodgeStar hkl α)‖
      ≤ ‖exteriorPower.formDualEquiv ℝ E l ξ‖ * ‖o.formHodgeStar hkl α‖ :=
        (exteriorPower.formDualEquiv ℝ E l ξ).le_opNorm _
    _ = ‖α‖ * (TauCeti.alternatingFormEquiv E l ξ).massNorm := by
        rw [o.norm_formHodgeStar hkl, ContinuousAlternatingMap.massNorm_alternatingFormEquiv,
          ← exteriorPower.massNorm_def, mul_comm]

/-- If `‖α‖ ≤ 1`, then `ExteriorCalculus.topFormCoeff o hkl (α.wedge β) ≤ β.massNorm`. -/
theorem topFormCoeff_wedge_le_massNorm_of_opNorm_le_one {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) {α : E [⋀^Fin k]→L[ℝ] ℝ} (hα : ‖α‖ ≤ 1)
    (β : E [⋀^Fin l]→L[ℝ] ℝ) :
    ExteriorCalculus.topFormCoeff o hkl (α.wedge β) ≤ β.massNorm :=
  (le_abs_self _).trans ((abs_topFormCoeff_wedge_le_comass_mul_massNorm o hkl α β).trans
    (mul_le_of_le_one_left β.massNorm_nonneg hα))

/-- The fiberwise *calibration cone* of an alternating $k$-form `α` with `‖α‖ ≤ 1`. -/
def calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) : PointedCone ℝ (E [⋀^Fin l]→L[ℝ] ℝ) where
  carrier := {β | ExteriorCalculus.topFormCoeff o hkl (α.wedge β) = β.massNorm}
  zero_mem' := by simp
  add_mem' := by
    intro β γ hβ hγ; rw [Set.mem_ofPred_eq] at hβ hγ ⊢
    refine le_antisymm (topFormCoeff_wedge_le_massNorm_of_opNorm_le_one o hkl hα (β + γ)) ?_
    calc (β + γ).massNorm
        ≤ β.massNorm + γ.massNorm := β.massNorm_add_le γ
      _ = ExteriorCalculus.topFormCoeff o hkl (α.wedge (β + γ)) := by
            rw [ContinuousAlternatingMap.wedge_add_right, ExteriorCalculus.topFormCoeff_add, hβ, hγ]
  smul_mem' := by
    rintro ⟨c, hc⟩ β hβ; rw [Set.mem_ofPred_eq] at hβ ⊢
    change ExteriorCalculus.topFormCoeff o hkl (α.wedge (c • β)) = (c • β).massNorm
    rw [ContinuousAlternatingMap.wedge_smul_right, ExteriorCalculus.topFormCoeff_smul,
      ContinuousAlternatingMap.massNorm_smul, abs_of_nonneg hc, hβ]

@[simp, grind =] theorem mem_calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) (β : E [⋀^Fin l]→L[ℝ] ℝ) :
    β ∈ o.calibrationPointedCone hkl α hα ↔
      ExteriorCalculus.topFormCoeff o hkl (α.wedge β) = β.massNorm := by rfl

/-- Carrier set of `o.calibrationPointedCone hkl α hα`. -/
theorem coe_calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ)) =
      {β | ExteriorCalculus.topFormCoeff o hkl (α.wedge β) = β.massNorm} := by rfl

/-- The calibration cone is a convex subset of `E [⋀^Fin l]→L[ℝ] ℝ`. -/
theorem convex_calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    Convex ℝ (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ)) :=
  (o.calibrationPointedCone hkl α hα : ConvexCone ℝ (E [⋀^Fin l]→L[ℝ] ℝ)).convex

private def topFormWedgeLinearMap {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) : (E [⋀^Fin l]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun β := ExteriorCalculus.topFormCoeff o hkl (α.wedge β)
  map_add' β γ := by
    rw [ContinuousAlternatingMap.wedge_add_right, ExteriorCalculus.topFormCoeff_add]
  map_smul' c β := by
    rw [ContinuousAlternatingMap.wedge_smul_right, ExteriorCalculus.topFormCoeff_smul]; simp

/-- The calibration cone `o.calibrationPointedCone hkl α hα` is closed. -/
theorem isClosed_calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    IsClosed (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ)) := by
  rw [coe_calibrationPointedCone]
  exact isClosed_eq (topFormWedgeLinearMap o hkl α).continuous_of_finiteDimensional
    ContinuousAlternatingMap.continuous_massNorm

/-- The calibration cone is pointed: if `β` and `-β` lie in the cone, then `β = 0`. -/
theorem eq_zero_of_mem_of_neg_mem_calibrationPointedCone {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1)
    {β : E [⋀^Fin l]→L[ℝ] ℝ} (hβ : β ∈ o.calibrationPointedCone hkl α hα)
    (hneg : -β ∈ o.calibrationPointedCone hkl α hα) : β = 0 := by
  rw [mem_calibrationPointedCone] at hβ hneg
  have hwedge_neg : α.wedge (-β) = -(α.wedge β) := eq_neg_of_add_eq_zero_left
    (by rw [← ContinuousAlternatingMap.wedge_add_right, neg_add_cancel, wedge_zero_right])
  rw [hwedge_neg, ExteriorCalculus.topFormCoeff_neg, ContinuousAlternatingMap.massNorm_neg] at hneg
  exact ContinuousAlternatingMap.massNorm_eq_zero_iff.mp (by linarith)

/-- The calibration cone is salient as a `ConvexCone`. -/
theorem salient_calibrationPointedCone {k l : ℕ} (hkl : k + l = Module.finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    (o.calibrationPointedCone hkl α hα : ConvexCone ℝ (E [⋀^Fin l]→L[ℝ] ℝ)).Salient :=
  fun _ hβ hne hneg ↦ hne (eq_zero_of_mem_of_neg_mem_calibrationPointedCone o hkl α hα hβ hneg)

/-- When `‖α‖ < 1`, the calibration cone is trivial (`⊥`). -/
theorem calibrationPointedCone_eq_bot_of_norm_lt_one {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) {α : E [⋀^Fin k]→L[ℝ] ℝ} (hα_lt : ‖α‖ < 1) :
    o.calibrationPointedCone hkl α hα_lt.le = ⊥ := by
  rw [eq_bot_iff]; intro β hβ; rw [mem_calibrationPointedCone] at hβ; by_contra hne
  have hm_pos : 0 < β.massNorm := lt_of_le_of_ne β.massNorm_nonneg
    (fun h ↦ hne (ContinuousAlternatingMap.massNorm_eq_zero_iff.mp h.symm))
  have hle : β.massNorm ≤ ‖α‖ * β.massNorm := hβ.symm.le.trans
    ((le_abs_self _).trans (abs_topFormCoeff_wedge_le_comass_mul_massNorm o hkl α β))
  exact not_lt_of_ge (le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hm_pos) hα_lt

/-- The calibration cone of the zero form is trivial (`⊥`). -/
@[simp] theorem calibrationPointedCone_zero {k l : ℕ} (hkl : k + l = Module.finrank ℝ E) :
    o.calibrationPointedCone hkl (0 : E [⋀^Fin k]→L[ℝ] ℝ) (by simp) = ⊥ :=
  o.calibrationPointedCone_eq_bot_of_norm_lt_one hkl (by simp)

/-! ### Transversal positivity and compact base of the calibration cone -/

/-- On every nonzero element `β` of `o.calibrationPointedCone hkl α hα`, the wedge pairing
`ExteriorCalculus.topFormCoeff o hkl (α.wedge β)` is strictly positive. -/
theorem topFormCoeff_pos_of_mem_calibrationPointedCone_of_ne_zero {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1)
    {β : E [⋀^Fin l]→L[ℝ] ℝ} (hβ : β ∈ o.calibrationPointedCone hkl α hα) (hne : β ≠ 0) :
    0 < ExteriorCalculus.topFormCoeff o hkl (α.wedge β) := by
  rw [mem_calibrationPointedCone] at hβ
  rw [hβ]
  exact lt_of_le_of_ne β.massNorm_nonneg
    (fun h ↦ hne (ContinuousAlternatingMap.massNorm_eq_zero_iff.mp h.symm))

/-- The unit-level slice `{β | topFormCoeff o hkl (α.wedge β) = 1} ∩ calibrationPointedCone` is
compact. -/
theorem isCompact_calibrationPointedCone_inter_topFormCoeff_eq_one {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    IsCompact ({β : E [⋀^Fin l]→L[ℝ] ℝ | ExteriorCalculus.topFormCoeff o hkl (α.wedge β) = 1} ∩
      (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ))) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (topFormWedgeLinearMap o hkl α).continuous_of_finiteDimensional
      continuous_const).inter (o.isClosed_calibrationPointedCone hkl α hα)
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun β hβ ↦ ?_⟩
    rcases hβ with ⟨hφ1, hcone⟩
    rw [Set.mem_ofPred_eq] at hφ1
    rw [SetLike.mem_coe, mem_calibrationPointedCone] at hcone
    exact (β.opNorm_le_euclidNorm.trans β.euclidNorm_le_massNorm).trans (hcone.symm.trans hφ1).le

/-- Explicit transversal characterization of `o.calibrationPointedCone hkl α hα` via the wedge
evaluation functional `β ↦ ExteriorCalculus.topFormCoeff o hkl (α.wedge β)`: it is strictly
positive on nonzero calibrated forms and cuts out a compact unit-level base. -/
theorem topFormCoeff_pos_and_isCompact_calibrationPointedCone {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    (∀ β ∈ o.calibrationPointedCone hkl α hα, β ≠ 0 →
      0 < ExteriorCalculus.topFormCoeff o hkl (α.wedge β)) ∧
    IsCompact ({β : E [⋀^Fin l]→L[ℝ] ℝ | ExteriorCalculus.topFormCoeff o hkl (α.wedge β) = 1} ∩
      (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ))) :=
  ⟨fun _ hβ hne ↦ o.topFormCoeff_pos_of_mem_calibrationPointedCone_of_ne_zero hkl α hα hβ hne,
    o.isCompact_calibrationPointedCone_inter_topFormCoeff_eq_one hkl α hα⟩

/-- **Compact-base characterization of the fiberwise calibration cone**: there exists a continuous
linear functional `φ : StrongDual ℝ (E [⋀^Fin l]→L[ℝ] ℝ)` strictly positive on every nonzero
element of `o.calibrationPointedCone hkl α hα` whose unit-level intersection with the cone is
compact. -/
theorem exists_strongDual_pos_and_isCompact_calibrationPointedCone {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] ℝ) (hα : ‖α‖ ≤ 1) :
    ∃ φ : StrongDual ℝ (E [⋀^Fin l]→L[ℝ] ℝ),
      (∀ β ∈ o.calibrationPointedCone hkl α hα, β ≠ 0 → 0 < φ β) ∧
      IsCompact ({β : E [⋀^Fin l]→L[ℝ] ℝ | φ β = 1} ∩
        (o.calibrationPointedCone hkl α hα : Set (E [⋀^Fin l]→L[ℝ] ℝ))) :=
  ⟨(topFormWedgeLinearMap o hkl α).toContinuousLinearMap,
    o.topFormCoeff_pos_and_isCompact_calibrationPointedCone hkl α hα⟩

end WedgeDualityAndCone

/-! ### Four-dimensional calibration witnesses -/

section Witnesses

/-- Active calibration cone witness in dimension 4: `α₀` has comass `1` and `0 ≠ α₀ ∈ C(α₀)`. -/
theorem exists_mem_calibrationPointedCone_four :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
    let o := ExteriorCalculus.stdOrientation 4
    let h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
    ∃ (α₀ : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) (hα₀ : ‖α₀‖ ≤ 1),
      α₀ ≠ 0 ∧ α₀ ∈ o.calibrationPointedCone h22 α₀ hα₀ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
    exteriorPower.ιMulti ℝ 2 ![e 0, e 1] + exteriorPower.ιMulti ℝ 2 ![e 2, e 3]
  let α₀ := TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 4)) 2 ξ
  have hstrict := exteriorPower.strict_norms_sum_euclideanSingle_four
  have hcomass : ‖α₀‖ = 1 := by
    rw [← exteriorPower.comassNorm_def]
    exact hstrict.1
  let o := ExteriorCalculus.stdOrientation 4
  let h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb_ori : b.toBasis.orientation = o := by
    dsimp only [o]; rw [ExteriorCalculus.stdOrientation_def]
  have hb_eq (i : Fin 4) : b i = e i := by ext j; simp [b, e, EuclideanSpace.basisFun_apply]
  have hstar_ξ : o.hodgeStar h22 ξ = ξ := by
    have h01 := o.hodgeStar_ιMulti_zero_one h22 hb_ori
    have h23 : o.hodgeStar h22 (exteriorPower.ιMulti ℝ 2 ![b 2, b 3]) =
        exteriorPower.ιMulti ℝ 2 ![b 0, b 1] := by
      rw [← h01, o.hodgeStar_hodgeStar_of_even even_two h22]
    dsimp only [ξ]; rw [← hb_eq 0, ← hb_eq 1, ← hb_eq 2, ← hb_eq 3, map_add, h01, h23, add_comm]
  refine ⟨α₀, hcomass.le, fun h0 ↦ by simp [h0] at hcomass, ?_⟩
  rw [mem_calibrationPointedCone, ExteriorCalculus.topFormCoeff_wedge_eq_inner_formHodgeStar]
  have hstar_α : o.formHodgeStar h22 α₀ = α₀ := by
    dsimp only [α₀]; rw [o.formHodgeStar_alternatingFormEquiv, hstar_ξ]
  rw [hstar_α, TauCeti.alternatingFormInner_alternatingFormEquiv, real_inner_self_eq_norm_sq,
    hstrict.2.1, Real.sq_sqrt (by norm_num), ContinuousAlternatingMap.massNorm_alternatingFormEquiv,
    hstrict.2.2.1]

/-- Sharpness witness: rescaling `α₀` by `2⁻¹` collapses the calibration cone to `⊥`. -/
theorem calibrationPointedCone_half_eq_bot_four :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
    let o := ExteriorCalculus.stdOrientation 4
    let h22 : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let α := (2⁻¹ : ℝ) • TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 4)) 2
      (exteriorPower.ιMulti ℝ 2 ![e 0, e 1] + exteriorPower.ιMulti ℝ 2 ![e 2, e 3])
    o.calibrationPointedCone h22 α (by
      have h1 := exteriorPower.strict_norms_sum_euclideanSingle_four.1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← exteriorPower.comassNorm_def, h1]
      norm_num) = ⊥ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  refine calibrationPointedCone_eq_bot_of_norm_lt_one _ _ ?_
  have h1 := exteriorPower.strict_norms_sum_euclideanSingle_four.1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← exteriorPower.comassNorm_def, h1]
  norm_num

end Witnesses

end Orientation
