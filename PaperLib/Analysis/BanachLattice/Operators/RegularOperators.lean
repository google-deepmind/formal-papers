module

public import PaperLib.Algebra.VectorLattice.KantorovichLattice
public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.BanachLattice.Operators.PhillipsLemma
public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs

import Mathlib.Analysis.Normed.Group.Completeness

/-!
# Regular Operators, Operator Modulus, and the Regular-Norm Banach Lattice

Regular bounded linear operators `𝓛_r(E, F)` between real Banach lattices, operator moduli in the
cone order on `E →L[ℝ] F`, the Dedekind-complete Banach-lattice structure on
`PaperLib.RegularOp E F` under the regular norm `‖T‖_r = ‖|T|‖`, the unital Banach-algebra
structure on `PaperLib.RegularOp E E` under composition, and regular-norm completeness of dominated
ideals `r-𝒫(E, F)`.

## Main declarations

- `PaperLib.ContinuousLinearMap.IsRegularOp`, `PaperLib.ContinuousLinearMap.isRegularOp_def`,
  `PaperLib.ContinuousLinearMap.isRegularOp_iff`,
  `PaperLib.ContinuousLinearMap.isRegularOp_iff_linearMap_isRegular`,
  `PaperLib.ContinuousLinearMap.isRegularOp_iff_isOrderBounded`
- `PaperLib.ContinuousLinearMap.IsOpModulus`, `PaperLib.ContinuousLinearMap.isOpModulus_def`,
  `PaperLib.ContinuousLinearMap.isOpModulus_iff`, `PaperLib.ContinuousLinearMap.HasModulus`,
  `PaperLib.ContinuousLinearMap.hasModulus_def`, `PaperLib.ContinuousLinearMap.hasModulus_iff`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.eq`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.nonneg`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.abs_apply_le`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.posPart`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.negPart`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.posPart_le`,
  `PaperLib.ContinuousLinearMap.IsOpModulus.negPart_le`,
  `PaperLib.ContinuousLinearMap.HasModulus.isRegularOp`,
  `PaperLib.ContinuousLinearMap.HasModulus.of_isRegularOp`,
  `PaperLib.ContinuousLinearMap.hasModulus_iff_isRegularOp`
- `PaperLib.RegularOp`, `PaperLib.RegularOp.toOrderBoundedEquiv`,
  `PaperLib.RegularOp.toOrderBoundedOrderIso`, `PaperLib.RegularOp.regularLattice`,
  `PaperLib.RegularOp.regularConditionallyCompleteLattice`,
  `PaperLib.RegularOp.isLUB_posPart_apply`, `PaperLib.RegularOp.posPart_apply_of_nonneg`,
  `PaperLib.RegularOp.isLUB_negPart_apply`, `PaperLib.RegularOp.negPart_apply_of_nonneg`,
  `PaperLib.RegularOp.isLUB_abs_apply`, `PaperLib.RegularOp.abs_apply_of_nonneg`,
  `PaperLib.RegularOp.isLUB_sup_apply`, `PaperLib.RegularOp.sup_apply_of_nonneg`,
  `PaperLib.RegularOp.isGLB_inf_apply`, `PaperLib.RegularOp.inf_apply_of_nonneg`,
  `PaperLib.RegularOp.isLUB_csSup_apply_directed`, `PaperLib.RegularOp.csSup_apply_of_directed`,
  `PaperLib.RegularOp.isOpModulus_abs`, `PaperLib.RegularOp.toContinuousLinearMap_abs`,
  `PaperLib.RegularOp.norm_toContinuousLinearMap_le`,
  `PaperLib.RegularOp.norm_eq_opNorm_of_nonneg`, `PaperLib.RegularOp.instNormedAddCommGroup`,
  `PaperLib.RegularOp.instNormedSpace`, `PaperLib.RegularOp.instHasSolidNorm`,
  `PaperLib.RegularOp.instCompleteSpace`
- `PaperLib.RegularOp.comp`, `PaperLib.RegularOp.id`, `PaperLib.RegularOp.mul_nonneg`,
  `PaperLib.RegularOp.instRing`, `PaperLib.RegularOp.instAlgebra`,
  `PaperLib.RegularOp.abs_comp_le`, `PaperLib.RegularOp.norm_comp_le`,
  `PaperLib.RegularOp.abs_mul_le`, `PaperLib.RegularOp.norm_mul_le`,
  `PaperLib.RegularOp.norm_one_le`, `PaperLib.RegularOp.norm_one`,
  `PaperLib.RegularOp.instNormedRing`, `PaperLib.RegularOp.instNormOneClass`,
  `PaperLib.RegularOp.instNormedAlgebra`
- `PaperLib.RegularOp.inIdeal`, `PaperLib.RegularOp.mem_inIdeal_iff_abs_mem`,
  `PaperLib.RegularOp.isOrderIdeal_inIdeal`, `PaperLib.RegularOp.isClosed_inIdeal`,
  `PaperLib.RegularOp.completeSpace_inIdeal`

## References

* C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006.
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991.
* H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974.
* P. G. Dodds and D. H. Fremlin, *Compact operators in Banach lattices*, Israel J. Math. (1979).
* Z. L. Chen and A. W. Wickstead, *L-weakly and M-weakly compact operators*, Indag. Math. (1999).
-/

public section

open Filter Finset Metric Set Topology
open scoped ENNReal

namespace PaperLib

/-! ### 1. Operator Order, Modulus, and Regularity on `E →L[ℝ] F` -/

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap

section RegularOpDefs
variable {E F G : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsTopologicalAddGroup F] [Module ℝ F]
  [TopologicalSpace G] [AddCommGroup G] [Preorder G] [Module ℝ G]

/-- `T : E →L[ℝ] F` is *regular* (`T ∈ 𝓛_r(E, F)`) if `T = T₁ - T₂` for positive bounded operators
`T₁, T₂ : E →L[ℝ] F`. -/
abbrev IsRegularOp (T : E →L[ℝ] F) : Prop := _root_.ContinuousLinearMap.IsRegularOperator T

theorem isRegularOp_def (T : E →L[ℝ] F) :
    IsRegularOp T = (∃ T₁ T₂ : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧ T = T₁ - T₂) := rfl

@[grind =] theorem isRegularOp_iff {T : E →L[ℝ] F} :
    IsRegularOp T ↔ ∃ T₁ T₂ : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧ T = T₁ - T₂ :=
  _root_.ContinuousLinearMap.isRegularOperator_iff

/-- Every positive continuous linear operator is regular (`T = T - 0`). -/
theorem IsRegularOp.of_nonneg {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    IsRegularOp T := _root_.ContinuousLinearMap.IsRegularOperator.of_nonneg hT
/-- The zero continuous linear operator is regular. -/
theorem isRegularOp_zero : IsRegularOp (0 : E →L[ℝ] F) :=
  _root_.ContinuousLinearMap.isRegularOperator_zero
/-- The identity continuous linear operator is regular. -/
theorem isRegularOp_id [IsTopologicalAddGroup E] :
    IsRegularOp (_root_.ContinuousLinearMap.id ℝ E) :=
  _root_.ContinuousLinearMap.isRegularOperator_id
/-- Negation preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.neg {T : E →L[ℝ] F} (hT : IsRegularOp T) : IsRegularOp (-T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.neg hT
/-- Addition preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.add [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hS : IsRegularOp S) (hT : IsRegularOp T) : IsRegularOp (S + T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.add hS hT
/-- Subtraction preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.sub [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hS : IsRegularOp S) (hT : IsRegularOp T) : IsRegularOp (S - T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.sub hS hT
/-- Natural-number scalar multiplication preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.nsmul [IsOrderedAddMonoid F] (n : ℕ) {T : E →L[ℝ] F}
    (hT : IsRegularOp T) : IsRegularOp (n • T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.nsmul n hT
/-- Integer scalar multiplication preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.zsmul [IsOrderedAddMonoid F] (z : ℤ) {T : E →L[ℝ] F}
    (hT : IsRegularOp T) : IsRegularOp (z • T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.zsmul z hT
/-- Real scalar multiplication preserves `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem IsRegularOp.smul [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    (c : ℝ) {T : E →L[ℝ] F} (hT : IsRegularOp T) : IsRegularOp (c • T) :=
  _root_.ContinuousLinearMap.IsRegularOperator.smul c hT
/-- Composition of regular continuous linear operators is regular. -/
theorem IsRegularOp.comp [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    {S : E →L[ℝ] F} {T : G →L[ℝ] E} (hS : IsRegularOp S) (hT : IsRegularOp T) :
    IsRegularOp (S.comp T) := _root_.ContinuousLinearMap.IsRegularOperator.comp hS hT
end RegularOpDefs

/-- Every regular continuous linear map is regular as an underlying `LinearMap`. -/
theorem IsRegularOp.linearMap_isRegular {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
    [IsTopologicalAddGroup F] [Module ℝ F] {T : E →L[ℝ] F} (hT : IsRegularOp T) :
    PaperLib.LinearMap.IsRegular T.toLinearMap := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := hT
  exact PaperLib.LinearMap.isRegular_iff.mpr
    ⟨PositiveLinearMap.mk₀ T₁.toLinearMap fun _ hx ↦ h₁ hx,
     PositiveLinearMap.mk₀ T₂.toLinearMap fun _ hx ↦ h₂ hx, rfl⟩

section OpModulusDefs
variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]

/-- `M : E →L[ℝ] F` is the *operator modulus* (`|T|`) of `T : E →L[ℝ] F` in the cone order on
`E →L[ℝ] F` if `M` is the least upper bound of `{T, -T}` on `E_+`. -/
@[expose] def IsOpModulus (T M : E →L[ℝ] F) : Prop :=
  (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x ∧ -T x ≤ M x) ∧
    ∀ U : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ U x ∧ -T x ≤ U x) → ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ U x

theorem isOpModulus_def (T M : E →L[ℝ] F) :
    IsOpModulus T M = ((∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x ∧ -T x ≤ M x) ∧
      ∀ U : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ U x ∧ -T x ≤ U x) →
        ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ U x) := rfl

@[grind =] theorem isOpModulus_iff {T M : E →L[ℝ] F} :
    IsOpModulus T M ↔ (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ M x ∧ -T x ≤ M x) ∧
      ∀ U : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → T x ≤ U x ∧ -T x ≤ U x) →
        ∀ ⦃x : E⦄, 0 ≤ x → M x ≤ U x := Iff.rfl

/-- `T : E →L[ℝ] F` *admits an operator modulus* if `IsOpModulus T M` holds for some `M`. -/
@[expose] def HasModulus (T : E →L[ℝ] F) : Prop := ∃ M : E →L[ℝ] F, IsOpModulus T M

theorem hasModulus_def (T : E →L[ℝ] F) : HasModulus T = ∃ M : E →L[ℝ] F, IsOpModulus T M := rfl

@[grind =] theorem hasModulus_iff {T : E →L[ℝ] F} :
    HasModulus T ↔ ∃ M : E →L[ℝ] F, IsOpModulus T M := Iff.rfl

/-- Every operator with an explicit modulus `M` satisfies `HasModulus`. -/
theorem IsOpModulus.hasModulus {T M : E →L[ℝ] F} (hM : IsOpModulus T M) : HasModulus T := ⟨M, hM⟩

/-- Chosen operator modulus of `T : E →L[ℝ] F` given `hT : HasModulus T`. -/
noncomputable def HasModulus.modulus {T : E →L[ℝ] F} (hT : HasModulus T) : E →L[ℝ] F := hT.choose

/-- `hT.modulus` satisfies `IsOpModulus T hT.modulus`. -/
theorem HasModulus.isOpModulus_modulus {T : E →L[ℝ] F} (hT : HasModulus T) :
    IsOpModulus T hT.modulus := hT.choose_spec

/-- If `M` is the operator modulus of `T`, then `M` is also the operator modulus of `-T`. -/
theorem IsOpModulus.neg [IsTopologicalAddGroup F] {T M : E →L[ℝ] F}
    (hM : IsOpModulus T M) : IsOpModulus (-T) M :=
  ⟨fun _ hx ↦ ⟨(hM.1 hx).2, by simpa only [neg_apply, neg_neg] using (hM.1 hx).1⟩,
   fun U hU _ hx ↦ hM.2 U
    (fun _ hy ↦ ⟨by simpa only [neg_apply, neg_neg] using (hU hy).2, (hU hy).1⟩) hx⟩
end OpModulusDefs

section ModulusOfNonneg
variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- Any positive continuous linear operator is its own operator modulus. -/
theorem isOpModulus_of_nonneg {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    IsOpModulus T T :=
  ⟨fun _ hx ↦ ⟨le_rfl, (neg_nonpos.mpr (hT hx)).trans (hT hx)⟩, fun _ hU _ hx ↦ (hU hx).1⟩

/-- If `T` is a positive continuous linear operator, then `T` is the operator modulus of `-T`. -/
theorem isOpModulus_neg_of_nonneg [IsTopologicalAddGroup F] {T : E →L[ℝ] F}
    (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : IsOpModulus (-T) T := (isOpModulus_of_nonneg hT).neg

/-- The zero continuous linear operator is its own operator modulus. -/
theorem isOpModulus_zero : IsOpModulus (0 : E →L[ℝ] F) 0 := isOpModulus_of_nonneg fun _ _ ↦ le_rfl
end ModulusOfNonneg

section ModulusProperties
/-- The identity continuous linear operator is its own operator modulus. -/
theorem isOpModulus_id {E : Type*} [TopologicalSpace E] [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] :
    IsOpModulus (_root_.ContinuousLinearMap.id ℝ E) (_root_.ContinuousLinearMap.id ℝ E) :=
  isOpModulus_of_nonneg fun _ hx ↦ hx

/-- The identity operator is the operator modulus of `-id`. -/
theorem isOpModulus_neg_id {E : Type*} [TopologicalSpace E] [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsTopologicalAddGroup E] [Module ℝ E] :
    IsOpModulus (-_root_.ContinuousLinearMap.id ℝ E) (_root_.ContinuousLinearMap.id ℝ E) :=
  isOpModulus_neg_of_nonneg fun _ hx ↦ hx

/-- **Uniqueness of operator modulus**: on a lattice-ordered domain `E`, an operator `T` has at
most one operator modulus in `E →L[ℝ] F`. -/
theorem IsOpModulus.eq {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    {T M₁ M₂ : E →L[ℝ] F} (h₁ : IsOpModulus T M₁) (h₂ : IsOpModulus T M₂) : M₁ = M₂ := by
  ext x
  have hp := le_antisymm (h₁.2 M₂ h₂.1 (posPart_nonneg x)) (h₂.2 M₁ h₁.1 (posPart_nonneg x))
  have hn := le_antisymm (h₁.2 M₂ h₂.1 (negPart_nonneg x)) (h₂.2 M₁ h₁.1 (negPart_nonneg x))
  rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

/-- Pointwise modulus bound on `E_+`: `0 ≤ x → |T x| ≤ M x`. -/
theorem IsOpModulus.abs_apply_le_of_nonneg {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [Module ℝ F]
    {T M : E →L[ℝ] F} (hM : IsOpModulus T M) {x : E} (hx : 0 ≤ x) : |T x| ≤ M x :=
  sup_le (hM.1 hx).1 (hM.1 hx).2

/-- **Positivity of operator modulus**: `0 ≤ M x` for every `0 ≤ x` in `E`. -/
theorem IsOpModulus.nonneg {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T M : E →L[ℝ] F} (hM : IsOpModulus T M) {x : E} (hx : 0 ≤ x) : 0 ≤ M x :=
  (abs_nonneg (T x)).trans (hM.abs_apply_le_of_nonneg hx)

/-- **Pointwise modulus domination**: `|T x| ≤ M |x|` for every `x : E`. -/
theorem IsOpModulus.abs_apply_le {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T M : E →L[ℝ] F} (hM : IsOpModulus T M) (x : E) : |T x| ≤ M |x| := by
  have hp := hM.1 (posPart_nonneg x); have hn := hM.1 (negPart_nonneg x)
  rw [← posPart_add_negPart x, map_add]; refine sup_le ?_ ?_
  · calc T x = T (x⁺ - x⁻) := by rw [posPart_sub_negPart]
      _ = T x⁺ + -T x⁻ := by rw [map_sub, sub_eq_add_neg]
      _ ≤ M x⁺ + M x⁻ := add_le_add hp.1 hn.2
  · calc -T x = -(T (x⁺ - x⁻)) := by rw [posPart_sub_negPart]
      _ = -T x⁺ + T x⁻ := by rw [map_sub, neg_sub, sub_eq_add_neg, add_comm]
      _ ≤ M x⁺ + M x⁻ := add_le_add hp.2 hn.1
end ModulusProperties

section JordanDefs
variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [Module ℝ F]
  [ContinuousConstSMul ℝ F]

/-- Positive part `(1 / 2) • (M + T)` associated to an operator `T` and modulus candidate `M`. -/
@[expose] noncomputable def IsOpModulus.posPart (T M : E →L[ℝ] F) : E →L[ℝ] F :=
  (1 / 2 : ℝ) • (M + T)

theorem IsOpModulus.posPart_def (T M : E →L[ℝ] F) :
    IsOpModulus.posPart T M = (1 / 2 : ℝ) • (M + T) := rfl

@[simp, grind =] theorem IsOpModulus.posPart_apply (T M : E →L[ℝ] F) (x : E) :
    IsOpModulus.posPart T M x = (1 / 2 : ℝ) • (M x + T x) := rfl

/-- Negative part `(1 / 2) • (M - T)` associated to an operator `T` and modulus candidate `M`. -/
@[expose] noncomputable def IsOpModulus.negPart (T M : E →L[ℝ] F) : E →L[ℝ] F :=
  (1 / 2 : ℝ) • (M - T)

theorem IsOpModulus.negPart_def (T M : E →L[ℝ] F) :
    IsOpModulus.negPart T M = (1 / 2 : ℝ) • (M - T) := rfl

@[simp, grind =] theorem IsOpModulus.negPart_apply (T M : E →L[ℝ] F) (x : E) :
    IsOpModulus.negPart T M x = (1 / 2 : ℝ) • (M x - T x) := rfl

@[simp] theorem IsOpModulus.posPart_sub_negPart (T M : E →L[ℝ] F) :
    IsOpModulus.posPart T M - IsOpModulus.negPart T M = T := by
  ext x; rw [sub_apply, posPart_apply, negPart_apply, ← smul_sub,
    show M x + T x - (M x - T x) = (2 : ℝ) • T x by rw [two_smul]; abel, smul_smul]; norm_num

@[simp] theorem IsOpModulus.posPart_add_negPart (T M : E →L[ℝ] F) :
    IsOpModulus.posPart T M + IsOpModulus.negPart T M = M := by
  ext x; rw [add_apply, posPart_apply, negPart_apply, ← smul_add,
    show M x + T x + (M x - T x) = (2 : ℝ) • M x by rw [two_smul]; abel, smul_smul]; norm_num
end JordanDefs

section JordanParts
variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
  [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]

/-- When `M` is the operator modulus of `T`, `IsOpModulus.posPart T M` is positive on `E_+`. -/
theorem IsOpModulus.posPart_nonneg {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : 0 ≤ IsOpModulus.posPart T M x := by
  rw [posPart_apply]; exact smul_nonneg (by norm_num) (neg_le_iff_add_nonneg.mp (hM.1 hx).2)

/-- When `M` is the operator modulus of `T`, `IsOpModulus.negPart T M` is positive on `E_+`. -/
theorem IsOpModulus.negPart_nonneg {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : 0 ≤ IsOpModulus.negPart T M x :=
  smul_nonneg (by norm_num) (sub_nonneg.mpr (hM.1 hx).1)

/-- `IsOpModulus.posPart T M` is dominated by `M` on `E_+`. -/
theorem IsOpModulus.posPart_le_modulus {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : IsOpModulus.posPart T M x ≤ M x :=
  (le_add_of_nonneg_right (hM.negPart_nonneg hx)).trans_eq
    (by rw [← add_apply, posPart_add_negPart])

/-- `IsOpModulus.negPart T M` is dominated by `M` on `E_+`. -/
theorem IsOpModulus.negPart_le_modulus {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : IsOpModulus.negPart T M x ≤ M x :=
  (le_add_of_nonneg_left (hM.posPart_nonneg hx)).trans_eq
    (by rw [← add_apply, posPart_add_negPart])

/-- `IsOpModulus.posPart T M` dominates `T` on `E_+`. -/
theorem IsOpModulus.le_posPart {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : T x ≤ IsOpModulus.posPart T M x := by
  have hsum : (2 : ℝ) • T x ≤ M x + T x := by
    rw [two_smul]; exact add_le_add_left (hM.1 hx).1 (T x)
  simpa [posPart_apply, smul_smul] using
    smul_le_smul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- `IsOpModulus.negPart T M` dominates `-T` on `E_+`. -/
theorem IsOpModulus.neg_le_negPart {T M : E →L[ℝ] F} (hM : IsOpModulus T M)
    {x : E} (hx : 0 ≤ x) : -T x ≤ IsOpModulus.negPart T M x := by
  have hsum : (2 : ℝ) • (-T x) ≤ M x - T x := by
    rw [two_smul, sub_eq_add_neg]; exact add_le_add_left (hM.1 hx).2 (-T x)
  simpa [negPart_apply, smul_smul] using
    smul_le_smul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Universal least-upper-bound property (`T ⊔ 0`)** of `IsOpModulus.posPart T M`. -/
theorem IsOpModulus.posPart_le {T M U : E →L[ℝ] F} (hM : IsOpModulus T M)
    (hU : ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ U x ∧ 0 ≤ U x) {x : E} (hx : 0 ≤ x) :
    IsOpModulus.posPart T M x ≤ U x := by
  let W : E →L[ℝ] F := (2 : ℝ) • U - T
  have hW : ∀ ⦃y : E⦄, 0 ≤ y → T y ≤ W y ∧ -T y ≤ W y := fun y hy ↦
    ⟨by change T y ≤ (2 : ℝ) • U y - T y; rw [two_smul, le_sub_iff_add_le]
        exact add_le_add (hU hy).1 (hU hy).1,
     by change -T y ≤ (2 : ℝ) • U y - T y; rw [two_smul, sub_eq_add_neg]
        exact le_add_of_nonneg_left (add_nonneg (hU hy).2 (hU hy).2)⟩
  have hMW : M x + T x ≤ (2 : ℝ) • U x := le_sub_iff_add_le.mp (hM.2 W hW hx)
  simpa [posPart_apply, smul_smul] using
    smul_le_smul_of_nonneg_left hMW (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Universal least-upper-bound property (`(-T) ⊔ 0`)** of `IsOpModulus.negPart T M`. -/
theorem IsOpModulus.negPart_le {T M U : E →L[ℝ] F} (hM : IsOpModulus T M)
    (hU : ∀ ⦃x : E⦄, 0 ≤ x → -T x ≤ U x ∧ 0 ≤ U x) {x : E} (hx : 0 ≤ x) :
    IsOpModulus.negPart T M x ≤ U x := by
  have heq : IsOpModulus.negPart T M = IsOpModulus.posPart (-T) M := by
    ext z; simp [negPart_apply, posPart_apply, sub_eq_add_neg]
  rw [heq]; exact hM.neg.posPart_le hU hx

/-- Every operator admitting an operator modulus `M` is regular (`T = posPart - negPart`). -/
theorem IsOpModulus.isRegularOp {T M : E →L[ℝ] F} (hM : IsOpModulus T M) : IsRegularOp T :=
  ⟨IsOpModulus.posPart T M, IsOpModulus.negPart T M, fun _ hx ↦ hM.posPart_nonneg hx,
    fun _ hx ↦ hM.negPart_nonneg hx, (IsOpModulus.posPart_sub_negPart T M).symm⟩

/-- Every continuous linear operator satisfying `HasModulus` is regular. -/
theorem HasModulus.isRegularOp {T : E →L[ℝ] F} (hT : HasModulus T) : IsRegularOp T :=
  hT.isOpModulus_modulus.isRegularOp
end JordanParts

/-- **Automatic-continuity regularity bridge**: for a real Banach lattice `E` and normed Riesz space
`F`, `T : E →L[ℝ] F` is regular in `E →L[ℝ] F` iff `T.toLinearMap` is regular. -/
theorem isRegularOp_iff_linearMap_isRegular {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {T : E →L[ℝ] F} : IsRegularOp T ↔ PaperLib.LinearMap.IsRegular T.toLinearMap := by
  refine ⟨IsRegularOp.linearMap_isRegular, ?_⟩
  rw [PaperLib.LinearMap.isRegular_iff]; rintro ⟨S₁, S₂, hS⟩
  refine ⟨S₁.toContinuousLinearMapOfCompleteSpace, S₂.toContinuousLinearMapOfCompleteSpace,
    fun _ hx ↦ S₁.map_nonneg hx, fun _ hx ↦ S₂.map_nonneg hx, ?_⟩
  ext x; exact LinearMap.congr_fun hS x

section BanachLatticeDedekindBridges
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- **Order-boundedness regularity bridge**: into a Dedekind-complete normed Riesz space `F`,
`T : E →L[ℝ] F` is regular iff `T.toLinearMap` is order-bounded. -/
theorem isRegularOp_iff_isOrderBounded {T : E →L[ℝ] F} :
    IsRegularOp T ↔ PaperLib.LinearMap.IsOrderBounded T.toLinearMap :=
  isRegularOp_iff_linearMap_isRegular.trans
    PaperLib.LinearMap.isOrderBounded_iff_isRegular.symm

/-- **Existence of operator modulus**: into a Dedekind-complete normed Riesz space `F`, every
regular operator `T : E →L[ℝ] F` out of a Banach lattice `E` admits an operator modulus. -/
theorem HasModulus.of_isRegularOp {T : E →L[ℝ] F} (hT : IsRegularOp T) : HasModulus T := by
  let Tb : OrderBoundedLinearMap ℝ E F := ⟨T.toLinearMap, isRegularOp_iff_isOrderBounded.mp hT⟩
  let M : E →L[ℝ] F :=
    ((|Tb|).toPositiveLinearMap (abs_nonneg Tb)).toContinuousLinearMapOfCompleteSpace
  refine ⟨M, ⟨fun x hx ↦ ⟨OrderBoundedLinearMap.le_iff.mp (le_abs_self Tb) hx,
    OrderBoundedLinearMap.le_iff.mp (neg_le_abs Tb) hx⟩, fun U hU x hx ↦ ?_⟩⟩
  have hU0 : ∀ ⦃y : E⦄, 0 ≤ y → 0 ≤ U y := fun y hy ↦
    (abs_nonneg (T y)).trans (sup_le (hU hy).1 (hU hy).2)
  let Ub : OrderBoundedLinearMap ℝ E F :=
    OrderBoundedLinearMap.ofPositiveLinearMap (PositiveLinearMap.mk₀ U.toLinearMap hU0)
  have hle : |Tb| ≤ Ub := sup_le
    (OrderBoundedLinearMap.le_iff.mpr fun _ hy ↦ (hU hy).1)
    (OrderBoundedLinearMap.le_iff.mpr fun _ hy ↦ (hU hy).2)
  exact OrderBoundedLinearMap.le_iff.mp hle hx

/-- Equivalence between `HasModulus` and `IsRegularOp` into a Dedekind-complete normed Riesz
space. -/
theorem hasModulus_iff_isRegularOp {T : E →L[ℝ] F} : HasModulus T ↔ IsRegularOp T :=
  ⟨HasModulus.isRegularOp, HasModulus.of_isRegularOp⟩
end BanachLatticeDedekindBridges

end ContinuousLinearMap

/-! ### 2. Bundled Regular Operators `RegularOp E F` and the Regular-Norm Banach Lattice -/

/-- Bundled regular continuous `ℝ`-linear operators `𝓛_r(E, F)` from `E` to `F`. -/
structure RegularOp (E F : Type*)
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsTopologicalAddGroup F] [Module ℝ F]
    extends E →L[ℝ] F where
  /-- Decomposition of `toContinuousLinearMap` as a difference of two positive bounded operators. -/
  isRegularOp' : ContinuousLinearMap.IsRegularOp toContinuousLinearMap

/-- Underlying continuous linear map of a bundled `RegularOp`. -/
add_decl_doc RegularOp.toContinuousLinearMap

namespace RegularOp

section Basic
variable {E F G : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsTopologicalAddGroup F] [Module ℝ F]
  [TopologicalSpace G] [AddCommGroup G] [Preorder G] [Module ℝ G]

/-- Function-like coercion for bundled regular operators `RegularOp E F`. -/
instance instFunLike : FunLike (RegularOp E F) E F where
  coe f := f.toContinuousLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `RegularOp E F` is a `ContinuousLinearMapClass`. -/
instance instContinuousLinearMapClass : ContinuousLinearMapClass (RegularOp E F) ℝ E F where
  map_add f := map_add f.toContinuousLinearMap
  map_smulₛₗ f := f.toContinuousLinearMap.map_smul'
  map_continuous f := f.toContinuousLinearMap.cont

/-- Extensionality for bundled regular operators by pointwise evaluation. -/
@[ext] theorem ext {S T : RegularOp E F} (h : ∀ x, S x = T x) : S = T := DFunLike.ext S T h

@[simp, grind =] theorem coe_toContinuousLinearMap (T : RegularOp E F) :
    ⇑T.toContinuousLinearMap = T := rfl

@[simp, grind =] theorem toContinuousLinearMap_apply (T : RegularOp E F) (x : E) :
    T.toContinuousLinearMap x = T x := rfl

@[simp, grind =] theorem coe_mk (T : E →L[ℝ] F) (hT : ContinuousLinearMap.IsRegularOp T) :
    ⇑(mk T hT) = T := rfl

@[simp, grind =] theorem mk_apply (T : E →L[ℝ] F) (hT : ContinuousLinearMap.IsRegularOp T) (x : E) :
    mk T hT x = T x := rfl

@[simp, grind =] theorem toContinuousLinearMap_inj {S T : RegularOp E F} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, congr_arg toContinuousLinearMap⟩

/-- Injectivity of `RegularOp.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : RegularOp E F → E →L[ℝ] F) :=
  fun _ _ ↦ toContinuousLinearMap_inj.mp

/-- Every bundled `RegularOp` satisfies `PaperLib.ContinuousLinearMap.IsRegularOp`. -/
theorem isRegularOp (T : RegularOp E F) :
    ContinuousLinearMap.IsRegularOp T.toContinuousLinearMap := T.isRegularOp'

/-- Construct a bundled `RegularOp E F` from a positive continuous linear operator. -/
@[expose] def ofNonneg (T : E →L[ℝ] F) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : RegularOp E F :=
  ⟨T, .of_nonneg hT⟩

theorem ofNonneg_def (T : E →L[ℝ] F) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    ofNonneg T hT = ⟨T, .of_nonneg hT⟩ := rfl

@[simp, grind =] theorem ofNonneg_apply (T : E →L[ℝ] F) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (x : E) :
    ofNonneg T hT x = T x := rfl

@[simp, grind =] theorem toContinuousLinearMap_ofNonneg (T : E →L[ℝ] F)
    (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : (ofNonneg T hT).toContinuousLinearMap = T := rfl

/-- Zero bundled regular operator. -/
instance instZero : Zero (RegularOp E F) := ⟨⟨0, ContinuousLinearMap.isRegularOp_zero⟩⟩

/-- Pointwise evaluation of `0 : RegularOp E F` is `0`. -/
instance instIsZeroApply : IsZeroApply (RegularOp E F) where

/-- `RegularOp E F` is inhabited by `0`. -/
instance instInhabited : Inhabited (RegularOp E F) := ⟨0⟩

@[simp, grind =] theorem toContinuousLinearMap_zero :
    (0 : RegularOp E F).toContinuousLinearMap = 0 := rfl

/-- Pointwise negation on `RegularOp E F`. -/
instance instNeg : Neg (RegularOp E F) := ⟨fun T ↦ ⟨-T.toContinuousLinearMap, T.isRegularOp'.neg⟩⟩

/-- Pointwise evaluation compatibility for negation on `RegularOp E F`. -/
instance instIsNegApply : IsNegApply (RegularOp E F) where

@[simp, grind =] theorem toContinuousLinearMap_neg (T : RegularOp E F) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl

/-- Real scalar multiplication on `RegularOp E F`. -/
instance instSMul [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] : SMul ℝ (RegularOp E F) :=
  ⟨fun c T ↦ ⟨c • T.toContinuousLinearMap, T.isRegularOp'.smul c⟩⟩

/-- Pointwise evaluation compatibility for `ℝ`-scalar multiplication on `RegularOp E F`. -/
instance instIsSMulApply [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    IsSMulApply ℝ (RegularOp E F) where

@[simp, grind =] theorem toContinuousLinearMap_smul [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    (c : ℝ) (T : RegularOp E F) : (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := rfl

/-- Identity regular operator on `E`. -/
@[expose] def id [IsTopologicalAddGroup E] : RegularOp E E :=
  ⟨_root_.ContinuousLinearMap.id ℝ E, ContinuousLinearMap.isRegularOp_id⟩

theorem id_def [IsTopologicalAddGroup E] :
    RegularOp.id (E := E) =
      ⟨_root_.ContinuousLinearMap.id ℝ E, ContinuousLinearMap.isRegularOp_id⟩ := rfl

@[simp, grind =] theorem id_apply [IsTopologicalAddGroup E] (x : E) : RegularOp.id x = x := rfl

@[simp, grind =] theorem toContinuousLinearMap_id [IsTopologicalAddGroup E] :
    (RegularOp.id : RegularOp E E).toContinuousLinearMap = _root_.ContinuousLinearMap.id ℝ E := rfl

/-- Multiplicative identity `1 := RegularOp.id` on `RegularOp E E`. -/
instance instOne [IsTopologicalAddGroup E] : One (RegularOp E E) := ⟨RegularOp.id⟩

/-- Pointwise identity evaluation compatibility on `RegularOp E E`. -/
instance instIsOneApplyEqSelf [IsTopologicalAddGroup E] : IsOneApplyEqSelf (RegularOp E E) where

theorem one_def [IsTopologicalAddGroup E] : (1 : RegularOp E E) = RegularOp.id := rfl

@[simp, grind =] theorem one_apply [IsTopologicalAddGroup E] (x : E) :
    (1 : RegularOp E E) x = x := rfl

@[simp, grind =] theorem toContinuousLinearMap_one [IsTopologicalAddGroup E] :
    (1 : RegularOp E E).toContinuousLinearMap = _root_.ContinuousLinearMap.id ℝ E := rfl

/-- Composition `S.comp T` of regular operators `S : RegularOp E F` and `T : RegularOp G E`. -/
@[expose] def comp [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    (S : RegularOp E F) (T : RegularOp G E) : RegularOp G F :=
  ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap, S.isRegularOp'.comp T.isRegularOp'⟩

theorem comp_def [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    (S : RegularOp E F) (T : RegularOp G E) :
    S.comp T = ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
      S.isRegularOp'.comp T.isRegularOp'⟩ := rfl

@[simp, grind =] theorem coe_comp [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    (S : RegularOp E F) (T : RegularOp G E) : ⇑(S.comp T) = S ∘ T := rfl

@[simp, grind =] theorem comp_apply [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    (S : RegularOp E F) (T : RegularOp G E) (x : G) : S.comp T x = S (T x) := rfl

@[simp, grind =] theorem toContinuousLinearMap_comp
    [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    (S : RegularOp E F) (T : RegularOp G E) :
    (S.comp T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := rfl
end Basic

section AddCommGroupAndModule
variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
  [IsTopologicalAddGroup F] [Module ℝ F]

/-- Pointwise addition on `RegularOp E F`. -/
instance instAdd : Add (RegularOp E F) :=
  ⟨fun S T ↦ ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    S.isRegularOp'.add T.isRegularOp'⟩⟩

/-- Pointwise evaluation compatibility for addition on `RegularOp E F`. -/
instance instIsAddApply : IsAddApply (RegularOp E F) where

/-- Pointwise subtraction on `RegularOp E F`. -/
instance instSub : Sub (RegularOp E F) :=
  ⟨fun S T ↦ ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    S.isRegularOp'.sub T.isRegularOp'⟩⟩

/-- Pointwise evaluation compatibility for subtraction on `RegularOp E F`. -/
instance instIsSubApply : IsSubApply (RegularOp E F) where

/-- Natural-number scalar multiplication on `RegularOp E F`. -/
instance instSMulNat : SMul ℕ (RegularOp E F) :=
  ⟨fun n T ↦ ⟨n • T.toContinuousLinearMap, T.isRegularOp'.nsmul n⟩⟩

/-- Pointwise evaluation compatibility for `ℕ`-scalar multiplication on `RegularOp E F`. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (RegularOp E F) where

/-- Integer scalar multiplication on `RegularOp E F`. -/
instance instSMulInt : SMul ℤ (RegularOp E F) :=
  ⟨fun z T ↦ ⟨z • T.toContinuousLinearMap, T.isRegularOp'.zsmul z⟩⟩

/-- Pointwise evaluation compatibility for `ℤ`-scalar multiplication on `RegularOp E F`. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (RegularOp E F) where

/-- Additive commutative group structure on `RegularOp E F`. -/
instance instAddCommGroup : AddCommGroup (RegularOp E F) := FunLike.addCommGroup

@[simp, grind =] theorem toContinuousLinearMap_add (S T : RegularOp E F) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := rfl

@[simp, grind =] theorem toContinuousLinearMap_sub (S T : RegularOp E F) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := rfl

@[simp, grind =] theorem toContinuousLinearMap_nsmul (n : ℕ) (T : RegularOp E F) :
    (n • T).toContinuousLinearMap = n • T.toContinuousLinearMap := rfl

@[simp, grind =] theorem toContinuousLinearMap_zsmul (z : ℤ) (T : RegularOp E F) :
    (z • T).toContinuousLinearMap = z • T.toContinuousLinearMap := rfl

@[simp, grind =] theorem toContinuousLinearMap_sum {ι : Type*} (s : Finset ι)
    (f : ι → RegularOp E F) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni, Finset.sum_insert hni, toContinuousLinearMap_add, ih]

/-- Real vector space structure on `RegularOp E F`. -/
instance instModule [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] : Module ℝ (RegularOp E F) :=
  FunLike.module

/-- Underlying `LinearMap` embedding `RegularOp E F →ₗ[ℝ] (E →L[ℝ] F)`. -/
@[expose] def toContinuousLinearMapLM [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    RegularOp E F →ₗ[ℝ] (E →L[ℝ] F) where
  toFun := toContinuousLinearMap
  map_add' := toContinuousLinearMap_add
  map_smul' := toContinuousLinearMap_smul

@[simp, grind =] theorem toContinuousLinearMapLM_apply [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    (T : RegularOp E F) : toContinuousLinearMapLM T = T.toContinuousLinearMap := rfl
end AddCommGroupAndModule

section PartialOrderCone
variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [PartialOrder F] [IsTopologicalAddGroup F] [Module ℝ F]

/-- Explicit cone `PartialOrder` witness on `RegularOp E F`. -/
@[expose, instance_reducible]
def regularPartialOrder : PartialOrder (RegularOp E F) where
  le S T := ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 _ hx := (h1 hx).trans (h2 hx)
  le_antisymm S T h1 h2 := ext fun x ↦ by
    have hp := le_antisymm (h1 (posPart_nonneg x)) (h2 (posPart_nonneg x))
    have hn := le_antisymm (h1 (negPart_nonneg x)) (h2 (negPart_nonneg x))
    rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

/-- Canonical cone `PartialOrder` instance on `RegularOp E F`. -/
instance instPartialOrder : PartialOrder (RegularOp E F) := regularPartialOrder

@[grind =] theorem le_iff {S T : RegularOp E F} : S ≤ T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x := Iff.rfl

@[grind =] theorem nonneg_iff {T : RegularOp E F} : 0 ≤ T ↔ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x := by
  simp only [le_iff, zero_apply]

@[simp] theorem ofNonneg_nonneg (T : E →L[ℝ] F) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    0 ≤ ofNonneg T hT := fun _ hx ↦ hT hx

/-- `1 : RegularOp E E` is nonnegative in the cone order (`0 ≤ 1`). -/
theorem one_nonneg [IsTopologicalAddGroup E] : (0 : RegularOp E E) ≤ 1 := fun _ hx ↦ hx

/-- Every nonnegative `RegularOp` (`0 ≤ T`) is monotone on `E`. -/
theorem monotone_of_nonneg [IsOrderedAddMonoid F] {T : RegularOp E F} (hT : 0 ≤ T) :
    Monotone T := fun _ _ hab ↦ by
  have h := hT (sub_nonneg.mpr hab); rw [zero_apply, map_sub, sub_nonneg] at h; exact h

/-- Translation-invariant ordered additive monoid structure on `RegularOp E F`. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid F] : IsOrderedAddMonoid (RegularOp E F) where
  add_le_add_left _ _ h C _ hx := add_le_add_left (h hx) (C _)

/-- Nonnegative scalar monotonicity on the left on `RegularOp E F`. -/
instance instPosSMulMono [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    PosSMulMono ℝ (RegularOp E F) where
  smul_le_smul_of_nonneg_left _ hc _ _ hST _ hx := smul_le_smul_of_nonneg_left (hST hx) hc

/-- Nonnegative operator monotonicity under scalar ordering on `RegularOp E F`. -/
instance instSMulPosMono [IsOrderedAddMonoid F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F] :
    SMulPosMono ℝ (RegularOp E F) where
  smul_le_smul_of_nonneg_right T hT _ _ hc _ hx := by
    have h := smul_nonneg (sub_nonneg.mpr hc) (hT hx); rwa [sub_smul, sub_nonneg] at h
end PartialOrderCone

section RingAndAlgebra
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Preorder E] [IsOrderedAddMonoid E]
  [IsTopologicalAddGroup E] [Module ℝ E]

/-- Composition multiplication `S * T := S.comp T` on `RegularOp E E`. -/
instance instMul : Mul (RegularOp E E) := ⟨RegularOp.comp⟩

/-- Composition evaluation compatibility `(S * T) x = S (T x)` on `RegularOp E E`. -/
instance instIsMulApplyEqComp : IsMulApplyEqComp (RegularOp E E) where

theorem mul_def (S T : RegularOp E E) : S * T = S.comp T := rfl

@[simp, grind =] theorem mul_apply (S T : RegularOp E E) (x : E) : (S * T) x = S (T x) := rfl

@[simp, grind =] theorem toContinuousLinearMap_mul (S T : RegularOp E E) :
    (S * T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := rfl

/-- Natural-number power operation on `RegularOp E E`. -/
instance instNPow : NPow (RegularOp E E) := ⟨npowRec⟩

/-- Power evaluation compatibility `(T ^ n) x = T^[n] x` on `RegularOp E E`. -/
instance instIsNPowApplyEqIterate : IsNPowApplyEqIterate (RegularOp E E) where
  pow_apply_eq_iterate f n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih (f x)

/-- Natural-number cast `n • 1` on `RegularOp E E`. -/
instance instNatCast : NatCast (RegularOp E E) := ⟨fun n ↦ n • 1⟩

/-- Evaluation compatibility for `NatCast` on `RegularOp E E`. -/
instance instIsNatCastApplyEqSMul : IsNatCastApplyEqSMul (RegularOp E E) where

/-- Integer cast `z • 1` on `RegularOp E E`. -/
instance instIntCast : IntCast (RegularOp E E) := ⟨fun z ↦ z • 1⟩

/-- Evaluation compatibility for `IntCast` on `RegularOp E E`. -/
instance instIsIntCastApplyEqSMul : IsIntCastApplyEqSMul (RegularOp E E) where

/-- Unital associative ring structure on `RegularOp E E` under operator composition. -/
instance instRing : Ring (RegularOp E E) := FunLike.compRing

/-- Real unital associative algebra structure on `RegularOp E E`. -/
instance instAlgebra [ContinuousConstSMul ℝ E] [PosSMulMono ℝ E] : Algebra ℝ (RegularOp E E) :=
  Algebra.ofModule (fun _ _ _ ↦ ext fun _ ↦ rfl) (fun r S T ↦ ext fun x ↦ map_smul S r (T x))
end RingAndAlgebra

section RingOrder
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [IsTopologicalAddGroup E] [Module ℝ E]
/-- Composition of nonnegative regular endomorphisms is nonnegative (`0 ≤ S * T`). -/
theorem mul_nonneg {S T : RegularOp E E} (hS : 0 ≤ S) (hT : 0 ≤ T) : 0 ≤ S * T :=
  fun _ hx ↦ hS (hT hx)
end RingOrder

private lemma opNorm_le_of_nonneg_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {S U : E →L[ℝ] F} (hS : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hSU : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ U x) :
    ‖S‖ ≤ ‖U‖ := by
  have hmono : Monotone S := fun _ _ hab ↦ by
    have h := hS (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at h
  refine S.opNorm_le_bound (norm_nonneg U) fun x ↦ ?_
  have habsS : |S x| ≤ S |x| :=
    sup_le (hmono (le_abs_self x)) (map_neg S x ▸ hmono (neg_le_abs x))
  have h0U : 0 ≤ U |x| := (hS (abs_nonneg x)).trans (hSU (abs_nonneg x))
  have habsU : |S x| ≤ |(U |x|)| :=
    (habsS.trans (hSU (abs_nonneg x))).trans_eq (abs_of_nonneg h0U).symm
  exact (HasSolidNorm.solid habsU).trans ((U.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))

section KantorovichAndNorm
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- Linear isomorphism `RegularOp E F ≃ₗ[ℝ] OrderBoundedLinearMap ℝ E F` via automatic
continuity. -/
@[expose] noncomputable def toOrderBoundedEquiv :
    RegularOp E F ≃ₗ[ℝ] OrderBoundedLinearMap ℝ E F where
  toFun T := ⟨T.toContinuousLinearMap.toLinearMap,
    ContinuousLinearMap.isRegularOp_iff_isOrderBounded.mp T.isRegularOp'⟩
  invFun T :=
    let T₁ := (T⁺.toPositiveLinearMap (posPart_nonneg T)).toContinuousLinearMapOfCompleteSpace
    let T₂ := (T⁻.toPositiveLinearMap (negPart_nonneg T)).toContinuousLinearMapOfCompleteSpace
    ⟨T₁ - T₂, ⟨T₁, T₂, fun _ hx ↦ (posPart_nonneg T) hx, fun _ hx ↦ (negPart_nonneg T) hx, rfl⟩⟩
  map_add' _ _ := OrderBoundedLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := OrderBoundedLinearMap.ext fun _ ↦ rfl
  left_inv S := ext fun x ↦ by
    set Sb : OrderBoundedLinearMap ℝ E F :=
      ⟨S.toContinuousLinearMap.toLinearMap,
        ContinuousLinearMap.isRegularOp_iff_isOrderBounded.mp S.isRegularOp'⟩
    change Sb⁺ x - Sb⁻ x = S x
    exact DFunLike.congr_fun (OrderBoundedLinearMap.posPart_sub_negPart_eq Sb) x
  right_inv T := OrderBoundedLinearMap.ext fun x ↦
    DFunLike.congr_fun (OrderBoundedLinearMap.posPart_sub_negPart_eq T) x

@[simp, grind =] theorem toOrderBoundedEquiv_apply (T : RegularOp E F) (x : E) :
    toOrderBoundedEquiv T x = T x := rfl

@[simp, grind =] theorem toLinearMap_toOrderBoundedEquiv (T : RegularOp E F) :
    (toOrderBoundedEquiv T).toLinearMap = T.toContinuousLinearMap.toLinearMap := rfl

@[simp, grind =] theorem toOrderBoundedEquiv_symm_apply (T : OrderBoundedLinearMap ℝ E F) (x : E) :
    toOrderBoundedEquiv.symm T x = T x :=
  DFunLike.congr_fun (toOrderBoundedEquiv.apply_symm_apply T) x

@[simp, grind =] theorem toOrderBoundedEquiv_le_iff {S T : RegularOp E F} :
    toOrderBoundedEquiv S ≤ toOrderBoundedEquiv T ↔ S ≤ T := Iff.rfl

/-- Order isomorphism `RegularOp E F ≃o OrderBoundedLinearMap ℝ E F`. -/
@[expose] noncomputable def toOrderBoundedOrderIso :
    RegularOp E F ≃o OrderBoundedLinearMap ℝ E F where
  toEquiv := toOrderBoundedEquiv.toEquiv
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem toOrderBoundedOrderIso_apply (T : RegularOp E F) :
    toOrderBoundedOrderIso T = toOrderBoundedEquiv T := rfl

@[simp, grind =] theorem toOrderBoundedOrderIso_symm_apply (T : OrderBoundedLinearMap ℝ E F) :
    toOrderBoundedOrderIso.symm T = toOrderBoundedEquiv.symm T := rfl

/-- Explicit Riesz–Kantorovich `Lattice` witness on `RegularOp E F`. -/
@[expose, instance_reducible]
noncomputable def regularLattice : Lattice (RegularOp E F) where
  toPartialOrder := instPartialOrder
  sup S T := toOrderBoundedOrderIso.symm (toOrderBoundedOrderIso S ⊔ toOrderBoundedOrderIso T)
  le_sup_left _ _ := toOrderBoundedOrderIso.le_symm_apply.mpr le_sup_left
  le_sup_right _ _ := toOrderBoundedOrderIso.le_symm_apply.mpr le_sup_right
  sup_le _ _ _ hSU hTU := toOrderBoundedOrderIso.symm_apply_le.mpr <|
    sup_le (toOrderBoundedOrderIso.map_rel_iff.mpr hSU)
      (toOrderBoundedOrderIso.map_rel_iff.mpr hTU)
  inf S T := toOrderBoundedOrderIso.symm (toOrderBoundedOrderIso S ⊓ toOrderBoundedOrderIso T)
  inf_le_left _ _ := toOrderBoundedOrderIso.symm_apply_le.mpr inf_le_left
  inf_le_right _ _ := toOrderBoundedOrderIso.symm_apply_le.mpr inf_le_right
  le_inf _ _ _ hUS hUT := toOrderBoundedOrderIso.le_symm_apply.mpr <|
    le_inf (toOrderBoundedOrderIso.map_rel_iff.mpr hUS)
      (toOrderBoundedOrderIso.map_rel_iff.mpr hUT)

/-- Canonical Riesz–Kantorovich `Lattice` instance on `RegularOp E F`. -/
noncomputable instance instLattice : Lattice (RegularOp E F) := regularLattice

/-- **Dedekind completeness of `RegularOp E F`**: explicit `ConditionallyCompleteLattice` witness
on `RegularOp E F` transported along `RegularOp.toOrderBoundedOrderIso`. -/
@[expose, instance_reducible]
noncomputable def regularConditionallyCompleteLattice :
    ConditionallyCompleteLattice (RegularOp E F) where
  toLattice := instLattice
  sSup 𝒜 := toOrderBoundedOrderIso.symm (sSup (toOrderBoundedOrderIso '' 𝒜))
  sInf 𝒜 := toOrderBoundedOrderIso.symm (sInf (toOrderBoundedOrderIso '' 𝒜))
  isLUB_sSup_of_isLUB _ _ h :=
    toOrderBoundedOrderIso.isLUB_image.mp (toOrderBoundedOrderIso.isLUB_image'.mpr h).isLUB_sSup
  isGLB_sInf_of_isGLB _ _ h :=
    toOrderBoundedOrderIso.isGLB_image.mp (toOrderBoundedOrderIso.isGLB_image'.mpr h).isGLB_sInf
  exists_isLUB_of_nonempty_bddAbove _ hne hbdd :=
    ⟨_, toOrderBoundedOrderIso.isLUB_image.mp <|
      isLUB_csSup (hne.image _) (toOrderBoundedOrderIso.bddAbove_image.mpr hbdd)⟩
  exists_isGLB_of_nonempty_bddBelow _ hne hbdd :=
    ⟨_, toOrderBoundedOrderIso.isGLB_image.mp <|
      isGLB_csInf (hne.image _) (toOrderBoundedOrderIso.bddBelow_image.mpr hbdd)⟩

/-- Canonical Dedekind-complete (`ConditionallyCompleteLattice`) instance on `RegularOp E F`. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (RegularOp E F) := regularConditionallyCompleteLattice

@[simp] theorem toOrderBoundedEquiv_sup (S T : RegularOp E F) :
    toOrderBoundedEquiv (S ⊔ T) = toOrderBoundedEquiv S ⊔ toOrderBoundedEquiv T :=
  toOrderBoundedOrderIso.map_sup S T

@[simp] theorem toOrderBoundedEquiv_inf (S T : RegularOp E F) :
    toOrderBoundedEquiv (S ⊓ T) = toOrderBoundedEquiv S ⊓ toOrderBoundedEquiv T :=
  toOrderBoundedOrderIso.map_inf S T

@[simp] theorem toOrderBoundedEquiv_posPart (T : RegularOp E F) :
    toOrderBoundedEquiv T⁺ = (toOrderBoundedEquiv T)⁺ := by
  rw [posPart_def, posPart_def, toOrderBoundedEquiv_sup, map_zero]

@[simp] theorem toOrderBoundedEquiv_negPart (T : RegularOp E F) :
    toOrderBoundedEquiv T⁻ = (toOrderBoundedEquiv T)⁻ := by
  rw [negPart_def, negPart_def, toOrderBoundedEquiv_sup, map_neg, map_zero]

@[simp] theorem toOrderBoundedEquiv_abs (T : RegularOp E F) :
    toOrderBoundedEquiv |T| = |toOrderBoundedEquiv T| := by
  rw [abs, abs, toOrderBoundedEquiv_sup, map_neg]

private lemma posPart_le_abs' (T : RegularOp E F) : T⁺ ≤ |T| := by
  rw [posPart_def]; exact sup_le (le_abs_self T) (abs_nonneg T)

private lemma negPart_le_abs' (T : RegularOp E F) : T⁻ ≤ |T| := by
  rw [negPart_def]; exact sup_le (neg_le_abs T) (abs_nonneg T)

/-- **Modulus domination on `RegularOp E F`**: `|T x| ≤ |T| |x|` for all `T` and `x`. -/
theorem abs_apply_le_abs_abs (T : RegularOp E F) (x : E) : |T x| ≤ |T| |x| := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_abs] using
    OrderBoundedLinearMap.abs_apply_le_abs_abs (toOrderBoundedEquiv T) x

/-- **Kantorovich modulus evaluation formula**: `|T| x = sSup ((fun y ↦ |T y|) '' {y | |y| ≤ x})`
for `0 ≤ x`. -/
theorem abs_apply_of_nonneg (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    |T| x = sSup ((fun y ↦ |T y|) '' {y : E | |y| ≤ x}) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_abs] using
    OrderBoundedLinearMap.abs_apply_of_nonneg (toOrderBoundedEquiv T) hx

/-- Least-upper-bound characterization of `T⁺ x` over `T '' Set.Icc 0 x` for `0 ≤ x`. -/
theorem isLUB_posPart_apply (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    IsLUB (T '' Set.Icc 0 x) (T⁺ x) := by
  have himg : (toOrderBoundedEquiv T) '' Set.Icc 0 x = T '' Set.Icc 0 x := by
    ext w; simp only [mem_image, toOrderBoundedEquiv_apply]
  rw [← himg, ← toOrderBoundedEquiv_apply (T⁺) x, toOrderBoundedEquiv_posPart]
  exact OrderBoundedLinearMap.isLUB_posPart_apply (toOrderBoundedEquiv T) hx

/-- **Riesz–Kantorovich positive-part formula**: `T⁺ x = sSup (T '' Set.Icc 0 x)` for `0 ≤ x`. -/
theorem posPart_apply_of_nonneg (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    T⁺ x = sSup (T '' Set.Icc 0 x) := by
  have himg : (toOrderBoundedEquiv T) '' Set.Icc 0 x = T '' Set.Icc 0 x := by
    ext w; simp only [mem_image, toOrderBoundedEquiv_apply]
  rw [← himg, ← toOrderBoundedEquiv_apply (T⁺) x, toOrderBoundedEquiv_posPart]
  exact OrderBoundedLinearMap.posPart_apply_of_nonneg (toOrderBoundedEquiv T) hx

/-- Least-upper-bound characterization of `T⁻ x` over `(fun y ↦ -T y) '' Set.Icc 0 x`. -/
theorem isLUB_negPart_apply (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ -T y) '' Set.Icc 0 x) (T⁻ x) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_negPart] using
    OrderBoundedLinearMap.isLUB_negPart_apply (toOrderBoundedEquiv T) hx

/-- **Riesz–Kantorovich negative-part formula** for `0 ≤ x`. -/
theorem negPart_apply_of_nonneg (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    T⁻ x = sSup ((fun y ↦ -T y) '' Set.Icc 0 x) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_negPart] using
    OrderBoundedLinearMap.negPart_apply_of_nonneg (toOrderBoundedEquiv T) hx

/-- Least-upper-bound characterization of `|T| x` over `{|T y| | |y| ≤ x}` for `0 ≤ x`. -/
theorem isLUB_abs_apply (T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun y ↦ |T y|) '' {y : E | |y| ≤ x}) (|T| x) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_abs] using
    OrderBoundedLinearMap.isLUB_abs_apply (toOrderBoundedEquiv T) hx

/-- Least-upper-bound characterization of `(S ⊔ T) x` over decompositions `y + z = x`. -/
theorem isLUB_sup_apply (S T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    IsLUB {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊔ T) x) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_sup] using
    OrderBoundedLinearMap.isLUB_sup_apply (toOrderBoundedEquiv S) (toOrderBoundedEquiv T) hx

/-- **Riesz–Kantorovich join formula** for `(S ⊔ T) x` on `0 ≤ x`. -/
theorem sup_apply_of_nonneg (S T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    (S ⊔ T) x = sSup {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_sup] using
    OrderBoundedLinearMap.sup_apply_of_nonneg (toOrderBoundedEquiv S) (toOrderBoundedEquiv T) hx

/-- Greatest-lower-bound characterization of `(S ⊓ T) x` over decompositions `y + z = x`. -/
theorem isGLB_inf_apply (S T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    IsGLB {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} ((S ⊓ T) x) := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_inf] using
    OrderBoundedLinearMap.isGLB_inf_apply (toOrderBoundedEquiv S) (toOrderBoundedEquiv T) hx

/-- **Riesz–Kantorovich meet formula** for `(S ⊓ T) x` on `0 ≤ x`. -/
theorem inf_apply_of_nonneg (S T : RegularOp E F) {x : E} (hx : 0 ≤ x) :
    (S ⊓ T) x = sInf {w : F | ∃ y z : E, 0 ≤ y ∧ 0 ≤ z ∧ y + z = x ∧ S y + T z = w} := by
  simpa only [← toOrderBoundedEquiv_apply, toOrderBoundedEquiv_inf] using
    OrderBoundedLinearMap.inf_apply_of_nonneg (toOrderBoundedEquiv S) (toOrderBoundedEquiv T) hx

/-- **Upward-directed supremum evaluation (`IsLUB` form)** on `RegularOp E F`. -/
theorem isLUB_csSup_apply_directed {𝒜 : Set (RegularOp E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : E} (hx : 0 ≤ x) :
    IsLUB ((fun T : RegularOp E F ↦ T x) '' 𝒜) ((sSup 𝒜) x) := by
  have hdir' : DirectedOn (· ≤ ·) (toOrderBoundedOrderIso '' 𝒜) := by
    rintro _ ⟨T₁, h1, rfl⟩ _ ⟨T₂, h2, rfl⟩; obtain ⟨T₃, h3, h13, h23⟩ := hdir T₁ h1 T₂ h2
    exact ⟨toOrderBoundedOrderIso T₃, ⟨T₃, h3, rfl⟩,
      toOrderBoundedOrderIso.monotone h13, toOrderBoundedOrderIso.monotone h23⟩
  have himg : (fun L : OrderBoundedLinearMap ℝ E F ↦ L x) '' (toOrderBoundedOrderIso '' 𝒜) =
      (fun T : RegularOp E F ↦ T x) '' 𝒜 := by
    ext w; simp only [mem_image, exists_exists_and_eq_and, toOrderBoundedOrderIso_apply,
      toOrderBoundedEquiv_apply]
  rw [show (sSup 𝒜) x = (sSup (toOrderBoundedOrderIso '' 𝒜)) x from
    toOrderBoundedEquiv_symm_apply _ x, ← himg]
  exact OrderBoundedLinearMap.isLUB_csSup_apply_directed
    (hne.image _) (toOrderBoundedOrderIso.monotone.map_bddAbove hbdd) hdir' hx

/-- **Upward-directed supremum evaluation (`sSup` form)** on `RegularOp E F`. -/
theorem csSup_apply_of_directed {𝒜 : Set (RegularOp E F)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : E} (hx : 0 ≤ x) :
    (sSup 𝒜) x = sSup ((fun T : RegularOp E F ↦ T x) '' 𝒜) :=
  (isLUB_csSup_apply_directed hne hbdd hdir hx).sSup_eq.symm

/-- `(|T| : RegularOp E F).toContinuousLinearMap` is the operator modulus of `T` in `E →L[ℝ] F`. -/
theorem isOpModulus_abs (T : RegularOp E F) :
    ContinuousLinearMap.IsOpModulus T.toContinuousLinearMap
      (|T| : RegularOp E F).toContinuousLinearMap := by
  refine ⟨fun x hx ↦ ⟨(le_abs_self T) hx, (neg_le_abs T) hx⟩, fun U hU x hx ↦ ?_⟩
  have hU0 : ∀ ⦃y : E⦄, 0 ≤ y → 0 ≤ U y := fun y hy ↦
    (abs_nonneg (T y)).trans (sup_le (hU hy).1 (hU hy).2)
  exact (sup_le (fun _ hy ↦ (hU hy).1) (fun _ hy ↦ (hU hy).2) : |T| ≤ ofNonneg U hU0) hx

/-- Uniqueness bridge: `IsOpModulus T.toContinuousLinearMap M → (|T|).toContinuousLinearMap = M`. -/
theorem toContinuousLinearMap_abs_eq_of_isOpModulus {T : RegularOp E F} {M : E →L[ℝ] F}
    (hM : ContinuousLinearMap.IsOpModulus T.toContinuousLinearMap M) :
    (|T| : RegularOp E F).toContinuousLinearMap = M := (isOpModulus_abs T).eq hM

@[simp] theorem toContinuousLinearMap_abs (T : RegularOp E F) :
    (|T| : RegularOp E F).toContinuousLinearMap =
      (ContinuousLinearMap.HasModulus.of_isRegularOp T.isRegularOp').modulus :=
  toContinuousLinearMap_abs_eq_of_isOpModulus
    (ContinuousLinearMap.HasModulus.of_isRegularOp T.isRegularOp').isOpModulus_modulus

/-! #### The Regular Norm `‖T‖ = ‖|T|‖` -/

/-- The *regular norm* `‖T‖_r := ‖(|T| : RegularOp E F).toContinuousLinearMap‖` on
`RegularOp E F`. -/
noncomputable instance instNorm : Norm (RegularOp E F) :=
  ⟨fun T ↦ ‖(|T| : RegularOp E F).toContinuousLinearMap‖⟩

theorem norm_def (T : RegularOp E F) :
    ‖T‖ = ‖(|T| : RegularOp E F).toContinuousLinearMap‖ := rfl

/-- **Operator-norm domination (`‖T‖_{op} ≤ ‖T‖_r`)**: `‖T.toContinuousLinearMap‖ ≤ ‖T‖`. -/
theorem norm_toContinuousLinearMap_le (T : RegularOp E F) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ := by
  refine T.toContinuousLinearMap.opNorm_le_bound
    (norm_nonneg (|T| : RegularOp E F).toContinuousLinearMap) fun x ↦ ?_
  have h0 : 0 ≤ (|T| : RegularOp E F) |x| := (abs_nonneg T) (abs_nonneg x)
  have habs : |T x| ≤ |((|T| : RegularOp E F) |x|)| :=
    (abs_apply_le_abs_abs T x).trans_eq (abs_of_nonneg h0).symm
  exact (HasSolidNorm.solid habs).trans
    (((|T| : RegularOp E F).toContinuousLinearMap.le_opNorm |x|).trans_eq
      (by rw [norm_abs_eq_norm, ← norm_def]))

/-- On nonnegative regular operators (`0 ≤ T`), `‖T‖ = ‖T.toContinuousLinearMap‖`. -/
theorem norm_eq_opNorm_of_nonneg {T : RegularOp E F} (hT : 0 ≤ T) :
    ‖T‖ = ‖T.toContinuousLinearMap‖ := by rw [norm_def, abs_of_nonneg hT]

/-- `SeminormedAddCommGroup` structure on `RegularOp E F` under the regular norm. -/
noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (RegularOp E F) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [norm_def, abs_zero, toContinuousLinearMap_zero, norm_zero]
      add_le' := by
        intro S T; exact (opNorm_le_of_nonneg_of_le (fun _ hx ↦ (abs_nonneg (S + T)) hx)
          (fun _ hx ↦ (abs_add_le S T) hx)).trans (norm_add_le _ _)
      neg' := fun T ↦ by rw [norm_def, norm_def, abs_neg] }

/-- `NormedAddCommGroup` structure on `RegularOp E F` under the regular norm `‖T‖ = ‖|T|‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RegularOp E F) :=
  NormedAddCommGroup.ofSeparation fun T h ↦
    toContinuousLinearMap_inj.mp (norm_le_zero_iff.mp (h ▸ norm_toContinuousLinearMap_le T))

private lemma abs_smul_regularOp (c : ℝ) (T : RegularOp E F) : |c • T| = |c| • |T| := by
  have hnonneg {r : ℝ} (hr : 0 ≤ r) (U : RegularOp E F) : |r • U| = r • |U| := by
    rcases hr.eq_or_lt with rfl | hpos
    · simp
    · change (r • U) ⊔ -(r • U) = r • (U ⊔ -U)
      rw [← smul_neg]; exact ((OrderIso.smulRight hpos).map_sup U (-U)).symm
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hnonneg hc T]
  · calc |c • T| = |-((-c) • T)| := by rw [neg_smul, neg_neg]
      _ = |(-c) • T| := abs_neg _
      _ = (-c) • |T| := hnonneg (neg_nonneg.mpr hc) T
      _ = |c| • |T| := by rw [abs_of_nonpos hc]

/-- Normed `ℝ`-vector space structure on `RegularOp E F` under the regular norm. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (RegularOp E F) where
  norm_smul_le c T := by
    rw [norm_def, abs_smul_regularOp, toContinuousLinearMap_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← norm_def]

/-- **Solidness of the regular norm**: `|S| ≤ |T| → ‖S‖ ≤ ‖T‖` in `RegularOp E F`. -/
instance instHasSolidNorm : HasSolidNorm (RegularOp E F) where
  solid S _ h := opNorm_le_of_nonneg_of_le (fun _ hx ↦ (abs_nonneg S) hx) fun _ hx ↦ h hx

/-- Contractive continuous linear inclusion `RegularOp E F →L[ℝ] (E →L[ℝ] F)`. -/
@[expose] noncomputable def toContinuousLinearMapCLM : RegularOp E F →L[ℝ] (E →L[ℝ] F) :=
  toContinuousLinearMapLM.mkContinuous 1 fun T ↦ by
    rw [one_mul]; exact norm_toContinuousLinearMap_le T

@[simp, grind =] theorem toContinuousLinearMapCLM_apply (T : RegularOp E F) :
    toContinuousLinearMapCLM T = T.toContinuousLinearMap := rfl

section CompleteSpace
variable [CompleteSpace F]

/-- **Banach-lattice completeness of `RegularOp E F`** under the regular norm `‖T‖ = ‖|T|‖`. -/
instance instCompleteSpace : CompleteSpace (RegularOp E F) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  let uPos : ℕ → E →L[ℝ] F := fun k ↦ ((u k)⁺).toContinuousLinearMap
  let uNeg : ℕ → E →L[ℝ] F := fun k ↦ ((u k)⁻).toContinuousLinearMap
  let m : ℕ → E →L[ℝ] F := fun k ↦ (|u k|).toContinuousLinearMap
  have huPos_le (k : ℕ) : ‖uPos k‖ ≤ ‖u k‖ := by
    rw [← norm_eq_opNorm_of_nonneg (posPart_nonneg (u k)), ← norm_abs_eq_norm (u k)]
    exact norm_le_norm_of_nonneg_of_le (posPart_nonneg (u k)) (posPart_le_abs' (u k))
  have huNeg_le (k : ℕ) : ‖uNeg k‖ ≤ ‖u k‖ := by
    rw [← norm_eq_opNorm_of_nonneg (negPart_nonneg (u k)), ← norm_abs_eq_norm (u k)]
    exact norm_le_norm_of_nonneg_of_le (negPart_nonneg (u k)) (negPart_le_abs' (u k))
  have hsum_pos : Summable uPos := .of_norm_bounded hu huPos_le
  have hsum_neg : Summable uNeg := .of_norm_bounded hu huNeg_le
  have hsum_m : Summable m := .of_norm_bounded hu fun _ ↦ le_rfl
  have htsum_nonneg {f : ℕ → E →L[ℝ] F} (hf : Summable f)
      (hf0 : ∀ k, ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f k x) :
      ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ (∑' k, f k) x := fun x hx ↦
    isClosed_nonneg.mem_of_tendsto
      (hf.hasSum.map (_root_.ContinuousLinearMap.apply ℝ F x)
        (_root_.ContinuousLinearMap.apply ℝ F x).cont).tendsto_sum_nat
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 k hx)
  let P : E →L[ℝ] F := ∑' k, uPos k; let N : E →L[ℝ] F := ∑' k, uNeg k
  have hP0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ P x :=
    htsum_nonneg hsum_pos fun k _ hx ↦ (posPart_nonneg (u k)) hx
  have hN0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ N x :=
    htsum_nonneg hsum_neg fun k _ hx ↦ (negPart_nonneg (u k)) hx
  let T : RegularOp E F := ⟨P - N, ⟨P, N, hP0, hN0, rfl⟩⟩
  refine ⟨T, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hbound (n : ℕ) : ‖∑ i ∈ range n, u i - T‖ ≤ ∑' k, ‖u (k + n)‖ := by
    rw [norm_sub_rev]; let Mn : E →L[ℝ] F := ∑' k, m (k + n)
    have hMn_sum : Summable fun k ↦ m (k + n) := (summable_nat_add_iff n).mpr hsum_m
    have hMn0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ Mn x :=
      htsum_nonneg hMn_sum fun k _ hx ↦ (abs_nonneg (u (k + n))) hx
    have htail_le (x : E) (hx : 0 ≤ x) :
        (T - ∑ i ∈ range n, u i) x ≤ Mn x ∧ -(T - ∑ i ∈ range n, u i) x ≤ Mn x := by
      have hp_eval := ((summable_nat_add_iff n).mpr hsum_pos).hasSum.map
        (_root_.ContinuousLinearMap.apply ℝ F x) (_root_.ContinuousLinearMap.apply ℝ F x).cont
      have hn_eval := ((summable_nat_add_iff n).mpr hsum_neg).hasSum.map
        (_root_.ContinuousLinearMap.apply ℝ F x) (_root_.ContinuousLinearMap.apply ℝ F x).cont
      have hm_eval := hMn_sum.hasSum.map
        (_root_.ContinuousLinearMap.apply ℝ F x) (_root_.ContinuousLinearMap.apply ℝ F x).cont
      have hdiff_eq : (T - ∑ i ∈ range n, u i) x =
          (∑' k, uPos (k + n)) x - (∑' k, uNeg (k + n)) x := by
        have hu_sum : (∑ i ∈ range n, u i).toContinuousLinearMap =
            ∑ i ∈ range n, uPos i - ∑ i ∈ range n, uNeg i := by
          rw [toContinuousLinearMap_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (u i).toContinuousLinearMap = ((u i)⁺ - (u i)⁻).toContinuousLinearMap
          rw [posPart_sub_negPart]
        change (P - N - (∑ i ∈ range n, u i).toContinuousLinearMap) x = _
        dsimp only [P, N]
        rw [hu_sum, ← hsum_pos.sum_add_tsum_nat_add n, ← hsum_neg.sum_add_tsum_nat_add n]
        simp only [sub_apply, add_apply]; abel
      have hp_le_m : (∑' k, uPos (k + n)) x ≤ Mn x :=
        le_of_tendsto_of_tendsto hp_eval.tendsto_sum_nat hm_eval.tendsto_sum_nat
          (Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦
            le_iff.mp (posPart_le_abs' (u (k + n))) hx)
      have hn_le_m : (∑' k, uNeg (k + n)) x ≤ Mn x :=
        le_of_tendsto_of_tendsto hn_eval.tendsto_sum_nat hm_eval.tendsto_sum_nat
          (Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦
            le_iff.mp (negPart_le_abs' (u (k + n))) hx)
      have hp_tail0 : 0 ≤ (∑' k, uPos (k + n)) x :=
        htsum_nonneg ((summable_nat_add_iff n).mpr hsum_pos)
          (fun k _ hy ↦ (posPart_nonneg (u (k + n))) hy) hx
      have hn_tail0 : 0 ≤ (∑' k, uNeg (k + n)) x :=
        htsum_nonneg ((summable_nat_add_iff n).mpr hsum_neg)
          (fun k _ hy ↦ (negPart_nonneg (u (k + n))) hy) hx
      rw [hdiff_eq, neg_sub]
      exact ⟨(sub_le_self _ hn_tail0).trans hp_le_m, (sub_le_self _ hp_tail0).trans hn_le_m⟩
    have habs_le : |T - ∑ i ∈ range n, u i| ≤ ofNonneg Mn hMn0 :=
      sup_le (fun x hx ↦ (htail_le x hx).1) (fun x hx ↦ (htail_le x hx).2)
    calc ‖T - ∑ i ∈ range n, u i‖
        ≤ ‖ofNonneg Mn hMn0‖ := HasSolidNorm.solid
          (habs_le.trans_eq (abs_of_nonneg (ofNonneg_nonneg Mn hMn0)).symm)
      _ = ‖Mn‖ := norm_eq_opNorm_of_nonneg (ofNonneg_nonneg Mn hMn0)
      _ ≤ ∑' k, ‖m (k + n)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff n).mpr hu)
      _ = ∑' k, ‖u (k + n)‖ := rfl
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_sum_nat_add fun k ↦ ‖u k‖)
end CompleteSpace
end KantorovichAndNorm

/-! ### 3. Composition Submultiplicativity and Unital Banach Algebra `RegularOp E E` -/

section CompNorm
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ConditionallyCompleteLattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G]
  [PosSMulMono ℝ G] [HasSolidNorm G] [CompleteSpace G]

/-- **Modulus submultiplicativity under composition**: `|S.comp T| ≤ |S|.comp |T|`. -/
theorem abs_comp_le (S : RegularOp E F) (T : RegularOp G E) : |S.comp T| ≤ (|S|).comp |T| := by
  have hbound : ∀ ⦃x : G⦄, 0 ≤ x → |(S.comp T) x| ≤ ((|S|).comp |T|) x := fun x hx ↦
    calc |S (T x)| ≤ |S| |T x| := abs_apply_le_abs_abs S (T x)
      _ ≤ |S| (|T| |x|) := monotone_of_nonneg (abs_nonneg S) (abs_apply_le_abs_abs T x)
      _ = ((|S|).comp |T|) x := by rw [abs_of_nonneg hx, comp_apply]
  exact sup_le (fun _ hx ↦ (le_abs_self _).trans (hbound hx))
    (fun _ hx ↦ (neg_le_abs _).trans (hbound hx))

/-- **Regular-norm submultiplicativity under composition**: `‖S.comp T‖ ≤ ‖S‖ * ‖T‖`. -/
theorem norm_comp_le (S : RegularOp E F) (T : RegularOp G E) : ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  have h0 : 0 ≤ (|S|).comp |T| := fun _ hx ↦ (abs_nonneg S) ((abs_nonneg T) hx)
  calc ‖S.comp T‖
      ≤ ‖(|S|).comp |T|‖ :=
        HasSolidNorm.solid ((abs_comp_le S T).trans_eq (abs_of_nonneg h0).symm)
    _ = ‖((|S|).comp |T|).toContinuousLinearMap‖ := norm_eq_opNorm_of_nonneg h0
    _ ≤ ‖(|S|).toContinuousLinearMap‖ * ‖(|T|).toContinuousLinearMap‖ :=
        _root_.ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖S‖ * ‖T‖ := rfl
end CompNorm

section BanachAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ConditionallyCompleteLattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

@[simp] theorem abs_one : |(1 : RegularOp E E)| = 1 := abs_of_nonneg one_nonneg

/-- **Modulus submultiplicativity**: `|S * T| ≤ |S| * |T|` in `RegularOp E E`. -/
theorem abs_mul_le (S T : RegularOp E E) : |S * T| ≤ |S| * |T| := abs_comp_le S T

/-- **Regular-norm submultiplicativity**: `‖S * T‖ ≤ ‖S‖ * ‖T‖` in `RegularOp E E`. -/
theorem norm_mul_le (S T : RegularOp E E) : ‖S * T‖ ≤ ‖S‖ * ‖T‖ := norm_comp_le S T

/-- The regular norm of `1 : RegularOp E E` satisfies `‖(1 : RegularOp E E)‖ ≤ 1`. -/
theorem norm_one_le : ‖(1 : RegularOp E E)‖ ≤ 1 := by
  rw [norm_def, abs_one, toContinuousLinearMap_one]; exact _root_.ContinuousLinearMap.norm_id_le

/-- `SeminormedRing` structure on `RegularOp E E` under composition and the regular norm. -/
noncomputable instance instSeminormedRing : SeminormedRing (RegularOp E E) :=
  { instSeminormedAddCommGroup, instRing with norm_mul_le := norm_mul_le }

/-- **Unital Banach-ring structure (`NormedRing`)** on `RegularOp E E`. -/
noncomputable instance instNormedRing : NormedRing (RegularOp E E) :=
  { instNormedAddCommGroup, instSeminormedRing with }

/-- On a nontrivial Dedekind-complete real Banach lattice `E`, `‖(1 : RegularOp E E)‖ = 1`. -/
theorem norm_one [Nontrivial E] : ‖(1 : RegularOp E E)‖ = 1 := by
  rw [norm_def, abs_one, toContinuousLinearMap_one]; exact _root_.ContinuousLinearMap.norm_id

/-- `NormOneClass` instance on `RegularOp E E` when `E` is nontrivial. -/
noncomputable instance instNormOneClass [Nontrivial E] : NormOneClass (RegularOp E E) := ⟨norm_one⟩

/-- **Unital Banach-algebra structure (`NormedAlgebra ℝ`)** on `RegularOp E E`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ (RegularOp E E) where
  toAlgebra := instAlgebra
  norm_smul_le := norm_smul_le
end BanachAlgebra

/-! ### 4. Regular-Norm Completeness of Dominated Ideals `RegularOp.inIdeal` -/

section DominatedIdealSubmodule
variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
  [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]

/-- Given `P : Submodule ℝ (E →L[ℝ] F)`, `RegularOp.inIdeal P` is the subspace
`r-𝒫(E, F) ≤ RegularOp E F` of regular operators `T = T₁ - T₂` with positive `T₁, T₂ ∈ P`. -/
@[expose] def inIdeal (P : Submodule ℝ (E →L[ℝ] F)) : Submodule ℝ (RegularOp E F) where
  carrier := {T | ∃ T₁ ∈ P, ∃ T₂ ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧
    (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧ T.toContinuousLinearMap = T₁ - T₂}
  zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    (sub_zero 0).symm⟩
  add_mem' := by
    rintro S T ⟨S₁, hS₁, S₂, hS₂, hS₁0, hS₂0, hS⟩ ⟨T₁, hT₁, T₂, hT₂, hT₁0, hT₂0, hT⟩
    exact ⟨S₁ + T₁, P.add_mem hS₁ hT₁, S₂ + T₂, P.add_mem hS₂ hT₂,
      fun _ hx ↦ add_nonneg (hS₁0 hx) (hT₁0 hx), fun _ hx ↦ add_nonneg (hS₂0 hx) (hT₂0 hx),
      by rw [toContinuousLinearMap_add, hS, hT]; abel⟩
  smul_mem' := by
    rintro c T ⟨T₁, hT₁, T₂, hT₂, hT₁0, hT₂0, hT⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨c • T₁, P.smul_mem c hT₁, c • T₂, P.smul_mem c hT₂,
        fun _ hx ↦ smul_nonneg hc (hT₁0 hx), fun _ hx ↦ smul_nonneg hc (hT₂0 hx),
        by rw [toContinuousLinearMap_smul, hT, smul_sub]⟩
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨(-c) • T₂, P.smul_mem (-c) hT₂, (-c) • T₁, P.smul_mem (-c) hT₁,
        fun _ hx ↦ smul_nonneg hnc (hT₂0 hx), fun _ hx ↦ smul_nonneg hnc (hT₁0 hx), ?_⟩
      rw [toContinuousLinearMap_smul, hT, smul_sub, neg_smul, neg_smul, sub_neg_eq_add,
        sub_eq_add_neg, add_comm]

theorem inIdeal_def (P : Submodule ℝ (E →L[ℝ] F)) :
    (inIdeal P : Set (RegularOp E F)) =
      {T | ∃ T₁ ∈ P, ∃ T₂ ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧
        (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧ T.toContinuousLinearMap = T₁ - T₂} := rfl

@[grind =] theorem mem_inIdeal_iff {P : Submodule ℝ (E →L[ℝ] F)} {T : RegularOp E F} :
    T ∈ inIdeal P ↔ ∃ T₁ ∈ P, ∃ T₂ ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧
      (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧ T.toContinuousLinearMap = T₁ - T₂ := Iff.rfl

/-- Every operator in `RegularOp.inIdeal P` belongs to `P` as a continuous linear map. -/
theorem toContinuousLinearMap_mem_of_mem_inIdeal {P : Submodule ℝ (E →L[ℝ] F)}
    {T : RegularOp E F} (hT : T ∈ inIdeal P) : T.toContinuousLinearMap ∈ P := by
  obtain ⟨T₁, hT₁, T₂, hT₂, _, _, hEq⟩ := hT; exact hEq ▸ P.sub_mem hT₁ hT₂

/-- Right-ideal closure of `RegularOp.inIdeal P` on `RegularOp E E` when `P` is a right ideal. -/
theorem mul_mem_inIdeal_of_comp_mem
    [IsOrderedAddMonoid E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] [PosSMulMono ℝ E]
    {P : Submodule ℝ (E →L[ℝ] E)} (hright : ∀ ⦃A B : E →L[ℝ] E⦄, A ∈ P → A.comp B ∈ P)
    {S T : RegularOp E E} (hS : S ∈ inIdeal P) : S * T ∈ inIdeal P := by
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁0, hS₂0, hSeq⟩ := hS
  obtain ⟨T₁, T₂, hT₁0, hT₂0, hTeq⟩ := T.isRegularOp'
  refine ⟨S₁.comp T₁ + S₂.comp T₂, P.add_mem (hright hS₁) (hright hS₂),
    S₁.comp T₂ + S₂.comp T₁, P.add_mem (hright hS₁) (hright hS₂),
    fun _ hx ↦ add_nonneg (hS₁0 (hT₁0 hx)) (hS₂0 (hT₂0 hx)),
    fun _ hx ↦ add_nonneg (hS₁0 (hT₂0 hx)) (hS₂0 (hT₁0 hx)), ?_⟩
  ext x; rw [toContinuousLinearMap_mul, hSeq, hTeq]
  simp only [_root_.ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_sub]; abel
end DominatedIdealSubmodule

section DominatedIdealOrderAndTopology
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- **Modulus membership criterion (`T ∈ r-𝒫(E, F) ↔ |T| ∈ 𝒫`)** under the domination property. -/
theorem mem_inIdeal_iff_abs_mem (P : Submodule ℝ (E →L[ℝ] F))
    (hdom : ∀ ⦃S T : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → T ∈ P → S ∈ P)
    (T : RegularOp E F) :
    T ∈ inIdeal P ↔ (|T| : RegularOp E F).toContinuousLinearMap ∈ P := by
  refine ⟨?_, fun habs ↦ ?_⟩
  · rintro ⟨T₁, hT₁, T₂, hT₂, hT₁0, hT₂0, hT⟩
    let U₁ : RegularOp E F := ofNonneg T₁ hT₁0; let U₂ : RegularOp E F := ofNonneg T₂ hT₂0
    have hTeq : T = U₁ - U₂ := toContinuousLinearMap_inj.mp hT
    have hpos_le : T⁺ ≤ U₁ :=
      sup_le (hTeq ▸ sub_le_self U₁ (ofNonneg_nonneg T₂ hT₂0)) (ofNonneg_nonneg T₁ hT₁0)
    have hneg_le : T⁻ ≤ U₂ :=
      sup_le (by rw [hTeq, neg_sub]; exact sub_le_self U₂ (ofNonneg_nonneg T₁ hT₁0))
        (ofNonneg_nonneg T₂ hT₂0)
    have hp_mem : (T⁺).toContinuousLinearMap ∈ P :=
      hdom (fun _ hx ↦ ⟨(posPart_nonneg T) hx, hpos_le hx⟩) hT₁
    have hn_mem : (T⁻).toContinuousLinearMap ∈ P :=
      hdom (fun _ hx ↦ ⟨(negPart_nonneg T) hx, hneg_le hx⟩) hT₂
    have habs_eq : (|T| : RegularOp E F).toContinuousLinearMap =
        (T⁺).toContinuousLinearMap + (T⁻).toContinuousLinearMap := by
      rw [← toContinuousLinearMap_add, posPart_add_negPart]
    exact habs_eq ▸ P.add_mem hp_mem hn_mem
  · have hp_mem : (T⁺).toContinuousLinearMap ∈ P :=
      hdom (fun _ hx ↦ ⟨(posPart_nonneg T) hx, le_iff.mp (posPart_le_abs' T) hx⟩) habs
    have hn_mem : (T⁻).toContinuousLinearMap ∈ P :=
      hdom (fun _ hx ↦ ⟨(negPart_nonneg T) hx, le_iff.mp (negPart_le_abs' T) hx⟩) habs
    exact ⟨(T⁺).toContinuousLinearMap, hp_mem, (T⁻).toContinuousLinearMap, hn_mem,
      fun _ hx ↦ (posPart_nonneg T) hx, fun _ hx ↦ (negPart_nonneg T) hx,
      by rw [← toContinuousLinearMap_sub, posPart_sub_negPart]⟩

/-- **Order-ideal property**: under the domination property, `RegularOp.inIdeal P` is an order ideal
in `RegularOp E F`. -/
theorem isOrderIdeal_inIdeal (P : Submodule ℝ (E →L[ℝ] F))
    (hdom : ∀ ⦃S T : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → T ∈ P → S ∈ P) :
    VectorLattice.IsOrderIdeal (inIdeal P) := by
  rw [VectorLattice.isOrderIdeal_iff]; intro S T hle hT
  rw [mem_inIdeal_iff_abs_mem P hdom] at hT ⊢
  exact hdom (fun _ hx ↦ ⟨(abs_nonneg S) hx, hle hx⟩) hT

/-- **Regular-norm closedness**: if `P` is operator-norm closed and satisfies the domination
property, then `RegularOp.inIdeal P` is closed in `RegularOp E F` under the regular norm. -/
theorem isClosed_inIdeal (P : Submodule ℝ (E →L[ℝ] F))
    (hdom : ∀ ⦃S T : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → T ∈ P → S ∈ P)
    (hclosed : IsClosed (P : Set (E →L[ℝ] F))) :
    IsClosed (inIdeal P : Set (RegularOp E F)) := by
  let φ : RegularOp E F → E →L[ℝ] F := fun T ↦ toContinuousLinearMapCLM |T|
  have hcont : Continuous φ :=
    toContinuousLinearMapCLM.continuous.comp (continuous_id.sup continuous_neg)
  have hpre : (inIdeal P : Set (RegularOp E F)) = φ ⁻¹' (P : Set (E →L[ℝ] F)) := by
    ext T; exact mem_inIdeal_iff_abs_mem P hdom T
  rw [hpre]; exact hclosed.preimage hcont

/-- **Regular-norm completeness**: when `F` is complete and `P` is operator-norm closed and
dominated, `RegularOp.inIdeal P` is complete under the regular norm. -/
theorem completeSpace_inIdeal [CompleteSpace F] (P : Submodule ℝ (E →L[ℝ] F))
    (hdom : ∀ ⦃S T : E →L[ℝ] F⦄, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → T ∈ P → S ∈ P)
    (hclosed : IsClosed (P : Set (E →L[ℝ] F))) :
    CompleteSpace (inIdeal P) := (isClosed_inIdeal P hdom hclosed).completeSpace_coe
end DominatedIdealOrderAndTopology

end RegularOp

/-! ### 5. Concrete Sequence-Space Witnesses and Sharpness Checks -/

namespace lp
open _root_.lp
open scoped PaperLib.lp

section RegularOpWitnesses

private lemma nontrivial_real_nat (p : ℝ≥0∞) : Nontrivial (lp (fun _ : ℕ ↦ ℝ) p) := by
  refine ⟨0, _root_.lp.single (E := fun _ : ℕ ↦ ℝ) p 0 (1 : ℝ), fun h ↦ (one_ne_zero (α := ℝ)) ?_⟩
  have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) h.symm
  simp [_root_.lp.single_apply] at h0

/-- On `ℓ²(ℕ, ℝ)`, `RegularOp ℓ² ℓ²` satisfies `‖1‖_r = 1` and `|-1| = 1`. -/
private theorem norm_one_regularOp_two :
    ‖(1 : RegularOp (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2))‖ = 1 ∧
      |(-1 : RegularOp (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2))| = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := nontrivial_real_nat 2
  exact ⟨RegularOp.norm_one, by rw [abs_neg, RegularOp.abs_one]⟩

/-- On `ℓ^∞(ℕ, ℝ)`, `RegularOp ℓ^∞ ℓ^∞` satisfies `‖1‖_r = 1` and `|-1| = 1`. -/
private theorem norm_one_regularOp_top :
    ‖(1 : RegularOp (lp (fun _ : ℕ ↦ ℝ) ∞) (lp (fun _ : ℕ ↦ ℝ) ∞))‖ = 1 ∧
      |(-1 : RegularOp (lp (fun _ : ℕ ↦ ℝ) ∞) (lp (fun _ : ℕ ↦ ℝ) ∞))| = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) := nontrivial_real_nat ∞
  exact ⟨RegularOp.norm_one, by rw [abs_neg, RegularOp.abs_one]⟩

/-- Positive and negative witnesses for `IsOpModulus` on `ℓ²(ℕ, ℝ)`. -/
private theorem isOpModulus_id_and_not_neg_id_two :
    let I := _root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    ContinuousLinearMap.IsOpModulus I I ∧ ContinuousLinearMap.IsOpModulus (-I) I ∧
      ¬ ContinuousLinearMap.IsOpModulus (-I) (-I) := by
  refine ⟨ContinuousLinearMap.isOpModulus_id, ContinuousLinearMap.isOpModulus_neg_id, fun h ↦ ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := _root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1
  have he₀ : 0 ≤ e₀ := fun i ↦ by by_cases hi : i = 0 <;> simp [e₀, _root_.lp.single_apply, hi]
  have h0 : 0 ≤ (-_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) e₀ := h.nonneg he₀
  have hval : ((-_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) e₀) 0 = -1 := by
    simp [e₀, _root_.lp.single_apply]
  linarith [show 0 ≤ ((-_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) e₀) 0 from h0 0]

/-- Subspace of `ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` consisting of operators vanishing at coordinate `0`. -/
private noncomputable def zeroAtCoordZeroSubmodule :
    Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {T | ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, T x 0 = 0}
  zero_mem' _ := rfl
  add_mem' hS hT x := by simp [hS x, hT x]
  smul_mem' _ _ hT x := by simp [hT x]

private theorem mem_zeroAtCoordZeroSubmodule_iff
    {T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2} :
    T ∈ zeroAtCoordZeroSubmodule ↔ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, T x 0 = 0 := Iff.rfl

/-- Concrete non-vacuity witness for `RegularOp.inIdeal` on `ℓ²(ℕ, ℝ)`. -/
private theorem nontrivial_closed_orderIdeal_zeroAtCoordZero :
    (∃ S T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ ⦃x⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) ∧ T ∈ zeroAtCoordZeroSubmodule ∧ S ≠ 0) ∧
    IsClosed (RegularOp.inIdeal zeroAtCoordZeroSubmodule :
      Set (RegularOp (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2))) ∧
    VectorLattice.IsOrderIdeal (RegularOp.inIdeal zeroAtCoordZeroSubmodule) ∧
    RegularOp.inIdeal zeroAtCoordZeroSubmodule ≠ ⊥ ∧
    RegularOp.inIdeal zeroAtCoordZeroSubmodule ≠ ⊤ := by
  have hdom : ∀ ⦃S T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2⦄,
      (∀ ⦃x⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) →
        T ∈ zeroAtCoordZeroSubmodule → S ∈ zeroAtCoordZeroSubmodule := by
    intro S T hST hT x
    have hnonneg : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, 0 ≤ y → S y 0 = 0 := fun y hy ↦
      le_antisymm (((hST hy).2 0).trans_eq (hT y)) ((hST hy).1 0)
    rw [(posPart_sub_negPart x).symm, map_sub]; change S x⁺ 0 - S x⁻ 0 = 0
    rw [hnonneg x⁺ (posPart_nonneg x), hnonneg x⁻ (negPart_nonneg x), sub_zero]
  have hclosed_P : IsClosed (zeroAtCoordZeroSubmodule :
      Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) := by
    have heq : (zeroAtCoordZeroSubmodule :
        Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) =
        ⋂ x : lp (fun _ : ℕ ↦ ℝ) 2,
          (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦ T x 0) ⁻¹' {0} := by
      ext T; simp [mem_zeroAtCoordZeroSubmodule_iff]
    rw [heq]; refine isClosed_iInter fun x ↦ isClosed_singleton.preimage ?_
    have hlip_coord : LipschitzWith 1 (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y 0) :=
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact _root_.lp.norm_apply_le_norm (by norm_num) (y - z) 0
    exact hlip_coord.continuous.comp (_root_.ContinuousLinearMap.apply ℝ _ x).cont
  let P₁LM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun x ↦ _root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (x 1)
      map_add' := fun x y ↦ by ext i; simp [_root_.lp.single_apply, Pi.single_apply]
      map_smul' := fun c x ↦ by ext i; simp [_root_.lp.single_apply, Pi.single_apply] }
  let P₁ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := P₁LM.mkContinuous 1 fun x ↦ by
    rw [one_mul]; change ‖_root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (x 1)‖ ≤ ‖x‖
    rw [_root_.lp.norm_single (by norm_num)]; exact _root_.lp.norm_apply_le_norm (by norm_num) x 1
  have hP₁_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
      P₁ x = _root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (x 1) := rfl
  have hP₁_nonneg : ∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄, 0 ≤ x → 0 ≤ P₁ x := fun x hx i ↦ by
    dsimp only; rw [hP₁_apply, _root_.lp.single_apply]
    by_cases hi : i = 1
    · subst hi; simpa using hx 1
    · simp [hi]
  have hP₁_mem : P₁ ∈ zeroAtCoordZeroSubmodule := fun x ↦ by
    rw [hP₁_apply, _root_.lp.single_apply]; simp
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
      T (_root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1) 1) h
    simp [hP₁_apply, _root_.lp.single_apply] at hval
  refine ⟨⟨P₁, P₁, fun _ hx ↦ ⟨hP₁_nonneg hx, le_rfl⟩, hP₁_mem, hP₁_ne⟩,
    RegularOp.isClosed_inIdeal zeroAtCoordZeroSubmodule hdom hclosed_P,
    RegularOp.isOrderIdeal_inIdeal zeroAtCoordZeroSubmodule hdom, ?_, ?_⟩
  · intro hbot; let R₁ := RegularOp.ofNonneg P₁ hP₁_nonneg
    have hR₁_mem : R₁ ∈ RegularOp.inIdeal zeroAtCoordZeroSubmodule :=
      ⟨P₁, hP₁_mem, 0, zeroAtCoordZeroSubmodule.zero_mem, hP₁_nonneg,
        fun _ _ ↦ le_rfl, (sub_zero P₁).symm⟩
    exact hP₁_ne (congr_arg RegularOp.toContinuousLinearMap ((Submodule.mem_bot ℝ).mp
      (hbot ▸ hR₁_mem)))
  · intro htop
    have h1_mem : (1 : RegularOp (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)) ∈
        RegularOp.inIdeal zeroAtCoordZeroSubmodule := htop ▸ Submodule.mem_top
    have hbad := RegularOp.toContinuousLinearMap_mem_of_mem_inIdeal h1_mem
      (_root_.lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1); simp [_root_.lp.single_apply] at hbad
end RegularOpWitnesses
end lp
end PaperLib
end
