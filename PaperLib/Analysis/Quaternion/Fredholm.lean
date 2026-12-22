module

public import PaperLib.Analysis.Quaternion.SliceComplexification
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.Analysis.Normed.Module.Complemented

/-!
# Fredholm, Weyl, and Browder Theory for Bounded Quaternionic Operators

This module develops bounded Fredholm, Weyl, and Browder theory for right $\mathbb{H}$-linear
operators `B : V →L[ℍᵐᵒᵖ] V` on a right quaternionic Banach space $V$ by transferring the
real and complex Banach-space Fredholm theory from `PaperLib.Analysis.Fredholm.EssentialSpectrum`
and `TauCeti.Analysis.Fredholm` across two canonical bridges:

1. **Realification bridge** (`B.restrictScalars ℝ : V →L[ℝ] V`, using
   `Module.finrank ℝ ℍᵐᵒᵖ = 4`):
   - `Quaternion.isFredholmLinearMap_iff_isFredholm_restrictScalars`,
   - `Quaternion.index_restrictScalars_quaternion`:
     $\mathrm{ind}(B|_{\mathbb{R}}) = 4\,\mathrm{ind}(B)$,
   - `Quaternion.isWeylLinearMap_iff_isWeyl_restrictScalars`,
   - `Quaternion.ascent_restrictScalars`, `Quaternion.descent_restrictScalars`,
   - `Quaternion.isBrowderLinearMap_iff_isBrowder_restrictScalars`,
   - `Quaternion.hasFiniteRange_iff_restrictScalars`.
2. **Slice complexification bridge** (`Quaternion.SliceComplex.liftCLM I B`, using
   `Module.finrank ℝ ℂ = 2`):
   - `Quaternion.isFredholm_liftCLM_iff`, `Quaternion.index_liftCLM`,
   - `Quaternion.isWeyl_liftCLM_iff`, `Quaternion.isBrowder_liftCLM_iff`,
   - `Quaternion.isCompactOperator_liftCLM_iff`, `Quaternion.hasFiniteRange_liftCLM_iff`.
3. **Quaternionic Fredholm, Weyl, and Browder theorems** (covering Riesz splittings, compact
   perturbations, operator hierarchies, and commuting compact stability):
   - Riesz direct-sum splitting `isTopCompl_range_ker_pow_of_isBrowderLinearMap`;
   - finite-rank compactness, closed range, compact-perturbation stability of Fredholmness and
     index, multiplicativity of Fredholmness and index, and power formulas;
   - the inclusion chain $\mathcal{G}(V) \subset \mathfrak{Br}(V) \subset \mathcal{W}(V) \subset
     \mathcal{F}(V)$;
   - commuting compact perturbation stability of `IsBrowderLinearMap` (Kumari–Dharmarha, 2024).

## Main declarations

- `Quaternion.finrank_real_quaternionOpposite`: `Module.finrank ℝ ℍᵐᵒᵖ = 4`.
- `Quaternion.isFredholmLinearMap_iff_isFredholm_restrictScalars`,
  `Quaternion.isWeylLinearMap_iff_isWeyl_restrictScalars`,
  `Quaternion.isBrowderLinearMap_iff_isBrowder_restrictScalars`: realification equivalences.
- `Quaternion.isFredholm_liftCLM_iff`, `Quaternion.isWeyl_liftCLM_iff`,
  `Quaternion.isBrowder_liftCLM_iff`: slice complexification equivalences.
- `Quaternion.isTopCompl_range_ker_pow_of_isBrowderLinearMap`: topological Riesz splitting.
- `Quaternion.isCompactOperator_of_hasFiniteRange_clm`,
  `Quaternion.isClosed_range_of_isFredholmLinearMap`,
  `Quaternion.isFredholmLinearMap_add_of_isCompactOperator`,
  `Quaternion.index_add_of_isCompactOperator`,
  `Quaternion.isFredholmLinearMap_mul`, `Quaternion.index_mul_clm`,
  `Quaternion.isFredholmLinearMap_pow`, `Quaternion.index_pow_clm`: Fredholm closure and index
  formulas.
- `Quaternion.isBrowderLinearMap_of_isUnit`,
  `Quaternion.isWeylLinearMap_of_isBrowderLinearMap`,
  `Quaternion.isFredholmLinearMap_of_isWeylLinearMap`: invertible–Browder–Weyl–Fredholm hierarchy.
- `Quaternion.isBrowderLinearMap_add_of_isCompactOperator_of_commute`,
  `Quaternion.isBrowderLinearMap_add_iff_of_isCompactOperator_of_commute`: commuting compact
  perturbation stability of the quaternionic Browder property.

## References

* Mohamed Ali Dbeibia, *A note on the Browder S-spectrum of a bounded quaternionic operator*,
  arXiv:2609.10616 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Submodule Module.End
open scoped Quaternion Topology

namespace Quaternion

/-! ### 1. Dimension and realification bridge -/

section RealificationBridge

/-- As a real vector space, $\mathbb{H}$ has dimension $4$. -/
theorem finrank_real_quaternion : Module.finrank ℝ ℍ = 4 := by
  have h := Module.finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
  simpa using h

/-- As a real vector space, $\mathbb{H}^{\mathrm{op}}$ has dimension $4$. -/
theorem finrank_real_quaternionOpposite : Module.finrank ℝ ℍᵐᵒᵖ = 4 := by
  let e : ℍᵐᵒᵖ ≃ₗ[ℝ] ℍ :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, finrank_real_quaternion]

private def submoduleCoeLinearEquiv {R E : Type*} [Ring R] [AddCommGroup E] [Module ℝ E]
    [Module R E] [Algebra ℝ R] [IsScalarTower ℝ R E]
    (S₁ : Submodule ℝ E) (S₂ : Submodule R E) (h : (S₁ : Set E) = (S₂ : Set E)) :
    S₁ ≃ₗ[ℝ] S₂ where
  toFun x := ⟨x.val, (Set.ext_iff.mp h x.val).mp x.property⟩
  invFun x := ⟨x.val, (Set.ext_iff.mp h x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section BasicRealification

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Realification preserves kernel as a subset. -/
@[simp]
theorem coe_ker_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (LinearMap.ker ((B : V →ₗ[ℍᵐᵒᵖ] V).restrictScalars ℝ) : Set V) =
      (LinearMap.ker (B : V →ₗ[ℍᵐᵒᵖ] V) : Set V) := rfl

/-- Realification preserves range as a subset. -/
@[simp]
theorem coe_range_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (LinearMap.range ((B : V →ₗ[ℍᵐᵒᵖ] V).restrictScalars ℝ) : Set V) =
      (LinearMap.range (B : V →ₗ[ℍᵐᵒᵖ] V) : Set V) := rfl

/-- Realification preserves finite kernel dimension. -/
theorem hasFiniteKernel_iff_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).HasFiniteKernel ↔
      FiniteDimensional ℝ (B.restrictScalars ℝ).ker := by
  have he : ((B.restrictScalars ℝ : V →ₗ[ℝ] V).ker) ≃ₗ[ℝ] (B : V →ₗ[ℍᵐᵒᵖ] V).ker :=
    submoduleCoeLinearEquiv ((B.restrictScalars ℝ : V →ₗ[ℝ] V).ker)
      (B : V →ₗ[ℍᵐᵒᵖ] V).ker rfl
  constructor
  · intro h
    have : Module.Finite ℍᵐᵒᵖ (B : V →ₗ[ℍᵐᵒᵖ] V).ker := h
    have : Module.Finite ℝ (B : V →ₗ[ℍᵐᵒᵖ] V).ker := Module.Finite.trans ℍᵐᵒᵖ _
    exact he.symm.finiteDimensional
  · intro h
    have : Module.Finite ℝ (B : V →ₗ[ℍᵐᵒᵖ] V).ker := he.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite ℝ ℍᵐᵒᵖ (B : V →ₗ[ℍᵐᵒᵖ] V).ker

/-- Realification preserves finite cokernel dimension. -/
theorem hasFiniteCokernel_iff_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).HasFiniteCokernel ↔
      FiniteDimensional ℝ (V ⧸ (B.restrictScalars ℝ).range) := by
  have he1 : (V ⧸ (B.restrictScalars ℝ : V →ₗ[ℝ] V).range) ≃ₗ[ℝ]
      (V ⧸ (B : V →ₗ[ℍᵐᵒᵖ] V).range.restrictScalars ℝ) :=
    Submodule.quotEquivOfEq _ _ (by ext x; rfl)
  have he := he1.trans (Submodule.Quotient.restrictScalarsEquiv ℝ (B : V →ₗ[ℍᵐᵒᵖ] V).range)
  constructor
  · intro h
    have : Module.Finite ℍᵐᵒᵖ (V ⧸ (B : V →ₗ[ℍᵐᵒᵖ] V).range) := h
    have : Module.Finite ℝ (V ⧸ (B : V →ₗ[ℍᵐᵒᵖ] V).range) := Module.Finite.trans ℍᵐᵒᵖ _
    exact he.symm.finiteDimensional
  · intro h
    have : FiniteDimensional ℝ (V ⧸ (B : V →ₗ[ℍᵐᵒᵖ] V).range) := he.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite ℝ ℍᵐᵒᵖ (V ⧸ (B : V →ₗ[ℍᵐᵒᵖ] V).range)

/-- Realification multiplies the Fredholm index of `B : V →L[ℍᵐᵒᵖ] V` by $4$. -/
theorem index_restrictScalars_quaternion (B : V →L[ℍᵐᵒᵖ] V) :
    (B.restrictScalars ℝ).index = 4 * B.index := by
  rw [ContinuousLinearMap.index_restrictScalars ℝ B, finrank_real_quaternionOpposite]
  norm_num

@[simp]
theorem linearMap_restrictScalars_pow_apply (f : V →ₗ[ℍᵐᵒᵖ] V) (n : ℕ) (x : V) :
    ((f.restrictScalars ℝ : Module.End ℝ V) ^ n) x = (f ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

/-- Realification preserves `HasAscentAt`. -/
theorem hasAscentAt_restrictScalars_iff (B : V →L[ℍᵐᵒᵖ] V) (n : ℕ) :
    HasAscentAt (B.restrictScalars ℝ : Module.End ℝ V) n ↔
      HasAscentAt (B : Module.End ℍᵐᵒᵖ V) n := by
  simp [hasAscentAt_iff, SetLike.ext_iff]

/-- Realification preserves `HasDescentAt`. -/
theorem hasDescentAt_restrictScalars_iff (B : V →L[ℍᵐᵒᵖ] V) (n : ℕ) :
    HasDescentAt (B.restrictScalars ℝ : Module.End ℝ V) n ↔
      HasDescentAt (B : Module.End ℍᵐᵒᵖ V) n := by
  simp [hasDescentAt_iff, SetLike.ext_iff]

/-- Realification preserves `HasFiniteAscent`. -/
theorem hasFiniteAscent_restrictScalars_iff (B : V →L[ℍᵐᵒᵖ] V) :
    HasFiniteAscent (B.restrictScalars ℝ : Module.End ℝ V) ↔
      HasFiniteAscent (B : Module.End ℍᵐᵒᵖ V) := by
  rw [hasFiniteAscent_def, hasFiniteAscent_def]
  exact exists_congr fun n ↦ hasAscentAt_restrictScalars_iff B n

/-- Realification preserves `HasFiniteDescent`. -/
theorem hasFiniteDescent_restrictScalars_iff (B : V →L[ℍᵐᵒᵖ] V) :
    HasFiniteDescent (B.restrictScalars ℝ : Module.End ℝ V) ↔
      HasFiniteDescent (B : Module.End ℍᵐᵒᵖ V) := by
  rw [hasFiniteDescent_def, hasFiniteDescent_def]
  exact exists_congr fun n ↦ hasDescentAt_restrictScalars_iff B n

/-- Realification preserves `ascent`. -/
theorem ascent_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    ascent (B.restrictScalars ℝ : Module.End ℝ V) = ascent (B : Module.End ℍᵐᵒᵖ V) := by
  have h1 : ∀ n : ℕ, ascent (B.restrictScalars ℝ : Module.End ℝ V) ≤ n ↔
      ascent (B : Module.End ℍᵐᵒᵖ V) ≤ n := fun n ↦ by
    rw [ascent_le_natCast_iff, ascent_le_natCast_iff, hasAscentAt_restrictScalars_iff]
  exact le_antisymm
    (match h : ascent (B : Module.End ℍᵐᵒᵖ V) with
      | ⊤ => le_top
      | (n : ℕ) => (h1 n).mpr h.le)
    (match h : ascent (B.restrictScalars ℝ : Module.End ℝ V) with
      | ⊤ => le_top
      | (n : ℕ) => (h1 n).mp h.le)

/-- Realification preserves `descent`. -/
theorem descent_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    descent (B.restrictScalars ℝ : Module.End ℝ V) = descent (B : Module.End ℍᵐᵒᵖ V) := by
  have h1 : ∀ n : ℕ, descent (B.restrictScalars ℝ : Module.End ℝ V) ≤ n ↔
      descent (B : Module.End ℍᵐᵒᵖ V) ≤ n := fun n ↦ by
    rw [descent_le_natCast_iff, descent_le_natCast_iff, hasDescentAt_restrictScalars_iff]
  exact le_antisymm
    (match h : descent (B : Module.End ℍᵐᵒᵖ V) with
      | ⊤ => le_top
      | (n : ℕ) => (h1 n).mpr h.le)
    (match h : descent (B.restrictScalars ℝ : Module.End ℝ V) with
      | ⊤ => le_top
      | (n : ℕ) => (h1 n).mp h.le)

/-- Realification preserves finite-rank (`LinearMap.HasFiniteRange`). -/
theorem hasFiniteRange_iff_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    LinearMap.HasFiniteRange (B : V →ₗ[ℍᵐᵒᵖ] V) ↔
      LinearMap.HasFiniteRange (B.restrictScalars ℝ : V →ₗ[ℝ] V) := by
  have he : ((B.restrictScalars ℝ : V →ₗ[ℝ] V).range) ≃ₗ[ℝ] (B : V →ₗ[ℍᵐᵒᵖ] V).range :=
    submoduleCoeLinearEquiv ((B.restrictScalars ℝ : V →ₗ[ℝ] V).range)
      (B : V →ₗ[ℍᵐᵒᵖ] V).range rfl
  rw [LinearMap.HasFiniteRange, LinearMap.HasFiniteRange, ← Module.Finite.iff_fg,
    ← Module.Finite.iff_fg]
  constructor
  · intro h
    have : Module.Finite ℝ (B : V →ₗ[ℍᵐᵒᵖ] V).range := Module.Finite.trans ℍᵐᵒᵖ _
    exact he.symm.finiteDimensional
  · intro h
    have : Module.Finite ℝ (B : V →ₗ[ℍᵐᵒᵖ] V).range := he.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite ℝ ℍᵐᵒᵖ (B : V →ₗ[ℍᵐᵒᵖ] V).range

end BasicRealification

section CompleteRealification

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- A bounded right $\mathbb{H}$-linear operator on a Banach space is algebraically Fredholm
if and only if its realification is bounded Fredholm over $\mathbb{R}$. -/
theorem isFredholmLinearMap_iff_isFredholm_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap ↔ (B.restrictScalars ℝ).IsFredholm := by
  rw [LinearMap.isFredholmLinearMap_iff, hasFiniteKernel_iff_restrictScalars,
    hasFiniteCokernel_iff_restrictScalars, TauCeti.isFredholm_iff_finite_ker_coker]

/-- A bounded right $\mathbb{H}$-linear operator on a Banach space is algebraically Weyl if
and only if its realification is bounded Weyl over $\mathbb{R}$. -/
theorem isWeylLinearMap_iff_isWeyl_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap ↔ (B.restrictScalars ℝ).IsWeyl := by
  rw [LinearMap.isWeylLinearMap_iff, ContinuousLinearMap.isWeyl_iff,
    isFredholmLinearMap_iff_isFredholm_restrictScalars, ← ContinuousLinearMap.index_def,
    index_restrictScalars_quaternion]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left (by decide)⟩

/-- A bounded right $\mathbb{H}$-linear operator on a Banach space is algebraically Browder if
and only if its realification is bounded Browder over $\mathbb{R}$. -/
theorem isBrowderLinearMap_iff_isBrowder_restrictScalars (B : V →L[ℍᵐᵒᵖ] V) :
    (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap ↔ (B.restrictScalars ℝ).IsBrowder := by
  rw [LinearMap.isBrowderLinearMap_iff, ContinuousLinearMap.isBrowder_iff,
    isFredholmLinearMap_iff_isFredholm_restrictScalars, hasFiniteAscent_restrictScalars_iff,
    hasFiniteDescent_restrictScalars_iff]

end CompleteRealification

end RealificationBridge

/-! ### 2. Slice complexification bridge -/

section SliceBridge

section BasicSliceBridge

variable {I : imaginaryUnitSphere} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Index relation between slice complexification and realification:
$2 \cdot \mathrm{ind}_{\mathbb{C}}(B_I) = \mathrm{ind}_{\mathbb{R}}(B)$. -/
theorem two_mul_index_liftCLM (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    2 * (SliceComplex.liftCLM I B).index = (B.restrictScalars ℝ).index := by
  have h1 : ((SliceComplex.liftCLM I B).restrictScalars ℝ).index =
      2 * (SliceComplex.liftCLM I B).index := by
    rw [ContinuousLinearMap.index_restrictScalars ℝ, Complex.finrank_real_complex]
    norm_num
  have hconj : ((SliceComplex.equivR I V).toContinuousLinearEquiv : SliceComplex I V →L[ℝ] V).comp
      ((SliceComplex.liftCLM I B).restrictScalars ℝ) =
      (B.restrictScalars ℝ).comp
        ((SliceComplex.equivR I V).toContinuousLinearEquiv : SliceComplex I V →L[ℝ] V) :=
    SliceComplex.equivR_comp_liftCLM_restrictScalars B
  have h2 : ((SliceComplex.liftCLM I B).restrictScalars ℝ).index = (B.restrictScalars ℝ).index := by
    rw [← ContinuousLinearMap.index_equiv_comp _ (SliceComplex.equivR I V).toContinuousLinearEquiv,
      hconj, ContinuousLinearMap.index_comp_equiv]
  rw [← h1, h2]

/-- Index relation between slice complexification and right $\mathbb{H}$-linear operator:
$\mathrm{ind}_{\mathbb{C}}(B_I) = 2 \cdot \mathrm{ind}_{\mathbb{H}}(B)$. -/
theorem index_liftCLM (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    (SliceComplex.liftCLM I B).index = 2 * B.index := by
  have h := two_mul_index_liftCLM I B
  rw [index_restrictScalars_quaternion] at h
  linarith

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
@[simp]
theorem liftCLM_toLinearMap_pow_apply (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V)
    (n : ℕ) (x : SliceComplex I V) :
    (((SliceComplex.liftCLM I B : SliceComplex I V →ₗ[ℂ] SliceComplex I V) ^ n) x).val =
      ((B : V →ₗ[ℍᵐᵒᵖ] V) ^ n) x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    exact ih (SliceComplex.liftCLM I B x)

omit [IsBoundedSMul ℍᵐᵒᵖ V] in
theorem liftCLM_toLinearMap_pow_mk (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V)
    (n : ℕ) (v : V) :
    ((SliceComplex.liftCLM I B : SliceComplex I V →ₗ[ℂ] SliceComplex I V) ^ n) ⟨v⟩ =
      ⟨((B : V →ₗ[ℍᵐᵒᵖ] V) ^ n) v⟩ :=
  SliceComplex.ext (liftCLM_toLinearMap_pow_apply I B n ⟨v⟩)

/-- Slice complexification preserves compactness. -/
theorem isCompactOperator_liftCLM_iff (I : imaginaryUnitSphere) (K : V →L[ℍᵐᵒᵖ] V) :
    IsCompactOperator (SliceComplex.liftCLM I K) ↔ IsCompactOperator K := by
  constructor
  · intro hK
    have h1 : IsCompactOperator
        (((SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V) : SliceComplex I V → V) ∘
          (SliceComplex.liftCLM I K) ∘
          ((SliceComplex.equivR I V).symm : V →L[ℝ] SliceComplex I V)) :=
      (hK.clm_comp (SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V)).comp_clm
        ((SliceComplex.equivR I V).symm : V →L[ℝ] SliceComplex I V)
    exact h1
  · intro hK
    have h1 : IsCompactOperator
        ((((SliceComplex.equivR I V).symm : V →L[ℝ] SliceComplex I V) ∘ K) ∘
          (SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V)) :=
      (hK.clm_comp ((SliceComplex.equivR I V).symm : V →L[ℝ] SliceComplex I V)).comp_clm
        (SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V)
    exact h1

/-- Slice complexification preserves finite-rank operators. -/
theorem hasFiniteRange_liftCLM_iff (I : imaginaryUnitSphere) (R : V →L[ℍᵐᵒᵖ] V) :
    LinearMap.HasFiniteRange (SliceComplex.liftCLM I R).toLinearMap ↔
      LinearMap.HasFiniteRange (R : V →ₗ[ℍᵐᵒᵖ] V) := by
  rw [hasFiniteRange_iff_restrictScalars]
  have h1 : LinearMap.HasFiniteRange (SliceComplex.liftCLM I R).toLinearMap ↔
      LinearMap.HasFiniteRange ((SliceComplex.liftCLM I R).restrictScalars ℝ).toLinearMap := by
    have he : (((SliceComplex.liftCLM I R).restrictScalars ℝ :
          SliceComplex I V →ₗ[ℝ] SliceComplex I V).range) ≃ₗ[ℝ]
        (SliceComplex.liftCLM I R).range :=
      submoduleCoeLinearEquiv
        (((SliceComplex.liftCLM I R).restrictScalars ℝ :
          SliceComplex I V →ₗ[ℝ] SliceComplex I V).range)
        (SliceComplex.liftCLM I R).range rfl
    rw [LinearMap.HasFiniteRange, LinearMap.HasFiniteRange, ← Module.Finite.iff_fg,
      ← Module.Finite.iff_fg]
    constructor
    · intro h
      have : Module.Finite ℝ (SliceComplex.liftCLM I R).range := Module.Finite.trans ℂ _
      exact he.symm.finiteDimensional
    · intro h
      have : Module.Finite ℝ (SliceComplex.liftCLM I R).range := he.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
  rw [h1]
  have heq : ((SliceComplex.liftCLM I R).restrictScalars ℝ).range.map
      ((SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V) : SliceComplex I V →ₗ[ℝ] V) =
      (R.restrictScalars ℝ).range := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨y, ⟨⟨x⟩, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨R x⟩, ⟨⟨x⟩, rfl⟩, rfl⟩
  rw [LinearMap.HasFiniteRange, LinearMap.HasFiniteRange, ← Module.Finite.iff_fg,
    ← Module.Finite.iff_fg]
  have hinj : Function.Injective
      ((SliceComplex.equivR I V : SliceComplex I V →L[ℝ] V) : SliceComplex I V →ₗ[ℝ] V) :=
    (SliceComplex.equivR I V).injective
  have he : ((SliceComplex.liftCLM I R).restrictScalars ℝ).range ≃ₗ[ℝ]
      (R.restrictScalars ℝ).range :=
    (Submodule.equivMapOfInjective _ hinj _).trans (LinearEquiv.ofEq _ _ heq)
  exact ⟨fun h ↦ by have := h; exact he.finiteDimensional,
    fun h ↦ by have := h; exact he.symm.finiteDimensional⟩

end BasicSliceBridge

section CompleteSliceBridge

variable {I : imaginaryUnitSphere} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- `SliceComplex.liftCLM I B` is Fredholm over $\mathbb{C}$ if and only if
`B.restrictScalars ℝ` is Fredholm over $\mathbb{R}$. -/
theorem isFredholm_liftCLM_iff_restrictScalars (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    (SliceComplex.liftCLM I B).IsFredholm ↔ (B.restrictScalars ℝ).IsFredholm := by
  have hconj : ((SliceComplex.liftCLM I B).restrictScalars ℝ).IsFredholm ↔
      (B.restrictScalars ℝ).IsFredholm :=
    ContinuousLinearMap.isFredholm_iff_of_comp_eq
      (SliceComplex.equivR I V).toContinuousLinearEquiv
      (SliceComplex.equivR I V).toContinuousLinearEquiv
      (SliceComplex.equivR_comp_liftCLM_restrictScalars B)
  rw [← hconj]
  constructor
  · exact ContinuousLinearMap.IsFredholm.restrictScalars ℝ
  · intro hR
    have hfin := (TauCeti.isFredholm_iff_finite_ker_coker
      ((SliceComplex.liftCLM I B).restrictScalars ℝ)).mp hR
    have hker : FiniteDimensional ℂ (SliceComplex.liftCLM I B).ker := by
      have he : (((SliceComplex.liftCLM I B).restrictScalars ℝ :
            SliceComplex I V →ₗ[ℝ] SliceComplex I V).ker) ≃ₗ[ℝ]
          (SliceComplex.liftCLM I B).ker :=
        submoduleCoeLinearEquiv
          (((SliceComplex.liftCLM I B).restrictScalars ℝ :
            SliceComplex I V →ₗ[ℝ] SliceComplex I V).ker)
          (SliceComplex.liftCLM I B).ker rfl
      have : Module.Finite ℝ (SliceComplex.liftCLM I B).ker := by
        have := hfin.1
        exact he.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite ℝ ℂ (SliceComplex.liftCLM I B).ker
    have hcoker : FiniteDimensional ℂ
        (SliceComplex I V ⧸ (SliceComplex.liftCLM I B).range) := by
      have he1 : (SliceComplex I V ⧸
            ((SliceComplex.liftCLM I B).restrictScalars ℝ :
              SliceComplex I V →ₗ[ℝ] SliceComplex I V).range) ≃ₗ[ℝ]
          (SliceComplex I V ⧸ (SliceComplex.liftCLM I B).range.restrictScalars ℝ) :=
        Submodule.quotEquivOfEq _ _ (by ext x; rfl)
      have he := he1.trans (Submodule.Quotient.restrictScalarsEquiv ℝ
        (SliceComplex.liftCLM I B).range)
      have : FiniteDimensional ℝ (SliceComplex I V ⧸ (SliceComplex.liftCLM I B).range) := by
        have := hfin.2
        exact he.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
    exact (TauCeti.isFredholm_iff_finite_ker_coker (SliceComplex.liftCLM I B)).mpr
      ⟨hker, hcoker⟩

/-- `SliceComplex.liftCLM I B` is Fredholm over $\mathbb{C}$ iff `B` is algebraically Fredholm
over $\mathbb{H}^{\mathrm{op}}$. -/
theorem isFredholm_liftCLM_iff (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    (SliceComplex.liftCLM I B).IsFredholm ↔ (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap := by
  rw [isFredholm_liftCLM_iff_restrictScalars,
    isFredholmLinearMap_iff_isFredholm_restrictScalars]

/-- `SliceComplex.liftCLM I B` is Weyl over $\mathbb{C}$ iff `B` is algebraically Weyl over
$\mathbb{H}^{\mathrm{op}}$. -/
theorem isWeyl_liftCLM_iff (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    (SliceComplex.liftCLM I B).IsWeyl ↔ (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap := by
  rw [ContinuousLinearMap.isWeyl_iff, isFredholm_liftCLM_iff,
    LinearMap.isWeylLinearMap_iff, ← ContinuousLinearMap.index_def, index_liftCLM]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (by decide), fun h ↦ by rw [h, mul_zero]⟩

/-- Slice complexification preserves `HasAscentAt`, `HasDescentAt`, and `IsBrowder`. -/
theorem isBrowder_liftCLM_iff (I : imaginaryUnitSphere) (B : V →L[ℍᵐᵒᵖ] V) :
    (SliceComplex.liftCLM I B).IsBrowder ↔ (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap := by
  rw [ContinuousLinearMap.isBrowder_iff, isFredholm_liftCLM_iff,
    LinearMap.isBrowderLinearMap_iff]
  have ha : HasFiniteAscent ((SliceComplex.liftCLM I B) : Module.End ℂ (SliceComplex I V)) ↔
      HasFiniteAscent (B : Module.End ℍᵐᵒᵖ V) := by
    simp only [hasFiniteAscent_iff, SetLike.ext_iff, LinearMap.mem_ker]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun v ↦ ?_⟩
      have h := hn ⟨v⟩
      simpa only [liftCLM_toLinearMap_pow_mk, SliceComplex.ext_iff, SliceComplex.val_zero] using h
    · rintro ⟨n, hn⟩
      refine ⟨n, fun x ↦ ?_⟩
      have h := hn x.val
      rw [← liftCLM_toLinearMap_pow_apply I B n x,
        ← liftCLM_toLinearMap_pow_apply I B (n + 1) x] at h
      exact ⟨fun h0 ↦ SliceComplex.val_injective (by
          simpa [SliceComplex.val_zero] using h.mp (by simpa using congrArg SliceComplex.val h0)),
        fun h0 ↦ SliceComplex.val_injective (by
          simpa [SliceComplex.val_zero] using h.mpr (by simpa using congrArg SliceComplex.val h0))⟩
  have hd : HasFiniteDescent ((SliceComplex.liftCLM I B) : Module.End ℂ (SliceComplex I V)) ↔
      HasFiniteDescent (B : Module.End ℍᵐᵒᵖ V) := by
    simp only [hasFiniteDescent_iff, SetLike.ext_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun v ↦ ?_⟩
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨⟨w⟩, hw⟩ := (hn ⟨v⟩).mp ⟨⟨u⟩, by rw [liftCLM_toLinearMap_pow_mk, hu]⟩
        exact ⟨w, by simpa [liftCLM_toLinearMap_pow_mk] using hw⟩
      · rintro ⟨u, hu⟩
        obtain ⟨⟨w⟩, hw⟩ := (hn ⟨v⟩).mpr ⟨⟨u⟩, by rw [liftCLM_toLinearMap_pow_mk, hu]⟩
        exact ⟨w, by simpa [liftCLM_toLinearMap_pow_mk] using hw⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, fun x ↦ ?_⟩
      constructor
      · rintro ⟨⟨u⟩, hu⟩
        obtain ⟨w, hw⟩ := (hn x.val).mp ⟨u, by
          rw [← liftCLM_toLinearMap_pow_apply I B n ⟨u⟩, hu]⟩
        exact ⟨⟨w⟩, SliceComplex.ext (by simpa [liftCLM_toLinearMap_pow_apply] using hw)⟩
      · rintro ⟨⟨u⟩, hu⟩
        obtain ⟨w, hw⟩ := (hn x.val).mpr ⟨u, by
          rw [← liftCLM_toLinearMap_pow_apply I B (n + 1) ⟨u⟩, hu]⟩
        exact ⟨⟨w⟩, SliceComplex.ext (by simpa [liftCLM_toLinearMap_pow_apply] using hw)⟩
  rw [ha, hd]

end CompleteSliceBridge

end SliceBridge

/-! ### 3. Quaternionic Fredholm, Weyl, and Browder theorems and commuting stability -/

section QuaternionicFredholmTheorems

section AlgebraicFredholm

variable {V : Type*} [NormedAddCommGroup V] [Module ℍᵐᵒᵖ V]

/-- Products of bounded Fredholm right $\mathbb{H}$-linear operators are Fredholm. -/
theorem isFredholmLinearMap_mul {A B : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap)
    (hB : (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) :
    ((A * B : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap :=
  hA.comp hB

/-- The quaternionic Fredholm index is additive under multiplication. -/
theorem index_mul_clm {A B : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap)
    (hB : (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) :
    (A * B).index = A.index + B.index := by
  simpa only [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_mul,
    Module.End.mul_eq_comp] using hA.index_comp hB

/-- Natural powers of a bounded Fredholm operator are Fredholm. -/
theorem isFredholmLinearMap_pow {A : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) (n : ℕ) :
    ((A ^ n : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]
    exact ⟨by rw [LinearMap.hasFiniteKernel_iff, LinearMap.ker_id]; infer_instance,
      by rw [LinearMap.hasFiniteCokernel_iff, LinearMap.range_id]; infer_instance⟩
  | succ n ih =>
    rw [pow_succ']
    exact isFredholmLinearMap_mul hA ih

/-- Index of a natural power: $\mathrm{ind}(A^n) = n \cdot \mathrm{ind}(A)$. -/
theorem index_pow_clm {A : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) (n : ℕ) :
    (A ^ n).index = n * A.index := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_one,
      Module.End.one_eq_id, LinearMap.index_id, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ', index_mul_clm hA (isFredholmLinearMap_pow hA n), ih]
    push_cast
    ring

/-- Every bounded Browder right $\mathbb{H}$-linear operator is Weyl. -/
theorem isWeylLinearMap_of_isBrowderLinearMap {B : V →L[ℍᵐᵒᵖ] V}
    (hB : (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap :=
  hB.isWeylLinearMap

/-- Every bounded Weyl right $\mathbb{H}$-linear operator is Fredholm. -/
theorem isFredholmLinearMap_of_isWeylLinearMap {B : V →L[ℍᵐᵒᵖ] V}
    (hB : (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap) :
    (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap :=
  hB.isFredholmLinearMap

end AlgebraicFredholm

section RealSpaceFredholm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Every bounded finite-rank right $\mathbb{H}$-linear operator is compact. -/
theorem isCompactOperator_of_hasFiniteRange_clm {R : V →L[ℍᵐᵒᵖ] V}
    (hR : LinearMap.HasFiniteRange (R : V →ₗ[ℍᵐᵒᵖ] V)) :
    IsCompactOperator R := by
  have hR_real : LinearMap.HasFiniteRange (R.restrictScalars ℝ : V →ₗ[ℝ] V) :=
    (hasFiniteRange_iff_restrictScalars R).mp hR
  exact hR_real.isCompactOperator

end RealSpaceFredholm

section BanachFredholm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Every algebraically Fredholm bounded right $\mathbb{H}$-linear operator has closed range. -/
theorem isClosed_range_of_isFredholmLinearMap {B : V →L[ℍᵐᵒᵖ] V}
    (hB : (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) :
    IsClosed (LinearMap.range (B : V →ₗ[ℍᵐᵒᵖ] V) : Set V) :=
  ((isFredholmLinearMap_iff_isFredholm_restrictScalars B).mp hB).isClosed_range

/-- Every invertible bounded right $\mathbb{H}$-linear operator is Browder. -/
theorem isBrowderLinearMap_of_isUnit {A : V →L[ℍᵐᵒᵖ] V} (hA : IsUnit A) :
    (A : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap := by
  rw [isBrowderLinearMap_iff_isBrowder_restrictScalars]
  exact ((isUnit_restrictScalars_iff A).mpr hA).isBrowder

/-- Algebraic and topological Riesz splitting: if $\mathrm{asc}(B) = \mathrm{dsc}(B) = m < \infty$
and $B$ is Fredholm (in particular if $B$ is Browder), then $\mathrm{ran}(B^m)$ and $\ker(B^m)$ are
complementary closed $B$-invariant subspaces of $V$, and `(B.restrictScalars ℝ)` admits a
topological complement splitting. -/
theorem isTopCompl_range_ker_pow_of_isBrowderLinearMap {B : V →L[ℍᵐᵒᵖ] V}
    (hB : (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap) :
    let m := (Module.End.ascent (B : Module.End ℍᵐᵒᵖ V)).toNat
    IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) ∧
      IsClosed (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) ∧
      IsClosed (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) ∧
      (LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)).IsTopCompl
        (LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)) := by
  intro m
  have ha_lt : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) < ⊤ := (ascent_lt_top_iff _).mpr hB.2.1
  have hd_lt : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) < ⊤ := (descent_lt_top_iff _).mpr hB.2.2
  have ha_eq : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = m :=
    (ENat.natCast_toNat ha_lt.ne).symm
  have hd_eq : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) = m := by
    rw [← Module.End.ascent_eq_descent hB.2.1 hB.2.2, ha_eq]
  have hap : HasAscentAt (B : Module.End ℍᵐᵒᵖ V) m := (ascent_le_natCast_iff _ m).mp ha_eq.le
  have hdp : HasDescentAt (B : Module.End ℍᵐᵒᵖ V) m := (descent_le_natCast_iff _ m).mp hd_eq.le
  have hcompl : IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) :=
    (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt hap hdp).symm
  have hBm : ((B ^ m : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap :=
    isFredholmLinearMap_pow hB.1 m
  have hr_closed : IsClosed (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) := by
    simpa [ContinuousLinearMap.toLinearMap_pow] using isClosed_range_of_isFredholmLinearMap hBm
  have hk_closed : IsClosed (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) := by
    simpa [ContinuousLinearMap.toLinearMap_pow] using (B ^ m).isClosed_ker
  have hr_real : (LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m) : Set V) =
      (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) := by
    ext x
    simp
  have hk_real : (LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m) : Set V) =
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) := by
    ext x
    simp [LinearMap.mem_ker]
  have hcompl_real : IsCompl (LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m))
      (LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rw [← SetLike.mem_coe, hr_real, SetLike.mem_coe] at hx1
      rw [← SetLike.mem_coe, hk_real, SetLike.mem_coe] at hx2
      exact Submodule.disjoint_def.mp hcompl.disjoint x hx1 hx2
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) ⊔
          LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) :=
        hcompl.codisjoint.eq_top ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hx ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [← SetLike.mem_coe, ← hr_real, SetLike.mem_coe] at hy
      rw [← SetLike.mem_coe, ← hk_real, SetLike.mem_coe] at hz
      exact ⟨y, hy, z, hz, rfl⟩
  exact ⟨hcompl, hr_closed, hk_closed,
    Submodule.IsCompl.isTopCompl_of_isClosed hcompl_real
      (hr_real ▸ hr_closed) (hk_real ▸ hk_closed)⟩

end BanachFredholm

section CompactPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- Adding a compact operator preserves algebraic Fredholmness. -/
theorem isFredholmLinearMap_add_of_isCompactOperator {A K : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) (hK : IsCompactOperator K) :
    ((A + K : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap := by
  rw [isFredholmLinearMap_iff_isFredholm_restrictScalars] at hA ⊢
  exact hA.add_of_isCompactOperator (show IsCompactOperator ⇑(K.restrictScalars ℝ) from hK)

/-- Compact perturbations preserve the quaternionic Fredholm index. -/
theorem index_add_of_isCompactOperator {A K : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap) (hK : IsCompactOperator K) :
    (A + K).index = A.index := by
  have hA_real := (isFredholmLinearMap_iff_isFredholm_restrictScalars A).mp hA
  have hidx := ContinuousLinearMap.index_add_of_isCompactOperator hA_real
    (show IsCompactOperator ⇑(K.restrictScalars ℝ) from hK)
  have h1 : ((A + K).restrictScalars ℝ).index = 4 * (A + K).index :=
    index_restrictScalars_quaternion (A + K)
  have h2 : (A.restrictScalars ℝ).index = 4 * A.index :=
    index_restrictScalars_quaternion A
  have heq : (A + K).restrictScalars ℝ = A.restrictScalars ℝ + K.restrictScalars ℝ := rfl
  rw [heq] at h1
  linarith

/-- Adding a compact operator preserves the quaternionic Weyl property. -/
theorem isWeylLinearMap_add_of_isCompactOperator {A K : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap) (hK : IsCompactOperator K) :
    ((A + K : V →L[ℍᵐᵒᵖ] V) : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap := by
  rw [isWeylLinearMap_iff_isWeyl_restrictScalars] at hA ⊢
  exact hA.add_of_isCompactOperator (show IsCompactOperator ⇑(K.restrictScalars ℝ) from hK)

/-- **Kumari–Dharmarha (2024, Browder stability)**: a commuting compact perturbation
of a bounded quaternionic Browder operator remains Browder. -/
theorem isBrowderLinearMap_add_of_isCompactOperator_of_commute {A K : V →L[ℍᵐᵒᵖ] V}
    (hA : (A : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap) (hK : IsCompactOperator K)
    (hcomm : Commute A K) :
    ((A + K : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap := by
  rw [isBrowderLinearMap_iff_isBrowder_restrictScalars] at hA ⊢
  have hcommR : Commute (A.restrictScalars ℝ) (K.restrictScalars ℝ) := by
    ext v
    exact DFunLike.congr_fun hcomm.eq v
  exact hA.add_of_isCompactOperator_of_commute
    (show IsCompactOperator ⇑(K.restrictScalars ℝ) from hK) hcommR

/-- **Symmetry form of commuting compact stability**: for `A, K : V →L[ℍᵐᵒᵖ] V` with `K` compact
and `Commute A K`, `A + K` is Browder iff `A` is Browder. -/
theorem isBrowderLinearMap_add_iff_of_isCompactOperator_of_commute {A K : V →L[ℍᵐᵒᵖ] V}
    (hK : IsCompactOperator K) (hcomm : Commute A K) :
    ((A + K : V →L[ℍᵐᵒᵖ] V) : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap ↔
      (A : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap := by
  constructor
  · intro hAK
    have hKneg : IsCompactOperator (-K : V →L[ℍᵐᵒᵖ] V) := by
      simpa only [FunLike.coe_neg] using hK.neg
    have hcomm_neg : Commute (A + K) (-K) :=
      (hcomm.add_left (Commute.refl K)).neg_right
    have heq : (A + K) + (-K) = A := by abel
    exact heq ▸ isBrowderLinearMap_add_of_isCompactOperator_of_commute hAK hKneg hcomm_neg
  · intro hA
    exact isBrowderLinearMap_add_of_isCompactOperator_of_commute hA hK hcomm

end CompactPerturbation

end QuaternionicFredholmTheorems

end Quaternion
