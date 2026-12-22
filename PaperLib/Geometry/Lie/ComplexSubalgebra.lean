/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Symplectic.Complex.Complexification

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complex Structures on Real Lie Algebras and Complexified Subalgebras

Algebraic geometry of integrable complex structures on real Lie algebras via complexified Lie
subalgebras `m ≤ ℂ ⊗[ℝ] L` complementary to their complex conjugates:

1. **Conjugation and complex splittings on `ℂ ⊗[ℝ] L`**:
   - Compatibility of `TauCeti.tmulConj L` with the Lie bracket (`LieAlgebra.tmulConj_lie`).
   - Complex conjugate Lie subalgebra `LieSubalgebra.conjugate` with carrier
     `{u | TauCeti.tmulConj L u ∈ m}`, its involutivity, finite-dimensional `finrank` invariance,
     and naturality under `LieHom.baseChange` / `LieEquiv.baseChange`.
   - `LieSubalgebra.IsComplexSplitting m` (`IsCompl m.toSubmodule m.conjugate.toSubmodule`),
     its finite-dimensional rank characterization `2 * Module.finrank ℂ m = Module.finrank ℝ L`,
     and invariance under `LieEquiv.baseChange`.
2. **Integrability equivalence and bijection with splitting complex subalgebras**:
   - For any almost complex structure `J : Module.End ℝ L` (`J ∘ₗ J = -LinearMap.id`), the
     Nijenhuis torsion `LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J` vanishes iff the
     `i`-eigenspace `Module.End.eigenspace (J.baseChange ℂ) Complex.I` is closed under the
     complexified Lie bracket (`LieAlgebra.nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed`).
   - Explicit bijection `LieAlgebra.complexLieStructureEquivSplittingSubalgebra` between integrable
     complex structures `J` (`LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J`) and
     splitting complex Lie subalgebras `m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)` (`m.IsComplexSplitting`),
     with forward map `LieAlgebra.complexLieSubalgebraOfStructure` and inverse map
     `LieAlgebra.complexStructureOfSubalgebra`.
3. **Equivalence of complex structures and bi-invariant complex structures**:
   - Equivalence `LieAlgebra.AreEquivComplexStructures J₁ J₂` via `F : L₁ ≃ₗ⁅ℝ⁆ L₂`, transport
     `LinearMap.IsComplexLieStructure.mapEquiv`, and the exact correspondence
     `F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap ↔ m_{J₁}.map (F.baseChange ℂ).toLieHom = m_{J₂}`.
   - Bi-invariant complex structures `LieAlgebra.IsBiInvariantComplexStructure`, invariance under
     `AreEquivComplexStructures`, and the canonical bi-invariant complex structure
     `LieAlgebra.restrictScalarsComplexStructure L` on `RestrictScalars ℝ ℂ L` for any complex Lie
     algebra `L`.
4. **Nontrivial positive and negative witnesses** on `[Nontrivial]` real Lie algebras (`ℝ × ℝ`
   and `RestrictScalars ℝ ℂ ℂ`).

## Main declarations

- `LieAlgebra.tmulConj_lie`, `LieSubalgebra.conjugate`, `LieSubalgebra.mem_conjugate_iff`,
  `LieSubalgebra.conjugate_conjugate`, `LieSubalgebra.conjugate_toSubmodule`,
  `LieSubalgebra.finrank_conjugate`, `LieSubalgebra.map_baseChange_conjugate`,
  `LieSubalgebra.IsComplexSplitting`, `LieSubalgebra.IsComplexSplitting.two_mul_finrank`,
  `LieSubalgebra.isComplexSplitting_iff_disjoint_and_finrank`,
  `LieSubalgebra.isComplexSplitting_iff_disjoint_of_finrank`,
  `LieSubalgebra.IsComplexSplitting.map_baseChange`.
- `LieAlgebra.nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed`,
  `LieAlgebra.complexLieSubalgebraOfStructure`, `LieAlgebra.complexStructureOfSubalgebra`,
  `LieAlgebra.isComplexLieStructure_complexStructureOfSubalgebra`,
  `LieAlgebra.complexLieStructureEquivSplittingSubalgebra`.
- `LieAlgebra.AreEquivComplexStructures`, `LinearMap.IsComplexLieStructure.mapEquiv`,
  `LieAlgebra.intertwine_iff_map_complexLieSubalgebraOfStructure`,
  `LieAlgebra.areEquivComplexStructures_iff_exists_map_complexLieSubalgebra`,
  `LieAlgebra.IsBiInvariantComplexStructure`,
  `LieAlgebra.IsBiInvariantComplexStructure.of_areEquiv`,
  `LieAlgebra.restrictScalarsComplexStructure`,
  `LieAlgebra.isBiInvariantComplexStructure_restrictScalarsComplexStructure`.
- `LieAlgebra.complexSubalgebraWitness`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Conjugation and Complex Splittings on `ℂ ⊗[ℝ] L` -/

namespace LieAlgebra

section Conjugation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Complex conjugation `TauCeti.tmulConj L` on `ℂ ⊗[ℝ] L` preserves the complexified Lie
bracket. -/
@[simp]
theorem tmulConj_lie (u v : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L ⁅u, v⁆ = ⁅TauCeti.tmulConj L u, TauCeti.tmulConj L v⁆ := by
  induction u with
  | tmul a x =>
    induction v with
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, TauCeti.tmulConj_tmul, map_mul]
    | add v₁ v₂ h₁ h₂ =>
      simp only [lie_add, map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ =>
    simp only [add_lie, map_add, h₁, h₂]

/-- Real part of the Lie bracket of two elements of `ℂ ⊗[ℝ] L` in real coordinates. -/
theorem realPart_lie (u v : ℂ ⊗[ℝ] L) :
    TauCeti.realPart L ⁅u, v⁆ =
      ⁅TauCeti.realPart L u, TauCeti.realPart L v⁆ -
        ⁅TauCeti.imaginaryPart L u, TauCeti.imaginaryPart L v⁆ := by
  obtain ⟨x₁, y₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  obtain ⟨x₂, y₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
    Complex.I_mul_I, map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.I_re, Complex.one_im, Complex.I_im, Complex.neg_re, one_smul, zero_smul, neg_smul,
    add_zero, zero_add, sub_eq_add_neg]

/-- Imaginary part of the Lie bracket of two elements of `ℂ ⊗[ℝ] L` in real coordinates. -/
theorem imaginaryPart_lie (u v : ℂ ⊗[ℝ] L) :
    TauCeti.imaginaryPart L ⁅u, v⁆ =
      ⁅TauCeti.realPart L u, TauCeti.imaginaryPart L v⁆ +
        ⁅TauCeti.imaginaryPart L u, TauCeti.realPart L v⁆ := by
  obtain ⟨x₁, y₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  obtain ⟨x₂, y₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul v
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
    Complex.I_mul_I, map_add, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
    Complex.I_re, Complex.one_im, Complex.I_im, Complex.neg_im, one_smul, zero_smul, neg_zero,
    add_zero, zero_add]
  exact add_comm _ _

end Conjugation

end LieAlgebra

namespace LieSubalgebra

section Conjugate

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']

/-- The complex conjugate Lie subalgebra `m̄ = {u ∈ ℂ ⊗[ℝ] L | conj u ∈ m}` of a complex Lie
subalgebra `m ≤ ℂ ⊗[ℝ] L`. -/
noncomputable def conjugate (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) where
  carrier := {u | TauCeti.tmulConj L u ∈ m}
  add_mem' {u v} hu hv := by
    change TauCeti.tmulConj L (u + v) ∈ m
    rw [map_add]
    exact m.add_mem hu hv
  zero_mem' := by
    change TauCeti.tmulConj L 0 ∈ m
    rw [map_zero]
    exact m.zero_mem
  smul_mem' c u hu := by
    change TauCeti.tmulConj L (c • u) ∈ m
    rw [map_smulₛₗ]
    exact m.smul_mem ((starRingEnd ℂ) c) hu
  lie_mem' {u v} hu hv := by
    change TauCeti.tmulConj L ⁅u, v⁆ ∈ m
    rw [LieAlgebra.tmulConj_lie]
    exact m.lie_mem hu hv

/-- Definitional unfolding of `LieSubalgebra.conjugate` on membership. -/
theorem conjugate_def (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    (m.conjugate : Set (ℂ ⊗[ℝ] L)) = {u | TauCeti.tmulConj L u ∈ m} := rfl

@[simp, grind =]
theorem mem_conjugate_iff (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) {u : ℂ ⊗[ℝ] L} :
    u ∈ m.conjugate ↔ TauCeti.tmulConj L u ∈ m := Iff.rfl

@[simp]
theorem conjugate_conjugate (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) : m.conjugate.conjugate = m := by
  ext u
  simp only [mem_conjugate_iff, TauCeti.tmulConj_tmulConj]

/-- The underlying `ℂ`-submodule of `m.conjugate` is the semilinear image of `m.toSubmodule` under
`TauCeti.tmulConj L`. -/
theorem conjugate_toSubmodule (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    m.conjugate.toSubmodule = m.toSubmodule.map (TauCeti.tmulConj L) := by
  ext u
  simp only [LieSubalgebra.mem_toSubmodule, mem_conjugate_iff, Submodule.mem_map]
  exact ⟨fun hu ↦ ⟨TauCeti.tmulConj L u, hu, TauCeti.tmulConj_tmulConj L u⟩,
    fun ⟨v, hv, hvu⟩ ↦ by rw [← hvu, TauCeti.tmulConj_tmulConj]; exact hv⟩

/-- Conjugation restricts to an `ℝ`-linear equivalence `m ≃ₗ[ℝ] m.conjugate`. -/
noncomputable def conjugateRealEquiv (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) : m ≃ₗ[ℝ] m.conjugate where
  toFun u := ⟨TauCeti.tmulConj L u.val, by simp [u.property]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r u := Subtype.ext (by
    change TauCeti.tmulConj L ((r : ℂ) • u.val) = (r : ℂ) • TauCeti.tmulConj L u.val
    rw [map_smulₛₗ, Complex.conj_ofReal])
  invFun u := ⟨TauCeti.tmulConj L u.val, u.property⟩
  left_inv u := Subtype.ext (TauCeti.tmulConj_tmulConj L u.val)
  right_inv u := Subtype.ext (TauCeti.tmulConj_tmulConj L u.val)

@[simp, grind =]
theorem coe_conjugateRealEquiv_apply (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (u : m) :
    (m.conjugateRealEquiv u : ℂ ⊗[ℝ] L) = TauCeti.tmulConj L u.val := rfl

@[simp, grind =]
theorem coe_conjugateRealEquiv_symm_apply (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (u : m.conjugate) :
    (m.conjugateRealEquiv.symm u : ℂ ⊗[ℝ] L) = TauCeti.tmulConj L u.val := rfl

/-- Complex conjugation preserves the complex dimension of any complex Lie subalgebra of
`ℂ ⊗[ℝ] L`. -/
@[simp]
theorem finrank_conjugate [FiniteDimensional ℝ L] (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    Module.finrank ℂ m.conjugate = Module.finrank ℂ m := by
  have hR : Module.finrank ℝ m = Module.finrank ℝ m.conjugate := m.conjugateRealEquiv.finrank_eq
  have h1 : 2 * Module.finrank ℂ m = Module.finrank ℝ m := by
    rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank ℝ ℂ m]
  have h2 : 2 * Module.finrank ℂ m.conjugate = Module.finrank ℝ m.conjugate := by
    rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank ℝ ℂ m.conjugate]
  omega

/-- Pushing a complex Lie subalgebra forward along `LieHom.baseChange ℂ f` commutes with complex
conjugation. -/
theorem map_baseChange_conjugate (f : L →ₗ⁅ℝ⁆ L') (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    (m.conjugate).map (f.baseChange ℂ) = (m.map (f.baseChange ℂ)).conjugate := by
  have hcomm : ∀ v : ℂ ⊗[ℝ] L,
      f.baseChange ℂ (TauCeti.tmulConj L v) = TauCeti.tmulConj L' (f.baseChange ℂ v) := fun v ↦ by
    rw [← LieHom.coe_toLinearMap (f.baseChange ℂ), LieHom.coe_baseChange]
    exact (TauCeti.tmulConj_baseChange (f : L →ₗ[ℝ] L') v).symm
  ext u
  simp only [LieSubalgebra.mem_map, mem_conjugate_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨TauCeti.tmulConj L v, hv, hcomm v⟩
  · rintro ⟨v, hv, hv_eq⟩
    refine ⟨TauCeti.tmulConj L v, by simpa using hv, ?_⟩
    rw [hcomm, hv_eq, TauCeti.tmulConj_tmulConj]

/-- Pushing a complex Lie subalgebra forward along `(F.baseChange ℂ).toLieHom` for a Lie
isomorphism `F : L ≃ₗ⁅ℝ⁆ L'` commutes with complex conjugation. -/
theorem map_equiv_baseChange_conjugate (F : L ≃ₗ⁅ℝ⁆ L') (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    (m.conjugate).map (F.baseChange ℂ).toLieHom =
      (m.map (F.baseChange ℂ).toLieHom).conjugate := by
  rw [LieEquiv.toLieHom_baseChange]
  exact map_baseChange_conjugate (F : L →ₗ⁅ℝ⁆ L') m

/-- A complex Lie subalgebra `m ≤ ℂ ⊗[ℝ] L` is a *complex splitting* if `ℂ ⊗[ℝ] L = m ⊕ m̄` as
complex vector spaces, i.e., `IsCompl m.toSubmodule m.conjugate.toSubmodule`. -/
def IsComplexSplitting (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) : Prop :=
  IsCompl m.toSubmodule m.conjugate.toSubmodule

/-- Definitional unfolding of `LieSubalgebra.IsComplexSplitting`. -/
theorem isComplexSplitting_def (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    m.IsComplexSplitting = IsCompl m.toSubmodule m.conjugate.toSubmodule := rfl

@[simp, grind =]
theorem isComplexSplitting_iff {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} :
    m.IsComplexSplitting ↔ IsCompl m.toSubmodule m.conjugate.toSubmodule := Iff.rfl

/-- Conjugation preserves the complex-splitting property. -/
theorem isComplexSplitting_conjugate_iff {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} :
    m.conjugate.IsComplexSplitting ↔ m.IsComplexSplitting := by
  simp only [isComplexSplitting_iff, conjugate_conjugate]
  exact ⟨IsCompl.symm, IsCompl.symm⟩

/-- A complex splitting `m ⊕ m̄ = ℂ ⊗[ℝ] L` has complex dimension half of `Module.finrank ℝ L`. -/
theorem IsComplexSplitting.two_mul_finrank [FiniteDimensional ℝ L]
    {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} (hm : m.IsComplexSplitting) :
    2 * Module.finrank ℂ m = Module.finrank ℝ L := by
  have hadd := Submodule.finrank_add_eq_of_isCompl hm
  rw [Module.finrank_baseChange] at hadd
  have hconj : Module.finrank ℂ m.conjugate.toSubmodule = Module.finrank ℂ m.toSubmodule :=
    finrank_conjugate m
  change 2 * Module.finrank ℂ m.toSubmodule = Module.finrank ℝ L
  omega

/-- In finite dimensions, `m` is a complex splitting iff `m ∩ m̄ = 0` and
`2 * finrank ℂ m = finrank ℝ L`. -/
theorem isComplexSplitting_iff_disjoint_and_finrank [FiniteDimensional ℝ L]
    (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    m.IsComplexSplitting ↔
      Disjoint m.toSubmodule m.conjugate.toSubmodule ∧
        2 * Module.finrank ℂ m = Module.finrank ℝ L := by
  refine ⟨fun hm ↦ ⟨hm.disjoint, hm.two_mul_finrank⟩, fun ⟨hdisj, hdim⟩ ↦ ?_⟩
  rw [isComplexSplitting_iff]
  refine (Submodule.isCompl_iff_disjoint m.toSubmodule m.conjugate.toSubmodule ?_).mpr hdisj
  have hconj : Module.finrank ℂ m.conjugate.toSubmodule = Module.finrank ℂ m.toSubmodule :=
    finrank_conjugate m
  have hm_eq : Module.finrank ℂ m.toSubmodule = Module.finrank ℂ m := rfl
  rw [Module.finrank_baseChange, hconj, hm_eq]
  omega

/-- In finite dimensions, if `2 * finrank ℂ m = finrank ℝ L`, then `m` is a complex splitting iff
`m` and `m̄` are disjoint. -/
theorem isComplexSplitting_iff_disjoint_of_finrank [FiniteDimensional ℝ L]
    {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} (hdim : 2 * Module.finrank ℂ m = Module.finrank ℝ L) :
    m.IsComplexSplitting ↔ Disjoint m.toSubmodule m.conjugate.toSubmodule := by
  rw [isComplexSplitting_iff_disjoint_and_finrank, and_iff_left hdim]

/-- Complex splittings are preserved and reflected under pushing forward along the complexification
of a real Lie algebra isomorphism `F : L ≃ₗ⁅ℝ⁆ L'`. -/
theorem IsComplexSplitting.map_baseChange (F : L ≃ₗ⁅ℝ⁆ L') (m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) :
    (m.map (F.baseChange ℂ).toLieHom).IsComplexSplitting ↔ m.IsComplexSplitting := by
  rw [isComplexSplitting_iff, isComplexSplitting_iff, ← map_equiv_baseChange_conjugate F m]
  let e : (ℂ ⊗[ℝ] L) ≃ₗ[ℂ] (ℂ ⊗[ℝ] L') := (F.baseChange ℂ).toLinearEquiv
  have hmap_toSub : ∀ K : LieSubalgebra ℂ (ℂ ⊗[ℝ] L),
      (K.map (F.baseChange ℂ).toLieHom).toSubmodule = K.toSubmodule.map e.toLinearMap := fun K ↦ by
    ext u; rfl
  rw [hmap_toSub m, hmap_toSub m.conjugate]
  exact (Submodule.orderIsoMapComap e).isCompl_iff.symm

end Conjugate

end LieSubalgebra

/-! ### 2. Integrability Equivalence and Bijection with Splitting Complex Subalgebras -/

namespace LieAlgebra

section IntegrabilityAndBijection

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Explicit bracket formula on `(1, 0)`-vectors `1 ⊗ x - I ⊗ J x` and `1 ⊗ y - I ⊗ J y`:
`J_ℂ [u, v] - I • [u, v] = -(1 ⊗ J N_J(x, y)) + I ⊗ N_J(x, y)`. -/
private lemma baseChange_bracket_one_tmul_sub_I_tmul {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (x y : L) :
    J.baseChange ℂ
        ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x, (1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] J y⁆ -
      Complex.I •
        ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x, (1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] J y⁆ =
      -((1 : ℂ) ⊗ₜ[ℝ] J (LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J x y)) +
        Complex.I ⊗ₜ[ℝ] LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J x y := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  have hbr :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x, (1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] J y⁆ =
        (1 : ℂ) ⊗ₜ[ℝ] (⁅x, y⁆ - ⁅J x, J y⁆) +
          Complex.I ⊗ₜ[ℝ] (-(⁅x, J y⁆ + ⁅J x, y⁆)) := by
    simp only [sub_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
      Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_neg,
      TensorProduct.tmul_add]
    abel
  rw [hbr, LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ2]
  apply TauCeti.complexification_ext
  · simp only [map_sub, map_add, map_neg, map_zero, TauCeti.realPart_baseChange,
      TauCeti.realPart_smul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re,
      Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
      LieAlgebra.lieBracket_apply, hJJ]
    abel
  · simp only [map_sub, map_add, map_neg, map_zero, TauCeti.imaginaryPart_baseChange,
      TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
      Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul, add_zero,
      zero_add, neg_zero, LieAlgebra.lieBracket_apply]
    abel

/-- Helper rewriting `1 ⊗ v + I ⊗ w ∈ eigenspace (J.baseChange ℂ) I ↔ w = -J v` directly for
`J : Module.End ℝ L` with `J ∘ₗ J = -LinearMap.id`. -/
private lemma one_tmul_add_I_tmul_mem_eigenspace_I_iff {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (v w : L) :
    (1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I ↔
      w = -J v :=
  (TauCeti.AlmostComplexStructure.mk J hJ2).one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff v w

/-- **Integrability equivalence (Kobayashi–Nomizu)**: for an almost complex structure `J` on a real
Lie algebra `L` (`J ∘ₗ J = -id`), the Nijenhuis torsion of `J` vanishes iff the `i`-eigenspace of
`J.baseChange ℂ` on `ℂ ⊗[ℝ] L` is closed under the Lie bracket. -/
theorem nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) :
    LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket ℝ L) J = 0 ↔
      ∀ u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I,
        ∀ v ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I,
          ⁅u, v⁆ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  have hdecomp : ∀ u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I,
      u = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L u - Complex.I ⊗ₜ[ℝ] J (TauCeti.realPart L u) := by
    intro u hu
    have him : TauCeti.imaginaryPart L u = -J (TauCeti.realPart L u) :=
      (one_tmul_add_I_tmul_mem_eigenspace_I_iff hJ2 _ _).mp
        (by simpa only [TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart] using hu)
    calc
      u = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L u + Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart L u :=
        (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u).symm
      _ = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L u - Complex.I ⊗ₜ[ℝ] J (TauCeti.realPart L u) := by
        rw [him, TensorProduct.tmul_neg, sub_eq_add_neg]
  have hmem : ∀ x : L,
      (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
    intro x
    rw [sub_eq_add_neg, ← TensorProduct.tmul_neg]
    exact (one_tmul_add_I_tmul_mem_eigenspace_I_iff hJ2 x (-J x)).mpr rfl
  constructor
  · intro hN u hu v hv
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero, hdecomp u hu, hdecomp v hv,
      baseChange_bracket_one_tmul_sub_I_tmul hJ2, hN]
    simp
  · intro hclosed
    ext x y
    have hbr := Module.End.mem_eigenspace_iff.mp (hclosed _ (hmem x) _ (hmem y))
    have hdiff := baseChange_bracket_one_tmul_sub_I_tmul hJ2 x y
    rw [hbr, sub_self] at hdiff
    simpa only [map_add, map_neg, map_zero, TauCeti.imaginaryPart_tmul, Complex.one_im,
      Complex.I_im, zero_smul, one_smul, neg_zero, zero_add, LinearMap.zero_apply] using
      congrArg (TauCeti.imaginaryPart L) hdiff.symm

/-- The complex Lie subalgebra `m_J = eigenspace (J.baseChange ℂ) I ≤ ℂ ⊗[ℝ] L` attached to an
integrable complex structure `J` on `L`. -/
noncomputable def complexLieSubalgebraOfStructure {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] L) where
  __ := Module.End.eigenspace (J.baseChange ℂ) Complex.I
  lie_mem' {u v} hu hv :=
    (nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed hJ.1).mp hJ.2 u hu v hv

/-- Definitional unfolding of `LieAlgebra.complexLieSubalgebraOfStructure` as a submodule. -/
theorem complexLieSubalgebraOfStructure_toSubmodule {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (complexLieSubalgebraOfStructure hJ).toSubmodule =
      Module.End.eigenspace (J.baseChange ℂ) Complex.I := rfl

@[simp, grind =]
theorem mem_complexLieSubalgebraOfStructure_iff {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {u : ℂ ⊗[ℝ] L} :
    u ∈ complexLieSubalgebraOfStructure hJ ↔ J.baseChange ℂ u = Complex.I • u :=
  Module.End.mem_eigenspace_iff

/-- For every `x : L`, `1 ⊗ x - I ⊗ J x` lies in `complexLieSubalgebraOfStructure hJ`. -/
theorem one_tmul_sub_I_tmul_mem_complexLieSubalgebraOfStructure {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (x : L) :
    (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x ∈ complexLieSubalgebraOfStructure hJ := by
  change (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x ∈
    Module.End.eigenspace (J.baseChange ℂ) Complex.I
  rw [sub_eq_add_neg, ← TensorProduct.tmul_neg]
  exact (one_tmul_add_I_tmul_mem_eigenspace_I_iff hJ.1 x (-J x)).mpr rfl

/-- The conjugate of `complexLieSubalgebraOfStructure hJ` has underlying submodule equal to the
`-i`-eigenspace of `J.baseChange ℂ`. -/
theorem conjugate_complexLieSubalgebraOfStructure {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (complexLieSubalgebraOfStructure hJ).conjugate.toSubmodule =
      Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  ext u
  simp only [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_conjugate_iff,
    mem_complexLieSubalgebraOfStructure_iff, Module.End.mem_eigenspace_iff]
  constructor
  · intro hu
    simpa only [TauCeti.tmulConj_baseChange, map_smulₛₗ, Complex.conj_I,
      TauCeti.tmulConj_tmulConj] using congrArg (TauCeti.tmulConj L) hu
  · intro hu
    simpa only [TauCeti.tmulConj_baseChange, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg] using
      congrArg (TauCeti.tmulConj L) hu

/-- The complex Lie subalgebra attached to an integrable complex structure `J` is a complex
splitting of `ℂ ⊗[ℝ] L`. -/
theorem isComplexSplitting_complexLieSubalgebraOfStructure {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (complexLieSubalgebraOfStructure hJ).IsComplexSplitting := by
  rw [LieSubalgebra.isComplexSplitting_iff, complexLieSubalgebraOfStructure_toSubmodule,
    conjugate_complexLieSubalgebraOfStructure]
  exact (TauCeti.AlmostComplexStructure.mk J hJ.1).isCompl_eigenspace_baseChange_I_neg_I

/-- For a splitting complex Lie subalgebra `m`, the projection `p_m : ℂ ⊗[ℝ] L → m` along `m̄`
satisfies `p_m (conj u) = conj (u - p_m u)`, and in particular for real `x : L`,
`realPart (2 • p_m (1 ⊗ x)) = x`. -/
private lemma two_smul_proj_one_tmul_realPart {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) (x : L) :
    TauCeti.realPart L ((2 : ℂ) • (m.toSubmodule.projection m.conjugate.toSubmodule hm
      ((1 : ℂ) ⊗ₜ[ℝ] x))) = x := by
  set p := m.toSubmodule.projection m.conjugate.toSubmodule hm
  set w := p ((1 : ℂ) ⊗ₜ[ℝ] x)
  have hw_mem : w ∈ m.toSubmodule := Submodule.projection_apply_mem _ _
  have hsub_mem : (1 : ℂ) ⊗ₜ[ℝ] x - w ∈ m.conjugate.toSubmodule := by
    have h := Submodule.projection_apply_mem hm.symm ((1 : ℂ) ⊗ₜ[ℝ] x)
    rwa [Submodule.projection_eq_self_sub_projection hm] at h
  have hconj_w : TauCeti.tmulConj L w ∈ m.conjugate.toSubmodule := by
    change TauCeti.tmulConj L (TauCeti.tmulConj L w) ∈ m
    rwa [TauCeti.tmulConj_tmulConj]
  have hconj_sub : TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] x - w) ∈ m.toSubmodule := hsub_mem
  have hreal : TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] x) = (1 : ℂ) ⊗ₜ[ℝ] x := by simp
  have hsum : w + TauCeti.tmulConj L w = (1 : ℂ) ⊗ₜ[ℝ] x := by
    have hdiff : ((1 : ℂ) ⊗ₜ[ℝ] x - w) - TauCeti.tmulConj L w =
        TauCeti.tmulConj L ((1 : ℂ) ⊗ₜ[ℝ] x - w) - w := by
      rw [map_sub, hreal]; abel
    have hmem_m : ((1 : ℂ) ⊗ₜ[ℝ] x - w) - TauCeti.tmulConj L w ∈ m.toSubmodule := by
      rw [hdiff]; exact m.toSubmodule.sub_mem hconj_sub hw_mem
    have hmem_c : ((1 : ℂ) ⊗ₜ[ℝ] x - w) - TauCeti.tmulConj L w ∈ m.conjugate.toSubmodule :=
      m.conjugate.toSubmodule.sub_mem hsub_mem hconj_w
    have hzero : ((1 : ℂ) ⊗ₜ[ℝ] x - w) - TauCeti.tmulConj L w = 0 :=
      Submodule.disjoint_def.mp hm.disjoint _ hmem_m hmem_c
    rw [sub_eq_zero, sub_eq_iff_eq_add] at hzero
    rw [hzero, add_comm]
  have hre := congrArg (TauCeti.realPart L) hsum
  simp only [map_add, TauCeti.realPart_tmulConj, TauCeti.realPart_tmul, Complex.one_re,
    one_smul] at hre
  rw [two_smul ℂ w, map_add, hre]

/-- The unique real-linear endomorphism `J_m : Module.End ℝ L` associated to a complex splitting
`m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)` (`hm : m.IsComplexSplitting`), defined by
`J_m x = -2 • imaginaryPart (p_m (1 ⊗ x))` so that `1 ⊗ x - I ⊗ J_m x = 2 • p_m (1 ⊗ x) ∈ m`. -/
noncomputable def complexStructureOfSubalgebra {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) : Module.End ℝ L :=
  (-2 : ℝ) • (TauCeti.imaginaryPart L ∘ₗ
    (m.toSubmodule.projection m.conjugate.toSubmodule hm).restrictScalars ℝ ∘ₗ
    TensorProduct.mk ℝ ℂ L 1)

/-- Definitional unfolding of `LieAlgebra.complexStructureOfSubalgebra`. -/
theorem complexStructureOfSubalgebra_def {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) :
    complexStructureOfSubalgebra hm =
      (-2 : ℝ) • (TauCeti.imaginaryPart L ∘ₗ
        (m.toSubmodule.projection m.conjugate.toSubmodule hm).restrictScalars ℝ ∘ₗ
        TensorProduct.mk ℝ ℂ L 1) := rfl

/-- Fundamental membership characterization of `complexStructureOfSubalgebra`: for every `x : L`,
`1 ⊗ x - I ⊗ J_m x` equals `2 • p_m (1 ⊗ x)` and lies in `m`. -/
theorem one_tmul_sub_I_tmul_complexStructureOfSubalgebra_mem {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) (x : L) :
    (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] complexStructureOfSubalgebra hm x ∈ m := by
  set w := (2 : ℂ) • (m.toSubmodule.projection m.conjugate.toSubmodule hm ((1 : ℂ) ⊗ₜ[ℝ] x))
  have hw_mem : w ∈ m := m.smul_mem 2 (Submodule.projection_apply_mem hm _)
  have hre : TauCeti.realPart L w = x := two_smul_proj_one_tmul_realPart hm x
  have him : TauCeti.imaginaryPart L w = -complexStructureOfSubalgebra hm x := by
    simp [w, complexStructureOfSubalgebra, TauCeti.imaginaryPart_smul]
  have heq : (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] complexStructureOfSubalgebra hm x = w := by
    apply TauCeti.complexification_ext
    · simp [hre]
    · simp [him]
  rwa [heq]

/-- Uniqueness of `complexStructureOfSubalgebra`: if `1 ⊗ x - I ⊗ y ∈ m`, then
`y = complexStructureOfSubalgebra hm x`. -/
theorem eq_complexStructureOfSubalgebra_of_one_tmul_sub_I_tmul_mem
    {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} (hm : m.IsComplexSplitting) {x y : L}
    (hxy : (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y ∈ m) :
    y = complexStructureOfSubalgebra hm x := by
  have h1 := one_tmul_sub_I_tmul_complexStructureOfSubalgebra_mem hm x
  have hdiff : Complex.I ⊗ₜ[ℝ] (complexStructureOfSubalgebra hm x - y) ∈ m := by
    have hsub := m.sub_mem hxy h1
    have heq : ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y) -
        ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] complexStructureOfSubalgebra hm x) =
        Complex.I ⊗ₜ[ℝ] (complexStructureOfSubalgebra hm x - y) := by
      rw [TensorProduct.tmul_sub]; abel
    rwa [heq] at hsub
  have hreal : (1 : ℂ) ⊗ₜ[ℝ] (complexStructureOfSubalgebra hm x - y) ∈ m := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg] using
      m.smul_mem (-Complex.I) hdiff
  have hreal_conj : (1 : ℂ) ⊗ₜ[ℝ] (complexStructureOfSubalgebra hm x - y) ∈ m.conjugate := by
    simpa only [LieSubalgebra.mem_conjugate_iff, TauCeti.tmulConj_tmul, map_one] using hreal
  have hzero : (1 : ℂ) ⊗ₜ[ℝ] (complexStructureOfSubalgebra hm x - y) = 0 :=
    Submodule.disjoint_def.mp hm.disjoint _ hreal hreal_conj
  have hsub0 : complexStructureOfSubalgebra hm x - y = 0 := by
    simpa only [TauCeti.realPart_tmul, Complex.one_re, one_smul, map_zero] using
      congrArg (TauCeti.realPart L) hzero
  exact (sub_eq_zero.mp hsub0).symm

/-- Every element `u ∈ m` satisfies `imaginaryPart u = -J_m (realPart u)`. -/
theorem imaginaryPart_eq_neg_complexStructureOfSubalgebra {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) {u : ℂ ⊗[ℝ] L} (hu : u ∈ m) :
    TauCeti.imaginaryPart L u = -complexStructureOfSubalgebra hm (TauCeti.realPart L u) := by
  have hmem : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L u -
      Complex.I ⊗ₜ[ℝ] (-TauCeti.imaginaryPart L u) ∈ m := by
    simpa only [TensorProduct.tmul_neg, sub_neg_eq_add,
      TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart] using hu
  exact neg_eq_iff_eq_neg.mp
    (eq_complexStructureOfSubalgebra_of_one_tmul_sub_I_tmul_mem hm hmem)

/-- `complexStructureOfSubalgebra hm` squares to `-LinearMap.id`. -/
theorem complexStructureOfSubalgebra_comp_self {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) :
    complexStructureOfSubalgebra hm ∘ₗ complexStructureOfSubalgebra hm = -LinearMap.id := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
  have hI := m.smul_mem Complex.I (one_tmul_sub_I_tmul_complexStructureOfSubalgebra_mem hm x)
  have hI_eq : Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] x -
      Complex.I ⊗ₜ[ℝ] complexStructureOfSubalgebra hm x) =
      (1 : ℂ) ⊗ₜ[ℝ] complexStructureOfSubalgebra hm x - Complex.I ⊗ₜ[ℝ] (-x) := by
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  rw [hI_eq] at hI
  exact (eq_complexStructureOfSubalgebra_of_one_tmul_sub_I_tmul_mem hm hI).symm

/-- The `i`-eigenspace of `(complexStructureOfSubalgebra hm).baseChange ℂ` equals
`m.toSubmodule`. -/
theorem eigenspace_complexStructureOfSubalgebra {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) :
    Module.End.eigenspace ((complexStructureOfSubalgebra hm).baseChange ℂ) Complex.I =
      m.toSubmodule := by
  ext u
  rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u,
    one_tmul_add_I_tmul_mem_eigenspace_I_iff (complexStructureOfSubalgebra_comp_self hm),
    LieSubalgebra.mem_toSubmodule]
  refine ⟨fun him ↦ ?_, fun hu ↦ ?_⟩
  · rw [him, TensorProduct.tmul_neg, ← sub_eq_add_neg]
    exact one_tmul_sub_I_tmul_complexStructureOfSubalgebra_mem hm (TauCeti.realPart L u)
  · simpa only [TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart] using
      imaginaryPart_eq_neg_complexStructureOfSubalgebra hm hu

/-- The endomorphism `complexStructureOfSubalgebra hm` associated to a complex splitting `m` is an
integrable complex structure on `L`. -/
theorem isComplexLieStructure_complexStructureOfSubalgebra {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
    (hm : m.IsComplexSplitting) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L)
      (complexStructureOfSubalgebra hm) := by
  have hJ2 := complexStructureOfSubalgebra_comp_self hm
  refine ⟨hJ2, (nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed hJ2).mpr ?_⟩
  intro u hu v hv
  rw [eigenspace_complexStructureOfSubalgebra hm] at hu hv ⊢
  exact m.lie_mem hu hv

/-- Round-trip identity: recovering the complex structure from `complexLieSubalgebraOfStructure hJ`
gives back `J`. -/
@[simp]
theorem complexStructureOfSubalgebra_complexLieSubalgebraOfStructure {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    complexStructureOfSubalgebra (isComplexSplitting_complexLieSubalgebraOfStructure hJ) = J := by
  ext x
  exact (eq_complexStructureOfSubalgebra_of_one_tmul_sub_I_tmul_mem
    (isComplexSplitting_complexLieSubalgebraOfStructure hJ)
    (one_tmul_sub_I_tmul_mem_complexLieSubalgebraOfStructure hJ x)).symm

/-- Round-trip identity: constructing the complex Lie subalgebra from
`complexStructureOfSubalgebra hm` gives back `m`. -/
@[simp]
theorem complexLieSubalgebraOfStructure_complexStructureOfSubalgebra
    {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} (hm : m.IsComplexSplitting) :
    complexLieSubalgebraOfStructure (isComplexLieStructure_complexStructureOfSubalgebra hm) = m :=
  LieSubalgebra.toSubmodule_injective (eigenspace_complexStructureOfSubalgebra hm)

end IntegrabilityAndBijection

/-- **Kobayashi–Nomizu bijection**: integrable complex structures on a real Lie algebra `L` are in
canonical bijection with complex Lie subalgebras `m ≤ ℂ ⊗[ℝ] L` satisfying `m ⊕ m̄ = ℂ ⊗[ℝ] L`. -/
noncomputable def complexLieStructureEquivSplittingSubalgebra (L : Type*) [LieRing L]
    [LieAlgebra ℝ L] :
    {J : Module.End ℝ L // LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} ≃
      {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) // m.IsComplexSplitting} where
  toFun J := ⟨complexLieSubalgebraOfStructure J.property,
    isComplexSplitting_complexLieSubalgebraOfStructure J.property⟩
  invFun m := ⟨complexStructureOfSubalgebra m.property,
    isComplexLieStructure_complexStructureOfSubalgebra m.property⟩
  left_inv J := Subtype.ext
      (complexStructureOfSubalgebra_complexLieSubalgebraOfStructure J.property)
  right_inv m := Subtype.ext
      (complexLieSubalgebraOfStructure_complexStructureOfSubalgebra m.property)

@[simp, grind =]
theorem coe_complexLieStructureEquivSplittingSubalgebra_apply {L : Type*} [LieRing L]
    [LieAlgebra ℝ L]
    (J : {J : Module.End ℝ L // LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}) :
    (complexLieStructureEquivSplittingSubalgebra L J : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) =
      complexLieSubalgebraOfStructure J.property := rfl

@[simp, grind =]
theorem coe_complexLieStructureEquivSplittingSubalgebra_symm_apply {L : Type*} [LieRing L]
    [LieAlgebra ℝ L]
    (m : {m : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) // m.IsComplexSplitting}) :
    ((complexLieStructureEquivSplittingSubalgebra L).symm m : Module.End ℝ L) =
      complexStructureOfSubalgebra m.property := rfl

end LieAlgebra

/-! ### 3. Equivalence of Complex Structures and Bi-Invariant Complex Structures -/

namespace LinearMap

section Transport

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- Transport of a complex structure `J₁` on `L₁` along a Lie algebra isomorphism
`F : L₁ ≃ₗ⁅R⁆ L₂`: the conjugated endomorphism `F ∘ₗ J₁ ∘ₗ F⁻¹` is a complex structure on `L₂`. -/
theorem IsComplexLieStructure.mapEquiv {J₁ : Module.End R L₁}
    (hJ₁ : IsComplexLieStructure (LieAlgebra.lieBracket R L₁) J₁) (F : L₁ ≃ₗ⁅R⁆ L₂) :
    IsComplexLieStructure (LieAlgebra.lieBracket R L₂)
      (F.toLinearMap ∘ₗ J₁ ∘ₗ F.symm.toLinearMap) := by
  have hJ1_sq : ∀ x : L₁, J₁ (J₁ x) = -x := fun x ↦ hJ₁.apply_apply x
  have hN1 : ∀ x y : L₁,
      ⁅J₁ x, J₁ y⁆ - J₁ ⁅J₁ x, y⁆ - J₁ ⁅x, J₁ y⁆ - ⁅x, y⁆ = 0 := fun x y ↦ by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hJ₁.2 x) y
    rwa [nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ₁.1, LieAlgebra.lieBracket_apply,
      LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
      LinearMap.zero_apply] at h
  have hsq : (F.toLinearMap ∘ₗ J₁ ∘ₗ F.symm.toLinearMap) ∘ₗ
      (F.toLinearMap ∘ₗ J₁ ∘ₗ F.symm.toLinearMap) = -LinearMap.id := by
    ext y
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LieEquiv.symm_apply_apply, hJ1_sq, map_neg, LieEquiv.apply_symm_apply,
      LinearMap.neg_apply, LinearMap.id_apply]
  refine ⟨hsq, ?_⟩
  ext u v
  rw [nijenhuisTorsion_of_comp_self_eq_neg_id _ hsq]
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    LieAlgebra.lieBracket_apply, LinearMap.zero_apply]
  obtain ⟨x, rfl⟩ := F.surjective u
  obtain ⟨y, rfl⟩ := F.surjective v
  simp only [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply, ← F.map_lie, ← map_sub,
    hN1 x y, map_zero]

end Transport

end LinearMap

namespace LieAlgebra

section Equivalence

variable {L₁ L₂ L₃ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
  [LieRing L₃] [LieAlgebra ℝ L₃]

/-- Two endomorphisms `J₁ : Module.End ℝ L₁` and `J₂ : Module.End ℝ L₂` are *equivalent*
(isomorphic as complex structures) if there is a real Lie algebra isomorphism `F : L₁ ≃ₗ⁅ℝ⁆ L₂`
intertwining them: `F ∘ₗ J₁ = J₂ ∘ₗ F`. -/
def AreEquivComplexStructures (J₁ : Module.End ℝ L₁) (J₂ : Module.End ℝ L₂) : Prop :=
  ∃ F : L₁ ≃ₗ⁅ℝ⁆ L₂, F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap

/-- Definitional unfolding of `LieAlgebra.AreEquivComplexStructures`. -/
theorem areEquivComplexStructures_def (J₁ : Module.End ℝ L₁) (J₂ : Module.End ℝ L₂) :
    AreEquivComplexStructures J₁ J₂ =
      ∃ F : L₁ ≃ₗ⁅ℝ⁆ L₂, F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap := rfl

@[simp, grind =]
theorem areEquivComplexStructures_iff {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂} :
    AreEquivComplexStructures J₁ J₂ ↔
      ∃ F : L₁ ≃ₗ⁅ℝ⁆ L₂, F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap := Iff.rfl

/-- Equivalent conjugation form of intertwining:
`F ∘ₗ J₁ = J₂ ∘ₗ F ↔ J₁ = F⁻¹ ∘ₗ J₂ ∘ₗ F`. -/
theorem intertwine_iff_eq_conj (F : L₁ ≃ₗ⁅ℝ⁆ L₂) (J₁ : Module.End ℝ L₁) (J₂ : Module.End ℝ L₂) :
    F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap ↔
      J₁ = F.symm.toLinearMap ∘ₗ J₂ ∘ₗ F.toLinearMap := by
  constructor
  · intro h
    ext x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom] at hx ⊢
    simpa only [LieEquiv.symm_apply_apply] using congrArg F.symm hx
  · intro h
    ext x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom] at hx ⊢
    simpa only [LieEquiv.apply_symm_apply] using congrArg F hx

/-- Conjugation form of `AreEquivComplexStructures`: `J₁` and `J₂` are equivalent iff there exists
`F : L₁ ≃ₗ⁅ℝ⁆ L₂` with `J₁ = F⁻¹ ∘ₗ J₂ ∘ₗ F`. -/
theorem areEquivComplexStructures_iff_exists_conj (J₁ : Module.End ℝ L₁) (J₂ : Module.End ℝ L₂) :
    AreEquivComplexStructures J₁ J₂ ↔
      ∃ F : L₁ ≃ₗ⁅ℝ⁆ L₂, J₁ = F.symm.toLinearMap ∘ₗ J₂ ∘ₗ F.toLinearMap :=
  exists_congr fun F ↦ intertwine_iff_eq_conj F J₁ J₂

/-- Reflexivity of `AreEquivComplexStructures`. -/
theorem AreEquivComplexStructures.refl (J : Module.End ℝ L₁) :
    AreEquivComplexStructures J J :=
  ⟨LieEquiv.refl, rfl⟩

/-- Symmetry of `AreEquivComplexStructures`. -/
theorem AreEquivComplexStructures.symm {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂}
    (h : AreEquivComplexStructures J₁ J₂) : AreEquivComplexStructures J₂ J₁ := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.symm, ?_⟩
  ext y
  have hy := LinearMap.congr_fun hF (F.symm y)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply] at hy ⊢
  simpa only [LieEquiv.symm_apply_apply] using (congrArg F.symm hy).symm

/-- Transitivity of `AreEquivComplexStructures`. -/
theorem AreEquivComplexStructures.trans {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂}
    {J₃ : Module.End ℝ L₃} (h₁₂ : AreEquivComplexStructures J₁ J₂)
    (h₂₃ : AreEquivComplexStructures J₂ J₃) : AreEquivComplexStructures J₁ J₃ := by
  obtain ⟨F, hF⟩ := h₁₂
  obtain ⟨G, hG⟩ := h₂₃
  refine ⟨F.trans G, ?_⟩
  ext x
  have hFx := LinearMap.congr_fun hF x
  have hGx := LinearMap.congr_fun hG (F x)
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    LieEquiv.trans_apply] at hFx hGx ⊢
  rw [hFx, hGx]

/-- A real Lie algebra isomorphism `F : L₁ ≃ₗ⁅ℝ⁆ L₂` intertwines integrable complex structures
`J₁` and `J₂` iff `F.baseChange ℂ` carries `m_{J₁}` onto `m_{J₂}`. -/
theorem intertwine_iff_map_complexLieSubalgebraOfStructure
    {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂}
    (hJ₁ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L₁) J₁)
    (hJ₂ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L₂) J₂)
    (F : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    F.toLinearMap ∘ₗ J₁ = J₂ ∘ₗ F.toLinearMap ↔
      (complexLieSubalgebraOfStructure hJ₁).map (F.baseChange ℂ).toLieHom =
        complexLieSubalgebraOfStructure hJ₂ := by
  have hbc_apply : ∀ u : ℂ ⊗[ℝ] L₁,
      (F.baseChange ℂ) u = F.toLinearMap.baseChange ℂ u := fun u ↦ by
    rw [← LieEquiv.coe_toLieHom, LieEquiv.toLieHom_baseChange, ← LieHom.coe_toLinearMap,
      LieHom.coe_baseChange]
  constructor
  · intro hF
    have hF_bc : (F.toLinearMap.baseChange ℂ) ∘ₗ (J₁.baseChange ℂ) =
        (J₂.baseChange ℂ) ∘ₗ (F.toLinearMap.baseChange ℂ) := by
      rw [← LinearMap.baseChange_comp, hF, LinearMap.baseChange_comp]
    have hcomm : ∀ u : ℂ ⊗[ℝ] L₁,
        J₂.baseChange ℂ ((F.baseChange ℂ) u) = (F.baseChange ℂ) (J₁.baseChange ℂ u) := fun u ↦ by
      rw [hbc_apply, hbc_apply]
      simpa only [LinearMap.comp_apply] using (LinearMap.congr_fun hF_bc u).symm
    ext v
    simp only [LieSubalgebra.mem_map, mem_complexLieSubalgebraOfStructure_iff,
      LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hcomm, hu, map_smul]
    · intro hv
      refine ⟨(F.baseChange ℂ).symm v, ?_, (F.baseChange ℂ).apply_symm_apply v⟩
      apply (F.baseChange ℂ).injective
      change (F.baseChange ℂ) (J₁.baseChange ℂ ((F.baseChange ℂ).symm v)) =
        (F.baseChange ℂ) (Complex.I • (F.baseChange ℂ).symm v)
      rw [← hcomm, (F.baseChange ℂ).apply_symm_apply, hv, map_smul,
        (F.baseChange ℂ).apply_symm_apply]
  · intro hmap
    ext x
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom]
    have hx : (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J₁ x ∈ complexLieSubalgebraOfStructure hJ₁ :=
      one_tmul_sub_I_tmul_mem_complexLieSubalgebraOfStructure hJ₁ x
    have hFx : (F.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J₁ x) ∈
        complexLieSubalgebraOfStructure hJ₂ := by
      rw [← hmap]
      exact ⟨_, hx, rfl⟩
    rw [map_sub, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul] at hFx
    have h1 := eq_complexStructureOfSubalgebra_of_one_tmul_sub_I_tmul_mem
      (isComplexSplitting_complexLieSubalgebraOfStructure hJ₂) hFx
    rwa [complexStructureOfSubalgebra_complexLieSubalgebraOfStructure] at h1

/-- Two integrable complex structures `J₁` on `L₁` and `J₂` on `L₂` are equivalent iff there exists
a real Lie algebra isomorphism `F : L₁ ≃ₗ⁅ℝ⁆ L₂` whose complexification maps `m_{J₁}` onto
`m_{J₂}`. -/
theorem areEquivComplexStructures_iff_exists_map_complexLieSubalgebra
    {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂}
    (hJ₁ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L₁) J₁)
    (hJ₂ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L₂) J₂) :
    AreEquivComplexStructures J₁ J₂ ↔
      ∃ F : L₁ ≃ₗ⁅ℝ⁆ L₂,
        (complexLieSubalgebraOfStructure hJ₁).map (F.baseChange ℂ).toLieHom =
          complexLieSubalgebraOfStructure hJ₂ :=
  exists_congr fun F ↦ intertwine_iff_map_complexLieSubalgebraOfStructure hJ₁ hJ₂ F

end Equivalence

section BiInvariant

variable {L L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℝ L]
  [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

/-- A complex structure `J` on a real Lie algebra `L` is *bi-invariant* if it is integrable and
satisfies `J ⁅x, y⁆ = ⁅J x, y⁆` for all `x, y : L` (equivalently `L` becomes a complex Lie
algebra with scalar `I • x = J x`). -/
def IsBiInvariantComplexStructure (J : Module.End ℝ L) : Prop :=
  LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
    ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆

/-- Definitional unfolding of `LieAlgebra.IsBiInvariantComplexStructure`. -/
theorem isBiInvariantComplexStructure_def (J : Module.End ℝ L) :
    IsBiInvariantComplexStructure J =
      (LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆) := rfl

@[simp, grind =]
theorem isBiInvariantComplexStructure_iff {J : Module.End ℝ L} :
    IsBiInvariantComplexStructure J ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆ := Iff.rfl

/-- Bi-invariance of a complex structure is also symmetric in the second argument:
`J ⁅x, y⁆ = ⁅x, J y⁆`. -/
theorem IsBiInvariantComplexStructure.apply_lie_right {J : Module.End ℝ L}
    (hJ : IsBiInvariantComplexStructure J) (x y : L) : J ⁅x, y⁆ = ⁅x, J y⁆ := by
  calc
    J ⁅x, y⁆ = J (-⁅y, x⁆) := by rw [lie_skew]
    _ = -J ⁅y, x⁆ := map_neg J _
    _ = -⁅J y, x⁆ := by rw [hJ.2]
    _ = ⁅x, J y⁆ := lie_skew x (J y)

/-- Any almost complex structure `J` (`J ∘ₗ J = -id`) satisfying `J ⁅x, y⁆ = ⁅J x, y⁆` is
automatically integrable, hence a bi-invariant complex structure. -/
theorem isBiInvariantComplexStructure_of_comp_self_eq_neg_id {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (hbi : ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆) :
    IsBiInvariantComplexStructure J := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  have hright : ∀ x y : L, J ⁅x, y⁆ = ⁅x, J y⁆ := fun x y ↦ by
    calc
      J ⁅x, y⁆ = J (-⁅y, x⁆) := by rw [lie_skew]
      _ = -J ⁅y, x⁆ := map_neg J _
      _ = -⁅J y, x⁆ := by rw [hbi]
      _ = ⁅x, J y⁆ := lie_skew x (J y)
  refine ⟨⟨hJ2, ?_⟩, hbi⟩
  ext x y
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ2]
  simp only [LieAlgebra.lieBracket_apply, LinearMap.zero_apply]
  rw [← hbi x (J y), ← hright x y, ← hbi x y, hJJ ⁅x, y⁆]
  abel

/-- Bi-invariance of complex structures is preserved under equivalence
`AreEquivComplexStructures`. -/
theorem IsBiInvariantComplexStructure.of_areEquiv {J₁ : Module.End ℝ L₁} {J₂ : Module.End ℝ L₂}
    (hJ₁ : IsBiInvariantComplexStructure J₁) (heq : AreEquivComplexStructures J₁ J₂) :
    IsBiInvariantComplexStructure J₂ := by
  obtain ⟨F, hF⟩ := heq
  have hJ₂_eq : J₂ = F.toLinearMap ∘ₗ J₁ ∘ₗ F.symm.toLinearMap := by
    ext y
    have hy := LinearMap.congr_fun hF (F.symm y)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LieEquiv.apply_symm_apply] at hy ⊢
    exact hy.symm
  refine ⟨hJ₂_eq ▸ hJ₁.1.mapEquiv F, fun x y ↦ ?_⟩
  have hF_apply : ∀ z : L₂, J₂ z = F (J₁ (F.symm z)) := fun z ↦ by
    have := LinearMap.congr_fun hF (F.symm z)
    simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LieEquiv.apply_symm_apply] using this.symm
  rw [hF_apply ⁅x, y⁆, hF_apply x, F.symm.map_lie, hJ₁.2, F.map_lie, LieEquiv.apply_symm_apply]

/-- Bi-invariance is invariant (in both directions) under `AreEquivComplexStructures`. -/
theorem isBiInvariantComplexStructure_iff_of_areEquiv {J₁ : Module.End ℝ L₁}
    {J₂ : Module.End ℝ L₂} (heq : AreEquivComplexStructures J₁ J₂) :
    IsBiInvariantComplexStructure J₁ ↔ IsBiInvariantComplexStructure J₂ :=
  ⟨fun h ↦ h.of_areEquiv heq, fun h ↦ h.of_areEquiv heq.symm⟩

end BiInvariant

section RestrictScalarsComplex

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

/-- Multiplication by `Complex.I` on the underlying real Lie algebra `RestrictScalars ℝ ℂ L` of a
complex Lie algebra `L`. -/
def restrictScalarsComplexStructure : Module.End ℝ (RestrictScalars ℝ ℂ L) where
  toFun x := (RestrictScalars.addEquiv ℝ ℂ L).symm
    (Complex.I • RestrictScalars.addEquiv ℝ ℂ L x)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    apply (RestrictScalars.addEquiv ℝ ℂ L).injective
    simp only [RingHom.id_apply, AddEquiv.apply_symm_apply, RestrictScalars.addEquiv_map_smul,
      smul_comm Complex.I (algebraMap ℝ ℂ r)]

/-- Definitional unfolding of `LieAlgebra.restrictScalarsComplexStructure`. -/
theorem restrictScalarsComplexStructure_def :
    restrictScalarsComplexStructure L =
      { toFun := fun x ↦ (RestrictScalars.addEquiv ℝ ℂ L).symm
          (Complex.I • RestrictScalars.addEquiv ℝ ℂ L x)
        map_add' := fun _ _ ↦ by simp [smul_add]
        map_smul' := fun r x ↦ by
          apply (RestrictScalars.addEquiv ℝ ℂ L).injective
          simp only [RingHom.id_apply, AddEquiv.apply_symm_apply, RestrictScalars.addEquiv_map_smul,
            smul_comm Complex.I (algebraMap ℝ ℂ r)] } := rfl

@[simp, grind =]
theorem restrictScalarsComplexStructure_apply (x : RestrictScalars ℝ ℂ L) :
    restrictScalarsComplexStructure L x =
      (RestrictScalars.addEquiv ℝ ℂ L).symm (Complex.I • RestrictScalars.addEquiv ℝ ℂ L x) := rfl

/-- For any complex Lie algebra `L`, multiplication by `Complex.I` on `RestrictScalars ℝ ℂ L` is a
bi-invariant complex structure. -/
theorem isBiInvariantComplexStructure_restrictScalarsComplexStructure :
    IsBiInvariantComplexStructure (restrictScalarsComplexStructure L) := by
  refine isBiInvariantComplexStructure_of_comp_self_eq_neg_id ?_ ?_
  · ext x
    change (RestrictScalars.addEquiv ℝ ℂ L).symm
        (Complex.I • RestrictScalars.addEquiv ℝ ℂ L
          ((RestrictScalars.addEquiv ℝ ℂ L).symm
            (Complex.I • RestrictScalars.addEquiv ℝ ℂ L x))) = -x
    rw [AddEquiv.apply_symm_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      AddEquiv.symm_apply_apply]
  · intro x y
    change (RestrictScalars.addEquiv ℝ ℂ L).symm
        (Complex.I • ⁅RestrictScalars.addEquiv ℝ ℂ L x, RestrictScalars.addEquiv ℝ ℂ L y⁆) =
      (RestrictScalars.addEquiv ℝ ℂ L).symm
        ⁅Complex.I • RestrictScalars.addEquiv ℝ ℂ L x, RestrictScalars.addEquiv ℝ ℂ L y⁆
    rw [smul_lie]

end RestrictScalarsComplex

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Positive and negative `[Nontrivial]` witnesses for complex structures, splitting complex
subalgebras, equivalence, and bi-invariance on `ℝ × ℝ` and `RestrictScalars ℝ ℂ ℂ`. -/
theorem complexSubalgebraWitness :
    (∃ hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (ℝ × ℝ))
          (LinearMap.stdComplexEnd ℝ),
        (complexLieSubalgebraOfStructure hJ).IsComplexSplitting) ∧
      ¬ (⊥ : LieSubalgebra ℂ (ℂ ⊗[ℝ] (ℝ × ℝ))).IsComplexSplitting ∧
      IsBiInvariantComplexStructure (restrictScalarsComplexStructure ℂ) ∧
      ¬ IsBiInvariantComplexStructure (0 : Module.End ℝ (ℝ × ℝ)) ∧
      AreEquivComplexStructures (LinearMap.stdComplexEnd ℝ) (LinearMap.stdComplexEnd ℝ) ∧
      ¬ AreEquivComplexStructures (LinearMap.stdComplexEnd ℝ) (0 : Module.End ℝ (ℝ × ℝ)) := by
  have habel : ∀ x y : ℝ × ℝ,
      LieAlgebra.lieBracket ℝ (ℝ × ℝ) (LinearMap.stdComplexEnd ℝ x)
        (LinearMap.stdComplexEnd ℝ y) = LieAlgebra.lieBracket ℝ (ℝ × ℝ) x y := fun x y ↦ by
    change LinearMap.stdComplexEnd ℝ x * LinearMap.stdComplexEnd ℝ y -
        LinearMap.stdComplexEnd ℝ y * LinearMap.stdComplexEnd ℝ x = x * y - y * x
    rw [mul_comm (LinearMap.stdComplexEnd ℝ x), sub_self, mul_comm x, sub_self]
  have hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (ℝ × ℝ))
      (LinearMap.stdComplexEnd ℝ) :=
    (LinearMap.isComplexLieStructure_of_abelian
      (LinearMap.ext fun p ↦ by ext <;> simp) habel).1
  refine ⟨⟨hJ, isComplexSplitting_complexLieSubalgebraOfStructure hJ⟩, ?_,
    isBiInvariantComplexStructure_restrictScalarsComplexStructure ℂ, ?_,
    AreEquivComplexStructures.refl _, ?_⟩
  · intro hbot
    have hdim := hbot.two_mul_finrank
    have h0 : Module.finrank ℂ (⊥ : LieSubalgebra ℂ (ℂ ⊗[ℝ] (ℝ × ℝ))) = 0 := by
      change Module.finrank ℂ (⊥ : Submodule ℂ (ℂ ⊗[ℝ] (ℝ × ℝ))) = 0
      exact finrank_bot ℂ (ℂ ⊗[ℝ] (ℝ × ℝ))
    have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod, Module.finrank_self]
    omega
  · intro h0
    have hsq := congrArg Prod.fst (LinearMap.congr_fun h0.1.1 (1, 0))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_zero, Prod.fst_neg] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  · rintro ⟨F, hF⟩
    have h1 := LinearMap.congr_fun hF (1, 0)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LinearMap.stdComplexEnd_apply, LinearMap.zero_apply, neg_zero] at h1
    have h0 : ((0 : ℝ), (1 : ℝ)) = (0, 0) := F.injective (h1.trans (map_zero F).symm)
    exact one_ne_zero (congrArg Prod.snd h0)

end Witnesses

end LieAlgebra
