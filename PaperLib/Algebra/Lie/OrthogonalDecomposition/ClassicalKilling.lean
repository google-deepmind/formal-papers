/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.Algebra.Lie.Symplectic.Coordinates

import Mathlib.Data.Sym.Card
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap

/-!
# Bases, Ranks, and Killing Forms of the Classical Matrix Lie Algebras

This file develops explicit `R`-bases, finite-free structure, ranks, and exact Killing form
formulas for the classical matrix Lie algebras `LieAlgebra.SpecialLinear.sl n R`,
`LieAlgebra.Symplectic.sp l R`, and `LieAlgebra.Orthogonal.so n R` over arbitrary commutative
rings `R`.

## Main definitions

* `PaperLib.LieAlgebra.SpecialLinear.slBasis`: explicit `R`-basis of `sl n R` (given a basepoint
  `i₀ : n`) consisting of off-diagonal matrix units `single p.1 p.2 _ 1` and diagonal differences
  `singleSubSingle p.1 i₀ 1`.
* `PaperLib.LieAlgebra.Orthogonal.skewSingle`: elementary skew-symmetric generator `Eᵢⱼ - Eⱼᵢ` in
  `so n R`, with complete `@[simp]` evaluation, antisymmetry, trace-orthogonality, and commutator
  bracket APIs.
* `PaperLib.LieAlgebra.Orthogonal.soEquiv`, `PaperLib.LieAlgebra.Orthogonal.soBasis`: coordinate
  equivalence and explicit `R`-basis of strictly upper-triangular `skewSingle` elements for
  `so n R` when `IsUnit (2 : R)`.

## Main results

* `PaperLib.LieAlgebra.SpecialLinear.killingForm_apply`: unconditional over every commutative ring
  `R`, `killingForm R (sl n R) X Y = 2 * Fintype.card n * ((X : Matrix n n R) * Y).trace`.
* `PaperLib.LieAlgebra.Symplectic.instModuleFreeSp`,
  `PaperLib.LieAlgebra.Symplectic.instModuleFiniteSp`,
  `TauCeti.LieAlgebra.Symplectic.finrank_sp`: `sp l R` is finite and free over every commutative
  ring `R` with rank `Fintype.card l * (2 * Fintype.card l + 1)`.
* `PaperLib.LieAlgebra.Symplectic.two_mul_killingForm_apply_ring`,
  `PaperLib.LieAlgebra.Symplectic.killingForm_apply_of_isUnit_two`: exact Killing form formulas
  `2 * killingForm R (sp l R) X Y = 2 * ((2 * Fintype.card l + 2) * (X * Y).trace)` over every
  commutative ring `R`, and `killingForm R (sp l R) X Y = (2 * Fintype.card l + 2) * (X * Y).trace`
  when `IsUnit (2 : R)`.
* `PaperLib.LieAlgebra.Orthogonal.free_so_of_isUnit_two`,
  `PaperLib.LieAlgebra.Orthogonal.finite_so_of_isUnit_two`,
  `PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two`,
  `PaperLib.LieAlgebra.Orthogonal.killingForm_apply_of_isUnit_two`: when `IsUnit (2 : R)`,
  `so n R` is finite and free of rank `(Fintype.card n).choose 2` with Killing form
  `((Fintype.card n : R) - 2) * ((X : Matrix n n R) * Y).trace`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras: Chapters 1–3*, Springer, 1989.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer, 1972.
* A. I. Kostrikin and P. H. Tiep, *Orthogonal Decompositions and Integral Lattices*, De Gruyter,
  1994.
* G. B. Seligman, *Modular Lie Algebras*, Springer, 1967.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Special linear Lie algebra `sl n R` -/

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinear

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The explicit `R`-basis of `sl n R` attached to a basepoint `i₀ : n`, indexed by
`{p : n × n // p ≠ (i₀, i₀)}`: off-diagonal pairs give `single p.1 p.2 _ 1` and diagonal pairs
`(i, i)` with `i ≠ i₀` give `singleSubSingle i i₀ 1`. -/
noncomputable def slBasis (i₀ : n) :
    Module.Basis {p : n × n // p ≠ (i₀, i₀)} R (sl n R) :=
  Module.Basis.ofEquivFun (TauCeti.specialLinearEntryEquiv (R := R) i₀)

@[simp]
theorem slBasis_repr (i₀ : n) (X : sl n R) (p : {p : n × n // p ≠ (i₀, i₀)}) :
    (slBasis (R := R) i₀).repr X p = X.val p.1.1 p.1.2 := by
  rw [slBasis, Module.Basis.ofEquivFun_repr_apply, TauCeti.specialLinearEntryEquiv_apply]

@[simp]
theorem slBasis_apply_of_ne (i₀ : n) (p : {p : n × n // p ≠ (i₀, i₀)}) (h : p.1.1 ≠ p.1.2) :
    slBasis (R := R) i₀ p = single p.1.1 p.1.2 h 1 := by
  apply (TauCeti.specialLinearEntryEquiv (R := R) i₀).injective
  ext q
  rw [TauCeti.specialLinearEntryEquiv_apply, ← slBasis_repr, Module.Basis.repr_self,
    TauCeti.specialLinearEntryEquiv_apply, val_single, Matrix.single_apply, Finsupp.single_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hneq : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
      rintro ⟨h1, h2⟩
      exact hpq (Subtype.ext (Prod.ext h1 h2))
    simp [hpq, hneq]

@[simp]
theorem slBasis_apply_diag (i₀ : n) (p : {p : n × n // p ≠ (i₀, i₀)}) (h : p.1.1 = p.1.2) :
    slBasis (R := R) i₀ p = singleSubSingle p.1.1 i₀ 1 := by
  apply (TauCeti.specialLinearEntryEquiv (R := R) i₀).injective
  ext q
  rw [TauCeti.specialLinearEntryEquiv_apply, ← slBasis_repr, Module.Basis.repr_self,
    TauCeti.specialLinearEntryEquiv_apply, val_singleSubSingle, Matrix.sub_apply,
    Matrix.single_apply, Matrix.single_apply, Finsupp.single_apply]
  have hq : ¬ (i₀ = q.1.1 ∧ i₀ = q.1.2) := by
    rintro ⟨h1, h2⟩
    exact q.2 (Prod.ext h1.symm h2.symm)
  rw [ite_eq_right hq, sub_zero]
  by_cases hpq : p = q
  · subst hpq; simp [h]
  · have hneq : ¬ (p.1.1 = q.1.1 ∧ p.1.1 = q.1.2) := by
      rintro ⟨h1, h2⟩
      exact hpq (Subtype.ext (Prod.ext h1 (h.symm.trans h2)))
    simp [hpq, hneq]

/-- Projection `Z ↦ Z - Z.trace • E_{i₀, i₀}` from `gl n R` onto `sl n R` for a chosen basepoint
`i₀ : n`. -/
private def slProj (i₀ : n) : Matrix n n R →ₗ[R] sl n R where
  toFun Z := ⟨Z - Z.trace • Matrix.single i₀ i₀ (1 : R), by
    rw [mem_sl_iff]
    simp⟩
  map_add' Z W := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, trace_add, add_smul]
    abel
  map_smul' c Z := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, trace_smul, smul_eq_mul, smul_sub, smul_smul]

/-- **The Killing form of `sl n R`**: unconditionally over every commutative ring `R`,
`κ(X, Y) = 2 * card n * trace (X * Y)`. -/
theorem killingForm_apply (X Y : sl n R) :
    killingForm R (sl n R) X Y =
      2 * Fintype.card n * ((X : Matrix n n R) * Y).trace := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have : Subsingleton (sl n R) := inferInstance
    rw [killingForm_apply_apply]
    have htr : LinearMap.trace R (sl n R) (ad R (sl n R) X ∘ₗ ad R (sl n R) Y) = 0 := by
      have : ad R (sl n R) X ∘ₗ ad R (sl n R) Y = 0 := Subsingleton.elim _ _
      rw [this, map_zero]
    rw [htr, Fintype.card_eq_zero]
    simp
  · set L : Matrix n n R →ₗ[R] Matrix n n R :=
      ad R (Matrix n n R) (X : Matrix n n R) ∘ₗ ad R (Matrix n n R) (Y : Matrix n n R)
    have hrestrict : slProj (R := R) i₀ ∘ₗ L ∘ₗ (sl n R).incl.toLinearMap =
        ad R (sl n R) X ∘ₗ ad R (sl n R) Y := by
      ext1 W
      apply Subtype.ext
      simp [slProj, L]
    have hproj_L : (sl n R).incl.toLinearMap ∘ₗ slProj (R := R) i₀ ∘ₗ L = L := by
      ext1 Z
      have hLZ : (L Z).trace = 0 := by
        simp [L, ad_apply, matrix_trace_commutator_zero]
      simp [slProj, hLZ]
    rw [killingForm_apply_apply, ← hrestrict, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm', hproj_L]
    have hgl := Matrix.killingForm_apply (X : Matrix n n R) (Y : Matrix n n R)
    rw [killingForm_apply_apply] at hgl
    have hX : (X : Matrix n n R).trace = 0 := mem_sl_iff.mp X.2
    rw [hgl, hX]
    ring

/-- Concrete witness on `sl (Fin 2) (ZMod 5)`: the Killing form of `E₀₀ - E₁₁` with itself is
`2 * 2 * 2 = 3` in `ZMod 5`. -/
private theorem killingForm_sl_zmod5_witness :
    killingForm (ZMod 5) (sl (Fin 2) (ZMod 5))
      (singleSubSingle (0 : Fin 2) 1 1) (singleSubSingle (0 : Fin 2) 1 1) = 3 := by
  rw [killingForm_apply]
  have htr : ((singleSubSingle (R := ZMod 5) (0 : Fin 2) 1 1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (singleSubSingle (R := ZMod 5) (0 : Fin 2) 1 1 : Matrix (Fin 2) (Fin 2) (ZMod 5))).trace =
      2 := by
    simp only [val_singleSubSingle, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply]
    decide
  rw [htr, Fintype.card_fin]
  decide

end PaperLib.LieAlgebra.SpecialLinear

/-! ## Symplectic Lie algebra `sp l R` -/

namespace PaperLib.LieAlgebra.Symplectic

open _root_.LieAlgebra _root_.LieAlgebra.Symplectic

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- `sp l R` is a free `R`-module over every commutative ring `R`, via
`TauCeti.LieAlgebra.Symplectic.rootEntryBasis`. -/
scoped instance instModuleFreeSp : Module.Free R (sp l R) :=
  Module.Free.of_basis (TauCeti.LieAlgebra.Symplectic.rootEntryBasis l R)

/-- `sp l R` is a finite `R`-module over every commutative ring `R`, via
`TauCeti.LieAlgebra.Symplectic.rootEntryBasis`. -/
scoped instance instModuleFiniteSp : Module.Finite R (sp l R) :=
  Module.Finite.of_basis (TauCeti.LieAlgebra.Symplectic.rootEntryBasis l R)

/-- The linear involution `Z ↦ J Zᵀ J` on `(2l) × (2l)` matrices, whose fixed points form
`sp l R`. -/
private noncomputable def jConj :
    Matrix (l ⊕ l) (l ⊕ l) R →ₗ[R] Matrix (l ⊕ l) (l ⊕ l) R :=
  LinearMap.mulLeft R (J l R) ∘ₗ LinearMap.mulRight R (J l R) ∘ₗ
    (transposeLinearEquiv (l ⊕ l) (l ⊕ l) R R).toLinearMap

private theorem jConj_apply (Z : Matrix (l ⊕ l) (l ⊕ l) R) :
    jConj Z = J l R * Zᵀ * J l R := by
  simp [jConj, mul_assoc]

private theorem jConj_jConj (Z : Matrix (l ⊕ l) (l ⊕ l) R) :
    jConj (jConj Z) = Z := by
  simp only [jConj_apply, transpose_mul, J_transpose, transpose_transpose, neg_mul, mul_neg,
    neg_neg, ← mul_assoc]
  simpa only [mul_assoc] using J_mul_mul_J_mul_J Z

/-- The map `Z ↦ Z + J Zᵀ J` into `sp l R`, acting as multiplication by `2` on `sp l R`. -/
private noncomputable def symmetrize : Matrix (l ⊕ l) (l ⊕ l) R →ₗ[R] sp l R where
  toFun Z := ⟨Z + jConj Z, by
    rw [mem_sp_iff_J_mul_transpose_mul_J_eq, ← jConj_apply, map_add, jConj_jConj, add_comm]⟩
  map_add' Z W := by
    apply Subtype.ext
    simp only [map_add, AddMemClass.coe_add]
    abel
  map_smul' c Z := by
    apply Subtype.ext
    simp

private theorem coe_symmetrize_apply (Z : Matrix (l ⊕ l) (l ⊕ l) R) :
    (symmetrize Z : Matrix (l ⊕ l) (l ⊕ l) R) = Z + jConj Z :=
  rfl

private theorem trace_jConj_comp (A B : Matrix (l ⊕ l) (l ⊕ l) R) :
    LinearMap.trace R _ (jConj ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      -(J l R * Bᵀ * J l R * A).trace := by
  have h : jConj ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B =
      LinearMap.mulLeft R (J l R * Bᵀ) ∘ₗ LinearMap.mulRight R (Aᵀ * J l R) ∘ₗ
        (transposeLinearEquiv (l ⊕ l) (l ⊕ l) R R).toLinearMap := by
    ext1 Z
    simp [jConj_apply, transpose_mul, mul_assoc]
  rw [h, trace_mulLeft_comp_mulRight_comp_transpose]
  simp [transpose_mul, J_transpose, mul_assoc]

private theorem trace_jConj_comp_ad_comp_ad {A B : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : A ∈ sp l R) (hB : B ∈ sp l R) :
    LinearMap.trace R _ (jConj ∘ₗ ad R _ A ∘ₗ ad R _ B) = 4 * (A * B).trace := by
  have hA' := (mem_sp_iff_J_mul_transpose_mul_J_eq A).mp hA
  have hB' := (mem_sp_iff_J_mul_transpose_mul_J_eq B).mp hB
  have hBA : J l R * (B * A)ᵀ * J l R = -(A * B) := by
    calc J l R * (B * A)ᵀ * J l R = J l R * Aᵀ * -(J l R * J l R) * Bᵀ * J l R := by
          rw [transpose_mul, J_squared]; noncomm_ring
      _ = -((J l R * Aᵀ * J l R) * (J l R * Bᵀ * J l R)) := by noncomm_ring
      _ = -(A * B) := by rw [hA', hB']
  have hl : jConj ∘ₗ LinearMap.mulLeft R (A * B) =
      jConj ∘ₗ LinearMap.mulLeft R (A * B) ∘ₗ LinearMap.mulRight R 1 := by
    ext1 Z; simp
  have hr : jConj ∘ₗ LinearMap.mulRight R (B * A) =
      jConj ∘ₗ LinearMap.mulLeft R 1 ∘ₗ LinearMap.mulRight R (B * A) := by
    ext1 Z; simp
  rw [ad_comp_ad]
  simp only [LinearMap.comp_add, LinearMap.comp_sub, map_add, map_sub]
  rw [hl, hr]
  simp only [trace_jConj_comp, transpose_one, mul_one, hA', hB', hBA, J_squared, neg_mul, one_mul,
    trace_neg, neg_neg, trace_mul_comm B A]
  ring

/-- Over every commutative ring `R`, twice the Killing form of `sp l R` equals
`2 * ((2 * card l + 2) * trace (X * Y))`. -/
theorem two_mul_killingForm_apply_ring (X Y : sp l R) :
    2 * killingForm R (sp l R) X Y =
      2 * ((2 * Fintype.card l + 2) * ((X : Matrix (l ⊕ l) (l ⊕ l) R) * Y).trace) := by
  set L := ad R (Matrix (l ⊕ l) (l ⊕ l) R) X ∘ₗ ad R (Matrix (l ⊕ l) (l ⊕ l) R) Y with hL
  have h1 : symmetrize ∘ₗ L ∘ₗ (sp l R).incl.toLinearMap =
      (2 : R) • (ad R (sp l R) X ∘ₗ ad R (sp l R) Y) := by
    ext1 W
    have hW : jConj (L W) = L W := by
      rw [jConj_apply, ← mem_sp_iff_J_mul_transpose_mul_J_eq]
      exact (sp l R).lie_mem X.2 ((sp l R).lie_mem Y.2 W.2)
    apply Subtype.ext
    simp only [LinearMap.comp_apply, coe_symmetrize_apply, LinearMap.smul_apply,
      LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, hW]
    simp [hL, two_smul]
  have h2 : (sp l R).incl.toLinearMap ∘ₗ symmetrize = LinearMap.id + jConj := by
    ext1 Z; simp [coe_symmetrize_apply]
  have htrace : LinearMap.trace R _ (symmetrize ∘ₗ L ∘ₗ (sp l R).incl.toLinearMap) =
      LinearMap.trace R _ L + LinearMap.trace R _ (jConj ∘ₗ L) := by
    rw [← LinearMap.comp_assoc, ← LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2,
      LinearMap.add_comp, map_add, LinearMap.id_comp]
  rw [h1, map_smul, smul_eq_mul, ← killingForm_apply_apply] at htrace
  rw [htrace, hL, ← killingForm_apply_apply, Matrix.killingForm_apply,
    trace_eq_zero_of_mem_sp X.2, Fintype.card_sum, trace_jConj_comp_ad_comp_ad X.2 Y.2]
  push_cast
  ring

/-- **The Killing form of `sp l R` over a commutative ring with `2` invertible**:
`κ(X, Y) = (2 * card l + 2) * trace (X * Y)`. -/
theorem killingForm_apply_of_isUnit_two (h2 : IsUnit (2 : R)) (X Y : sp l R) :
    killingForm R (sp l R) X Y =
      (2 * Fintype.card l + 2) * ((X : Matrix (l ⊕ l) (l ⊕ l) R) * Y).trace :=
  h2.mul_left_cancel (two_mul_killingForm_apply_ring X Y)

/-- Concrete witness on `sp (Fin 1) (ZMod 5)`: on `diag(1, -1)` the Killing form evaluates to
`(2 * 1 + 2) * 2 = 3` in `ZMod 5` (distinct from `(4 * 1 + 2) * 2 = 2`). -/
private theorem killingForm_sp_zmod5_witness :
    let H : sp (Fin 1) (ZMod 5) :=
      ⟨Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1,
        Matrix.single_inl_inl_sub_single_inr_inr_mem_sp 0 0⟩
    killingForm (ZMod 5) (sp (Fin 1) (ZMod 5)) H H = 3 := by
  intro H
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  rw [killingForm_apply_of_isUnit_two h2]
  have htr : ((H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 5)) *
      (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 5))).trace = 2 := by
    simp only [H, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply]
    decide
  rw [htr, Fintype.card_fin]
  decide

end PaperLib.LieAlgebra.Symplectic

/-! ## Orthogonal Lie algebra `so n R` -/

namespace PaperLib.LieAlgebra.Orthogonal

open _root_.LieAlgebra _root_.LieAlgebra.Orthogonal

section

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The elementary skew-symmetric generator `Eᵢⱼ - Eⱼᵢ` in `so n R`. -/
def skewSingle (i j : n) : so n R :=
  ⟨Matrix.single i j (1 : R) - Matrix.single j i (1 : R), by
    rw [mem_so, transpose_sub, transpose_single, transpose_single, neg_sub]⟩

/-- Definitional formula for the underlying matrix of `skewSingle`. -/
theorem skewSingle_def (i j : n) :
    (skewSingle (R := R) i j : Matrix n n R) = Matrix.single i j 1 - Matrix.single j i 1 := by
  rfl

@[simp, grind =]
theorem val_skewSingle (i j : n) :
    (skewSingle (R := R) i j : Matrix n n R) = Matrix.single i j 1 - Matrix.single j i 1 := by
  rfl

@[simp, grind =]
theorem skewSingle_apply (i j a b : n) :
    (skewSingle (R := R) i j : Matrix n n R) a b =
      (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0) := by
  simp only [val_skewSingle, Matrix.sub_apply, Matrix.single_apply, eq_comm]

@[simp]
theorem skewSingle_self (i : n) : skewSingle (R := R) i i = 0 := by
  apply Subtype.ext
  simp

theorem skewSingle_swap (i j : n) : skewSingle (R := R) j i = -skewSingle i j := by
  apply Subtype.ext
  simp [neg_sub]

/-- Distinct unordered pairs `{i, j} ≠ {k, l}` have trace-orthogonal elementary generators
`trace (skewSingle i j * skewSingle k l) = 0`. -/
theorem trace_skewSingle_mul_skewSingle_eq_zero {i j k l : n} (h : s(i, j) ≠ s(k, l)) :
    ((skewSingle (R := R) i j : Matrix n n R) *
      (skewSingle (R := R) k l : Matrix n n R)).trace = 0 := by
  have h1 : ¬ (i = k ∧ j = l) := fun ⟨hik, hjl⟩ ↦ h (by rw [hik, hjl])
  have h2 : ¬ (i = l ∧ j = k) := fun ⟨hil, hjk⟩ ↦ h (by rw [hil, hjk, Sym2.eq_swap])
  simp only [val_skewSingle, mul_sub, sub_mul, trace_sub]
  have htr : ∀ a b c d : n,
      (Matrix.single a b (1 : R) * Matrix.single c d 1).trace =
        if b = c ∧ a = d then 1 else 0 := by
    intro a b c d
    by_cases hbc : b = c
    · subst hbc
      rw [single_mul_single_same, one_mul]
      by_cases had : a = d
      · subst had; simp
      · simp [had]
    · rw [single_mul_single_of_ne (h := hbc)]
      simp [hbc]
  simp only [htr]
  split_ifs <;> simp_all

/-- Commutator of adjacent elementary skew-symmetric generators:
`⁅skewSingle i j, skewSingle j l⁆ = skewSingle i l` when `i ≠ j` and `j ≠ l`. -/
theorem lie_skewSingle_skewSingle_of_eq {i j l : n} (hij : i ≠ j) (hjl : j ≠ l) :
    ⁅skewSingle (R := R) i j, skewSingle (R := R) j l⁆ = skewSingle (R := R) i l := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_skewSingle, val_skewSingle, val_skewSingle]
  simp only [sub_lie, lie_sub, Matrix.lie_single_single, hij, hij.symm, hjl, hjl.symm,
    ite_true, ite_false, one_mul, sub_zero, zero_sub]
  by_cases hil : i = l
  · subst hil; simp
  · simp [hil, Ne.symm hil]

/-- Commutator of disjoint elementary skew-symmetric generators vanishes. -/
theorem lie_skewSingle_skewSingle_of_disjoint {i j k l : n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅skewSingle (R := R) i j, skewSingle (R := R) k l⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_skewSingle, val_skewSingle, ZeroMemClass.coe_zero]
  simp [sub_lie, lie_sub, Matrix.lie_single_single, hik, hik.symm, hil, hil.symm, hjk, hjk.symm,
    hjl, hjl.symm]

/-- Diagonal entries of a skew-symmetric matrix vanish when `2` is a unit in `R`. -/
theorem diag_eq_zero_of_mem_so (h2 : IsUnit (2 : R)) {A : Matrix n n R} (hA : A ∈ so n R)
    (i : n) : A i i = 0 := by
  have hskew : A i i = -A i i := by
    have h := congrFun (congrFun (mem_so n R A |>.mp hA) i) i
    simpa [Matrix.transpose_apply] using h
  have htwo : (2 : R) * A i i = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hskew
  exact h2.mul_left_cancel (by simpa using htwo)

/-- Coordinate equivalence identifying `so n R` with strictly upper-triangular entry functions
when `n` is linearly ordered and `2` is a unit in `R`. -/
def soEquiv [LinearOrder n] (h2 : IsUnit (2 : R)) :
    so n R ≃ₗ[R] ({p : n × n // p.1 < p.2} → R) where
  toFun A p := A.val p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨Matrix.of fun i j ↦
    if h : i < j then c ⟨(i, j), h⟩
    else if h' : j < i then -c ⟨(j, i), h'⟩
    else 0, by
      rw [mem_so]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt.mpr hij.le]
      · simp
      · simp [hji, not_lt.mpr hji.le]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [diag_eq_zero_of_mem_so h2 A.2 i]
    · have hskew : A.val i j = -A.val j i := by
        have h := congrFun (congrFun ((mem_so n R A.val).mp A.2) j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact h
      simp [hji, not_lt.mpr hji.le, hskew]
  right_inv c := by
    funext p
    simp [p.2]

@[simp]
theorem soEquiv_apply [LinearOrder n] (h2 : IsUnit (2 : R)) (A : so n R)
    (p : {p : n × n // p.1 < p.2}) :
    soEquiv h2 A p = A.val p.1.1 p.1.2 := by
  rfl

/-- Explicit `R`-basis of `so n R` consisting of the strictly upper-triangular elementary
skew-symmetric generators `skewSingle p.1.1 p.1.2`, when `n` is linearly ordered and `2` is a
unit in `R`. -/
noncomputable def soBasis [LinearOrder n] (h2 : IsUnit (2 : R)) :
    Module.Basis {p : n × n // p.1 < p.2} R (so n R) :=
  Module.Basis.ofEquivFun (soEquiv h2)

@[simp]
theorem soBasis_repr [LinearOrder n] (h2 : IsUnit (2 : R)) (A : so n R)
    (p : {p : n × n // p.1 < p.2}) :
    (soBasis h2).repr A p = A.val p.1.1 p.1.2 := by
  rw [soBasis, Module.Basis.ofEquivFun_repr_apply, soEquiv_apply]

@[simp]
theorem soBasis_apply [LinearOrder n] (h2 : IsUnit (2 : R)) (p : {p : n × n // p.1 < p.2}) :
    soBasis (R := R) h2 p = skewSingle p.1.1 p.1.2 := by
  apply (soEquiv h2).injective
  ext q
  rw [soEquiv_apply, ← soBasis_repr h2, Module.Basis.repr_self, soEquiv_apply, skewSingle_apply,
    Finsupp.single_apply]
  have hswap : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
    rintro ⟨h1, h2'⟩
    exact lt_asymm p.2 (h1 ▸ h2' ▸ q.2)
  rw [ite_eq_right hswap, sub_zero]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hneq : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
      rintro ⟨h1, h2'⟩
      exact hpq (Subtype.ext (Prod.ext h1.symm h2'.symm))
    simp [hpq, hneq]

/-- When `2` is a unit in `R`, `so n R` is a free `R`-module (for any finite index type `n`). -/
theorem free_so_of_isUnit_two (h2 : IsUnit (2 : R)) : Module.Free R (so n R) := by
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  exact Module.Free.of_basis (soBasis h2)

/-- When `2` is a unit in `R`, `so n R` is a finite `R`-module (for any finite index type `n`). -/
theorem finite_so_of_isUnit_two (h2 : IsUnit (2 : R)) : Module.Finite R (so n R) := by
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  exact Module.Finite.of_basis (soBasis h2)

/-- When `2` is a unit in a nontrivial commutative ring `R`, `so n R` has rank
`(card n).choose 2`. -/
theorem finrank_so_of_isUnit_two [Nontrivial R] (h2 : IsUnit (2 : R)) :
    Module.finrank R (so n R) = (Fintype.card n).choose 2 := by
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  rw [Module.finrank_eq_card_basis (soBasis (R := R) h2)]
  have e : {p : n × n // p.1 < p.2} ≃ {s : Finset n // s.card = 2} :=
    { toFun := fun p ↦ ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
      invFun := fun s ↦
        have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
        ⟨(s.1.min' hne, s.1.max' hne), by
          have hle : s.1.min' hne ≤ s.1.max' hne := Finset.min'_le _ _ (Finset.max'_mem _ hne)
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hsub : s.1 ⊆ {s.1.min' hne} := fun x hx ↦
            Finset.mem_singleton.mpr (le_antisymm
              ((Finset.le_max' _ x hx).trans heq.symm.le) (Finset.min'_le _ x hx))
          have hle1 : s.1.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          omega⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        apply Prod.ext
        · simp [Finset.min'_eq_iff, p.2.le]
        · simp [Finset.max'_eq_iff, p.2.le]
      right_inv := fun s ↦ by
        apply Subtype.ext
        obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp s.2
        have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hmin : s.1.min' hne = a := by
            rw [Finset.min'_eq_iff]
            exact ⟨by rw [hs]; simp, fun y hy ↦ by
              rw [hs, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact le_rfl; exact hlt.le]⟩
          have hmax : s.1.max' hne = b := by
            rw [Finset.max'_eq_iff]
            exact ⟨by rw [hs]; simp, fun y hy ↦ by
              rw [hs, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact hlt.le; exact le_rfl]⟩
          change ({s.1.min' hne, s.1.max' hne} : Finset n) = s.1
          rw [hmin, hmax, hs]
        · have hmin : s.1.min' hne = b := by
            rw [Finset.min'_eq_iff]
            exact ⟨by rw [hs]; simp, fun y hy ↦ by
              rw [hs, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact hgt.le; exact le_rfl]⟩
          have hmax : s.1.max' hne = a := by
            rw [Finset.max'_eq_iff]
            exact ⟨by rw [hs]; simp, fun y hy ↦ by
              rw [hs, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact le_rfl; exact hgt.le]⟩
          change ({s.1.min' hne, s.1.max' hne} : Finset n) = s.1
          rw [hmin, hmax, hs, Finset.pair_comm] }
  rw [Fintype.card_congr e]
  have hset : Fintype.card {s : Finset n // s.card = 2} =
      (Finset.univ.powersetCard 2 : Finset (Finset n)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hset, Finset.card_powersetCard, Finset.card_univ]

end

section KillingHelpers

variable {n R : Type*} [CommRing R]

/-- The linear involution `Z ↦ -Zᵀ` on `Matrix n n R`, whose fixed points form `so n R`. -/
private noncomputable def negTranspose : Matrix n n R →ₗ[R] Matrix n n R :=
  -(transposeLinearEquiv n n R R).toLinearMap

private theorem trace_negTranspose_comp [Fintype n] (A B : Matrix n n R) :
    LinearMap.trace R _ (negTranspose ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      -(Bᵀ * A).trace := by
  have h : negTranspose ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B =
      -(LinearMap.mulLeft R Bᵀ ∘ₗ LinearMap.mulRight R Aᵀ ∘ₗ
        (transposeLinearEquiv n n R R).toLinearMap) := by
    ext1 Z
    simp [negTranspose, transpose_mul, mul_assoc]
  rw [h, map_neg, trace_mulLeft_comp_mulRight_comp_transpose, transpose_transpose]

variable [Fintype n] [DecidableEq n]

/-- The skew-symmetrization map `Z ↦ Z - Zᵀ` into `so n R`, acting as multiplication by `2`
on `so n R`. -/
private noncomputable def skewSymmetrize : Matrix n n R →ₗ[R] so n R where
  toFun Z := ⟨Z + negTranspose Z, by
    rw [mem_so]
    simp [negTranspose]⟩
  map_add' Z W := by
    apply Subtype.ext
    simp only [map_add, AddMemClass.coe_add]
    abel
  map_smul' c Z := by
    apply Subtype.ext
    simp

private theorem coe_skewSymmetrize_apply (Z : Matrix n n R) :
    (skewSymmetrize Z : Matrix n n R) = Z + negTranspose Z :=
  rfl

private theorem trace_negTranspose_comp_ad_comp_ad {A B : Matrix n n R}
    (hA : A ∈ so n R) (hB : B ∈ so n R) :
    LinearMap.trace R _ (negTranspose ∘ₗ ad R _ A ∘ₗ ad R _ B) = -4 * (A * B).trace := by
  have hA' : Aᵀ = -A := (mem_so n R A).mp hA
  have hB' : Bᵀ = -B := (mem_so n R B).mp hB
  have hl : negTranspose ∘ₗ LinearMap.mulLeft R (A * B) =
      negTranspose ∘ₗ LinearMap.mulLeft R (A * B) ∘ₗ LinearMap.mulRight R 1 := by
    ext1 Z; simp
  have hr : negTranspose ∘ₗ LinearMap.mulRight R (B * A) =
      negTranspose ∘ₗ LinearMap.mulLeft R 1 ∘ₗ LinearMap.mulRight R (B * A) := by
    ext1 Z; simp
  rw [ad_comp_ad]
  simp only [LinearMap.comp_add, LinearMap.comp_sub, map_add, map_sub]
  rw [hl, hr]
  simp only [trace_negTranspose_comp, transpose_one, transpose_mul, hA', hB', mul_one, one_mul,
    neg_mul, mul_neg, neg_neg, trace_neg, trace_mul_comm B A]
  ring

/-- **The Killing form of `so n R` over a commutative ring with `2` invertible**:
`κ(X, Y) = (card n - 2) * trace (X * Y)`. -/
theorem killingForm_apply_of_isUnit_two (h2 : IsUnit (2 : R)) (X Y : so n R) :
    killingForm R (so n R) X Y =
      ((Fintype.card n : R) - 2) * ((X : Matrix n n R) * Y).trace := by
  have _ : Module.Free R (so n R) := free_so_of_isUnit_two h2
  have _ : Module.Finite R (so n R) := finite_so_of_isUnit_two h2
  have htrX : (X : Matrix n n R).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ ↦ diag_eq_zero_of_mem_so h2 X.2 i
  set L := ad R (Matrix n n R) (X : Matrix n n R) ∘ₗ ad R (Matrix n n R) (Y : Matrix n n R) with hL
  have h1 : skewSymmetrize ∘ₗ L ∘ₗ (so n R).incl.toLinearMap =
      (2 : R) • (ad R (so n R) X ∘ₗ ad R (so n R) Y) := by
    ext1 W
    have hW : negTranspose (L (W : Matrix n n R)) = L W := by
      have hmem : L (W : Matrix n n R) ∈ so n R := (so n R).lie_mem X.2 ((so n R).lie_mem Y.2 W.2)
      simp [negTranspose, (mem_so n R _).mp hmem]
    apply Subtype.ext
    simp only [LinearMap.comp_apply, coe_skewSymmetrize_apply, LinearMap.smul_apply,
      LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, hW]
    simp [hL, two_smul]
  have h2map : (so n R).incl.toLinearMap ∘ₗ skewSymmetrize = LinearMap.id + negTranspose := by
    ext1 Z; simp [coe_skewSymmetrize_apply]
  have htrace : LinearMap.trace R _ (skewSymmetrize ∘ₗ L ∘ₗ (so n R).incl.toLinearMap) =
      LinearMap.trace R _ L + LinearMap.trace R _ (negTranspose ∘ₗ L) := by
    rw [← LinearMap.comp_assoc, ← LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2map,
      LinearMap.add_comp, map_add, LinearMap.id_comp]
  rw [h1, map_smul, smul_eq_mul, ← killingForm_apply_apply] at htrace
  apply h2.mul_left_cancel
  rw [htrace, hL, ← killingForm_apply_apply, Matrix.killingForm_apply, htrX,
    trace_negTranspose_comp_ad_comp_ad X.2 Y.2]
  ring

/-- Concrete witness on `so (Fin 3) (ZMod 5)`: the Killing form of `skewSingle 0 1` with itself
is `(3 - 2) * (-2) = 3` in `ZMod 5`. -/
private theorem killingForm_so_zmod5_witness :
    killingForm (ZMod 5) (so (Fin 3) (ZMod 5))
      (skewSingle (0 : Fin 3) 1) (skewSingle (0 : Fin 3) 1) = 3 := by
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  rw [killingForm_apply_of_isUnit_two h2]
  have htr : ((skewSingle (R := ZMod 5) (0 : Fin 3) 1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) *
      (skewSingle (R := ZMod 5) (0 : Fin 3) 1 : Matrix (Fin 3) (Fin 3) (ZMod 5))).trace = -2 := by
    simp only [val_skewSingle, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply]
    decide
  rw [htr, Fintype.card_fin]
  decide

end KillingHelpers

end PaperLib.LieAlgebra.Orthogonal
