/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.MinimalReduction
public import PaperLib.RingTheory.Gorenstein.Linkage
public import PaperLib.RingTheory.GradedAlgebra.Noetherian
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import PaperLib.RingTheory.Gorenstein.ColonDuality

/-!
# Associated Graded Rings of Multiplicative Filtrations, Normal Tangent Cones, and Good Ideals

This module constructs the associated graded ring `Ideal.IsMulFiltration.AssociatedGraded F` of an
arbitrary multiplicative ideal filtration `F : ℕ → Ideal R`, establishes the Valabrega–Valla
regularity criterion for degree-`1` initial forms, develops the normal filtration
`Ideal.normalFiltration I` and normal tangent cone `Ideal.NormalTangentCone I`, introduces
positive-threshold reduction numbers and normal reduction numbers (`r_Q(I)`, `r(I)`, `nr_Q(I)`,
`\bar{r}_Q(I) ≥ 1`) with Valabrega–Valla collapse, characterizes Goto–Iai–Watanabe good ideals via
Artinian Gorenstein linkage colengths, and provides `[Nontrivial]` witnesses over `ZMod 4`,
`ZMod 8`, and `ℤ`.

## Main declarations

* `Ideal.IsMulFiltration.GradedPiece`, `Ideal.IsMulFiltration.gradedMk`,
  `Ideal.IsMulFiltration.gradedPieceEquivMapMk`,
  `Ideal.IsMulFiltration.length_gradedPiece_add_length_quotient`,
  `Ideal.IsMulFiltration.AssociatedGraded`, `Ideal.IsMulFiltration.AssociatedGraded.mk`,
  `Ideal.IsMulFiltration.gradedPieceZeroRingEquiv`,
  `Ideal.IsMulFiltration.instIsLocalRingGradeZero`,
  `Ideal.IsMulFiltration.associatedGradedAlgEquivOfEq`,
  `Ideal.IsMulFiltration.associatedGradedPowAlgEquiv`.
* `Ideal.IsMulFiltration.isLeftRegular_mk_one_iff`,
  `Ideal.IsMulFiltration.inf_span_singleton_eq_mul_of_isLeftRegular_mk_one`,
  `Ideal.IsMulFiltration.isLeftRegular_mk_one_of_isSMulRegular`,
  `Ideal.IsMulFiltration.isLeftRegular_mk_one_iff_inf_span_singleton_eq`.
* `Ideal.normalFiltration`, `Ideal.instIsMulFiltrationNormalFiltration`, `Ideal.NormalTangentCone`,
  `Ideal.normalTangentConeAlgEquivAssociatedGraded`.
* `Ideal.HasPosReduction`, `Ideal.posReductionNumber`, `Ideal.minPosReductionNumber`,
  `Ideal.HasRelNormalReduction`, `Ideal.relNormalReductionNumber`, `Ideal.HasNormalReduction`,
  `Ideal.normalReductionNumber`, `Ideal.hasNormalReduction_of_valabregaValla`,
  `Ideal.normalReductionNumber_eq_relNormalReductionNumber_of_valabregaValla`.
* `Ideal.IsGoodIdealWith`, `Ideal.IsGoodIdeal`,
  `Ideal.length_quotient_colon_add_length_quotient_of_isGorensteinArtin`,
  `Ideal.length_map_mk_colon_eq_length_quotient_of_isGorensteinArtin`,
  `Ideal.colon_eq_self_iff_two_mul_length_quotient_eq`,
  `Ideal.isGoodIdealWith_iff_sq_eq_mul_and_two_mul_length_quotient_eq`.
* Witnesses over `ZMod 4`, `ZMod 8`, and `ℤ`: `Ideal.isGoodIdeal_span_two_zmod_four`,
  `Ideal.not_isLeftRegular_mk_one_zmod_four_witness`, `Ideal.not_isGoodIdeal_span_two_zmod_eight`,
  `Ideal.not_isNormalIdeal_span_two_zmod_eight`,
  `Ideal.isLeftRegular_mk_one_normalFiltration_span_two_int`,
  `Ideal.normalReductionNumber_span_two_int`, `Ideal.not_isGoodIdeal_span_two_int`.

## References

* Tomohiro Okuma, Kei-ichi Watanabe, Ken-ichi Yoshida, *Gorensteinness for normal tangent cones
  of elliptic ideals*, arXiv:2302.07991 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial DirectSum
open scoped DirectSum IsLocalRing

/-! ### Associated graded ring of a multiplicative ideal filtration -/

namespace Ideal.IsMulFiltration

section AssociatedGraded

variable {R : Type*} [CommRing R]

/-- The degree-`n` associated graded piece `F n ⧸ F (n + 1)` of an ideal family `F`. -/
@[expose] def GradedPiece (F : ℕ → Ideal R) (n : ℕ) : Type _ :=
  ↥(F n) ⧸ Submodule.comap (F n).subtype (F (n + 1))

/-- Canonical `AddCommGroup` structure on `Ideal.IsMulFiltration.GradedPiece F n`. -/
instance instAddCommGroupGradedPiece (F : ℕ → Ideal R) (n : ℕ) :
    AddCommGroup (GradedPiece F n) :=
  inferInstanceAs (AddCommGroup (↥(F n) ⧸ Submodule.comap (F n).subtype (F (n + 1))))

/-- Canonical `R`-module structure on `Ideal.IsMulFiltration.GradedPiece F n`. -/
instance instModuleGradedPiece (F : ℕ → Ideal R) (n : ℕ) :
    Module R (GradedPiece F n) :=
  inferInstanceAs (Module R (↥(F n) ⧸ Submodule.comap (F n).subtype (F (n + 1))))

/-- Canonical `R`-linear projection `F n →ₗ[R] GradedPiece F n`. -/
@[expose] def gradedMk (F : ℕ → Ideal R) (n : ℕ) :
    ↥(F n) →ₗ[R] GradedPiece F n :=
  Submodule.mkQ (Submodule.comap (F n).subtype (F (n + 1)))

lemma gradedMk_def (F : ℕ → Ideal R) (n : ℕ) :
    gradedMk F n = Submodule.mkQ (Submodule.comap (F n).subtype (F (n + 1))) := (rfl)

/-- Surjectivity of `Ideal.IsMulFiltration.gradedMk F n`. -/
theorem gradedMk_surjective (F : ℕ → Ideal R) (n : ℕ) :
    Function.Surjective (gradedMk F n) :=
  Submodule.mkQ_surjective (Submodule.comap (F n).subtype (F (n + 1)))

@[simp, grind =]
lemma gradedMk_eq_zero_iff (F : ℕ → Ideal R) (n : ℕ) (x : ↥(F n)) :
    gradedMk F n x = 0 ↔ (x : R) ∈ F (n + 1) := by
  change Submodule.Quotient.mk x = (0 : ↥(F n) ⧸ Submodule.comap (F n).subtype (F (n + 1))) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

/-- Every element of `F 1` annihilates `GradedPiece F n`. -/
theorem isTorsionBySet_gradedPiece (F : ℕ → Ideal R) [hF : IsMulFiltration F] (n : ℕ) :
    Module.IsTorsionBySet R (GradedPiece F n) (F 1) := fun x ⟨r, hr⟩ ↦ by
  obtain ⟨y, rfl⟩ := gradedMk_surjective F n x
  rw [← map_smul, gradedMk_eq_zero_iff]
  exact Nat.add_comm n 1 ▸ hF.mul_le 1 n (Ideal.mul_mem_mul hr y.property)

/-- Canonical `R ⧸ F 1`-module structure on `GradedPiece F n`. -/
noncomputable instance instModuleQuotientGradedPiece (F : ℕ → Ideal R) [IsMulFiltration F]
    (n : ℕ) : Module (R ⧸ F 1) (GradedPiece F n) := (isTorsionBySet_gradedPiece F n).module

@[simp] lemma quotient_mk_smul_gradedPiece (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℕ) (r : R)
    (x : GradedPiece F n) : Ideal.Quotient.mk (F 1) r • x = r • x := (rfl)

private lemma ker_mkQ_comp_subtype (F : ℕ → Ideal R) (n : ℕ) :
    LinearMap.ker ((Ideal.Quotient.mkₐ R (F (n + 1))).toLinearMap.comp (F n).subtype) =
      Submodule.comap (F n).subtype (F (n + 1)) := by
  ext x; simp [LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

private lemma range_mkQ_comp_subtype (F : ℕ → Ideal R) (n : ℕ) :
    LinearMap.range ((Ideal.Quotient.mkₐ R (F (n + 1))).toLinearMap.comp (F n).subtype) =
      ((F n).map (Ideal.Quotient.mk (F (n + 1)))).restrictScalars R := by
  ext q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.restrictScalars_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, hx⟩, fun ⟨y, hy, hyr⟩ ↦ ⟨⟨y, hy⟩, hyr⟩⟩

/-- Canonical `R`-linear equivalence `GradedPiece F n ≃ₗ[R] ↥((F n).map (mk (F (n + 1))))`. -/
noncomputable def gradedPieceEquivMapMk (F : ℕ → Ideal R) (n : ℕ) :
    GradedPiece F n ≃ₗ[R] ↥((F n).map (Ideal.Quotient.mk (F (n + 1)))) :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_subtype F n).symm).trans
    ((LinearMap.quotKerEquivRange _).trans
      ((LinearEquiv.ofEq _ _ (range_mkQ_comp_subtype F n)).trans (LinearEquiv.refl R _)))

@[simp] lemma gradedPieceEquivMapMk_gradedMk (F : ℕ → Ideal R) (n : ℕ)
    (x : ↥(F n)) : (gradedPieceEquivMapMk F n (gradedMk F n x) : R ⧸ F (n + 1)) =
      Ideal.Quotient.mk (F (n + 1)) x.val := (rfl)

@[simp] lemma gradedPieceEquivMapMk_symm_mk (F : ℕ → Ideal R) (n : ℕ)
    (x : ↥(F n))
    (hx : Ideal.Quotient.mk (F (n + 1)) x.val ∈ (F n).map (Ideal.Quotient.mk (F (n + 1))) :=
      Ideal.mem_map_of_mem _ x.property) :
    (gradedPieceEquivMapMk F n).symm ⟨Ideal.Quotient.mk (F (n + 1)) x.val, hx⟩ = gradedMk F n x :=
  (gradedPieceEquivMapMk F n).injective (Subtype.ext (by simp))

/-- Stepwise length additivity `length (GradedPiece F n) + length (R ⧸ F n) =
length (R ⧸ F (n + 1))`. -/
theorem length_gradedPiece_add_length_quotient (F : ℕ → Ideal R) [hF : IsMulFiltration F] (n : ℕ) :
    Module.length R (GradedPiece F n) + Module.length R (R ⧸ F n) =
      Module.length R (R ⧸ F (n + 1)) := by
  rw [(gradedPieceEquivMapMk F n).length_eq]
  exact Ideal.length_map_mk_add_length_quotient (hF.antitone (Nat.le_succ n))

private noncomputable def gradedPreMul (F : ℕ → Ideal R) [hF : IsMulFiltration F] (i j : ℕ) :
    ↥(F i) →ₗ[R] ↥(F j) →ₗ[R] GradedPiece F (i + j) :=
  (LinearMap.mk₂ R (fun x y ↦
      ⟨(x : R) * y, hF.mul_le i j (Ideal.mul_mem_mul x.property y.property)⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))).compr₂ (gradedMk F (i + j))

private lemma gradedPreMul_ker_left (F : ℕ → Ideal R) [hF : IsMulFiltration F] (i j : ℕ) :
    Submodule.comap (F i).subtype (F (i + 1)) ≤ (gradedPreMul F i j).ker := fun x hx ↦ by
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx; rw [LinearMap.mem_ker]; ext y
  exact (gradedMk_eq_zero_iff F (i + j) _).mpr
    (Nat.add_right_comm i 1 j ▸ hF.mul_le (i + 1) j (Ideal.mul_mem_mul hx y.property))

private lemma gradedPreMul_ker_right (F : ℕ → Ideal R) [hF : IsMulFiltration F] (i j : ℕ) :
    Submodule.comap (F j).subtype (F (j + 1)) ≤ (gradedPreMul F i j).flip.ker := fun y hy ↦ by
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hy; rw [LinearMap.mem_ker]; ext x
  exact (gradedMk_eq_zero_iff F (i + j) _).mpr
    (hF.mul_le i (j + 1) (Ideal.mul_mem_mul x.property hy))

/-- Homogeneous multiplication on the graded pieces of a multiplicative filtration `F`. -/
noncomputable def gradedMul (F : ℕ → Ideal R) [IsMulFiltration F] (i j : ℕ) :
    GradedPiece F i →ₗ[R] GradedPiece F j →ₗ[R] GradedPiece F (i + j) :=
  (gradedPreMul F i j).liftQ₂ _ _ (gradedPreMul_ker_left F i j) (gradedPreMul_ker_right F i j)

@[simp] theorem gradedMul_mk (F : ℕ → Ideal R) [hF : IsMulFiltration F] (i j : ℕ) (x : ↥(F i))
    (y : ↥(F j)) : gradedMul F i j (gradedMk F i x) (gradedMk F j y) =
      gradedMk F (i + j)
        ⟨(x : R) * y, hF.mul_le i j (Ideal.mul_mem_mul x.property y.property)⟩ :=
  LinearMap.liftQ₂_mk (gradedPreMul_ker_left F i j) (gradedPreMul_ker_right F i j) x y

private lemma gradedMul_mk_eq_cast {F : ℕ → Ideal R} [IsMulFiltration F] {i j k : ℕ}
    (h : i + j = k) (x : ↥(F i)) (y : ↥(F j)) (z : ↥(F k)) (hz : (x : R) * y = z) :
    cast (congrArg (GradedPiece F) h) (gradedMul F i j (gradedMk F i x) (gradedMk F j y)) =
      gradedMk F k z := by
  subst k; rw [gradedMul_mk]; exact congrArg (gradedMk F _) (Subtype.ext hz)

private lemma gradedMul_mk_eq_cast_rev {F : ℕ → Ideal R} [IsMulFiltration F] {i j k : ℕ}
    (h : k = i + j) (x : ↥(F i)) (y : ↥(F j)) (z : ↥(F k)) (hz : (x : R) * y = z) :
    gradedMul F i j (gradedMk F i x) (gradedMk F j y) =
      cast (congrArg (GradedPiece F) h) (gradedMk F k z) := by
  subst k; exact gradedMul_mk_eq_cast rfl x y z hz

/-- Degree-zero unit `gradedMk F 0 ⟨1, _⟩` of `AssociatedGraded F`. -/
noncomputable def gradedOne (F : ℕ → Ideal R) [hF : IsMulFiltration F] : GradedPiece F 0 :=
  gradedMk F 0 ⟨1, hF.zero_eq_top ▸ Submodule.mem_top⟩

/-- Degree-zero class map `R →ₗ[R] GradedPiece F 0`. -/
noncomputable def gradedAlgebraMap₀ (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    R →ₗ[R] GradedPiece F 0 :=
  (gradedMk F 0).comp
    (LinearMap.codRestrict (F 0) LinearMap.id fun _ ↦ hF.zero_eq_top ▸ Submodule.mem_top)

lemma gradedAlgebraMap₀_apply (F : ℕ → Ideal R) [hF : IsMulFiltration F] (r : R) :
    gradedAlgebraMap₀ F r = gradedMk F 0 ⟨r, hF.zero_eq_top ▸ Submodule.mem_top⟩ := (rfl)

@[simp] lemma gradedAlgebraMap₀_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    gradedAlgebraMap₀ F 1 = gradedOne F := (rfl)

private lemma gradedMul_gradedAlgebraMap₀ (F : ℕ → Ideal R) [IsMulFiltration F] (r s : R) :
    gradedMul F 0 0 (gradedAlgebraMap₀ F r) (gradedAlgebraMap₀ F s) =
      gradedAlgebraMap₀ F (r * s) := by
  rw [gradedAlgebraMap₀_apply, gradedAlgebraMap₀_apply, gradedAlgebraMap₀_apply, gradedMul_mk]

/-- `GradedMonoid.GOne` instance on `GradedPiece F`. -/
noncomputable instance gradedGOne (F : ℕ → Ideal R) [IsMulFiltration F] :
    GradedMonoid.GOne (GradedPiece F) where one := gradedOne F

@[simp] lemma gradedGOne_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    (GradedMonoid.GOne.one : GradedPiece F 0) = gradedOne F := (rfl)

/-- `GradedMonoid.GMul` instance on `GradedPiece F`. -/
noncomputable instance gradedGMul (F : ℕ → Ideal R) [IsMulFiltration F] :
    GradedMonoid.GMul (GradedPiece F) where mul {i j} x y := gradedMul F i j x y

@[simp] lemma gradedGMul_mul (F : ℕ → Ideal R) [IsMulFiltration F] {i j : ℕ}
    (x : GradedPiece F i) (y : GradedPiece F j) :
    GradedMonoid.GMul.mul x y = gradedMul F i j x y := (rfl)

/-- `GradedMonoid.GCommMonoid` instance on `GradedPiece F`. -/
noncomputable instance gradedGCommMonoid (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    GradedMonoid.GCommMonoid (GradedPiece F) :=
  { gradedGMul F, gradedGOne F with
    one_mul := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k)) <| by
        obtain ⟨x, rfl⟩ := gradedMk_surjective F k x
        have h := gradedMul_mk_eq_cast_rev (Nat.zero_add k).symm
          ⟨1, hF.zero_eq_top ▸ Submodule.mem_top⟩ x x (one_mul (x : R))
        change cast _ (gradedMul F 0 k (gradedMk F 0 _) (gradedMk F k x)) = gradedMk F k x
        rw [h, cast_cast, cast_eq]
    mul_one := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.add_zero k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_zero k)) <| by
        obtain ⟨x, rfl⟩ := gradedMk_surjective F k x
        have h := gradedMul_mk_eq_cast_rev (Nat.add_zero k).symm
          x ⟨1, hF.zero_eq_top ▸ Submodule.mem_top⟩ x (mul_one (x : R))
        change cast _ (gradedMul F k 0 (gradedMk F k x) (gradedMk F 0 _)) = gradedMk F k x
        rw [h, cast_cast, cast_eq]
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ Sigma.ext (Nat.add_assoc i j k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_assoc i j k)) <| by
        obtain ⟨x, rfl⟩ := gradedMk_surjective F i x; obtain ⟨y, rfl⟩ := gradedMk_surjective F j y
        obtain ⟨z, rfl⟩ := gradedMk_surjective F k z
        change cast _ (gradedMul F (i + j) k
            (gradedMul F i j (gradedMk F i x) (gradedMk F j y)) (gradedMk F k z)) =
          gradedMul F i (j + k) (gradedMk F i x)
            (gradedMul F j k (gradedMk F j y) (gradedMk F k z))
        rw [gradedMul_mk, gradedMul_mk F j k y z]; conv_rhs => rw [gradedMul_mk]
        exact gradedMul_mk_eq_cast (Nat.add_assoc i j k) _ z _ (mul_assoc (x : R) y z)
    mul_comm := fun ⟨i, x⟩ ⟨j, y⟩ ↦ Sigma.ext (Nat.add_comm i j) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_comm i j)) <| by
        obtain ⟨x, rfl⟩ := gradedMk_surjective F i x; obtain ⟨y, rfl⟩ := gradedMk_surjective F j y
        change cast _ (gradedMul F i j (gradedMk F i x) (gradedMk F j y)) =
          gradedMul F j i (gradedMk F j y) (gradedMk F i x)
        conv_rhs => rw [gradedMul_mk]
        exact gradedMul_mk_eq_cast (Nat.add_comm i j) x y _ (mul_comm (x : R) y) }

/-- `DirectSum.GCommRing` instance on `GradedPiece F`. -/
noncomputable instance gradedGCommRing (F : ℕ → Ideal R) [IsMulFiltration F] :
    DirectSum.GCommRing (GradedPiece F) :=
  { gradedGCommMonoid F with
    mul_zero := fun x ↦ (gradedMul F _ _ x).map_zero
    zero_mul := fun x ↦ LinearMap.map_zero₂ (gradedMul F _ _) x
    mul_add := fun x y z ↦ (gradedMul F _ _ x).map_add y z
    add_mul := fun x y z ↦ LinearMap.map_add₂ (gradedMul F _ _) x y z
    natCast := fun n ↦ gradedAlgebraMap₀ F n
    natCast_zero := by rw [Nat.cast_zero]; exact map_zero (gradedAlgebraMap₀ F)
    natCast_succ := fun n ↦ by
      change gradedAlgebraMap₀ F ((n + 1 : ℕ) : R) = gradedAlgebraMap₀ F (n : R) + gradedOne F
      rw [Nat.cast_succ, map_add, gradedAlgebraMap₀_one]
    intCast := fun z ↦ gradedAlgebraMap₀ F z
    intCast_ofNat := fun n ↦ by
      change gradedAlgebraMap₀ F ((n : ℤ) : R) = gradedAlgebraMap₀ F (n : R); rw [Int.cast_natCast]
    intCast_negSucc_ofNat := fun n ↦ by
      change gradedAlgebraMap₀ F ((Int.negSucc n : ℤ) : R) = -gradedAlgebraMap₀ F ((n + 1 : ℕ) : R)
      rw [Int.cast_negSucc, map_neg] }

/-- `DirectSum.GSemiring` instance on `GradedPiece F`. -/
noncomputable instance gradedGSemiring (F : ℕ → Ideal R) [IsMulFiltration F] :
    DirectSum.GSemiring (GradedPiece F) :=
  @DirectSum.GRing.toGSemiring ℕ (GradedPiece F) _ _ (gradedGCommRing F).toGRing

/-- `DirectSum.GAlgebra R` instance on `GradedPiece F`. -/
noncomputable instance gradedGAlgebra (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    DirectSum.GAlgebra R (GradedPiece F) where
  toFun := (gradedAlgebraMap₀ F).toAddMonoidHom
  map_one := gradedAlgebraMap₀_one F
  map_mul r s := by
    apply Sigma.ext (Nat.zero_add 0).symm
    apply heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add 0).symm)
    change cast _ (gradedAlgebraMap₀ F (r * s)) =
      gradedMul F 0 0 (gradedAlgebraMap₀ F r) (gradedAlgebraMap₀ F s)
    rw [gradedMul_gradedAlgebraMap₀, cast_eq]
  commutes _ _ := mul_comm _ _
  smul_def r := by
    rintro ⟨k, x⟩; apply Sigma.ext (Nat.zero_add k).symm
    apply heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k).symm)
    obtain ⟨x, rfl⟩ := gradedMk_surjective F k x
    have hmul : cast (congrArg (GradedPiece F) (Nat.zero_add k))
        (gradedMul F 0 k (gradedAlgebraMap₀ F r) (gradedMk F k x)) = r • gradedMk F k x := by
      rw [gradedAlgebraMap₀_apply, ← map_smul]
      exact gradedMul_mk_eq_cast (Nat.zero_add k)
        ⟨r, hF.zero_eq_top ▸ Submodule.mem_top⟩ x (r • x) (smul_eq_mul r (x : R)).symm
    change cast _ (r • gradedMk F k x) = gradedMul F 0 k (gradedAlgebraMap₀ F r) (gradedMk F k x)
    rw [← hmul, cast_cast, cast_eq]

@[simp] lemma gradedGAlgebra_toFun (F : ℕ → Ideal R) [IsMulFiltration F] (r : R) :
    (DirectSum.GAlgebra.toFun r : GradedPiece F 0) = gradedAlgebraMap₀ F r := (rfl)

/-- Associated graded ring `⨁ n : ℕ, GradedPiece F n` of an ideal filtration `F`. -/
abbrev AssociatedGraded (F : ℕ → Ideal R) : Type _ :=
  ⨁ n : ℕ, GradedPiece F n

namespace AssociatedGraded

/-- Homogeneous degree-`n` constructor `mk F n x hx : AssociatedGraded F` for `x ∈ F n`. -/
@[expose] noncomputable def mk (F : ℕ → Ideal R) (n : ℕ) (x : R)
    (hx : x ∈ F n) : AssociatedGraded F :=
  DirectSum.of (GradedPiece F) n (gradedMk F n ⟨x, hx⟩)

lemma mk_def (F : ℕ → Ideal R) (n : ℕ) (x : R) (hx : x ∈ F n) :
    mk F n x hx = DirectSum.of (GradedPiece F) n (gradedMk F n ⟨x, hx⟩) := (rfl)

/-- The degree-`0` class of `1` in `AssociatedGraded F` is `1`. -/
theorem mk_zero_one (F : ℕ → Ideal R) [hF : IsMulFiltration F]
    (h1 : (1 : R) ∈ F 0 := hF.zero_eq_top ▸ Submodule.mem_top) : mk F 0 1 h1 = 1 := by
  rw [mk_def, DirectSum.one_def, gradedGOne_one, gradedOne]

@[simp] theorem mk_add (F : ℕ → Ideal R) (n : ℕ) {x y : R} (hx : x ∈ F n)
    (hy : y ∈ F n) : mk F n x hx + mk F n y hy = mk F n (x + y) ((F n).add_mem hx hy) := by
  rw [mk_def, mk_def, mk_def, ← map_add (DirectSum.of (GradedPiece F) n)]
  exact congrArg (DirectSum.of (GradedPiece F) n) ((gradedMk F n).map_add ⟨x, hx⟩ ⟨y, hy⟩).symm

@[simp] theorem mk_neg (F : ℕ → Ideal R) (n : ℕ) {x : R} (hx : x ∈ F n) :
    -mk F n x hx = mk F n (-x) ((F n).neg_mem hx) := by
  rw [mk_def, mk_def, ← map_neg (DirectSum.of (GradedPiece F) n)]
  exact congrArg (DirectSum.of (GradedPiece F) n) ((gradedMk F n).map_neg ⟨x, hx⟩).symm

/-- Subtraction of homogeneous classes of the same degree `n`. -/
theorem mk_sub (F : ℕ → Ideal R) (n : ℕ) {x y : R} (hx : x ∈ F n)
    (hy : y ∈ F n) : mk F n x hx - mk F n y hy = mk F n (x - y) ((F n).sub_mem hx hy) := by
  rw [mk_def, mk_def, mk_def, ← map_sub (DirectSum.of (GradedPiece F) n)]
  exact congrArg (DirectSum.of (GradedPiece F) n) ((gradedMk F n).map_sub ⟨x, hx⟩ ⟨y, hy⟩).symm

@[simp] theorem mk_smul (F : ℕ → Ideal R) (n : ℕ) (r : R) {x : R}
    (hx : x ∈ F n) : r • mk F n x hx = mk F n (r * x) ((F n).mul_mem_left r hx) := by
  rw [mk_def, mk_def, ← DirectSum.of_smul]
  exact congrArg (DirectSum.of (GradedPiece F) n) ((gradedMk F n).map_smul r ⟨x, hx⟩).symm

@[simp] theorem mk_mul_mk (F : ℕ → Ideal R) [hF : IsMulFiltration F] {m n : ℕ} {x y : R}
    (hx : x ∈ F m) (hy : y ∈ F n) : mk F m x hx * mk F n y hy =
      mk F (m + n) (x * y) (hF.mul_le m n (Ideal.mul_mem_mul hx hy)) := by
  rw [mk_def, mk_def, DirectSum.of_mul_of, gradedGMul_mul, gradedMul_mk]; rfl

@[simp] theorem mk_eq_zero_iff (F : ℕ → Ideal R) (n : ℕ) (x : R)
    (hx : x ∈ F n) : mk F n x hx = 0 ↔ x ∈ F (n + 1) := by
  rw [mk_def, map_eq_zero_iff _ (DirectSum.of_injective n), gradedMk_eq_zero_iff]

/-- Equality criterion for degree-`n` initial forms in `AssociatedGraded F`. -/
theorem mk_eq_mk_iff (F : ℕ → Ideal R) (n : ℕ) {x y : R} (hx : x ∈ F n)
    (hy : y ∈ F n) : mk F n x hx = mk F n y hy ↔ x - y ∈ F (n + 1) := by
  rw [← sub_eq_zero, mk_sub, mk_eq_zero_iff]

/-- Degree congruence for `AssociatedGraded.mk`. -/
theorem mk_congr (F : ℕ → Ideal R) {m n : ℕ} (h : m = n) (x : R)
    (hx : x ∈ F m) : mk F m x hx = mk F n x (h ▸ hx) := by subst n; rfl

/-- Powers of a degree-`n` homogeneous element in `AssociatedGraded F`. -/
theorem mk_pow (F : ℕ → Ideal R) [hF : IsMulFiltration F] {n : ℕ} {x : R} (hx : x ∈ F n)
    (k : ℕ) : mk F n x hx ^ k = mk F (k * n) (x ^ k) (hF.pow_mem hx k) := by
  induction k with
  | zero =>
    rw [pow_zero, mk_congr F (Nat.zero_mul n), ← mk_zero_one F]; congr 1; exact (pow_zero x).symm
  | succ k ih =>
    rw [pow_succ, ih, mk_mul_mk, mk_congr F (Nat.succ_mul k n).symm]
    congr 1; exact (pow_succ x k).symm

@[simp] theorem mk_zero_eq_algebraMap (F : ℕ → Ideal R) [hF : IsMulFiltration F] (r : R)
    (hr : r ∈ F 0 := hF.zero_eq_top ▸ Submodule.mem_top) :
    mk F 0 r hr = algebraMap R (AssociatedGraded F) r := by
  rw [mk_def, DirectSum.algebraMap_apply, gradedGAlgebra_toFun, gradedAlgebraMap₀_apply]

@[simp] theorem algebraMap_eq_zero_iff (F : ℕ → Ideal R) [IsMulFiltration F] (r : R) :
    algebraMap R (AssociatedGraded F) r = 0 ↔ r ∈ F 1 := by
  rw [← mk_zero_eq_algebraMap F r, mk_eq_zero_iff, zero_add]

/-- The kernel of `algebraMap R (AssociatedGraded F)` is `F 1`. -/
theorem ker_algebraMap (F : ℕ → Ideal R) [IsMulFiltration F] :
    RingHom.ker (algebraMap R (AssociatedGraded F)) = F 1 := by
  ext r; rw [RingHom.mem_ker, algebraMap_eq_zero_iff]

/-- The associated graded ring of `F` is an `(R ⧸ F 1)`-algebra through degree `0`. -/
noncomputable instance instAlgebraQuotient (F : ℕ → Ideal R) [IsMulFiltration F] :
    Algebra (R ⧸ F 1) (AssociatedGraded F) where
  algebraMap := Ideal.Quotient.lift (F 1) (algebraMap R (AssociatedGraded F)) fun r hr ↦
    (algebraMap_eq_zero_iff F r).mpr hr
  commutes' _ _ := mul_comm _ _
  smul_def' q x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [Ideal.Quotient.lift_mk]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k y =>
      rw [← DirectSum.of_smul, quotient_mk_smul_gradedPiece, DirectSum.of_smul, Algebra.smul_def]
    | add a b ha hb => rw [smul_add, mul_add, ha, hb]

@[simp] theorem algebraMap_quotient_mk (F : ℕ → Ideal R) [IsMulFiltration F] (r : R) :
    algebraMap (R ⧸ F 1) (AssociatedGraded F) (Ideal.Quotient.mk (F 1) r) =
      algebraMap R (AssociatedGraded F) r := (rfl)

/-- Injectivity of `algebraMap (R ⧸ F 1) (AssociatedGraded F)`. -/
theorem algebraMap_quotient_injective (F : ℕ → Ideal R) [IsMulFiltration F] :
    Function.Injective (algebraMap (R ⧸ F 1) (AssociatedGraded F)) :=
  RingHom.lift_injective_of_ker_le_ideal (F 1) _ (ker_algebraMap F).le

/-- Ring-homomorphism extensionality on `AssociatedGraded F` via `AssociatedGraded.mk`. -/
theorem ringHom_ext {F : ℕ → Ideal R} [IsMulFiltration F] {T : Type*} [Semiring T]
    {φ ψ : AssociatedGraded F →+* T}
    (h : ∀ (n : ℕ) (x : R) (hx : x ∈ F n), φ (mk F n x hx) = ψ (mk F n x hx)) : φ = ψ :=
  DirectSum.ringHom_ext fun n z ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := gradedMk_surjective F n z; exact h n x hx

end AssociatedGraded

/-- Canonical ring equivalence `(R ⧸ F 1) ≃+* GradedPiece F 0`. -/
noncomputable def gradedPieceZeroRingEquiv (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    (R ⧸ F 1) ≃+* GradedPiece F 0 :=
  RingEquiv.ofBijective
    (Ideal.Quotient.lift (F 1)
      { toAddMonoidHom := (gradedAlgebraMap₀ F).toAddMonoidHom
        map_one' := gradedAlgebraMap₀_one F
        map_mul' := fun r s ↦ (gradedMul_gradedAlgebraMap₀ F r s).symm }
      fun r hr ↦ (gradedMk_eq_zero_iff F 0 _).mpr hr)
    ⟨fun a b hab ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr
        ((gradedMk_eq_zero_iff F 0 ⟨r - s, hF.zero_eq_top ▸ Submodule.mem_top⟩).mp
          (sub_eq_zero.mpr hab)),
    fun z ↦ let ⟨⟨r, _⟩, hr⟩ := gradedMk_surjective F 0 z; ⟨Ideal.Quotient.mk (F 1) r, hr⟩⟩

@[simp] lemma gradedPieceZeroRingEquiv_mk (F : ℕ → Ideal R) [hF : IsMulFiltration F] (r : R) :
    gradedPieceZeroRingEquiv F (Ideal.Quotient.mk (F 1) r) =
      gradedMk F 0 ⟨r, hF.zero_eq_top ▸ Submodule.mem_top⟩ := (rfl)

@[simp] lemma gradedPieceZeroRingEquiv_symm_mk (F : ℕ → Ideal R) [hF : IsMulFiltration F] (r : R)
    (hr : r ∈ F 0 := hF.zero_eq_top ▸ Submodule.mem_top) :
    (gradedPieceZeroRingEquiv F).symm (gradedMk F 0 ⟨r, hr⟩) = Ideal.Quotient.mk (F 1) r :=
  (gradedPieceZeroRingEquiv F).symm_apply_apply (Ideal.Quotient.mk (F 1) r)

/-- Canonical ring equivalence `(R ⧸ F 1) ≃+* ↥(DirectSum.summand R (GradedPiece F) 0)`. -/
noncomputable def gradeZeroSubringEquivQuotient (F : ℕ → Ideal R) [IsMulFiltration F] :
    (R ⧸ F 1) ≃+* ↥(DirectSum.summand R (GradedPiece F) 0) :=
  (gradedPieceZeroRingEquiv F).trans
    { toFun := fun z ↦ ⟨DirectSum.of (GradedPiece F) 0 z, DirectSum.of_mem_summand 0 z⟩
      invFun := fun y ↦ y.val 0
      left_inv := fun z ↦ DirectSum.of_eq_same 0 z
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext <| by
        obtain ⟨z, rfl⟩ := DirectSum.mem_summand.mp hy
        exact congrArg (DirectSum.of (GradedPiece F) 0) (DirectSum.of_eq_same 0 z)
      map_mul' := fun x y ↦ Subtype.ext (DirectSum.of_mul_of x y).symm
      map_add' := fun x y ↦ Subtype.ext (map_add (DirectSum.of (GradedPiece F) 0) x y) }

/-- When `R ⧸ F 1` is a local ring, the degree-`0` subring of `AssociatedGraded F` is local. -/
instance instIsLocalRingGradeZero (F : ℕ → Ideal R) [IsMulFiltration F] [IsLocalRing (R ⧸ F 1)] :
    IsLocalRing ↥(DirectSum.summand R (GradedPiece F) 0) :=
  (gradeZeroSubringEquivQuotient F).isLocalRing

private noncomputable def gradedPieceMapOfEq {F₁ F₂ : ℕ → Ideal R}
    (h : ∀ n : ℕ, F₁ n = F₂ n) (n : ℕ) : GradedPiece F₁ n →ₗ[R] GradedPiece F₂ n :=
  Submodule.mapQ _ _ (LinearEquiv.ofEq _ _ (h n)).toLinearMap fun _ hx ↦ (h (n + 1)) ▸ hx

private lemma gradedPieceMapOfEq_mk {F₁ F₂ : ℕ → Ideal R} (h : ∀ n : ℕ, F₁ n = F₂ n) (n : ℕ)
    (x : ↥(F₁ n)) :
    gradedPieceMapOfEq h n (gradedMk F₁ n x) = gradedMk F₂ n ⟨x.val, h n ▸ x.property⟩ :=
  Submodule.mapQ_apply _ _ _ x

private noncomputable def associatedGradedAlgHomOfEq {F₁ F₂ : ℕ → Ideal R} [IsMulFiltration F₁]
    [IsMulFiltration F₂] (h : ∀ n : ℕ, F₁ n = F₂ n) :
    AssociatedGraded F₁ →ₐ[R] AssociatedGraded F₂ :=
  DirectSum.toAlgebra R (GradedPiece F₁) (B := AssociatedGraded F₂)
    (fun n ↦ (DirectSum.lof R ℕ (GradedPiece F₂) n).comp (gradedPieceMapOfEq h n))
    (by rw [LinearMap.comp_apply, gradedGOne_one, gradedOne, gradedPieceMapOfEq_mk,
      DirectSum.lof_eq_of, DirectSum.one_def, gradedGOne_one, gradedOne])
    fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective F₁ i x; obtain ⟨y, rfl⟩ := gradedMk_surjective F₁ j y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, gradedGMul_mul,
        gradedMul_mk, gradedPieceMapOfEq_mk, gradedPieceMapOfEq_mk, gradedPieceMapOfEq_mk,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
        gradedGMul_mul, gradedMul_mk]

private lemma associatedGradedAlgHomOfEq_of {F₁ F₂ : ℕ → Ideal R} [IsMulFiltration F₁]
    [IsMulFiltration F₂] (h : ∀ n : ℕ, F₁ n = F₂ n) (n : ℕ) (x : ↥(F₁ n)) :
    associatedGradedAlgHomOfEq h (DirectSum.of (GradedPiece F₁) n (gradedMk F₁ n x)) =
      DirectSum.of (GradedPiece F₂) n (gradedMk F₂ n ⟨x.val, h n ▸ x.property⟩) :=
  (DirectSum.toAddMonoid_of (fun i ↦ ((DirectSum.lof R ℕ (GradedPiece F₂) i).comp
    (gradedPieceMapOfEq h i)).toAddMonoidHom) n (gradedMk F₁ n x)).trans
    (by rw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, gradedPieceMapOfEq_mk,
      DirectSum.lof_eq_of])

/-- Canonical `R`-algebra isomorphism `AssociatedGraded F₁ ≃ₐ[R] AssociatedGraded F₂` for
pointwise equal multiplicative filtrations `∀ n, F₁ n = F₂ n`. -/
noncomputable def associatedGradedAlgEquivOfEq {F₁ F₂ : ℕ → Ideal R} [IsMulFiltration F₁]
    [IsMulFiltration F₂] (h : ∀ n : ℕ, F₁ n = F₂ n) :
    AssociatedGraded F₁ ≃ₐ[R] AssociatedGraded F₂ :=
  AlgEquiv.ofAlgHom (associatedGradedAlgHomOfEq h)
    (associatedGradedAlgHomOfEq fun k ↦ (h k).symm)
    (DirectSum.algHom_ext R (GradedPiece F₂) fun n z ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective F₂ n z
      rw [AlgHom.comp_apply, AlgHom.id_apply, associatedGradedAlgHomOfEq_of,
        associatedGradedAlgHomOfEq_of])
    (DirectSum.algHom_ext R (GradedPiece F₁) fun n z ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective F₁ n z
      rw [AlgHom.comp_apply, AlgHom.id_apply, associatedGradedAlgHomOfEq_of,
        associatedGradedAlgHomOfEq_of])

@[simp] lemma associatedGradedAlgEquivOfEq_mk {F₁ F₂ : ℕ → Ideal R} [IsMulFiltration F₁]
    [IsMulFiltration F₂] (h : ∀ n : ℕ, F₁ n = F₂ n) (n : ℕ) (x : R) (hx : x ∈ F₁ n) :
    associatedGradedAlgEquivOfEq h (AssociatedGraded.mk F₁ n x hx) =
      AssociatedGraded.mk F₂ n x (h n ▸ hx) := associatedGradedAlgHomOfEq_of h n ⟨x, hx⟩

@[simp] lemma associatedGradedAlgEquivOfEq_symm_mk {F₁ F₂ : ℕ → Ideal R} [IsMulFiltration F₁]
    [IsMulFiltration F₂] (h : ∀ n : ℕ, F₁ n = F₂ n) (n : ℕ) (x : R) (hx : x ∈ F₂ n) :
    (associatedGradedAlgEquivOfEq h).symm (AssociatedGraded.mk F₂ n x hx) =
      AssociatedGraded.mk F₁ n x ((h n).symm ▸ hx) :=
  associatedGradedAlgHomOfEq_of (fun k ↦ (h k).symm) n ⟨x, hx⟩

private noncomputable def powPieceToHom (I : Ideal R) (n : ℕ) :
    GradedPiece (I ^ ·) n →ₗ[R] I.AssociatedGraded :=
  Submodule.liftQ (Submodule.comap (I ^ n).subtype (I ^ (n + 1))) (Ideal.AssociatedGraded.mk I n)
    fun x hx ↦ (Ideal.AssociatedGraded.mk_eq_zero_iff x).mpr hx

private lemma powPieceToHom_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    powPieceToHom I n (gradedMk (I ^ ·) n x) = Ideal.AssociatedGraded.mk I n x :=
  Submodule.liftQ_apply _ _ x

private noncomputable def associatedGradedPowToHom (I : Ideal R) :
    AssociatedGraded (I ^ ·) →ₐ[R] I.AssociatedGraded :=
  DirectSum.toAlgebra R (GradedPiece (I ^ ·)) (B := I.AssociatedGraded) (powPieceToHom I)
    (by rw [gradedGOne_one, gradedOne, powPieceToHom_mk, Ideal.AssociatedGraded.mk_zero_one])
    fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective (I ^ ·) i x
      obtain ⟨y, rfl⟩ := gradedMk_surjective (I ^ ·) j y
      rw [gradedGMul_mul, gradedMul_mk, powPieceToHom_mk, powPieceToHom_mk, powPieceToHom_mk,
        Ideal.AssociatedGraded.mk_mul_mk]

private lemma associatedGradedPowToHom_of (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    associatedGradedPowToHom I (DirectSum.of (GradedPiece (I ^ ·)) n (gradedMk (I ^ ·) n x)) =
      Ideal.AssociatedGraded.mk I n x :=
  (DirectSum.toAddMonoid_of (fun i ↦ (powPieceToHom I i).toAddMonoidHom) n
    (gradedMk (I ^ ·) n x)).trans (powPieceToHom_mk I n x)

private noncomputable def powPieceFromHom (I : Ideal R) (n : ℕ) :
    I.GradedPiece n →ₗ[R] AssociatedGraded (I ^ ·) :=
  Submodule.liftQ (Submodule.comap (I ^ n).subtype (I ^ (n + 1)))
    ((DirectSum.lof R ℕ (GradedPiece (I ^ ·)) n).comp (gradedMk (I ^ ·) n)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, DirectSum.lof_eq_of,
        ← AssociatedGraded.mk_def (I ^ ·), AssociatedGraded.mk_eq_zero_iff]
      exact hx

private lemma powPieceFromHom_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    powPieceFromHom I n (Submodule.Quotient.mk x) =
      AssociatedGraded.mk (I ^ ·) n x.val x.property :=
  Submodule.liftQ_apply _ _ x

private noncomputable def associatedGradedPowFromHom (I : Ideal R) :
    I.AssociatedGraded →ₐ[R] AssociatedGraded (I ^ ·) :=
  DirectSum.toAlgebra R I.GradedPiece (B := AssociatedGraded (I ^ ·)) (powPieceFromHom I)
    (by
      rw [Ideal.gradedGOne_one, ← Ideal.gradedAlgebraMap₀_one, Ideal.gradedAlgebraMap₀_apply,
        powPieceFromHom_mk]
      exact AssociatedGraded.mk_zero_one (I ^ ·) _)
    fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) y
      rw [Ideal.gradedGMul_mul, Ideal.gradedMul_mk, powPieceFromHom_mk, powPieceFromHom_mk,
        powPieceFromHom_mk]
      exact (AssociatedGraded.mk_mul_mk (I ^ ·) x.property y.property).symm

private lemma associatedGradedPowFromHom_of (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    associatedGradedPowFromHom I (DirectSum.of I.GradedPiece n (Submodule.Quotient.mk x)) =
      AssociatedGraded.mk (I ^ ·) n x.val x.property :=
  (DirectSum.toAddMonoid_of (fun i ↦ (powPieceFromHom I i).toAddMonoidHom) n
    (Submodule.Quotient.mk x)).trans (powPieceFromHom_mk I n x)

/-- Canonical `R`-algebra isomorphism `AssociatedGraded (I ^ ·) ≃ₐ[R] I.AssociatedGraded`. -/
noncomputable def associatedGradedPowAlgEquiv (I : Ideal R) :
    AssociatedGraded (I ^ ·) ≃ₐ[R] I.AssociatedGraded :=
  AlgEquiv.ofAlgHom (associatedGradedPowToHom I) (associatedGradedPowFromHom I)
    (DirectSum.algHom_ext R I.GradedPiece fun n z ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (p := _) z
      rw [AlgHom.comp_apply, AlgHom.id_apply, associatedGradedPowFromHom_of,
        AssociatedGraded.mk_def, associatedGradedPowToHom_of, Ideal.AssociatedGraded.mk_apply])
    (DirectSum.algHom_ext R (GradedPiece (I ^ ·)) fun n z ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective (I ^ ·) n z
      rw [AlgHom.comp_apply, AlgHom.id_apply, associatedGradedPowToHom_of,
        Ideal.AssociatedGraded.mk_apply, associatedGradedPowFromHom_of, AssociatedGraded.mk_def])

@[simp] lemma associatedGradedPowAlgEquiv_mk (I : Ideal R) (n : ℕ) (x : R) (hx : x ∈ I ^ n) :
    associatedGradedPowAlgEquiv I (AssociatedGraded.mk (I ^ ·) n x hx) =
      Ideal.AssociatedGraded.mk I n ⟨x, hx⟩ := associatedGradedPowToHom_of I n ⟨x, hx⟩

@[simp] lemma associatedGradedPowAlgEquiv_symm_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (associatedGradedPowAlgEquiv I).symm (Ideal.AssociatedGraded.mk I n x) =
      AssociatedGraded.mk (I ^ ·) n x.val x.property := by
  rw [Ideal.AssociatedGraded.mk_apply]; exact associatedGradedPowFromHom_of I n x

end AssociatedGraded

/-! ### Valabrega–Valla criterion for multiplicative ideal filtrations -/

section ValabregaValla

variable {R : Type*} [CommRing R]

private lemma mul_mk_one_apply_succ (F : ℕ → Ideal R) [IsMulFiltration F] {x : R}
    (hx : x ∈ F 1) (z : AssociatedGraded F) (n : ℕ) :
    (AssociatedGraded.mk F 1 x hx * z) (1 + n) =
      gradedMul F 1 n (gradedMk F 1 ⟨x, hx⟩) (z n) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k w =>
    rw [AssociatedGraded.mk_def, DirectSum.of_mul_of, gradedGMul_mul]
    by_cases hk : k = n
    · subst hk; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hk (Nat.add_left_cancel h.symm)),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), map_zero]
  | add a b ha hb => rw [mul_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, map_add]

/-- **Valabrega–Valla Elementwise Regularity Criterion**: for `x ∈ F 1`, `AssociatedGraded.mk F 1 x
hx` is left-regular in `AssociatedGraded F` iff `x * y ∈ F (n + 2) → y ∈ F (n + 1)` for all `n`
and `y ∈ F n`. -/
theorem isLeftRegular_mk_one_iff (F : ℕ → Ideal R) [IsMulFiltration F] {x : R} (hx : x ∈ F 1) :
    IsLeftRegular (AssociatedGraded.mk F 1 x hx) ↔
      ∀ n : ℕ, ∀ y ∈ F n, x * y ∈ F (n + 2) → y ∈ F (n + 1) := by
  refine ⟨fun hreg n y hy hxy ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hmul0 : AssociatedGraded.mk F 1 x hx * AssociatedGraded.mk F n y hy =
        AssociatedGraded.mk F 1 x hx * 0 := by
      rw [mul_zero, AssociatedGraded.mk_mul_mk, AssociatedGraded.mk_eq_zero_iff]
      rwa [show 1 + n + 1 = n + 2 by omega]
    exact (AssociatedGraded.mk_eq_zero_iff F n y hy).mp (hreg hmul0)
  · rw [← sub_eq_zero, ← mul_sub] at hab; rw [← sub_eq_zero]; ext n; rw [DirectSum.zero_apply]
    obtain ⟨⟨y, hy⟩, hyn⟩ := gradedMk_surjective F n ((a - b) n)
    have hcomp := mul_mk_one_apply_succ F hx (a - b) n
    rw [hab, DirectSum.zero_apply, ← hyn, gradedMul_mk, eq_comm, gradedMk_eq_zero_iff] at hcomp
    rw [← hyn, gradedMk_eq_zero_iff]
    exact h n y hy (by rwa [show 1 + n + 1 = n + 2 by omega] at hcomp)

/-- Unconditional half of Valabrega–Valla: left-regularity of `AssociatedGraded.mk F 1 x hx`
implies `F (n + 1) ⊓ Ideal.span {x} = Ideal.span {x} * F n` for all `n : ℕ`. -/
theorem inf_span_singleton_eq_mul_of_isLeftRegular_mk_one (F : ℕ → Ideal R)
    [hF : IsMulFiltration F] {x : R} (hx : x ∈ F 1)
    (hreg : IsLeftRegular (AssociatedGraded.mk F 1 x hx)) (n : ℕ) :
    F (n + 1) ⊓ Ideal.span {x} = Ideal.span {x} * F n := by
  have hvv := (isLeftRegular_mk_one_iff F hx).mp hreg
  refine le_antisymm ?_ (le_inf ?_ Ideal.mul_le_left)
  · have hstep : ∀ k : ℕ, ∀ r : R, x * r ∈ F (k + 1) → r ∈ F k := fun k ↦ by
      induction k with
      | zero => intro _ _; rw [hF.zero_eq_top]; exact Submodule.mem_top
      | succ k ih => intro r hr; exact hvv k r (ih r (hF.antitone (Nat.le_succ _) hr)) hr
    intro w ⟨hwF, hwx⟩; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hwx
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x)) (hstep n r hwF)
  · exact (Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))).trans
      ((hF.mul_le 1 n).trans_eq (congrArg F (Nat.add_comm 1 n)))

/-- Converse Valabrega–Valla implication under `IsSMulRegular R x`. -/
theorem isLeftRegular_mk_one_of_isSMulRegular (F : ℕ → Ideal R) [IsMulFiltration F] {x : R}
    (hx : x ∈ F 1) (hregR : IsSMulRegular R x)
    (hvv : ∀ n : ℕ, F (n + 1) ⊓ Ideal.span {x} = Ideal.span {x} * F n) :
    IsLeftRegular (AssociatedGraded.mk F 1 x hx) := by
  rw [isLeftRegular_mk_one_iff]; intro n y _ hxy
  have hmem : x * y ∈ F (n + 2) ⊓ Ideal.span {x} := ⟨hxy, Ideal.mem_span_singleton.mpr ⟨y, rfl⟩⟩
  rw [hvv (n + 1), Ideal.mem_span_singleton_mul] at hmem
  obtain ⟨z, hz, hzx⟩ := hmem; exact hregR hzx ▸ hz

/-- **Valabrega–Valla Ideal-Intersection Criterion** under `IsSMulRegular R x`. -/
theorem isLeftRegular_mk_one_iff_inf_span_singleton_eq (F : ℕ → Ideal R) [IsMulFiltration F]
    {x : R} (hx : x ∈ F 1) (hregR : IsSMulRegular R x) :
    IsLeftRegular (AssociatedGraded.mk F 1 x hx) ↔
      ∀ n : ℕ, F (n + 1) ⊓ Ideal.span {x} = Ideal.span {x} * F n :=
  ⟨inf_span_singleton_eq_mul_of_isLeftRegular_mk_one F hx,
    isLeftRegular_mk_one_of_isSMulRegular F hx hregR⟩

end ValabregaValla

end Ideal.IsMulFiltration

/-! ### Normal filtration and normal tangent cone -/

namespace Ideal

section NormalFiltration

variable {R : Type*} [CommRing R]

/-- The normal filtration `n ↦ (I ^ n).integralClosureIdeal` of an ideal `I : Ideal R`. -/
noncomputable def normalFiltration (I : Ideal R) : ℕ → Ideal R :=
  fun n ↦ (I ^ n).integralClosureIdeal

lemma normalFiltration_def (I : Ideal R) :
    I.normalFiltration = fun n ↦ (I ^ n).integralClosureIdeal := (rfl)

@[grind =] lemma normalFiltration_apply (I : Ideal R) (n : ℕ) :
    I.normalFiltration n = (I ^ n).integralClosureIdeal := (rfl)

@[simp] theorem normalFiltration_zero (I : Ideal R) : I.normalFiltration 0 = ⊤ := by
  rw [normalFiltration_apply, pow_zero, Ideal.one_eq_top, integralClosureIdeal_top]

/-- Inclusion `I ^ n ≤ I.normalFiltration n` of ordinary powers in the normal filtration. -/
theorem pow_le_normalFiltration (I : Ideal R) (n : ℕ) : I ^ n ≤ I.normalFiltration n :=
  le_integralClosureIdeal (I ^ n)

/-- Monotonicity of `Ideal.normalFiltration` with respect to ideal inclusion `I ≤ J`. -/
theorem normalFiltration_mono {I J : Ideal R} (hIJ : I ≤ J) (n : ℕ) :
    I.normalFiltration n ≤ J.normalFiltration n :=
  integralClosureIdeal_mono (Ideal.pow_right_mono hIJ n)

/-- Antitonicity `k ≤ l → I.normalFiltration l ≤ I.normalFiltration k` across degrees. -/
theorem normalFiltration_antitone (I : Ideal R) : Antitone I.normalFiltration :=
  fun _ _ hab ↦ integralClosureIdeal_mono (Ideal.pow_le_pow_right hab)

/-- When `I` is integrally closed, `I.normalFiltration 1 = I`. -/
theorem normalFiltration_one_eq_of_isIntegrallyClosedIdeal {I : Ideal R}
    (hI : I.IsIntegrallyClosedIdeal) : I.normalFiltration 1 = I := by
  rw [normalFiltration_apply, pow_one, hI.integralClosureIdeal_eq]

/-- When `I` is a normal ideal, `I.normalFiltration n = I ^ n` for every `n : ℕ`. -/
theorem normalFiltration_eq_pow_of_isNormalIdeal {I : Ideal R} (hI : I.IsNormalIdeal) (n : ℕ) :
    I.normalFiltration n = I ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [normalFiltration_zero, pow_zero, Ideal.one_eq_top]
  · exact (hI.pow_isIntegrallyClosedIdeal n hn).integralClosureIdeal_eq

private lemma eval₂_reesAlgebra_monomial_coeff (I : Ideal R) {d : ℕ} {x : R}
    {P : (reesAlgebra I)[X]} (hPmonic : P.Monic)
    (hPeval : P.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial d x) = 0) :
    x ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
        ((P.coeff i : R[X]).coeff (d * (P.natDegree - i))) * x ^ i = 0 := by
  have h0 := congrArg (fun f : R[X] ↦ f.coeff (d * P.natDegree)) hPeval
  rw [Polynomial.coeff_zero, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
    Finset.sum_range_succ, add_comm] at h0
  convert h0 using 1; congr 1
  · rw [Subalgebra.algebraMap_apply, hPmonic.coeff_natDegree, OneMemClass.coe_one, one_mul,
      Polynomial.monomial_pow, Polynomial.coeff_monomial_same]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    conv_rhs => rw [show d * P.natDegree = d * (P.natDegree - i) + d * i by
      rw [← mul_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]]
    rw [Subalgebra.algebraMap_apply, Polynomial.monomial_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]

private lemma isIntegral_monomial_of_homog (I : Ideal R) {d m : ℕ} {x : R} {a : ℕ → R}
    (ha : ∀ i, a i ∈ I ^ (d * (m - i)))
    (heq : x ^ m + ∑ i ∈ Finset.range m, a i * x ^ i = 0) :
    IsIntegral (reesAlgebra I) (Polynomial.monomial d x) := by
  let c : ℕ → reesAlgebra I := fun i ↦
    ⟨Polynomial.monomial (d * (m - i)) (a i), reesAlgebra.monomial_mem.mpr (ha i)⟩
  let b : Fin m → reesAlgebra I := fun i ↦ c i.val
  refine ⟨Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt b), ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X])
      (Polynomial.monomial d x) (Polynomial.C (c i) * Polynomial.X ^ i)) m]
  change (Polynomial.monomial d x) ^ m + _ = 0
  have hsum : ∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X])
      (Polynomial.monomial d x) (Polynomial.C (c i) * Polynomial.X ^ i) =
      Polynomial.monomial (d * m) (∑ i ∈ Finset.range m, a i * x ^ i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Subalgebra.algebraMap_apply, Polynomial.monomial_pow]
    change Polynomial.monomial (d * (m - i)) (a i) * Polynomial.monomial (d * i) (x ^ i) = _
    rw [Polynomial.monomial_mul_monomial, ← mul_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
  rw [Polynomial.monomial_pow, hsum, ← map_add, heq, map_zero]

private lemma monomial_mem_integralClosure_reesAlgebra {I : Ideal R} {k : ℕ} {x : R}
    (hx : x ∈ (I ^ k).integralClosureIdeal) :
    Polynomial.monomial k x ∈ integralClosure (reesAlgebra I) R[X] := by
  obtain ⟨P, hPmonic, hPeval⟩ := (mem_integralClosureIdeal_iff (I ^ k) x).mp hx
  have hsum := eval₂_reesAlgebra_monomial_coeff (I ^ k) (d := 1) hPmonic hPeval
  simp only [one_mul] at hsum
  exact isIntegral_monomial_of_homog I (d := k) (m := P.natDegree)
    (a := fun i ↦ (P.coeff i : R[X]).coeff (P.natDegree - i))
    (fun i ↦ by rw [pow_mul]; exact (P.coeff i).property (P.natDegree - i)) hsum

/-- For every ideal `I : Ideal R`, `I.normalFiltration` is a multiplicative ideal filtration. -/
instance instIsMulFiltrationNormalFiltration (I : Ideal R) :
    Ideal.IsMulFiltration I.normalFiltration where
  zero_eq_top := I.normalFiltration_zero
  antitone := I.normalFiltration_antitone
  mul_le k l := Ideal.mul_le.mpr fun x hx y hy ↦ by
    obtain ⟨Q, hQmonic, hQeval⟩ := (integralClosure (reesAlgebra I) R[X]).mul_mem
      (monomial_mem_integralClosure_reesAlgebra hx) (monomial_mem_integralClosure_reesAlgebra hy)
    rw [Polynomial.monomial_mul_monomial] at hQeval
    have hsum := eval₂_reesAlgebra_monomial_coeff I (d := k + l) hQmonic hQeval
    exact (mem_integralClosureIdeal_iff (I ^ (k + l)) (x * y)).mpr <|
      isIntegral_monomial_of_homog (I ^ (k + l)) (d := 1) (m := Q.natDegree)
        (a := fun i ↦ (Q.coeff i : R[X]).coeff ((k + l) * (Q.natDegree - i)))
        (fun i ↦ by rw [one_mul, ← pow_mul]; exact (Q.coeff i).property _) hsum

/-- Normal tangent cone `\overline{G}(I) = AssociatedGraded I.normalFiltration`. -/
abbrev NormalTangentCone (I : Ideal R) : Type _ :=
  Ideal.IsMulFiltration.AssociatedGraded I.normalFiltration

/-- When `I` is normal, `I.NormalTangentCone ≃ₐ[R] I.AssociatedGraded` canonically. -/
noncomputable def normalTangentConeAlgEquivAssociatedGraded (I : Ideal R) (hN : I.IsNormalIdeal) :
    I.NormalTangentCone ≃ₐ[R] I.AssociatedGraded :=
  (IsMulFiltration.associatedGradedAlgEquivOfEq
    (I.normalFiltration_eq_pow_of_isNormalIdeal hN)).trans
      (IsMulFiltration.associatedGradedPowAlgEquiv I)

@[simp] lemma normalTangentConeAlgEquivAssociatedGraded_mk (I : Ideal R) (hN : I.IsNormalIdeal)
    (n : ℕ) (x : R) (hx : x ∈ I.normalFiltration n) :
    I.normalTangentConeAlgEquivAssociatedGraded hN
        (IsMulFiltration.AssociatedGraded.mk I.normalFiltration n x hx) =
      Ideal.AssociatedGraded.mk I n ⟨x, (I.normalFiltration_eq_pow_of_isNormalIdeal hN n) ▸ hx⟩ :=
  by simp [normalTangentConeAlgEquivAssociatedGraded]

@[simp] lemma normalTangentConeAlgEquivAssociatedGraded_symm_mk (I : Ideal R) (hN : I.IsNormalIdeal)
    (n : ℕ) (x : ↥(I ^ n)) :
    (I.normalTangentConeAlgEquivAssociatedGraded hN).symm (Ideal.AssociatedGraded.mk I n x) =
      IsMulFiltration.AssociatedGraded.mk I.normalFiltration n x.val
        (I.pow_le_normalFiltration n x.property) := by
  simp [normalTangentConeAlgEquivAssociatedGraded]

end NormalFiltration

/-! ### Positive-threshold reduction numbers and normal reduction numbers -/

section ReductionNumbers

variable {R : Type*} [CommRing R]

/-- `Q` admits a positive-threshold (`r ≥ 1`) reduction equality `I ^ (r + 1) = Q * I ^ r`. -/
def HasPosReduction (Q I : Ideal R) : Prop := ∃ r ≥ 1, I ^ (r + 1) = Q * I ^ r

lemma hasPosReduction_def (Q I : Ideal R) :
    Q.HasPosReduction I = (∃ r ≥ 1, I ^ (r + 1) = Q * I ^ r) := (rfl)

@[grind =] lemma hasPosReduction_iff (Q I : Ideal R) :
    Q.HasPosReduction I ↔ ∃ r ≥ 1, I ^ (r + 1) = Q * I ^ r := Iff.rfl

/-- Upward persistence of `I ^ (r + 1) = Q * I ^ r` to all `n ≥ r`. -/
theorem pow_add_one_eq_mul_of_ge {Q I : Ideal R} {r : ℕ} (hr : I ^ (r + 1) = Q * I ^ r) {n : ℕ}
    (hn : r ≤ n) : I ^ (n + 1) = Q * I ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  calc I ^ (r + k + 1) = I ^ (r + 1) * I ^ k := by rw [← pow_add]; congr 1; omega
    _ = Q * (I ^ r * I ^ k) := by rw [hr, mul_assoc]
    _ = Q * I ^ (r + k) := by rw [← pow_add]

/-- Every reduction `Q.IsReductionOn I R` satisfies `Q.HasPosReduction I`. -/
theorem HasPosReduction.of_isReductionOn {Q I : Ideal R} (hQ : Q.IsReductionOn I R) :
    Q.HasPosReduction I := by
  obtain ⟨_, n, hn⟩ := (isReductionOn_ring_iff Q I).mp hQ
  exact ⟨max n 1, le_max_right n 1, pow_add_one_eq_mul_of_ge hn.symm (le_max_left n 1)⟩

/-- Positive-threshold reduction number `r_Q(I) = sInf {r ≥ 1 | I ^ (r + 1) = Q * I ^ r}`. -/
noncomputable def posReductionNumber (Q I : Ideal R) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ I ^ (r + 1) = Q * I ^ r}

lemma posReductionNumber_def (Q I : Ideal R) :
    Q.posReductionNumber I = sInf {r : ℕ | 1 ≤ r ∧ I ^ (r + 1) = Q * I ^ r} := (rfl)

/-- Guarded fallback: `Q.posReductionNumber I = 0` when `¬ Q.HasPosReduction I`. -/
theorem posReductionNumber_eq_zero_of_not_hasPosReduction {Q I : Ideal R}
    (h : ¬ Q.HasPosReduction I) : Q.posReductionNumber I = 0 := by
  rw [posReductionNumber_def]
  exact Nat.sInf_empty ▸ congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦
    h ⟨r, hr.1, hr.2⟩)

/-- Attainment `I ^ (r_Q(I) + 1) = Q * I ^ r_Q(I)` under `Q.HasPosReduction I`. -/
theorem HasPosReduction.posReductionNumber_spec {Q I : Ideal R} (h : Q.HasPosReduction I) :
    I ^ (Q.posReductionNumber I + 1) = Q * I ^ (Q.posReductionNumber I) :=
  (Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ I ^ (r + 1) = Q * I ^ r}) h).2

/-- Positivity `1 ≤ Q.posReductionNumber I` under `Q.HasPosReduction I`. -/
theorem HasPosReduction.one_le_posReductionNumber {Q I : Ideal R} (h : Q.HasPosReduction I) :
    1 ≤ Q.posReductionNumber I :=
  (Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ I ^ (r + 1) = Q * I ^ r}) h).1

/-- Minimality characterization `Q.posReductionNumber I ≤ n ↔ I ^ (n + 1) = Q * I ^ n` (`n ≥ 1`). -/
theorem HasPosReduction.posReductionNumber_le_iff {Q I : Ideal R} (h : Q.HasPosReduction I)
    {n : ℕ} (hn : 1 ≤ n) : Q.posReductionNumber I ≤ n ↔ I ^ (n + 1) = Q * I ^ n :=
  ⟨fun hle ↦ pow_add_one_eq_mul_of_ge h.posReductionNumber_spec hle,
    fun heq ↦ Nat.sInf_le ⟨hn, heq⟩⟩

/-- Unconditional degree-`1` characterization `Q.posReductionNumber I = 1 ↔ I ^ 2 = Q * I`. -/
theorem posReductionNumber_eq_one_iff (Q I : Ideal R) :
    Q.posReductionNumber I = 1 ↔ I ^ 2 = Q * I := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · by_cases h : Q.HasPosReduction I
    · have hspec := h.posReductionNumber_spec; rw [h1, pow_one] at hspec; exact hspec
    · rw [posReductionNumber_eq_zero_of_not_hasPosReduction h] at h1; exact absurd h1 (by decide)
  · have hhas : Q.HasPosReduction I := ⟨1, le_rfl, by simpa [pow_one] using h2⟩
    exact le_antisymm ((hhas.posReductionNumber_le_iff le_rfl).mpr (by simpa [pow_one] using h2))
      hhas.one_le_posReductionNumber

/-- Bridge to `Ideal.reductionNumberOn`: `Q.posReductionNumber I = max (Q.reductionNumberOn I R) 1`
whenever `Q.IsReductionOn I R`. -/
theorem posReductionNumber_eq_max_reductionNumberOn {Q I : Ideal R} (hQ : Q.IsReductionOn I R) :
    Q.posReductionNumber I = max (Q.reductionNumberOn I R) 1 := by
  have hhas : Q.HasPosReduction I := HasPosReduction.of_isReductionOn hQ
  have hspec : Q * I ^ (Q.reductionNumberOn I R) = I ^ (Q.reductionNumberOn I R + 1) := by
    simpa only [smul_eq_mul, Ideal.mul_top] using hQ.reductionNumberOn_spec
  refine le_antisymm ((hhas.posReductionNumber_le_iff (le_max_right _ _)).mpr
      (pow_add_one_eq_mul_of_ge hspec.symm (le_max_left _ _)))
    (max_le ((hQ.reductionNumberOn_le_iff (n := Q.posReductionNumber I)).mpr ?_)
      hhas.one_le_posReductionNumber)
  simp only [smul_eq_mul, Ideal.mul_top, hhas.posReductionNumber_spec.symm]

/-- Minimal positive-threshold reduction number over minimal reductions `Q` of `I`. -/
noncomputable def minPosReductionNumber (I : Ideal R) : ℕ :=
  sInf {Ideal.posReductionNumber Q I | (Q : Ideal R) (_ : Q.IsMinimalReduction I)}

lemma minPosReductionNumber_def (I : Ideal R) :
    I.minPosReductionNumber =
      sInf {Ideal.posReductionNumber Q I | (Q : Ideal R) (_ : Q.IsMinimalReduction I)} := (rfl)

/-- `I.minPosReductionNumber ≤ Q.posReductionNumber I` for every minimal reduction `Q` of `I`. -/
theorem minPosReductionNumber_le_of_isMinimalReduction {Q I : Ideal R}
    (hQ : Q.IsMinimalReduction I) : I.minPosReductionNumber ≤ Q.posReductionNumber I :=
  Nat.sInf_le ⟨Q, hQ, rfl⟩

/-- Attainment of `I.minPosReductionNumber` on a minimal reduction when one exists. -/
theorem exists_isMinimalReduction_posReductionNumber_eq {I : Ideal R}
    (h : ∃ Q : Ideal R, Q.IsMinimalReduction I) :
    ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ Q.posReductionNumber I = I.minPosReductionNumber := by
  obtain ⟨Q₀, hQ₀⟩ := h; rw [minPosReductionNumber_def]
  obtain ⟨Q, hQ, hQeq⟩ := Nat.sInf_mem
    (s := {Ideal.posReductionNumber Q I | (Q : Ideal R) (_ : Q.IsMinimalReduction I)})
    ⟨Q₀.posReductionNumber I, Q₀, hQ₀, rfl⟩
  exact ⟨Q, hQ, hQeq⟩

/-- Positivity `1 ≤ I.minPosReductionNumber` whenever `I` admits a minimal reduction. -/
theorem one_le_minPosReductionNumber_of_exists_isMinimalReduction {I : Ideal R}
    (h : ∃ Q : Ideal R, Q.IsMinimalReduction I) : 1 ≤ I.minPosReductionNumber := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_isMinimalReduction_posReductionNumber_eq h
  exact hQeq ▸ (HasPosReduction.of_isReductionOn hQ.isReductionOn).one_le_posReductionNumber

/-- Guarded fallback: `I.minPosReductionNumber = 0` when `I` admits no minimal reduction. -/
theorem minPosReductionNumber_eq_zero_of_forall_not_isMinimalReduction {I : Ideal R}
    (h : ∀ Q : Ideal R, ¬ Q.IsMinimalReduction I) : I.minPosReductionNumber = 0 := by
  rw [minPosReductionNumber_def]
  exact Nat.sInf_empty ▸ congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨Q, hQ, _⟩ ↦
    h Q hQ)

/-- `I.minPosReductionNumber = 1` iff `I ^ 2 = Q * I` for some minimal reduction `Q` of `I`. -/
theorem minPosReductionNumber_eq_one_iff (I : Ideal R) :
    I.minPosReductionNumber = 1 ↔ ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ I ^ 2 = Q * I := by
  refine ⟨fun h1 ↦ ?_, fun ⟨Q, hQ, h2⟩ ↦ ?_⟩
  · by_cases h : ∃ Q : Ideal R, Q.IsMinimalReduction I
    · obtain ⟨Q, hQ, hQeq⟩ := exists_isMinimalReduction_posReductionNumber_eq h
      exact ⟨Q, hQ, (posReductionNumber_eq_one_iff Q I).mp (hQeq.trans h1)⟩
    · push Not at h; rw [minPosReductionNumber_eq_zero_of_forall_not_isMinimalReduction h] at h1
      exact absurd h1 (by decide)
  · exact le_antisymm ((minPosReductionNumber_le_of_isMinimalReduction hQ).trans_eq
      ((posReductionNumber_eq_one_iff Q I).mpr h2))
      (one_le_minPosReductionNumber_of_exists_isMinimalReduction ⟨Q, hQ⟩)

/-- `I.normalFiltration (r + 1) = Q * I.normalFiltration r` for some `r ≥ 1`. -/
def HasRelNormalReduction (Q I : Ideal R) : Prop :=
  ∃ r ≥ 1, I.normalFiltration (r + 1) = Q * I.normalFiltration r

lemma hasRelNormalReduction_def (Q I : Ideal R) :
    Q.HasRelNormalReduction I =
      (∃ r ≥ 1, I.normalFiltration (r + 1) = Q * I.normalFiltration r) := (rfl)

@[grind =] lemma hasRelNormalReduction_iff (Q I : Ideal R) :
    Q.HasRelNormalReduction I ↔
      ∃ r ≥ 1, I.normalFiltration (r + 1) = Q * I.normalFiltration r := Iff.rfl

/-- Relative normal reduction number `nr_Q(I)`. -/
noncomputable def relNormalReductionNumber (Q I : Ideal R) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ I.normalFiltration (r + 1) = Q * I.normalFiltration r}

lemma relNormalReductionNumber_def (Q I : Ideal R) :
    Q.relNormalReductionNumber I =
      sInf {r : ℕ | 1 ≤ r ∧ I.normalFiltration (r + 1) = Q * I.normalFiltration r} := (rfl)

/-- Guarded fallback: `Q.relNormalReductionNumber I = 0` when `¬ Q.HasRelNormalReduction I`. -/
theorem relNormalReductionNumber_eq_zero_of_not_hasRelNormalReduction {Q I : Ideal R}
    (h : ¬ Q.HasRelNormalReduction I) : Q.relNormalReductionNumber I = 0 := by
  rw [relNormalReductionNumber_def]
  exact Nat.sInf_empty ▸ congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦
    h ⟨r, hr.1, hr.2⟩)

/-- Attainment of `Q.relNormalReductionNumber I` under `Q.HasRelNormalReduction I`. -/
theorem HasRelNormalReduction.relNormalReductionNumber_spec {Q I : Ideal R}
    (h : Q.HasRelNormalReduction I) :
    I.normalFiltration (Q.relNormalReductionNumber I + 1) =
      Q * I.normalFiltration (Q.relNormalReductionNumber I) :=
  (Nat.sInf_mem
    (s := {r : ℕ | 1 ≤ r ∧ I.normalFiltration (r + 1) = Q * I.normalFiltration r}) h).2

/-- Positivity `1 ≤ Q.relNormalReductionNumber I` under `Q.HasRelNormalReduction I`. -/
theorem HasRelNormalReduction.one_le_relNormalReductionNumber {Q I : Ideal R}
    (h : Q.HasRelNormalReduction I) : 1 ≤ Q.relNormalReductionNumber I :=
  (Nat.sInf_mem
    (s := {r : ℕ | 1 ≤ r ∧ I.normalFiltration (r + 1) = Q * I.normalFiltration r}) h).1

/-- Upper bound `Q.relNormalReductionNumber I ≤ n` from single-step equality at `n ≥ 1`. -/
theorem relNormalReductionNumber_le {Q I : Ideal R} {n : ℕ} (hn : 1 ≤ n)
    (heq : I.normalFiltration (n + 1) = Q * I.normalFiltration n) :
    Q.relNormalReductionNumber I ≤ n := Nat.sInf_le ⟨hn, heq⟩

/-- Degree-`1` characterization `nr_Q(I) = 1 ↔ I.normalFiltration 2 = Q * I.normalFiltration 1`. -/
theorem relNormalReductionNumber_eq_one_iff (Q I : Ideal R) :
    Q.relNormalReductionNumber I = 1 ↔ I.normalFiltration 2 = Q * I.normalFiltration 1 := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · by_cases h : Q.HasRelNormalReduction I
    · have hspec := h.relNormalReductionNumber_spec; rwa [h1] at hspec
    · rw [relNormalReductionNumber_eq_zero_of_not_hasRelNormalReduction h] at h1
      exact absurd h1 (by decide)
  · exact le_antisymm (relNormalReductionNumber_le le_rfl h2)
      (HasRelNormalReduction.one_le_relNormalReductionNumber ⟨1, le_rfl, h2⟩)

/-- `∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n` for some `r ≥ 1`. -/
def HasNormalReduction (Q I : Ideal R) : Prop :=
  ∃ r ≥ 1, ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n

lemma hasNormalReduction_def (Q I : Ideal R) :
    Q.HasNormalReduction I =
      (∃ r ≥ 1, ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n) := (rfl)

@[grind =] lemma hasNormalReduction_iff (Q I : Ideal R) :
    Q.HasNormalReduction I ↔
      ∃ r ≥ 1, ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n := Iff.rfl

/-- Every normal reduction satisfies `Q.HasRelNormalReduction I`. -/
theorem HasNormalReduction.hasRelNormalReduction {Q I : Ideal R} (h : Q.HasNormalReduction I) :
    Q.HasRelNormalReduction I := let ⟨r, hr1, hr⟩ := h; ⟨r, hr1, hr r le_rfl⟩

/-- Normal reduction number `\bar{r}_Q(I)`. -/
noncomputable def normalReductionNumber (Q I : Ideal R) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n}

lemma normalReductionNumber_def (Q I : Ideal R) :
    Q.normalReductionNumber I =
      sInf {r : ℕ | 1 ≤ r ∧ ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n} := (rfl)

/-- Guarded fallback: `Q.normalReductionNumber I = 0` when `¬ Q.HasNormalReduction I`. -/
theorem normalReductionNumber_eq_zero_of_not_hasNormalReduction {Q I : Ideal R}
    (h : ¬ Q.HasNormalReduction I) : Q.normalReductionNumber I = 0 := by
  rw [normalReductionNumber_def]
  exact Nat.sInf_empty ▸ congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦
    h ⟨r, hr.1, hr.2⟩)

/-- Attainment of `Q.normalReductionNumber I` under `Q.HasNormalReduction I`. -/
theorem HasNormalReduction.normalReductionNumber_spec {Q I : Ideal R} (h : Q.HasNormalReduction I) :
    ∀ n ≥ Q.normalReductionNumber I, I.normalFiltration (n + 1) = Q * I.normalFiltration n :=
  (Nat.sInf_mem
    (s := {r : ℕ | 1 ≤ r ∧ ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n}) h).2

/-- Positivity `1 ≤ Q.normalReductionNumber I` under `Q.HasNormalReduction I`. -/
theorem HasNormalReduction.one_le_normalReductionNumber {Q I : Ideal R}
    (h : Q.HasNormalReduction I) : 1 ≤ Q.normalReductionNumber I :=
  (Nat.sInf_mem
    (s := {r : ℕ | 1 ≤ r ∧ ∀ n ≥ r, I.normalFiltration (n + 1) = Q * I.normalFiltration n}) h).1

/-- Minimality characterization of `Q.normalReductionNumber I` for `n ≥ 1`. -/
theorem HasNormalReduction.normalReductionNumber_le_iff {Q I : Ideal R} (h : Q.HasNormalReduction I)
    {n : ℕ} (hn : 1 ≤ n) : Q.normalReductionNumber I ≤ n ↔
      ∀ m ≥ n, I.normalFiltration (m + 1) = Q * I.normalFiltration m :=
  ⟨fun hle m hm ↦ h.normalReductionNumber_spec m (hle.trans hm), fun hall ↦ Nat.sInf_le ⟨hn, hall⟩⟩

/-- Degree-`1` characterization of `Q.normalReductionNumber I = 1`. -/
theorem normalReductionNumber_eq_one_iff (Q I : Ideal R) :
    Q.normalReductionNumber I = 1 ↔
      ∀ n ≥ 1, I.normalFiltration (n + 1) = Q * I.normalFiltration n := by
  refine ⟨fun h1 n hn ↦ ?_, fun hall ↦ ?_⟩
  · by_cases h : Q.HasNormalReduction I
    · exact h.normalReductionNumber_spec n (h1 ▸ hn)
    · rw [normalReductionNumber_eq_zero_of_not_hasNormalReduction h] at h1
      exact absurd h1 (by decide)
  · have hhas : Q.HasNormalReduction I := ⟨1, le_rfl, hall⟩
    exact le_antisymm ((hhas.normalReductionNumber_le_iff le_rfl).mpr hall)
      hhas.one_le_normalReductionNumber

/-- Fundamental comparison `nr_Q(I) ≤ \bar{r}_Q(I)` under `Q.HasNormalReduction I`. -/
theorem HasNormalReduction.relNormalReductionNumber_le_normalReductionNumber {Q I : Ideal R}
    (h : Q.HasNormalReduction I) : Q.relNormalReductionNumber I ≤ Q.normalReductionNumber I :=
  relNormalReductionNumber_le h.one_le_normalReductionNumber (h.normalReductionNumber_spec _ le_rfl)

/-- When `I` is normal, `Q.HasRelNormalReduction I ↔ Q.HasPosReduction I`. -/
theorem IsNormalIdeal.hasRelNormalReduction_iff_hasPosReduction {Q I : Ideal R}
    (hN : I.IsNormalIdeal) : Q.HasRelNormalReduction I ↔ Q.HasPosReduction I := by
  simp only [hasRelNormalReduction_iff, hasPosReduction_iff,
    I.normalFiltration_eq_pow_of_isNormalIdeal hN]

/-- When `I` is normal, `Q.HasNormalReduction I ↔ Q.HasPosReduction I`. -/
theorem IsNormalIdeal.hasNormalReduction_iff_hasPosReduction {Q I : Ideal R}
    (hN : I.IsNormalIdeal) : Q.HasNormalReduction I ↔ Q.HasPosReduction I := by
  simp only [hasNormalReduction_iff, hasPosReduction_iff,
    I.normalFiltration_eq_pow_of_isNormalIdeal hN]
  exact ⟨fun ⟨r, hr1, hr⟩ ↦ ⟨r, hr1, hr r le_rfl⟩,
    fun ⟨r, hr1, hr⟩ ↦ ⟨r, hr1, fun _ hn ↦ pow_add_one_eq_mul_of_ge hr hn⟩⟩

/-- Collapse `nr_Q(I) = r_Q(I)` for a normal ideal `I`. -/
theorem IsNormalIdeal.relNormalReductionNumber_eq_posReductionNumber {Q I : Ideal R}
    (hN : I.IsNormalIdeal) : Q.relNormalReductionNumber I = Q.posReductionNumber I := by
  simp only [relNormalReductionNumber_def, posReductionNumber_def,
    I.normalFiltration_eq_pow_of_isNormalIdeal hN]

/-- Collapse `\bar{r}_Q(I) = r_Q(I)` for a normal ideal `I`. -/
theorem IsNormalIdeal.normalReductionNumber_eq_posReductionNumber {Q I : Ideal R}
    (hN : I.IsNormalIdeal) : Q.normalReductionNumber I = Q.posReductionNumber I := by
  rw [normalReductionNumber_def, posReductionNumber_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, I.normalFiltration_eq_pow_of_isNormalIdeal hN]
  exact ⟨fun ⟨hr1, hr⟩ ↦ ⟨hr1, hr r le_rfl⟩,
    fun ⟨hr1, hr⟩ ↦ ⟨hr1, fun _ hn ↦ pow_add_one_eq_mul_of_ge hr hn⟩⟩

private lemma normalFiltration_succ_eq_mul_of_valabregaValla {Q I : Ideal R}
    (hrel : Q.HasRelNormalReduction I) (hQ1 : Q ≤ I.normalFiltration 1)
    (hvv : ∀ n ≥ Q.relNormalReductionNumber I,
      Q ⊓ I.normalFiltration (n + 1) = Q * I.normalFiltration n)
    {n : ℕ} (hn : Q.relNormalReductionNumber I ≤ n) :
    I.normalFiltration (n + 1) = Q * I.normalFiltration n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact hrel.relNormalReductionNumber_spec
  | succ k ih =>
    have hleQ : I.normalFiltration (Q.relNormalReductionNumber I + (k + 1) + 1) ≤ Q :=
      (I.normalFiltration_antitone (Nat.le_succ _)).trans
        ((ih (Nat.le_add_right _ k)).symm ▸ Ideal.mul_le_left)
    refine le_antisymm ?_ ((Ideal.mul_mono_left hQ1).trans
      ((IsMulFiltration.mul_le 1 _).trans_eq (by congr 1; omega)))
    rw [← inf_eq_right.mpr hleQ]; exact (hvv _ (Nat.le_add_right _ (k + 1))).le

/-- **Valabrega–Valla Normal-Reduction Persistence**: if `Q.HasRelNormalReduction I`,
`Q ≤ I.normalFiltration 1`, and `∀ n ≥ nr_Q(I), Q ⊓ I.normalFiltration (n + 1) = Q *
I.normalFiltration n`, then `Q.HasNormalReduction I`. -/
theorem hasNormalReduction_of_valabregaValla {Q I : Ideal R} (hrel : Q.HasRelNormalReduction I)
    (hQ1 : Q ≤ I.normalFiltration 1)
    (hvv : ∀ n ≥ Q.relNormalReductionNumber I,
      Q ⊓ I.normalFiltration (n + 1) = Q * I.normalFiltration n) : Q.HasNormalReduction I :=
  ⟨Q.relNormalReductionNumber I, hrel.one_le_relNormalReductionNumber,
    fun _ hn ↦ normalFiltration_succ_eq_mul_of_valabregaValla hrel hQ1 hvv hn⟩

/-- **Valabrega–Valla Collapse (`\bar{r}_Q(I) = nr_Q(I)`)**. -/
theorem normalReductionNumber_eq_relNormalReductionNumber_of_valabregaValla {Q I : Ideal R}
    (hrel : Q.HasRelNormalReduction I) (hQ1 : Q ≤ I.normalFiltration 1)
    (hvv : ∀ n ≥ Q.relNormalReductionNumber I,
      Q ⊓ I.normalFiltration (n + 1) = Q * I.normalFiltration n) :
    Q.normalReductionNumber I = Q.relNormalReductionNumber I := by
  have hnorm := hasNormalReduction_of_valabregaValla hrel hQ1 hvv
  exact le_antisymm ((hnorm.normalReductionNumber_le_iff hrel.one_le_relNormalReductionNumber).mpr
      fun _ hn ↦ normalFiltration_succ_eq_mul_of_valabregaValla hrel hQ1 hvv hn)
    hnorm.relNormalReductionNumber_le_normalReductionNumber

end ReductionNumbers

/-! ### Goto–Iai–Watanabe good ideals and Artinian Gorenstein linkage -/

section GoodIdeals

variable {R : Type*} [CommRing R]

/-- Goto–Iai–Watanabe good-ideal pair: `I ^ 2 = Q * I` and `Q.colon I = I`. -/
def IsGoodIdealWith (Q I : Ideal R) : Prop := I ^ 2 = Q * I ∧ Q.colon I = I

lemma isGoodIdealWith_def (Q I : Ideal R) :
    IsGoodIdealWith Q I = (I ^ 2 = Q * I ∧ Q.colon I = I) := (rfl)

@[grind =] lemma isGoodIdealWith_iff (Q I : Ideal R) :
    IsGoodIdealWith Q I ↔ I ^ 2 = Q * I ∧ Q.colon I = I := Iff.rfl

lemma IsGoodIdealWith.sq_eq_mul {Q I : Ideal R} (h : IsGoodIdealWith Q I) : I ^ 2 = Q * I := h.1

lemma IsGoodIdealWith.colon_eq {Q I : Ideal R} (h : IsGoodIdealWith Q I) : Q.colon I = I := h.2

/-- If `Q.IsGoodIdealWith I`, then `Q ≤ I`. -/
theorem IsGoodIdealWith.le {Q I : Ideal R} (h : IsGoodIdealWith Q I) : Q ≤ I :=
  h.colon_eq ▸ Ideal.le_colon

/-- If `Q.IsGoodIdealWith I`, then `I ^ 2 ≤ Q`. -/
theorem IsGoodIdealWith.sq_le {Q I : Ideal R} (h : IsGoodIdealWith Q I) : I ^ 2 ≤ Q :=
  h.sq_eq_mul.le.trans Ideal.mul_le_left

/-- Every `Q` with `Q.IsGoodIdealWith I` is a reduction of `I`. -/
theorem IsGoodIdealWith.isReductionOn {Q I : Ideal R} (h : IsGoodIdealWith Q I) :
    Q.IsReductionOn I R :=
  (isReductionOn_ring_iff Q I).mpr ⟨h.le, 1, by simpa [pow_one] using h.sq_eq_mul.symm⟩

/-- Every `Q` with `Q.IsGoodIdealWith I` has `Q.posReductionNumber I = 1`. -/
theorem IsGoodIdealWith.posReductionNumber_eq_one {Q I : Ideal R} (h : IsGoodIdealWith Q I) :
    Q.posReductionNumber I = 1 := (posReductionNumber_eq_one_iff Q I).mpr h.sq_eq_mul

/-- Goto–Iai–Watanabe good ideal: `I` admits a minimal reduction `Q` with `IsGoodIdealWith Q I`. -/
def IsGoodIdeal (I : Ideal R) : Prop :=
  ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ IsGoodIdealWith Q I

lemma isGoodIdeal_def (I : Ideal R) :
    I.IsGoodIdeal = (∃ Q : Ideal R, Q.IsMinimalReduction I ∧ IsGoodIdealWith Q I) := (rfl)

@[grind =] lemma isGoodIdeal_iff (I : Ideal R) :
    I.IsGoodIdeal ↔ ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ IsGoodIdealWith Q I := Iff.rfl

/-- Every good ideal has `I.minPosReductionNumber = 1`. -/
theorem IsGoodIdeal.minPosReductionNumber_eq_one {I : Ideal R} (h : I.IsGoodIdeal) :
    I.minPosReductionNumber = 1 :=
  let ⟨Q, hQ, hgood⟩ := h; (minPosReductionNumber_eq_one_iff I).mpr ⟨Q, hQ, hgood.sq_eq_mul⟩

/-- **Artinian Gorenstein Linkage Length Additivity**:
`Module.length R (R ⧸ Q.colon I) + Module.length R (R ⧸ I) = Module.length R (R ⧸ Q)`. -/
theorem length_quotient_colon_add_length_quotient_of_isGorensteinArtin {Q I : Ideal R}
    (hQI : Q ≤ I) [IsLocalRing (R ⧸ Q)] [IsArtinianRing (R ⧸ Q)]
    (hGor : IsLocalRing.IsGorensteinArtin (R ⧸ Q)) :
    Module.length R (R ⧸ Q.colon I) + Module.length R (R ⧸ I) = Module.length R (R ⧸ Q) :=
  (Ideal.isLinkedMod_colon_of_isGorensteinArtin hGor hQI).add_length_quotient_eq hGor

/-- **Artinian Gorenstein Quotient Colon Length Identity**:
`Module.length R ↥((Q.colon I).map (Ideal.Quotient.mk Q)) = Module.length R (R ⧸ I)`. -/
theorem length_map_mk_colon_eq_length_quotient_of_isGorensteinArtin {Q I : Ideal R}
    (hQI : Q ≤ I) [IsLocalRing (R ⧸ Q)] [IsArtinianRing (R ⧸ Q)]
    (hGor : IsLocalRing.IsGorensteinArtin (R ⧸ Q)) :
    Module.length R ↥((Q.colon I).map (Ideal.Quotient.mk Q)) = Module.length R (R ⧸ I) := by
  have h1 := Ideal.length_map_mk_add_length_quotient (Ideal.le_colon : Q ≤ Q.colon I)
  have h2 := length_quotient_colon_add_length_quotient_of_isGorensteinArtin hQI hGor
  exact WithTop.add_right_cancel (α := ℕ) (Ideal.length_quotient_ne_top_of_le Ideal.le_colon)
    (h1.trans (h2.symm.trans (add_comm _ _)))

/-- **Goto–Iai–Watanabe Colength Criterion**: when `Q ≤ I`, `I ^ 2 ≤ Q`, and `R ⧸ Q` is Artinian
Gorenstein local, `Q.colon I = I ↔ 2 * Module.length R (R ⧸ I) = Module.length R (R ⧸ Q)`. -/
theorem colon_eq_self_iff_two_mul_length_quotient_eq {Q I : Ideal R} (hQI : Q ≤ I) (hI2 : I ^ 2 ≤ Q)
    [IsLocalRing (R ⧸ Q)] [IsArtinianRing (R ⧸ Q)] (hGor : IsLocalRing.IsGorensteinArtin (R ⧸ Q)) :
    Q.colon I = I ↔ 2 * Module.length R (R ⧸ I) = Module.length R (R ⧸ Q) := by
  have hadd := length_quotient_colon_add_length_quotient_of_isGorensteinArtin hQI hGor
  refine ⟨fun hcol ↦ by rw [two_mul, ← hadd, hcol], fun hlen ↦ ?_⟩
  have hfin : Module.length R (R ⧸ I) ≠ ⊤ := Ideal.length_quotient_ne_top_of_le hQI
  have hIcol : I ≤ Q.colon I := fun a ha ↦ Submodule.mem_colon.mpr fun b hb ↦
    hI2 (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb)
  exact ((Ideal.length_quotient_eq_iff_eq hfin hIcol).mp
    (WithTop.add_right_cancel (α := ℕ) hfin (hadd.trans (hlen.symm.trans (two_mul _))))).symm

/-- **Goto–Iai–Watanabe Good-Ideal Characterization over Artinian Gorenstein Quotients**. -/
theorem isGoodIdealWith_iff_sq_eq_mul_and_two_mul_length_quotient_eq {Q I : Ideal R} (hQI : Q ≤ I)
    [IsLocalRing (R ⧸ Q)] [IsArtinianRing (R ⧸ Q)] (hGor : IsLocalRing.IsGorensteinArtin (R ⧸ Q)) :
    Q.IsGoodIdealWith I ↔
      I ^ 2 = Q * I ∧ 2 * Module.length R (R ⧸ I) = Module.length R (R ⧸ Q) := by
  rw [isGoodIdealWith_iff]
  exact and_congr_right fun hsq ↦
    colon_eq_self_iff_two_mul_length_quotient_eq hQI (hsq.le.trans Ideal.mul_le_left) hGor

end GoodIdeals
end Ideal

/-! ### `[Nontrivial]` positive and negative witnesses over `ZMod 4`, `ZMod 8`, and `ℤ` -/

section Witnesses
namespace Ideal

private instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma maximalIdeal_zmod_two_pow_eq {k : ℕ} [NeZero k] :
    IsLocalRing.maximalIdeal (ZMod (2 ^ k)) = Ideal.span {(2 : ZMod (2 ^ k))} := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hnc : ¬ Nat.Coprime x.val (2 ^ k) :=
      mt (ZMod.isUnit_iff_coprime x.val (2 ^ k)).mpr (by simpa [ZMod.natCast_zmod_val] using hx)
    have hdvd : 2 ∣ x.val := by
      by_contra hndvd; exact hnc ((Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
    obtain ⟨q, hq⟩ := hdvd; refine Ideal.mem_span_singleton.mpr ⟨q, ?_⟩
    have hc : (x.val : ZMod (2 ^ k)) = ((2 * q : ℕ) : ZMod (2 ^ k)) := congrArg Nat.cast hq
    rwa [ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_ofNat] at hc
  · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hc := (ZMod.isUnit_iff_coprime 2 (2 ^ k)).mp (by simpa using hu)
    exact absurd (Nat.dvd_one.mp (hc.dvd_of_dvd_mul_left
      ⟨2 ^ (k - 1), by rw [mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero
        (NeZero.ne k))]⟩)) (by decide)

private lemma span_two_zmod_four_sq :
    (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; decide

/-- Positive witness over `ZMod 4`: `⊥` and `(2)` form a good-ideal pair. -/
theorem isGoodIdealWith_bot_span_two_zmod_four :
    (⊥ : Ideal (ZMod 4)).IsGoodIdealWith (Ideal.span {(2 : ZMod 4)}) :=
  ⟨by rw [span_two_zmod_four_sq, bot_mul], ZMod.isLinkedMod_bot_span_two_zmod4.eq_colon_left.symm⟩

/-- Positive witness over `ZMod 4`: the maximal ideal `(2)` is a Goto–Iai–Watanabe good ideal. -/
theorem isGoodIdeal_span_two_zmod_four : (Ideal.span {(2 : ZMod 4)}).IsGoodIdeal := by
  refine ⟨⊥, ?_, isGoodIdealWith_bot_span_two_zmod_four⟩
  have hmax : IsLocalRing.maximalIdeal (ZMod (2 ^ 2)) = Ideal.span {(2 : ZMod (2 ^ 2))} :=
    maximalIdeal_zmod_two_pow_eq (k := 2)
  change (⊥ : Ideal (ZMod (2 ^ 2))).IsMinimalReduction (Ideal.span {(2 : ZMod (2 ^ 2))})
  rw [← hmax]; exact (isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing ⊥).mpr rfl

private noncomputable def zmodFourQuotBotEquiv : ZMod 4 ⧸ (⊥ : Ideal (ZMod 4)) ≃+* ZMod 4 :=
  RingEquiv.ofBijective (Ideal.Quotient.lift ⊥ (RingHom.id (ZMod 4)) fun _ h ↦ h)
    ⟨fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr (sub_eq_zero.mpr hab), fun x ↦ ⟨Ideal.Quotient.mk ⊥ x, rfl⟩⟩

private instance instIsLocalRingZModFourQuotBot :
    IsLocalRing (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) := zmodFourQuotBotEquiv.symm.isLocalRing

private instance instFiniteZModFourQuotBot : Finite (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) :=
  Quotient.finite _

/-- Over `ZMod 4`, `2 * length (ZMod 4 ⧸ (2)) = length (ZMod 4 ⧸ ⊥)`. -/
theorem two_mul_length_quotient_span_two_zmod_four :
    2 * Module.length (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) =
      Module.length (ZMod 4) (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) := by
  have hGor : IsLocalRing.IsGorensteinArtin (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) :=
    zmodFourQuotBotEquiv.symm.isGorensteinArtin_iff.mp IsLocalRing.instIsGorensteinArtinZMod4
  exact (colon_eq_self_iff_two_mul_length_quotient_eq bot_le
    span_two_zmod_four_sq.le hGor).mp isGoodIdealWith_bot_span_two_zmod_four.colon_eq

/-- Sharp multiplicative filtration `(⊤, (2), ⊥, ⊥, ...)` over `ZMod 4`. -/
def zmodFourSharpFiltration : ℕ → Ideal (ZMod 4)
  | 0 => ⊤
  | 1 => Ideal.span {(2 : ZMod 4)}
  | _ + 2 => ⊥

@[simp] lemma zmodFourSharpFiltration_zero : zmodFourSharpFiltration 0 = ⊤ := (rfl)

@[simp] lemma zmodFourSharpFiltration_one :
    zmodFourSharpFiltration 1 = Ideal.span {(2 : ZMod 4)} := (rfl)

@[simp] lemma zmodFourSharpFiltration_add_two (n : ℕ) :
    zmodFourSharpFiltration (n + 2) = ⊥ := (rfl)

/-- `Ideal.zmodFourSharpFiltration` is a multiplicative ideal filtration. -/
instance instIsMulFiltrationZModFourSharp : IsMulFiltration zmodFourSharpFiltration where
  zero_eq_top := rfl
  antitone := antitone_nat_of_succ_le fun n ↦ by
    cases n with | zero => exact le_top | succ n => cases n <;> exact bot_le
  mul_le k l := by
    cases k with
    | zero => cases l <;> simp
    | succ k => cases k with
      | zero => cases l with
        | zero => simp
        | succ l => cases l <;> simp [← pow_two, span_two_zmod_four_sq]
      | succ k => simp

/-- Membership `(2 : ZMod 4) ∈ zmodFourSharpFiltration 1`. -/
lemma two_mem_zmodFourSharpFiltration_one : (2 : ZMod 4) ∈ zmodFourSharpFiltration 1 :=
  zmodFourSharpFiltration_one ▸ Ideal.subset_span (Set.mem_singleton _)

/-- Valabrega–Valla sharpness witness over `ZMod 4`: `F (n + 1) ⊓ (2) = (2) * F n` holds for all
`n`, yet `mk F 1 2` is not left-regular (`¬ IsSMulRegular (ZMod 4) 2`). -/
theorem not_isLeftRegular_mk_one_zmod_four_witness :
    (∀ n : ℕ, zmodFourSharpFiltration (n + 1) ⊓ Ideal.span {(2 : ZMod 4)} =
        Ideal.span {(2 : ZMod 4)} * zmodFourSharpFiltration n) ∧
      ¬ IsLeftRegular (IsMulFiltration.AssociatedGraded.mk zmodFourSharpFiltration 1 (2 : ZMod 4)
        two_mem_zmodFourSharpFiltration_one) := by
  refine ⟨fun n ↦ ?_, fun hreg ↦ ?_⟩
  · cases n with
    | zero => simp [Ideal.mul_top]
    | succ n => cases n <;> simp [← pow_two, span_two_zmod_four_sq]
  · have h := (IsMulFiltration.isLeftRegular_mk_one_iff zmodFourSharpFiltration
      two_mem_zmodFourSharpFiltration_one).mp hreg 1 2 two_mem_zmodFourSharpFiltration_one
      (by simp [show (2 : ZMod 4) * 2 = 0 by decide])
    exact absurd (by simpa using h : (2 : ZMod 4) = 0) (by decide)

/-- Negative witness over `ZMod 8`: `⊥` and `(2)` fail `Ideal.IsGoodIdealWith`. -/
theorem not_isGoodIdealWith_bot_span_two_zmod_eight :
    ¬ (⊥ : Ideal (ZMod (2 ^ 3))).IsGoodIdealWith (Ideal.span {(2 : ZMod (2 ^ 3))}) := fun h ↦ by
  have h4 : (4 : ZMod (2 ^ 3)) ∈ (Ideal.span {(2 : ZMod (2 ^ 3))}) ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨1, by decide⟩
  rw [h.sq_eq_mul, bot_mul, Ideal.mem_bot] at h4; exact absurd h4 (by decide)

/-- Negative witness over `ZMod 8`: the maximal ideal `(2)` is not a good ideal. -/
theorem not_isGoodIdeal_span_two_zmod_eight :
    ¬ (Ideal.span {(2 : ZMod (2 ^ 3))}).IsGoodIdeal := fun ⟨Q, hQ, hgood⟩ ↦ by
  rw [← maximalIdeal_zmod_two_pow_eq (k := 3),
    isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing] at hQ
  subst hQ; exact not_isGoodIdealWith_bot_span_two_zmod_eight hgood

/-- Over `ZMod 8`, `minPosReductionNumber (Ideal.span {2}) = 2`. -/
theorem minPosReductionNumber_span_two_zmod_eight :
    (Ideal.span {(2 : ZMod (2 ^ 3))}).minPosReductionNumber = 2 := by
  have hmin : ∀ Q : Ideal (ZMod (2 ^ 3)),
      Q.IsMinimalReduction (Ideal.span {(2 : ZMod (2 ^ 3))}) ↔ Q = ⊥ := fun Q ↦ by
    rw [← maximalIdeal_zmod_two_pow_eq (k := 3)]
    exact isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing Q
  have hset : {Ideal.posReductionNumber Q (Ideal.span {(2 : ZMod (2 ^ 3))}) |
      (Q : Ideal (ZMod (2 ^ 3))) (_ : Q.IsMinimalReduction (Ideal.span {(2 : ZMod (2 ^ 3))}))} =
      {Ideal.posReductionNumber (⊥ : Ideal (ZMod (2 ^ 3))) (Ideal.span {(2 : ZMod (2 ^ 3))})} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hmin]
    exact ⟨fun ⟨Q, hQ, hn⟩ ↦ by rw [← hn, hQ], fun hn ↦ ⟨⊥, rfl, hn.symm⟩⟩
  rw [minPosReductionNumber_def, hset, csInf_singleton, posReductionNumber_def]
  have h2ne : (Ideal.span {(2 : ZMod (2 ^ 3))}) ^ 2 ≠ ⊥ := fun hbot ↦ by
    have h4 : (4 : ZMod (2 ^ 3)) ∈ (Ideal.span {(2 : ZMod (2 ^ 3))}) ^ 2 := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨1, by decide⟩
    rw [hbot, Ideal.mem_bot] at h4; exact absurd h4 (by decide)
  have h3eq : (Ideal.span {(2 : ZMod (2 ^ 3))}) ^ 3 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; decide
  refine le_antisymm (Nat.sInf_le ⟨by decide, by rw [h3eq, bot_mul]⟩)
    (le_csInf ⟨2, by decide, by rw [h3eq, bot_mul]⟩ fun r ⟨hr1, hr⟩ ↦ ?_)
  by_contra! hlt; obtain rfl : r = 1 := by omega
  rw [bot_mul] at hr; exact h2ne hr

/-- Over `ZMod 8`, `(2)` is not a normal ideal (`2 ∈ (I ^ 2).integralClosureIdeal \ I ^ 2`). -/
theorem not_isNormalIdeal_span_two_zmod_eight :
    ¬ (Ideal.span {(2 : ZMod (2 ^ 3))}).IsNormalIdeal := fun hN ↦ by
  have hmem : (2 : ZMod (2 ^ 3)) ∈ ((Ideal.span {(2 : ZMod (2 ^ 3))}) ^ 2).integralClosureIdeal :=
    pow_mem_pow_imp_mem_integralClosureIdeal (n := 3) (by decide)
      (by rw [show (2 : ZMod (2 ^ 3)) ^ 3 = 0 by decide]; exact zero_mem _)
  rw [(hN.pow_isIntegrallyClosedIdeal 2 (by decide)).integralClosureIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hr' : (2 : ZMod (2 ^ 3)) = 4 * r := by
    simpa [show (2 : ZMod (2 ^ 3)) ^ 2 = 4 by decide] using hr
  fin_cases r <;> exact absurd hr' (by decide)

/-- Over `ℤ`, the degree-`1` initial form of `2` in `(2).NormalTangentCone` is left-regular. -/
theorem isLeftRegular_mk_one_normalFiltration_span_two_int :
    IsLeftRegular (IsMulFiltration.AssociatedGraded.mk (Ideal.span {(2 : ℤ)}).normalFiltration
      1 2 (pow_le_normalFiltration _ 1
        (by rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton _)))) := by
  rw [IsMulFiltration.isLeftRegular_mk_one_iff]; intro n y hy hxy
  rw [normalFiltration_eq_pow_of_isNormalIdeal isNormalIdeal_span_two_int,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy hxy ⊢
  obtain ⟨b, hb⟩ := hxy
  exact ⟨b, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by linear_combination hb)⟩

/-- Over `ℤ`, `(2).normalFiltration (n + 1) ⊓ (2) = (2) * (2).normalFiltration n`. -/
theorem normalFiltration_inf_span_two_int (n : ℕ) :
    (Ideal.span {(2 : ℤ)}).normalFiltration (n + 1) ⊓ Ideal.span {(2 : ℤ)} =
      Ideal.span {(2 : ℤ)} * (Ideal.span {(2 : ℤ)}).normalFiltration n :=
  IsMulFiltration.inf_span_singleton_eq_mul_of_isLeftRegular_mk_one
    (Ideal.span {(2 : ℤ)}).normalFiltration _ isLeftRegular_mk_one_normalFiltration_span_two_int n

/-- Over `ℤ`, `(Ideal.span {2}).normalReductionNumber (Ideal.span {2}) = 1`. -/
theorem normalReductionNumber_span_two_int :
    (Ideal.span {(2 : ℤ)}).normalReductionNumber (Ideal.span {(2 : ℤ)}) = 1 := by
  rw [normalReductionNumber_eq_one_iff]; intro n _
  rw [normalFiltration_eq_pow_of_isNormalIdeal isNormalIdeal_span_two_int,
    normalFiltration_eq_pow_of_isNormalIdeal isNormalIdeal_span_two_int, pow_succ']

private lemma eq_span_two_of_isReductionOn_span_two_int {K : Ideal ℤ}
    (hK : K.IsReductionOn (Ideal.span {(2 : ℤ)}) ℤ) : K = Ideal.span {(2 : ℤ)} := by
  refine le_antisymm hK.le ?_
  obtain ⟨_, n, hn⟩ := (isReductionOn_ring_iff K (Ideal.span {(2 : ℤ)})).mp hK
  obtain ⟨g, rfl⟩ := IsPrincipalIdealRing.principal K
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hK.le (Ideal.subset_span (Set.mem_singleton g)))
  have hmem : (2 : ℤ) ^ (n + 1) ∈ Ideal.span {g} * (Ideal.span {(2 : ℤ)}) ^ n := by
    rw [hn, Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [hd, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h1 : (1 : ℤ) = d * q := mul_left_cancel₀ (pow_ne_zero (n + 1) (by decide : (2 : ℤ) ≠ 0))
    (by calc (2 : ℤ) ^ (n + 1) * 1 = (2 * d * 2 ^ n) * q := by simpa only [mul_one] using hq
      _ = (2 : ℤ) ^ (n + 1) * (d * q) := by ring)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨q, by rw [hd, mul_assoc, ← h1, mul_one]⟩

/-- Over `ℤ`, `(2)` has `minPosReductionNumber = 1`. -/
theorem minPosReductionNumber_span_two_int :
    (Ideal.span {(2 : ℤ)}).minPosReductionNumber = 1 := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hmin : I.IsMinimalReduction I := (isMinimalReduction_iff I I).mpr
    ⟨isReductionOn_self I ℤ, fun _ hK _ ↦ eq_span_two_of_isReductionOn_span_two_int hK⟩
  exact (minPosReductionNumber_eq_one_iff I).mpr ⟨I, hmin, pow_two I⟩

/-- Negative witness over `ℤ`: `(2)` is not a Goto–Iai–Watanabe good ideal. -/
theorem not_isGoodIdeal_span_two_int : ¬ (Ideal.span {(2 : ℤ)}).IsGoodIdeal := by
  rintro ⟨Q, hQ, hgood⟩
  rw [eq_span_two_of_isReductionOn_span_two_int hQ.isReductionOn, isGoodIdealWith_iff] at hgood
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
    hgood.2 ▸ Submodule.mem_colon.mpr fun y hy ↦ by simpa using hy
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1; omega

/-- Negative fallback witness over `ℤ`: `posReductionNumber ⊥ (Ideal.span {2}) = 0`. -/
theorem not_hasPosReduction_bot_span_two_int :
    ¬ (⊥ : Ideal ℤ).HasPosReduction (Ideal.span {(2 : ℤ)}) ∧
      (⊥ : Ideal ℤ).posReductionNumber (Ideal.span {(2 : ℤ)}) = 0 := by
  have hnot : ¬ (⊥ : Ideal ℤ).HasPosReduction (Ideal.span {(2 : ℤ)}) := by
    rintro ⟨r, _, hr⟩; rw [bot_mul, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot] at hr
    exact absurd hr (pow_ne_zero _ (by decide))
  exact ⟨hnot, posReductionNumber_eq_zero_of_not_hasPosReduction hnot⟩

end Ideal

end Witnesses
