/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.GroupTheory.Nilpotent.TwistedConjugacy

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Abels' Rational Matrix Index Formula for Generalized Twisted Conjugacy on Free Abelian Groups

For a finite-index subgroup `L ≤ (Fin k → ℤ)` (`[L.FiniteIndex]`) and an additive group
homomorphism `ψ : L →+ (Fin k → ℤ)`, there exists a unique rational matrix
`M : Matrix (Fin k) (Fin k) ℚ` representing `ψ` over `ℚ`, and the generalized Reidemeister number
satisfies Abels' index-determinant formula
`(AddGroup.reidemeisterNumber ψ).toENNReal =
  (L.index : ℝ≥0∞) * Group.ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ)))`,
together with a four-way equivalence characterizing `det (1 - M) = 0` via nontrivial fixed points
in `L` and infinitude of the fixed-point locus, transported to any finite-rank free abelian group
`[AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]`. All results are proved unconditionally
under standard Lean axioms.

## Main results

* `Group.existsUnique_matrix_of_finIntHom`: existence and uniqueness of the rational matrix `M`
  representing `ψ : L →+ (Fin k → ℤ)`.
* `Group.tfae_det_one_sub_eq_zero_finIntHom`,
  `Group.det_one_sub_eq_zero_iff_exists_fixedPoint`,
  `Group.det_one_sub_eq_zero_iff_infinite_eqLocus`: singularity equivalences for `det (1 - M) = 0`.
* `Group.reidemeisterNumber_finIntHom_eq`, `Group.reidemeisterNumber_finIntHom_eq_top_iff`: Abels'
  determinant formula and infinitude criterion on `Fin k → ℤ`.
* `Group.reidemeisterNumber_addSubgroupHom_eq`,
  `Group.exists_addEquiv_fin_int_and_matrix_of_addSubgroupHom`: coordinate-free Abels formula on
  finite-rank free abelian groups.
* `Group.reidemeisterNumber_fin2_diagonal_witness`: concrete rank-`2` non-integer rational matrix
  evaluation verifying Abels' formula.

## References

* D. Gonçalves and P. Wong, *Twisted conjugacy classes in nilpotent groups*, J. Reine Angew. Math.
  633 (2009), 11–27, `doi:10.1515/crelle.2009.058`.
* A. Fel'shtyn and J. B. Lee, *The Nielsen and Reidemeister numbers of maps on infra-solvmanifolds
  of type (R)*, Topology Appl. (2014), `doi:10.1016/j.topol.2014.12.003`.
* D. Segal, *Polycyclic Groups*, Cambridge University Press (1983),
  `doi:10.1017/cbo9780511565953`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer (1982),
  `doi:10.1007/978-1-4684-0128-8`.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).

## Tags

Abels formula, Reidemeister number, twisted conjugacy, free abelian group, integer matrix
-/

public section

open ENNReal Module
open scoped Matrix

namespace Group

section AbelianAbelsFormula

private lemma exists_basis_fin_of_finiteIndex {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    [L.FiniteIndex] : Nonempty (Basis (Fin k) ℤ L.toIntSubmodule) := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin k)) L.toIntSubmodule
  have : Module.Free ℤ L.toIntSubmodule := Module.Free.of_basis b
  have : Module.Finite ℤ L.toIntSubmodule := Module.Finite.of_basis b
  have hr_eq : Module.finrank ℤ L.toIntSubmodule = r := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hr_le : r ≤ k := by
    simpa [hr_eq, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective (R := ℤ)
      (Submodule.subtype_injective L.toIntSubmodule)
  have hk_le : k ≤ r := by
    let m : ℤ := L.index
    have hm_ne : m ≠ 0 := Int.natCast_ne_zero.mpr L.index_ne_zero
    let f : (Fin k → ℤ) →ₗ[ℤ] L.toIntSubmodule :=
      { toFun := fun v ↦ ⟨m • v, by
          change (L.index : ℤ) • v ∈ L
          rw [natCast_zsmul]
          exact AddSubgroup.nsmul_index_mem L v⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add m x y)
        map_smul' := fun c x ↦ Subtype.ext (smul_comm m c x) }
    have hle := LinearMap.finrank_le_finrank_of_injective (R := ℤ) (f := f)
      fun x y hxy ↦ smul_right_injective (Fin k → ℤ) hm_ne (congrArg Subtype.val hxy)
    simpa [hr_eq, Module.finrank_fin_fun] using hle
  exact ⟨b.reindex (finCongr (le_antisymm hr_le hk_le))⟩

private noncomputable def basisElem {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (j : Fin k) : L :=
  ⟨(bL j : Fin k → ℤ), (bL j).property⟩

private noncomputable def basisSymmElem {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (z : Fin k → ℤ) : L :=
  ⟨(bL.equivFun.symm z : Fin k → ℤ), (bL.equivFun.symm z).property⟩

private lemma basisSymmElem_equivFun {k : ℕ} {L : AddSubgroup (Fin k → ℤ)}
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (x : L) :
    basisSymmElem L bL (bL.equivFun ⟨x.val, x.property⟩) = x :=
  Subtype.ext (congrArg Subtype.val (bL.equivFun.symm_apply_apply ⟨x.val, x.property⟩))

private lemma basisSymmElem_eq_zero_iff {k : ℕ} {L : AddSubgroup (Fin k → ℤ)}
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (z : Fin k → ℤ) :
    basisSymmElem L bL z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · have hsub : bL.equivFun.symm z = 0 := Subtype.ext (congrArg Subtype.val h)
    rw [← bL.equivFun.apply_symm_apply z, hsub, map_zero]
  · subst hz
    exact Subtype.ext (congrArg Subtype.val (map_zero bL.equivFun.symm))

private noncomputable def basisMatrixB {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ (bL j : Fin k → ℤ) i

private noncomputable def basisMatrixA {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (ψ : L →+ (Fin k → ℤ)) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ ψ (basisElem L bL j) i

private lemma det_map_intCast {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    (A.map (algebraMap ℤ ℚ)).det = (A.det : ℚ) :=
  (RingHom.map_det (algebraMap ℤ ℚ) A).symm

private lemma det_one_sub_map_real {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    (1 - M.map (algebraMap ℚ ℝ)).det = ((1 - M).det : ℝ) := by
  have h1 : 1 - M.map (algebraMap ℚ ℝ) = (algebraMap ℚ ℝ).mapMatrix (1 - M) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1]
  exact (RingHom.map_det _ _).symm

private lemma basis_finInt_facts {k : ℕ} (L : AddSubgroup (Fin k → ℤ)) [L.FiniteIndex]
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (ψ : L →+ (Fin k → ℤ)) :
    let B := basisMatrixB L bL
    let A := basisMatrixA L bL ψ
    (∀ z : Fin k → ℤ, B *ᵥ z = (basisSymmElem L bL z : Fin k → ℤ)) ∧
      (∀ z : Fin k → ℤ, ψ (basisSymmElem L bL z) = A *ᵥ z) ∧
      L.index = B.det.natAbs ∧ B.det ≠ 0 := by
  intro B A
  have hBz : ∀ z : Fin k → ℤ, B *ᵥ z = (basisSymmElem L bL z : Fin k → ℤ) := fun z ↦ by
    ext i
    have hsum : (bL.equivFun.symm z : L.toIntSubmodule) = ∑ j, z j • bL j :=
      bL.equivFun_symm_apply z
    change ∑ j, B i j * z j = (bL.equivFun.symm z : L.toIntSubmodule).val i
    rw [hsum]
    simp [B, basisMatrixB, mul_comm]
  have hAz : ∀ z : Fin k → ℤ, ψ (basisSymmElem L bL z) = A *ᵥ z := fun z ↦ by
    have hsum : (bL.equivFun.symm z : L.toIntSubmodule) = ∑ j, z j • bL j :=
      bL.equivFun_symm_apply z
    have hL : basisSymmElem L bL z = ∑ j, z j • basisElem L bL j :=
      Subtype.ext (by simp [basisSymmElem, basisElem, hsum])
    rw [hL, map_sum]
    ext i
    simp [A, basisMatrixA, Matrix.mulVec, dotProduct, mul_comm]
  have hidx : L.index = B.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin k)) L bL, Basis.det_apply]
    rfl
  exact ⟨hBz, hAz, hidx, fun h0 ↦ L.index_ne_zero (by rw [hidx, h0]; rfl)⟩

private lemma basis_matrix_rel {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (ψ : L →+ (Fin k → ℤ))
    (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    (basisMatrixA L bL ψ).map (algebraMap ℤ ℚ) = M * (basisMatrixB L bL).map (algebraMap ℤ ℚ) ∧
      ((basisMatrixB L bL - basisMatrixA L bL ψ).det : ℚ) =
        (1 - M).det * ((basisMatrixB L bL).det : ℚ) := by
  let B := basisMatrixB L bL
  let A := basisMatrixA L bL ψ
  let Bq := B.map (algebraMap ℤ ℚ)
  let Aq := A.map (algebraMap ℤ ℚ)
  have hAq : Aq = M * Bq := by
    ext i j
    have h1 := congrFun (hM (basisElem L bL j)) i
    have hcol : (fun l ↦ ((basisElem L bL j : Fin k → ℤ) l : ℚ)) = Bq *ᵥ Pi.single j 1 := by
      ext l
      simp [Bq, B, basisMatrixB, basisElem, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, Matrix.mulVec_mulVec] at h1
    have h2 : ((M * Bq) *ᵥ Pi.single j (1 : ℚ)) i = (M * Bq) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    simpa [Aq, A, basisMatrixA] using h1
  refine ⟨hAq, ?_⟩
  have hBA_q : (B - A).map (algebraMap ℤ ℚ) = (1 - M) * Bq := by
    ext i j
    have hAq_ij : Aq i j = (M * Bq) i j := congrFun (congrFun hAq i) j
    change ((B i j - A i j : ℤ) : ℚ) = ((1 - M) * Bq) i j
    rw [Int.cast_sub, sub_mul, one_mul]
    exact congrArg (Bq i j - ·) hAq_ij
  rw [← det_map_intCast (B - A), hBA_q, Matrix.det_mul, det_map_intCast B]

private lemma range_sub_eq_range_mulVec {k : ℕ} (L : AddSubgroup (Fin k → ℤ)) [L.FiniteIndex]
    (bL : Basis (Fin k) ℤ L.toIntSubmodule) (ψ : L →+ (Fin k → ℤ)) :
    let B := basisMatrixB L bL
    let A := basisMatrixA L bL ψ
    (L.subtype - ψ).range =
      AddMonoidHom.range (AddMonoidHom.mk' (fun z : Fin k → ℤ ↦ (B - A) *ᵥ z)
        fun z₁ z₂ ↦ Matrix.mulVec_add (B - A) z₁ z₂) := by
  intro B A
  obtain ⟨hBz, hAz, _, _⟩ := basis_finInt_facts L bL ψ
  have hΔ : ∀ z : Fin k → ℤ, (L.subtype - ψ) (basisSymmElem L bL z) = (B - A) *ᵥ z := fun z ↦ by
    change (basisSymmElem L bL z : Fin k → ℤ) - ψ (basisSymmElem L bL z) = (B - A) *ᵥ z
    rw [Matrix.sub_mulVec, hBz z, hAz z]
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨bL.equivFun ⟨x.val, x.property⟩, ?_⟩,
    fun ⟨z, hz⟩ ↦ ⟨basisSymmElem L bL z, hz ▸ hΔ z⟩⟩
  change (B - A) *ᵥ bL.equivFun ⟨x.val, x.property⟩ = y
  rw [← hΔ, basisSymmElem_equivFun bL x, hx]

/-- Existence and uniqueness of the rational matrix `M : Matrix (Fin k) (Fin k) ℚ` representing
a homomorphism `ψ : L →+ (Fin k → ℤ)` from a finite-index subgroup `L ≤ (Fin k → ℤ)`. -/
theorem existsUnique_matrix_of_finIntHom {k : ℕ} (L : AddSubgroup (Fin k → ℤ)) [L.FiniteIndex]
    (ψ : L →+ (Fin k → ℤ)) :
    ∃! M : Matrix (Fin k) (Fin k) ℚ,
      ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ)) := by
  obtain ⟨bL⟩ := exists_basis_fin_of_finiteIndex L
  let B := basisMatrixB L bL
  let A := basisMatrixA L bL ψ
  obtain ⟨hBz, hAz, _, hBdet⟩ := basis_finInt_facts L bL ψ
  let Bq := B.map (algebraMap ℤ ℚ)
  let Aq := A.map (algebraMap ℤ ℚ)
  have hBq_det : IsUnit Bq.det := by
    rw [det_map_intCast B]
    exact isUnit_iff_ne_zero.mpr ((Int.cast_ne_zero (α := ℚ)).mpr hBdet)
  let M := Aq * Bq⁻¹
  have hM_mul : M * Bq = Aq := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBq_det, Matrix.mul_one]
  refine ⟨M, fun x ↦ ?_, fun M' hM' ↦ ?_⟩
  · let z := bL.equivFun ⟨x.val, x.property⟩
    have hx_sub := basisSymmElem_equivFun bL x
    have hx_eq : x.val = B *ᵥ z := by rw [hBz z, hx_sub]
    have hψ_eq : ψ x = A *ᵥ z := by rw [← hAz z, hx_sub]
    have hxq : (fun i ↦ ((x : Fin k → ℤ) i : ℚ)) = Bq *ᵥ (fun i ↦ (z i : ℚ)) := by
      ext i
      simpa [Bq, Matrix.mulVec, dotProduct] using congrArg (fun u : Fin k → ℤ ↦ (u i : ℚ)) hx_eq
    have hψq : (fun i ↦ (ψ x i : ℚ)) = Aq *ᵥ (fun i ↦ (z i : ℚ)) := by
      ext i
      simpa [Aq, Matrix.mulVec, dotProduct] using congrArg (fun u : Fin k → ℤ ↦ (u i : ℚ)) hψ_eq
    rw [hψq, hxq, Matrix.mulVec_mulVec, hM_mul]
  · have hM'B : M' * Bq = Aq := (basis_matrix_rel L bL ψ M' hM').1.symm
    calc M' = M' * (Bq * Bq⁻¹) := by rw [Matrix.mul_nonsing_inv _ hBq_det, Matrix.mul_one]
      _ = (M' * Bq) * Bq⁻¹ := by rw [Matrix.mul_assoc]
      _ = M := by rw [hM'B]

/-- Characterization of singularity of `1 - M` (`det (1 - M) = 0`) for `ψ : L →+ (Fin k → ℤ)`
in terms of nontrivial fixed points and infinitude of the fixed-point locus. -/
theorem tfae_det_one_sub_eq_zero_finIntHom {k : ℕ} (L : AddSubgroup (Fin k → ℤ)) [L.FiniteIndex]
    (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    List.TFAE
      [(1 - M).det = 0,
       ∃ x : L, x ≠ 0 ∧ ψ x = x,
       Infinite (AddMonoidHom.eqLocus L.subtype ψ),
       Infinite {x : L // ψ x = x}] := by
  obtain ⟨bL⟩ := exists_basis_fin_of_finiteIndex L
  let B := basisMatrixB L bL
  let A := basisMatrixA L bL ψ
  obtain ⟨hBz, hAz, _, hBdet⟩ := basis_finInt_facts L bL ψ
  have hdet_eq := (basis_matrix_rel L bL ψ M hM).2
  have hdet_iff : (1 - M).det = 0 ↔ (B - A).det = 0 := by
    have hq : ((B - A).det : ℚ) = 0 ↔ (B - A).det = 0 := Int.cast_eq_zero
    rw [← hq, hdet_eq, mul_eq_zero]
    exact (or_iff_left ((Int.cast_ne_zero (α := ℚ)).mpr hBdet)).symm
  have hΔ_apply : ∀ z : Fin k → ℤ,
      (basisSymmElem L bL z : Fin k → ℤ) - ψ (basisSymmElem L bL z) = (B - A) *ᵥ z := by
    intro z
    rw [Matrix.sub_mulVec, hBz z, hAz z]
  -- Step 1: Equate `det (1 - M) = 0` with existence of a nonzero fixed point in `L`.
  tfae_have 1 ↔ 2 := by
    rw [hdet_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨z, hz0, hBAz⟩
      refine ⟨basisSymmElem L bL z, mt (basisSymmElem_eq_zero_iff bL z).mp hz0, ?_⟩
      have hdiff := hΔ_apply z
      rw [hBAz] at hdiff
      exact (sub_eq_zero.mp hdiff).symm
    · rintro ⟨x, hx0, hψx⟩
      let z := bL.equivFun ⟨x.val, x.property⟩
      have hzx := basisSymmElem_equivFun bL x
      refine ⟨z, fun hz0 ↦ hx0 (hzx.symm.trans ((basisSymmElem_eq_zero_iff bL z).mpr hz0)), ?_⟩
      have hdiff := hΔ_apply z
      have hzx' : (basisSymmElem L bL z : Fin k → ℤ) = x.val := congrArg Subtype.val hzx
      rw [hzx', hzx, hψx, sub_self] at hdiff
      exact hdiff.symm
  -- Step 2: A nonzero fixed point generates an infinite `ℤ`-subgroup of fixed points.
  tfae_have 2 → 4 := fun ⟨x, hx0, hψx⟩ ↦
    Infinite.of_injective (fun n : ℤ ↦ ⟨n • x, by simp [hψx]⟩) fun n₁ n₂ hn ↦
      smul_left_injective ℤ (fun h ↦ hx0 (Subtype.ext h))
        (congrArg (fun p : {x : L // ψ x = x} ↦ p.val.val) hn)
  -- Step 3: Identify the fixed-point subtype with `eqLocus L.subtype ψ` and close the cycle.
  tfae_have 4 ↔ 3 :=
    Equiv.infinite_iff
      { toFun := fun x ↦ ⟨x.val, x.property.symm⟩
        invFun := fun x ↦ ⟨x.val, x.property.symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  tfae_have 4 → 2 := fun _ ↦ by
    obtain ⟨x, hx⟩ := exists_ne (⟨0, map_zero ψ⟩ : {x : L // ψ x = x})
    exact ⟨x.val, fun h ↦ hx (Subtype.ext h), x.property⟩
  tfae_finish

/-- Singularity `det (1 - M) = 0` iff `ψ` has a nonzero fixed point in `L`. -/
theorem det_one_sub_eq_zero_iff_exists_fixedPoint {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    [L.FiniteIndex] (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    (1 - M).det = 0 ↔ ∃ x : L, x ≠ 0 ∧ ψ x = x :=
  (tfae_det_one_sub_eq_zero_finIntHom L ψ M hM).out 1 2

/-- Singularity `det (1 - M) = 0` iff `AddMonoidHom.eqLocus L.subtype ψ` is infinite. -/
theorem det_one_sub_eq_zero_iff_infinite_eqLocus {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    [L.FiniteIndex] (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    (1 - M).det = 0 ↔ Infinite (AddMonoidHom.eqLocus L.subtype ψ) :=
  (tfae_det_one_sub_eq_zero_finIntHom L ψ M hM).out 1 3

/-- **Abels' index formula on `Fin k → ℤ`**: for a finite-index subgroup `L ≤ (Fin k → ℤ)` and
homomorphism `ψ : L →+ (Fin k → ℤ)` represented by `M : Matrix (Fin k) (Fin k) ℚ`, the
generalized Reidemeister number satisfies
`(AddGroup.reidemeisterNumber ψ).toENNReal =
  (L.index : ℝ≥0∞) * ennrealAbsInf (1 - M.map (algebraMap ℚ ℝ)).det`. -/
theorem reidemeisterNumber_finIntHom_eq {k : ℕ} (L : AddSubgroup (Fin k → ℤ)) [L.FiniteIndex]
    (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    (AddGroup.reidemeisterNumber ψ).toENNReal =
      (L.index : ℝ≥0∞) * ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ))) := by
  -- Step 1: Express `reidemeisterNumber ψ` as quotient index of `(B - A) *ᵥ ·` in `Fin k → ℤ`.
  rw [AddGroup.reidemeisterNumber_eq_card_quotient_range]
  obtain ⟨bL⟩ := exists_basis_fin_of_finiteIndex L
  let B := basisMatrixB L bL
  let A := basisMatrixA L bL ψ
  obtain ⟨_, _, hBdet_abs, hBdet⟩ := basis_finInt_facts L bL ψ
  have hdet_eq := (basis_matrix_rel L bL ψ M hM).2
  have hdet_real := det_one_sub_map_real M
  have hrange_eq := range_sub_eq_range_mulVec L bL ψ
  by_cases h0 : (1 - M).det = 0
  · -- Step 2: Singular case `(1 - M).det = 0`; project onto a nonzero `ℤ`-linear form.
    have hBA0 : (B - A).det = 0 := Int.cast_eq_zero.mp (by rw [hdet_eq, h0, zero_mul])
    obtain ⟨u, hu0, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (show (B - A)ᵀ.det = 0 by rw [Matrix.det_transpose, hBA0])
    let l : (Fin k → ℤ) →+ ℤ :=
      { toFun := fun y ↦ dotProduct u y
        map_zero' := dotProduct_zero u
        map_add' := dotProduct_add u }
    have hker_sub : (L.subtype - ψ).range ≤ l.ker := by
      rw [hrange_eq]
      rintro _ ⟨z, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change dotProduct u ((B - A) *ᵥ z) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_ker, zero_dotProduct]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hl_ne : l.range ≠ ⊥ := fun hbot ↦ hi₀ <| by
      have hm : u i₀ ∈ l.range := ⟨Pi.single i₀ 1, by simp [l]⟩
      rwa [hbot, AddSubgroup.mem_bot] at hm
    let lq : ((Fin k → ℤ) ⧸ (L.subtype - ψ).range) →+ l.range :=
      AddMonoidHom.codRestrict (QuotientAddGroup.lift (L.subtype - ψ).range l hker_sub) l.range
        fun q ↦ QuotientAddGroup.induction_on q fun x ↦ ⟨x, rfl⟩
    have hlq_surj : Function.Surjective lq := fun ⟨_, x, rfl⟩ ↦ ⟨QuotientAddGroup.mk' _ x, rfl⟩
    have : Infinite l.range := by
      obtain ⟨y, hy0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hl_ne
      exact Infinite.of_injective (fun n : ℤ ↦ n • y) fun n₁ n₂ hn ↦
        smul_left_injective ℤ (Subtype.coe_ne_coe.mpr hy0) (congrArg Subtype.val hn)
    have : Infinite ((Fin k → ℤ) ⧸ (L.subtype - ψ).range) := Infinite.of_surjective lq hlq_surj
    rw [ENat.card_eq_top_of_infinite, ENat.toENNReal_top, hdet_real, h0, Rat.cast_zero,
      ennrealAbsInf_zero]
    exact (WithTop.mul_top (Nat.cast_ne_zero.mpr L.index_ne_zero)).symm
  · -- Step 3: Nonsingular case `(1 - M).det ≠ 0`; transport `(Pi.basisFun ℤ)` via `B - A`.
    have hBA_ne : (B - A).det ≠ 0 := fun hBA0 ↦ h0 <|
      (mul_eq_zero.mp (by rw [← hdet_eq, hBA0, Int.cast_zero])).resolve_right
        ((Int.cast_ne_zero (α := ℚ)).mpr hBdet)
    let f : (Fin k → ℤ) →+ (L.subtype - ψ).range :=
      AddMonoidHom.codRestrict (AddMonoidHom.mk' (fun z : Fin k → ℤ ↦ (B - A) *ᵥ z)
        fun z₁ z₂ ↦ Matrix.mulVec_add (B - A) z₁ z₂)
        (L.subtype - ψ).range fun z ↦ by rw [hrange_eq]; exact ⟨z, rfl⟩
    have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun z hz ↦ by
      by_contra hz0
      exact hBA_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz0, congrArg Subtype.val hz⟩)
    have hf_surj : Function.Surjective f := fun ⟨_, hy⟩ ↦ by
      rw [hrange_eq] at hy
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, rfl⟩
    let eΔ : (Fin k → ℤ) ≃+ (L.subtype - ψ).range := AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
    let bΔ : Basis (Fin k) ℤ (L.subtype - ψ).range.toIntSubmodule :=
      (Pi.basisFun ℤ (Fin k)).map (AddEquiv.toIntLinearEquiv eΔ)
    have hidx : (L.subtype - ψ).range.index = (B - A).det.natAbs := by
      rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin k)) (L.subtype - ψ).range bΔ,
        Basis.det_apply]
      have hm : (Pi.basisFun ℤ (Fin k)).toMatrix
          (fun j ↦ ((bΔ j : (L.subtype - ψ).range.toIntSubmodule) : Fin k → ℤ)) = B - A := by
        ext i j
        rw [Basis.toMatrix_apply, Pi.basisFun_repr]
        have hbj : ((bΔ j : (L.subtype - ψ).range.toIntSubmodule) : Fin k → ℤ) =
            (B - A) *ᵥ Pi.single j 1 := by
          rw [Basis.map_apply, Pi.basisFun_apply]
          rfl
        rw [hbj]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      exact congrArg Int.natAbs (congrArg Matrix.det hm)
    have : (L.subtype - ψ).range.FiniteIndex := ⟨by rw [hidx, Int.natAbs_ne_zero]; exact hBA_ne⟩
    have : Fintype ((Fin k → ℤ) ⧸ (L.subtype - ψ).range) :=
      Fintype.ofFinite ((Fin k → ℤ) ⧸ (L.subtype - ψ).range)
    have hcard_eq : ENat.card ((Fin k → ℤ) ⧸ (L.subtype - ψ).range) =
        ((B - A).det.natAbs : ℕ∞) := by
      rw [← hidx, AddSubgroup.index_eq_card, Nat.card_eq_fintype_card,
        ENat.card_eq_coe_fintype_card]
    rw [hcard_eq, ENat.toENNReal_coe, hBdet_abs, hdet_real,
      ennrealAbsInf_of_ne_zero (by simpa using h0)]
    have hreal_prod : ((B - A).det : ℝ) = ((1 - M).det : ℝ) * (B.det : ℝ) := by
      simpa using congrArg (algebraMap ℚ ℝ) hdet_eq
    rw [← ENNReal.ofReal_natCast ((B - A).det.natAbs), ← ENNReal.ofReal_natCast (B.det.natAbs),
      Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, hreal_prod, abs_mul,
      mul_comm |((1 - M).det : ℝ)|, ENNReal.ofReal_mul (abs_nonneg _)]

/-- Infinite Reidemeister number criterion on `Fin k → ℤ`. -/
theorem reidemeisterNumber_finIntHom_eq_top_iff {k : ℕ} (L : AddSubgroup (Fin k → ℤ))
    [L.FiniteIndex] (ψ : L →+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ))) :
    AddGroup.reidemeisterNumber ψ = ⊤ ↔ (1 - M).det = 0 := by
  have h := reidemeisterNumber_finIntHom_eq L ψ M hM
  rw [← ENat.toENNReal_eq_top, h, det_one_sub_map_real]
  by_cases h0 : (1 - M).det = 0
  · rw [h0, Rat.cast_zero, ennrealAbsInf_zero]
    exact ⟨fun _ ↦ rfl,
      fun _ ↦ WithTop.mul_top ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr L.index_ne_zero)⟩
  · rw [ennrealAbsInf_of_ne_zero (by simpa using h0)]
    refine ⟨fun htop ↦ ?_, fun h' ↦ absurd h' h0⟩
    exact absurd htop
      (WithTop.mul_lt_top (ENNReal.natCast_lt_top L.index) ENNReal.ofReal_lt_top).ne

/-- **Abels' index formula on an abstract finite-rank free abelian group `A`**. -/
theorem reidemeisterNumber_addSubgroupHom_eq {A : Type*} [AddCommGroup A]
    {k : ℕ} (e : A ≃+ (Fin k → ℤ)) (L : AddSubgroup A) [L.FiniteIndex] (ψ : L →+ A)
    (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : ∀ x : L, (fun i ↦ (e (ψ x) i : ℚ)) = M *ᵥ (fun i ↦ (e x.val i : ℚ))) :
    (AddGroup.reidemeisterNumber ψ).toENNReal =
        (L.index : ℝ≥0∞) * ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ))) ∧
      ((1 - M).det = 0 ↔ ∃ x : L, x ≠ 0 ∧ ψ x = x) ∧
      ((1 - M).det = 0 ↔ Infinite (AddMonoidHom.eqLocus L.subtype ψ)) := by
  let L' : AddSubgroup (Fin k → ℤ) := L.map e.toAddMonoidHom
  let eL : L ≃+ L' := e.addSubgroupMap L
  have hidx_eq : L'.index = L.index := AddSubgroup.index_map_equiv L e
  have : L'.FiniteIndex := ⟨hidx_eq ▸ L.index_ne_zero⟩
  let ψ' : L' →+ (Fin k → ℤ) := e.toAddMonoidHom.comp (ψ.comp eL.symm.toAddMonoidHom)
  have hcoe : ∀ x : L', e (eL.symm x : A) = (x : Fin k → ℤ) := fun x ↦ by
    change (eL (eL.symm x) : Fin k → ℤ) = x.val
    simp
  have hM' : ∀ x : L', (fun i ↦ (ψ' x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin k → ℤ) i : ℚ)) :=
    fun x ↦ by simpa [ψ', hcoe x] using hM (eL.symm x)
  have hR_eq : AddGroup.reidemeisterNumber ψ = AddGroup.reidemeisterNumber ψ' :=
    AddGroup.reidemeisterNumber_congr_addEquiv e eL (fun _ ↦ rfl) fun h ↦ by
      change ψ' (eL h) = e (ψ h)
      change e (ψ (eL.symm (eL h))) = e (ψ h)
      rw [eL.symm_apply_apply]
  have heqLocus_equiv : AddMonoidHom.eqLocus L.subtype ψ ≃ AddMonoidHom.eqLocus L'.subtype ψ' :=
    { toFun := fun x ↦ ⟨eL x.val, by
        have hx : ψ x.val = x.val.val := x.property.symm
        change (eL x.val : Fin k → ℤ) = e (ψ (eL.symm (eL x.val)))
        rw [eL.symm_apply_apply, hx]
        rfl⟩
      invFun := fun y ↦ ⟨eL.symm y.val, e.injective <| by
        have hy : (y.val : Fin k → ℤ) = e (ψ (eL.symm y.val)) := y.property
        change e (eL.symm y.val : A) = e (ψ (eL.symm y.val))
        rw [hcoe y]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (eL.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eL.apply_symm_apply y.val) }
  refine ⟨?_, ?_, ?_⟩
  · rw [hR_eq, ← hidx_eq]
    exact reidemeisterNumber_finIntHom_eq L' ψ' M hM'
  · rw [det_one_sub_eq_zero_iff_exists_fixedPoint L' ψ' M hM']
    refine ⟨fun ⟨y, hy0, hψy⟩ ↦ ⟨eL.symm y, fun h ↦ hy0 (by simpa using congrArg eL h),
      e.injective (by rw [hcoe y]; exact hψy)⟩,
      fun ⟨x, hx0, hψx⟩ ↦ ⟨eL x, fun h ↦ hx0 (eL.injective (by simpa using h)), ?_⟩⟩
    change e (ψ (eL.symm (eL x))) = (eL x : Fin k → ℤ)
    rw [eL.symm_apply_apply, hψx]
    rfl
  · rw [det_one_sub_eq_zero_iff_infinite_eqLocus L' ψ' M hM']
    exact (Equiv.infinite_iff heqLocus_equiv).symm

/-- Existence of coordinate rank `k`, equivalence `e : A ≃+ (Fin k → ℤ)`, and unique matrix `M`
satisfying Abels' index formula for any `[AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]`. -/
theorem exists_addEquiv_fin_int_and_matrix_of_addSubgroupHom {A : Type*} [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (L : AddSubgroup A) [L.FiniteIndex] (ψ : L →+ A) :
    ∃ (k : ℕ) (e : A ≃+ (Fin k → ℤ)) (M : Matrix (Fin k) (Fin k) ℚ),
      (∀ x : L, (fun i ↦ (e (ψ x) i : ℚ)) = M *ᵥ (fun i ↦ (e x.val i : ℚ))) ∧
      (AddGroup.reidemeisterNumber ψ).toENNReal =
        (L.index : ℝ≥0∞) * ennrealAbsInf (Matrix.det (1 - M.map (algebraMap ℚ ℝ))) := by
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := A)
  let e : A ≃+ (Fin k → ℤ) := b.equivFun.toAddEquiv
  let L' : AddSubgroup (Fin k → ℤ) := L.map e.toAddMonoidHom
  let eL : L ≃+ L' := e.addSubgroupMap L
  have : L'.FiniteIndex := ⟨(AddSubgroup.index_map_equiv L e).symm ▸ L.index_ne_zero⟩
  let ψ' : L' →+ (Fin k → ℤ) := e.toAddMonoidHom.comp (ψ.comp eL.symm.toAddMonoidHom)
  obtain ⟨M, hM', -⟩ := existsUnique_matrix_of_finIntHom L' ψ'
  have hM : ∀ x : L, (fun i ↦ (e (ψ x) i : ℚ)) = M *ᵥ (fun i ↦ (e x.val i : ℚ)) := fun x ↦ by
    have hcoe : (eL x : Fin k → ℤ) = e x.val := rfl
    have hev : ψ' (eL x) = e (ψ x) := by
      change e (ψ (eL.symm (eL x))) = e (ψ x)
      rw [eL.symm_apply_apply]
    simpa [hev, hcoe] using hM' (eL x)
  exact ⟨k, e, M, hM, (reidemeisterNumber_addSubgroupHom_eq e L ψ M hM).1⟩

/-- Concrete rank-`2` non-integer rational matrix evaluation on `Fin 2 → ℤ`: for
`L = 2ℤ × ℤ` (index `2`) with `ψ(2a, b) = (a, -b)` (represented by `M = diag(1/2, -1)`),
Abels' formula yields `AddGroup.reidemeisterNumber ψ = 2`. -/
theorem reidemeisterNumber_fin2_diagonal_witness :
    let L : AddSubgroup (Fin 2 → ℤ) :=
      { carrier := {x | 2 ∣ x 0}
        zero_mem' := dvd_zero 2
        add_mem' := fun ha hb ↦ dvd_add ha hb
        neg_mem' := fun ha ↦ ha.neg_right }
    let ψ : L →+ (Fin 2 → ℤ) :=
      { toFun := fun x ↦ ![x.val 0 / 2, -x.val 1]
        map_zero' := by ext i; fin_cases i <;> simp
        map_add' := fun x y ↦ by
          obtain ⟨a, ha⟩ := x.property
          obtain ⟨b, hb⟩ := y.property
          ext i
          fin_cases i
          · change (x.val 0 + y.val 0) / 2 = x.val 0 / 2 + y.val 0 / 2
            rw [ha, hb, show 2 * a + 2 * b = 2 * (a + b) by ring,
              Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
              Int.mul_ediv_cancel_left _ (by decide)]
          · simp; ring }
    AddGroup.reidemeisterNumber ψ = 2 := by
  intro L ψ
  let π : (Fin 2 → ℤ) →+ ZMod 2 :=
    { toFun := fun x ↦ (x 0 : ZMod 2), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hker : π.ker = L := by
    ext x
    simp [π, L, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective π := fun z ↦ ⟨![z.val, 0], by simp [π]⟩
  have hidx : L.index = 2 := by
    rw [← hker, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have : L.FiniteIndex := ⟨by omega⟩
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(1 / 2 : ℚ), -1]
  have hM : ∀ x : L, (fun i ↦ (ψ x i : ℚ)) = M *ᵥ (fun i ↦ ((x : Fin 2 → ℤ) i : ℚ)) := by
    intro x
    obtain ⟨a, ha⟩ := x.property
    ext i
    fin_cases i
    · change ((x.val 0 / 2 : ℤ) : ℚ) = (M *ᵥ fun j ↦ (x.val j : ℚ)) 0
      rw [Matrix.mulVec_diagonal, ha, Int.mul_ediv_cancel_left _ (by decide)]
      simp
    · change ((-x.val 1 : ℤ) : ℚ) = (M *ᵥ fun j ↦ (x.val j : ℚ)) 1
      rw [Matrix.mulVec_diagonal]
      simp
  have hdet : (1 - M).det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [M]
    norm_num
  have hR := reidemeisterNumber_finIntHom_eq L ψ M hM
  rw [hidx, det_one_sub_map_real, hdet, Rat.cast_one, ennrealAbsInf_of_ne_zero one_ne_zero,
    abs_one, ENNReal.ofReal_one, mul_one] at hR
  cases hr : AddGroup.reidemeisterNumber ψ with
  | top => rw [hr, ENat.toENNReal_top] at hR; norm_num at hR
  | coe n =>
    rw [hr, ENat.toENNReal_coe] at hR
    have hn : n = 2 := Nat.cast_inj.mp hR
    subst hn
    rfl

end AbelianAbelsFormula

end Group
