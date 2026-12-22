/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Idempotents
public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
import TauCeti.RepresentationTheory.CharacterTable.SimpleModuleCount
import TauCeti.RepresentationTheory.Induction.AlmostConjugate
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Irreducible
import TauCeti.RingTheory.Idempotents.LinearIndependent
import TauCeti.RingTheory.Semisimple.NilpotentIdeal

/-!
# Specht Block Central Idempotents, Isotypic Decomposition, and Fixed-Space Multiplicity

Modular-semisimple representation theory of $S_d = \mathrm{Equiv.Perm}(\mathrm{Fin}\, d)$ over an
arbitrary field $F$ with $\mathrm{char}(F) = 0$ or $d < \mathrm{char}(F)$ (equivalently
`[NeZero (d.factorial : F)]`).

## Main declarations

* `TauCeti.neZero_factorial_iff_ringChar_eq_zero_or_lt`,
  `TauCeti.factorial_ne_zero_of_ringChar_eq_zero_or_lt`: characteristic criterion.
* `TauCeti.spechtBlockIdempotent`, `TauCeti.spechtBlockIdempotent_mem_center`,
  `TauCeti.spechtBlockIdempotent_mul_self`, `TauCeti.spechtBlockIdempotent_mul_of_ne`,
  `TauCeti.sum_spechtBlockIdempotent_eq_one`,
  `TauCeti.asAlgebraHom_spechtBlockIdempotent_spechtModule_self`,
  `TauCeti.asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne`,
  `TauCeti.existsUnique_center_spechtBlockIdempotent`: central Specht block idempotents and
  uniqueness of the central projector onto a single Specht module.
* `TauCeti.isIrreducible_spechtModule_of_neZero_factorial`,
  `TauCeti.finrank_intertwiningMap_spechtModule_self`, `TauCeti.spechtModule_nonempty_equiv_iff_eq`,
  `TauCeti.existsUnique_nonempty_equiv_spechtModule_of_neZero_factorial`: irreducibility, absolute
  irreducibility, distinctness, and completeness of Specht modules.
* `TauCeti.spechtIsotypicComponent`, `TauCeti.mem_spechtIsotypicComponent_iff`,
  `TauCeti.isInternal_spechtIsotypicComponent`, `TauCeti.spechtMult`,
  `TauCeti.finrank_spechtIsotypicComponent`,
  `TauCeti.exists_isInternal_spechtIsotypicComponent_copies`,
  `TauCeti.eval_intertwiningMap_injective`,
  `TauCeti.spechtMult_leftRegular`, `TauCeti.finrank_spechtIsotypicComponent_leftRegular`:
  isotypic decomposition, multiplicities, evaluation injectivity, and splitting into irreducible
  copies.
* `TauCeti.intertwiningMapOfMulActionQuotientEquivInvariants`,
  `TauCeti.finrank_invariants_eq_finrank_intertwiningMap_ofMulAction`,
  `TauCeti.finrank_invariants_spechtModule_eq_spechtMult_ofMulAction`,
  `TauCeti.isInternal_invariants_spechtIsotypicComponent`,
  `TauCeti.finrank_invariants_spechtIsotypicComponent`,
  `TauCeti.finrank_spechtModule_eq_rat`, `TauCeti.finrank_invariants_spechtModule_eq_rat`,
  `TauCeti.spechtMult_ofMulAction_eq_of_almostConjugate`: Frobenius reciprocity for fixed spaces,
  isotypic decomposition of invariants, characteristic invariance of dimensions, and Gassmann
  invariance over semisimple fields.

## References

* Wouter Castryck, Floris Vermeulen, Yongqiang Zhao, *Scrollar invariants, syzygies and
  representations of the symmetric group*, arXiv:2201.06322 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Module
open Representation (IntertwiningMap)
open scoped BigOperators DirectSum Matrix MonoidAlgebra

namespace TauCeti
open YoungDiagram YoungTableau

/-! ### Section 1: Semisimple characteristic condition and integer-cast helpers -/

section CharCondition

/-- The factorial `d!` is nonzero in a field `F` iff `ringChar F = 0 ∨ d < ringChar F`. -/
theorem neZero_factorial_iff_ringChar_eq_zero_or_lt (F : Type*) [Field F] (d : ℕ) :
    NeZero (d.factorial : F) ↔ ringChar F = 0 ∨ d < ringChar F := by
  rw [neZero_iff, ne_eq, ringChar.spec F d.factorial]
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rw [Nat.Prime.dvd_factorial hp, not_le]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (Nat.Prime.ne_zero hp)⟩
  · simp [h0, Nat.factorial_ne_zero]

/-- If `ringChar F = 0 ∨ d < ringChar F`, then `(d.factorial : F) ≠ 0`. -/
theorem factorial_ne_zero_of_ringChar_eq_zero_or_lt {F : Type*} [Field F] {d : ℕ}
    (h : ringChar F = 0 ∨ d < ringChar F) : (d.factorial : F) ≠ 0 :=
  ((neZero_factorial_iff_ringChar_eq_zero_or_lt F d).mpr h).ne

private theorem neZero_natCard_perm_of_neZero_factorial (F : Type*) [Field F] (d : ℕ)
    [NeZero (d.factorial : F)] : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) := by
  rw [Nat.card_perm, Nat.card_fin]; infer_instance

private theorem natCast_ne_zero_of_dvd_factorial {F : Type*} [Field F] {d m : ℕ}
    [NeZero (d.factorial : F)] (hdvd : m ∣ d.factorial) : (m : F) ≠ 0 := fun hm ↦ by
  obtain ⟨k, hk⟩ := hdvd
  exact NeZero.ne (d.factorial : F) (by rw [hk, Nat.cast_mul, hm, zero_mul])

private theorem map_intCast_zsmul {R X : Type*} [CommRing R] (z : ℤ) (v : MonoidAlgebra ℤ X) :
    MonoidAlgebra.map (Int.castAddHom R) (z • v) =
      (z : R) • MonoidAlgebra.map (Int.castAddHom R) v := by ext x; simp [MonoidAlgebra.coeff_map]

private theorem map_intCast_polytabloid (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    MonoidAlgebra.map (Int.castAddHom R) (polytabloid (R := ℤ) t) = polytabloid (R := R) t := by
  classical
  rw [polytabloid_eq_sum, polytabloid_eq_sum, MonoidAlgebra.map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Int.cast_id, map_intCast_zsmul, MonoidAlgebra.map_single]; simp

private theorem map_intCast_asAlgebraHom_ofMulAction (R : Type*) [CommRing R]
    {G X : Type*} [Monoid G] [MulAction G X] (a : MonoidAlgebra ℤ G) (v : MonoidAlgebra ℤ X) :
    MonoidAlgebra.map (Int.castAddHom R) ((Representation.ofMulAction ℤ G X).asAlgebraHom a v) =
      (Representation.ofMulAction R G X).asAlgebraHom
        (MonoidAlgebra.mapRingHom _ (Int.castRingHom R) a)
        (MonoidAlgebra.map (Int.castAddHom R) v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, MonoidAlgebra.map_add, hx, hy]
  | single σ z =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hu hw => simp only [map_add, MonoidAlgebra.map_add, hu, hw]
    | single q m =>
      simp only [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.map_single,
        Representation.asAlgebraHom_single, LinearMap.smul_apply,
        Representation.ofMulAction_single, MonoidAlgebra.smul_single]; simp

private theorem mapRingHom_intCast_injective {M : Type*} [Monoid M] :
    Function.Injective (MonoidAlgebra.mapRingHom M (Int.castRingHom ℚ)) :=
  MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective

end CharCondition

/-! ### Section 2: Specht block central idempotents over arbitrary fields -/

section BlockIdempotents

private noncomputable def spechtBlockSumInt {d : ℕ} (μ : d.Partition) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin d)) :=
  (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) •
    ∑ σ : Equiv.Perm (Fin d), spechtChar μ σ • MonoidAlgebra.single σ (1 : ℤ)

private theorem spechtBlockSumInt_coeff {d : ℕ} (μ : d.Partition) (σ : Equiv.Perm (Fin d)) :
    (spechtBlockSumInt μ).coeff σ =
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) * spechtChar μ σ := by
  classical
  rw [spechtBlockSumInt, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    sum_apply, Finset.sum_eq_single σ (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private theorem mapRingHom_spechtBlockSumInt_rat {d : ℕ} (μ : d.Partition) :
    MonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) (spechtBlockSumInt μ) =
      (d.factorial : ℚ) • spechtCentralIdempotent ℚ μ := by
  ext σ
  have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  rw [MonoidAlgebra.coeff_mapRingHom, spechtBlockSumInt_coeff, MonoidAlgebra.coeff_smul_apply,
    spechtCentralIdempotent_coeff, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  rw [← mul_assoc, mul_div_cancel₀ _ hfac]

/-- The **Specht block central idempotent**
$$e_\mu = \frac{f^\mu}{d!} \sum_{\sigma \in S_d} \chi^\mu(\sigma)\, \sigma \in F[S_d]$$
over an arbitrary field `F`. -/
noncomputable def spechtBlockIdempotent (F : Type*) [Field F] {d : ℕ} (μ : d.Partition) :
    MonoidAlgebra F (Equiv.Perm (Fin d)) :=
  ((d.factorial : F)⁻¹ * (Module.finrank ℚ (spechtModule (R := ℚ) μ) : F)) •
    ∑ σ : Equiv.Perm (Fin d), (spechtChar μ σ : F) • MonoidAlgebra.single σ (1 : F)

/-- Definitional unfolding of `TauCeti.spechtBlockIdempotent`. -/
theorem spechtBlockIdempotent_def (F : Type*) [Field F] {d : ℕ} (μ : d.Partition) :
    spechtBlockIdempotent F μ =
      ((d.factorial : F)⁻¹ * (Module.finrank ℚ (spechtModule (R := ℚ) μ) : F)) •
        ∑ σ : Equiv.Perm (Fin d), (spechtChar μ σ : F) • MonoidAlgebra.single σ (1 : F) := (rfl)

/-- The coefficient of `σ` in `spechtBlockIdempotent F μ`. -/
@[simp, grind =]
theorem spechtBlockIdempotent_coeff (F : Type*) [Field F] {d : ℕ} (μ : d.Partition)
    (σ : Equiv.Perm (Fin d)) :
    (spechtBlockIdempotent F μ).coeff σ =
      (d.factorial : F)⁻¹ * (Module.finrank ℚ (spechtModule (R := ℚ) μ) : F) *
        (spechtChar μ σ : F) := by
  classical
  rw [spechtBlockIdempotent_def, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single σ (fun _ _ h ↦ by simp [h]) (by simp)]; simp

/-- The coefficient of `1` in `spechtBlockIdempotent F μ` is `(d! : F)⁻¹ * (f^μ : F)^2`. -/
@[grind =]
theorem spechtBlockIdempotent_coeff_one (F : Type*) [Field F] {d : ℕ} (μ : d.Partition) :
    (spechtBlockIdempotent F μ).coeff 1 =
      (d.factorial : F)⁻¹ * (Module.finrank ℚ (spechtModule (R := ℚ) μ) : F) ^ 2 := by
  rw [spechtBlockIdempotent_coeff, spechtChar_one, Int.cast_natCast, mul_assoc, ← sq]

/-- Over a characteristic-zero field (`[Algebra ℚ F]`), `spechtBlockIdempotent F μ` equals
`TauCeti.spechtCentralIdempotent F μ`. -/
theorem spechtBlockIdempotent_eq_spechtCentralIdempotent (F : Type*) [Field F] [Algebra ℚ F]
    {d : ℕ} (μ : d.Partition) :
    spechtBlockIdempotent F μ = spechtCentralIdempotent F μ := by
  ext σ
  rw [spechtBlockIdempotent_coeff, spechtCentralIdempotent_coeff, map_div₀, map_natCast,
    map_natCast, div_eq_inv_mul]

private theorem spechtBlockIdempotent_eq_smul_mapRingHom (F : Type*) [Field F] {d : ℕ}
    (μ : d.Partition) :
    spechtBlockIdempotent F μ =
      (d.factorial : F)⁻¹ •
        MonoidAlgebra.mapRingHom _ (Int.castRingHom F) (spechtBlockSumInt μ) := by
  ext σ
  rw [spechtBlockIdempotent_coeff, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom,
    spechtBlockSumInt_coeff]; simp [mul_assoc]

/-- Every `spechtBlockIdempotent F μ` lies in the center of `F[S_d]`. -/
theorem spechtBlockIdempotent_mem_center (F : Type*) [Field F] {d : ℕ} (μ : d.Partition) :
    spechtBlockIdempotent F μ ∈ Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin d))) := by
  rw [Subalgebra.mem_center_iff]; intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | single τ r =>
    have hZ : MonoidAlgebra.single τ (1 : ℤ) * spechtBlockSumInt μ =
        spechtBlockSumInt μ * MonoidAlgebra.single τ 1 := mapRingHom_intCast_injective <| by
      rw [map_mul, map_mul, mapRingHom_spechtBlockSumInt_rat, MonoidAlgebra.mapRingHom_single,
        map_one, mul_smul_comm, smul_mul_assoc,
        Subalgebra.mem_center_iff.mp (spechtCentralIdempotent_mem_center ℚ μ)]
    have hF := congrArg (MonoidAlgebra.mapRingHom _ (Int.castRingHom F)) hZ
    rw [map_mul, map_mul, MonoidAlgebra.mapRingHom_single, map_one] at hF
    rw [show MonoidAlgebra.single τ r = r • MonoidAlgebra.single τ (1 : F) by simp,
      spechtBlockIdempotent_eq_smul_mapRingHom, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      hF, smul_smul, mul_comm r]

private theorem spechtBlockSumInt_mul {d : ℕ} (μ ν : d.Partition) :
    spechtBlockSumInt μ * spechtBlockSumInt ν =
      if μ = ν then (d.factorial : ℤ) • spechtBlockSumInt μ else 0 :=
  mapRingHom_intCast_injective <| by
    rw [map_mul, mapRingHom_spechtBlockSumInt_rat, mapRingHom_spechtBlockSumInt_rat,
      smul_mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
    split_ifs
    · rw [map_zsmul, mapRingHom_spechtBlockSumInt_rat, ← Int.cast_smul_eq_zsmul ℚ,
        Int.cast_natCast, smul_smul]
    · simp

private theorem sum_spechtBlockSumInt {d : ℕ} :
    ∑ μ : d.Partition, spechtBlockSumInt μ = (d.factorial : ℤ) • (1 : MonoidAlgebra ℤ _) :=
  mapRingHom_intCast_injective <| by
    rw [map_sum]; simp_rw [mapRingHom_spechtBlockSumInt_rat]
    rw [← Finset.smul_sum, sum_spechtCentralIdempotent, map_zsmul, map_one,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

/-- Under `[NeZero (d.factorial : F)]`, `spechtBlockIdempotent F μ` is nonzero. -/
theorem spechtBlockIdempotent_ne_zero (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    (μ : d.Partition) : spechtBlockIdempotent F μ ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x ↦ x.coeff 1) h
  rw [spechtBlockIdempotent_coeff_one, MonoidAlgebra.coeff_zero] at h1
  exact mul_ne_zero (inv_ne_zero (NeZero.ne _)) (pow_ne_zero 2 <|
    natCast_ne_zero_of_dvd_factorial ⟨∏ c ∈ (ofPartition μ).cells, (ofPartition μ).hookLength c,
      (finrank_spechtModule_mul_prod_hookLength μ).symm⟩) h1

/-- Multiplication law for Specht block central idempotents when `[NeZero (d.factorial : F)]`. -/
theorem spechtBlockIdempotent_mul (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    (μ ν : d.Partition) :
    spechtBlockIdempotent F μ * spechtBlockIdempotent F ν =
      if μ = ν then spechtBlockIdempotent F μ else 0 := by
  rw [spechtBlockIdempotent_eq_smul_mapRingHom, spechtBlockIdempotent_eq_smul_mapRingHom,
    smul_mul_smul_comm, ← map_mul, spechtBlockSumInt_mul]
  split_ifs
  · rw [map_zsmul, ← Int.cast_smul_eq_zsmul F, Int.cast_natCast, smul_smul, mul_assoc,
      inv_mul_cancel₀ (NeZero.ne _), mul_one, ← spechtBlockIdempotent_eq_smul_mapRingHom]
  · simp

/-- Every Specht block central idempotent is idempotent when `[NeZero (d.factorial : F)]`. -/
@[simp, grind =]
theorem spechtBlockIdempotent_mul_self (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    (μ : d.Partition) :
    spechtBlockIdempotent F μ * spechtBlockIdempotent F μ = spechtBlockIdempotent F μ := by
  rw [spechtBlockIdempotent_mul, ite_eq_left rfl]

/-- Distinct Specht block central idempotents are orthogonal when `[NeZero (d.factorial : F)]`. -/
theorem spechtBlockIdempotent_mul_of_ne (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    {μ ν : d.Partition} (h : μ ≠ ν) :
    spechtBlockIdempotent F μ * spechtBlockIdempotent F ν = 0 := by
  rw [spechtBlockIdempotent_mul, ite_eq_right h]

/-- `spechtBlockIdempotent F μ` is an idempotent element of `F[S_d]`. -/
theorem isIdempotentElem_spechtBlockIdempotent (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    IsIdempotentElem (spechtBlockIdempotent F μ) :=
  spechtBlockIdempotent_mul_self F μ

/-- Complete resolution of the identity: `∑ μ : d.Partition, spechtBlockIdempotent F μ = 1`. -/
@[simp, grind =]
theorem sum_spechtBlockIdempotent_eq_one (F : Type*) [Field F] (d : ℕ)
    [NeZero (d.factorial : F)] :
    ∑ μ : d.Partition, spechtBlockIdempotent F μ = 1 := by
  simp_rw [spechtBlockIdempotent_eq_smul_mapRingHom]
  rw [← Finset.smul_sum, ← map_sum, sum_spechtBlockSumInt, map_zsmul, map_one,
    ← Int.cast_smul_eq_zsmul F, Int.cast_natCast, smul_smul, inv_mul_cancel₀ (NeZero.ne _),
    one_smul]

/-- The Specht block central idempotents form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_spechtBlockIdempotent (F : Type*) [Field F] (d : ℕ)
    [NeZero (d.factorial : F)] :
    CompleteOrthogonalIdempotents (spechtBlockIdempotent F (d := d)) where
  idem := isIdempotentElem_spechtBlockIdempotent F
  ortho _ _ h := spechtBlockIdempotent_mul_of_ne F h
  complete := sum_spechtBlockIdempotent_eq_one F d

private theorem coe_asAlgebraHom_spechtModule_apply (R : Type*) [CommRing R] {d : ℕ}
    (ν : d.Partition) (a : MonoidAlgebra R (Equiv.Perm (Fin d)))
    (v : (spechtModule (R := R) ν).V) :
    ((Representation.asAlgebraHom (spechtModule (R := R) ν).ρ a v : _) :
      (permutationModule (R := R) (shapePartition (ofPartition ν))).V) =
      (permutationModule (R := R) (shapePartition (ofPartition ν))).ρ.asAlgebraHom
        (MonoidAlgebra.domCongr R R (finCongr (card_ofPartition ν).symm).permCongrHom a)
        (v : _) := by
  rw [FDRep.of_ρ', ← Representation.asAlgebraHom_domCongr
      (spechtSubrepresentation (R := R) (ofPartition ν)).toRepresentation
      (finCongr (card_ofPartition ν).symm).permCongrHom,
    Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]

private theorem mapRingHom_domCongr_apply (R : Type*) [CommRing R] {G H : Type*} [Monoid G]
    [Monoid H] (e : G ≃* H) (a : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapRingHom H (Int.castRingHom R) (MonoidAlgebra.domCongr ℤ ℤ e a) =
      MonoidAlgebra.domCongr R R e (MonoidAlgebra.mapRingHom G (Int.castRingHom R) a) :=
  RingHom.congr_fun
    (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom (Int.castRingHom R) e.toMonoidHom) a

/-- Action of `spechtBlockIdempotent F μ` on `spechtModule (R := F) ν`: `id` if `μ = ν`, else `0`.
-/
theorem asAlgebraHom_spechtBlockIdempotent_spechtModule (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ ν : d.Partition) :
    Representation.asAlgebraHom (spechtModule (R := F) ν).ρ (spechtBlockIdempotent F μ) =
      if μ = ν then LinearMap.id else 0 := by
  let e := (finCongr (card_ofPartition ν).symm).permCongrHom
  let Eℤ := MonoidAlgebra.domCongr ℤ ℤ e (spechtBlockSumInt μ)
  have hpolyZ : ∀ t : YoungTableau (ofPartition ν),
      (permutationModule (R := ℤ) (shapePartition (ofPartition ν))).ρ.asAlgebraHom Eℤ
          (polytabloid (R := ℤ) t) =
        if μ = ν then (d.factorial : ℤ) • polytabloid (R := ℤ) t else 0 := fun t ↦
    MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective <| by
      rw [map_intCast_asAlgebraHom_ofMulAction ℚ, map_intCast_polytabloid ℚ t,
        mapRingHom_domCongr_apply ℚ e, mapRingHom_spechtBlockSumInt_rat,
        ← coe_asAlgebraHom_spechtModule_apply ℚ ν ((d.factorial : ℚ) • spechtCentralIdempotent ℚ μ)
          ⟨polytabloid (R := ℚ) t, polytabloid_mem_spechtSubrepresentation t⟩,
        map_smul, LinearMap.smul_apply, asAlgebraHom_spechtCentralIdempotent_spechtModule]
      split_ifs
      · rw [LinearMap.id_apply, SetLike.val_smul, map_intCast_zsmul, Int.cast_natCast,
          map_intCast_polytabloid ℚ t]
      · simp
  apply LinearMap.ext; intro v; apply Subtype.ext
  rw [coe_asAlgebraHom_spechtModule_apply F ν, spechtBlockIdempotent_eq_smul_mapRingHom, map_smul,
    map_smul, LinearMap.smul_apply, ← mapRingHom_domCongr_apply F e]
  have hgoal : ∀ w ∈ Submodule.span F (Set.range (polytabloid (R := F) (μ := ofPartition ν))),
      (d.factorial : F)⁻¹ •
        ((permutationModule (R := F) (shapePartition (ofPartition ν))).ρ.asAlgebraHom
          (MonoidAlgebra.mapRingHom _ (Int.castRingHom F) Eℤ) w) =
      if μ = ν then w else 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨t, rfl⟩ := hx
      have hF := congrArg (MonoidAlgebra.map (Int.castAddHom F)) (hpolyZ t)
      rw [map_intCast_asAlgebraHom_ofMulAction F, map_intCast_polytabloid F t] at hF
      rw [hF]; split_ifs
      · rw [map_intCast_zsmul, Int.cast_natCast, map_intCast_polytabloid F t, smul_smul,
          inv_mul_cancel₀ (NeZero.ne _), one_smul]
      · simp
    | zero => split_ifs <;> simp
    | add _ _ _ _ hx hy => rw [map_add, smul_add, hx, hy]; split_ifs <;> simp
    | smul _ _ _ hx => rw [map_smul, smul_comm, hx]; split_ifs <;> simp
  rw [hgoal _ (spechtSubrepresentation_toSubmodule (R := F) (ofPartition ν) ▸ v.property)]
  split_ifs <;> rfl

/-- `spechtBlockIdempotent F μ` acts as the identity on `spechtModule (R := F) μ`. -/
theorem asAlgebraHom_spechtBlockIdempotent_spechtModule_self (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    Representation.asAlgebraHom (spechtModule (R := F) μ).ρ (spechtBlockIdempotent F μ) =
      LinearMap.id := by
  rw [asAlgebraHom_spechtBlockIdempotent_spechtModule, ite_eq_left rfl]

/-- For `ν ≠ μ`, `spechtBlockIdempotent F μ` annihilates `spechtModule (R := F) ν`. -/
theorem asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {μ ν : d.Partition} (h : ν ≠ μ) :
    Representation.asAlgebraHom (spechtModule (R := F) ν).ρ (spechtBlockIdempotent F μ) = 0 := by
  rw [asAlgebraHom_spechtBlockIdempotent_spechtModule, ite_eq_right h.symm]

/-- **Uniqueness of the central Specht projector**: over any field `F` with
`[NeZero (d.factorial : F)]`, there exists a unique central element `z ∈ Z(F[S_d])` acting as `id`
on `spechtModule (R := F) μ` and as `0` on `spechtModule (R := F) ν` for all `ν ≠ μ`. -/
theorem existsUnique_center_spechtBlockIdempotent (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    ∃! z : Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin d))),
      Representation.asAlgebraHom (spechtModule (R := F) μ).ρ
          (z : MonoidAlgebra F (Equiv.Perm (Fin d))) = LinearMap.id ∧
      ∀ ν : d.Partition, ν ≠ μ →
        Representation.asAlgebraHom (spechtModule (R := F) ν).ρ
          (z : MonoidAlgebra F (Equiv.Perm (Fin d))) = 0 := by
  classical
  let eC : d.Partition → Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin d))) :=
    fun ν ↦ ⟨spechtBlockIdempotent F ν, spechtBlockIdempotent_mem_center F ν⟩
  refine ⟨eC μ, ⟨asAlgebraHom_spechtBlockIdempotent_spechtModule_self F μ,
    fun ν hν ↦ asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne F hν⟩, fun z ⟨hself, hne⟩ ↦ ?_⟩
  let Z := Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin d)))
  have hli : LinearIndependent F eC :=
    OrthogonalIdempotents.linearIndependent
      ⟨fun ν ↦ Subtype.ext (spechtBlockIdempotent_mul_self F ν),
        fun _ _ h ↦ Subtype.ext (spechtBlockIdempotent_mul_of_ne F h)⟩
      fun ν h ↦ spechtBlockIdempotent_ne_zero F ν (congrArg Subtype.val h)
  have hcard : Fintype.card d.Partition = Module.finrank F Z := by
    rw [finrank_center_monoidAlgebra, ← Nat.card_congr (partitionEquivConjClasses d),
      Nat.card_eq_fintype_card]
  let b : Module.Basis d.Partition F Z := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hz : z = ∑ ν : d.Partition, b.repr z ν • eC ν := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr z).symm
  have hcoeff : ∀ ν : d.Partition, b.repr z ν = if ν = μ then 1 else 0 := fun ν ↦ by
    have hact : b.repr z ν • (LinearMap.id : Module.End F (spechtModule (R := F) ν)) =
        (if ν = μ then (1 : F) else 0) • LinearMap.id := by
      have h1 : Representation.asAlgebraHom (spechtModule (R := F) ν).ρ (z : MonoidAlgebra F _) =
          b.repr z ν • LinearMap.id := by
        rw [show (z : MonoidAlgebra F (Equiv.Perm (Fin d))) =
              ∑ τ : d.Partition, b.repr z τ • spechtBlockIdempotent F τ by
            simpa [eC] using congrArg Subtype.val hz,
          map_sum, Finset.sum_eq_single ν (fun τ _ hτ ↦ by
            rw [map_smul, asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne F hτ.symm,
              smul_zero]) (by simp), map_smul, asAlgebraHom_spechtBlockIdempotent_spechtModule_self]
      rw [← h1]; split_ifs with h
      · subst h; rw [one_smul]; exact hself
      · rw [zero_smul]; exact hne ν h
    have _ : Nontrivial (spechtModule (R := F) ν) :=
      Module.nontrivial_of_finrank_pos (finrank_spechtModule_pos ν)
    obtain ⟨v, hv⟩ := exists_ne (0 : spechtModule (R := F) ν)
    exact smul_left_injective F hv <| by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.congr_fun hact v
  rw [hz, Finset.sum_eq_single μ (fun ν _ hν ↦ by rw [hcoeff ν, ite_eq_right hν, zero_smul])
    (by simp), hcoeff μ, ite_eq_left rfl, one_smul]

end BlockIdempotents

/-! ### Section 3: Irreducibility, absolute irreducibility, distinctness, and completeness -/

section IrreducibilityOverField

private theorem mapRingHom_rowSymmetrizer (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (rowSymmetrizer (R := ℤ) t) =
      rowSymmetrizer (R := R) t := by
  classical
  rw [rowSymmetrizer_def, rowSymmetrizer_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single]

private theorem mapRingHom_columnAntisymmetrizer (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (columnAntisymmetrizer (R := ℤ) t) =
      columnAntisymmetrizer (R := R) t := by
  classical
  rw [columnAntisymmetrizer_def, columnAntisymmetrizer_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Int.cast_id, map_zsmul, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapRingHom_single, map_one, ← Int.cast_smul_eq_zsmul R]

private theorem mapRingHom_youngSymmetrizer (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (youngSymmetrizer (R := ℤ) t) =
      youngSymmetrizer (R := R) t := by
  rw [youngSymmetrizer_def, youngSymmetrizer_def, map_mul, mapRingHom_rowSymmetrizer,
    mapRingHom_columnAntisymmetrizer]

private theorem exists_eq_smul_youngSymmetrizer_mul_mul_over (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) (a : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) :
    ∃ κ : R, youngSymmetrizer (R := R) t * a * youngSymmetrizer (R := R) t =
      κ • youngSymmetrizer (R := R) t := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ hx hy =>
    obtain ⟨κ₁, h₁⟩ := hx; obtain ⟨κ₂, h₂⟩ := hy
    exact ⟨κ₁ + κ₂, by rw [mul_add, add_mul, h₁, h₂, add_smul]⟩
  | single σ r =>
    rw [show MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : R) by simp,
      mul_smul_comm, smul_mul_assoc]
    obtain ⟨κ, hκ⟩ := exists_eq_smul_youngSymmetrizer_mul_mul t (MonoidAlgebra.single σ (1 : ℚ))
    have h1 := congrArg (fun x ↦ x.coeff 1) hκ
    rw [MonoidAlgebra.coeff_smul_apply, youngSymmetrizer_coeff_one, smul_eq_mul, mul_one] at h1
    let z : ℤ := (youngSymmetrizer (R := ℤ) t * MonoidAlgebra.single σ (1 : ℤ) *
      youngSymmetrizer (R := ℤ) t).coeff 1
    have hZ : youngSymmetrizer (R := ℤ) t * MonoidAlgebra.single σ (1 : ℤ) *
        youngSymmetrizer (R := ℤ) t = z • youngSymmetrizer (R := ℤ) t :=
      mapRingHom_intCast_injective <| by
        have hm : MonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) (youngSymmetrizer (R := ℤ) t *
            MonoidAlgebra.single σ 1 * youngSymmetrizer (R := ℤ) t) =
            youngSymmetrizer (R := ℚ) t * MonoidAlgebra.single σ 1 * youngSymmetrizer (R := ℚ) t :=
          by rw [map_mul, map_mul, mapRingHom_youngSymmetrizer, MonoidAlgebra.mapRingHom_single,
            map_one]
        rw [hm, map_zsmul, mapRingHom_youngSymmetrizer, ← Int.cast_smul_eq_zsmul ℚ,
          show (z : ℚ) = κ by rw [← h1, ← hm, MonoidAlgebra.coeff_mapRingHom]; rfl]
        exact hκ
    have hR := congrArg (MonoidAlgebra.mapRingHom _ (Int.castRingHom R)) hZ
    rw [map_mul, map_mul, mapRingHom_youngSymmetrizer, MonoidAlgebra.mapRingHom_single, map_one,
      map_zsmul, mapRingHom_youngSymmetrizer, ← Int.cast_smul_eq_zsmul R] at hR
    exact ⟨r * (z : R), by rw [hR, smul_smul]⟩

private theorem youngSymmetrizer_sq_eq_prod_hookLength_over (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    youngSymmetrizer (R := R) t * youngSymmetrizer (R := R) t =
      ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) • youngSymmetrizer (R := R) t := by
  have hZ : youngSymmetrizer (R := ℤ) t * youngSymmetrizer (R := ℤ) t =
      ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : ℤ) • youngSymmetrizer (R := ℤ) t :=
    mapRingHom_intCast_injective <| by
      rw [map_mul, mapRingHom_youngSymmetrizer, map_zsmul, mapRingHom_youngSymmetrizer,
        ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Nat.cast_prod]
      exact youngSymmetrizer_sq_eq_prod_hookLength t
  have hR := congrArg (MonoidAlgebra.mapRingHom _ (Int.castRingHom R)) hZ
  rwa [map_mul, mapRingHom_youngSymmetrizer, map_zsmul, mapRingHom_youngSymmetrizer,
    ← Int.cast_smul_eq_zsmul R, Int.cast_natCast] at hR

private theorem asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t * youngSymmetrizer (R := R) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : R) • polytabloid (R := R) t := by
  have hQ : (permutationModule (R := ℚ) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := ℚ) t * youngSymmetrizer (R := ℚ) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : ℚ) • polytabloid (R := ℚ) t := by
    let Pℚ := (permutationModule (R := ℚ) (shapePartition μ)).ρ
    let v := Pℚ.asAlgebraHom (youngSymmetrizer (R := ℚ) t) (MonoidAlgebra.single (tabloid t) 1)
    obtain ⟨κ, hκ⟩ := exists_eq_smul_polytabloid t v
    have hact : Pℚ.asAlgebraHom (columnAntisymmetrizer (R := ℚ) t * youngSymmetrizer (R := ℚ) t)
        (MonoidAlgebra.single (tabloid t) 1) = κ • polytabloid (R := ℚ) t := by
      rw [map_mul, mul_apply_eq_comp]; exact hκ
    have happ := congrArg (Pℚ.asAlgebraHom (rowSymmetrizer (R := ℚ) t)) hact
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, ← youngSymmetrizer_def,
      youngSymmetrizer_sq_eq_prod_hookLength_over ℚ t, map_smul, LinearMap.smul_apply,
      map_smul, polytabloid_def, ← mul_apply_eq_comp, ← map_mul, ← youngSymmetrizer_def] at happ
    have hv_ne : v ≠ 0 := fun hv0 ↦
      Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩) <| by
        have hc := congrArg (fun x : (permutationModule (R := ℚ) (shapePartition μ)).V ↦
          x.coeff (tabloid t)) hv0
        rwa [youngSymmetrizer_smul_tabloid_coeff_tabloid, MonoidAlgebra.coeff_zero] at hc
    rw [hact, (smul_left_injective ℚ hv_ne happ).symm]
  have hZ : (permutationModule (R := ℤ) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := ℤ) t * youngSymmetrizer (R := ℤ) t)
        (MonoidAlgebra.single (tabloid t) 1) =
      ((∏ c ∈ μ.cells, μ.hookLength c : ℕ) : ℤ) • polytabloid (R := ℤ) t :=
    MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective <| by
      rw [map_intCast_asAlgebraHom_ofMulAction ℚ, map_mul, mapRingHom_columnAntisymmetrizer,
        mapRingHom_youngSymmetrizer, MonoidAlgebra.map_single, map_intCast_zsmul, Int.cast_natCast,
        map_intCast_polytabloid ℚ t]; simpa using hQ
  have hR := congrArg (MonoidAlgebra.map (Int.castAddHom R)) hZ
  rw [map_intCast_asAlgebraHom_ofMulAction R, map_mul, mapRingHom_columnAntisymmetrizer,
    mapRingHom_youngSymmetrizer, MonoidAlgebra.map_single, map_intCast_zsmul, Int.cast_natCast,
    map_intCast_polytabloid R t] at hR
  simpa using hR

private noncomputable abbrev spechtIdealRep (F : Type*) [Field F] {μ : YoungDiagram}
    (t : YoungTableau μ) :=
  Representation.ofModule' (k := F) (G := Equiv.Perm (Fin μ.card))
    (Ideal.span {youngSymmetrizer (R := F) t} : Ideal (MonoidAlgebra F (Equiv.Perm (Fin μ.card))))

private theorem spechtIdealOver_equiv_spechtSubrepresentation {F : Type*} [Field F]
    {μ : YoungDiagram} [NeZero (μ.card.factorial : F)] (t : YoungTableau μ) :
    Nonempty ((spechtIdealRep F t).Equiv (spechtSubrepresentation (R := F) μ).toRepresentation) ∧
    (spechtIdealRep F t).IsIrreducible ∧
    Function.Bijective (algebraMap F (IntertwiningMap (spechtIdealRep F t) (spechtIdealRep F t)))
      := by
  have _ : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : F) :=
    neZero_natCard_perm_of_neZero_factorial F μ.card
  let A := MonoidAlgebra F (Equiv.Perm (Fin μ.card))
  let c : A := youngSymmetrizer (R := F) t
  let I : Ideal A := Ideal.span {c}
  let ρI := spechtIdealRep F t
  let P := (permutationModule (R := F) (shapePartition μ)).ρ
  let H : F := ((∏ u ∈ μ.cells, μ.hookLength u : ℕ) : F)
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 := congrArg (fun x : A ↦ x.coeff 1) h0
    rwa [youngSymmetrizer_coeff_one, MonoidAlgebra.coeff_zero] at h1
  have hmemI : ∀ x : A, x ∈ I ↔ ∃ a : A, a * c = x := fun _ ↦ Ideal.mem_span_singleton'
  have hhook_ne : H ≠ 0 := natCast_ne_zero_of_dvd_factorial
    ⟨standardCount μ, by rw [mul_comm, standardCount_mul_prod_hookLength]⟩
  have hIrr : ρI.IsIrreducible :=
    (Representation.isIrreducible_ofModule'_iff I).mpr <| isSimpleModule_iff_isAtom.mpr
      ⟨fun hbot ↦ hc_ne ((Submodule.mem_bot A).mp (hbot ▸ Ideal.subset_span rfl)), fun W hW ↦ by
        by_contra hWne
        obtain ⟨w, hwW, hcw⟩ : ∃ w ∈ W, c * w ≠ 0 := by
          by_contra hall; push Not at hall
          refine hWne (Submodule.eq_bot_of_forall_isNilpotent fun x hx ↦ ⟨2, ?_⟩)
          obtain ⟨a, rfl⟩ := (hmemI x).mp (hW.le hx); rw [sq, mul_assoc, hall _ hx, mul_zero]
        obtain ⟨a, ha⟩ := (hmemI w).mp (hW.le hwW)
        obtain ⟨κ, hκ⟩ := exists_eq_smul_youngSymmetrizer_mul_mul_over F t a
        have hcw' : c * w = κ • c := by rw [← ha, ← mul_assoc]; exact hκ
        have hcW : c ∈ W := by
          have h1 : κ⁻¹ • (κ • c) ∈ W := by
            rw [← algebraMap_smul A κ⁻¹, ← hcw', ← smul_eq_mul]
            exact W.smul_mem _ (W.smul_mem _ hwW)
          rwa [smul_smul, inv_mul_cancel₀ (fun h ↦ hcw (by rw [hcw', h, zero_smul])),
            one_smul] at h1
        exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcW)) hW.not_ge⟩
  have hρI_act : ∀ (a : A) (x : I), (ρI.asAlgebraHom a x : A) = a * (x : A) := fun a x ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hu hv => simp [map_add, add_mul, hu, hv]
    | single g r =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
        show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : F) by simp, smul_mul_assoc]
      congr 1
  have hBijective : Function.Bijective (algebraMap F (IntertwiningMap ρI ρI)) := by
    let cI : I := ⟨c, Ideal.subset_span rfl⟩
    refine ⟨fun _ _ hrs ↦ smul_left_injective F hc_ne
      (congrArg (fun f : IntertwiningMap ρI ρI ↦ (f cI : A)) hrs), fun f ↦ ?_⟩
    obtain ⟨a, ha⟩ := (hmemI (f cI : A)).mp (f cI).property
    obtain ⟨κ, hκ⟩ := exists_eq_smul_youngSymmetrizer_mul_mul_over F t a
    have hfc : (f cI : A) = (H⁻¹ * κ) • c := by
      have h1 : H • cI = ρI.asAlgebraHom c cI := Subtype.ext <| by
        rw [Submodule.coe_smul_of_tower, hρI_act]
        exact (youngSymmetrizer_sq_eq_prod_hookLength_over F t).symm
      have h2 := congrArg (H⁻¹ • ·) <| congrArg Subtype.val <| (map_smul f H cI).symm.trans
        (by rw [h1, f.apply_asAlgebraHom c cI])
      rwa [Submodule.coe_smul_of_tower, hρI_act, ← ha, ← mul_assoc, hκ, ha, smul_smul,
        inv_mul_cancel₀ hhook_ne, one_smul, smul_smul] at h2
    refine ⟨H⁻¹ * κ, IntertwiningMap.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)⟩
    obtain ⟨b, hb⟩ := (hmemI (x : A)).mp x.property
    have hx : x = ρI.asAlgebraHom b cI := Subtype.ext (by rw [hρI_act]; exact hb.symm)
    change ((H⁻¹ * κ) • (x : A)) = (f x : A)
    rw [hx, f.apply_asAlgebraHom b cI, hρI_act, hρI_act, hfc, mul_smul_comm]
  have hmemS : ∀ x : I, P.asAlgebraHom (x : A) (MonoidAlgebra.single (tabloid t) 1) ∈
      spechtSubrepresentation (R := F) μ := fun x ↦ by
    obtain ⟨a, ha⟩ := (hmemI (x : A)).mp x.property; rw [← ha]; dsimp only [c]
    rw [youngSymmetrizer_def, ← mul_assoc, map_mul, mul_apply_eq_comp, ← polytabloid_def]
    let p : (spechtSubrepresentation (R := F) μ).toSubmodule :=
      ⟨polytabloid (R := F) t, polytabloid_mem_spechtSubrepresentation t⟩
    rw [show polytabloid (R := F) t = (p : _) from rfl,
      ← Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
    exact ((spechtSubrepresentation (R := F) μ).toRepresentation.asAlgebraHom _ p).property
  let φ : IntertwiningMap ρI (spechtSubrepresentation (R := F) μ).toRepresentation :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨P.asAlgebraHom (x : A) (MonoidAlgebra.single (tabloid t) 1), hmemS x⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        change P.asAlgebraHom (MonoidAlgebra.single g 1 * (x : A))
          (MonoidAlgebra.single (tabloid t) 1) = _
        rw [map_mul, Representation.asAlgebraHom_single_one, mul_apply_eq_comp]; rfl }
  have hpoly_range : ⟨polytabloid (R := F) t, polytabloid_mem_spechtSubrepresentation t⟩ ∈
      LinearMap.range φ.toLinearMap :=
    ⟨⟨H⁻¹ • (columnAntisymmetrizer (R := F) t * c),
      (hmemI _).mpr ⟨H⁻¹ • columnAntisymmetrizer (R := F) t, smul_mul_assoc _ _ _⟩⟩, Subtype.ext <|
      by change P.asAlgebraHom (H⁻¹ • (columnAntisymmetrizer (R := F) t * c))
          (MonoidAlgebra.single (tabloid t) 1) = _
         rw [map_smul, LinearMap.smul_apply, asAlgebraHom_colAntisymm_mul_youngSymmetrizer_tabloid,
           smul_smul, inv_mul_cancel₀ hhook_ne, one_smul]⟩
  refine ⟨⟨φ.ofBijective ⟨?_, ?_⟩⟩, hIrr, hBijective⟩
  · change Function.Injective φ.toLinearMap; rw [← LinearMap.ker_eq_bot]
    exact congrArg Subrepresentation.toSubmodule <|
      (hIrr.eq_bot_or_eq_top φ.ker).resolve_right fun htop ↦ by
        obtain ⟨x, hx⟩ := hpoly_range
        exact polytabloid_ne_zero (R := F) t (congrArg Subtype.val <| hx.symm.trans <|
          LinearMap.mem_ker.mp (show x ∈ φ.ker.toSubmodule by rw [htop]; trivial))
  · change Function.Surjective φ.toLinearMap
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← spechtSubrepresentation_span_orbit_polytabloid_eq_top (R := F) t, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩; obtain ⟨x, hx⟩ := hpoly_range
    exact ⟨ρI σ x, by rw [IntertwiningMap.toLinearMap_apply, φ.isIntertwining _ _ σ x,
      ← IntertwiningMap.toLinearMap_apply, hx]⟩

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, `spechtModule (R := F) μ` is
irreducible. -/
theorem isIrreducible_spechtModule_of_neZero_factorial (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    Representation.IsIrreducible (spechtModule (R := F) μ).ρ := by
  have _ : NeZero ((ofPartition μ).card.factorial : F) := by rw [card_ofPartition]; infer_instance
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨⟨e⟩, hIrr, -⟩ := spechtIdealOver_equiv_spechtSubrepresentation (F := F) t
  rw [FDRep.of_ρ']
  exact (MulEquiv.isIrreducible_comp_equiv_iff
    (finCongr (card_ofPartition μ).symm).permCongrHom _).mpr
      (Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
        (fun g v ↦ e.toIntertwiningMap.isIntertwining _ _ g v) hIrr)

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, every intertwining endomorphism of
`spechtModule (R := F) μ` is a scalar multiple of the identity (absolute irreducibility). -/
theorem algebraMap_intertwiningMap_spechtModule_bijective_of_neZero_factorial (F : Type*) [Field F]
    {d : ℕ} [NeZero (d.factorial : F)] (μ : d.Partition) :
    Function.Bijective (algebraMap F (IntertwiningMap
      (spechtModule (R := F) μ).ρ (spechtModule (R := F) μ).ρ)) := by
  have _ : NeZero ((ofPartition μ).card.factorial : F) := by rw [card_ofPartition]; infer_instance
  obtain ⟨t⟩ := YoungTableau.nonempty (ofPartition μ)
  obtain ⟨⟨e⟩, -, hBij⟩ := spechtIdealOver_equiv_spechtSubrepresentation (F := F) t
  let g := (finCongr (card_ofPartition μ).symm).permCongrHom
  let ρI := spechtIdealRep F t
  let e' : Representation.Equiv (ρI.comp g.toMonoidHom) (spechtModule (R := F) μ).ρ :=
    e.res g.toMonoidHom
  let ψ : IntertwiningMap (spechtModule (R := F) μ).ρ (spechtModule (R := F) μ).ρ ≃
      IntertwiningMap ρI ρI :=
    { toFun := fun f ↦
        { toLinearMap := e'.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e'.toLinearMap
          isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦ by
            change e'.symm (f (e' (ρI σ x))) = ρI σ (e'.symm (f (e' x)))
            simpa only [IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
              MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using
              ((e'.symm.toIntertwiningMap.comp f).comp
                e'.toIntertwiningMap).isIntertwining _ _ (g.symm σ) x }
      invFun := fun f ↦
        (e'.toIntertwiningMap.comp (f.res g.toMonoidHom)).comp e'.symm.toIntertwiningMap
      left_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_res,
          LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
          Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply])
      right_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [IntertwiningMap.comp_toLinearMap, IntertwiningMap.toLinearMap_res,
          LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
          Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply]) }
  have hcomm : ψ ∘ algebraMap F _ = algebraMap F _ := funext fun r ↦
    DFunLike.ext _ _ fun x ↦ by
      change e'.symm (r • e' x) = r • x; rw [map_smul, Representation.Equiv.symm_apply_apply]
  exact (Function.Bijective.of_comp_iff' ψ.bijective _).mp (hcomm.symm ▸ hBij)

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, the endomorphism space of
`spechtModule (R := F) μ` is 1-dimensional (absolute irreducibility). -/
theorem finrank_intertwiningMap_spechtModule_self (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ (spechtModule (R := F) μ).ρ) =
      1 := by
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap F _)
    (algebraMap_intertwiningMap_spechtModule_bijective_of_neZero_factorial F μ)).finrank_eq,
    Module.finrank_self]

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, two Specht modules are equivalent iff
their partitions coincide. -/
theorem spechtModule_nonempty_equiv_iff_eq (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ ν : d.Partition) :
    Nonempty (Representation.Equiv (spechtModule (R := F) μ).ρ (spechtModule (R := F) ν).ρ) ↔
      μ = ν := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Representation.Equiv.refl _⟩⟩
  by_contra hne
  have _ : Nontrivial (spechtModule (R := F) ν) :=
    Module.nontrivial_of_finrank_pos (finrank_spechtModule_pos ν)
  obtain ⟨v, hv⟩ := exists_ne (0 : spechtModule (R := F) ν)
  have happ := e.toIntertwiningMap.apply_asAlgebraHom (spechtBlockIdempotent F μ) (e.symm v)
  rw [asAlgebraHom_spechtBlockIdempotent_spechtModule_self, LinearMap.id_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply,
    asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne F (Ne.symm hne),
    LinearMap.zero_apply] at happ
  exact hv happ

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, every irreducible representation of
`Equiv.Perm (Fin d)` is equivalent to `spechtModule (R := F) μ` for a unique partition `μ`. -/
theorem existsUnique_nonempty_equiv_spechtModule_of_neZero_factorial {F : Type*} [Field F]
    {d : ℕ} [NeZero (d.factorial : F)] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) [ρ.IsIrreducible] :
    ∃! μ : d.Partition, Nonempty (ρ.Equiv (spechtModule (R := F) μ).ρ) := by
  have _ : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) :=
    neZero_natCard_perm_of_neZero_factorial F d
  have _ : ∀ μ : d.Partition, Representation.IsIrreducible (spechtModule (R := F) μ).ρ :=
    isIrreducible_spechtModule_of_neZero_factorial F
  have _ : ∀ μ : d.Partition, IsSimpleModule (MonoidAlgebra F (Equiv.Perm (Fin d)))
      (Representation.asModule (spechtModule (R := F) μ).ρ) := fun _ ↦
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp inferInstance
  have _ : IsSimpleModule (MonoidAlgebra F (Equiv.Perm (Fin d))) ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
  obtain ⟨μ, hμ⟩ := (SimpleSubmoduleClasses.bijective_of_injective_of_card_conjClasses_le
    (f := fun μ : d.Partition ↦ simpleModuleClass (MonoidAlgebra F (Equiv.Perm (Fin d)))
      (Representation.asModule (spechtModule (R := F) μ).ρ))
    (fun μ ν h ↦ (spechtModule_nonempty_equiv_iff_eq F μ ν).mp
      (TauCeti.Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp h)))
    (Nat.card_congr (partitionEquivConjClasses d)).symm.le).surjective
      (simpleModuleClass _ ρ.asModule)
  obtain ⟨eμ⟩ : Nonempty (ρ.Equiv (spechtModule (R := F) μ).ρ) :=
    TauCeti.Representation.nonempty_equiv_iff.mpr (simpleModuleClass_eq_iff.mp hμ.symm)
  exact ⟨μ, ⟨eμ⟩, fun ν ⟨eν⟩ ↦ (spechtModule_nonempty_equiv_iff_eq F ν μ).mp ⟨eν.symm.trans eμ⟩⟩

end IrreducibilityOverField

/-! ### Section 4: Specht isotypic components and multiplicities -/

section IsotypicComponents

variable {F : Type*} [Field F] {d : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

/-- The **Specht isotypic component** of `ρ` at `μ`: the range of
`ρ.asAlgebraHom (spechtBlockIdempotent F μ)`. -/
noncomputable def spechtIsotypicComponent (ρ : Representation F (Equiv.Perm (Fin d)) V)
    (μ : d.Partition) : Subrepresentation ρ where
  toSubmodule := LinearMap.range (ρ.asAlgebraHom (spechtBlockIdempotent F μ))
  apply_mem_toSubmodule σ := by
    rintro _ ⟨v, rfl⟩; refine ⟨ρ σ v, ?_⟩
    have hcomm := Subalgebra.mem_center_iff.mp (spechtBlockIdempotent_mem_center F μ)
      (MonoidAlgebra.single σ 1)
    simpa [map_mul, Representation.asAlgebraHom_single_one] using
      (LinearMap.congr_fun (congrArg ρ.asAlgebraHom hcomm) v).symm

/-- The underlying submodule of `spechtIsotypicComponent ρ μ` is the range of the projector. -/
@[simp, grind =]
theorem spechtIsotypicComponent_toSubmodule (ρ : Representation F (Equiv.Perm (Fin d)) V)
    (μ : d.Partition) :
    (spechtIsotypicComponent ρ μ).toSubmodule =
      LinearMap.range (ρ.asAlgebraHom (spechtBlockIdempotent F μ)) := (rfl)

/-- When `[NeZero (d.factorial : F)]`, `v ∈ spechtIsotypicComponent ρ μ` iff fixed by `e_μ`. -/
@[simp, grind =]
theorem mem_spechtIsotypicComponent_iff [NeZero (d.factorial : F)]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) {v : V} :
    v ∈ spechtIsotypicComponent ρ μ ↔
      ρ.asAlgebraHom (spechtBlockIdempotent F μ) v = v := by
  change v ∈ LinearMap.range (ρ.asAlgebraHom (spechtBlockIdempotent F μ)) ↔ _
  exact LinearMap.IsIdempotentElem.mem_range_iff
    ((isIdempotentElem_spechtBlockIdempotent F μ).map ρ.asAlgebraHom)

/-- **Isotypic decomposition**: when `[NeZero (d.factorial : F)]`, every representation `ρ` of
`S_d` splits as the internal direct sum of its Specht isotypic components. -/
theorem isInternal_spechtIsotypicComponent [NeZero (d.factorial : F)]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) :
    DirectSum.IsInternal (fun μ : d.Partition ↦ (spechtIsotypicComponent ρ μ).toSubmodule) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun μ ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_, eq_top_iff.mpr fun v _ ↦ ?_⟩
  · have hker : (⨆ (ν : d.Partition) (_ : ν ≠ μ), (spechtIsotypicComponent ρ ν).toSubmodule) ≤
        LinearMap.ker (ρ.asAlgebraHom (spechtBlockIdempotent F μ)) :=
      iSup₂_le fun ν hν _ ⟨y, hy⟩ ↦ LinearMap.mem_ker.mpr <| by
        rw [← hy, ← mul_apply_eq_comp, ← map_mul, spechtBlockIdempotent_mul_of_ne F hν.symm,
          map_zero, LinearMap.zero_apply]
    rw [← (mem_spechtIsotypicComponent_iff ρ μ).mp hx]; exact LinearMap.mem_ker.mp (hker hx')
  · have hsum : ∑ μ : d.Partition, ρ.asAlgebraHom (spechtBlockIdempotent F μ) v = v := by
      rw [← LinearMap.sum_apply, ← map_sum, sum_spechtBlockIdempotent_eq_one, map_one]; rfl
    rw [← hsum]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ ⟨v, rfl⟩

/-- The **Specht multiplicity** of `μ` in `ρ`, defined as
`finrank F (IntertwiningMap (spechtModule μ).ρ ρ)`. -/
noncomputable def spechtMult (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) : ℕ :=
  Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ ρ)

/-- Definitional unfolding of `TauCeti.spechtMult`. -/
theorem spechtMult_def (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) :
    spechtMult ρ μ = Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ ρ) := (rfl)

private noncomputable def intertwiningMapSpechtEquivIsotypic [NeZero (d.factorial : F)]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) :
    IntertwiningMap (spechtModule (R := F) μ).ρ (spechtIsotypicComponent ρ μ).toRepresentation
      ≃ₗ[F] IntertwiningMap (spechtModule (R := F) μ).ρ ρ where
  toFun f := (spechtIsotypicComponent ρ μ).subtype.comp f
  invFun f := f.codRestrict (spechtIsotypicComponent ρ μ) fun v ↦ by
    rw [Subrepresentation.mem_toSubmodule, mem_spechtIsotypicComponent_iff,
      ← f.apply_asAlgebraHom, asAlgebraHom_spechtBlockIdempotent_spechtModule_self,
      LinearMap.id_apply]
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ by
    simp only [IntertwiningMap.comp_apply, IntertwiningMap.coe_add, Pi.add_apply, map_add]
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ by
    simp only [IntertwiningMap.comp_apply, IntertwiningMap.coe_smul, Pi.smul_apply,
      RingHom.id_apply, map_smul]
  left_inv _ := DFunLike.ext _ _ fun _ ↦ Subtype.ext <| by
    rw [IntertwiningMap.codRestrict_apply_coe, IntertwiningMap.comp_apply,
      Subrepresentation.coe_subtype]
  right_inv _ := DFunLike.ext _ _ fun _ ↦ by
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
      IntertwiningMap.codRestrict_apply_coe]

private theorem isInternal_reindex {R M ι ι' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] [DecidableEq ι'] {A : ι → Submodule R M} (e : ι' ≃ ι)
    (h : DirectSum.IsInternal A) : DirectSum.IsInternal (fun i ↦ A (e i)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  exact ⟨h.1.comp e.injective, (Equiv.iSup_comp e (g := A)).trans h.2⟩

private theorem isInternal_finCons_of_isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hAB : IsCompl A B) {m : ℕ} {SB : Fin m → Submodule R B}
    (hSB : DirectSum.IsInternal SB) :
    DirectSum.IsInternal (Fin.cons A fun j : Fin m ↦ (SB j).map B.subtype) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hSB ⊢
  let Ff : Fin (m + 1) → Submodule R M := Fin.cons A fun j : Fin m ↦ (SB j).map B.subtype
  have hsupB : ⨆ j : Fin m, (SB j).map B.subtype = B := by
    rw [← Submodule.map_iSup, hSB.2, Submodule.map_top, Submodule.range_subtype]
  refine ⟨Fin.cases ?_ fun j ↦ ?_, le_antisymm le_top <| hAB.sup_eq_top ▸
    sup_le (le_iSup Ff 0) (hsupB.symm.le.trans (iSup_le fun j ↦ le_iSup Ff j.succ))⟩
  · exact hAB.disjoint.mono_right (iSup₂_le fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk; exact Submodule.map_subtype_le B (SB j))
  · rw [Fin.cons_succ, Submodule.disjoint_def]; intro x hx1 hx2
    have hsup_eq : (⨆ (k : Fin (m + 1)) (_ : k ≠ j.succ), Ff k) =
        A ⊔ (⨆ (r : Fin m) (_ : r ≠ j), (SB r).map B.subtype) :=
      le_antisymm (iSup₂_le fun k hk ↦ Fin.cases (fun _ ↦ le_sup_left) (fun r hr ↦ le_trans
        (le_iSup₂ (f := fun r (_ : r ≠ j) ↦ (SB r).map B.subtype) r
          (fun h ↦ hr (congrArg Fin.succ h))) le_sup_right) k hk)
        (sup_le (le_iSup₂ (f := fun k (_ : k ≠ j.succ) ↦ Ff k) 0 (Fin.succ_ne_zero j).symm)
          (iSup₂_le fun r hr ↦ le_iSup₂ (f := fun k (_ : k ≠ j.succ) ↦ Ff k) r.succ
            (fun h ↦ hr (Fin.succ_injective _ h))))
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp (hsup_eq ▸ hx2)
    have ha0 : a = 0 := Submodule.disjoint_def.mp hAB.disjoint a ha (by
      simpa [add_sub_cancel_right] using B.sub_mem (Submodule.map_subtype_le B (SB j) hx1)
        ((iSup₂_le fun r _ ↦ Submodule.map_subtype_le B (SB r)) hy))
    subst ha0; rw [zero_add] at hx1 ⊢; simp only [← Submodule.map_iSup] at hy
    obtain ⟨b₁, hb₁, hby₁⟩ := hx1; obtain ⟨b₂, hb₂, hby₂⟩ := hy
    obtain rfl : b₁ = b₂ := Subtype.ext (hby₁.trans hby₂.symm)
    exact hby₁.symm.trans (congrArg Subtype.val (Submodule.disjoint_def.mp (hSB.1 j) b₁ hb₁ hb₂))

private noncomputable def intertwiningMapProdOfIsComplEquiv {G W U : Type*} [Group G]
    [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
    {ρ : Representation F G W} {σ : Representation F G U}
    {A B : Subrepresentation σ} (hAB : IsCompl A B) :
    IntertwiningMap ρ σ ≃ₗ[F]
      IntertwiningMap ρ A.toRepresentation × IntertwiningMap ρ B.toRepresentation :=
  let eqProd := Subrepresentation.equivProdOfIsCompl hAB
  { toFun := fun f ↦
      ((IntertwiningMap.fst F _ _).comp (eqProd.toIntertwiningMap.comp f),
       (IntertwiningMap.snd F _ _).comp (eqProd.toIntertwiningMap.comp f))
    invFun := fun p ↦ eqProd.symm.toIntertwiningMap.comp (p.1.prod p.2)
    map_add' := fun _ _ ↦ Prod.ext (DFunLike.ext _ _ fun _ ↦ by simp [IntertwiningMap.comp_apply])
      (DFunLike.ext _ _ fun _ ↦ by simp [IntertwiningMap.comp_apply])
    map_smul' := fun _ _ ↦ Prod.ext (DFunLike.ext _ _ fun _ ↦ by simp [IntertwiningMap.comp_apply])
      (DFunLike.ext _ _ fun _ ↦ by simp [IntertwiningMap.comp_apply])
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ eqProd.symm_apply_apply _
    right_inv := fun p ↦ Prod.ext
      (DFunLike.ext _ _ fun x ↦ by
        change (eqProd (eqProd.symm (p.1 x, p.2 x))).1 = p.1 x; rw [eqProd.apply_symm_apply])
      (DFunLike.ext _ _ fun x ↦ by
        change (eqProd (eqProd.symm (p.1 x, p.2 x))).2 = p.2 x; rw [eqProd.apply_symm_apply]) }

private noncomputable def intertwiningMapCompEquiv {G W U₁ U₂ : Type*} [Group G]
    [AddCommGroup W] [Module F W] [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    {ρ : Representation F G W} {σ₁ : Representation F G U₁} {σ₂ : Representation F G U₂}
    (e : σ₁.Equiv σ₂) : IntertwiningMap ρ σ₁ ≃ₗ[F] IntertwiningMap ρ σ₂ where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ map_add e _ _
  map_smul' r _ := DFunLike.ext _ _ fun _ ↦ map_smul e r _
  left_inv _ := DFunLike.ext _ _ fun _ ↦ e.symm_apply_apply _
  right_inv _ := DFunLike.ext _ _ fun _ ↦ e.apply_symm_apply _

private def liftSubrepresentation {G U : Type*} [Group G] [AddCommGroup U] [Module F U]
    {σ : Representation F G U} (B : Subrepresentation σ)
    (T : Subrepresentation B.toRepresentation) : Subrepresentation σ where
  toSubmodule := T.toSubmodule.map B.toSubmodule.subtype
  apply_mem_toSubmodule := fun g _ ⟨b, hb, hbx⟩ ↦
    ⟨B.toRepresentation g b, T.apply_mem_toSubmodule g hb, by rw [← hbx]; rfl⟩

private noncomputable def equivLiftSubrepresentation {G U : Type*} [Group G] [AddCommGroup U]
    [Module F U] {σ : Representation F G U} (B : Subrepresentation σ)
    (T : Subrepresentation B.toRepresentation) :
    T.toRepresentation.Equiv (liftSubrepresentation B T).toRepresentation :=
  (B.subtype.comp T.subtype).equivOfRange
    (fun _ _ h ↦ Subtype.ext (Subtype.ext <| by
      simpa only [← IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply, Subrepresentation.toLinearMap_subtype,
        Submodule.coe_subtype] using h))
    (by ext u; simp [liftSubrepresentation, IntertwiningMap.comp_toLinearMap,
      Subrepresentation.toLinearMap_subtype])

private theorem isInternal_liftSubrepresentation_finCons {G U : Type*} [Group G]
    [AddCommGroup U] [Module F U] {σ : Representation F G U} {A B : Subrepresentation σ}
    (hAB : IsCompl A.toSubmodule B.toSubmodule) {m : ℕ}
    {SB : Fin m → Subrepresentation B.toRepresentation}
    (hSB : DirectSum.IsInternal (fun j ↦ (SB j).toSubmodule)) :
    DirectSum.IsInternal (fun k : Fin (m + 1) ↦
      (Fin.cons (α := fun _ ↦ Subrepresentation σ) A
        (fun j ↦ liftSubrepresentation B (SB j)) k).toSubmodule) := by
  rw [show (fun k : Fin (m + 1) ↦
      (Fin.cons (α := fun _ ↦ Subrepresentation σ) A
        (fun j ↦ liftSubrepresentation B (SB j)) k).toSubmodule) =
      Fin.cons A.toSubmodule (fun j ↦ (SB j).toSubmodule.map B.toSubmodule.subtype) from
    funext (Fin.cases rfl fun _ ↦ rfl)]
  exact isInternal_finCons_of_isCompl hAB hSB

private theorem isotypic_block_decomp_aux [NeZero (d.factorial : F)] (μ : d.Partition) :
    ∀ (n : ℕ) {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      (σ : Representation F (Equiv.Perm (Fin d)) U),
      Module.finrank F U = n →
      σ.asAlgebraHom (spechtBlockIdempotent F μ) = LinearMap.id →
      Module.finrank F U =
        Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ σ) *
          Module.finrank F (spechtModule (R := F) μ) ∧
      (∃ S : Fin (Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ σ)) →
          Subrepresentation σ,
        DirectSum.IsInternal (fun i ↦ (S i).toSubmodule) ∧
        ∀ i, (S i).toRepresentation.IsIrreducible ∧
          Nonempty ((S i).toRepresentation.Equiv (spechtModule (R := F) μ).ρ)) ∧
      ∀ H : Subgroup (Equiv.Perm (Fin d)),
        Module.finrank F (IntertwiningMap
          (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H)) σ) =
        Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ σ) *
          Module.finrank F (IntertwiningMap
            (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H))
            (spechtModule (R := F) μ).ρ) := by
  have _ : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) :=
    neZero_natCard_perm_of_neZero_factorial F d
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ _ _ σ hn hσ
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have _ : Subsingleton U := Module.finrank_zero_iff.mp hn
      have _ : Subsingleton (IntertwiningMap (spechtModule (R := F) μ).ρ σ) :=
        ⟨fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _⟩
      have hm : Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ σ) = 0 :=
        Module.finrank_zero_of_subsingleton
      refine ⟨by rw [hn, hm, zero_mul], ⟨fun i ↦ Fin.elim0 (hm ▸ i),
        ⟨fun _ _ _ ↦ DFinsupp.ext fun i ↦ Fin.elim0 (hm ▸ i),
          fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩, fun i ↦ Fin.elim0 (hm ▸ i)⟩, fun H ↦ by
        have _ : Subsingleton (IntertwiningMap
            (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H)) σ) :=
          ⟨fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _⟩
        rw [Module.finrank_zero_of_subsingleton, hm, zero_mul]⟩
    · have _ : Nontrivial U := Module.nontrivial_of_finrank_pos (hn.symm ▸ hpos)
      obtain ⟨A, hA⟩ := Representation.exists_isAtom σ
      have hAirr := Representation.isIrreducible_toRepresentation_of_isAtom hA
      obtain ⟨ν, ⟨eν⟩, -⟩ :=
        existsUnique_nonempty_equiv_spechtModule_of_neZero_factorial A.toRepresentation
      have hνμ : ν = μ := by
        by_contra hne
        have _ : Nontrivial A.toSubmodule := hAirr.nontrivial
        obtain ⟨a, ha⟩ := exists_ne (0 : A.toSubmodule)
        have h1 : A.toRepresentation.asAlgebraHom (spechtBlockIdempotent F μ) a = a :=
          Subtype.ext <| by
            rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply, hσ, LinearMap.id_apply]
        have h2 : eν (A.toRepresentation.asAlgebraHom (spechtBlockIdempotent F μ) a) = 0 := by
          rw [← Representation.Equiv.coe_toIntertwiningMap, eν.toIntertwiningMap.apply_asAlgebraHom,
            asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne F hne, LinearMap.zero_apply]
        exact ha (eν.injective ((h1 ▸ h2).trans (map_zero eν).symm))
      subst ν
      obtain ⟨B, hAB⟩ := exists_isCompl A
      have hApos := hAirr.finrank_pos
      have hsubAB := Subrepresentation.isCompl_toSubmodule.mpr hAB
      have hfin_add : Module.finrank F A.toSubmodule + Module.finrank F B.toSubmodule =
          Module.finrank F U := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq A.toSubmodule B.toSubmodule
        rw [hsubAB.sup_eq_top, hsubAB.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
        exact h.symm
      obtain ⟨hBdim, ⟨SB, hSB_int, hSB_irr⟩, hBinv⟩ :=
        ih (Module.finrank F B.toSubmodule) (by omega) B.toRepresentation rfl
          (LinearMap.ext fun _ ↦ Subtype.ext <| by
            rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply, hσ, LinearMap.id_apply]
            rfl)
      have hm_eq : Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ σ) =
          Module.finrank F (IntertwiningMap (spechtModule (R := F) μ).ρ
            B.toRepresentation) + 1 := by
        rw [(intertwiningMapProdOfIsComplEquiv (ρ := (spechtModule (R := F) μ).ρ) hAB).finrank_eq,
          Module.finrank_prod, (intertwiningMapCompEquiv eν).finrank_eq,
          finrank_intertwiningMap_spechtModule_self, add_comm]
      let S' := Fin.cons (α := fun _ ↦ Subrepresentation σ) A
        fun j ↦ liftSubrepresentation B (SB j)
      have hS'_irr : ∀ k, (S' k).toRepresentation.IsIrreducible ∧
          Nonempty ((S' k).toRepresentation.Equiv (spechtModule (R := F) μ).ρ) := fun k ↦
        Fin.cases ⟨hAirr, ⟨eν⟩⟩ (fun j ↦ by
          obtain ⟨hIrrJ, ⟨eJ⟩⟩ := hSB_irr j
          let eLift := equivLiftSubrepresentation B (SB j)
          exact ⟨Representation.isIrreducible_of_linearEquiv eLift.toLinearEquiv
              (fun g v ↦ eLift.toIntertwiningMap.isIntertwining _ _ g v) hIrrJ,
            ⟨eLift.symm.trans eJ⟩⟩) k
      refine ⟨by rw [← hfin_add, eν.toLinearEquiv.finrank_eq, hBdim, hm_eq, add_mul, one_mul,
          add_comm], ⟨fun i ↦ S' (finCongr hm_eq i), isInternal_reindex (finCongr hm_eq)
            (isInternal_liftSubrepresentation_finCons hsubAB hSB_int),
          fun i ↦ hS'_irr (finCongr hm_eq i)⟩, fun H ↦ by
          rw [(intertwiningMapProdOfIsComplEquiv hAB).finrank_eq, Module.finrank_prod,
            (intertwiningMapCompEquiv eν).finrank_eq, hBinv H, hm_eq, add_mul, one_mul, add_comm]⟩

private theorem asAlgebraHom_spechtBlockIdempotent_isotypic [NeZero (d.factorial : F)]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) :
    (spechtIsotypicComponent ρ μ).toRepresentation.asAlgebraHom
      (spechtBlockIdempotent F μ) = LinearMap.id := LinearMap.ext fun v ↦ Subtype.ext <| by
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
    (mem_spechtIsotypicComponent_iff ρ μ).mp v.property]; rfl

/-- **Dimension of a Specht isotypic component**: for finite-dimensional `ρ`,
`finrank F (spechtIsotypicComponent ρ μ) = spechtMult ρ μ * finrank F (spechtModule (R := F) μ)`. -/
theorem finrank_spechtIsotypicComponent [NeZero (d.factorial : F)] [FiniteDimensional F V]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) :
    Module.finrank F (spechtIsotypicComponent ρ μ).toSubmodule =
      spechtMult ρ μ * Module.finrank F (spechtModule (R := F) μ) := by
  rw [spechtMult_def, ← (intertwiningMapSpechtEquivIsotypic ρ μ).finrank_eq]
  exact (isotypic_block_decomp_aux μ _ (spechtIsotypicComponent ρ μ).toRepresentation rfl
    (asAlgebraHom_spechtBlockIdempotent_isotypic ρ μ)).1

/-- **Splitting of an isotypic component into irreducible copies**: `spechtIsotypicComponent ρ μ`
splits as an internal direct sum of `spechtMult ρ μ` copies of `spechtModule (R := F) μ`. -/
theorem exists_isInternal_spechtIsotypicComponent_copies [NeZero (d.factorial : F)]
    [FiniteDimensional F V] (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition) :
    ∃ (S : Fin (spechtMult ρ μ) →
        Subrepresentation (spechtIsotypicComponent ρ μ).toRepresentation),
      DirectSum.IsInternal (fun i ↦ (S i).toSubmodule) ∧
      ∀ i, (S i).toRepresentation.IsIrreducible ∧
        Nonempty ((S i).toRepresentation.Equiv (spechtModule (R := F) μ).ρ) := by
  obtain ⟨-, ⟨S, hS_int, hS_irr⟩, -⟩ :=
    isotypic_block_decomp_aux μ _ (spechtIsotypicComponent ρ μ).toRepresentation rfl
      (asAlgebraHom_spechtBlockIdempotent_isotypic ρ μ)
  have hm := (intertwiningMapSpechtEquivIsotypic ρ μ).finrank_eq
  exact ⟨fun i ↦ S (finCongr hm.symm i), isInternal_reindex (finCongr hm.symm) hS_int,
    fun i ↦ hS_irr (finCongr hm.symm i)⟩

/-- Evaluation of intertwining maps from an irreducible representation at any nonzero vector is
injective. -/
theorem eval_intertwiningMap_injective {G W : Type*} [Group G] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} [hIrr : ρ.IsIrreducible] {σ : Representation F G W}
    {x : V} (hx : x ≠ 0) :
    Function.Injective (fun φ : IntertwiningMap ρ σ ↦ φ x) := fun φ₁ φ₂ h ↦ by
  have hker : (φ₁ - φ₂).ker ≠ ⊥ := fun hbot ↦ hx <| by
    have hbot' : (φ₁ - φ₂).ker.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    exact (Submodule.mem_bot F).mp (hbot' ▸ LinearMap.mem_ker.mpr (sub_eq_zero.mpr h))
  have htop := (hIrr.eq_bot_or_eq_top (φ₁ - φ₂).ker).resolve_left hker
  exact sub_eq_zero.mp <| IntertwiningMap.ext (LinearMap.ext fun v ↦
    LinearMap.mem_ker.mp (show v ∈ (φ₁ - φ₂).ker.toSubmodule by rw [htop]; trivial))

end IsotypicComponents

/-- The multiplicity of `spechtModule (R := F) μ` in the left regular representation equals
`finrank F (spechtModule (R := F) μ)`. -/
@[simp]
theorem spechtMult_leftRegular (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    (μ : d.Partition) :
    spechtMult (Representation.leftRegular F (Equiv.Perm (Fin d))) μ =
      Module.finrank F (spechtModule (R := F) μ) := by
  have _ : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) :=
    neZero_natCard_perm_of_neZero_factorial F d
  rw [spechtMult_def, Representation.finrank_intertwiningMap_comm,
    (Representation.leftRegularMapEquiv (spechtModule (R := F) μ).ρ).finrank_eq]

/-- The `μ`-isotypic component of the left regular representation has dimension
`(finrank F (spechtModule (R := F) μ)) ^ 2`. -/
@[simp]
theorem finrank_spechtIsotypicComponent_leftRegular (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) :
    Module.finrank F
        (spechtIsotypicComponent (Representation.leftRegular F (Equiv.Perm (Fin d))) μ).toSubmodule
      = Module.finrank F (spechtModule (R := F) μ) ^ 2 := by
  rw [finrank_spechtIsotypicComponent, spechtMult_leftRegular, sq]

/-! ### Section 5: Frobenius reciprocity, fixed spaces, and Gassmann equivalence -/

section FrobeniusAndGassmann

/-- **Frobenius reciprocity for coset permutation representations**: intertwining maps
`R[G ⧸ H] → ρ` correspond linearly to `H`-invariant vectors of `ρ`. -/
noncomputable def intertwiningMapOfMulActionQuotientEquivInvariants {R G V : Type*} [CommRing R]
    [Group G] [AddCommGroup V] [Module R V] (H : Subgroup G) (ρ : Representation R G V) :
    IntertwiningMap (Representation.ofMulAction R G (G ⧸ H)) ρ ≃ₗ[R]
      Representation.invariants (ρ.comp H.subtype) where
  toFun f := ⟨f (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1),
    (Representation.mem_invariants _ _).mpr fun h ↦ by
      change ρ h.val (f (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1)) = _
      rw [← f.isIntertwining _ _ h.val (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1),
        Representation.ofMulAction_single,
        show h.val • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
            QuotientGroup.eq]; simp [h.property]]⟩
  invFun v :=
    { toLinearMap := (MonoidAlgebra.basis (G ⧸ H) R).constr R fun q ↦
        Quotient.liftOn' q (fun g ↦ ρ g v.val) fun g₁ g₂ hrel ↦ by
          have hv : ρ (g₁⁻¹ * g₂) v.val = v.val :=
            v.property ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
          exact (congrArg (ρ g₁) hv.symm).trans
            (by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left])
      isIntertwining' := fun g ↦ (MonoidAlgebra.basis (G ⧸ H) R).ext fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H x =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis,
            MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
            MulAction.Quotient.smul_coe, smul_eq_mul, ← MonoidAlgebra.basis_apply,
            Module.Basis.constr_basis]
          change ρ (g * x) v.val = ρ g (ρ x v.val); rw [map_mul, mul_apply_eq_comp] }
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := IntertwiningMap.ext <| (MonoidAlgebra.basis (G ⧸ H) R).ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H x =>
      change ((MonoidAlgebra.basis (G ⧸ H) R).constr R _)
        (MonoidAlgebra.basis (G ⧸ H) R (QuotientGroup.mk x)) =
        f (MonoidAlgebra.basis (G ⧸ H) R (QuotientGroup.mk x))
      rw [Module.Basis.constr_basis, MonoidAlgebra.basis_apply]
      change ρ x (f (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1)) = _
      rw [← f.isIntertwining _ _ x (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1),
        Representation.ofMulAction_single, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  right_inv v := Subtype.ext <| by
    change ((MonoidAlgebra.basis (G ⧸ H) R).constr R _)
      (MonoidAlgebra.basis (G ⧸ H) R (QuotientGroup.mk 1)) = v.val
    rw [Module.Basis.constr_basis]; change ρ 1 v.val = v.val; simp

@[simp, grind =]
theorem coe_intertwiningMapOfMulActionQuotientEquivInvariants_apply {R G V : Type*} [CommRing R]
    [Group G] [AddCommGroup V] [Module R V] (H : Subgroup G) (ρ : Representation R G V)
    (f : IntertwiningMap (Representation.ofMulAction R G (G ⧸ H)) ρ) :
    (intertwiningMapOfMulActionQuotientEquivInvariants H ρ f : V) =
      f (MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ H) 1) := (rfl)

@[simp, grind =]
theorem intertwiningMapOfMulActionQuotientEquivInvariants_symm_single {R G V : Type*} [CommRing R]
    [Group G] [AddCommGroup V] [Module R V] (H : Subgroup G) (ρ : Representation R G V)
    (v : Representation.invariants (ρ.comp H.subtype)) (g : G) :
    (intertwiningMapOfMulActionQuotientEquivInvariants H ρ).symm v
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ H) 1) =
      ρ g v.val := by
  change ((MonoidAlgebra.basis (G ⧸ H) R).constr R _)
    (MonoidAlgebra.basis (G ⧸ H) R (QuotientGroup.mk g)) = ρ g v.val
  rw [Module.Basis.constr_basis]; rfl

/-- **Fixed space and induced multiplicity**: for any finite-dimensional representation `ρ` of
`S_d` over `F` (`[NeZero (d.factorial : F)]`) and any `H ≤ S_d`,
`finrank F (invariants (ρ.comp H.subtype)) = finrank F (IntertwiningMap ρ F[S_d ⧸ H])`. -/
theorem finrank_invariants_eq_finrank_intertwiningMap_ofMulAction {F : Type*} [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (H : Subgroup (Equiv.Perm (Fin d))) :
    Module.finrank F (Representation.invariants (ρ.comp H.subtype)) =
      Module.finrank F (IntertwiningMap ρ
        (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H))) := by
  have _ : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) :=
    neZero_natCard_perm_of_neZero_factorial F d
  rw [← (intertwiningMapOfMulActionQuotientEquivInvariants H ρ).finrank_eq,
    Representation.finrank_intertwiningMap_comm]

/-- For `spechtModule (R := F) μ` (`[NeZero (d.factorial : F)]`), `finrank F (S^μ)^H` equals the
multiplicity of `S^μ` in `F[S_d ⧸ H]`. -/
theorem finrank_invariants_spechtModule_eq_spechtMult_ofMulAction (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) (H : Subgroup (Equiv.Perm (Fin d))) :
    Module.finrank F (Representation.invariants ((spechtModule (R := F) μ).ρ.comp H.subtype)) =
      spechtMult (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H))
        μ :=
  finrank_invariants_eq_finrank_intertwiningMap_ofMulAction (spechtModule (R := F) μ).ρ H

/-- **Isotypic decomposition of `H`-invariants**: `M^H` splits as the internal direct sum of its
intersections with the Specht isotypic components. -/
theorem isInternal_invariants_spechtIsotypicComponent {F : Type*} [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (H : Subgroup (Equiv.Perm (Fin d))) :
    DirectSum.IsInternal (fun μ : d.Partition ↦
      (spechtIsotypicComponent ρ μ).toSubmodule.comap
        (Representation.invariants (ρ.comp H.subtype)).subtype) := by
  classical
  have hind := isInternal_spechtIsotypicComponent ρ
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hind ⊢
  refine ⟨fun μ ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ Subtype.ext ?_,
    eq_top_iff.mpr fun v _ ↦ ?_⟩
  · have hle : (⨆ (ν : d.Partition) (_ : ν ≠ μ), (spechtIsotypicComponent ρ ν).toSubmodule.comap
          (Representation.invariants (ρ.comp H.subtype)).subtype).map
        (Representation.invariants (ρ.comp H.subtype)).subtype ≤
        ⨆ (ν : d.Partition) (_ : ν ≠ μ), (spechtIsotypicComponent ρ ν).toSubmodule := by
      simp only [Submodule.map_iSup]; exact iSup₂_mono fun _ _ ↦ Submodule.map_comap_le _ _
    exact Submodule.disjoint_def.mp (hind.1 μ) x.val hx (hle (Submodule.mem_map_of_mem hx'))
  · have hmem : ∀ μ : d.Partition, ρ.asAlgebraHom (spechtBlockIdempotent F μ) v.val ∈
        Representation.invariants (ρ.comp H.subtype) := fun μ ↦
      (Representation.mem_invariants _ _).mpr fun h ↦ by
        have hact := LinearMap.congr_fun (congrArg ρ.asAlgebraHom
          (Subalgebra.mem_center_iff.mp (spechtBlockIdempotent_mem_center F μ)
            (MonoidAlgebra.single h.val 1))) v.val
        simp only [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one] at hact
        exact hact.trans (congrArg (ρ.asAlgebraHom (spechtBlockIdempotent F μ)) (v.property h))
    have hsum : ∑ μ : d.Partition, (⟨ρ.asAlgebraHom (spechtBlockIdempotent F μ) v.val, hmem μ⟩ :
        Representation.invariants (ρ.comp H.subtype)) = v := Subtype.ext <| by
      rw [Submodule.coe_sum, ← LinearMap.sum_apply, ← map_sum, sum_spechtBlockIdempotent_eq_one,
        map_one]; rfl
    rw [← hsum]; exact Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ ⟨v.val, rfl⟩

/-- **Dimension of `H`-invariants of an isotypic component**:
`finrank F (spechtIsotypicComponent ρ μ)^H = spechtMult ρ μ * finrank F (S^μ)^H`. -/
theorem finrank_invariants_spechtIsotypicComponent {F : Type*} [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F (Equiv.Perm (Fin d)) V) (μ : d.Partition)
    (H : Subgroup (Equiv.Perm (Fin d))) :
    Module.finrank F (Representation.invariants
        ((spechtIsotypicComponent ρ μ).toRepresentation.comp H.subtype)) =
      spechtMult ρ μ *
        Module.finrank F
          (Representation.invariants ((spechtModule (R := F) μ).ρ.comp H.subtype)) := by
  rw [← (intertwiningMapOfMulActionQuotientEquivInvariants H _).finrank_eq,
    ← (intertwiningMapOfMulActionQuotientEquivInvariants H _).finrank_eq,
    spechtMult_def, ← (intertwiningMapSpechtEquivIsotypic ρ μ).finrank_eq]
  exact (isotypic_block_decomp_aux μ _ (spechtIsotypicComponent ρ μ).toRepresentation rfl
    (asAlgebraHom_spechtBlockIdempotent_isotypic ρ μ)).2.2 H

private theorem exists_fin_linearIndependent_comp {F ι V : Type*} [Field F] [Finite ι]
    [AddCommGroup V] [Module F V] (f : ι → V) :
    ∃ c : Fin (Module.finrank F (Submodule.span F (Set.range f))) → ι,
      LinearIndependent F (f ∘ c) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range f)
  let _ : Fintype s := ((Set.finite_range _).subset hs_sub).fintype
  have hs_card : Fintype.card s = Module.finrank F (Submodule.span F (Set.range f)) := by
    have hfr := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span] at hfr; exact hfr.symm
  let e := (Fintype.equivFinOfCardEq hs_card).symm
  choose c hc using fun a ↦ hs_sub (e a).property
  exact ⟨c, (show f ∘ c = (fun x : s ↦ (x : V)) ∘ e from funext hc) ▸ hs_li.comp e e.injective⟩

private theorem rank_map_intCast_le {ι : Type*} [Finite ι] (F : Type*) [Field F]
    (M : Matrix ι ι ℤ) :
    (M.map (Int.castRingHom F)).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let MF := M.map (Int.castRingHom F); let MQ := M.map (Int.castRingHom ℚ)
  obtain ⟨c, hcol_li⟩ := exists_fin_linearIndependent_comp (F := F) MF.col
  have hB_rank : (MF.submatrix id c).rank = MF.rank := by
    rw [← Matrix.finrank_span_range_col (MF.submatrix id c),
      show (MF.submatrix id c).col = MF.col ∘ c from rfl,
      finrank_span_eq_card hcol_li, Fintype.card_fin, ← Matrix.finrank_span_range_col MF]
  obtain ⟨r', hrow_li'⟩ := exists_fin_linearIndependent_comp (F := F) (MF.submatrix id c).row
  have hcard : Module.finrank F (Submodule.span F (Set.range (MF.submatrix id c).row)) =
      Module.finrank F (Submodule.span F (Set.range MF.col)) := by
    rw [Matrix.finrank_span_range_row, hB_rank, ← Matrix.finrank_span_range_col MF]
  let r := r' ∘ finCongr hcard.symm
  have hdetF : (MF.submatrix r c).det ≠ 0 := isUnit_iff_ne_zero.mp <|
    (Matrix.isUnit_iff_isUnit_det _).mp <| Matrix.linearIndependent_row_iff_isUnit.mp <|
      hrow_li'.comp (finCongr hcard.symm) (finCongr hcard.symm).injective
  have hdetQ : (MQ.submatrix r c).det ≠ 0 := by
    rw [show (MQ.submatrix r c).det = ((M.submatrix r c).det : ℚ) from
      (RingHom.map_det_submatrix (Int.castRingHom ℚ) M r c).symm]
    exact Int.cast_ne_zero.mpr fun h0 ↦ hdetF <| by
      have h := (RingHom.map_det_submatrix (Int.castRingHom F) M r c).symm
      rw [h0, map_zero] at h
      exact h
  calc MF.rank = Fintype.card (Fin (Module.finrank F (Submodule.span F (Set.range MF.col)))) := by
        rw [Fintype.card_fin, Matrix.finrank_span_range_col]
    _ = (MQ.submatrix r c).rank := (Matrix.rank_of_det_ne_zero hdetQ).symm
    _ ≤ MQ.rank := Matrix.rank_submatrix_le MQ r c

private theorem ofMulAction_block_rank_pair (K : Type*) [Field K] {d : ℕ} [NeZero (d.factorial : K)]
    {X : Type*} [Fintype X] [DecidableEq X] [MulAction (Equiv.Perm (Fin d)) X] (μ : d.Partition) :
    let A : Matrix X X ℤ :=
      LinearMap.toMatrix (MonoidAlgebra.basis X ℤ) (MonoidAlgebra.basis X ℤ)
        ((Representation.ofMulAction ℤ (Equiv.Perm (Fin d)) X).asAlgebraHom (spechtBlockSumInt μ))
    let B : Matrix X X ℤ := (d.factorial : ℤ) • (1 : Matrix X X ℤ) - A
    (A.map (Int.castRingHom K)).rank =
        Module.finrank K
          (spechtIsotypicComponent (Representation.ofMulAction K (Equiv.Perm (Fin d)) X)
            μ).toSubmodule ∧
      (A.map (Int.castRingHom K)).rank + (B.map (Int.castRingHom K)).rank = Fintype.card X := by
  intro A B
  have hfac : (d.factorial : K) ≠ 0 := NeZero.ne _
  let bK := MonoidAlgebra.basis X K
  let P : Module.End K (MonoidAlgebra K X) :=
    (Representation.ofMulAction K (Equiv.Perm (Fin d)) X).asAlgebraHom (spechtBlockIdempotent K μ)
  have hA_eq : A.map (Int.castRingHom K) = LinearMap.toMatrix bK bK ((d.factorial : K) • P) := by
    ext x y
    have hcoeff := congrArg (fun v : MonoidAlgebra K X ↦ v.coeff x)
      (map_intCast_asAlgebraHom_ofMulAction K (spechtBlockSumInt μ) (MonoidAlgebra.single y 1))
    rw [MonoidAlgebra.coeff_map, MonoidAlgebra.map_single,
      show MonoidAlgebra.mapRingHom _ (Int.castRingHom K) (spechtBlockSumInt μ) =
        (d.factorial : K) • spechtBlockIdempotent K μ by
        rw [spechtBlockIdempotent_eq_smul_mapRingHom, smul_smul, mul_inv_cancel₀ hfac, one_smul],
      map_smul, LinearMap.smul_apply] at hcoeff
    simpa [A, P, bK, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
      MonoidAlgebra.basis_repr, Int.coe_castRingHom] using hcoeff
  have hB_eq : B.map (Int.castRingHom K) =
      LinearMap.toMatrix bK bK ((d.factorial : K) • (LinearMap.id - P)) := by
    rw [smul_sub, map_sub, map_smul, LinearMap.toMatrix_id, ← hA_eq]; ext x y
    simp only [B, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Int.coe_castRingHom]; split_ifs <;> simp
  have hrank (T : Module.End K (MonoidAlgebra K X)) :
      (LinearMap.toMatrix bK bK ((d.factorial : K) • T)).rank =
        Module.finrank K (LinearMap.range T) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ bK bK, Matrix.toLin_toMatrix,
      le_antisymm (LinearMap.range_smul_le_range _ _) (by
        convert LinearMap.range_smul_le_range ((d.factorial : K) • T) (d.factorial : K)⁻¹
        rw [smul_smul, inv_mul_cancel₀ hfac, one_smul])]
  have hP_idem : P ∘ₗ P = P := by
    change P * P = P; rw [← map_mul, spechtBlockIdempotent_mul_self]
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.range (LinearMap.id - P)) :=
    ⟨Submodule.disjoint_def.mpr fun x ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      have h1 : P x = x := by rw [← hu, ← LinearMap.comp_apply, hP_idem]
      rw [← h1, ← hv]; simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      rw [← LinearMap.comp_apply, hP_idem, sub_self],
     codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦
      Submodule.mem_sup.mpr ⟨P x, ⟨x, rfl⟩, x - P x, ⟨x, rfl⟩, add_sub_cancel _ _⟩)⟩
  refine ⟨by rw [hA_eq, hrank]; rfl, ?_⟩
  rw [hA_eq, hB_eq, hrank, hrank]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P)
    (LinearMap.range (LinearMap.id - P))
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_eq_card_basis bK] at h
  exact h.symm

private theorem finrank_spechtIsotypicComponent_ofMulAction_eq_rat (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {X : Type*} [Finite X] [MulAction (Equiv.Perm (Fin d)) X]
    (μ : d.Partition) :
    Module.finrank F
        (spechtIsotypicComponent (Representation.ofMulAction F (Equiv.Perm (Fin d)) X)
          μ).toSubmodule =
      Module.finrank ℚ
        (spechtIsotypicComponent (Representation.ofMulAction ℚ (Equiv.Perm (Fin d)) X)
          μ).toSubmodule := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'⟩
  obtain ⟨hF1, hF2⟩ := ofMulAction_block_rank_pair F (X := X) μ
  obtain ⟨hQ1, hQ2⟩ := ofMulAction_block_rank_pair ℚ (X := X) μ
  set A : Matrix X X ℤ := LinearMap.toMatrix (MonoidAlgebra.basis X ℤ) (MonoidAlgebra.basis X ℤ)
    ((Representation.ofMulAction ℤ (Equiv.Perm (Fin d)) X).asAlgebraHom (spechtBlockSumInt μ))
  have hleA := rank_map_intCast_le F A
  have hleB := rank_map_intCast_le F ((d.factorial : ℤ) • (1 : Matrix X X ℤ) - A)
  omega

/-- Over any field `F` with `[NeZero (d.factorial : F)]`, `finrank F (spechtModule (R := F) μ)`
equals its rational dimension `finrank ℚ (spechtModule (R := ℚ) μ)`. -/
theorem finrank_spechtModule_eq_rat (F : Type*) [Field F] {d : ℕ} [NeZero (d.factorial : F)]
    (μ : d.Partition) :
    Module.finrank F (spechtModule (R := F) μ) = Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'⟩
  have hsq : Module.finrank F (spechtModule (R := F) μ) ^ 2 =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
    simpa [Representation.leftRegular, finrank_spechtIsotypicComponent_leftRegular] using
      finrank_spechtIsotypicComponent_ofMulAction_eq_rat F (X := Equiv.Perm (Fin d)) μ
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hsq

/-- **Characteristic invariance of fixed-space dimensions**: for any field `F` with
`[NeZero (d.factorial : F)]`, any `μ : d.Partition`, and any `H ≤ S_d`,
`finrank F (S^μ_F)^H = finrank ℚ (S^μ_ℚ)^H`. -/
theorem finrank_invariants_spechtModule_eq_rat (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] (μ : d.Partition) (H : Subgroup (Equiv.Perm (Fin d))) :
    Module.finrank F (Representation.invariants ((spechtModule (R := F) μ).ρ.comp H.subtype)) =
      Module.finrank ℚ
        (Representation.invariants ((spechtModule (R := ℚ) μ).ρ.comp H.subtype)) := by
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'⟩
  have hiso :=
    finrank_spechtIsotypicComponent_ofMulAction_eq_rat F (X := Equiv.Perm (Fin d) ⧸ H) μ
  rw [finrank_spechtIsotypicComponent, finrank_spechtIsotypicComponent,
    finrank_spechtModule_eq_rat F μ,
    ← finrank_invariants_spechtModule_eq_spechtMult_ofMulAction F μ H,
    ← finrank_invariants_spechtModule_eq_spechtMult_ofMulAction ℚ μ H] at hiso
  exact Nat.eq_of_mul_eq_mul_right (finrank_spechtModule_pos (R := ℚ) μ) hiso

/-- **Gassmann invariance of Specht multiplicities over arbitrary semisimple fields**: if
`H₁.AlmostConjugate H₂`, then `spechtMult F[S_d ⧸ H₁] μ = spechtMult F[S_d ⧸ H₂] μ` for any field
`F` with `[NeZero (d.factorial : F)]`. -/
theorem spechtMult_ofMulAction_eq_of_almostConjugate (F : Type*) [Field F] {d : ℕ}
    [NeZero (d.factorial : F)] {H₁ H₂ : Subgroup (Equiv.Perm (Fin d))}
    (h : H₁.AlmostConjugate H₂) (μ : d.Partition) :
    spechtMult (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H₁)) μ =
      spechtMult (Representation.ofMulAction F (Equiv.Perm (Fin d)) (Equiv.Perm (Fin d) ⧸ H₂))
        μ := by
  rw [← finrank_invariants_spechtModule_eq_spechtMult_ofMulAction,
    ← finrank_invariants_spechtModule_eq_spechtMult_ofMulAction,
    finrank_invariants_spechtModule_eq_rat F, finrank_invariants_spechtModule_eq_rat F]
  exact h.finrank_invariants_eq (spechtModule (R := ℚ) μ).ρ

end FrobeniusAndGassmann

/-! ### Section 6: Nontrivial witnesses at `d = 3` over `ℚ`, `ZMod 5`, and `ZMod 3` -/

section Witnesses

/-- Active witness at `d = 3` over `ℚ`: the Specht block idempotent of `(3)` is nonzero and its
isotypic component in the left regular representation has dimension `1`. -/
theorem spechtBlockIdempotent_witness_rat_three :
    spechtBlockIdempotent ℚ (Nat.Partition.indiscrete 3) ≠ 0 ∧
    Module.finrank ℚ
      (spechtIsotypicComponent (Representation.leftRegular ℚ (Equiv.Perm (Fin 3)))
        (Nat.Partition.indiscrete 3)).toSubmodule = 1 := by
  have _ : NeZero ((3 : ℕ).factorial : ℚ) := ⟨by norm_num⟩
  exact ⟨spechtBlockIdempotent_ne_zero ℚ _, by
    rw [finrank_spechtIsotypicComponent_leftRegular, finrank_spechtModule_eq_rat,
      finrank_spechtModule_indiscrete, one_pow]⟩

/-- Active modular-semisimple witness at `d = 3` over `ZMod 5` (characteristic `5 > 3`):
`NeZero (3! : ZMod 5)`, the Specht block idempotent for `(2, 1)` is nonzero, and its isotypic
component in the left regular representation of `S_3` over `ZMod 5` has dimension `2² = 4`. -/
theorem spechtBlockIdempotent_witness_zmod5_three :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    NeZero ((3 : ℕ).factorial : ZMod 5) ∧
    spechtBlockIdempotent (ZMod 5) (TauCeti.Nat.Partition.singletonSecondRow 1) ≠ 0 ∧
    Module.finrank (ZMod 5)
      (spechtIsotypicComponent (Representation.leftRegular (ZMod 5) (Equiv.Perm (Fin 3)))
        (TauCeti.Nat.Partition.singletonSecondRow 1)).toSubmodule = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : NeZero ((3 : ℕ).factorial : ZMod 5) := by
    rw [neZero_factorial_iff_ringChar_eq_zero_or_lt, ZMod.ringChar_zmod_n]; omega
  exact ⟨hne, spechtBlockIdempotent_ne_zero (ZMod 5) _, by
    rw [finrank_spechtIsotypicComponent_leftRegular, finrank_spechtModule_eq_rat,
      finrank_spechtModule_singletonSecondRow]; norm_num⟩

/-- Negative characteristic witness at `d = 3` over `ZMod 3`: `3!` vanishes in `ZMod 3`. -/
theorem not_neZero_factorial_zmod3_three :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ NeZero ((3 : ℕ).factorial : ZMod 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; change ¬ NeZero ((3 : ℕ).factorial : ZMod 3)
  rw [neZero_factorial_iff_ringChar_eq_zero_or_lt, ZMod.ringChar_zmod_n]; omega

end Witnesses

end TauCeti
