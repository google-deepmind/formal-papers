/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldCompat
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldNorm
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.GroupTheory.Index.NSmul

/-!
# S-Ideles, S-Units, Moving Lemma, and Norm Index Infrastructure for Global Function Fields

This module develops the global idelic and divisor-theoretic support infrastructure needed for
both the Artin-Schreier (`char F`) and Kummer (`ℓ ≠ char F`) prime-degree existence theorems for
global function fields over finite fields:

1. Coordinate units `ideleCoordUnit`, `S`-ideles `ffSIdeleSubgroup`, `S`-units `ffSUnitSubgroup`,
   and the idele divisor map `ideleDivisor`.
2. Open-neighborhood extraction avoiding a finite set of unramified places
   `exists_open_nhd_disjoint`.
3. Divisor moving lemma `exists_finset_disjoint_sup_eq_top` giving `S` disjoint from `T` with
   `I_S ⊔ Fˣ = 𝔸_Fˣ`.
4. Generic idele-class index formula `index_map_mk_mul_relIndex_sUnit` and Dirichlet's `S`-unit
   power index formula `relIndex_pow_ffSUnitSubgroup` (with char-`p` and roots-of-unity
   corollaries).
5. Separable-reduction unramifiedness criterion `isUnramified_of_separable_reduction`,
   local-to-global idele norm membership `mem_range_ffIdeleNorm_of_local_norms`, exact norm index
   `index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian`, and norm-subgroup intersection over
   finite composita `range_ffIdeleClassNorm_biSup_eq_biInf`.
-/

public section

noncomputable section

open Filter Topology Polynomial TauCeti.AlgebraicGeometry
open scoped RestrictedProduct BigOperators IntermediateField WithZero

namespace TauCeti.FunctionField

open TauCeti.ClassFieldTheory

/-! ### 1. Coordinate units, `S`-ideles, `S`-units, and idele divisors -/

section SIdelesAndSUnits

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Every coordinate of a global idele is nonzero. -/
theorem idele_val_ne_zero (z : FunctionFieldIdeleGroup k F) (P : Place k F) :
    z.val P ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) z.val_inv)

/-- Projection of a global idele onto its `P`-th completion unit coordinate. -/
@[expose] def ideleCoordUnit (P : Place k F) : FunctionFieldIdeleGroup k F →* P.Completionˣ where
  toFun z := Units.mk0 (z.val P) (idele_val_ne_zero z P)
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp]
theorem ideleCoordUnit_val (P : Place k F) (z : FunctionFieldIdeleGroup k F) :
    (ideleCoordUnit P z : P.Completion) = z.val P := rfl

@[simp]
theorem ideleCoordUnit_ofPlaceCompletionUnits_same (P : Place k F) (u : P.Completionˣ) :
    ideleCoordUnit P (ofPlaceCompletionUnits P u) = u :=
  Units.ext (ofPlaceCompletionUnits_val_same P u)

theorem ideleCoordUnit_ofPlaceCompletionUnits_of_ne {P Q : Place k F} (hQP : Q ≠ P)
    (u : P.Completionˣ) :
    ideleCoordUnit Q (ofPlaceCompletionUnits P u) = 1 :=
  Units.ext (ofPlaceCompletionUnits_val_of_ne hQP u)

/-- Subgroup `I_S` of global ideles that are local units at every place outside `S`. -/
@[expose] def ffSIdeleSubgroup (S : Finset (Place k F)) :
    Subgroup (FunctionFieldIdeleGroup k F) where
  carrier := {x | ∀ P ∉ S, P.completionPlace.ord (x.val P) = 0}
  one_mem' P _ := P.completionPlace.ord_one
  mul_mem' {x y} hx hy P hP := by
    rw [Units.val_mul, RestrictedProduct.mul_apply,
      P.completionPlace.ord_mul (idele_val_ne_zero x P) (idele_val_ne_zero y P),
      hx P hP, hy P hP, add_zero]
  inv_mem' {x} hx P hP := by
    have hmul : x.val P * (x⁻¹).val P = 1 :=
      congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) x.val_inv
    have hsum : P.completionPlace.ord (x.val P) + P.completionPlace.ord ((x⁻¹).val P) = 0 := by
      rw [← P.completionPlace.ord_mul (idele_val_ne_zero x P) (idele_val_ne_zero x⁻¹ P),
        hmul, P.completionPlace.ord_one]
    have := hx P hP
    omega

@[simp]
theorem mem_ffSIdeleSubgroup_iff {S : Finset (Place k F)} {x : FunctionFieldIdeleGroup k F} :
    x ∈ ffSIdeleSubgroup S ↔ ∀ P ∉ S, P.completionPlace.ord (x.val P) = 0 := Iff.rfl

/-- Subgroup `U_S` of `S`-units of `Fˣ`: nonzero functions with order `0` outside `S`. -/
@[expose] def ffSUnitSubgroup (S : Finset (Place k F)) : Subgroup Fˣ where
  carrier := {a | ∀ P ∉ S, P.ord (a : F) = 0}
  one_mem' P _ := P.ord_one
  mul_mem' {a b} ha hb P hP := by
    rw [Units.val_mul, P.ord_mul a.ne_zero b.ne_zero, ha P hP, hb P hP, add_zero]
  inv_mem' {a} ha P hP := by
    rw [Units.val_inv_eq_inv_val, P.ord_inv, ha P hP, neg_zero]

@[simp]
theorem mem_ffSUnitSubgroup_iff {S : Finset (Place k F)} {a : Fˣ} :
    a ∈ ffSUnitSubgroup S ↔ ∀ P ∉ S, P.ord (a : F) = 0 := Iff.rfl

theorem principalIdele_mem_ffSIdeleSubgroup_iff (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (a : Fˣ) :
    functionFieldPrincipalIdeleHom hF a ∈ ffSIdeleSubgroup S ↔ a ∈ ffSUnitSubgroup S := by
  simp only [mem_ffSIdeleSubgroup_iff, mem_ffSUnitSubgroup_iff,
    functionFieldPrincipalIdeleHom_val_apply, Place.ord_completionEmbedding]

theorem functionFieldPrincipalIdeleHom_injective (hF : IsFunctionField k F) :
    Function.Injective (functionFieldPrincipalIdeleHom hF) := by
  obtain ⟨P⟩ := Place.nonempty hF
  intro a b hab
  have hcoord : (functionFieldPrincipalIdeleHom hF a).val P =
      (functionFieldPrincipalIdeleHom hF b).val P :=
    congrArg (fun z : FunctionFieldIdeleGroup k F ↦ z.val P) hab
  simp only [functionFieldPrincipalIdeleHom_val_apply] at hcoord
  exact Units.ext (P.completionEmbedding.injective hcoord)

/-- Every global idele has nonzero local order at only finitely many places. -/
theorem hasFiniteSupport_completionOrd (z : FunctionFieldIdeleGroup k F) :
    (Function.support fun P : Place k F ↦ P.completionPlace.ord (z.val P)).Finite := by
  refine (z.val.property.and (z⁻¹).val.property).subset fun P hP ⟨hz1, hz2⟩ ↦ hP ?_
  have h1 : 0 ≤ P.completionPlace.ord (z.val P) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hz1
  have h2 : 0 ≤ P.completionPlace.ord ((z⁻¹).val P) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hz2
  have hmul : z.val P * (z⁻¹).val P = 1 :=
    congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) z.val_inv
  have hsum : P.completionPlace.ord (z.val P) + P.completionPlace.ord ((z⁻¹).val P) = 0 := by
    rw [← P.completionPlace.ord_mul (idele_val_ne_zero z P) (idele_val_ne_zero z⁻¹ P),
      hmul, P.completionPlace.ord_one]
  dsimp only
  omega

/-- The Weil divisor `∑_P ord_P(z_P) · P` attached to a global idele `z`. -/
@[expose] def ideleDivisor (z : FunctionFieldIdeleGroup k F) : Divisor k F :=
  ∑ P ∈ (hasFiniteSupport_completionOrd z).toFinset,
    P.completionPlace.ord (z.val P) • WeilDivisor.ofPoint P

theorem ideleDivisor_def (z : FunctionFieldIdeleGroup k F) :
    ideleDivisor z = ∑ P ∈ (hasFiniteSupport_completionOrd z).toFinset,
      P.completionPlace.ord (z.val P) • WeilDivisor.ofPoint P := rfl

private theorem coeff_finset_sum_zsmul_ofPoint (s : Finset (Place k F)) (f : Place k F → ℤ)
    (P : Place k F) :
    (∑ Q ∈ s, f Q • WeilDivisor.ofPoint Q).coeff P =
      let _ := Classical.decEq (Place k F)
      if P ∈ s then f P else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert Q t hQt ih =>
    rw [Finset.sum_insert hQt, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ih]
    by_cases hPQ : P = Q
    · subst hPQ
      simp [WeilDivisor.coeff_ofPoint_self, hQt]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hPQ, Finset.mem_insert, hPQ]

@[simp]
theorem coeff_ideleDivisor (z : FunctionFieldIdeleGroup k F) (P : Place k F) :
    (ideleDivisor z).coeff P = P.completionPlace.ord (z.val P) := by
  classical
  rw [ideleDivisor_def, coeff_finset_sum_zsmul_ofPoint]
  split_ifs with hP
  · rfl
  · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hP
    exact hP.symm

@[simp]
theorem ideleDivisor_one : ideleDivisor (1 : FunctionFieldIdeleGroup k F) = 0 := by
  ext P; simp [WeilDivisor.coeff_zero]

@[simp]
theorem ideleDivisor_mul (x y : FunctionFieldIdeleGroup k F) :
    ideleDivisor (x * y) = ideleDivisor x + ideleDivisor y := by
  ext P
  rw [coeff_ideleDivisor, WeilDivisor.coeff_add, coeff_ideleDivisor, coeff_ideleDivisor,
    Units.val_mul, RestrictedProduct.mul_apply,
    P.completionPlace.ord_mul (idele_val_ne_zero x P) (idele_val_ne_zero y P)]

@[simp]
theorem ideleDivisor_inv (x : FunctionFieldIdeleGroup k F) :
    ideleDivisor x⁻¹ = -ideleDivisor x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ideleDivisor_mul, inv_mul_cancel, ideleDivisor_one]

@[simp]
theorem ideleDivisor_principal (hF : IsFunctionField k F) (a : Fˣ) :
    ideleDivisor (functionFieldPrincipalIdeleHom hF a) = Divisor.principal hF a := by
  ext P
  rw [coeff_ideleDivisor, Divisor.coeff_principal, functionFieldPrincipalIdeleHom_val_apply,
    Place.ord_completionEmbedding]

theorem mem_ffSIdeleSubgroup_iff_support_ideleDivisor {S : Finset (Place k F)}
    {x : FunctionFieldIdeleGroup k F} :
    x ∈ ffSIdeleSubgroup S ↔ (ideleDivisor x).support ⊆ S := by
  rw [mem_ffSIdeleSubgroup_iff, Finset.subset_iff]
  constructor
  · intro hx P hP
    rw [WeilDivisor.mem_support_iff, coeff_ideleDivisor] at hP
    by_contra hPS
    exact hP (hx P hPS)
  · intro hsub P hPS
    by_contra hne
    exact hPS (hsub (WeilDivisor.mem_support_iff.mpr (by rwa [coeff_ideleDivisor])))

end SIdelesAndSUnits

/-! ### 2. Open neighborhoods of `1` avoiding a finite set of unramified places -/

section OpenNeighborhood

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem isOpen_completionIntegers (P : Place k F) :
    IsOpen (P.completionPlace.integers : Set P.Completion) := by
  convert Valued.isOpen_valuationSubring P.Completion
  ext x
  simp [Place.mem_integers_iff, Valuation.mem_valuationSubring_iff]

private theorem ord_eq_zero_of_sub_one_mem_filtration {P : Place k F} {m : ℕ} (hm : 1 ≤ m)
    {z : P.Completion} (hz : z - 1 ∈ P.completionPlace.filtration (m : ℤ)) :
    P.completionPlace.ord z = 0 := by
  have hz1 : z - 1 ∈ P.completionPlace.filtration 1 :=
    P.completionPlace.filtration_antitone (Int.ofNat_le.mpr hm) hz
  have hvlt : P.completionPlace.valuation (z - 1) < 1 :=
    P.completionPlace.mem_filtration_one_iff.mp hz1
  have hvz : P.completionPlace.valuation z = 1 := by
    have hadd : z = 1 + (z - 1) := by ring
    rw [hadd, P.completionPlace.valuation.map_one_add_of_lt hvlt]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hvz
  have h := P.completionPlace.valuation_eq_exp_neg_ord hz0
  rw [hvz, ← WithZero.exp_zero] at h
  have h0 := WithZero.exp_injective h
  omega

private theorem inv_sub_one_mem_filtration_of_sub_one_mem_filtration {P : Place k F} {m : ℕ}
    (hm : 1 ≤ m) {z : P.Completion} (hz : z - 1 ∈ P.completionPlace.filtration (m : ℤ)) :
    z⁻¹ - 1 ∈ P.completionPlace.filtration (m : ℤ) := by
  have hordz : P.completionPlace.ord z = 0 := ord_eq_zero_of_sub_one_mem_filtration hm hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hz1 : (-1 : P.Completion) ∈ P.completionPlace.filtration 1 := by
      simpa using P.completionPlace.filtration_antitone (Int.ofNat_le.mpr hm) hz
    have hlt := P.completionPlace.mem_filtration_one_iff.mp hz1
    simp at hlt
  have hEq : z⁻¹ - 1 = (-z⁻¹) * (z - 1) := by field_simp; ring
  rcases eq_or_ne (z - 1) 0 with h0 | hne
  · rw [hEq, h0, mul_zero]; exact zero_mem _
  · have hne_inv : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz0)
    rw [P.completionPlace.mem_filtration_iff_le_ord (by rw [hEq]; exact mul_ne_zero hne_inv hne),
      hEq, P.completionPlace.ord_mul hne_inv hne, P.completionPlace.ord_neg,
      P.completionPlace.ord_inv, hordz, neg_zero, zero_add]
    exact (P.completionPlace.mem_filtration_iff_le_ord hne).mp hz

private theorem exists_filtration_subset_nhd_one (P : Place k F)
    {U : Set P.completionPlace.integers} (hU : U ∈ 𝓝 (1 : P.completionPlace.integers)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ z : P.Completion,
      z - 1 ∈ P.completionPlace.filtration (m : ℤ) →
      ∃ hz : z ∈ P.completionPlace.integers,
        (⟨z, hz⟩ : P.completionPlace.integers) ∈ U := by
  rw [nhds_induced] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hV
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
    (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
  let m : ℕ := max 1 n
  have hm1 : 1 ≤ m := le_max_left 1 n
  refine ⟨m, hm1, fun z hz ↦ ?_⟩
  have hzint : z ∈ P.completionPlace.integers :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mpr
      (by rw [ord_eq_zero_of_sub_one_mem_filtration hm1 hz])
  refine ⟨hzint, hVU (hγ ?_)⟩
  change (Valued.v : Valuation P.Completion ℤᵐ⁰).restrict (z - 1) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hzn : z - 1 ∈ P.completionPlace.filtration (n : ℤ) :=
    P.completionPlace.filtration_antitone (Int.ofNat_le.mpr (le_max_right 1 n)) hz
  simpa only [P.completionPlace_valuation] using
    (P.completionPlace.mem_filtration_iff.mp hzn).trans_lt hn

/-- Any open subgroup `H` of `𝔸_Fˣ` containing `localUnitIdeleSubgroup P` for every `P ∈ T`
contains all ideles that are congruent to `1 (mod m(P))` on a finite set `S₀` disjoint from `T`
and are local units outside `S₀`. -/
theorem exists_open_nhd_disjoint {H : Subgroup (FunctionFieldIdeleGroup k F)}
    (hH : IsOpen (H : Set (FunctionFieldIdeleGroup k F))) (T : Finset (Place k F))
    (hT : ∀ P ∈ T, localUnitIdeleSubgroup P ≤ H) :
    ∃ (S₀ : Finset (Place k F)) (m : Place k F → ℕ),
      Disjoint S₀ T ∧ (∀ P ∈ S₀, 1 ≤ m P) ∧
      ∀ x : FunctionFieldIdeleGroup k F,
        (∀ P ∈ S₀, x.val P - 1 ∈ P.completionPlace.filtration (m P)) →
        (∀ P ∉ S₀, P.completionPlace.ord (x.val P) = 0) → x ∈ H := by
  classical
  have hH1 : (H : Set (FunctionFieldIdeleGroup k F)) ∈ 𝓝 (1 : FunctionFieldIdeleGroup k F) :=
    hH.mem_nhds H.one_mem
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hH1
  obtain ⟨Wprod, hWprod, hWsub⟩ := hH1
  change Wprod ∈ 𝓝 ((1 : FunctionFieldAdeleRing k F),
    MulOpposite.op (1 : FunctionFieldAdeleRing k F)) at hWprod
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWprod
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := hWprod
  have hW₂' : MulOpposite.op ⁻¹' W₂ ∈ 𝓝 (1 : FunctionFieldAdeleRing k F) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hW₂
  let W : Set (FunctionFieldAdeleRing k F) := W₁ ∩ (MulOpposite.op ⁻¹' W₂)
  have hW : W ∈ 𝓝 (1 : FunctionFieldAdeleRing k F) := Filter.inter_mem hW₁ hW₂'
  let hBopen : ∀ P : Place k F, IsOpen (P.completionPlace.integers : Set P.Completion) :=
    isOpen_completionIntegers
  have h1eq : RestrictedProduct.structureMap (fun P : Place k F ↦ P.Completion)
      (fun P ↦ P.completionPlace.integers) cofinite
      (1 : ∀ P : Place k F, P.completionPlace.integers) = 1 :=
    Subtype.ext (funext fun _ ↦ rfl)
  rw [← h1eq, RestrictedProduct.nhds_eq_map_structureMap hBopen, Filter.mem_map] at hW
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨Iset, hIfin, N, hN, hNsub⟩ := hW
  let I : Finset (Place k F) := hIfin.toFinset
  have hm_ex (P : Place k F) : ∃ n : ℕ, 1 ≤ n ∧ ∀ z : P.Completion,
      z - 1 ∈ P.completionPlace.filtration (n : ℤ) →
      ∃ hz : z ∈ P.completionPlace.integers,
        (⟨z, hz⟩ : P.completionPlace.integers) ∈ N P :=
    exists_filtration_subset_nhd_one P (hN P)
  let m : Place k F → ℕ := fun P ↦ (hm_ex P).choose
  have hm1 (P : Place k F) : 1 ≤ m P := (hm_ex P).choose_spec.1
  have hmN (P : Place k F) {z : P.Completion}
      (hz : z - 1 ∈ P.completionPlace.filtration (m P : ℤ)) :
      ∃ hzint : z ∈ P.completionPlace.integers,
        (⟨z, hzint⟩ : P.completionPlace.integers) ∈ N P :=
    (hm_ex P).choose_spec.2 z hz
  have hmemH_of_I (y : FunctionFieldIdeleGroup k F)
      (hI : ∀ P ∈ I, y.val P - 1 ∈ P.completionPlace.filtration (m P : ℤ))
      (hout : ∀ P ∉ I, P.completionPlace.ord (y.val P) = 0) : y ∈ H := by
    have hyint (P : Place k F) : y.val P ∈ P.completionPlace.integers := by
      by_cases hP : P ∈ I
      · exact (hmN P (hI P hP)).1
      · exact P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by rw [hout P hP])
    have hyinv_int (P : Place k F) : (y⁻¹).val P ∈ P.completionPlace.integers := by
      have hmul : y.val P * (y⁻¹).val P = 1 :=
        congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) y.val_inv
      have hinv : (y⁻¹).val P = (y.val P)⁻¹ := eq_inv_of_mul_eq_one_right hmul
      rw [hinv]
      by_cases hP : P ∈ I
      · exact (hmN P (inv_sub_one_mem_filtration_of_sub_one_mem_filtration (hm1 P) (hI P hP))).1
      · exact P.completionPlace.mem_integers_iff_ord_nonneg.mpr
          (by rw [P.completionPlace.ord_inv, hout P hP, neg_zero])
    let y₁ : ∀ P : Place k F, P.completionPlace.integers := fun P ↦ ⟨y.val P, hyint P⟩
    let y₂ : ∀ P : Place k F, P.completionPlace.integers :=
      fun P ↦ ⟨(y⁻¹).val P, hyinv_int P⟩
    have hy₁W : y.val ∈ W := by
      have hstr : RestrictedProduct.structureMap (fun P : Place k F ↦ P.Completion)
          (fun P ↦ P.completionPlace.integers) cofinite y₁ = y.val := Subtype.ext rfl
      rw [← hstr]
      refine hNsub fun P hP ↦ ?_
      exact (hmN P (hI P (hIfin.mem_toFinset.mpr hP))).2
    have hy₂W : (y⁻¹).val ∈ W := by
      have hstr : RestrictedProduct.structureMap (fun P : Place k F ↦ P.Completion)
          (fun P ↦ P.completionPlace.integers) cofinite y₂ = (y⁻¹).val := Subtype.ext rfl
      rw [← hstr]
      refine hNsub fun P hP ↦ ?_
      have hmul : y.val P * (y⁻¹).val P = 1 :=
        congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) y.val_inv
      have hinv : (y⁻¹).val P = (y.val P)⁻¹ := eq_inv_of_mul_eq_one_right hmul
      have hfilt := inv_sub_one_mem_filtration_of_sub_one_mem_filtration (hm1 P)
        (hI P (hIfin.mem_toFinset.mpr hP))
      simpa only [y₂, hinv] using (hmN P hfilt).2
    exact hWsub (hW₁₂ (Set.mk_mem_prod hy₁W.1 hy₂W.2))
  refine ⟨I \ T, m, Finset.sdiff_disjoint, fun P _ ↦ hm1 P, fun x hS₀ hout ↦ ?_⟩
  let xT : FunctionFieldIdeleGroup k F :=
    ∏ P ∈ T, ofPlaceCompletionUnits P (ideleCoordUnit P x)
  have hxT_mem : xT ∈ H := by
    refine Subgroup.prod_mem H fun P hPT ↦ hT P hPT ?_
    rw [mem_localUnitIdeleSubgroup_iff]
    have hPnot : P ∉ I \ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hPT
    have hord : P.completionPlace.ord (x.val P) = 0 := hout P hPnot
    refine ⟨ideleCoordUnit P x, ?_, rfl⟩
    refine ⟨P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by simpa using hord.ge), ?_⟩
    change ((ideleCoordUnit P x)⁻¹ : P.Completionˣ).val ∈ P.completionPlace.integers
    rw [Units.val_inv_eq_inv_val, ideleCoordUnit_val]
    exact P.completionPlace.mem_integers_iff_ord_nonneg.mpr
      (by rw [P.completionPlace.ord_inv, hord, neg_zero])
  have hxT_val (Q : Place k F) : xT.val Q = if Q ∈ T then x.val Q else 1 := by
    have hprod : (xT.val : FunctionFieldAdeleRing k F) Q =
        ∏ P ∈ T, (ofPlaceCompletionUnits P (ideleCoordUnit P x)).val Q := by
      let ev : FunctionFieldAdeleRing k F →* Q.Completion :=
        { toFun := fun a ↦ a Q, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      exact map_prod (ev.comp (Units.coeHom (FunctionFieldAdeleRing k F)))
        (fun P ↦ ofPlaceCompletionUnits P (ideleCoordUnit P x)) T
    rw [hprod]
    by_cases hQT : Q ∈ T
    · simp only [hQT, ↓reduceIte]
      rw [Finset.prod_eq_single Q]
      · exact ofPlaceCompletionUnits_val_same Q (ideleCoordUnit Q x)
      · intro P _ hPQ; exact ofPlaceCompletionUnits_val_of_ne hPQ.symm _
      · intro hnot; exact (hnot hQT).elim
    · simp only [hQT, ↓reduceIte]
      exact Finset.prod_eq_one fun P hPT ↦
        ofPlaceCompletionUnits_val_of_ne (fun (h : Q = P) ↦ hQT (h ▸ hPT)) _
  let y : FunctionFieldIdeleGroup k F := x * xT⁻¹
  have hy_val (Q : Place k F) : y.val Q = if Q ∈ T then 1 else x.val Q := by
    have hinv : (xT⁻¹).val Q = (xT.val Q)⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg (fun a : FunctionFieldAdeleRing k F ↦ a Q) xT.val_inv)
    change x.val Q * (xT⁻¹).val Q = _
    rw [hinv, hxT_val Q]
    split_ifs with hQT
    · exact mul_inv_cancel₀ (idele_val_ne_zero x Q)
    · simp
  have hy_mem : y ∈ H := by
    refine hmemH_of_I y (fun P hPI ↦ ?_) (fun P hPI ↦ ?_)
    · rw [hy_val P]
      split_ifs with hPT
      · simp
      · exact hS₀ P (Finset.mem_sdiff.mpr ⟨hPI, hPT⟩)
    · rw [hy_val P]
      split_ifs with hPT
      · exact P.completionPlace.ord_one
      · exact hout P (fun h ↦ hPI (Finset.mem_sdiff.mp h).1)
  have hx_eq : x = y * xT := by simp [y]
  rw [hx_eq]
  exact H.mul_mem hy_mem hxT_mem

end OpenNeighborhood

/-! ### 3. Moving lemma for `S`-ideles avoiding `T` -/

section MovingLemma

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem exists_positive_degree_generator (hF : IsFunctionField k F) :
    ∃ D : Divisor k F, 0 < Divisor.degree D ∧
      ∀ E : Divisor k F, Divisor.degree D ∣ Divisor.degree E := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) := by
    obtain ⟨P⟩ := Place.nonempty hF
    exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF, WeilDivisor.ofPoint P,
      Divisor.degree_ofPoint P⟩
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) := Nat.find_spec hex
  obtain ⟨D, hD⟩ := hd_spec.2
  refine ⟨D, by rw [hD]; exact_mod_cast hd_spec.1, fun E ↦ ?_⟩
  rw [hD]
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_spec.1
  let r : ℤ := Divisor.degree E % (d : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_pos.ne'
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_pos
  have hr0 : r = 0 := by
    by_contra hne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
    let rN : ℕ := r.toNat
    have hrN_cast : (rN : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hrN_lt : rN < d := by omega
    have hrN_ex : 0 < rN ∧ ∃ B : Divisor k F, Divisor.degree B = (rN : ℤ) := by
      refine ⟨by omega, E - (Divisor.degree E / (d : ℤ)) • D, ?_⟩
      rw [map_sub, map_zsmul, hD, zsmul_eq_mul, Int.cast_id, hrN_cast]
      have hdiv := Int.mul_ediv_add_emod (Divisor.degree E) (d : ℤ)
      dsimp only [r]; linarith
    exact Nat.find_min hex hrN_lt hrN_ex
  exact Int.dvd_of_emod_eq_zero hr0

/-- **Moving lemma for global function-field ideles**: given disjoint finite sets of places `S₀`
and `T`, there exists a nonempty finite set `S ⊇ S₀` disjoint from `T` such that
`I_S ⊔ Fˣ = 𝔸_Fˣ`. -/
theorem exists_finset_disjoint_sup_eq_top [Finite k] (hF : IsFunctionField k F)
    (S₀ T : Finset (Place k F)) (hdisj : Disjoint S₀ T) :
    ∃ S : Finset (Place k F), S₀ ⊆ S ∧ S.Nonempty ∧ Disjoint S T ∧
      ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range = ⊤ := by
  classical
  have _ : Finite (Divisor.degreeClass hF).ker := Divisor.finite_ker_degreeClass hF
  let _ : Fintype (Divisor.degreeClass hF).ker := Fintype.ofFinite _
  obtain ⟨D₀, hD₀pos, hD₀dvd⟩ := exists_positive_degree_generator hF
  obtain ⟨Dgen, hDgen_lin, hDgen_disj⟩ :=
    Divisor.exists_linearlyEquivalent_disjoint_support hF D₀ T
  have hDgen_deg : Divisor.degree Dgen = Divisor.degree D₀ := by
    obtain ⟨a, ha⟩ := (Divisor.linearlyEquivalent_iff hF).mp hDgen_lin
    have hsub := congrArg Divisor.degree ha
    rw [Divisor.degree_principal hF, map_sub] at hsub
    omega
  have hDgen_ne : Dgen.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : Dgen = 0 := by
      ext P
      by_contra hne
      have hmem : P ∈ Dgen.support := WeilDivisor.mem_support_iff.mpr hne
      rw [hempty] at hmem
      exact Finset.notMem_empty P hmem
    rw [hzero, map_zero] at hDgen_deg
    omega
  have hrep_ex (c : (Divisor.degreeClass hF).ker) :
      ∃ D : Divisor k F,
        (Place.orderSystem hF).divisorClass D = c.val ∧ Disjoint D.support T := by
    obtain ⟨B, hB⟩ := (Place.orderSystem hF).divisorClass_surjective c.val
    obtain ⟨D, hlin, hDdisj⟩ := Divisor.exists_linearlyEquivalent_disjoint_support hF B T
    refine ⟨D, ?_, hDdisj⟩
    rw [← hB]
    obtain ⟨a, ha⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin
    have h0 : (Place.orderSystem hF).divisorClass (B - D) = 0 :=
      (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨a, ha⟩
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  let Drep (c : (Divisor.degreeClass hF).ker) : Divisor k F := (hrep_ex c).choose
  let S : Finset (Place k F) :=
    S₀ ∪ Dgen.support ∪ Finset.univ.biUnion (fun c ↦ (Drep c).support)
  have hS₀_sub : S₀ ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hSne : S.Nonempty :=
    hDgen_ne.mono (Finset.subset_union_right.trans Finset.subset_union_left)
  have hS_disj : Disjoint S T := by
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj, hDgen_disj⟩, ?_⟩
    rw [Finset.disjoint_biUnion_left]
    intro c _
    exact (hrep_ex c).choose_spec.2
  refine ⟨S, hS₀_sub, hSne, hS_disj, eq_top_iff.mpr fun x _ ↦ ?_⟩
  let D : Divisor k F := ideleDivisor x
  obtain ⟨q, hq⟩ := hD₀dvd D
  let D' : Divisor k F := D - q • Dgen
  have hD'_deg : Divisor.degree D' = 0 := by
    rw [map_sub, map_zsmul, hDgen_deg, zsmul_eq_mul, Int.cast_id, hq]; ring
  let c : (Divisor.degreeClass hF).ker :=
    ⟨(Place.orderSystem hF).divisorClass D', by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hD'_deg]⟩
  have hcls : (Place.orderSystem hF).divisorClass (D' - Drep c) = 0 := by
    rw [map_sub, (hrep_ex c).choose_spec.1, sub_self]
  obtain ⟨a, ha⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcls
  let y : FunctionFieldIdeleGroup k F := x * (functionFieldPrincipalIdeleHom hF a)⁻¹
  have hy_div : ideleDivisor y = q • Dgen + Drep c := by
    rw [ideleDivisor_mul, ideleDivisor_inv, ideleDivisor_principal, ha]
    change D + -(D - q • Dgen - Drep c) = q • Dgen + Drep c
    abel
  have hy_mem : y ∈ ffSIdeleSubgroup S := by
    rw [mem_ffSIdeleSubgroup_iff_support_ideleDivisor, hy_div]
    intro P hP
    rw [WeilDivisor.mem_support_iff, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul] at hP
    by_cases h1 : Dgen.coeff P ≠ 0
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (WeilDivisor.mem_support_iff.mpr h1))
    · push Not at h1
      rw [h1, mul_zero, zero_add] at hP
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, WeilDivisor.mem_support_iff.mpr hP⟩)
  have hx_eq : x = y * functionFieldPrincipalIdeleHom hF a := by simp [y]
  rw [hx_eq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hy_mem)
    (Subgroup.mem_sup_right ⟨a, rfl⟩)

end MovingLemma

/-! ### 4. Generic idele-class index formula and Dirichlet's `S`-unit power index -/

section IndexAndSUnitRank

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Generic idele-class index formula**: whenever `I_S ⊔ Fˣ = 𝔸_Fˣ` and `E ≤ I_S`,
`[C_F : Ē] * [U_S : U_S ∩ E] = [I_S : E]`. -/
theorem index_map_mk_mul_relIndex_sUnit (hF : IsFunctionField k F) (S : Finset (Place k F))
    (hsup : ffSIdeleSubgroup S ⊔ (functionFieldPrincipalIdeleHom hF).range = ⊤)
    (E : Subgroup (FunctionFieldIdeleGroup k F)) (hES : E ≤ ffSIdeleSubgroup S) :
    (E.map (QuotientGroup.mk' (functionFieldPrincipalIdeleHom hF).range)).index *
        (E.comap (functionFieldPrincipalIdeleHom hF)).relIndex (ffSUnitSubgroup S) =
      E.relIndex (ffSIdeleSubgroup S) := by
  let P := (functionFieldPrincipalIdeleHom hF).range
  let IS := ffSIdeleSubgroup S
  let q := QuotientGroup.mk' P
  have hcomap_map : (E.map q).comap q = E ⊔ P := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hidx_map : (E.map q).index = (E ⊔ P).index := by
    rw [← hcomap_map]
    exact (Subgroup.index_comap_of_surjective (E.map q) (QuotientGroup.mk'_surjective P)).symm
  have hIS_inf : IS ⊓ (E ⊔ P) = E ⊔ (IS ⊓ P) := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_sup]
    constructor
    · rintro ⟨hxIS, e, he, p, hp, rfl⟩
      have hpIS : p ∈ IS := by
        have h := IS.mul_mem (IS.inv_mem (hES he)) hxIS
        rwa [inv_mul_cancel_left] at h
      exact ⟨e, he, p, ⟨hpIS, hp⟩, rfl⟩
    · rintro ⟨e, he, p, ⟨hpIS, hp⟩, rfl⟩
      exact ⟨IS.mul_mem (hES he) hpIS, e, he, p, hp, rfl⟩
  have hrel1 : (E ⊔ P).index = (E ⊔ (IS ⊓ P)).relIndex IS := by
    rw [← hIS_inf, inf_comm, Subgroup.inf_relIndex_right]
    have hsup2 : IS ⊔ (E ⊔ P) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x ∈ IS ⊔ P := hsup.symm ▸ trivial
      have hle : IS ⊔ P ≤ IS ⊔ (E ⊔ P) :=
        sup_le le_sup_left (le_sup_right.trans le_sup_right)
      exact hle hx
    have hrel_top : (E ⊔ P).relIndex (IS ⊔ (E ⊔ P)) = (E ⊔ P).index := by
      rw [hsup2, Subgroup.relIndex_top_right]
    rw [← hrel_top, Subgroup.relIndex_sup_right]
  have hrel2 : E.relIndex (E ⊔ (IS ⊓ P)) =
      (E.comap (functionFieldPrincipalIdeleHom hF)).relIndex (ffSUnitSubgroup S) := by
    have h1 : E.relIndex (E ⊔ (IS ⊓ P)) = (E ⊓ (IS ⊓ P)).relIndex (IS ⊓ P) := by
      rw [Subgroup.relIndex_sup_left, Subgroup.inf_relIndex_right]
    have hE_inf : E ⊓ (IS ⊓ P) = E ⊓ P := by
      rw [← inf_assoc, inf_eq_left.mpr hES]
    rw [h1, hE_inf]
    let f := functionFieldPrincipalIdeleHom hF
    have hfinj : Function.Injective f := functionFieldPrincipalIdeleHom_injective hF
    have hIS_P : (ffSUnitSubgroup S).map f = IS ⊓ P := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_inf, P, MonoidHom.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(principalIdele_mem_ffSIdeleSubgroup_iff hF S a).mpr ha, a, rfl⟩
      · rintro ⟨hxIS, a, rfl⟩
        exact ⟨a, (principalIdele_mem_ffSIdeleSubgroup_iff hF S a).mp hxIS, rfl⟩
    have hE_P : (E.comap f).map f = E ⊓ P := by
      rw [Subgroup.map_comap_eq]
      exact inf_comm P E
    rw [← hIS_P, ← hE_P,
      Subgroup.relIndex_map_map_of_injective (E.comap f) (ffSUnitSubgroup S) hfinj]
  have hmul := Subgroup.relIndex_mul_relIndex E (E ⊔ (IS ⊓ P)) IS le_sup_left
    (sup_le hES inf_le_left)
  rw [hidx_map, hrel1, ← hrel2, mul_comm]
  exact hmul

/-- Valuation map `Additive U_S →ₗ[ℤ] (S → ℤ)`, `a ↦ (P ↦ ord_P(a))`. -/
private def sUnitOrdLinearMap (S : Finset (Place k F)) :
    Additive (ffSUnitSubgroup S) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a P ↦ P.val.ord ((Additive.toMul a).val : F)
      map_zero' := funext fun P ↦ by
        change P.val.ord ((1 : Fˣ) : F) = 0
        exact P.val.ord_one
      map_add' := fun a b ↦ funext fun P ↦ by
        change P.val.ord ((((Additive.toMul a).val * (Additive.toMul b).val : Fˣ) : F)) = _
        rw [Units.val_mul, P.val.ord_mul (Additive.toMul a).val.ne_zero
            (Additive.toMul b).val.ne_zero]
        rfl }

private theorem finite_ker_sUnitOrdLinearMap [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    Finite (LinearMap.ker (sUnitOrdLinearMap S)) := by
  have _ : FiniteDimensional k (algebraicClosure k F) := hF.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure k F) := Module.finite_of_finite k
  let ι : LinearMap.ker (sUnitOrdLinearMap S) → algebraicClosure k F := fun x ↦
    ⟨((Additive.toMul x.val).val : F), by
      rw [← Divisor.principal_eq_zero_iff_mem_algebraicClosure hF]
      ext P
      rw [Divisor.coeff_principal, WeilDivisor.coeff_zero]
      by_cases hPS : P ∈ S
      · exact congrFun x.property ⟨P, hPS⟩
      · exact (Additive.toMul x.val).property P hPS⟩
  have hι : Function.Injective ι := fun x y hxy ↦ by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val hxy
  exact Finite.of_injective ι hι

private theorem fg_ffSUnitSubgroup [Finite k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) : Group.FG (ffSUnitSubgroup S) := by
  classical
  let φ := sUnitOrdLinearMap S
  have _ : Finite (LinearMap.ker φ) := finite_ker_sUnitOrdLinearMap hF S
  let _ : Fintype (LinearMap.ker φ) := Fintype.ofFinite _
  obtain ⟨t, ht_span⟩ := IsNoetherian.noetherian (LinearMap.range φ)
  have ht_mem (u : S → ℤ) (hu : u ∈ t) : u ∈ LinearMap.range φ :=
    ht_span ▸ Submodule.subset_span (Finset.mem_coe.mpr hu)
  let lift : t → Additive (ffSUnitSubgroup S) := fun u ↦ (ht_mem u.val u.property).choose
  have hlift (u : t) : φ (lift u) = u.val := (ht_mem u.val u.property).choose_spec
  let s : Finset (Additive (ffSUnitSubgroup S)) :=
    Finset.univ.image (Subtype.val : LinearMap.ker φ → Additive (ffSUnitSubgroup S)) ∪
      t.attach.image lift
  have hclosure : AddSubgroup.closure (s : Set (Additive (ffSUnitSubgroup S))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : φ x ∈ Submodule.span ℤ (t : Set (S → ℤ)) := ht_span.symm ▸ ⟨x, rfl⟩
    have hlift_ex : ∀ y ∈ Submodule.span ℤ (t : Set (S → ℤ)),
        ∃ z ∈ AddSubgroup.closure (s : Set (Additive (ffSUnitSubgroup S))), φ z = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        have hut : u ∈ t := Finset.mem_coe.mp hu
        have hu_mem : lift ⟨u, hut⟩ ∈ s := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach t ⟨u, hut⟩))
        exact ⟨lift ⟨u, hut⟩, AddSubgroup.subset_closure (Finset.mem_coe.mpr hu_mem),
          hlift ⟨u, hut⟩⟩
      | zero => exact ⟨0, zero_mem _, map_zero φ⟩
      | add a b _ _ ha hb =>
        obtain ⟨za, hza, hφa⟩ := ha
        obtain ⟨zb, hzb, hφb⟩ := hb
        exact ⟨za + zb, add_mem hza hzb, by rw [map_add, hφa, hφb]⟩
      | smul r a _ ha =>
        obtain ⟨za, hza, hφa⟩ := ha
        exact ⟨r • za, zsmul_mem hza r, by rw [map_smul, hφa]⟩
    obtain ⟨z, hz, hφz⟩ := hlift_ex (φ x) hmem
    have hker : x - z ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hφz, sub_self]
    have hker_mem : x - z ∈ AddSubgroup.closure (s : Set (Additive (ffSUnitSubgroup S))) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨x - z, hker⟩, Finset.mem_univ _, rfl⟩)))
    have hxeq : x = (x - z) + z := by abel
    rw [hxeq]
    exact add_mem hker_mem hz
  rw [Group.fg_iff]
  refine ⟨(s.image Additive.toMul : Set (ffSUnitSubgroup S)), eq_top_iff.mpr fun x _ ↦ ?_,
    Finset.finite_toSet _⟩
  have hx : Additive.ofMul x ∈ AddSubgroup.closure (s : Set (Additive (ffSUnitSubgroup S))) :=
    hclosure.symm ▸ trivial
  have hmem : ∀ y ∈ AddSubgroup.closure (s : Set (Additive (ffSUnitSubgroup S))),
      Additive.toMul y ∈ Subgroup.closure (s.image Additive.toMul : Set (ffSUnitSubgroup S)) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    | zero => exact OneMemClass.one_mem _
    | add a b _ _ ha hb => exact Subgroup.mul_mem _ ha hb
    | neg a _ ha => exact Subgroup.inv_mem _ ha
  simpa using hmem _ hx

private theorem finrank_additive_ffSUnitSubgroup [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) :
    Module.finrank ℤ (Additive (ffSUnitSubgroup S)) = S.card - 1 := by
  classical
  have _ : Finite (LinearMap.ker (sUnitOrdLinearMap S)) := finite_ker_sUnitOrdLinearMap hF S
  have _ : Group.FG (ffSUnitSubgroup S) := fg_ffSUnitSubgroup hF S
  let φ := sUnitOrdLinearMap S
  let degMap : (S → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v ↦ ∑ P : S, (P.val.degree : ℤ) * v P
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ ↦ by ring }
  let H₀ := LinearMap.ker degMap
  have hrange_le : LinearMap.range φ ≤ H₀ := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ P : S, (P.val.degree : ℤ) * P.val.ord ((Additive.toMul a).val : F) = 0
    have hdeg0 := Divisor.degree_principal hF (Additive.toMul a).val
    rw [Divisor.degree_eq_sum_support] at hdeg0
    have hsub : (Divisor.principal hF (Additive.toMul a).val).support ⊆ S := by
      intro P hP
      rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal] at hP
      by_contra hnot
      exact hP ((Additive.toMul a).property P hnot)
    have hsum_eq : ∑ P ∈ S, (P.degree : ℤ) * P.ord ((Additive.toMul a).val : F) =
        ∑ P ∈ (Divisor.principal hF (Additive.toMul a).val).support,
          (Divisor.principal hF (Additive.toMul a).val) P * (P.degree : ℤ) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun P _ ↦ ?_
        change (P.degree : ℤ) * P.ord ((Additive.toMul a).val : F) =
          (Divisor.principal hF (Additive.toMul a).val).coeff P * (P.degree : ℤ)
        rw [Divisor.coeff_principal, mul_comm]
      · intro P _ hPnot
        rw [WeilDivisor.mem_support_iff, not_not, Divisor.coeff_principal] at hPnot
        rw [hPnot, mul_zero]
    rw [Finset.sum_coe_sort S
      (fun P ↦ (P.degree : ℤ) * P.ord ((Additive.toMul a).val : F)), hsum_eq]
    exact hdeg0
  let h : ℕ := Nat.card (Divisor.degreeClass hF).ker
  have _ : Finite (Divisor.degreeClass hF).ker := Divisor.finite_ker_degreeClass hF
  have hh_pos : 0 < h := Nat.card_pos
  let scaleH : H₀ →ₗ[ℤ] (S → ℤ) := (h : ℤ) • H₀.subtype
  have hsmul_le : LinearMap.range scaleH ≤ LinearMap.range φ := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    let D : Divisor k F := ∑ P : S, v P • WeilDivisor.ofPoint P.val
    have hDdeg : Divisor.degree D = 0 := by
      rw [map_sum]
      calc ∑ P : S, Divisor.degree (v P • WeilDivisor.ofPoint P.val)
          = ∑ P : S, (P.val.degree : ℤ) * v P := Finset.sum_congr rfl fun P _ ↦ by
              rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, mul_comm]
        _ = 0 := hv
    have hcls_mem : (Place.orderSystem hF).divisorClass D ∈ (Divisor.degreeClass hF).ker := by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hDdeg]
    have hpow : h • (⟨(Place.orderSystem hF).divisorClass D, hcls_mem⟩ :
        (Divisor.degreeClass hF).ker) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    have hcls0 : (Place.orderSystem hF).divisorClass (h • D) = 0 := by
      rw [map_nsmul]
      exact congrArg Subtype.val hpow
    obtain ⟨a, ha⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcls0
    have hDcoeff (Q : Place k F) : D.coeff Q = if hQ : Q ∈ S then v ⟨Q, hQ⟩ else 0 := by
      change (∑ P : S, v P • WeilDivisor.ofPoint P.val).coeff Q = _
      have hrewrite : (∑ P : S, v P • WeilDivisor.ofPoint P.val) =
          ∑ P ∈ S, (if hP : P ∈ S then v ⟨P, hP⟩ else 0) • WeilDivisor.ofPoint P := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ ↦ by simp [P.property]
      rw [hrewrite, coeff_finset_sum_zsmul_ofPoint]
      split_ifs with hQS
      · rfl
      · rfl
    have haS : a ∈ ffSUnitSubgroup S := fun Q hQS ↦ by
      rw [← Divisor.coeff_principal hF, ha, WeilDivisor.coeff_nsmul, hDcoeff Q]
      simp [hQS]
    refine ⟨Additive.ofMul ⟨a, haS⟩, funext fun P ↦ ?_⟩
    change P.val.ord (a : F) = (h : ℤ) * v P
    rw [← Divisor.coeff_principal hF, ha, WeilDivisor.coeff_nsmul, hDcoeff P.val]
    simp [P.property]
  have hrank_H0_eq : Module.rank ℤ (LinearMap.range φ) = Module.rank ℤ H₀ := by
    apply le_antisymm
    · exact Submodule.rank_mono hrange_le
    · have hinj : Function.Injective scaleH := by
        intro x y hxy
        apply Subtype.ext
        funext P
        have hP := congrFun hxy P
        change (h : ℤ) * x.val P = (h : ℤ) * y.val P at hP
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hh_pos.ne') hP
      have hle1 : Module.rank ℤ H₀ = Module.rank ℤ (LinearMap.range scaleH) :=
        (rank_range_of_injective scaleH hinj).symm
      exact hle1.le.trans (Submodule.rank_mono hsmul_le)
  obtain ⟨P₀, hP₀⟩ := hS
  let constMap : ℤ →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun z _ ↦ z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let degLift : (S → ℤ) →ₗ[ℤ] (S → ℤ) := constMap.comp degMap
  have hconst_inj : Function.Injective constMap := fun x y hxy ↦ congrFun hxy ⟨P₀, hP₀⟩
  have hker_lift : LinearMap.ker degLift = H₀ := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, degLift, H₀]
    exact ⟨fun h ↦ hconst_inj (h.trans (map_zero constMap).symm),
      fun h ↦ by rw [h, map_zero]⟩
  have hrank_const : Module.rank ℤ (LinearMap.range constMap) = 1 := by
    have heq : LinearMap.range constMap ≃ₗ[ℤ] ℤ :=
      (LinearEquiv.ofInjective constMap hconst_inj).symm
    have hlift := heq.lift_rank_eq
    rw [Module.rank_self, Cardinal.lift_one] at hlift
    exact Cardinal.lift_eq_one.mp hlift
  have hrank_deg : Module.rank ℤ (LinearMap.range degLift) = 1 := by
    apply le_antisymm
    · exact (Submodule.rank_mono (LinearMap.range_comp_le_range degMap constMap)).trans_eq
        hrank_const
    · let g : LinearMap.range constMap →ₗ[ℤ] LinearMap.range degLift :=
        { toFun := fun z ↦ ⟨constMap (z.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ)),
            ⟨Pi.single (M := fun _ : S ↦ ℤ) ⟨P₀, hP₀⟩ (z.val ⟨P₀, hP₀⟩), by
              change constMap (∑ P : S, (P.val.degree : ℤ) *
                Pi.single (M := fun _ : S ↦ ℤ) ⟨P₀, hP₀⟩ (z.val ⟨P₀, hP₀⟩) P) = _
              congr 1
              rw [Finset.sum_eq_single ⟨P₀, hP₀⟩]
              · simp [mul_comm]
              · intro P _ hne; simp [Pi.single_eq_of_ne hne]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim⟩⟩
          map_add' := fun x y ↦ Subtype.ext (funext fun _ ↦ by
            change (x.val ⟨P₀, hP₀⟩ + y.val ⟨P₀, hP₀⟩) * (P₀.degree : ℤ) =
              x.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ) +
                y.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ)
            ring)
          map_smul' := fun c x ↦ Subtype.ext (funext fun _ ↦ by
            change (c * x.val ⟨P₀, hP₀⟩) * (P₀.degree : ℤ) =
              c * (x.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ))
            ring) }
      have hP₀_pos : 0 < P₀.degree := P₀.one_le_degree_of_isFunctionField hF
      have hginj : Function.Injective g := fun x y hxy ↦ by
        obtain ⟨a, ha⟩ := x.property
        obtain ⟨b, hb⟩ := y.property
        have heq := congrFun (congrArg Subtype.val hxy) ⟨P₀, hP₀⟩
        have heq' : x.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ) =
            y.val ⟨P₀, hP₀⟩ * (P₀.degree : ℤ) := heq
        have hab : x.val ⟨P₀, hP₀⟩ = y.val ⟨P₀, hP₀⟩ :=
          mul_right_cancel₀ (Int.natCast_ne_zero.mpr hP₀_pos.ne') heq'
        apply Subtype.ext
        rw [← ha, ← hb]
        funext _
        change a = b
        simpa [constMap, ← ha, ← hb] using hab
      have hle := LinearMap.rank_le_of_injective g hginj
      rwa [hrank_const] at hle
  have hrank_H0 : Module.rank ℤ H₀ + 1 = (S.card : Cardinal) := by
    have hsum := LinearMap.rank_range_add_rank_ker degLift
    rw [hrank_deg, hker_lift, rank_fun', Fintype.card_coe] at hsum
    rwa [add_comm] at hsum
  have hrank_ker : Module.rank ℤ (LinearMap.ker φ) = 0 :=
    Module.IsTorsion.rank_eq_zero (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hrank_tot : Module.rank ℤ (Additive (ffSUnitSubgroup S)) =
      ((S.card - 1 : ℕ) : Cardinal) := by
    have hsum := LinearMap.rank_range_add_rank_ker φ
    rw [hrank_ker, add_zero, hrank_H0_eq] at hsum
    have hH0_fin : Module.rank ℤ H₀ < Cardinal.aleph0 := by
      calc Module.rank ℤ H₀ ≤ Module.rank ℤ (S → ℤ) := Submodule.rank_le H₀
        _ = (S.card : Cardinal) := by rw [rank_fun', Fintype.card_coe]
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    have hH0_cast : ((Module.finrank ℤ H₀ : ℕ) : Cardinal) = Module.rank ℤ H₀ := by
      rw [Module.finrank, Cardinal.cast_toNat_of_lt_aleph0 hH0_fin]
    have hH0_nat : Module.finrank ℤ H₀ + 1 = S.card := by
      have hcast : ((Module.finrank ℤ H₀ + 1 : ℕ) : Cardinal) = (S.card : Cardinal) := by
        rw [Nat.cast_add, Nat.cast_one, hH0_cast]
        exact hrank_H0
      exact Nat.cast_injective hcast
    have hH0_eq : Module.rank ℤ H₀ = ((S.card - 1 : ℕ) : Cardinal) := by
      rw [← hH0_cast]
      exact congrArg Nat.cast (by omega : Module.finrank ℤ H₀ = S.card - 1)
    exact hsum.symm.trans hH0_eq
  exact Module.finrank_eq_of_rank_eq hrank_tot

/-- **Dirichlet's `S`-unit power index for global function fields**: for nonempty `S` and `n ≠ 0`,
`[U_S : U_S^n] = #μ_n(F) · n^(|S| - 1)`. -/
theorem relIndex_pow_ffSUnitSubgroup [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) {n : ℕ} (hn : n ≠ 0) :
    ((ffSUnitSubgroup S).map (powMonoidHom n)).relIndex (ffSUnitSubgroup S) =
      Nat.card (powMonoidHom (α := Fˣ) n).ker * n ^ (S.card - 1) := by
  have _ : Group.FG (ffSUnitSubgroup S) := fg_ffSUnitSubgroup hF S
  have hrel : ((ffSUnitSubgroup S).map (powMonoidHom n)).relIndex (ffSUnitSubgroup S) =
      (powMonoidHom (α := ffSUnitSubgroup S) n).range.index := by
    have hmap : ((powMonoidHom (α := ffSUnitSubgroup S) n).range).map (ffSUnitSubgroup S).subtype =
        (ffSUnitSubgroup S).map (powMonoidHom n) := by
      ext x
      simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply, Subgroup.coe_subtype]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a.val, a.property, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩ ^ n, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    have htop : (⊤ : Subgroup (ffSUnitSubgroup S)).map (ffSUnitSubgroup S).subtype =
        ffSUnitSubgroup S := by
      rw [Subgroup.map_top, Subgroup.range_subtype]
    calc ((ffSUnitSubgroup S).map (powMonoidHom n)).relIndex (ffSUnitSubgroup S)
        = (((powMonoidHom (α := ffSUnitSubgroup S) n).range).map
            (ffSUnitSubgroup S).subtype).relIndex
            ((⊤ : Subgroup (ffSUnitSubgroup S)).map (ffSUnitSubgroup S).subtype) := by
          rw [hmap, htop]
      _ = (powMonoidHom (α := ffSUnitSubgroup S) n).range.relIndex ⊤ :=
          Subgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective
      _ = (powMonoidHom (α := ffSUnitSubgroup S) n).range.index := Subgroup.relIndex_top_right _
  rw [hrel, Subgroup.index_range_powMonoidHom_of_fg, finrank_additive_ffSUnitSubgroup hF hS,
    mul_comm]
  congr 1
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        exact congrArg Subtype.val x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, fun P _ ↦ by
        have hpow : (x.val : F) ^ n = 1 := congrArg Units.val x.property
        have hord := congrArg P.ord hpow
        rw [P.ord_pow, P.ord_one] at hord
        have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        exact mul_eq_zero.mp hord |>.resolve_left hnZ⟩, by
        apply Subtype.ext; exact x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Characteristic-`p` specialization: `[U_S : U_S^p] = p ^ (|S| - 1)`. -/
theorem relIndex_pow_ffSUnitSubgroup_char [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ((ffSUnitSubgroup S).map (powMonoidHom p)).relIndex (ffSUnitSubgroup S) =
      p ^ (S.card - 1) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [relIndex_pow_ffSUnitSubgroup hF hS hp]
  have hsub : Subsingleton (powMonoidHom (α := Fˣ) p).ker := ⟨fun x y ↦ by
    apply Subtype.ext; apply Units.ext
    have hx : (x.val : F) ^ p = 1 := congrArg Units.val x.property
    have hy : (y.val : F) ^ p = 1 := congrArg Units.val y.property
    have hsubp : ((x.val : F) - (y.val : F)) ^ p = 0 := by
      rw [sub_pow_char, hx, hy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsubp)⟩
  rw [Nat.card_unique, one_mul]

/-- Kummer specialization: when `#μ_n(F) = n`, `[U_S : U_S^n] = n ^ |S|`. -/
theorem relIndex_pow_ffSUnitSubgroup_of_card_roots [Finite k] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) {n : ℕ} (hn : n ≠ 0)
    (hroots : Nat.card (powMonoidHom (α := Fˣ) n).ker = n) :
    ((ffSUnitSubgroup S).map (powMonoidHom n)).relIndex (ffSUnitSubgroup S) = n ^ S.card := by
  rw [relIndex_pow_ffSUnitSubgroup hF hS hn, hroots, ← pow_succ',
    Nat.sub_add_cancel (Finset.one_le_card.mpr hS)]

end IndexAndSUnitRank

/-! ### 5. Unramifiedness criterion, local-to-global norms, and abelian norm index -/

section UnramifiedAndNorms

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Over a finite constant field `k`, residue fields are finite (hence perfect), so a place `P`
is unramified in a finite extension `L / F` iff every place `Q` above `P` has `e(Q ∣ P) = 1`. -/
theorem isUnramified_iff_forall_ramificationIdx_eq_one [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) :
    P.IsUnramified (k' := k) (F' := L) ↔
      ∀ Q : Place k L, Q.restrict k F = P → Place.ramificationIdx F Q = 1 := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  rw [Place.isUnramified_iff]
  refine ⟨fun h Q hQ ↦ (h.2 Q hQ).1, fun h ↦
    ⟨Place.restrict_surjective_of_finiteDimensional (k' := k) hF hL P,
      fun Q hQ ↦ ⟨h Q hQ, ?_⟩⟩⟩
  have _ : FiniteDimensional k (Q.restrict k F).ResidueField :=
    (Q.restrict k F).finiteDimensional_residueField hF
  have _ : Finite (Q.restrict k F).ResidueField := Module.finite_of_finite k
  have _ : PerfectField (Q.restrict k F).ResidueField := inferInstance
  have _ : FiniteDimensional (Q.restrict k F).ResidueField Q.ResidueField := by
    have _ : FiniteDimensional k Q.ResidueField := Q.finiteDimensional_residueField hL
    exact Module.Finite.of_restrictScalars_finite k _ _
  have _ : Algebra.IsAlgebraic (Q.restrict k F).ResidueField Q.ResidueField :=
    Algebra.IsAlgebraic.of_finite _ _
  exact inferInstance

/-- **Separable reduction implies unramified**: if `L = F(y)` and `y` is a root of a monic
`φ ∈ 𝒪_P[X]` whose reduction modulo `P` is separable, then `P` is unramified in `L`. -/
theorem isUnramified_of_separable_reduction [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) (P : Place k F) {y : L} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmonic : φ.Monic) (hroot : Polynomial.aeval y (φ.map (algebraMap P.integers F)) = 0)
    (hsep : (φ.map (IsLocalRing.residue P.integers)).Separable) :
    P.IsUnramified (k' := k) (F' := L) := by
  classical
  rw [isUnramified_iff_forall_ramificationIdx_eq_one hF P]
  have hy_int : IsIntegral P.integers y :=
    ⟨φ, hmonic, by rwa [Polynomial.aeval_map_algebraMap] at hroot⟩
  let ψ : P.integers[X] := minpoly P.integers y
  have hmin : ψ.map (algebraMap P.integers F) = minpoly F y :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F hy_int).symm
  have hdvd : ψ ∣ φ :=
    minpoly.isIntegrallyClosed_dvd hy_int (by rwa [Polynomial.aeval_map_algebraMap] at hroot)
  let res := IsLocalRing.residue P.integers
  have hψ_monic : ψ.Monic := minpoly.monic hy_int
  have hψbar_monic : (ψ.map res).Monic := hψ_monic.map res
  have hψbar_sep : (ψ.map res).Separable := hsep.of_dvd (Polynomial.map_dvd res hdvd)
  have hψbar_sqf : Squarefree (ψ.map res) := hψbar_sep.squarefree
  let facs : Multiset P.ResidueField[X] :=
    UniqueFactorizationMonoid.normalizedFactors (ψ.map res)
  have hprod_assoc : Associated facs.prod (ψ.map res) :=
    UniqueFactorizationMonoid.prod_normalizedFactors hψbar_monic.ne_zero
  have hnodup : facs.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro p
    by_contra hgt
    have h2 : 2 ≤ facs.count p := by omega
    have hsub : ({p, p} : Multiset P.ResidueField[X]) ≤ facs := by
      rw [Multiset.le_iff_count]
      intro q
      by_cases hqp : q = p
      · subst hqp
        simpa [Multiset.count_cons_self] using h2
      · have h0 : ({p, p} : Multiset P.ResidueField[X]).count q = 0 :=
          Multiset.count_eq_zero_of_notMem (by simp [hqp])
        rw [h0]; exact Nat.zero_le _
    have hdvd_sq : p * p ∣ ψ.map res := by
      have h1 : ({p, p} : Multiset P.ResidueField[X]).prod ∣ facs.prod :=
        Multiset.prod_dvd_prod_of_le hsub
      simpa using h1.trans hprod_assoc.dvd
    have hmem : p ∈ facs := Multiset.count_pos.mp (by omega)
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem).not_isUnit
      (hψbar_sqf p hdvd_sq)
  let facSet : Finset P.ResidueField[X] := facs.toFinset
  have hfacSet_val : facSet.val = facs := by
    simpa [facSet] using Multiset.dedup_eq_self.mpr hnodup
  have hfac_monic : ∀ f ∈ facSet, f.Monic := fun f hf ↦ by
    have hmem : f ∈ facs := Multiset.mem_toFinset.mp hf
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor f hmem
    have hne : f ≠ 0 :=
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hmem).ne_zero
    rw [← hnorm]
    exact Polynomial.monic_normalize hne
  have hprod_facSet : ∏ f ∈ facSet, f = facs.prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id', hfacSet_val]
  have hprod_monic : facs.prod.Monic := by
    rw [← hprod_facSet]
    exact Polynomial.monic_prod_of_monic facSet (fun f ↦ f) hfac_monic
  have hprod_eq : ∏ f : facSet, (f : P.ResidueField[X]) = ψ.map res := by
    have h1 : facs.prod = ψ.map res :=
      Polynomial.eq_of_monic_of_associated hprod_monic hψbar_monic hprod_assoc
    rw [← h1, ← hprod_facSet, Finset.prod_coe_sort facSet (fun f ↦ f)]
  intro Q hQ
  exact Place.ramificationIdx_eq_one_of_prod_eq_map_residue hF P hy hmin
    (γ := fun f : facSet ↦ (f : P.ResidueField[X]))
    (fun f ↦ hfac_monic f.val f.property)
    (fun f ↦ UniqueFactorizationMonoid.irreducible_of_normalized_factor f.val
      (Multiset.mem_toFinset.mp f.property))
    Subtype.val_injective hprod_eq hQ

/-- **Local-to-global idele norm membership**: if `L / F` is unramified outside `S` and an idele
`a` is a local norm at each `P ∈ S` (from one chosen place `qP P` above `P`) and a local unit
outside `S`, then `a` lies in the range of `ffIdeleNorm k F L hF`. -/
theorem mem_range_ffIdeleNorm_of_local_norms [Finite k] [FiniteDimensional F L]
    (hF : IsFunctionField k F) {S : Finset (Place k F)}
    (qP : ∀ P : Place k F, {Q : Place k L // Q.restrict k F = P})
    (hunram : ∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1)
    {a : FunctionFieldIdeleGroup k F}
    (hS : ∀ P ∈ S,
      let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      let _ := P.finiteDimensional_completion (qP P).val (qP P).property
      ∃ u : (qP P).val.Completionˣ, Algebra.normUnits P.Completion u = ideleCoordUnit P a)
    (hout : ∀ P ∉ S, P.completionPlace.ord (a.val P) = 0) :
    a ∈ (ffIdeleNorm k F L hF).toMonoidHom.range := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have hfin_above : {Q : Place k L | Q.restrict k F ∈ S}.Finite :=
    (S.finite_toSet.biUnion fun P _ ↦
      Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).subset fun Q hQ ↦
        Set.mem_iUnion₂.mpr ⟨Q.restrict k F, hQ, rfl⟩
  have hlift (P : Place k F) :
      ∃ u : (qP P).val.Completionˣ,
        (let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
          let _ := P.finiteDimensional_completion (qP P).val (qP P).property
          Algebra.normUnits P.Completion u = ideleCoordUnit P a) ∧
        (P ∉ S → (u : (qP P).val.Completion) ∈ (qP P).val.completionPlace.integers ∧
          ((u⁻¹ : (qP P).val.Completionˣ) : (qP P).val.Completion) ∈
            (qP P).val.completionPlace.integers) := by
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    let _ := isNonarchimedeanLocalField_completion hF P
    let _ := isNonarchimedeanLocalField_completion hL (qP P).val
    have _ : ValuativeExtension P.Completion (qP P).val.Completion :=
      completionValuativeExtension P (qP P).val (qP P).property
    by_cases hPS : P ∈ S
    · obtain ⟨u, hu⟩ := hS P hPS
      exact ⟨u, hu, fun hnot ↦ (hnot hPS).elim⟩
    · have _ : TauCeti.IsUnramified P.Completion (qP P).val.Completion :=
        (isUnramified_completion_iff P (qP P).val (qP P).property).mpr
          (hunram (qP P).val ((qP P).property.symm ▸ hPS))
      have hmem0 : ideleCoordUnit P a ∈ TauCeti.unitFiltration P.Completion 0 :=
        (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr (hout P hPS)
      rw [← TauCeti.map_normUnits_unitFiltration P.Completion (qP P).val.Completion 0] at hmem0
      obtain ⟨u, hu0, hunorm⟩ := hmem0
      have hordu : (qP P).val.completionPlace.ord (u : (qP P).val.Completion) = 0 :=
        (mem_unitFiltration_zero_completion_iff_ord_eq_zero (qP P).val).mp hu0
      refine ⟨u, hunorm, fun _ ↦
        ⟨(qP P).val.completionPlace.mem_integers_iff_ord_nonneg.mpr hordu.ge,
         (qP P).val.completionPlace.mem_integers_iff_ord_nonneg.mpr (by
          rw [Units.val_inv_eq_inv_val, (qP P).val.completionPlace.ord_inv, hordu, neg_zero])⟩⟩
  let uP (P : Place k F) : (qP P).val.Completionˣ := (hlift P).choose
  let yfun : ∀ Q : Place k L, Q.Completion := fun Q ↦
    if h : Q = (qP (Q.restrict k F)).val then
      h ▸ (uP (Q.restrict k F) : (qP (Q.restrict k F)).val.Completion)
    else 1
  let yinvfun : ∀ Q : Place k L, Q.Completion := fun Q ↦
    if h : Q = (qP (Q.restrict k F)).val then
      h ▸ (((uP (Q.restrict k F))⁻¹ : (qP (Q.restrict k F)).val.Completionˣ) :
        (qP (Q.restrict k F)).val.Completion)
    else 1
  have hmem_eqRec {P₁ P₂ : Place k L} (h : P₁ = P₂) {x : P₂.Completion}
      (hx : x ∈ P₂.completionPlace.integers) :
      (h ▸ x : P₁.Completion) ∈ P₁.completionPlace.integers := by subst h; exact hx
  have hmul_eqRec {P₁ P₂ : Place k L} (h : P₁ = P₂) (v : P₂.Completionˣ) :
      (h ▸ (v : P₂.Completion) : P₁.Completion) *
        (h ▸ ((v⁻¹ : P₂.Completionˣ) : P₂.Completion) : P₁.Completion) = 1 := by
    subst h; exact Units.mul_inv v
  have hy_mem : ∀ᶠ Q : Place k L in Filter.cofinite, yfun Q ∈ Q.completionPlace.integers := by
    refine Filter.mem_cofinite.mpr (hfin_above.subset fun Q hQ ↦ ?_)
    change Q.restrict k F ∈ S
    by_contra hnot
    apply hQ
    change yfun Q ∈ Q.completionPlace.integers
    dsimp only [yfun]
    split_ifs with h
    · exact hmem_eqRec h ((hlift (Q.restrict k F)).choose_spec.2 hnot).1
    · exact one_mem _
  have hyinv_mem : ∀ᶠ Q : Place k L in Filter.cofinite,
      yinvfun Q ∈ Q.completionPlace.integers := by
    refine Filter.mem_cofinite.mpr (hfin_above.subset fun Q hQ ↦ ?_)
    change Q.restrict k F ∈ S
    by_contra hnot
    apply hQ
    change yinvfun Q ∈ Q.completionPlace.integers
    dsimp only [yinvfun]
    split_ifs with h
    · exact hmem_eqRec h ((hlift (Q.restrict k F)).choose_spec.2 hnot).2
    · exact one_mem _
  let yAd : FunctionFieldAdeleRing k L := ⟨yfun, hy_mem⟩
  let yInvAd : FunctionFieldAdeleRing k L := ⟨yinvfun, hyinv_mem⟩
  have hy_mul : yAd * yInvAd = 1 := by
    ext Q
    change yfun Q * yinvfun Q = 1
    dsimp only [yfun, yinvfun]
    split_ifs with h
    · exact hmul_eqRec h (uP (Q.restrict k F))
    · exact mul_one 1
  let y : FunctionFieldIdeleGroup k L := ⟨yAd, yInvAd, hy_mul, mul_comm yAd yInvAd ▸ hy_mul⟩
  refine ⟨y, Units.ext ?_⟩
  ext P
  change (ffIdeleNorm k F L hF y).val P = a.val P
  rw [coe_ffIdeleNorm, ffAdeleNorm_apply, finprod_eq_single _ (qP P)]
  · change (let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
      Algebra.norm P.Completion (yfun (qP P).val)) = a.val P
    have heqRec_apply : ∀ {P₁ P₂ : Place k F} (hP : P₁ = P₂)
        (hQ : (qP P₂).val = (qP P₁).val),
        (hQ ▸ (uP P₁ : (qP P₁).val.Completion)) = (uP P₂ : (qP P₂).val.Completion) := by
      rintro P₁ _ rfl _; rfl
    have hyval : yfun (qP P).val = (uP P : (qP P).val.Completion) := by
      dsimp only [yfun]
      have hcond : (qP P).val = (qP ((qP P).val.restrict k F)).val := by rw [(qP P).property]
      simp only [hcond, ↓reduceDIte]
      exact heqRec_apply (qP P).property hcond
    rw [hyval]
    let _ := P.completionExtensionAlgebra (qP P).val (qP P).property
    let _ := P.finiteDimensional_completion (qP P).val (qP P).property
    have hnm := congrArg Units.val (hlift P).choose_spec.1
    simpa [uP, ideleCoordUnit_val, Algebra.coe_normUnits] using hnm
  · rintro ⟨Q, hQP⟩ hne
    change (let _ := P.completionExtensionAlgebra Q hQP
      Algebra.norm P.Completion (yfun Q)) = 1
    have hQne : Q ≠ (qP (Q.restrict k F)).val := by
      intro heq
      have h1 : Q = (qP P).val := by rwa [hQP] at heq
      exact hne (Subtype.ext h1)
    dsimp only [yfun]
    simp only [hQne, ↓reduceDIte]
    let _ := P.completionExtensionAlgebra Q hQP
    exact map_one _

end UnramifiedAndNorms

/-! ### 6. Abelian norm index and finite compositum norm intersection -/

section AbelianNorms

variable {Fq F : Type} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]

private theorem fixedField_eq_classField (V : OpenNormalSubgroup (AbsoluteGaloisGroup F)) :
    IntermediateField.fixedField V.toSubgroup = classField F V :=
  IntermediateField.ext fun _ ↦ by
    rw [mem_classField, IntermediateField.mem_fixedField_iff]; exact Iff.rfl

/-- Exact norm index for any finite abelian Galois extension `L / F` of global function fields:
`[C_F : N_{L/F}(C_L)] = [L : F]`. -/
theorem index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian {L : Type} [Field L]
    [Algebra Fq L] [Algebra F L] [IsScalarTower Fq F L] [FiniteDimensional F L]
    [IsGalois F L] [IsMulCommutative (L ≃ₐ[F] L)] (hF : IsFunctionField Fq F) :
    (ffIdeleClassNorm (L := L) hF).toMonoidHom.range.index = Module.finrank F L := by
  let _ : Algebra Fq (SeparableClosure F) :=
    ((algebraMap F (SeparableClosure F)).comp (algebraMap Fq F)).toAlgebra
  have _ : IsScalarTower Fq F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ι : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup F) := fixingOpenNormalSubgroup F L
  have hE : classField F V = ι.fieldRange := classField_fixingOpenNormalSubgroup ι
  let e : L ≃ₐ[F] classField F V :=
    (AlgEquiv.ofInjectiveField ι).trans (IntermediateField.equivOfEq hE.symm)
  have _ : IsMulCommutative (classField F V ≃ₐ[F] classField F V) :=
    (AlgEquiv.autCongr e).surjective.isMulCommutative
  have hV : V.IsAbelianClassFieldLayer := by
    rw [OpenNormalSubgroup.isAbelianClassFieldLayer_iff_isMulCommutative]
    let eG := (galClassFieldEquiv V).trans (NormalLayer.galOfOpenNormalEquiv V)
    exact eG.surjective.isMulCommutative
  let EΩ : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := classField F V
      isGalois := inferInstance
      finiteDimensional := inferInstance }
  have hrange_eq : (ffIdeleClassNorm (L := L) hF).toMonoidHom.range =
      (ffIdeleClassNorm (L := EΩ.toIntermediateField) hF).toMonoidHom.range :=
    range_ffIdeleClassNorm_eq_of_algEquiv hF e
  rw [hrange_eq]
  let cf := ffGlobalClassFormation hF
  let φ : FunctionFieldIdeleClassGroup hF →* (NormalLayer.ofOpenNormal V).Gal :=
    { toFun := fun c ↦ (cf.abelianArtinMap hV (ffGlobalGroundEquiv hF (.ofMul c))).toMul
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [ofMul_mul, map_add, map_add, toMul_add] }
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    obtain ⟨y, hy⟩ := cf.surjective_abelianArtinMap hV (.ofMul g)
    obtain ⟨c, rfl⟩ := (ffGlobalGroundEquiv hF).surjective y
    refine ⟨c.toMul, ?_⟩
    change (cf.abelianArtinMap hV (ffGlobalGroundEquiv hF (.ofMul c.toMul))).toMul = g
    rw [ofMul_toMul, hy, toMul_ofMul]
  have hVtop : IntermediateField.fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup =
      EΩ.toIntermediateField := by
    rw [NormalLayer.top_ofOpenNormal]
    exact fixedField_eq_classField V
  have hφ_ker :
      φ.ker = (ffIdeleClassNorm (L := EΩ.toIntermediateField) hF).toMonoidHom.range := by
    ext c
    rw [MonoidHom.mem_ker]
    change (cf.abelianArtinMap hV (ffGlobalGroundEquiv hF (.ofMul c))).toMul = 1 ↔ _
    rw [← toMul_zero, Additive.toMul.injective.eq_iff, cf.abelianArtinMap_eq_zero_iff hV,
      Formation.mem_normSubgroup]
    exact ffGlobalGroundEquiv_mem_normSubgroup_iff hF EΩ hVtop c
  rw [← hφ_ker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj,
    Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hcard : Nat.card (NormalLayer.ofOpenNormal V).Gal = Module.finrank F (classField F V) := by
    rw [← Nat.card_congr (galClassFieldEquiv V).toEquiv, IsGalois.card_aut_eq_finrank]
  rw [hcard, ← e.toLinearEquiv.finrank_eq]

variable [Algebra Fq (SeparableClosure F)] [IsScalarTower Fq F (SeparableClosure F)]

/-- Norm subgroup of a binary compositum of finite abelian Galois subextensions is the
intersection of the two norm subgroups. -/
theorem range_ffIdeleClassNorm_sup_eq_inf (hF : IsFunctionField Fq F)
    (E₁ E₂ : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F E₁] [IsGalois F E₁] [IsMulCommutative (E₁ ≃ₐ[F] E₁)]
    [FiniteDimensional F E₂] [IsGalois F E₂] [IsMulCommutative (E₂ ≃ₐ[F] E₂)] :
    (ffIdeleClassNorm (L := ↥(E₁ ⊔ E₂)) hF).toMonoidHom.range =
      (ffIdeleClassNorm (L := E₁) hF).toMonoidHom.range ⊓
        (ffIdeleClassNorm (L := E₂) hF).toMonoidHom.range := by
  obtain ⟨V₁, hV₁_eq⟩ := (exists_classField_eq_iff E₁).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨V₂, hV₂_eq⟩ := (exists_classField_eq_iff E₂).mpr ⟨inferInstance, inferInstance⟩
  have hV₂ : V₂.IsAbelianClassFieldLayer := by
    rw [OpenNormalSubgroup.isAbelianClassFieldLayer_iff_isMulCommutative]
    let e2 := IntermediateField.equivOfEq hV₂_eq
    have _ : IsMulCommutative (classField F V₂ ≃ₐ[F] classField F V₂) :=
      (AlgEquiv.autCongr e2.symm).surjective.isMulCommutative
    exact ((galClassFieldEquiv V₂).trans (NormalLayer.galOfOpenNormalEquiv V₂)).surjective
      |>.isMulCommutative
  have hsup_eq : classField F (V₁ ⊓ V₂) = E₁ ⊔ E₂ := by
    apply le_antisymm
    · rw [← hV₁_eq, ← hV₂_eq]
      let Lsup : IntermediateField F (SeparableClosure F) := classField F V₁ ⊔ classField F V₂
      have _ : FiniteDimensional F Lsup := inferInstance; have _ : IsGalois F Lsup := inferInstance
      obtain ⟨W, hW⟩ := (exists_classField_eq_iff Lsup).mpr ⟨inferInstance, inferInstance⟩
      change classField F (V₁ ⊓ V₂) ≤ Lsup
      rw [← hW, classField_le_classField_iff]
      exact le_inf ((classField_le_classField_iff F W V₁).mp (hW.symm ▸ le_sup_left))
        ((classField_le_classField_iff F W V₂).mp (hW.symm ▸ le_sup_right))
    · exact sup_le
        (hV₁_eq ▸ (classField_le_classField_iff F (V₁ ⊓ V₂) V₁).mpr inf_le_left)
        (hV₂_eq ▸ (classField_le_classField_iff F (V₁ ⊓ V₂) V₂).mpr inf_le_right)
  let E₁Ω : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := E₁, isGalois := inferInstance, finiteDimensional := inferInstance }
  let E₂Ω : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := E₂, isGalois := inferInstance, finiteDimensional := inferInstance }
  let E₁₂Ω : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := E₁ ⊔ E₂, isGalois := inferInstance,
      finiteDimensional := inferInstance }
  have htop (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
      (E : FiniteGaloisIntermediateField F (SeparableClosure F))
      (hE : classField F V = E.toIntermediateField) :
      IntermediateField.fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E := by
    rw [NormalLayer.top_ofOpenNormal, fixedField_eq_classField]; exact hE
  have hmem (E : FiniteGaloisIntermediateField F (SeparableClosure F))
      (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
      (hE : classField F V = E.toIntermediateField) (c : FunctionFieldIdeleClassGroup hF) :
      ffGlobalGroundEquiv hF (.ofMul c) ∈ (ffGlobalFormation hF).normSubgroup V ↔
        c ∈ (ffIdeleClassNorm (L := E) hF).toMonoidHom.range := by
    rw [Formation.mem_normSubgroup]
    exact ffGlobalGroundEquiv_mem_normSubgroup_iff hF E (htop V E hE) c
  have hnorm_inf := (ffGlobalClassFormation hF).normSubgroup_inf_of_isAbelian (V := V₁) hV₂
  ext c
  have heq :
      ffGlobalGroundEquiv hF (.ofMul c) ∈ (ffGlobalFormation hF).normSubgroup (V₁ ⊓ V₂) ↔
      ffGlobalGroundEquiv hF (.ofMul c) ∈ (ffGlobalFormation hF).normSubgroup V₁ ∧
        ffGlobalGroundEquiv hF (.ofMul c) ∈ (ffGlobalFormation hF).normSubgroup V₂ := by
    rw [hnorm_inf, Submodule.mem_inf]
  exact (hmem E₁₂Ω _ hsup_eq c).symm.trans
    (heq.trans (and_congr (hmem E₁Ω _ hV₁_eq c) (hmem E₂Ω _ hV₂_eq c)))

/-- Binary compositum of finite abelian Galois subextensions is abelian. -/
theorem isMulCommutative_aut_sup (E₁ E₂ : IntermediateField F (SeparableClosure F))
    [IsGalois F E₁] [IsMulCommutative (E₁ ≃ₐ[F] E₁)]
    [IsGalois F E₂] [IsMulCommutative (E₂ ≃ₐ[F] E₂)] :
    IsMulCommutative (↥(E₁ ⊔ E₂) ≃ₐ[F] ↥(E₁ ⊔ E₂)) := by
  let M : IntermediateField F (SeparableClosure F) := E₁ ⊔ E₂
  have h₁ : E₁ ≤ M := le_sup_left
  have h₂ : E₂ ≤ M := le_sup_right
  let _ : Algebra E₁ M := (IntermediateField.inclusion h₁).toAlgebra
  let _ : Algebra E₂ M := (IntermediateField.inclusion h₂).toAlgebra
  have _ : IsScalarTower F E₁ M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion h₁).commutes x).symm
  have _ : IsScalarTower F E₂ M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion h₂).commutes x).symm
  let res' : (M ≃ₐ[F] M) →* (E₁ ≃ₐ[F] E₁) × (E₂ ≃ₐ[F] E₂) :=
    MonoidHom.prod (AlgEquiv.restrictNormalHom E₁) (AlgEquiv.restrictNormalHom E₂)
  have hinj : Function.Injective res' := by
    intro σ τ hστ
    have h1 (x : E₁) : σ ⟨x.val, h₁ x.property⟩ = τ ⟨x.val, h₁ x.property⟩ := by
      have h : ((σ.restrictNormal E₁ x : E₁) : SeparableClosure F) =
          ((τ.restrictNormal E₁ x : E₁) : SeparableClosure F) :=
        congrArg (fun p ↦ ((p.1 x : E₁) : SeparableClosure F)) hστ
      have hσ := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ E₁ x)
      have hτ := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes τ E₁ x)
      exact Subtype.ext (hσ.symm.trans (h.trans hτ))
    have h2 (x : E₂) : σ ⟨x.val, h₂ x.property⟩ = τ ⟨x.val, h₂ x.property⟩ := by
      have h : ((σ.restrictNormal E₂ x : E₂) : SeparableClosure F) =
          ((τ.restrictNormal E₂ x : E₂) : SeparableClosure F) :=
        congrArg (fun p ↦ ((p.2 x : E₂) : SeparableClosure F)) hστ
      have hσ := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ E₂ x)
      have hτ := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes τ E₂ x)
      exact Subtype.ext (hσ.symm.trans (h.trans hτ))
    let K_eq : IntermediateField F (SeparableClosure F) :=
      { (AlgHom.equalizer (M.val.comp σ.toAlgHom) (M.val.comp τ.toAlgHom)).map M.val with
        inv_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          change (σ x : SeparableClosure F) = (τ x : SeparableClosure F) at hx
          refine ⟨x⁻¹, ?_, map_inv₀ M.val x⟩
          change (σ x⁻¹ : SeparableClosure F) = (τ x⁻¹ : SeparableClosure F)
          rw [map_inv₀, map_inv₀]
          exact congrArg (fun z : M ↦ (z⁻¹ : SeparableClosure F)) (Subtype.ext hx) }
    have hle : M ≤ K_eq := sup_le
      (fun x hx ↦ ⟨⟨x, h₁ hx⟩, congrArg Subtype.val (h1 ⟨x, hx⟩), rfl⟩)
      (fun x hx ↦ ⟨⟨x, h₂ hx⟩, congrArg Subtype.val (h2 ⟨x, hx⟩), rfl⟩)
    exact AlgEquiv.ext fun x ↦ by
      obtain ⟨y, hy, hyx⟩ := hle x.property
      have hxy : y = x := Subtype.ext hyx
      exact Subtype.ext (hxy ▸ hy)
  have _ : IsMulCommutative ((E₁ ≃ₐ[F] E₁) × (E₂ ≃ₐ[F] E₂)) :=
    ⟨⟨fun p q ↦ Prod.ext (IsMulCommutative.is_comm.comm p.1 q.1)
      (IsMulCommutative.is_comm.comm p.2 q.2)⟩⟩
  exact ⟨⟨fun σ τ ↦ hinj (by rw [map_mul, map_mul, IsMulCommutative.is_comm.comm])⟩⟩

/-- Finite compositum of finite subextensions is finite-dimensional. -/
theorem finiteDimensional_biSup {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField F (SeparableClosure F)) [∀ i, FiniteDimensional F (E i)] :
    FiniteDimensional F ↥(⨆ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    rw [h]; exact inferInstance
  | insert a t _ ih =>
    have h : (⨆ i ∈ insert a t, E i) = E a ⊔ ⨆ i ∈ t, E i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [h]; exact inferInstance

/-- Finite compositum of finite Galois subextensions is Galois. -/
theorem isGalois_biSup {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField F (SeparableClosure F))
    [∀ i, FiniteDimensional F (E i)] [∀ i, IsGalois F (E i)] :
    IsGalois F ↥(⨆ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    rw [h]; exact inferInstance
  | insert a t _ ih =>
    have h : (⨆ i ∈ insert a t, E i) = E a ⊔ ⨆ i ∈ t, E i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have _ := finiteDimensional_biSup t E
    rw [h]; exact inferInstance

/-- Finite compositum of finite abelian Galois subextensions is abelian. -/
theorem isMulCommutative_aut_biSup {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField F (SeparableClosure F))
    [∀ i, FiniteDimensional F (E i)] [∀ i, IsGalois F (E i)]
    [∀ i, IsMulCommutative (E i ≃ₐ[F] E i)] :
    IsMulCommutative (↥(⨆ i ∈ s, E i) ≃ₐ[F] ↥(⨆ i ∈ s, E i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    let ebot := (IntermediateField.equivOfEq hbot).trans
      (IntermediateField.botEquiv F (SeparableClosure F))
    have _ : Subsingleton (↥(⨆ i ∈ (∅ : Finset ι), E i) ≃ₐ[F]
        ↥(⨆ i ∈ (∅ : Finset ι), E i)) :=
      (AlgEquiv.autCongr ebot).toEquiv.subsingleton
    exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  | insert a t _ ih =>
    have hEq : (⨆ i ∈ insert a t, E i) = E a ⊔ ⨆ i ∈ t, E i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have _ := finiteDimensional_biSup t E
    have _ := isGalois_biSup t E
    have _ := ih
    have _ := isMulCommutative_aut_sup (E a) (⨆ i ∈ t, E i)
    exact (AlgEquiv.autCongr (IntermediateField.equivOfEq hEq).symm).surjective.isMulCommutative

/-- Norm subgroup of a finite compositum of finite abelian Galois subextensions is the
intersection of their norm subgroups. -/
theorem range_ffIdeleClassNorm_biSup_eq_biInf {ι : Type*} (hF : IsFunctionField Fq F)
    (s : Finset ι) (E : ι → IntermediateField F (SeparableClosure F))
    [∀ i, FiniteDimensional F (E i)] [∀ i, IsGalois F (E i)]
    [∀ i, IsMulCommutative (E i ≃ₐ[F] E i)] [FiniteDimensional F ↥(⨆ i ∈ s, E i)] :
    (ffIdeleClassNorm (L := ↥(⨆ i ∈ s, E i)) hF).toMonoidHom.range =
      ⨅ i ∈ s, (ffIdeleClassNorm (L := E i) hF).toMonoidHom.range := by
  classical
  suffices hmain : ∀ (s : Finset ι) (M : IntermediateField F (SeparableClosure F))
      [FiniteDimensional F M], M = (⨆ i ∈ s, E i) →
      (ffIdeleClassNorm (L := M) hF).toMonoidHom.range =
        ⨅ i ∈ s, (ffIdeleClassNorm (L := E i) hF).toMonoidHom.range from hmain s _ rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ hM
    have hbot : M = ⊥ := hM.trans (by simp)
    simp only [Finset.notMem_empty, iInf_false, iInf_top]
    let ebot : M ≃ₐ[F] F :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv F (SeparableClosure F))
    rw [range_ffIdeleClassNorm_eq_of_algEquiv hF ebot]
    have _ : IsMulCommutative (F ≃ₐ[F] F) := ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    have hidx := index_range_ffIdeleClassNorm_eq_finrank_of_isAbelian (L := F) hF
    rw [Module.finrank_self] at hidx
    exact Subgroup.index_eq_one.mp hidx
  | insert a t _ ih =>
    intro M _ hM
    have hEq : M = E a ⊔ ⨆ i ∈ t, E i := hM.trans (by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left])
    have hEq' : (⨅ i ∈ insert a t, (ffIdeleClassNorm (L := E i) hF).toMonoidHom.range) =
        (ffIdeleClassNorm (L := E a) hF).toMonoidHom.range ⊓
          ⨅ i ∈ t, (ffIdeleClassNorm (L := E i) hF).toMonoidHom.range := by
      simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    have _ := finiteDimensional_biSup t E
    have _ := isGalois_biSup t E
    have _ := isMulCommutative_aut_biSup t E
    rw [hEq', ← ih (⨆ i ∈ t, E i) rfl,
      range_ffIdeleClassNorm_eq_of_algEquiv hF (IntermediateField.equivOfEq hEq),
      range_ffIdeleClassNorm_sup_eq_inf hF (E a) (⨆ i ∈ t, E i)]

end AbelianNorms

end TauCeti.FunctionField
