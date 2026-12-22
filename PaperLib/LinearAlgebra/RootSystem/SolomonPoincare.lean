/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.ExponentHeightConjugacy
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.GroupTheory.Coxeter.Poincare
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
import TauCeti.LinearAlgebra.RootSystem.DominantCone
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating

/-!
# Solomon's Theorem, Poincaré Polynomials of Weyl Groups, and Macdonald's Identity

Proves Solomon's product formula for the Poincaré polynomial of every finite crystallographic Weyl
group in terms of its Coxeter exponents by combining Macdonald's Weyl Poincaré-polynomial identity
with root-height/exponent conjugacy (`RootPairing.Base.macdonald_q_prod_eq`), and deduces both the
cleared-denominator and field forms of the Solomon–Macdonald identity.

## References

* Gennadiy Ilyuta, *The generalized Gassert-Shor formula as combinatorial Stokes theorem*,
  arXiv:2012.11505 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

section MacdonaldHelpers

open TauCeti AddMonoidAlgebra RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

private lemma eq_zero_of_neg_mem_posRootCone_of_mem_openDotChamber
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] {y : M}
    (hcone : -y ∈ posRootCone P b) (hdom : y ∈ openDotDominantChamber P b) : y = 0 := by
  have hzero : -y = 0 := by
    refine eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos b hcone fun i hi ↦ ?_
    obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone P b hcone i
    have hlt : P.coroot' i (-y) < 1 := by
      have h0 := (mem_openDotDominantChamber_iff_neg_one_lt_coroot' P b y).mp hdom i hi
      rw [map_neg]
      linarith
    rw [hm] at hlt ⊢
    have hm1 : m < 1 := by exact_mod_cast hlt
    exact_mod_cast (by omega : m ≤ 0)
  exact neg_eq_zero.mp hzero

private lemma weylDenominator_eq_weylNumerator_zero_aux
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup] :
    weylDenominator P b = weylNumerator P b 0 := by
  have := P.flip_isReduced
  exact (isDotAlternating_weylDenominator P b).eq_weylNumerator
    (zero_mem_openDotDominantChamber P b) (coeff_weylDenominator_zero P b)
    fun _ hx hne ↦ eq_zero_of_neg_mem_posRootCone_of_mem_openDotChamber P b
      (neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero P b hne) hx

private def halfSystem [CharZero R] (S : Finset ι) (j : ι) : Prop :=
  (b.IsPos j ∧ j ∉ S) ∨ (¬ b.IsPos j ∧ P.reflectionPerm j j ∈ S)

omit [Finite ι] in
private lemma halfSystem_reflectionPerm_self_iff [CharZero R] (S : Finset ι) (j : ι) :
    halfSystem P b S (P.reflectionPerm j j) ↔ ¬ halfSystem P b S j := by
  let := P.indexNeg
  simp only [halfSystem, ← indexNeg_neg, neg_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
  by_cases hj : b.IsPos j <;> simp [hj]

open Classical in
private lemma filter_not_halfSystem [CharZero R] {S : Finset ι} (hS : S ⊆ posRootsFinset P b) :
    (posRootsFinset P b).filter (fun j ↦ ¬ halfSystem P b S j) = S := by
  ext j
  by_cases hj : b.IsPos j
  · simp [halfSystem, hj, mem_posRoots]
  · simp only [Finset.mem_filter, mem_posRootsFinset, mem_posRoots, hj, false_and, false_iff]
    exact fun hjS ↦ hj (by simpa using hS hjS)

private lemma eq_inversionsFinset_of_forall_halfSystem [CharZero R] {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) (w : P.weylGroup)
    (hall : ∀ j, b.IsPos j → halfSystem P b S (P.weylGroupToPerm w⁻¹ j)) :
    S = inversionsFinset P b w := by
  let := P.indexNeg
  have hπ (j : ι) : P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w j) = j := by
    simp [map_inv, Equiv.Perm.inv_def]
  ext i
  rw [mem_inversionsFinset, mem_inversions]
  constructor
  · intro hi
    have hipos : b.IsPos i := by simpa using hS hi
    refine ⟨hipos, fun hneg ↦ ?_⟩
    have := hall _ hneg
    simp only [hπ, halfSystem, hipos, true_and, not_true_eq_false, false_and, or_false] at this
    exact this hi
  · rintro ⟨hipos, hneg⟩
    have := hall _ ((RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg)
    rw [← weylGroupToPerm_neg, hπ, indexNeg_neg, halfSystem_reflectionPerm_self_iff] at this
    simpa [halfSystem, hipos] using this

open Classical in
private lemma smul_weylVector_sub_sum_root [CharZero R] [Invertible (2 : R)] (w : P.weylGroup)
    {S : Finset ι} (hS : S ⊆ posRootsFinset P b) :
    w • (weylVector P b - ∑ i ∈ S, P.root i) = weylVector P b - ∑ j ∈ (posRootsFinset P b).filter
      (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j)), P.root j := by
  classical
  let := P.indexNeg
  have := Fintype.ofFinite ι
  have hp' (j : ι) : halfSystem P b S (P.weylGroupToPerm w⁻¹ (P.reflectionPerm j j)) ↔
      ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j) := by
    rw [← indexNeg_neg, weylGroupToPerm_neg, indexNeg_neg, halfSystem_reflectionPerm_self_iff]
  have h := congrArg (w • ·) (sum_root_filter_of_neg_iff P b (halfSystem P b S)
    (halfSystem_reflectionPerm_self_iff P b S))
  simp only [filter_not_halfSystem P b hS] at h
  rw [smul_sum_root_filter, sum_root_filter_of_neg_iff P b _ hp'] at h
  have h2 : (2 : R) • (w • (weylVector P b - ∑ i ∈ S, P.root i)) =
      (2 : R) • (weylVector P b - ∑ j ∈ (posRootsFinset P b).filter
        (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j)), P.root j) := by
    rw [← smul_comm w (2 : R), smul_sub (2 : R), two_smul_weylVector, ← h, smul_sub,
      two_smul_weylVector]
  simpa only [smul_smul, invOf_mul_self, one_smul] using congrArg (⅟(2 : R) • ·) h2

private lemma eq_inversionsFinset_of_dotAction_mem
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] (w : P.weylGroup) {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b)
    (h : dotAction P b w (-∑ i ∈ S, P.root i) ∈ openDotDominantChamber P b) :
    S = inversionsFinset P b w := by
  classical
  set A := (posRootsFinset P b).filter
    (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j))
  have hA : A ⊆ posRootsFinset P b := Finset.filter_subset _ _
  have hdot : dotAction P b w (-∑ i ∈ S, P.root i) = -∑ i ∈ A, P.root i := by
    rw [dotAction_def, neg_add_eq_sub, smul_weylVector_sub_sum_root P b w hS]
    abel
  rw [hdot] at h
  refine eq_inversionsFinset_of_forall_halfSystem P b hS w fun j hj ↦ ?_
  by_contra hcon
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨by simpa using hj, hcon⟩
  have hcone : ∑ i ∈ A, P.root i ∈ posRootCone P b :=
    AddSubmonoid.sum_mem _ fun i hi ↦
      root_mem_posRootCone_of_mem_posRoots P b ((mem_posRootsFinset P b i).mp (hA hi))
  have hzero : ∑ i ∈ A, P.root i = 0 := by
    simpa using eq_zero_of_neg_mem_posRootCone_of_mem_openDotChamber P b
      (by simpa using hcone) h
  exact sum_root_ne_zero_of_mem_posRoots P b (f := id) ⟨j, hjA⟩
    (fun i hi ↦ (mem_posRootsFinset P b i).mp (hA hi)) hzero

private lemma weylNumerator_neg_sum_inversionsFinset_aux
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup] (w : P.weylGroup) :
    weylNumerator P b (-∑ i ∈ inversionsFinset P b w, P.root i) =
      (weylSign P b w : ℤ) • weylDenominator P b := by
  rw [← dotAction_inv_zero, weylNumerator_dotAction, ← weylDenominator_eq_weylNumerator_zero_aux,
    map_inv, Int.units_inv_eq_self]

private lemma weylNumerator_neg_sum_eq_zero_aux
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup] {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) (h : ∀ w : P.weylGroup, inversionsFinset P b w ≠ S) :
    weylNumerator P b (-∑ i ∈ S, P.root i) = 0 := by
  refine (isDotAlternating_weylNumerator P b _).eq_of_coeff_openDotDominantChamber_eq
    (Submodule.zero_mem _) fun x hx ↦ ?_
  rw [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  refine coeff_weylNumerator_eq_zero P b fun w hw ↦ h w ?_
  exact (eq_inversionsFinset_of_dotAction_mem P b w hS (hw ▸ hx)).symm

private lemma prod_one_sub_mul_map_single [CharZero R] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) (w : P.weylGroup) :
    ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1)) =
      ∑ S ∈ (posRootsFinset P b).powerset,
        (-q) ^ S.card * φ (single (-(w • ∑ i ∈ S, P.root i)) 1) := by
  classical
  simp_rw [sub_eq_neg_add (1 : A), ← neg_mul]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
    prod_single]
  simp [Finset.smul_sum]

private lemma sum_weylSign_smul_map_mul_prod_eq_aux
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) :
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
        ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
      (∑ w : P.weylGroup, q ^ (weylCoxeterSystem P b).length w) * φ (weylDenominator P b) := by
  classical
  have hexpand : ∀ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
      ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
        ∑ S ∈ (posRootsFinset P b).powerset, (-q) ^ S.card *
          φ (single (dotAction P b w (-∑ i ∈ S, P.root i)) (weylSign P b w : ℤ)) := by
    intro w
    rw [prod_one_sub_mul_map_single, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hdot : dotAction P b w 0 + -(w • ∑ i ∈ S, P.root i) =
        dotAction P b w (-∑ i ∈ S, P.root i) := by
      rw [dotAction_def, dotAction_def, zero_add, smul_add, smul_neg]
      abel
    rw [mul_left_comm, ← mul_smul_comm, ← map_mul, ← map_zsmul, single_mul_single, hdot]
    simp [smul_single]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← map_sum, ← weylNumerator_def]
  have hsub : Finset.univ.image (fun w ↦ inversionsFinset P b w) ⊆
      (posRootsFinset P b).powerset := by
    intro S hS
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powerset.mpr (inversionsFinset_subset_posRootsFinset P b w)
  have hzero : ∀ S ∈ (posRootsFinset P b).powerset,
      S ∉ Finset.univ.image (fun w ↦ inversionsFinset P b w) →
      (-q) ^ S.card * φ (weylNumerator P b (-∑ i ∈ S, P.root i)) = 0 := by
    intro S hS hS'
    rw [weylNumerator_neg_sum_eq_zero_aux P b (Finset.mem_powerset.mp hS)
      fun w hw ↦ hS' (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩), map_zero, mul_zero]
  have := P.flip_isReduced
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (g := fun w ↦ inversionsFinset P b w)
      (inversionsFinset_injective P b).injOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weylNumerator_neg_sum_inversionsFinset_aux, map_zsmul, weylSign_apply,
    length_weylCoxeterSystem_eq, card_inversionsFinset]
  simp only [zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_neg_one, neg_neg]

private lemma macdonald_poincarePolynomial_mul_prod_eq_prod
    [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
    [P.IsReduced] [P.IsRootSystem] :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) *
        ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ (b.height i).toNat) =
      ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ ((b.height i).toNat + 1)) := by
  classical
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  let := P.indexNeg
  let φ : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ R :=
    mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom)
  let ψ : Polynomial ℤ →+* AddMonoidAlgebra ℤ R := mapDomainRingHom ℤ (Nat.castAddMonoidHom R)
  have hφ (x : M) : φ (single x 1) = single (-heightLinearMap P b x) 1 := by simp [φ]
  have hψ (n : ℕ) : ψ (1 - Polynomial.X ^ n) = 1 - single (n : R) 1 := by
    rw [map_sub, map_one, map_pow, Polynomial.X_eq_single]
    simp [ψ, single_pow]
  have hht (i : ι) (hi : i ∈ posRootsFinset P b) :
      heightLinearMap P b (P.root i) = ((b.height i).toNat : R) := by
    have hpos : 0 < b.height i := b.isPos_iff.mp (by simpa using hi)
    rw [heightLinearMap_root, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  have key := sum_weylSign_smul_map_mul_prod_eq_aux P b φ (single (1 : R) 1)
  rw [Finset.sum_eq_single (1 : P.weylGroup) (fun w _ hw ↦ ?_) (by simp)] at key
  · have hψinj : Function.Injective ψ := mapDomain_injective (Nat.cast_injective (R := R))
    refine hψinj ?_
    have hW : ψ (poincarePolynomial (weylCoxeterSystem P b)) =
        ∑ w : P.weylGroup, single (1 : R) 1 ^ (weylCoxeterSystem P b).length w := by
      rw [poincarePolynomial_eq_sum, map_sum]
      simp [ψ, Polynomial.X_eq_single]
    rw [map_mul, map_prod, map_prod, hW]
    simp only [map_one, Units.val_one, one_smul, dotAction_one, hφ, ← one_def, one_mul,
      weylDenominator_def, map_prod, map_sub, map_neg, neg_neg, single_mul_single, mul_one] at key
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [hψ, ← hht i hi]]
    rw [← key]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hψ, Nat.cast_add, Nat.cast_one, hht i hi, add_comm]
  · obtain ⟨i, hi, hinv⟩ :=
      exists_mem_support_mem_inversions_of_ne_one (P := P) (b := b) (inv_ne_one.mpr hw)
    rw [mem_inversions] at hinv
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (i := -P.weylGroupToPerm w⁻¹ i) ?_ ?_))
    · rw [mem_posRootsFinset, mem_posRoots, RootPairing.Base.IsPos.neg_iff_not]
      exact hinv.2
    · rw [root_neg_index, ← weylGroup_apply_root, smul_neg, smul_inv_smul, neg_neg, hφ]
      simp [single_mul_single, heightLinearMap_root, b.height_one_of_mem_support hi, ← one_def]

end MacdonaldHelpers

section Helpers

private lemma poincarePolynomial_eq_of_matrix_equiv
    {B₁ B₂ W₁ W₂ : Type*} [Group W₁] [Group W₂] [Finite W₁] [Finite W₂]
    {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}
    (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂)
    (e : B₁ ≃ B₂) (hM : ∀ i j, M₁ i j = M₂ (e i) (e j)) :
    TauCeti.poincarePolynomial cs₁ = TauCeti.poincarePolynomial cs₂ := by
  classical
  have hM' : ∀ i j, M₂ i j = M₁ (e.symm i) (e.symm j) := fun i j ↦ by
    simpa only [Equiv.apply_symm_apply] using (hM (e.symm i) (e.symm j)).symm
  let φ : W₁ →* W₂ := cs₁.parabolicHom cs₂ hM; let ψ : W₂ →* W₁ := cs₂.parabolicHom cs₁ hM'
  have hinvL : ψ.comp φ = MonoidHom.id W₁ := cs₁.ext_simple fun i ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ,
      CoxeterSystem.parabolicHom_simple, Equiv.symm_apply_apply]
  have hinvR : φ.comp ψ = MonoidHom.id W₂ := cs₂.ext_simple fun i ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ,
      CoxeterSystem.parabolicHom_simple, Equiv.apply_symm_apply]
  let equivW : W₁ ≃* W₂ := ⟨⟨φ, ψ, DFunLike.congr_fun hinvL, DFunLike.congr_fun hinvR⟩, φ.map_mul⟩
  have := Fintype.ofFinite W₁; have := Fintype.ofFinite W₂
  rw [TauCeti.poincarePolynomial_eq_sum, TauCeti.poincarePolynomial_eq_sum]
  exact Fintype.sum_equiv equivW.toEquiv (fun w : W₁ ↦ (Polynomial.X : Polynomial ℤ) ^ cs₁.length w)
    (fun w : W₂ ↦ (Polynomial.X : Polynomial ℤ) ^ cs₂.length w) fun w ↦ by
      change Polynomial.X ^ cs₁.length w = Polynomial.X ^ cs₂.length (φ w)
      rw [cs₁.length_parabolicHom hM w]

private lemma poincarePolynomial_weyl_transfer
    {ι₁ R₁ M₁ N₁ ι₂ R₂ M₂ N₂ : Type*} [CommRing R₁] [CharZero R₁] [IsDomain R₁]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup N₁] [Module R₁ N₁] [Finite ι₁]
    (P₁ : RootPairing ι₁ R₁ M₁ N₁) [P₁.IsCrystallographic] [P₁.IsReduced] (b₁ : P₁.Base)
    [CommRing R₂] [CharZero R₂] [IsDomain R₂] [AddCommGroup M₂] [Module R₂ M₂]
    [AddCommGroup N₂] [Module R₂ N₂] [Finite ι₂]
    (P₂ : RootPairing ι₂ R₂ M₂ N₂) [P₂.IsCrystallographic] [P₂.IsReduced] (b₂ : P₂.Base)
    {t : TauCeti.DynkinType} (h₁ : TauCeti.HasCartanType P₁ b₁ t)
    (h₂ : TauCeti.HasCartanType P₂ b₂ t) [Finite P₁.weylGroup] [Finite P₂.weylGroup] :
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P₁ b₁) =
      TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P₂ b₂) := by
  obtain ⟨e₁, he₁⟩ := (TauCeti.hasCartanType_iff b₁ t).mp h₁
  obtain ⟨e₂, he₂⟩ := (TauCeti.hasCartanType_iff b₂ t).mp h₂
  refine poincarePolynomial_eq_of_matrix_equiv _ _ (e₁.trans e₂.symm) fun i j ↦ ?_
  rw [TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex e₁ he₁,
    TauCeti.coxeterMatrixOfBase_eq_coxeterMatrix_reindex e₂ he₂]; simp [CoxeterMatrix.reindex_apply]

end Helpers

namespace TauCeti.DynkinType

/-- **Solomon's Theorem** for the canonical rational root system of any valid `DynkinType`:
the Poincaré polynomial of the Weyl Coxeter system equals `∏ i, [eᵢ + 1]_X`. -/
theorem simplyConnected_poincarePolynomial_weylCoxeterSystem (t : DynkinType) (ht : t.Valid) :
    let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
    TauCeti.poincarePolynomial
        (TauCeti.weylCoxeterSystem (t.rationalRootSystem ht) (t.rationalBase ht)) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hmac := macdonald_poincarePolynomial_mul_prod_eq_prod P b
  let K := FractionRing (Polynomial ℤ)
  let φ : Polynomial ℤ →+* K := algebraMap (Polynomial ℤ) K
  let q : K := φ Polynomial.X
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℤ) K
  have hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1 := fun n hn heq ↦ by
    have hXn : (Polynomial.X : Polynomial ℤ) ^ n = 1 :=
      hφ_inj (by simpa [q, map_pow, map_one] using heq)
    have hdeg := congrArg Polynomial.natDegree hXn
    simp at hdeg; omega
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa [pow_one] using (hq 1 le_rfl).symm)
  have hL : φ (∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1)) =
      ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [eq_div_iff hq1]
    have hmul : QAnalogue.polyQInt ℤ (t.exponent i + 1) * (1 - Polynomial.X) =
        1 - (Polynomial.X : Polynomial ℤ) ^ (t.exponent i + 1) := by
      have hsub := QAnalogue.qInt_mul_sub_one (Polynomial.X : Polynomial ℤ) (t.exponent i + 1)
      rw [← QAnalogue.polyQInt_def] at hsub
      calc QAnalogue.polyQInt ℤ (t.exponent i + 1) * (1 - Polynomial.X)
          = -(QAnalogue.polyQInt ℤ (t.exponent i + 1) * (Polynomial.X - 1)) := by ring
        _ = -(Polynomial.X ^ (t.exponent i + 1) - 1) := by rw [hsub]
        _ = 1 - Polynomial.X ^ (t.exponent i + 1) := by ring
    simpa [q, map_mul, map_sub, map_one, map_pow] using congrArg φ hmul
  have hR_den : (∏ r ∈ TauCeti.posRootsFinset P b, (1 - q ^ (b.height r).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ sub_ne_zero.mpr <|
      (hq (b.height r).toNat (by
        have := TauCeti.one_le_height_of_mem_posRoots P b
          ((TauCeti.mem_posRootsFinset P b r).mp hr)
        omega)).symm
  have hR : φ (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ r ∈ TauCeti.posRootsFinset P b,
        (1 - q ^ ((b.height r).toNat + 1)) / (1 - q ^ (b.height r).toNat) := by
    rw [Finset.prod_div_distrib, eq_div_iff hR_den]
    simpa [q, map_mul, map_prod, map_sub, map_one, map_pow] using congrArg φ hmac
  exact hφ_inj (hR.trans ((RootPairing.Base.macdonald_q_prod_eq P b ht
    (t.hasCartanType_rationalRootSystem ht) hq).symm.trans hL.symm))

end TauCeti.DynkinType

namespace RootPairing.Base

/-- **Solomon's Theorem** for any finite reduced crystallographic root system of valid Cartan type:
the Poincaré polynomial of `TauCeti.weylCoxeterSystem P b` equals `∏ i, [eᵢ + 1]_X`. -/
theorem poincarePolynomial_weylCoxeterSystem {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t) :
    let _ := P.finite_weylGroup_of_base b
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) := by
  intro _; let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
  rw [poincarePolynomial_weyl_transfer P b (t.rationalRootSystem ht) (t.rationalBase ht) hcart
    (t.hasCartanType_rationalRootSystem ht)]
  exact t.simplyConnected_poincarePolynomial_weylCoxeterSystem ht

/-- **Cleared-Denominator Solomon–Macdonald Identity**: for any commutative ring `R'` and `q : R'`,
`(q - 1) ^ r * aeval q (poincarePolynomial (weylCoxeterSystem P b)) = ∏ i, (q ^ (eᵢ + 1) - 1)`. -/
theorem macdonald_eq_aeval_poincarePolynomial_cleared {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t)
    {R' : Type*} [CommRing R'] (q : R') :
    let _ := P.finite_weylGroup_of_base b
    (q - 1) ^ t.rank *
        Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) := by
  intro _; rw [poincarePolynomial_weylCoxeterSystem P b ht hcart, map_prod]
  simp only [QAnalogue.aeval_polyQInt]
  rw [show (q - 1) ^ t.rank = ∏ _ : Fin t.rank, (q - 1) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, QAnalogue.qInt_mul_sub_one]

/-- **Solomon–Macdonald Identity (Field Form)**: over any field `F` and `q : F` with `q ^ n ≠ 1`
for `n ≥ 1`, equates the evaluated Poincaré polynomial, both exponent `q`-products, and
Macdonald's positive-root height product. -/
theorem aeval_poincarePolynomial_eq_macdonald {ι R M N : Type*} [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hcart : TauCeti.HasCartanType P b t)
    {F : Type*} [Field F] {q : F} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) :
    let _ := P.finite_weylGroup_of_base b
    Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ r ∈ TauCeti.posRootsFinset P b,
          (q ^ ((b.height r).toNat + 1) - 1) / (q ^ (b.height r).toNat - 1) := by
  let _ := P.finite_weylGroup_of_base b
  have hq1 : (q - 1) ≠ 0 := sub_ne_zero.mpr (by simpa using hq 1 le_rfl)
  have hpow : Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) := by
    rw [poincarePolynomial_weylCoxeterSystem P b ht hcart, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [QAnalogue.aeval_polyQInt, eq_div_iff hq1, QAnalogue.qInt_mul_sub_one]
  have hneg : ∀ a b : F, (1 - a) / (1 - b) = (a - 1) / (b - 1) := fun a b ↦ by
    rw [← neg_sub a 1, ← neg_sub b 1, neg_div_neg_eq]
  have hflip : ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) :=
        Finset.prod_congr rfl fun _ _ ↦ hneg _ _
  exact ⟨hpow.trans hflip.symm, hpow, hpow.trans (hflip.symm.trans
    ((macdonald_q_prod_eq P b ht hcart hq).trans (Finset.prod_congr rfl fun _ _ ↦ hneg _ _)))⟩

end RootPairing.Base

/-! ## Non-Degenerate Positive Witnesses -/

namespace TauCeti.DynkinType

private lemma witness_eval_one (t : DynkinType) (ht : t.Valid) {r : ℕ} (hr : t.rank = r) (n : ℤ)
    (hn : ∏ i : Fin r, ((t.exponent (Fin.cast hr.symm i) : ℤ) + 1) = n) :
    let _ := (t.rationalRootSystem ht).finite_weylGroup_of_base (t.rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem
      (t.rationalRootSystem ht) (t.rationalBase ht))).eval 1 = n := by
  intro _; rw [simplyConnected_poincarePolynomial_weylCoxeterSystem t ht, Polynomial.eval_prod]
  simp only [QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one]
  exact (Fintype.prod_equiv (Fin.castOrderIso hr).toEquiv _ _ fun _ ↦ rfl).trans hn

/-- Non-degenerate witness on `A₃` (rank `3`, Weyl group order `24`). -/
theorem witness_solomonPoincare_A3 :
    let ht : (A 3).Valid := by decide
    let _ := ((A 3).rationalRootSystem ht).finite_weylGroup_of_base ((A 3).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((A 3).rationalRootSystem ht)
      ((A 3).rationalBase ht))).eval 1 = 24 := witness_eval_one _ _ (rank_A 3) 24 (by decide)

/-- Non-degenerate witness on `B₃` (rank `3`, Weyl group order `48`). -/
theorem witness_solomonPoincare_B3 :
    let ht : (B 3).Valid := by decide
    let _ := ((B 3).rationalRootSystem ht).finite_weylGroup_of_base ((B 3).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((B 3).rationalRootSystem ht)
      ((B 3).rationalBase ht))).eval 1 = 48 := witness_eval_one _ _ (rank_B 3) 48 (by decide)

/-- Non-degenerate witness on `D₄` (rank `4`, Weyl group order `192`). -/
theorem witness_solomonPoincare_D4 :
    let ht : (D 4).Valid := by decide
    let _ := ((D 4).rationalRootSystem ht).finite_weylGroup_of_base ((D 4).rationalBase ht)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem ((D 4).rationalRootSystem ht)
      ((D 4).rationalBase ht))).eval 1 = 192 := witness_eval_one _ _ (rank_D 4) 192 (by decide)

/-- Non-degenerate witness on `G₂` (rank `2`, Weyl group order `12`). -/
theorem witness_solomonPoincare_G2 :
    let _ := (G2.rationalRootSystem valid_G2).finite_weylGroup_of_base (G2.rationalBase valid_G2)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (G2.rationalRootSystem valid_G2)
      (G2.rationalBase valid_G2))).eval 1 = 12 := witness_eval_one _ _ rank_G2 12 (by decide)

/-- Non-degenerate witness on `F₄` (rank `4`, Weyl group order `1152`). -/
theorem witness_solomonPoincare_F4 :
    let _ := (F4.rationalRootSystem valid_F4).finite_weylGroup_of_base (F4.rationalBase valid_F4)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (F4.rationalRootSystem valid_F4)
      (F4.rationalBase valid_F4))).eval 1 = 1152 := witness_eval_one _ _ rank_F4 1152 (by decide)

/-- Non-degenerate witness on `E₆` (rank `6`, Weyl group order `51840`). -/
theorem witness_solomonPoincare_E6 :
    let _ := (E6.rationalRootSystem valid_E6).finite_weylGroup_of_base (E6.rationalBase valid_E6)
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem (E6.rationalRootSystem valid_E6)
      (E6.rationalBase valid_E6))).eval 1 = 51840 :=
  witness_eval_one _ _ rank_E6 51840 (by decide)

end TauCeti.DynkinType
