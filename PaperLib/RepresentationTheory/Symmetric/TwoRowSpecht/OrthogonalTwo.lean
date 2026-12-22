/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
public import TauCeti.RepresentationTheory.PermutationForm
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Form

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Orthogonal Complement of `S^{(m - 2, 2)}` and Two-Row Inclusion Compositions

This module establishes the adjointness of the downward and upward inclusion maps between two-row
Young permutation modules with respect to the tabloid bilinear form, explicitly determines the
orthogonal complement `(S^{(m - 2, 2)})^⊥` and the kernel characterization of `S^{(m - 2, 2)}`
over an arbitrary field `F` (both `(2 : F) ≠ 0` and `(2 : F) = 0`), and proves explicit
composition formulas for `ψ_{2, 1} ∘ ψ^↑_{1, 2}` and `ψ_{2, 0} ∘ ψ^↑_{1, 2}` over any
commutative ring under standard Lean axioms.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace SymmetricGroup

open TauCeti
open scoped SymmetricGroup

/-! ## Section 1: Adjointness of Inclusion Maps and the Orthogonal of `S^{(m - 2, 2)}` -/

section Adjointness

/-- `twoRowPermutationModuleEquiv` is an isometry from `tabloidForm` to `permutationForm` on
`k`-subsets over any commutative ring `R`. -/
theorem tabloidForm_twoRowPermutationModuleEquiv (R : Type*) [CommRing R] {m k : ℕ}
    (hk : 2 * k ≤ m)
    (v w : (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V) :
    permutationForm R {S : Finset (Fin m) // S.card = k}
        (twoRowPermutationModuleEquiv R m k hk v)
        (twoRowPermutationModuleEquiv R m k hk w) =
      tabloidForm (R := R) (Nat.Partition.twoRow m k hk) v w := by
  classical
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ hv₁ hv₂ =>
    simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hv₁ hv₂
  | single q₁ r₁ =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add]; exact congrArg₂ (· + ·) hw₁ hw₂
    | single q₂ r₂ =>
      rw [twoRowPermutationModuleEquiv_single, twoRowPermutationModuleEquiv_single,
        permutationForm_single_single, permutationForm_single_single]
      simp [(twoRowTabloidEquivFinset m k hk).injective.eq_iff]

/-- **Adjointness of downward and upward two-row inclusion maps**: over any commutative ring `R`,
`twoRowInclusionHom R hk hj` and `twoRowUpInclusionHom R hj hk` are adjoint with respect to the
tabloid bilinear forms `tabloidForm`. -/
theorem tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom (R : Type*) [CommRing R]
    {m k j : ℕ} (hk : 2 * k ≤ m) (hj : 2 * j ≤ m)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V)
    (w : (permutationModule (R := R) (Nat.Partition.twoRow m j hj)).V) :
    tabloidForm (R := R) (Nat.Partition.twoRow m j hj) (twoRowInclusionHom R hk hj v) w =
      tabloidForm (R := R) (Nat.Partition.twoRow m k hk) v (twoRowUpInclusionHom R hj hk w) := by
  classical
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ hv₁ hv₂ =>
    simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hv₁ hv₂
  | single q₁ r₁ =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add]; exact congrArg₂ (· + ·) hw₁ hw₂
    | single q₂ r₂ =>
      have hs₁ : MonoidAlgebra.single q₁ r₁ = r₁ • MonoidAlgebra.single q₁ (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r₁]
      have hs₂ : MonoidAlgebra.single q₂ r₂ = r₂ • MonoidAlgebra.single q₂ (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r₂]
      rw [hs₁, hs₂]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1; congr 1
      rw [← tabloidForm_twoRowPermutationModuleEquiv R hj,
        ← tabloidForm_twoRowPermutationModuleEquiv R hk,
        twoRowInclusionHom_single, twoRowUpInclusionHom_single,
        twoRowPermutationModuleEquiv_single, twoRowPermutationModuleEquiv_single,
        permutationForm_single_right, permutationForm_single_left, mul_one, one_mul,
        MonoidAlgebra.coeff_sum, sum_apply,
        MonoidAlgebra.coeff_sum, sum_apply]
      set S := twoRowTabloidEquivFinset m k hk q₁
      set T := twoRowTabloidEquivFinset m j hj q₂
      have hL : (∑ U : {U : Finset (Fin m) // U.card = j},
          (if U.val ⊆ S.val then MonoidAlgebra.single U (1 : R) else 0).coeff T) =
          if T.val ⊆ S.val then (1 : R) else 0 := by
        rw [Fintype.sum_eq_single T]
        · split_ifs <;> simp
        · intro U hU; split_ifs <;> simp [hU]
      have hR : (∑ U : {U : Finset (Fin m) // U.card = k},
          (if T.val ⊆ U.val then MonoidAlgebra.single U (1 : R) else 0).coeff S) =
          if T.val ⊆ S.val then (1 : R) else 0 := by
        rw [Fintype.sum_eq_single S]
        · split_ifs <;> simp
        · intro U hU; split_ifs <;> simp [hU]
      exact hL.trans hR.symm

/-- For `j < k` and `2 * k ≤ m`, the upward inclusion map `ψ^↑_{j, k}` lands inside the
orthogonal complement `(S^{(m - k, k)})^⊥` over any commutative ring `R`. -/
theorem twoRowUpInclusionHom_mem_orthogonal_specht (R : Type*) [CommRing R] {m j k : ℕ}
    (hjk : j < k) (hk : 2 * k ≤ m)
    (u : (permutationModule (R := R) (Nat.Partition.twoRow m j (by omega))).V) :
    twoRowUpInclusionHom R (by omega : 2 * j ≤ m) hk u ∈
      TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep R hk) := by
  let hj : 2 * j ≤ m := by omega
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_orthogonalSubrepresentation,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  change tabloidForm (R := R) (Nat.Partition.twoRow m k hk) w (twoRowUpInclusionHom R hj hk u) = 0
  rw [← tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom R hk hj w u]
  have hle : twoRowSpechtSubrep R hk ≤ (twoRowInclusionHom R hk hj).ker := by
    rw [twoRowSpechtSubrep_def]
    exact (twoRowSpechtFiltration_antitone R hk (by omega : j + 1 ≤ k)).trans
      (twoRowSpechtFiltration_succ_le_ker R hk (by omega : j + 1 ≤ k))
  have hker : twoRowInclusionHom R hk hj w = 0 := hle hw
  rw [hker, map_zero, LinearMap.zero_apply]

private lemma twoRowUpInclusionHom_zero_allOnesPermVec (R : Type*) [CommRing R] {m k : ℕ}
    (hk : 2 * k ≤ m) :
    twoRowUpInclusionHom R (by omega : 2 * 0 ≤ m) hk (allOnesPermVec R (by omega : 2 * 0 ≤ m)) =
      allOnesPermVec R hk := by
  classical
  let hm0 : 2 * 0 ≤ m := by omega
  apply (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.injective
  rw [allOnesPermVec_def R hk, LinearEquiv.apply_symm_apply]
  have h0 : allOnesPermVec R hm0 =
      MonoidAlgebra.single ((twoRowTabloidEquivFinset m 0 hm0).symm ⟨∅, Finset.card_empty⟩)
        (1 : R) := by
    rw [allOnesPermVec_def R hm0, allOnesSubsetVec_def,
      Fintype.sum_eq_single (⟨∅, Finset.card_empty⟩ : {S : Finset (Fin m) // S.card = 0})
        (fun T hT ↦ absurd (Subtype.ext (Finset.card_eq_zero.mp T.property)) hT)]
    exact twoRowPermutationModuleEquiv_symm_single R m 0 hm0 ⟨∅, Finset.card_empty⟩ 1
  rw [h0]
  change twoRowPermutationModuleEquiv R m k hk (twoRowUpInclusionHom R hm0 hk _) = _
  rw [twoRowUpInclusionHom_single, Equiv.apply_symm_apply, allOnesSubsetVec_def]
  exact Finset.sum_congr rfl fun S _ ↦ by simp

/-- For `m ≥ 4`, the all-ones vector `𝟏_2` lies in `(S^{(m - 2, 2)})^⊥` over any commutative
ring `R`. -/
theorem allOnesPermVec_mem_orthogonal_specht_two (R : Type*) [CommRing R] {m : ℕ} (hm : 4 ≤ m) :
    allOnesPermVec R (by omega : 2 * 2 ≤ m) ∈
      TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep R (by omega : 2 * 2 ≤ m)) := by
  rw [← twoRowUpInclusionHom_zero_allOnesPermVec R (by omega : 2 * 2 ≤ m)]
  exact twoRowUpInclusionHom_mem_orthogonal_specht R (by omega : 0 < 2) (by omega : 2 * 2 ≤ m) _

/-- Over any field `F` and `m ≥ 4`, the orthogonal complement `(S^{(m - 2, 2)})^⊥` has dimension
`m`. -/
theorem finrank_orthogonal_twoRowSpechtSubrep (F : Type*) [Field F] {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    Module.finrank F
      (TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2)).toSubmodule = m := by
  rw [toSubmodule_orthogonalSubrepresentation,
    LinearMap.BilinForm.finrank_orthogonal TauCeti.permutationForm_nondegenerate,
    finrank_permutationModule_twoRow F m 2 hm2, finrank_twoRowSpechtSubrep F hm2]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right]
  have hle : m ≤ Nat.choose m 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * m ≤ m * (m - 1) := by
      calc 2 * m ≤ 3 * m := by omega
        _ = m * 3 := Nat.mul_comm 3 m
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    omega
  omega

private lemma orthogonal_orthogonal_toSubmodule (F : Type*) [Field F] {m k : ℕ} (hk : 2 * k ≤ m)
    (W : Submodule F (permutationModule (R := F) (Nat.Partition.twoRow m k hk)).V) :
    (permutationForm F _).orthogonal ((permutationForm F _).orthogonal W) = W := by
  have hle : W ≤ (permutationForm F _).orthogonal ((permutationForm F _).orthogonal W) := by
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
    rw [permutationForm_comm]; exact hu v hv
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearMap.BilinForm.finrank_orthogonal TauCeti.permutationForm_nondegenerate,
    LinearMap.BilinForm.finrank_orthogonal TauCeti.permutationForm_nondegenerate]
  let n := Module.finrank F (MonoidAlgebra F (Equiv.Perm (Fin m) ⧸
    youngSubgroup (Nat.Partition.twoRow m k hk)))
  let d := Module.finrank F W
  have hWle : d ≤ n := Submodule.finrank_le W
  change d = n - (n - d)
  omega

end Adjointness

/-! ## Section 2: Exact Characterization of `ker ψ^↑_{1, 2}` and `(S^{(m - 2, 2)})^⊥` -/

section OrthogonalSpechtTwo

private noncomputable def singletonSub {m : ℕ} (x : Fin m) :
    {S : Finset (Fin m) // S.card = 1} :=
  ⟨{x}, Finset.card_singleton x⟩

private lemma singletonSub_eq {m : ℕ} (S : {S : Finset (Fin m) // S.card = 1}) :
    ∃ x : Fin m, S = singletonSub x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp S.property; exact ⟨x, Subtype.ext hx⟩

private lemma singletonSub_inj {m : ℕ} {x y : Fin m} :
    singletonSub x = singletonSub y ↔ x = y :=
  ⟨fun h ↦ Finset.singleton_injective (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩

private noncomputable def pairSub {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    {S : Finset (Fin m) // S.card = 2} :=
  ⟨{a, b}, Finset.card_pair hab⟩

private lemma coeff_twoRowUpInclusionHom_one_two (R : Type*) [CommRing R] {m : ℕ}
    (hm2 : 2 * 2 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 (by omega))).V)
    {a b : Fin m} (hab : a ≠ b) :
    (twoRowPermutationModuleEquiv R m 2 hm2
        (twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) hm2 g)).coeff (pairSub a b hab) =
      (twoRowPermutationModuleEquiv R m 1 (by omega : 2 * 1 ≤ m) g).coeff (singletonSub a) +
        (twoRowPermutationModuleEquiv R m 1 (by omega : 2 * 1 ≤ m) g).coeff (singletonSub b) := by
  classical
  let hm1 : 2 * 1 ≤ m := by omega
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ =>
    simp only [map_add, MonoidAlgebra.coeff_add, add_apply, h₁, h₂]; ring
  | single q r =>
    have hs : MonoidAlgebra.single q r = r • MonoidAlgebra.single q (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r]
    rw [hs]
    simp only [map_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, ← mul_add]
    congr 1
    rw [twoRowUpInclusionHom_single, twoRowPermutationModuleEquiv_single,
      MonoidAlgebra.coeff_sum, sum_apply]
    obtain ⟨x, hx⟩ := singletonSub_eq (twoRowTabloidEquivFinset m 1 hm1 q)
    rw [hx, Fintype.sum_eq_single (pairSub a b hab)]
    · simp only [singletonSub, pairSub, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      rcases eq_or_ne x a with rfl | hne_a
      · simp [hab.symm]
      · rcases eq_or_ne x b with rfl | hne_b
        · simp [hne_a.symm]
        · simp [hne_a, hne_b, hne_a.symm, hne_b.symm]
    · intro S hS; split_ifs <;> simp [hS]

private def nextFin {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : Fin m :=
  ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩

private lemma ne_nextFin {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : x ≠ nextFin hm x := by
  intro h
  have hv : x.val = (x.val + 1) % m := congrArg Fin.val h
  have hx := x.isLt
  by_cases hlt : x.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma ne_nextFin_two {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    x ≠ ⟨(x.val + 2) % m, Nat.mod_lt _ (by omega)⟩ := by
  intro h
  have hv : x.val = (x.val + 2) % m := congrArg Fin.val h
  have hx := x.isLt
  by_cases hlt : x.val + 2 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma eq_smul_allOnesPermVec_of_coeff_eq (R : Type*) [CommRing R] {m : ℕ}
    (hm1 : 2 * 1 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 hm1)).V) (c : R)
    (hc : ∀ x : Fin m,
      (twoRowPermutationModuleEquiv R m 1 hm1 g).coeff (singletonSub x) = c) :
    g = c • allOnesPermVec R hm1 := by
  apply (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.injective
  rw [map_smul, allOnesPermVec_def, LinearEquiv.apply_symm_apply]
  apply MonoidAlgebra.coeff_injective; ext S
  obtain ⟨x, rfl⟩ := singletonSub_eq S
  rw [MonoidAlgebra.coeff_smul, smul_apply, allOnesSubsetVec_coeff, smul_eq_mul, mul_one c]
  exact hc x

/-- When `(2 : F) ≠ 0` and `4 ≤ m`, the upward inclusion map `ψ^↑_{1, 2}` is injective. -/
theorem twoRowUpInclusionHom_one_two_injective_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    Function.Injective (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2) := by
  let hm1 : 2 * 1 ≤ m := by omega
  change Function.Injective (twoRowUpInclusionHom F hm1 hm2).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  have hsum : ∀ a b : Fin m, a ≠ b →
      (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub a) +
        (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub b) = 0 := fun a b hab ↦ by
    have hg0 : twoRowUpInclusionHom F hm1 hm2 g = 0 := hg
    have h0 := congrArg
      (fun v ↦ (twoRowPermutationModuleEquiv F m 2 hm2 v).coeff (pairSub a b hab)) hg0
    rw [map_zero, MonoidAlgebra.coeff_zero, zero_apply] at h0
    exact (coeff_twoRowUpInclusionHom_one_two F hm2 g hab).symm.trans h0
  apply (twoRowPermutationModuleEquiv F m 1 hm1).toLinearEquiv.injective
  rw [map_zero]; apply MonoidAlgebra.coeff_injective; ext S
  obtain ⟨a, rfl⟩ := singletonSub_eq S
  rw [MonoidAlgebra.coeff_zero, zero_apply]
  let b : Fin m := nextFin (by omega) a
  let c : Fin m := nextFin (by omega) b
  have hab : a ≠ b := ne_nextFin (by omega) a
  have hbc : b ≠ c := ne_nextFin (by omega) b
  have hc_val : c = ⟨(a.val + 2) % m, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    dsimp only [c, b, nextFin]
    rw [Nat.mod_add_mod]
  have hac : a ≠ c := hc_val ▸ ne_nextFin_two (by omega) a
  have h2a : (2 : F) * (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub a) = 0 := by
    have h1 := hsum a b hab; have h2' := hsum a c hac; have h3 := hsum b c hbc
    linear_combination h1 + h2' - h3
  exact (mul_eq_zero.mp h2a).resolve_left h2

/-- When `(2 : F) ≠ 0` and `4 ≤ m`, `(S^{(m - 2, 2)})^⊥ = im ψ^↑_{1, 2}`. -/
theorem orthogonal_twoRowSpechtSubrep_two_eq_range_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2) =
      (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).range := by
  let hm1 : 2 * 1 ≤ m := by omega
  apply Subrepresentation.toSubmodule_injective
  have hle : (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule ≤
      (TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2)).toSubmodule := by
    rintro _ ⟨u, rfl⟩
    exact twoRowUpInclusionHom_mem_orthogonal_specht F (by omega : 1 < 2) hm2 u
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hr : Module.finrank F (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule = m := by
    change Module.finrank F (LinearMap.range (twoRowUpInclusionHom F hm1 hm2).toLinearMap) = m
    rw [LinearMap.finrank_range_of_inj
        (twoRowUpInclusionHom_one_two_injective_of_two_ne_zero F h2 hm2),
      finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right]
  rw [hr, finrank_orthogonal_twoRowSpechtSubrep F hm2]

/-- When `(2 : F) ≠ 0` and `4 ≤ m`, `S^{(m - 2, 2)} = ker ψ_{2, 1}`. -/
theorem twoRowSpechtSubrep_two_eq_ker_inclusion_of_two_ne_zero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    twoRowSpechtSubrep F hm2 = (twoRowInclusionHom F hm2 (by omega : 2 * 1 ≤ m)).ker := by
  let hm1 : 2 * 1 ≤ m := by omega
  apply le_antisymm
  · rw [twoRowSpechtSubrep_def]
    exact twoRowSpechtFiltration_succ_le_ker F hm2 (by omega : 1 + 1 ≤ 2)
  · intro v hv
    rw [← Subrepresentation.mem_toSubmodule,
      ← orthogonal_orthogonal_toSubmodule F hm2 (twoRowSpechtSubrep F hm2).toSubmodule,
      ← toSubmodule_orthogonalSubrepresentation,
      orthogonal_twoRowSpechtSubrep_two_eq_range_of_two_ne_zero F h2 hm2,
      LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨u, rfl⟩
    change tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2)
      (twoRowUpInclusionHom F hm1 hm2 u) v = 0
    rw [permutationForm_comm,
      ← tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom F hm2 hm1 v u]
    have h0 : twoRowInclusionHom F hm2 hm1 v = 0 := hv
    rw [h0, map_zero, LinearMap.zero_apply]

/-- When `(2 : F) = 0` and `4 ≤ m`, `ker ψ^↑_{1, 2} = ⟨𝟏_1⟩`. -/
theorem ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).ker =
      allOnesSubrep F (by omega : 2 * 1 ≤ m) := by
  let hm1 : 2 * 1 ≤ m := by omega
  apply le_antisymm
  · intro g hg
    let x₀ : Fin m := ⟨0, by omega⟩
    let c : F := (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub x₀)
    have hcoeff : ∀ x : Fin m,
        (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub x) = c := fun x ↦ by
      rcases eq_or_ne x x₀ with rfl | hne
      · rfl
      · have hg0 : twoRowUpInclusionHom F hm1 hm2 g = 0 := hg
        have h0 := congrArg
          (fun v ↦ (twoRowPermutationModuleEquiv F m 2 hm2 v).coeff (pairSub x x₀ hne)) hg0
        rw [map_zero, MonoidAlgebra.coeff_zero, zero_apply,
          coeff_twoRowUpInclusionHom_one_two F hm2 g hne] at h0
        have hadd := congrArg (· + c) h0
        dsimp only at hadd
        rw [add_assoc, ← two_mul, h2, zero_mul, add_zero, zero_add] at hadd
        exact hadd
    rw [eq_smul_allOnesPermVec_of_coeff_eq F hm1 g c hcoeff]
    exact Submodule.smul_mem _ c (allOnesPermVec_mem_allOnesSubrep F hm1)
  · rw [← Subrepresentation.toSubmodule_le_toSubmodule, allOnesSubrep_toSubmodule,
      Submodule.span_singleton_le_iff_mem]
    exact twoRowUpInclusionHom_one_two_allOnesPermVec_eq_zero_of_charTwo F h2 (by omega)

/-- When `(2 : F) = 0` and `4 ≤ m`, the all-ones vector `𝟏_2` does not lie in `im ψ^↑_{1, 2}`. -/
theorem allOnesPermVec_not_mem_range_twoRowUpInclusionHom_of_charTwo (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    allOnesPermVec F hm2 ∉
      (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).range := by
  let hm1 : 2 * 1 ≤ m := by omega
  rintro ⟨g, hg⟩
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, c] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [b, c] at this; omega
  have heval : ∀ (x y : Fin m) (hxy : x ≠ y),
      (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub x) +
        (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub y) = 1 := fun x y hxy ↦ by
    have h1 := congrArg
      (fun v ↦ (twoRowPermutationModuleEquiv F m 2 hm2 v).coeff (pairSub x y hxy)) hg
    rw [allOnesPermVec_def, show twoRowPermutationModuleEquiv F m 2 hm2
        ((twoRowPermutationModuleEquiv F m 2 hm2).toLinearEquiv.symm (allOnesSubsetVec F m 2)) =
      allOnesSubsetVec F m 2 from
        (twoRowPermutationModuleEquiv F m 2 hm2).toLinearEquiv.apply_symm_apply _,
      allOnesSubsetVec_coeff] at h1
    exact (coeff_twoRowUpInclusionHom_one_two F hm2 g hxy).symm.trans h1
  have h1 := heval a b hab; have h2' := heval b c hbc; have h3 := heval a c hac
  have hsum : (1 : F) + 1 + 1 =
      (2 : F) * ((twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub a) +
        (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub b) +
        (twoRowPermutationModuleEquiv F m 1 hm1 g).coeff (singletonSub c)) := by
    linear_combination -(h1 + h2' + h3)
  rw [h2, zero_mul] at hsum
  have h11 : (1 : F) + 1 = 0 := by rw [← two_mul, h2, zero_mul]
  rw [h11, zero_add] at hsum
  exact one_ne_zero hsum

/-- When `(2 : F) = 0` and `4 ≤ m`, `(S^{(m - 2, 2)})^⊥ = im ψ^↑_{1, 2} ⊔ ⟨𝟏_2⟩`. -/
theorem orthogonal_twoRowSpechtSubrep_two_eq_sup_of_charTwo (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2) =
      (twoRowUpInclusionHom F (by omega : 2 * 1 ≤ m) hm2).range ⊔ allOnesSubrep F hm2 := by
  let hm1 : 2 * 1 ≤ m := by omega
  apply Subrepresentation.toSubmodule_injective
  have hle : ((twoRowUpInclusionHom F hm1 hm2).range ⊔ allOnesSubrep F hm2).toSubmodule ≤
      (TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hm2)).toSubmodule := by
    rw [Subrepresentation.toSubmodule_sup, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact twoRowUpInclusionHom_mem_orthogonal_specht F (by omega : 1 < 2) hm2 u
    · rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]
      exact allOnesPermVec_mem_orthogonal_specht_two F (by omega)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [Subrepresentation.toSubmodule_sup, finrank_orthogonal_twoRowSpechtSubrep F hm2]
  have hdisj : (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule ⊓
      (allOnesSubrep F hm2).toSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvR, hv1⟩
    rw [SetLike.mem_coe, allOnesSubrep_toSubmodule, Submodule.mem_span_singleton] at hv1
    obtain ⟨c, rfl⟩ := hv1
    rcases eq_or_ne c 0 with rfl | hc
    · exact zero_smul F _
    · exfalso; apply allOnesPermVec_not_mem_range_twoRowUpInclusionHom_of_charTwo F h2 hm2
      have h1 := (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule.smul_mem c⁻¹ hvR
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  have hrank : Module.finrank F (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule = m - 1 := by
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker (twoRowUpInclusionHom F hm1 hm2).toLinearMap
    have hker_dim : Module.finrank F
        (LinearMap.ker (twoRowUpInclusionHom F hm1 hm2).toLinearMap) = 1 := by
      change Module.finrank F (twoRowUpInclusionHom F hm1 hm2).ker.toSubmodule = 1
      rw [ker_twoRowUpInclusionHom_one_two_eq_allOnes_of_charTwo F h2 hm2,
        finrank_allOnesSubrep F hm1]
    rw [hker_dim, finrank_permutationModule_twoRow F m 1 hm1, Nat.choose_one_right] at hrn
    change Module.finrank F (LinearMap.range (twoRowUpInclusionHom F hm1 hm2).toLinearMap) = m - 1
    omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (twoRowUpInclusionHom F hm1 hm2).range.toSubmodule (allOnesSubrep F hm2).toSubmodule
  rw [hdisj, finrank_bot, add_zero, hrank, finrank_allOnesSubrep F hm2] at hsup
  omega

/-- When `(2 : F) = 0` and `4 ≤ m`, `S^{(m - 2, 2)} = ker ψ_{2, 1} ⊓ ker ψ_{2, 0}`. -/
theorem twoRowSpechtSubrep_two_eq_ker_inf_ker_of_charTwo (F : Type*) [Field F]
    (h2 : (2 : F) = 0) {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    twoRowSpechtSubrep F hm2 =
      (twoRowInclusionHom F hm2 (by omega : 2 * 1 ≤ m)).ker ⊓
        (twoRowInclusionHom F hm2 (by omega : 2 * 0 ≤ m)).ker := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm0 : 2 * 0 ≤ m := by omega
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [twoRowSpechtSubrep_def]
      exact twoRowSpechtFiltration_succ_le_ker F hm2 (by omega : 1 + 1 ≤ 2)
    · rw [twoRowSpechtSubrep_def]
      exact (twoRowSpechtFiltration_antitone F hm2 (by omega : 0 + 1 ≤ 2)).trans
        (twoRowSpechtFiltration_succ_le_ker F hm2 (by omega : 0 + 1 ≤ 2))
  · rintro v ⟨hv1, hv0⟩
    rw [← Subrepresentation.mem_toSubmodule,
      ← orthogonal_orthogonal_toSubmodule F hm2 (twoRowSpechtSubrep F hm2).toSubmodule,
      ← toSubmodule_orthogonalSubrepresentation,
      orthogonal_twoRowSpechtSubrep_two_eq_sup_of_charTwo F h2 hm2,
      Subrepresentation.toSubmodule_sup, LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply]
    have hy0 : tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2) y v = 0 := by
      obtain ⟨u, rfl⟩ := hy
      change tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2)
        (twoRowUpInclusionHom F hm1 hm2 u) v = 0
      rw [permutationForm_comm,
        ← tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom F hm2 hm1 v u]
      have h1 : twoRowInclusionHom F hm2 hm1 v = 0 := hv1
      rw [h1, map_zero, LinearMap.zero_apply]
    have hz0 : tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2) z v = 0 := by
      rw [allOnesSubrep_toSubmodule, Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [map_smul, LinearMap.smul_apply, ← twoRowUpInclusionHom_zero_allOnesPermVec F hm2,
        permutationForm_comm,
        ← tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom F hm2 hm0 v _]
      have h0 : twoRowInclusionHom F hm2 hm0 v = 0 := hv0
      rw [h0, map_zero, LinearMap.zero_apply, smul_zero]
    change tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2) y v +
      tabloidForm (R := F) (Nat.Partition.twoRow m 2 hm2) z v = 0
    rw [hy0, hz0, add_zero]

end OrthogonalSpechtTwo

/-! ## Section 3: Explicit Composition Formulas -/

section CompositionFormulas

private lemma tabloidForm_allOnes_one (R : Type*) [CommRing R] {m : ℕ} (hm1 : 2 * 1 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 hm1)).V) :
    tabloidForm (R := R) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec R hm1) =
      ∑ x : Fin m, (twoRowPermutationModuleEquiv R m 1 hm1 g).coeff (singletonSub x) := by
  classical
  rw [← tabloidForm_twoRowPermutationModuleEquiv R hm1, allOnesPermVec_def,
    show twoRowPermutationModuleEquiv R m 1 hm1
        ((twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm (allOnesSubsetVec R m 1)) =
      allOnesSubsetVec R m 1 from
      (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.apply_symm_apply _,
    allOnesSubsetVec_def, map_sum]
  simp_rw [permutationForm_single_right, mul_one]
  refine (Fintype.sum_equiv (Equiv.ofBijective (singletonSub (m := m))
    ⟨fun _ _ h ↦ singletonSub_inj.mp h, fun S ↦ by
      obtain ⟨x, rfl⟩ := singletonSub_eq S; exact ⟨x, rfl⟩⟩) _ _ fun _ ↦ rfl).symm

/-- For `2 ≤ m`, the downward inclusion `ψ_{1, 0}` on `M^{(m - 1, 1)}` is given by
`ψ_{1, 0}(g) = ⟨g, 𝟏_1⟩ • 𝟏_0`. -/
theorem twoRowInclusionHom_one_zero_eq_tabloidForm_smul (R : Type*) [CommRing R] {m : ℕ}
    (hm1 : 2 * 1 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 hm1)).V) :
    twoRowInclusionHom R hm1 (by omega : 2 * 0 ≤ m) g =
      tabloidForm (R := R) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec R hm1) •
        allOnesPermVec R (by omega : 2 * 0 ≤ m) := by
  classical
  let hm0 : 2 * 0 ≤ m := by omega
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_smul, h₁, h₂]
  | single q r =>
    have hs : MonoidAlgebra.single q r = r • MonoidAlgebra.single q (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    congr 1
    have hform : tabloidForm (R := R) (Nat.Partition.twoRow m 1 hm1)
        (MonoidAlgebra.single q (1 : R)) (allOnesPermVec R hm1) = 1 := by
      rw [← tabloidForm_twoRowPermutationModuleEquiv R hm1, twoRowPermutationModuleEquiv_single,
        allOnesPermVec_def, show twoRowPermutationModuleEquiv R m 1 hm1
          ((twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm (allOnesSubsetVec R m 1)) =
          allOnesSubsetVec R m 1 from
          (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.apply_symm_apply _,
        permutationForm_single_left, allOnesSubsetVec_coeff, one_mul]
    rw [hform, one_smul]
    apply (twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.injective
    rw [allOnesPermVec_def, LinearEquiv.apply_symm_apply, allOnesSubsetVec_def]
    change twoRowPermutationModuleEquiv R m 0 hm0 (twoRowInclusionHom R hm1 hm0 _) = _
    rw [twoRowInclusionHom_single]
    exact Finset.sum_congr rfl fun T _ ↦ by simp [Finset.card_eq_zero.mp T.property]

/-- For `2 ≤ m`, the tabloid self-pairing of `𝟏_1` in `M^{(m - 1, 1)}` equals `(m : R)`. -/
theorem tabloidForm_allOnes_allOnes_one (R : Type*) [CommRing R] {m : ℕ} (hm1 : 2 * 1 ≤ m) :
    tabloidForm (R := R) (Nat.Partition.twoRow m 1 hm1)
      (allOnesPermVec R hm1) (allOnesPermVec R hm1) = (m : R) := by
  rw [tabloidForm_allOnes_one R hm1]
  have h1 : ∀ x : Fin m, (twoRowPermutationModuleEquiv R m 1 hm1 (allOnesPermVec R hm1)).coeff
      (singletonSub x) = 1 := fun x ↦ by
    rw [allOnesPermVec_def, show twoRowPermutationModuleEquiv R m 1 hm1
      ((twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm (allOnesSubsetVec R m 1)) =
      allOnesSubsetVec R m 1 from
      (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.apply_symm_apply _,
      allOnesSubsetVec_coeff]
  simp [h1]

/-- Over a field `F` with `2 ≤ m`, a vector `g ∈ M^{(m - 1, 1)}` lies in `S^{(m - 1, 1)}` if and
only if `⟨g, 𝟏_1⟩ = 0`. -/
theorem mem_twoRowSpechtSubrep_one_iff_tabloidForm_eq_zero (F : Type*) [Field F] {m : ℕ}
    (hm1 : 2 * 1 ≤ m)
    (g : (permutationModule (R := F) (Nat.Partition.twoRow m 1 hm1)).V) :
    g ∈ twoRowSpechtSubrep F hm1 ↔
      tabloidForm (R := F) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec F hm1) = 0 := by
  let hm0 : 2 * 0 ≤ m := by omega
  have hker := ker_twoRowInclusionHom_inf_spechtFiltration F hm1 (by omega : 0 + 1 ≤ 1)
  rw [twoRowSpechtFiltration_zero, inf_top_eq] at hker
  rw [twoRowSpechtSubrep_def F hm1, ← hker]
  change twoRowInclusionHom F hm1 hm0 g = 0 ↔ _
  rw [twoRowInclusionHom_one_zero_eq_tabloidForm_smul F hm1 g, smul_eq_zero]
  simp [allOnesPermVec_ne_zero F hm0]

private lemma coeff_twoRowInclusionHom_two_one (R : Type*) [CommRing R] {m : ℕ} (hm2 : 2 * 2 ≤ m)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m 2 hm2)).V) (x : Fin m) :
    (twoRowPermutationModuleEquiv R m 1 (by omega : 2 * 1 ≤ m)
        (twoRowInclusionHom R hm2 (by omega : 2 * 1 ≤ m) v)).coeff (singletonSub x) =
      ∑ y ∈ Finset.univ.erase x,
        (twoRowPermutationModuleEquiv R m 2 hm2 v).coeff
          (if h : x = y then pairSub x (nextFin (by omega) x) (ne_nextFin (by omega) x)
            else pairSub x y h) := by
  classical
  let hm1 : 2 * 1 ≤ m := by omega
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ =>
    simp only [map_add, MonoidAlgebra.coeff_add, add_apply, Finset.sum_add_distrib, h₁, h₂]
  | single q r =>
    have hs : MonoidAlgebra.single q r = r • MonoidAlgebra.single q (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one r]
    rw [hs, map_smul, map_smul, map_smul, MonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul]
    simp_rw [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]; congr 1
    rw [twoRowInclusionHom_single, twoRowPermutationModuleEquiv_single,
      MonoidAlgebra.coeff_sum, sum_apply, Fintype.sum_eq_single (singletonSub x)
        (fun T hT ↦ by split_ifs <;> simp [hT])]
    set S := twoRowTabloidEquivFinset m 2 hm2 q
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, singletonSub,
      Finset.singleton_subset_iff]
    by_cases hxS : x ∈ S.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxS h), MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp
        (show (S.val.erase x).card = 1 by rw [Finset.card_erase_of_mem hxS, S.property])
      have hy₀_mem : y₀ ∈ S.val.erase x := by rw [hy₀]; exact Finset.mem_singleton_self y₀
      have hy₀_ne : y₀ ≠ x := (Finset.mem_erase.mp hy₀_mem).1
      have hS_eq : S = pairSub x y₀ hy₀_ne.symm := Subtype.ext <| by
        rw [← Finset.insert_erase hxS, hy₀]; rfl
      rw [Finset.sum_eq_single y₀]
      · rw [dite_eq_right hy₀_ne.symm, hS_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro y hy hne
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        rw [dite_eq_right hyx.symm]
        refine ite_eq_right_iff.mpr fun hEq ↦ ?_
        have hyS : y ∈ S.val := by rw [← hEq]; simp [pairSub]
        have : y ∈ S.val.erase x := Finset.mem_erase.mpr ⟨hyx, hyS⟩
        rw [hy₀, Finset.mem_singleton] at this; exact absurd this hne
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxS), MonoidAlgebra.coeff_zero, zero_apply]
      symm; refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      rw [dite_eq_right hyx.symm]
      exact ite_eq_right_iff.mpr fun hEq ↦ absurd (by rw [← hEq]; simp [pairSub]) hxS

/-- **Explicit composition formula `ψ_{2, 1} ∘ ψ^↑_{1, 2}`**: over any commutative ring `R` and
`4 ≤ m`, `ψ_{2, 1}(ψ^↑_{1, 2}(g)) = (m - 2) • g + ⟨g, 𝟏_1⟩ • 𝟏_1`. -/
theorem twoRowInclusionHom_two_one_comp_upInclusion (R : Type*) [CommRing R] {m : ℕ}
    (hm : 4 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 (by omega))).V) :
    twoRowInclusionHom R (by omega : 2 * 2 ≤ m) (by omega : 2 * 1 ≤ m)
      (twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) (by omega : 2 * 2 ≤ m) g) =
      ((m - 2 : ℕ) : R) • g +
        tabloidForm (R := R) (Nat.Partition.twoRow m 1 (by omega)) g
          (allOnesPermVec R (by omega : 2 * 1 ≤ m)) •
          allOnesPermVec R (by omega : 2 * 1 ≤ m) := by
  classical
  let hm1 : 2 * 1 ≤ m := by omega
  let hm2 : 2 * 2 ≤ m := by omega
  apply (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.injective
  apply MonoidAlgebra.coeff_injective; ext T
  obtain ⟨x, rfl⟩ := singletonSub_eq T
  change (twoRowPermutationModuleEquiv R m 1 hm1 (twoRowInclusionHom R hm2 hm1
      (twoRowUpInclusionHom R hm1 hm2 g))).coeff (singletonSub x) =
    (twoRowPermutationModuleEquiv R m 1 hm1 (((m - 2 : ℕ) : R) • g +
      tabloidForm (R := R) (Nat.Partition.twoRow m 1 hm1) g (allOnesPermVec R hm1) •
        allOnesPermVec R hm1)).coeff (singletonSub x)
  rw [coeff_twoRowInclusionHom_two_one R hm2 _ x]
  have hsum : ∀ y ∈ Finset.univ.erase x,
      (twoRowPermutationModuleEquiv R m 2 hm2 (twoRowUpInclusionHom R hm1 hm2 g)).coeff
        (if h : x = y then pairSub x (nextFin (by omega) x) (ne_nextFin (by omega) x)
          else pairSub x y h) =
        (twoRowPermutationModuleEquiv R m 1 hm1 g).coeff (singletonSub x) +
          (twoRowPermutationModuleEquiv R m 1 hm1 g).coeff (singletonSub y) := fun y hy ↦ by
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    split_ifs with h
    · exact absurd h hxy
    · exact coeff_twoRowUpInclusionHom_one_two R hm2 g hxy
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    map_add, map_smul, map_smul, MonoidAlgebra.coeff_add, add_apply,
    MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_apply,
    tabloidForm_allOnes_one R hm1, allOnesPermVec_def, show twoRowPermutationModuleEquiv R m 1 hm1
      ((twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm (allOnesSubsetVec R m 1)) =
      allOnesSubsetVec R m 1 from
      (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.apply_symm_apply _,
    allOnesSubsetVec_coeff, smul_eq_mul, smul_eq_mul, mul_one,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hm1_eq : ((m - 1 : ℕ) : R) = ((m - 2 : ℕ) : R) + 1 := by
    have hn : m - 1 = (m - 2) + 1 := by omega
    rw [hn, Nat.cast_add, Nat.cast_one]
  rw [hm1_eq]; ring

/-- **Explicit composition formula `ψ_{2, 0} ∘ ψ^↑_{1, 2}`**: over any commutative ring `R` and
`4 ≤ m`, `ψ_{2, 0}(ψ^↑_{1, 2}(g)) = (m - 1) • ψ_{1, 0}(g)`. -/
theorem twoRowInclusionHom_two_zero_comp_upInclusion (R : Type*) [CommRing R] {m : ℕ}
    (hm : 4 ≤ m)
    (g : (permutationModule (R := R) (Nat.Partition.twoRow m 1 (by omega))).V) :
    twoRowInclusionHom R (by omega : 2 * 2 ≤ m) (by omega : 2 * 0 ≤ m)
      (twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) (by omega : 2 * 2 ≤ m) g) =
      ((m - 1 : ℕ) : R) •
        twoRowInclusionHom R (by omega : 2 * 1 ≤ m) (by omega : 2 * 0 ≤ m) g := by
  let hm2 : 2 * 2 ≤ m := by omega
  let hm1 : 2 * 1 ≤ m := by omega
  let hm0 : 2 * 0 ≤ m := by omega
  have h0 : ∀ v : (permutationModule (R := R) (Nat.Partition.twoRow m 2 hm2)).V,
      twoRowInclusionHom R hm2 hm0 v =
        tabloidForm (R := R) (Nat.Partition.twoRow m 2 hm2) v (allOnesPermVec R hm2) •
          allOnesPermVec R hm0 := fun v ↦ by
    apply (twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.injective
    apply MonoidAlgebra.coeff_injective; ext T
    have hT : T = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp T.property)
    subst hT
    rw [map_smul, allOnesPermVec_def R hm0, LinearEquiv.apply_symm_apply, MonoidAlgebra.coeff_smul,
      smul_apply, allOnesSubsetVec_coeff, smul_eq_mul, mul_one]
    have h1 : ((twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv
        (twoRowInclusionHom R hm2 hm0 v)).coeff ⟨∅, Finset.card_empty⟩ =
        tabloidForm (R := R) (Nat.Partition.twoRow m 0 hm0)
          (twoRowInclusionHom R hm2 hm0 v) (allOnesPermVec R hm0) := by
      rw [← tabloidForm_twoRowPermutationModuleEquiv R hm0, allOnesPermVec_def,
        show twoRowPermutationModuleEquiv R m 0 hm0
          ((twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.symm (allOnesSubsetVec R m 0)) =
          allOnesSubsetVec R m 0 from
          (twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.apply_symm_apply _,
        allOnesSubsetVec_def, Fintype.sum_eq_single ⟨∅, Finset.card_empty⟩
          (fun U hU ↦ absurd (Subtype.ext (Finset.card_eq_zero.mp U.property)) hU),
        permutationForm_single_right, mul_one]; rfl
    rw [h1, tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom R hm2 hm0 v _,
      twoRowUpInclusionHom_zero_allOnesPermVec R hm2]
  rw [h0, permutationForm_comm (twoRowUpInclusionHom R hm1 hm2 g) (allOnesPermVec R hm2),
    ← tabloidForm_twoRowInclusionHom_eq_twoRowUpInclusionHom R hm2 hm1 (allOnesPermVec R hm2) g,
    twoRowInclusionHom_allOnesPermVec R hm2 (by omega : 1 ≤ 2),
    show Nat.choose (m - 1) (2 - 1) = m - 1 from Nat.choose_one_right (m - 1),
    map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, permutationForm_comm,
    twoRowInclusionHom_one_zero_eq_tabloidForm_smul R hm1 g]

end CompositionFormulas

end SymmetricGroup
