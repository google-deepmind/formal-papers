/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Presentation.PowerConjugate.NormalForm

import Mathlib.Data.Finite.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Power-Conjugate Subnormal Divisibility, Consistency, and Finite Solvable Groups

This module develops the structural theory of triangular power-conjugate presentations on top of
`TauCeti.GroupTheory.Presentation.PowerConjugate.NormalForm`:

1. **Subnormal suffix filtration and exact order divisibility**: for any ordered generator family
   `x : Fin n → G` satisfying positive triangular power-conjugate relations with bounds
   `m : Fin n → ℕ`, the suffix subgroups `TauCeti.generatorSuffix x k` form a finite subnormal
   series with cyclic successive quotients whose relative indices divide `m i`. Consequently
   `Nat.card (Subgroup.closure (Set.range x))` equals the product of the relative indices, divides
   `∏ i, m i`, is a `p`-group when every `m i` is a power of `p`, and is solvable.
2. **Consistency characterizations**: injectivity (equivalently bijectivity) of
   `TauCeti.powerConjugateNormalForm x m` holds if and only if every relative index equals `m i`,
   if and only if no proper positive power `x i ^ k` (`0 < k < m i`) lies in
   `TauCeti.generatorSuffix x ((i : ℕ) + 1)`.
3. **Finite solvable group characterization**: a group `G` is finite and solvable if and only if it
   admits a generating power-conjugate family, and if and only if it admits a *consistent*
   generating power-conjugate family whose bounds `m i` are all prime numbers.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.GroupTheory.Presentation.generatorSuffix_eq_sup_zpowers`,
  `PaperLib.GroupTheory.Presentation.finite_generatorSuffix_of_power_conjugate`,
  `PaperLib.GroupTheory.Presentation.normal_subgroupOf_generatorSuffix_succ`,
  `PaperLib.GroupTheory.Presentation.isCyclic_quotient_generatorSuffix`,
  `PaperLib.GroupTheory.Presentation.relIndex_generatorSuffix_dvd`,
  `PaperLib.GroupTheory.Presentation.natCard_closure_eq_prod_relIndex_generatorSuffix`,
  `PaperLib.GroupTheory.Presentation.card_closure_dvd_of_power_conjugate`,
  `PaperLib.GroupTheory.Presentation.isPGroup_closure_of_power_conjugate`,
  `PaperLib.GroupTheory.Presentation.isSolvable_closure_of_power_conjugate`: subnormal filtration,
  relative-index divisibility, `p`-group criterion, and solvability.
* `PaperLib.GroupTheory.Presentation.powerConjugateNormalForm_injective_iff_forall_relIndex_eq`,
  `PaperLib.GroupTheory.Presentation.powerConjugateNormalForm_bijective_iff_forall_relIndex_eq`,
  `PaperLib.GroupTheory.Presentation.powerConjugateNormalForm_injective_iff_forall_pow_notMem`,
  `PaperLib.GroupTheory.Presentation.powerConjugateNormalForm_bijective_iff_forall_pow_notMem`:
  consistency criteria for normal-form evaluation.
* In `PaperLib.GroupTheory.Presentation`, `finite_and_isSolvable_iff_exists_power_conjugate` and
  `finite_and_isSolvable_iff_exists_prime_consistent_power_conjugate`:
  characterizations of finite solvable groups.

## References

* C. C. Sims, *Computation with Finitely Presented Groups*, Cambridge University Press, Cambridge,
  1994, `doi:10.1017/cbo9780511574702`.
* D. F. Holt, B. Eick, and E. A. O'Brien, *Handbook of Computational Group Theory*,
  Chapman & Hall/CRC, Boca Raton, FL, 2005, `doi:10.1201/9781420035216`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982,
  `doi:10.1007/978-1-4684-0128-8`.
* Juliana Silva Canella, Norai Romeu Rocco, *The Non-Abelian Tensor Square of Finite Metacyclic
  Groups*, arXiv:2510.16178 (2025) (source licensed under CC BY 4.0).

## Tags

power-conjugate presentation, polycyclic presentation, subnormal series, solvable group
-/

public section

namespace PaperLib.GroupTheory.Presentation

open TauCeti

/-! ### 1. Subnormal Suffix Filtration and Exact Order Divisibility -/

section SubnormalDivisibility

variable {G : Type*} [Group G]

/-- Each suffix subgroup `generatorSuffix x i` is obtained by adjoining `zpowers (x i)` to the
next suffix subgroup `generatorSuffix x ((i : ℕ) + 1)`. -/
theorem generatorSuffix_eq_sup_zpowers {n : ℕ} (x : Fin n → G) (i : Fin n) :
    generatorSuffix x i = generatorSuffix x ((i : ℕ) + 1) ⊔ Subgroup.zpowers (x i) := by
  rw [generatorSuffix_def, generatorSuffix_def]
  have hset : {j : Fin n | (i : ℕ) ≤ (j : ℕ)} =
      insert i {j : Fin n | (i : ℕ) + 1 ≤ (j : ℕ)} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
  rw [hset, Set.image_insert_eq, Set.insert_eq, Subgroup.closure_union,
    ← Subgroup.zpowers_eq_closure, sup_comm]

/-- Under positive triangular power-conjugate relations, every suffix subgroup
`generatorSuffix x k` is finite. -/
theorem finite_generatorSuffix_of_power_conjugate {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1))
    (k : ℕ) : Finite (generatorSuffix x k) := by
  have : Finite (Subgroup.closure (Set.range x)) :=
    finite_closure_of_power_conjugate x m hm hpow hconj
  have hle : generatorSuffix x k ≤ Subgroup.closure (Set.range x) :=
    generatorSuffix_zero x ▸ generatorSuffix_antitone x (Nat.zero_le k)
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- Under positive triangular power-conjugate relations, each suffix subgroup
`generatorSuffix x (k + 1)` is normal in `generatorSuffix x k`. -/
theorem normal_subgroupOf_generatorSuffix_succ {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1))
    (k : ℕ) :
    ((generatorSuffix x (k + 1)).subgroupOf (generatorSuffix x k)).Normal := by
  by_cases hk : k < n
  · let i : Fin n := ⟨k, hk⟩
    have : Finite (generatorSuffix x ((i : ℕ) + 1)) :=
      finite_generatorSuffix_of_power_conjugate x m hm hpow hconj ((i : ℕ) + 1)
    have hxi : x i ∈ Subgroup.normalizer (generatorSuffix x ((i : ℕ) + 1)) :=
      mem_normalizer_generatorSuffix x ((i : ℕ) + 1) fun j hj ↦
        hconj i j (Fin.lt_def.mpr hj)
    have hle_norm : generatorSuffix x i ≤
        Subgroup.normalizer (generatorSuffix x ((i : ℕ) + 1)) := by
      rw [generatorSuffix_eq_sup_zpowers x i]
      exact sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hxi)
    refine ⟨fun y hy z ↦ Subgroup.mem_subgroupOf.mpr ?_⟩
    exact (Subgroup.mem_normalizer_iff.mp (hle_norm z.property) y.val).mp
      (Subgroup.mem_subgroupOf.mp hy)
  · rw [generatorSuffix_eq_bot_of_le x (Nat.le_succ_of_le (Nat.not_lt.mp hk))]
    infer_instance

/-- Whenever `generatorSuffix x (k + 1)` is normal in `generatorSuffix x k`, the successive
quotient is cyclic. -/
theorem isCyclic_quotient_generatorSuffix {n : ℕ} (x : Fin n → G) (k : ℕ)
    [((generatorSuffix x (k + 1)).subgroupOf (generatorSuffix x k)).Normal] :
    IsCyclic
      (generatorSuffix x k ⧸ (generatorSuffix x (k + 1)).subgroupOf (generatorSuffix x k)) := by
  set K := generatorSuffix x k
  set N := (generatorSuffix x (k + 1)).subgroupOf K
  by_cases hk : k < n
  · let i : Fin n := ⟨k, hk⟩
    let g : K := ⟨x i, apply_mem_generatorSuffix x i le_rfl⟩
    let q : K ⧸ N := QuotientGroup.mk' N g
    refine ⟨⟨q, fun z ↦ ?_⟩⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    let L : Subgroup G := ((Subgroup.zpowers q).comap (QuotientGroup.mk' N)).map K.subtype
    have hyL : (y : G) ∈ L := by
      have hK_le : generatorSuffix x i ≤ L := by
        rw [generatorSuffix_eq_sup_zpowers x i]
        refine sup_le ?_ (Subgroup.zpowers_le.mpr ⟨g, Subgroup.mem_zpowers q, rfl⟩)
        intro h hh
        let hK : K := ⟨h, generatorSuffix_antitone x (Nat.le_succ k) hh⟩
        have hhN : hK ∈ N := hh
        refine ⟨hK, ?_, rfl⟩
        change QuotientGroup.mk' N hK ∈ Subgroup.zpowers q
        have hmk1 : QuotientGroup.mk' N hK = 1 := by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hhN
        rw [hmk1]; exact one_mem _
      exact hK_le y.property
    obtain ⟨y', hy', hy'eq⟩ := hyL
    exact Subtype.ext hy'eq ▸ hy'
  · have hbot : K = ⊥ := generatorSuffix_eq_bot_of_le x (Nat.not_lt.mp hk)
    refine ⟨⟨1, fun z ↦ ⟨0, ?_⟩⟩⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hy1 : y = 1 := Subtype.ext (by simpa [hbot] using y.property)
    simp [hy1]

private lemma relIndex_generatorSuffix_eq_orderOf {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1))
    (i : Fin n)
    [((generatorSuffix x ((i : ℕ) + 1)).subgroupOf (generatorSuffix x i)).Normal] :
    (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i) =
      orderOf (QuotientGroup.mk'
        ((generatorSuffix x ((i : ℕ) + 1)).subgroupOf (generatorSuffix x i))
        ⟨x i, apply_mem_generatorSuffix x i le_rfl⟩) := by
  set K := generatorSuffix x i
  set N := (generatorSuffix x ((i : ℕ) + 1)).subgroupOf K
  let g : K := ⟨x i, apply_mem_generatorSuffix x i le_rfl⟩
  let q : K ⧸ N := QuotientGroup.mk' N g
  have : Finite (generatorSuffix x ((i : ℕ) + 1)) :=
    finite_generatorSuffix_of_power_conjugate x m hm hpow hconj ((i : ℕ) + 1)
  have hxi : x i ∈ Subgroup.normalizer (generatorSuffix x ((i : ℕ) + 1)) :=
    mem_normalizer_generatorSuffix x ((i : ℕ) + 1) fun j hj ↦ hconj i j (Fin.lt_def.mpr hj)
  have htop : Subgroup.zpowers q = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hy_sup : (y : G) ∈ generatorSuffix x ((i : ℕ) + 1) ⊔ Subgroup.zpowers (x i) :=
      generatorSuffix_eq_sup_zpowers x i ▸ y.property
    obtain ⟨h, r, hr⟩ :=
      ((generatorSuffix x ((i : ℕ) + 1)).mem_sup_zpowers_iff_exists_mul_pow
        (hm i) hxi (hpow i)).mp hy_sup
    let hK : K := ⟨h.val, generatorSuffix_antitone x (Nat.le_succ i) h.property⟩
    have hy_eq : y = hK * g ^ (r : ℕ) := Subtype.ext hr.symm
    have hmk_h : QuotientGroup.mk' N hK = 1 := by
      have hhN : hK ∈ N := h.property
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hhN
    rw [hy_eq, map_mul, hmk_h, one_mul, map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers q) _
  change N.index = orderOf q
  rw [Subgroup.index_eq_card, ← Nat.card_zpowers, htop, Subgroup.card_top]

/-- Under positive triangular power-conjugate relations, each relative index
`[generatorSuffix x i : generatorSuffix x (i + 1)]` divides the declared bound `m i`. -/
theorem relIndex_generatorSuffix_dvd {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1))
    (i : Fin n) :
    (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i) ∣ m i := by
  have : ((generatorSuffix x ((i : ℕ) + 1)).subgroupOf (generatorSuffix x i)).Normal :=
    normal_subgroupOf_generatorSuffix_succ x m hm hpow hconj i
  rw [relIndex_generatorSuffix_eq_orderOf x m hm hpow hconj i]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact hpow i

/-- The `Nat.card` of `Subgroup.closure (Set.range x)` telescopes into the product of the
successive suffix relative indices. -/
theorem natCard_closure_eq_prod_relIndex_generatorSuffix {n : ℕ} (x : Fin n → G) :
    Nat.card (Subgroup.closure (Set.range x)) =
      ∏ i : Fin n, (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcard_bot : ∀ H : Subgroup G, (⊥ : Subgroup G).relIndex H = Nat.card H := fun H ↦ by
      rw [Subgroup.relIndex, Subgroup.bot_subgroupOf, Subgroup.index_bot]
    have hmul := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (generatorSuffix x 1)
      (generatorSuffix x 0) bot_le (generatorSuffix_antitone x (Nat.zero_le 1))
    rw [hcard_bot, hcard_bot, generatorSuffix_zero] at hmul
    have h1 : generatorSuffix x 1 =
        Subgroup.closure (Set.range fun i : Fin n ↦ x i.succ) := by
      rw [generatorSuffix_succ, generatorSuffix_zero]
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [← hmul, mul_comm, h1, ih (fun i : Fin n ↦ x i.succ)]
    refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
    · rw [← h1, Fin.val_zero, zero_add, generatorSuffix_zero]
    · rw [Fin.val_succ, generatorSuffix_succ, generatorSuffix_succ]

/-- **Exact order divisibility for power-conjugate families.** Under positive triangular
power-conjugate relations, the order of the generated subgroup divides `∏ i, m i`. -/
theorem card_closure_dvd_of_power_conjugate {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Nat.card (Subgroup.closure (Set.range x)) ∣ ∏ i : Fin n, m i := by
  rw [natCard_closure_eq_prod_relIndex_generatorSuffix]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
    relIndex_generatorSuffix_dvd x m hm hpow hconj i

/-- If every power bound `m i` is a power of a prime `p`, a triangular power-conjugate family
generates a `p`-group. -/
theorem isPGroup_closure_of_power_conjugate {n p : ℕ} [hp : Fact p.Prime] (x : Fin n → G)
    (m : Fin n → ℕ) (hmp : ∀ i : Fin n, ∃ k : ℕ, m i = p ^ k)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    IsPGroup p (Subgroup.closure (Set.range x)) := by
  choose k hk using hmp
  have hm : ∀ i : Fin n, 0 < m i := fun i ↦ hk i ▸ pow_pos hp.out.pos (k i)
  have hdvd := card_closure_dvd_of_power_conjugate x m hm hpow hconj
  have hprod : ∏ i : Fin n, m i = p ^ ∑ i : Fin n, k i := by
    simp_rw [hk, Finset.prod_pow_eq_pow_sum]
  rw [hprod] at hdvd
  exact IsPGroup.of_card_dvd_pow hdvd

/-- Every subgroup generated by a positive triangular power-conjugate family is solvable. -/
theorem isSolvable_closure_of_power_conjugate {n : ℕ} (x : Fin n → G) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Group.IsSolvable (Subgroup.closure (Set.range x)) := by
  induction n with
  | zero =>
    have hbot : Subgroup.closure (Set.range x) = ⊥ := by
      rw [← generatorSuffix_zero, generatorSuffix_self]
    rw [hbot]; infer_instance
  | succ n ih =>
    have hpow' : ∀ i : Fin n,
        x i.succ ^ m i.succ ∈ generatorSuffix (fun j ↦ x j.succ) ((i : ℕ) + 1) := fun i ↦ by
      simpa only [← generatorSuffix_succ, Fin.val_succ] using hpow i.succ
    have hconj' : ∀ i j : Fin n, i < j →
        x i.succ * x j.succ * (x i.succ)⁻¹ ∈
          generatorSuffix (fun l ↦ x l.succ) ((i : ℕ) + 1) := fun i j hij ↦ by
      simpa only [← generatorSuffix_succ, Fin.val_succ] using
        hconj i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have htail : Group.IsSolvable (Subgroup.closure (Set.range fun i : Fin n ↦ x i.succ)) :=
      ih (fun i ↦ x i.succ) (fun i ↦ m i.succ) (fun i ↦ hm i.succ) hpow' hconj'
    have h1 : generatorSuffix x 1 = Subgroup.closure (Set.range fun i : Fin n ↦ x i.succ) := by
      rw [generatorSuffix_succ, generatorSuffix_zero]
    have : Group.IsSolvable (generatorSuffix x 1) := h1 ▸ htail
    set K := generatorSuffix x 0
    set N := (generatorSuffix x 1).subgroupOf K
    have : N.Normal := normal_subgroupOf_generatorSuffix_succ x m hm hpow hconj 0
    have : IsCyclic (K ⧸ N) := isCyclic_quotient_generatorSuffix x 0
    have : IsMulCommutative (K ⧸ N) := inferInstance
    have : Group.IsSolvable N :=
      (MulEquiv.isSolvable_congr
        (Subgroup.subgroupOfEquivOfLe (generatorSuffix_antitone x (Nat.zero_le 1)))).mpr
        inferInstance
    have hK : Group.IsSolvable K := Group.isSolvable_of_subgroup_quotient N
    rwa [← generatorSuffix_zero]

end SubnormalDivisibility

/-! ### 2. Consistency Characterizations for Power-Conjugate Normal Forms -/

section Consistency

variable {G : Type*} [Group G]

private lemma prod_fin_eq_iff_forall_eq {n : ℕ} {r m : Fin n → ℕ}
    (hr_pos : ∀ i, 0 < r i) (hr_le : ∀ i, r i ≤ m i) :
    ∏ i : Fin n, r i = ∏ i : Fin n, m i ↔ ∀ i : Fin n, r i = m i := by
  refine ⟨?_, fun heq ↦ Finset.prod_congr rfl fun i _ ↦ heq i⟩
  induction n with
  | zero => intro _ i; exact i.elim0
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    intro hprod
    have hprod_tail_pos : 0 < ∏ i : Fin n, r i.succ :=
      Finset.prod_pos fun i _ ↦ hr_pos i.succ
    have hle_tail : ∏ i : Fin n, r i.succ ≤ ∏ i : Fin n, m i.succ :=
      Finset.prod_le_prod fun i _ ↦ hr_le i.succ
    have hr0_eq : r 0 = m 0 := by
      by_contra hne
      have hlt0 : r 0 < m 0 := lt_of_le_of_ne (hr_le 0) hne
      have hlt_mul : r 0 * ∏ i : Fin n, r i.succ < m 0 * ∏ i : Fin n, m i.succ :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt0 hprod_tail_pos)
          (Nat.mul_le_mul_left (m 0) hle_tail)
      exact (ne_of_lt hlt_mul) hprod
    have htail_eq : ∏ i : Fin n, r i.succ = ∏ i : Fin n, m i.succ :=
      Nat.eq_of_mul_eq_mul_left (hr_pos 0) (hr0_eq ▸ hprod)
    exact Fin.cases hr0_eq (ih (fun i ↦ hr_pos i.succ) (fun i ↦ hr_le i.succ) htail_eq)

/-- **Relative-index consistency criterion.** Under positive triangular power-conjugate relations,
`powerConjugateNormalForm x m` is injective if and only if each relative index
`[generatorSuffix x i : generatorSuffix x (i + 1)]` equals `m i`. -/
theorem powerConjugateNormalForm_injective_iff_forall_relIndex_eq {n : ℕ} (x : Fin n → G)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Function.Injective (powerConjugateNormalForm x m) ↔
      ∀ i : Fin n, (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i) = m i := by
  rw [powerConjugateNormalForm_injective_iff x m hm hpow hconj,
    natCard_closure_eq_prod_relIndex_generatorSuffix]
  set r : Fin n → ℕ := fun i ↦ (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i)
  have hr_le : ∀ i : Fin n, r i ≤ m i := fun i ↦
    Nat.le_of_dvd (hm i) (relIndex_generatorSuffix_dvd x m hm hpow hconj i)
  have : Finite (Subgroup.closure (Set.range x)) :=
    finite_closure_of_power_conjugate x m hm hpow hconj
  have hprod_pos : 0 < ∏ i : Fin n, r i := by
    rw [← natCard_closure_eq_prod_relIndex_generatorSuffix]; exact Nat.card_pos
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦
    Nat.pos_of_ne_zero fun h0 ↦
      (ne_of_gt hprod_pos) (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  exact prod_fin_eq_iff_forall_eq hr_pos hr_le

/-- **Bijective relative-index consistency criterion.** -/
theorem powerConjugateNormalForm_bijective_iff_forall_relIndex_eq {n : ℕ} (x : Fin n → G)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Function.Bijective (powerConjugateNormalForm x m) ↔
      ∀ i : Fin n, (generatorSuffix x ((i : ℕ) + 1)).relIndex (generatorSuffix x i) = m i := by
  rw [Function.Bijective, and_iff_left (powerConjugateNormalForm_surjective x m hm hpow hconj)]
  exact powerConjugateNormalForm_injective_iff_forall_relIndex_eq x m hm hpow hconj

/-- **Non-redundant power consistency criterion.** Under positive triangular power-conjugate
relations, `powerConjugateNormalForm x m` is injective if and only if for every `i : Fin n` and
`0 < k < m i`, `x i ^ k ∉ generatorSuffix x ((i : ℕ) + 1)`. -/
theorem powerConjugateNormalForm_injective_iff_forall_pow_notMem {n : ℕ} (x : Fin n → G)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Function.Injective (powerConjugateNormalForm x m) ↔
      ∀ (i : Fin n) (k : ℕ), 0 < k → k < m i →
        x i ^ k ∉ generatorSuffix x ((i : ℕ) + 1) := by
  rw [powerConjugateNormalForm_injective_iff_forall_relIndex_eq x m hm hpow hconj]
  refine forall_congr' fun i ↦ ?_
  have : ((generatorSuffix x ((i : ℕ) + 1)).subgroupOf (generatorSuffix x i)).Normal :=
    normal_subgroupOf_generatorSuffix_succ x m hm hpow hconj i
  rw [relIndex_generatorSuffix_eq_orderOf x m hm hpow hconj i]
  set N := (generatorSuffix x ((i : ℕ) + 1)).subgroupOf (generatorSuffix x i)
  set q : generatorSuffix x i ⧸ N :=
    QuotientGroup.mk' N ⟨x i, apply_mem_generatorSuffix x i le_rfl⟩
  have hpow_iff : ∀ k : ℕ, x i ^ k ∈ generatorSuffix x ((i : ℕ) + 1) ↔ q ^ k = 1 := fun k ↦ by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']; rfl
  have hq_mi : q ^ m i = 1 := (hpow_iff (m i)).mp (hpow i)
  have hord_pos : 0 < orderOf q :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m i, hm i, hq_mi⟩)
  have hord_le : orderOf q ≤ m i := orderOf_le_of_pow_eq_one (hm i) hq_mi
  refine ⟨fun hord k hk0 hklt hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hle := orderOf_le_of_pow_eq_one hk0 ((hpow_iff k).mp hmem)
    omega
  · by_contra hne
    exact hnot (orderOf q) hord_pos (lt_of_le_of_ne hord_le hne)
      ((hpow_iff (orderOf q)).mpr (pow_orderOf_eq_one q))

/-- **Bijective non-redundant power consistency criterion.** -/
theorem powerConjugateNormalForm_bijective_iff_forall_pow_notMem {n : ℕ} (x : Fin n → G)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hpow : ∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1))
    (hconj : ∀ i j : Fin n, i < j →
      x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) :
    Function.Bijective (powerConjugateNormalForm x m) ↔
      ∀ (i : Fin n) (k : ℕ), 0 < k → k < m i →
        x i ^ k ∉ generatorSuffix x ((i : ℕ) + 1) := by
  rw [Function.Bijective, and_iff_left (powerConjugateNormalForm_surjective x m hm hpow hconj)]
  exact powerConjugateNormalForm_injective_iff_forall_pow_notMem x m hm hpow hconj

end Consistency

/-! ### 3. Characterization of Finite Solvable Groups via Power-Conjugate Presentations -/

section FiniteSolvable

private lemma generatorSuffix_comp_subtype {G : Type*} [Group G] (N : Subgroup G) {n : ℕ}
    (x : Fin n → N) (k : ℕ) :
    generatorSuffix (N.subtype ∘ x) k = (generatorSuffix x k).map N.subtype := by
  rw [generatorSuffix_def, generatorSuffix_def, MonoidHom.map_closure, Set.image_comp]

private lemma exists_prime_consistent_pc_aux :
    ∀ (c : ℕ) {G : Type*} [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = c →
        ∃ (n : ℕ) (x : Fin n → G) (m : Fin n → ℕ),
          (∀ i, (m i).Prime) ∧
          Subgroup.closure (Set.range x) = ⊤ ∧
          (∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
          (∀ i j : Fin n, i < j →
            x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
          Function.Bijective (powerConjugateNormalForm x m) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro G _ _ _ hc
    by_cases hsub : Subsingleton G
    · -- Step 1: Trivial group uses `n = 0` and empty generator/bound tuples.
      refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Subsingleton.elim _ _,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ _ ↦ funext fun i ↦ i.elim0, ?_⟩
      exact powerConjugateNormalForm_surjective Fin.elim0 Fin.elim0
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    · -- Step 2: Obtain a prime-index normal subgroup `N` and apply the induction hypothesis.
      have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨N, hNnorm, hp⟩ := Group.IsSolvable.exists_normal_index_prime G
      have hcardN_lt : Nat.card N < c := by
        rw [← hc, ← Subgroup.card_mul_index N]
        exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      obtain ⟨n, xN, mN, hmN, hclN, hpowN, hconjN, hbijN⟩ := ih (Nat.card N) hcardN_lt rfl
      -- Step 3: Lift a non-trivial coset generator `g₀` of `G ⧸ N` and check relations.
      have hcardQ : Nat.card (G ⧸ N) = N.index := Subgroup.index_eq_card N
      have : Fact N.index.Prime := ⟨hp⟩
      have : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp (hcardQ ▸ hp.one_lt)
      obtain ⟨q₀, hq₀_ne⟩ := exists_ne (1 : G ⧸ N)
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective N q₀
      let x : Fin (n + 1) → G := Fin.cons g₀ (N.subtype ∘ xN)
      let m : Fin (n + 1) → ℕ := Fin.cons N.index mN
      have hm_prime : ∀ i : Fin (n + 1), (m i).Prime := Fin.cases hp hmN
      have htail_eq : ∀ k : ℕ,
          generatorSuffix x (k + 1) = (generatorSuffix xN k).map N.subtype := fun k ↦ by
        rw [generatorSuffix_succ]; exact generatorSuffix_comp_subtype N xN k
      have hsuf1 : generatorSuffix x 1 = N := by
        rw [htail_eq 0, generatorSuffix_zero, hclN, ← MonoidHom.range_eq_map,
          Subgroup.range_subtype]
      have hcl_top : Subgroup.closure (Set.range x) = ⊤ := by
        rw [closure_range_eq_generatorSuffix_sup_zpowers, hsuf1, eq_top_iff]
        have hztop : Subgroup.zpowers q₀ = ⊤ := zpowers_eq_top_of_prime_card hcardQ hq₀_ne
        intro g _
        have htop_mem : QuotientGroup.mk' N g ∈ (⊤ : Subgroup (G ⧸ N)) := Subgroup.mem_top _
        rw [← hztop] at htop_mem
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp htop_mem
        have hmemN : g * (g₀ ^ z)⁻¹ ∈ N := by
          rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hg₀, hz]
          exact mul_inv_cancel _
        have hx0 : x 0 = g₀ := Fin.cons_zero _ _
        have hg_eq : (g * (g₀ ^ z)⁻¹) * g₀ ^ z = g := by simp [mul_assoc]
        rw [hx0, ← hg_eq]
        exact Subgroup.mul_mem_sup hmemN (Subgroup.zpow_mem_zpowers g₀ z)
      have hpow_x : ∀ i : Fin (n + 1), x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1) :=
        Fin.cases (by
          rw [Fin.val_zero, zero_add, hsuf1, ← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
          change QuotientGroup.mk' N (g₀ ^ N.index) = 1
          rw [map_pow, hg₀, ← hcardQ]; exact pow_card_eq_one') fun i ↦ by
          rw [Fin.val_succ, htail_eq ((i : ℕ) + 1)]
          exact ⟨xN i ^ mN i, hpowN i, rfl⟩
      have hconj_x : ∀ i j : Fin (n + 1), i < j →
          x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1) :=
        Fin.cases (Fin.cases (fun h ↦ (lt_irrefl 0 h).elim) fun j _ ↦ by
          rw [Fin.val_zero, zero_add, hsuf1]; exact hNnorm.conj_mem _ (xN j).property g₀) fun i ↦
          Fin.cases (fun h ↦ (Nat.not_lt_zero _ (Fin.lt_def.mp h)).elim) fun j hij ↦ by
            rw [Fin.val_succ, htail_eq ((i : ℕ) + 1)]
            exact ⟨xN i * xN j * (xN i)⁻¹, hconjN i j (Fin.succ_lt_succ_iff.mp hij), rfl⟩
      -- Step 4: Verify bijectivity of `powerConjugateNormalForm x m` via cardinality.
      have hm_pos : ∀ i : Fin (n + 1), 0 < m i := fun i ↦ (hm_prime i).pos
      have hbij_x : Function.Bijective (powerConjugateNormalForm x m) := by
        refine ⟨?_, powerConjugateNormalForm_surjective x m hm_pos hpow_x hconj_x⟩
        rw [powerConjugateNormalForm_injective_iff x m hm_pos hpow_x hconj_x]
        have hcard_N_prod : Nat.card N = ∏ i : Fin n, mN i := by
          have hcl_card : Nat.card (Subgroup.closure (Set.range xN)) = Nat.card N :=
            hclN ▸ Nat.card_congr Subgroup.topEquiv.toEquiv
          exact hcl_card ▸ (powerConjugateNormalForm_injective_iff xN mN
            (fun i ↦ (hmN i).pos) hpowN hconjN).mp hbijN.1
        have hcard_top : Nat.card (Subgroup.closure (Set.range x)) = Nat.card G :=
          hcl_top ▸ Nat.card_congr Subgroup.topEquiv.toEquiv
        rw [hcard_top, Fin.prod_univ_succ]
        change Nat.card G = N.index * ∏ i : Fin n, mN i
        rw [← hcard_N_prod, mul_comm, Subgroup.card_mul_index]
      exact ⟨n + 1, x, m, hm_prime, hcl_top, hpow_x, hconj_x, hbij_x⟩

/-- **Characterization of finite solvable groups via prime consistent power-conjugate
presentations.** A group `G` is finite and solvable if and only if it admits a generating
power-conjugate family whose bounds `m i` are prime numbers and whose normal-form evaluation map
`powerConjugateNormalForm x m` is bijective. -/
theorem finite_and_isSolvable_iff_exists_prime_consistent_power_conjugate (G : Type*) [Group G] :
    (Finite G ∧ Group.IsSolvable G) ↔
      ∃ (n : ℕ) (x : Fin n → G) (m : Fin n → ℕ),
        (∀ i, (m i).Prime) ∧
        Subgroup.closure (Set.range x) = ⊤ ∧
        (∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        (∀ i j : Fin n, i < j →
          x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        Function.Bijective (powerConjugateNormalForm x m) := by
  refine ⟨fun ⟨_, _⟩ ↦ exists_prime_consistent_pc_aux (Nat.card G) rfl, ?_⟩
  rintro ⟨n, x, m, hm_prime, htop, hpow, hconj, -⟩
  have hm : ∀ i, 0 < m i := fun i ↦ (hm_prime i).pos
  have : Finite (Subgroup.closure (Set.range x)) :=
    finite_closure_of_power_conjugate x m hm hpow hconj
  have : Group.IsSolvable (Subgroup.closure (Set.range x)) :=
    isSolvable_closure_of_power_conjugate x m hm hpow hconj
  let e : Subgroup.closure (Set.range x) ≃* G :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  exact ⟨Finite.of_equiv _ e.toEquiv, (MulEquiv.isSolvable_congr e).mp inferInstance⟩

/-- **Characterization of finite solvable groups via power-conjugate presentations.** A group `G`
is finite and solvable if and only if it admits a generating positive triangular power-conjugate
family. -/
theorem finite_and_isSolvable_iff_exists_power_conjugate (G : Type*) [Group G] :
    (Finite G ∧ Group.IsSolvable G) ↔
      ∃ (n : ℕ) (x : Fin n → G) (m : Fin n → ℕ),
        (∀ i, 0 < m i) ∧
        Subgroup.closure (Set.range x) = ⊤ ∧
        (∀ i : Fin n, x i ^ m i ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        (∀ i j : Fin n, i < j →
          x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) := by
  constructor
  · intro h
    obtain ⟨n, x, m, hm_prime, htop, hpow, hconj, -⟩ :=
      (finite_and_isSolvable_iff_exists_prime_consistent_power_conjugate G).mp h
    exact ⟨n, x, m, fun i ↦ (hm_prime i).pos, htop, hpow, hconj⟩
  · rintro ⟨n, x, m, hm, htop, hpow, hconj⟩
    have : Finite (Subgroup.closure (Set.range x)) :=
      finite_closure_of_power_conjugate x m hm hpow hconj
    have : Group.IsSolvable (Subgroup.closure (Set.range x)) :=
      isSolvable_closure_of_power_conjugate x m hm hpow hconj
    let e : Subgroup.closure (Set.range x) ≃* G :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact ⟨Finite.of_equiv _ e.toEquiv, (MulEquiv.isSolvable_congr e).mp inferInstance⟩

end FiniteSolvable

/-! ### 4. Concrete Non-Vacuity Witnesses on `Equiv.Perm (Fin 3)` -/

section PermFinThreeWitnesses

private def permThreePCGen : Fin 2 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, finRotate 3]

private lemma permThreePCGen_conj :
    permThreePCGen 0 * permThreePCGen 1 * (permThreePCGen 0)⁻¹ = permThreePCGen 1 ^ 2 := by
  decide

private lemma permThreePCGen_pow_zero : permThreePCGen 0 ^ 2 = 1 := by decide

private lemma permThreePCGen_pow_one : permThreePCGen 1 ^ 3 = 1 := by decide

private lemma permThreePCGen_hpow_two_three :
    ∀ i : Fin 2, permThreePCGen i ^ (![2, 3] : Fin 2 → ℕ) i ∈
      generatorSuffix permThreePCGen ((i : ℕ) + 1) := by
  intro i
  fin_cases i
  · simp [permThreePCGen_pow_zero]
  · simp [permThreePCGen_pow_one]

private lemma permThreePCGen_hconj :
    ∀ i j : Fin 2, i < j →
      permThreePCGen i * permThreePCGen j * (permThreePCGen i)⁻¹ ∈
        generatorSuffix permThreePCGen ((i : ℕ) + 1) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl 0 hij).elim
  · change permThreePCGen 0 * permThreePCGen 1 * (permThreePCGen 0)⁻¹ ∈
      generatorSuffix permThreePCGen 1
    rw [permThreePCGen_conj]
    exact Subgroup.pow_mem _ (apply_mem_generatorSuffix permThreePCGen 1 le_rfl) 2
  · exact (Nat.not_lt_zero 1 (Fin.lt_def.mp hij)).elim
  · exact (lt_irrefl 1 hij).elim

private lemma permThreePCGen_closure_eq_top :
    Subgroup.closure (Set.range permThreePCGen) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  have hmem : σ ∈ ({1, finRotate 3, finRotate 3 ^ 2, Equiv.swap 0 1,
      finRotate 3 * Equiv.swap 0 1, finRotate 3 ^ 2 * Equiv.swap 0 1} :
      Finset (Equiv.Perm (Fin 3))) := by
    revert σ; decide
  have hs0 : Equiv.swap 0 1 ∈ Subgroup.closure (Set.range permThreePCGen) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hc : finRotate 3 ∈ Subgroup.closure (Set.range permThreePCGen) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact hc
  · exact pow_mem hc 2
  · exact hs0
  · exact mul_mem hc hs0
  · exact mul_mem (pow_mem hc 2) hs0

-- Consistent prime power-conjugate witness on `[Nontrivial]` `Equiv.Perm (Fin 3)`:
-- with generators `(0 1)` and `(0 1 2)` and prime bounds `![2, 3]`, `powerConjugateNormalForm`
-- is bijective onto `⊤`.
private theorem permFinThree_consistent_power_conjugate_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ∃ (x : Fin 2 → Equiv.Perm (Fin 3)),
        Subgroup.closure (Set.range x) = ⊤ ∧
        (∀ i : Fin 2, x i ^ (![2, 3] : Fin 2 → ℕ) i ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        (∀ i j : Fin 2, i < j →
          x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        Function.Bijective (powerConjugateNormalForm x ![2, 3]) := by
  refine ⟨inferInstance, permThreePCGen, permThreePCGen_closure_eq_top,
    permThreePCGen_hpow_two_three, permThreePCGen_hconj, ?_⟩
  have hm : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> decide
  refine ⟨?_, powerConjugateNormalForm_surjective _ _ hm
    permThreePCGen_hpow_two_three permThreePCGen_hconj⟩
  rw [powerConjugateNormalForm_injective_iff _ _ hm
    permThreePCGen_hpow_two_three permThreePCGen_hconj, permThreePCGen_closure_eq_top]
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]; decide
  rw [hcard, Fin.prod_univ_two]; rfl

-- Redundant (inconsistent) power-conjugate witness on `[Nontrivial]` `Equiv.Perm (Fin 3)`:
-- inflating the first bound from `2` to `4` preserves all positive triangular
-- power-conjugate hypotheses and surjectivity, while breaking injectivity.
private theorem permFinThree_redundant_power_conjugate_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ∃ (x : Fin 2 → Equiv.Perm (Fin 3)),
        Subgroup.closure (Set.range x) = ⊤ ∧
        (∀ i : Fin 2, x i ^ (![4, 3] : Fin 2 → ℕ) i ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        (∀ i j : Fin 2, i < j →
          x i * x j * (x i)⁻¹ ∈ generatorSuffix x ((i : ℕ) + 1)) ∧
        Function.Surjective (powerConjugateNormalForm x ![4, 3]) ∧
        ¬ Function.Injective (powerConjugateNormalForm x ![4, 3]) := by
  have hm : ∀ i : Fin 2, 0 < (![4, 3] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> decide
  have hpow4 : ∀ i : Fin 2,
      permThreePCGen i ^ (![4, 3] : Fin 2 → ℕ) i ∈
        generatorSuffix permThreePCGen ((i : ℕ) + 1) := by
    intro i; fin_cases i
    · have h4 : permThreePCGen 0 ^ 4 = 1 := by decide
      simp [h4]
    · simp [permThreePCGen_pow_one]
  refine ⟨inferInstance, permThreePCGen, permThreePCGen_closure_eq_top, hpow4,
    permThreePCGen_hconj,
    powerConjugateNormalForm_surjective _ _ hm hpow4 permThreePCGen_hconj, ?_⟩
  rw [powerConjugateNormalForm_injective_iff _ _ hm hpow4 permThreePCGen_hconj,
    permThreePCGen_closure_eq_top]
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]; decide
  rw [hcard, Fin.prod_univ_two]; decide

end PermFinThreeWitnesses

end PaperLib.GroupTheory.Presentation

end
