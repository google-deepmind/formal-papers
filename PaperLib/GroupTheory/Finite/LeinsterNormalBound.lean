module

public import PaperLib.GroupTheory.Finite.LeinsterGroup

import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import PaperLib.GroupTheory.FiniteAbelian.CyclicSubgroupProduct
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Normal Subgroup Count Lower Bounds for Leinster Groups of Four Prime Factors

This module establishes the normal subgroup count lower bound $\tau(G) > 7$ for Leinster groups
of order $p^2 q r$ (with $p, q, r$ pairwise distinct primes) and of squarefree order $p q r s$
(with primes $p < q < r < s$), proved under standard Lean axioms without external pillars.

## Main declarations

* `Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_prime_sq_mul_prime_mul_prime`:
  if $G$ is a Leinster group of order $p^2 q r$ ($p, q, r$ pairwise distinct primes), then
  $\tau(G) > 7$.
* `Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_four_distinct_primes`:
  if $G$ is a Leinster group of order $p q r s$ ($p < q < r < s$ primes), then $\tau(G) > 7$.

## References

* Sekhar Jyoti Baishya, *On Leinster groups of order pqrs*, arXiv:1911.04829 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Subgroup
open scoped commutatorElement

namespace Group

/-! ### 1. General Normal Sublattice, Cyclic Quotient, and Small-Index Helpers -/

private lemma finite_normalSublattice (G : Type*) [Group G] [Finite G] :
    Finite (Subgroup.normalSublattice G) :=
  let _ : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  Subtype.finite

private lemma index_eq_of_card_mul {G : Type*} [Group G] [Finite G] {H : Subgroup G} {c k : ℕ}
    (hc : Nat.card H = c) (hG : c * k = Nat.card G) : H.index = k :=
  Nat.eq_of_mul_eq_mul_left (hc ▸ Nat.card_pos) (by rw [hG, ← H.card_mul_index, hc])

private lemma card_eq_of_index_mul {G : Type*} [Group G] [Finite G] {H : Subgroup G} {k c : ℕ}
    (hk : H.index = k) (hG : c * k = Nat.card G) : Nat.card H = c :=
  Nat.eq_of_mul_eq_mul_right (hk ▸ Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    (by rw [hG, ← H.card_mul_index, hk])

private lemma normalSubgroupCount_of_isCyclic {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) : normalSubgroupCount G = (Nat.card G).divisors.card := by
  have := hcyc.isMulCommutative
  let e : Subgroup.normalSublattice G ≃ Subgroup G :=
    { toFun := Subtype.val, invFun := fun H ↦
        ⟨H, Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_of_isMulCommutative H)⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  rw [normalSubgroupCount_def, Nat.card_congr e]; exact TauCeti.card_subgroups_eq_card_divisors

private lemma card_sup_mul_card_inf {G : Type*} [Group G] [Finite G] (M N : Subgroup G)
    [N.Normal] : Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
  ((Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff M N).mpr
    (Subgroup.mul_normal M N).symm).symm

private lemma isMulCommutative_of_card_lt_six {H : Type*} [Group H] [Finite H]
    (hlt : Nat.card H < 6) : IsMulCommutative H := by
  have hpos : 0 < Nat.card H := Nat.card_pos; interval_cases hc : Nat.card H
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hc).1; infer_instance
  · exact (@isCyclic_of_prime_card H _ 2 ⟨Nat.prime_two⟩ hc).isMulCommutative
  · exact (@isCyclic_of_prime_card H _ 3 ⟨Nat.prime_three⟩ hc).isMulCommutative
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using hc)
  · exact (@isCyclic_of_prime_card H _ 5 ⟨by decide⟩ hc).isMulCommutative

private lemma not_isMulCommutative_quotient_of_not_commutator_le {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : ¬ _root_.commutator G ≤ N) :
    ¬ IsMulCommutative (G ⧸ N) :=
  mt Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hN

private lemma six_le_index_of_not_commutator_le {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hN : ¬ _root_.commutator G ≤ N) : 6 ≤ N.index := by
  rw [Subgroup.index_eq_card]; by_contra hlt; push Not at hlt
  exact not_isMulCommutative_quotient_of_not_commutator_le hN
    (isMulCommutative_of_card_lt_six hlt)

private lemma not_prime_index_of_not_commutator_le {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : ¬ _root_.commutator G ≤ N) : ¬ N.index.Prime := fun hp ↦
  not_isMulCommutative_quotient_of_not_commutator_le hN
    (@isCyclic_of_prime_card (G ⧸ N) _ N.index ⟨hp⟩ (Subgroup.index_eq_card N)).isMulCommutative

private lemma ne_prime_sq_index_of_not_commutator_le {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : ¬ _root_.commutator G ≤ N) {l : ℕ} (hl : l.Prime) :
    N.index ≠ l ^ 2 := fun hsq ↦
  let _ : Fact l.Prime := ⟨hl⟩
  not_isMulCommutative_quotient_of_not_commutator_le hN
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := l)
      ((Subgroup.index_eq_card N).trans hsq))

private lemma mul_sum_card_le_of_le_index {G : Type*} [Group G]
    {F : Finset (Subgroup.normalSublattice G)} {k b : ℕ} (hF : F.card ≤ b)
    (hk : ∀ M ∈ F, k ≤ (M : Subgroup G).index) :
    k * ∑ M ∈ F, Nat.card (M : Subgroup G) ≤ b * Nat.card G := by
  have h1 : ∀ M ∈ F, k * Nat.card (M : Subgroup G) ≤ Nat.card G := fun M hM ↦ by
    have := (M : Subgroup G).card_mul_index; have := hk M hM; nlinarith only [‹_ * _ = _›, this]
  have h2 := Finset.sum_le_card_nsmul F (fun M ↦ k * Nat.card (M : Subgroup G)) (Nat.card G) h1
  rw [← Finset.mul_sum, smul_eq_mul] at h2; exact h2.trans (Nat.mul_le_mul_right _ hF)

private lemma ten_le_index_of_not_eight_dvd {G : Type*} [Group G] [Finite G]
    (hnot8 : ¬ 8 ∣ Nat.card G) {M : Subgroup G} [M.Normal]
    (hMn : ¬ _root_.commutator G ≤ M) (hne6 : M.index ≠ 6) : 10 ≤ M.index := by
  have := six_le_index_of_not_commutator_le hMn
  have : M.index ≠ 7 := fun h ↦ not_prime_index_of_not_commutator_le hMn (h ▸ by decide)
  have : M.index ≠ 8 := fun h ↦ hnot8 (h ▸ Subgroup.index_dvd_card (H := M))
  have : M.index ≠ 9 :=
    fun h ↦ ne_prime_sq_index_of_not_commutator_le hMn Nat.prime_three (by simpa using h)
  omega

private lemma isMulCommutative_of_le_center_of_isCyclic {H : Type*} [Group H]
    {C : Subgroup H} [C.Normal] (hCZ : C ≤ Subgroup.center H)
    (hcyc : IsCyclic (H ⧸ C)) : IsMulCommutative H :=
  MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' C)
    (by simpa [QuotientGroup.ker_mk'] using hCZ)

private lemma isMulCommutative_of_card_commutator_eq_two_of_isCyclic {H : Type*} [Group H]
    [Finite H] (hc2 : Nat.card (_root_.commutator H) = 2)
    (hcyc : IsCyclic (H ⧸ _root_.commutator H)) : IsMulCommutative H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAut : Nat.card (MulAut (_root_.commutator H)) = 1 := by
    rw [(isCyclic_of_prime_card hc2).card_mulAut, hc2]; decide
  have : Subsingleton (MulAut (_root_.commutator H)) := (Nat.card_eq_one_iff_unique.mp hAut).1
  refine isMulCommutative_of_le_center_of_isCyclic (C := _root_.commutator H) (fun x hx ↦
    Subgroup.mem_center_iff.mpr fun g ↦ ?_) hcyc
  have h1 : MulAut.conjNormal (H := _root_.commutator H) g = 1 := Subsingleton.elim _ _
  have h2 := congrArg (fun α : MulAut (_root_.commutator H) ↦ (α ⟨x, hx⟩ : H)) h1
  exact mul_inv_eq_iff_eq_mul.mp (by simpa [MulAut.conjNormal_apply] using h2)

private lemma squarefree_six : Squarefree 6 :=
  (show (6 : ℕ) = 2 * 3 by norm_num) ▸ (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma card_commutator_eq_three_of_card_eq_six_of_not_isMulCommutative
    {H : Type*} [Group H] [Finite H] (hH : Nat.card H = 6) (hnc : ¬ IsMulCommutative H) :
    Nat.card (_root_.commutator H) = 3 := by
  have hsolv : Group.IsSolvable H := isSolvable_of_squarefree (hH ▸ squarefree_six)
  have htop : _root_.commutator H < ⊤ := @Group.IsSolvable.commutator_lt_top_of_nontrivial H _
    hsolv (Finite.one_lt_card_iff_nontrivial.mp (by omega))
  have hc_dvd : Nat.card (_root_.commutator H) ∣ 6 := hH ▸ Subgroup.card_subgroup_dvd_card _
  have : Nat.card (_root_.commutator H) ≤ 6 := Nat.le_of_dvd (by decide) hc_dvd
  interval_cases hc : Nat.card (_root_.commutator H) <;> first
    | rfl | exact absurd hc (Nat.card_pos (α := _root_.commutator H)).ne'
    | exact absurd hc_dvd (by decide)
    | exact absurd (Subgroup.eq_top_of_card_eq _ (hc.trans hH.symm)) htop.ne
    | exact absurd ((_root_.commutator_eq_bot_iff (G := H)).mp
        (Subgroup.eq_bot_of_card_eq _ hc)) hnc
    | exact absurd (isMulCommutative_of_card_commutator_eq_two_of_isCyclic hc
        (@isCyclic_of_prime_card _ _ 3 ⟨Nat.prime_three⟩ ((Subgroup.index_eq_card _).trans
          (index_eq_of_card_mul hc (by linarith [hH]))))) hnc

private lemma card_commutator_inf_eq_of_index_eq_six {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hN_idx : N.index = 6) (hN_not : ¬ _root_.commutator G ≤ N) :
    3 * Nat.card ↥(_root_.commutator G ⊓ N) = Nat.card (_root_.commutator G) := by
  have hQc := card_commutator_eq_three_of_card_eq_six_of_not_isMulCommutative
    ((Subgroup.index_eq_card N).trans hN_idx)
    (not_isMulCommutative_quotient_of_not_commutator_le hN_not)
  let f : _root_.commutator G →* G ⧸ N := (QuotientGroup.mk' N).comp (_root_.commutator G).subtype
  have hrng : f.range = _root_.commutator (G ⧸ N) :=
    (by ext y; simp [f] : f.range = (_root_.commutator G).map (QuotientGroup.mk' N)) ▸
      _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)
  have hker : Nat.card f.ker = Nat.card ↥(_root_.commutator G ⊓ N) := by
    have hk : f.ker = N.subgroupOf (_root_.commutator G) := by
      ext ⟨x, hx⟩; simp [f, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]; rfl
    exact hk ▸ Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
      fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmul := f.ker.card_mul_index; rw [Subgroup.index_ker, hrng, hQc, hker] at hmul; omega

private lemma normalSubgroupOrderSum_of_isCyclic {Q : Type*} [Group Q] [Finite Q]
    (hcyc : IsCyclic Q) : normalSubgroupOrderSum Q = ∑ k ∈ (Nat.card Q).divisors, k := by
  classical
  let d := Nat.card Q; have hd0 : d ≠ 0 := Nat.card_pos.ne'; have : NeZero d := ⟨hd0⟩
  rw [normalSubgroupOrderSum_congr (zmodCyclicMulEquiv hcyc).symm]
  have := finite_normalSublattice (Multiplicative (ZMod d))
  let _ := Fintype.ofFinite (Subgroup.normalSublattice (Multiplicative (ZMod d)))
  rw [normalSubgroupOrderSum_eq_sum]
  let iso : Subgroup.normalSublattice (Multiplicative (ZMod d)) ≃ d.divisors :=
    { toFun := fun K ↦ ⟨(ZMod.addSubgroupOrderIsoDivisors d (Subgroup.toAddSubgroup' K.val)).val,
        Nat.mem_divisors.mpr ⟨(ZMod.addSubgroupOrderIsoDivisors d _).property, hd0⟩⟩
      invFun := fun k ↦ ⟨((ZMod.addSubgroupOrderIsoDivisors d).symm
        ⟨k.val, (Nat.mem_divisors.mp k.property).1⟩).toSubgroup,
        Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_of_isMulCommutative _)⟩
      left_inv := fun K ↦ Subtype.ext (Subgroup.toAddSubgroup'.injective
        ((ZMod.addSubgroupOrderIsoDivisors d).symm_apply_apply _))
      right_inv := fun k ↦ Subtype.ext (by
        dsimp only; rw [OrderIso.symm_apply_apply, RelIso.apply_symm_apply]) }
  refine (Fintype.sum_equiv iso _ (fun k ↦ k.val) fun K ↦ ?_).trans
    (Finset.sum_coe_sort d.divisors (fun x ↦ x))
  change Nat.card (K.val : Subgroup (Multiplicative (ZMod d))) =
    (ZMod.addSubgroupOrderIsoDivisors d (Subgroup.toAddSubgroup' K.val)).val
  rw [ZMod.addSubgroupOrderIsoDivisors_apply_val]
  exact Nat.card_congr (Multiplicative.toAdd.subtypeEquiv fun _ ↦ Iff.rfl)

private lemma exists_partition_commutator {G : Type*} [Group G] (hL : IsLeinster G)
    (hnc : ¬ IsMulCommutative G) (hsolv : Group.IsSolvable G) :
    ∃ I E : Finset (Subgroup.normalSublattice G),
      (∀ M, M ∈ E ↔ M ≠ ⊥ ∧ ¬ (_root_.commutator G ≤ (M : Subgroup G))) ∧
      I.card + 1 = (Nat.card (G ⧸ _root_.commutator G)).divisors.card ∧
      I.card + E.card + 2 = normalSubgroupCount G ∧
      (∑ M ∈ I, Nat.card (M : Subgroup G)) + 1 +
        (∑ M ∈ E, Nat.card (M : Subgroup G)) = Nat.card G ∧
      ∑ M ∈ I, Nat.card (M : Subgroup G) = Nat.card (_root_.commutator G) *
        ∑ k ∈ (Nat.card (G ⧸ _root_.commutator G)).divisors.erase
          (Nat.card (G ⧸ _root_.commutator G)), k ∧
      Nat.card (_root_.commutator G) * Nat.card (G ⧸ _root_.commutator G) = Nat.card G ∧
      1 < Nat.card (G ⧸ _root_.commutator G) ∧ 1 < Nat.card (_root_.commutator G) := by
  classical
  have := hL.finite; have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  have hcyc : IsCyclic (G ⧸ _root_.commutator G) :=
    isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  let N := _root_.commutator G; let Q := G ⧸ N; let d := Nat.card Q
  have := finite_normalSublattice Q; let _ := Fintype.ofFinite (Subgroup.normalSublattice Q)
  let I := Finset.univ.filter fun M : Subgroup.normalSublattice G ↦ N ≤ (M : Subgroup G) ∧ M ≠ ⊤
  let E := Finset.univ.filter fun M : Subgroup.normalSublattice G ↦ M ≠ ⊥ ∧ ¬ N ≤ (M : Subgroup G)
  have hN_ne : N ≠ ⊥ := fun h ↦ hnc ((_root_.commutator_eq_bot_iff (G := G)).mp h)
  have h1N : 1 < Nat.card N :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hN_ne)
  have hN_lt : N < ⊤ := @Group.IsSolvable.commutator_lt_top_of_nontrivial G _ hsolv
    (not_subsingleton_iff_nontrivial.mp fun h ↦ hnc ⟨⟨fun a b ↦ by rw [h.elim a b]⟩⟩)
  have hd1 : 1 < d := by
    have := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := N))
    have : N.index ≠ 1 := fun h ↦ hN_lt.ne (Subgroup.index_eq_one.mp h)
    dsimp only [d]; rw [← Subgroup.index_eq_card N]; omega
  have hNd : Nat.card N * d = Nat.card G := by
    dsimp only [d]; rw [← Subgroup.index_eq_card]; exact mul_comm _ N.index ▸ N.card_mul_index
  let eIci := QuotientGroup.normalSublatticeOrderIsoIci N
  let L₀ : Subgroup.normalSublattice G := ⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
  let f (K : Subgroup.normalSublattice Q) : Subgroup.normalSublattice G := (eIci K : Set.Ici L₀)
  have hf_inj : Function.Injective f := fun _ _ h ↦ eIci.injective (Subtype.ext h)
  have h_ins : insert ⊤ I = Finset.univ.image f := by
    ext M; simp only [I, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_image, true_and]
    refine ⟨?_, fun ⟨K, hK⟩ ↦ hK ▸ by
      by_cases ht : f K =
          ⊤ <;> [exact Or.inl ht; exact Or.inr ⟨Set.mem_Ici.mp (eIci K).property, ht⟩]⟩
    rintro (rfl | ⟨hN, _⟩)
    · exact ⟨⊤, by simp [f]⟩
    · exact ⟨eIci.symm ⟨M, Set.mem_Ici.mpr hN⟩, by simp [f]⟩
  have htopI : (⊤ : Subgroup.normalSublattice G) ∉ I := by simp [I]
  have hnt_s : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ :=
    fun h ↦ hN_ne (le_antisymm (le_top.trans_eq (congrArg Subtype.val h).symm) bot_le)
  have hI_card : I.card + 1 = d.divisors.card := by
    rw [← Finset.card_insert_of_notMem htopI, h_ins, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← normalSubgroupCount_def,
      normalSubgroupCount_of_isCyclic hcyc]
  have hf_card : ∀ K : Subgroup.normalSublattice Q,
      Nat.card (f K : Subgroup G) = Nat.card N * Nat.card (K : Subgroup Q) := fun K ↦ by
    have h1 := (f K : Subgroup G).card_mul_index
    rw [show (f K : Subgroup G).index = (K : Subgroup Q).index from
      (show (f K : Subgroup G) = (K : Subgroup Q).comap (QuotientGroup.mk' N) from
        QuotientGroup.coe_normalSublatticeOrderIsoIci_apply N K) ▸
        (K : Subgroup Q).index_comap_of_surjective (QuotientGroup.mk'_surjective N)] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (by nlinarith only [h1, (K : Subgroup Q).card_mul_index, hNd])
  have ht1 : Nat.card ((⊤ : Subgroup.normalSublattice G) : Subgroup G) = Nat.card G :=
    Subgroup.card_top
  have hb1 : Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) = 1 := Subgroup.card_bot
  have hI_sum :
      ∑ M ∈ I, Nat.card (M : Subgroup G) = Nat.card N * ∑ k ∈ d.divisors.erase d, k := by
    have h1 : ∑ M ∈ insert ⊤ I, Nat.card (M : Subgroup G) =
        ∑ M ∈ I, Nat.card (M : Subgroup G) + Nat.card G := by
      rw [Finset.sum_insert htopI, add_comm, ht1]
    have h2 : ∑ M ∈ Finset.univ.image f, Nat.card (M : Subgroup G) =
        Nat.card N * (∑ k ∈ d.divisors.erase d, k + d) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]; simp_rw [hf_card]
      rw [← Finset.mul_sum, ← normalSubgroupOrderSum_eq_sum Q,
        normalSubgroupOrderSum_of_isCyclic hcyc,
        ← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.card_pos.ne'⟩), add_comm]
    rw [h_ins, h2, mul_add, hNd] at h1; omega
  have hdisj_IE : Disjoint I E := Finset.disjoint_left.mpr fun M hMI hME ↦
    (Finset.mem_filter.mp hME).2.2 (Finset.mem_filter.mp hMI).2.1
  have huniv : (Finset.univ : Finset (Subgroup.normalSublattice G)) =
      insert ⊤ (insert ⊥ (I ∪ E)) := by
    ext M; by_cases ht : M = ⊤ <;> by_cases hb : M = ⊥ <;>
      by_cases hle : N ≤ (M : Subgroup G) <;> simp [I, E, ht, hb, hle]
  have hcount : I.card + E.card + 2 = normalSubgroupCount G := by
    rw [normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by simp [I, E, hnt_s.symm]),
      Finset.card_insert_of_notMem (by simp [I, E, hN_ne]),
      Finset.card_union_of_disjoint hdisj_IE]
  have hsum_eq : (∑ M ∈ I, Nat.card (M : Subgroup G)) + 1 +
      (∑ M ∈ E, Nat.card (M : Subgroup G)) = Nat.card G := by
    have hsum : ∑ M ∈ (Finset.univ : Finset (Subgroup.normalSublattice G)),
        Nat.card (M : Subgroup G) = 2 * Nat.card G :=
      (normalSubgroupOrderSum_eq_sum G).symm.trans hL.normalSubgroupOrderSum_eq
    rw [huniv, Finset.sum_insert (by simp [I, E, hnt_s.symm]),
      Finset.sum_insert (by simp [I, E, hN_ne]), Finset.sum_union hdisj_IE] at hsum
    omega
  exact ⟨I, E, fun M ↦ by simp [E, N], hI_card, hcount, hsum_eq, hI_sum, hNd, hd1, h1N⟩

/-! ### 2. Arithmetic, Divisor, and Factorization Classification Helpers -/

private lemma five_le_of_prime_ne_two_ne_three {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2)
    (hx3 : x ≠ 3) : 5 ≤ x := by
  have := hx.two_le; by_contra; exact (by decide : ¬ Nat.Prime 4) ((by omega : x = 4) ▸ hx)

private lemma sixty_le_prime_sq_mul_prime_mul_prime {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    60 ≤ p ^ 2 * q * r := by
  have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
  by_cases hp5 : 5 ≤ p
  · exact (by decide : 60 ≤ 5 ^ 2 * 2 * 2).trans (by gcongr)
  · have : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
    rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
    · by_cases hq3 : q = 3
      · have := five_le_of_prime_ne_two_ne_three hr (by omega) (by omega); nlinarith
      · have := five_le_of_prime_ne_two_ne_three hq (by omega) hq3
        nlinarith [show 3 ≤ r by omega]
    · by_cases hq2' : q = 2
      · have := five_le_of_prime_ne_two_ne_three hr (by omega) (by omega); nlinarith
      · have := five_le_of_prime_ne_two_ne_three hq hq2' (by omega); nlinarith

private lemma not_eight_dvd_prime_sq_mul_prime_mul_prime {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ 8 ∣ p ^ 2 * q * r := by
  intro hdvd
  have hn2 : ∀ {x : ℕ}, x.Prime → x ≠ 2 → ¬ 2 ∣ x :=
    fun hx hx2 h ↦ hx2 ((Nat.dvd_prime hx).mp h |>.resolve_left (by decide)).symm
  rcases eq_or_ne p 2 with rfl | hp2
  · exact (Nat.prime_two.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp
      (by convert hdvd using 1; ring))).elim (hn2 hq hpq.symm) (hn2 hr hpr.symm)
  · have h8 : 8 ∣ q * r := (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow 2 3).symm
      |>.dvd_of_dvd_mul_left (by rwa [← mul_assoc])
    rcases eq_or_ne q 2 with rfl | hq2
    · exact hn2 hr hqr.symm ((by decide : 2 ∣ 4).trans
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h8))
    · have h8r : 8 ∣ r := (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right 3).symm
        |>.dvd_of_dvd_mul_left h8
      exact hn2 hr (fun h ↦ (by decide : ¬ 8 ∣ 2) (h ▸ h8r)) ((by decide : 2 ∣ 8).trans h8r)

private lemma card_divisors_prime {a : ℕ} (ha : a.Prime) : a.divisors.card = 2 := by
  rw [ha.divisors, Finset.card_pair ha.ne_one.symm]

private lemma card_divisors_prime_sq {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp 2, Finset.card_map, Finset.card_range]

private lemma card_divisors_two_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    (a * b).divisors.card = 4 := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes ha hb).mpr hab.ne),
    card_divisors_prime ha, card_divisors_prime hb]

private lemma card_divisors_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ 2 * q).divisors.card = 6 := by
  rw [Nat.Coprime.card_divisors_mul (((Nat.coprime_primes hp hq).mpr hpq).pow_left 2),
    card_divisors_prime_sq hp, card_divisors_prime hq]

private lemma card_divisors_three_primes {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (a * b * c).divisors.card = 8 := by
  rw [Nat.Coprime.card_divisors_mul (((Nat.coprime_primes ha hc).mpr hac).mul_left
    ((Nat.coprime_primes hb hc).mpr hbc)), Nat.Coprime.card_divisors_mul
    ((Nat.coprime_primes ha hb).mpr hab),
    card_divisors_prime ha, card_divisors_prime hb, card_divisors_prime hc]

private lemma card_divisors_prime_sq_mul_prime_mul_prime {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p ^ 2 * q * r).divisors.card = 12 := by
  rw [Nat.Coprime.card_divisors_mul ((((Nat.coprime_primes hp hr).mpr hpr).pow_left 2).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr)), card_divisors_sq_mul_prime hp hq hpq,
    card_divisors_prime hr]

private lemma card_divisors_four_primes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    (p * q * r * s).divisors.card = 16 := by
  have hc : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → u.Coprime v :=
    fun hu hv h ↦ (Nat.coprime_primes hu hv).mpr h.ne
  rw [Nat.Coprime.card_divisors_mul (((hc hp hs (by omega)).mul_left
    (hc hq hs (by omega))).mul_left (hc hr hs hrs)), Nat.Coprime.card_divisors_mul
    ((hc hp hr (by omega)).mul_left (hc hq hr hqr)), card_divisors_two_primes hp hq hpq,
    card_divisors_prime hr, card_divisors_prime hs]

private lemma not_prime_of_mul_two_primes_eq {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) (hc : c.Prime) (heq : c * (a * b) = p ^ 2 * q * r) : False := by
  have h12 := card_divisors_prime_sq_mul_prime_mul_prime hp hq hr hpq hpr hqr; rw [← heq] at h12
  by_cases hca : c = a
  · rw [hca, show a * (a * b) = a ^ 2 * b by ring, card_divisors_sq_mul_prime ha hb hab] at h12
    omega
  · by_cases hcb : c = b
    · rw [hcb, show b * (a * b) = b ^ 2 * a by ring,
        card_divisors_sq_mul_prime hb ha hab.symm] at h12; omega
    · rw [show c * (a * b) = a * b * c by ring,
        card_divisors_three_primes ha hb hc hab (Ne.symm hca) (Ne.symm hcb)] at h12; omega

private lemma dvd_two_primes_cases {a b k : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hk : k ∣ a * b) : k = 1 ∨ k = a ∨ k = b ∨ k = a * b := by
  by_cases ha_dvd : a ∣ k
  · obtain ⟨m, rfl⟩ := ha_dvd
    rcases (Nat.dvd_prime hb).mp ((Nat.mul_dvd_mul_iff_left ha.pos).mp hk) with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime hb).mp
      ((ha.coprime_iff_not_dvd.mpr ha_dvd).symm.dvd_of_dvd_mul_left hk) with rfl | rfl <;> simp

private lemma divisors_prime_erase {a : ℕ} (ha : a.Prime) : a.divisors.erase a = {1} := by
  rw [ha.divisors]; ext x; simp; have := ha.ne_one; omega

private lemma divisors_two_primes_erase {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    (a * b).divisors.erase (a * b) = {1, a, b} := by
  have ha2 := ha.two_le; have hb2 := hb.two_le
  ext x; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hne, hx, _⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, mul_ne_zero ha.ne_zero hb.ne_zero⟩⟩
  · rcases dvd_two_primes_cases ha hb hx with rfl | rfl | rfl | h <;> simp_all
  · rcases h with rfl | rfl | rfl <;> nlinarith only [ha2, hb2]
  · rcases h with rfl | rfl | rfl <;> simp [dvd_mul_right, dvd_mul_left]

private lemma dvd_three_primes_cases {a b c k : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hk : k ∣ a * b * c) :
    k = 1 ∨ k = a ∨ k = b ∨ k = c ∨ k = a * b ∨ k = a * c ∨ k = b * c ∨ k = a * b * c := by
  by_cases ha_dvd : a ∣ k
  · obtain ⟨m, rfl⟩ := ha_dvd
    have hm : m ∣ b * c :=
      (Nat.mul_dvd_mul_iff_left ha.pos).mp (by rw [mul_assoc] at hk; exact hk)
    rcases dvd_two_primes_cases hb hc hm with rfl | rfl | rfl | rfl <;> simp [mul_assoc]
  · have hm : k ∣ b * c := (ha.coprime_iff_not_dvd.mpr ha_dvd).symm.dvd_of_dvd_mul_left
      (by rw [mul_assoc] at hk; exact hk)
    rcases dvd_two_primes_cases hb hc hm with rfl | rfl | rfl | rfl <;> simp

private lemma dvd_prime_sq_mul_prime_mul_prime_cases {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hd1 : 1 < d) (hd_lt : d < p ^ 2 * q * r) (hdvd : d ∣ p ^ 2 * q * r)
    (hcard : d.divisors.card ≤ 6) :
    (∃ c, c.Prime ∧ d * c = p ^ 2 * q * r ∧ d.divisors.card = 6) ∨
      (∃ a b, a.Prime ∧ b.Prime ∧ a < b ∧ d = a * b ∧ d.divisors.card = 4) ∨
      (d = p ^ 2 ∧ d.divisors.card = 3) ∨ (∃ a, a.Prime ∧ d = a ∧ d.divisors.card = 2) := by
  let P := (∃ c, c.Prime ∧ d * c = p ^ 2 * q * r ∧ d.divisors.card = 6) ∨
    (∃ a b, a.Prime ∧ b.Prime ∧ a < b ∧ d = a * b ∧ d.divisors.card = 4) ∨
    (d = p ^ 2 ∧ d.divisors.card = 3) ∨ (∃ a, a.Prime ∧ d = a ∧ d.divisors.card = 2)
  have mk2 : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → d = a * b → P := fun ha hb hab h ↦
    Or.inr (Or.inl ((lt_or_gt_of_ne hab).elim
      (fun hlt ↦ ⟨_, _, ha, hb, hlt, h, h ▸ card_divisors_two_primes ha hb hlt⟩)
      (fun hlt ↦ ⟨_, _, hb, ha, hlt, h.trans (mul_comm _ _),
        (h.trans (mul_comm _ _)) ▸ card_divisors_two_primes hb ha hlt⟩)))
  have mk1 : ∀ {a : ℕ}, a.Prime → d = a → P :=
    fun ha h ↦ Or.inr (Or.inr (Or.inr ⟨_, ha, h, h ▸ card_divisors_prime ha⟩))
  by_cases hp2_dvd : p ^ 2 ∣ d
  · obtain ⟨k, rfl⟩ := hp2_dvd
    have hk : k ∣ q * r :=
      (Nat.mul_dvd_mul_iff_left (sq_pos_of_pos hp.pos)).mp (by rw [mul_assoc] at hdvd; exact hdvd)
    rcases dvd_two_primes_cases hq hr hk with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by ring, by simpa using card_divisors_prime_sq hp⟩))
    · exact Or.inl ⟨r, hr, by ring, card_divisors_sq_mul_prime hp hq hpq⟩
    · exact Or.inl ⟨q, hq, by ring, card_divisors_sq_mul_prime hp hr hpr⟩
    · exfalso; rw [← mul_assoc] at hd_lt; omega
  · have hd_dvd3 : d ∣ p * q * r := by
      by_cases hp_dvd : p ∣ d
      · obtain ⟨k, rfl⟩ := hp_dvd
        have hpk : ¬ p ∣ k := fun h ↦ hp2_dvd (by rw [sq]; exact mul_dvd_mul_left p h)
        rw [mul_assoc]; exact mul_dvd_mul_left p
          ((hp.coprime_iff_not_dvd.mpr hpk).symm.dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hp.pos).mp
              (by rw [show p * (p * (q * r)) = p ^ 2 * q * r by ring]; exact hdvd)))
      · rw [mul_assoc]; exact dvd_mul_of_dvd_right
          (((hp.coprime_iff_not_dvd.mpr hp_dvd).symm.pow_right 2).dvd_of_dvd_mul_left
            (by rw [mul_assoc] at hdvd; exact hdvd)) p
    rcases dvd_three_primes_cases hp hq hr hd_dvd3 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | omega | exact mk1 hp rfl | exact mk1 hq rfl | exact mk1 hr rfl
      | exact mk2 hp hq hpq rfl | exact mk2 hp hr hpr rfl | exact mk2 hq hr hqr rfl
      | (rw [card_divisors_three_primes hp hq hr hpq hpr hqr] at hcard; omega)

private lemma dvd_four_primes_cases {p q r s d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hd1 : 1 < d) (hdvd : d ∣ p * q * r * s) (hcard : d.divisors.card ≤ 6) :
    (∃ a b, a.Prime ∧ b.Prime ∧ a < b ∧ d = a * b ∧ d.divisors.card = 4) ∨
      (∃ a, a.Prime ∧ d = a ∧ d.divisors.card = 2) := by
  let P := (∃ a b, a.Prime ∧ b.Prime ∧ a < b ∧ d = a * b ∧ d.divisors.card = 4) ∨
    (∃ a, a.Prime ∧ d = a ∧ d.divisors.card = 2)
  have mk2 : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → d = a * b → P :=
    fun ha hb hlt h ↦ Or.inl ⟨_, _, ha, hb, hlt, h, h ▸ card_divisors_two_primes ha hb hlt⟩
  have h3 : ∀ {a b c : ℕ}, a.Prime → b.Prime → c.Prime → a < b → b < c → d ≠ a * b * c :=
    fun ha hb hc hab hbc h ↦ by
      have := card_divisors_three_primes ha hb hc hab.ne (by omega) hbc.ne
      rw [← h] at this; omega
  by_cases hs_dvd : s ∣ d
  · obtain ⟨k, rfl⟩ := hs_dvd
    have hk : k ∣ p * q * r := (Nat.mul_dvd_mul_iff_right hs.pos).mp (by rwa [mul_comm k s])
    rcases dvd_three_primes_cases hp hq hr hk with rfl | h | h | h | h | h | h | rfl
    · exact Or.inr ⟨s, hs, mul_one s, (mul_one s).symm ▸ card_divisors_prime hs⟩
    · exact mk2 hp hs (by omega) (by rw [h, mul_comm])
    · exact mk2 hq hs (by omega) (by rw [h, mul_comm])
    · exact mk2 hr hs hrs (by rw [h, mul_comm])
    · exact (h3 hp hq hs hpq (by omega) (by rw [h]; ring)).elim
    · exact (h3 hp hr hs (by omega) hrs (by rw [h]; ring)).elim
    · exact (h3 hq hr hs hqr hrs (by rw [h]; ring)).elim
    · have := card_divisors_four_primes hp hq hr hs hpq hqr hrs
      rw [show s * (p * q * r) = p * q * r * s by ring] at hcard; omega
  · have hd3 : d ∣ p * q * r :=
      (hs.coprime_iff_not_dvd.mpr hs_dvd).symm.dvd_of_dvd_mul_right hdvd
    rcases dvd_three_primes_cases hp hq hr hd3 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | omega | exact Or.inr ⟨_, hp, rfl, card_divisors_prime hp⟩
      | exact Or.inr ⟨_, hq, rfl, card_divisors_prime hq⟩
      | exact Or.inr ⟨_, hr, rfl, card_divisors_prime hr⟩
      | exact mk2 hp hq hpq rfl | exact mk2 hp hr (by omega) rfl | exact mk2 hq hr hqr rfl
      | exact (h3 hp hq hr hpq hqr rfl).elim

private lemma sum_weighted_indices_le_of_squarefree {S : Finset ℕ} {N : ℕ} (hS : S.card ≤ 4)
    (hmem : ∀ n ∈ S, 6 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ n ∣ N) :
    210 * ∑ n ∈ S, (N / n) ≤ 85 * N := by
  let f : ℕ → ℕ := fun n ↦
    14 + (if n = 6 then 21 else 0) + (if n = 10 then 7 else 0) + (if n = 14 then 1 else 0)
  have hw_le : ∀ n ∈ S, 210 * (N / n) ≤ f n * N := fun n hn ↦ by
    obtain ⟨hn6, hnp, hnsq, hdvd⟩ := hmem n hn
    by_cases hn15 : 15 ≤ n
    · have h15 := (Nat.mul_le_mul_right _ hn15).trans (Nat.mul_div_cancel' hdvd).le
      exact (by ring : 210 * (N / n) = 14 * (15 * (N / n))).symm ▸
        ((Nat.mul_le_mul_left 14 h15).trans (Nat.mul_le_mul_right N (by dsimp [f]; omega)))
    · have hlt : n < 15 := by omega
      have hmul := Nat.mul_div_cancel' hdvd
      interval_cases n <;> first
        | exact (hnp (by decide)).elim | exact absurd (hnsq 2 (by decide)) (by decide)
        | exact absurd (hnsq 3 (by decide)) (by decide)
        | (simp only [f]; norm_num; nlinarith only [hmul])
  have hite : ∀ a c : ℕ, (∑ n ∈ S, if n = a then c else 0) ≤ c :=
    fun a c ↦ by rw [Finset.sum_ite_eq']; split_ifs <;> omega
  have hw_sum : ∑ n ∈ S, f n ≤ 85 := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    linarith [hite 6 21, hite 10 7, hite 14 1]
  have hS_le := Finset.sum_le_sum hw_le
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hS_le
  exact hS_le.trans (Nat.mul_le_mul_right N hw_sum)

/-! ### 3. Structural Quotients, Double Index-6 Blow-Up, and $4qr$ Analysis -/

private lemma card_map_subtype {G : Type*} [Group G] (H : Subgroup G)
    (K : Subgroup H) : Nat.card ↥(K.map H.subtype) = Nat.card K :=
  (Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm

private lemma eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G] {H₁ H₂ : Subgroup G}
    (hle : H₁ ≤ H₂) (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  have hm : (H₁.subgroupOf H₂).map H₂.subtype = H₁ := by
    ext x; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
  have hsub : H₁.subgroupOf H₂ = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [← card_map_subtype H₂ (H₁.subgroupOf H₂), hm, hcard])
  exact le_antisymm hle fun x hx ↦
    Subgroup.mem_subgroupOf.mp (hsub ▸ Subgroup.mem_top (⟨x, hx⟩ : H₂))

private lemma comap_map_eq_of_le {G : Type*} [Group G] {K H : Subgroup G} [K.Normal]
    (hKH : K ≤ H) : (H.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = H :=
  Subgroup.comap_map_eq_self (by simpa [QuotientGroup.ker_mk'] using hKH)

private lemma exists_mem_or_mul_of_index_two {H : Type*} [Group H] [Finite H]
    {A : Subgroup H} [A.Normal] (hidx : A.index = 2) {x : H} (hx : x ∉ A) (q : H) :
    q ∈ A ∨ ∃ c ∈ A, q = x * c := by
  classical
  have hx1 : (QuotientGroup.mk x : H ⧸ A) ≠ 1 := fun h ↦ hx ((QuotientGroup.eq_one_iff _).mp h)
  let _ := Fintype.ofFinite (H ⧸ A)
  have hs : ({1, QuotientGroup.mk x} : Finset (H ⧸ A)) = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_pair hx1.symm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, hidx])
  rcases Finset.mem_insert.mp (hs ▸ Finset.mem_univ (QuotientGroup.mk q : H ⧸ A)) with h1 | h2
  · exact Or.inl ((QuotientGroup.eq_one_iff _).mp h1)
  · refine Or.inr ⟨x⁻¹ * q, (QuotientGroup.eq_one_iff _).mp ?_, by simp⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, Finset.mem_singleton.mp h2, inv_mul_cancel]

private lemma twelve_le_index_of_prime_abelianization {G : Type*} [Group G] [Finite G]
    (hsolv : Group.IsSolvable G) {a : ℕ} (ha : a.Prime) (ha3 : 3 ≤ a)
    (hd : Nat.card (G ⧸ _root_.commutator G) = a)
    {N : Subgroup G} [N.Normal] (hN : ¬ _root_.commutator G ≤ N) : 12 ≤ N.index := by
  have h6 := six_le_index_of_not_commutator_le hN
  have hQ_lt : _root_.commutator (G ⧸ N) < ⊤ :=
    @Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ N) _ inferInstance
      (Finite.one_lt_card_iff_nontrivial.mp ((Subgroup.index_eq_card N).symm ▸ by omega))
  have hk1 : Nat.card ((G ⧸ N) ⧸ _root_.commutator (G ⧸ N)) ≠ 1 :=
    fun h ↦ hQ_lt.ne (Subgroup.index_eq_one.mp ((Subgroup.index_eq_card _).trans h))
  have hdvd : Nat.card ((G ⧸ N) ⧸ _root_.commutator (G ⧸ N)) ∣ a := by
    let f := (QuotientGroup.mk' (_root_.commutator (G ⧸ N))).comp (QuotientGroup.mk' N)
    have hle : _root_.commutator G ≤ f.ker := by
      rw [_root_.commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
      change f ⁅x, y⁆ = 1; simp only [f, MonoidHom.comp_apply, map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    let φ := QuotientGroup.lift (_root_.commutator G) f hle
    have hmul := φ.ker.card_mul_index
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ
      fun y ↦ let ⟨g, hg⟩ := ((QuotientGroup.mk'_surjective _).comp
        (QuotientGroup.mk'_surjective N)) y; ⟨QuotientGroup.mk g, hg⟩).toEquiv, hd] at hmul
    exact ⟨Nat.card φ.ker, hmul.symm.trans (mul_comm _ _)⟩
  have hk_eq := (Nat.dvd_prime ha).mp hdvd |>.resolve_left hk1
  obtain ⟨m, hm⟩ : a ∣ N.index := by
    have hmul := (_root_.commutator (G ⧸ N)).card_mul_index
    rw [Subgroup.index_eq_card, hk_eq, ← Subgroup.index_eq_card N] at hmul
    exact ⟨_, hmul.symm.trans (mul_comm _ _)⟩
  have hm0 : 0 < m :=
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm ▸ Subgroup.index_ne_zero_of_finite (H := N)))
  by_cases hm4 : 4 ≤ m
  · rw [hm]; nlinarith only [ha3, hm4]
  · have hm_lt : m < 4 := by omega
    interval_cases m
    · exact absurd (by rw [hm, mul_one]; exact ha : N.index.Prime)
        (not_prime_index_of_not_commutator_le hN)
    · have hc2 : Nat.card (_root_.commutator (G ⧸ N)) = 2 := by
        have hmul := (_root_.commutator (G ⧸ N)).card_mul_index
        rw [Subgroup.index_eq_card, hk_eq, ← Subgroup.index_eq_card N, hm] at hmul
        have := ha.pos; nlinarith
      exact absurd (isMulCommutative_of_card_commutator_eq_two_of_isCyclic hc2
        (@isCyclic_of_prime_card _ _ a ⟨ha⟩ hk_eq))
        (not_isMulCommutative_quotient_of_not_commutator_le hN)
    · by_cases ha3' : a = 3
      · subst ha3'; exact absurd (by rw [hm]; ring)
          (ne_prime_sq_index_of_not_commutator_le hN Nat.prime_three)
      · rw [hm]; omega

private lemma eight_le_normalSubgroupCount_of_two_index_six {G : Type*} [Group G] [Finite G]
    (hG18 : 18 < Nat.card G) (hD_idx : (_root_.commutator G).index = 2)
    {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal] (hne : N₁ ≠ N₂)
    (h1_idx : N₁.index = 6) (h2_idx : N₂.index = 6)
    (h1_not : ¬ _root_.commutator G ≤ N₁) (h2_not : ¬ _root_.commutator G ≤ N₂) :
    8 ≤ normalSubgroupCount G := by
  classical
  let D := _root_.commutator G
  have hle_D : ∀ {N : Subgroup G} [N.Normal], N.index = 6 → ¬ D ≤ N → N ≤ D :=
    fun {N} _ hi hn ↦ by
      have hinf := card_commutator_inf_eq_of_index_eq_six hi hn
      change 3 * Nat.card ↥(D ⊓ N) = Nat.card D at hinf
      have hDm := D.card_mul_index; have hNm := N.card_mul_index
      rw [hD_idx] at hDm; rw [hi] at hNm
      exact (eq_of_le_of_card_eq (inf_le_right : D ⊓ N ≤ N) (by omega)).symm.le.trans inf_le_left
  have hN1_D := hle_D h1_idx h1_not; have hN2_D := hle_D h2_idx h2_not
  have h1m := N₁.card_mul_index; have h2m := N₂.card_mul_index; have hDm := D.card_mul_index
  rw [h1_idx] at h1m; rw [h2_idx] at h2m; rw [hD_idx] at hDm
  have hN12 : Nat.card N₁ = Nat.card N₂ := by omega
  have hsup : N₁ ⊔ N₂ = D := by
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le (le_sup_left : N₁ ≤ N₁ ⊔ N₂)
    have hm3 : m ∣ 3 := (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp
      (by rw [← hm]; convert Subgroup.card_dvd_of_le (sup_le hN1_D hN2_D) using 1; omega)
    rcases (Nat.dvd_prime Nat.prime_three).mp hm3 with rfl | rfl
    · exact absurd (eq_of_le_of_card_eq (le_sup_right.trans (eq_of_le_of_card_eq
        (le_sup_left : N₁ ≤ N₁ ⊔ N₂) (by rw [hm, mul_one])).symm.le) hN12.symm).symm hne
    · exact eq_of_le_of_card_eq (sup_le hN1_D hN2_D) (by rw [hm]; omega)
  let K : Subgroup G := N₁ ⊓ N₂
  have h3K : 3 * Nat.card K = Nat.card N₁ := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N₁))
    (by have h := card_sup_mul_card_inf N₁ N₂
        rw [hsup, ← hN12, show Nat.card D = 3 * Nat.card N₁ by omega] at h
        dsimp only [K]; linarith only [h])
  have hK_idx : K.index = 18 :=
    index_eq_of_card_mul rfl (by linarith only [K.card_mul_index, h1m, h3K])
  let Q := G ⧸ K; have hQ_card : Nat.card Q = 18 := (Subgroup.index_eq_card K).symm.trans hK_idx
  let A : Subgroup Q := D.map (QuotientGroup.mk' K)
  have hA_idx : A.index = 2 := by
    rw [← A.index_comap_of_surjective (QuotientGroup.mk'_surjective K),
      comap_map_eq_of_le (inf_le_left.trans hN1_D), hD_idx]
  have hA_norm : A.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective K)
  have hA_card : Nat.card A = 9 := card_eq_of_index_mul hA_idx (by linarith only [hQ_card])
  have hA_3 : IsPGroup 3 A := IsPGroup.of_card (n := 2) (by rw [hA_card]; norm_num)
  have : IsMulCommutative A :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by simpa using hA_card)
  have hQ_nc : ¬ IsMulCommutative Q :=
    not_isMulCommutative_quotient_of_not_commutator_le fun h ↦ h1_not (h.trans inf_le_left)
  have hZ_bot : Subgroup.center Q = ⊥ := Subgroup.eq_bot_of_card_eq _ (by
    have h := Group.card_eq_prime_mul_card_commutator_mul_card_center Nat.prime_two hQ_nc hA_idx
    rw [hQ_card, (_root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective K)).symm,
      hA_card] at h; omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ_card]; decide)
  have hx_not_A : x ∉ A := fun hx ↦ by
    have : 2 ∣ Nat.card A := by
      rw [← hx_ord, ← Subgroup.orderOf_mk x hx]; exact orderOf_dvd_natCard _
    omega
  have hx2 : x * x = 1 := by rw [← sq, ← hx_ord]; exact pow_orderOf_eq_one x
  have hx_inv_eq : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hcomm_A : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u :=
    fun u hu v hv ↦ congrArg Subtype.val (mul_comm' (⟨u, hu⟩ : A) ⟨v, hv⟩)
  have hx_inv : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹ := fun a ha ↦ by
    have h1 : x * a * x⁻¹ ∈ A := hA_norm.conj_mem a ha x
    let y := x * a * x⁻¹ * a; have hyA : y ∈ A := A.mul_mem h1 ha
    have hxy : x * y = y * x := by
      have hc := hcomm_A (x * a * x⁻¹) h1 a ha; rw [hx_inv_eq] at hc
      calc x * y = x * x * (a * x * a) := by simp only [y, hx_inv_eq, mul_assoc]
        _ = a * (x * a * x) * x := by rw [hx2, one_mul]; simp only [mul_assoc, hx2, mul_one]
        _ = y * x := by simp only [y, hx_inv_eq, hc]
    have hyZ : y ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun q ↦
      (exists_mem_or_mul_of_index_two hA_idx hx_not_A q).elim (fun hqA ↦ hcomm_A q hqA y hyA)
        fun ⟨c, hc, hq⟩ ↦ by
          rw [hq, mul_assoc x c y, hcomm_A c hc y hyA, ← mul_assoc, hxy, mul_assoc]
    exact eq_inv_of_mul_eq_one_left (by rwa [hZ_bot] at hyZ)
  have hH_norm : ∀ H : Subgroup A, (H.map A.subtype).Normal := fun H ↦ ⟨fun _ ⟨h, hh, heq⟩ q ↦
    heq ▸ (exists_mem_or_mul_of_index_two hA_idx hx_not_A q).elim
      (fun hqA ↦ ⟨h, hh, by simp [hcomm_A q hqA h.val h.property, mul_assoc]⟩)
      fun ⟨c, hc, hq⟩ ↦ ⟨h⁻¹, H.inv_mem hh, by
        change (h.val)⁻¹ = q * h.val * q⁻¹
        calc (h.val)⁻¹ = x * h.val * x⁻¹ := (hx_inv h.val h.property).symm
          _ = x * (c * h.val * c⁻¹) * x⁻¹ := by rw [hcomm_A c hc h.val h.property]; simp
          _ = q * h.val * q⁻¹ := by rw [hq, mul_inv_rev]; simp only [mul_assoc]⟩⟩
  have hmap_A : ∀ {N : Subgroup G}, N ≤ D →
      ((N.map (QuotientGroup.mk' K)).subgroupOf A).map A.subtype =
        N.map (QuotientGroup.mk' K) := fun hND ↦ by
    ext q; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨_, ha, haq⟩ ↦ haq ▸ ha, fun hq ↦ ⟨⟨q, Subgroup.map_mono hND hq⟩, hq, rfl⟩⟩
  have hco : ∀ {N : Subgroup G} [N.Normal], K ≤ N → N ≤ D → N.index = 6 →
      IsCoatom ((N.map (QuotientGroup.mk' K)).subgroupOf A) := fun {N} _ hKN hND hi ↦ by
    let Nq := N.map (QuotientGroup.mk' K)
    have hNq_idx : Nq.index = 6 := by
      rw [← Nq.index_comap_of_surjective (QuotientGroup.mk'_surjective K),
        comap_map_eq_of_le hKN, hi]
    have hM_card : Nat.card (Nq.subgroupOf A) = 3 := by
      rw [← card_map_subtype A _, hmap_A hND]
      exact card_eq_of_index_mul hNq_idx (by linarith only [hQ_card])
    exact Subgroup.isCoatom_of_index_prime ((index_eq_of_card_mul hM_card
      (by linarith only [hA_card] : 3 * 3 = Nat.card A)) ▸ Nat.prime_three)
  have hM1_co := hco inf_le_left hN1_D h1_idx; have hM2_co := hco inf_le_right hN2_D h2_idx
  have hM12_ne : (N₁.map (QuotientGroup.mk' K)).subgroupOf A ≠
      (N₂.map (QuotientGroup.mk' K)).subgroupOf A := fun h ↦ hne (by
    have h1 := congrArg (Subgroup.comap (QuotientGroup.mk' K))
      ((hmap_A hN1_D).symm.trans (by rw [h, hmap_A hN2_D]))
    rwa [comap_map_eq_of_le inf_le_left, comap_map_eq_of_le inf_le_right] at h1)
  have _ : Finite (Subgroup A) :=
    Finite.of_injective (fun H : Subgroup A ↦ (H : Set A)) SetLike.coe_injective
  let _ := Fintype.ofFinite {M : Subgroup A | IsCoatom M}
  have hgeom := hA_3.natCard_isCoatom_eq_geom_sum
  have _ := finite_normalSublattice G; let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  let mkG : {M : Subgroup A | IsCoatom M} → Subgroup.normalSublattice G := fun M ↦
    have : (M.val.map A.subtype).Normal := hH_norm M.val
    ⟨(M.val.map A.subtype).comap (QuotientGroup.mk' K),
      Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
  have hmkG_inj : Function.Injective mkG := fun M M' h ↦ Subtype.ext (by
    have h1 := congrArg (fun L : Subgroup.normalSublattice G ↦
      ((L : Subgroup G).map (QuotientGroup.mk' K)).subgroupOf A) h
    dsimp only [mkG] at h1
    simp_rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K)] at h1
    ext a; simpa [Subgroup.mem_subgroupOf] using SetLike.ext_iff.mp h1 a)
  let idx : Subgroup.normalSublattice G → ℕ := fun L ↦ (L : Subgroup G).index
  have hmkG_idx : ∀ M : {M : Subgroup A | IsCoatom M}, idx (mkG M) = 6 := fun M ↦ by
    have hM_card : Nat.card M.val = 3 := card_eq_of_index_mul
      (hA_3.normal_and_index_eq_prime_of_isCoatom M.property).2 (by linarith only [hA_card])
    exact ((M.val.map A.subtype).index_comap_of_surjective (QuotientGroup.mk'_surjective K)).trans
      (index_eq_of_card_mul (by rw [card_map_subtype, hM_card]) (by linarith only [hQ_card]))
  let S := Finset.univ.image mkG
  have hS_card : 4 ≤ S.card := by
    have h2rk : 2 ≤ Group.rank A := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (not_le.mp hlt)) with h0 | h1
      · simp only [h0, Finset.range_zero, Finset.sum_empty] at hgeom
        let _ : Nonempty {M : Subgroup A | IsCoatom M} := ⟨⟨_, hM1_co⟩⟩
        exact absurd hgeom Nat.card_pos.ne'
      · simp only [h1, Finset.range_one, Finset.sum_singleton, pow_zero] at hgeom
        exact hM12_ne (congrArg Subtype.val
          ((Nat.card_eq_one_iff_unique.mp hgeom).1.elim ⟨_, hM1_co⟩ ⟨_, hM2_co⟩))
    rw [Finset.card_image_of_injective _ hmkG_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hgeom]
    exact (by decide : 4 ≤ ∑ i ∈ Finset.range 2, 3 ^ i).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono h2rk))
  let F : Finset (Subgroup.normalSublattice G) :=
    {⊤, ⟨D, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩,
      ⟨K, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩, ⊥}
  have hF_idx : F.image idx = {1, 2, 18, Nat.card G} := by
    have h1 : idx ⊤ = 1 := Subgroup.index_top
    have h4 : idx ⊥ = Nat.card G := Subgroup.index_bot
    simp only [F, Finset.image_insert, Finset.image_singleton]
    rw [h1, h4, show idx ⟨D, _⟩ = 2 from hD_idx, show idx ⟨K, _⟩ = 18 from hK_idx]
  have hF4 : 4 ≤ F.card := (by
    rw [hF_idx, Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] :
      (F.image idx).card = 4) ▸ Finset.card_image_le
  have hFS : Disjoint F S := Finset.disjoint_left.mpr fun L hL hS ↦ by
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hS
    have := Finset.mem_image_of_mem idx hL; rw [hF_idx, hmkG_idx M] at this; simp at this; omega
  rw [normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (by rw [Finset.card_union_of_disjoint hFS]; omega : 8 ≤ (F ∪ S).card).trans
    (Finset.card_le_univ _)

private lemma not_four_dvd_card_of_four_qr {G : Type*} [Group G] [Finite G]
    (hsolv : Group.IsSolvable G) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q)
    (hr2 : 2 < r) (hG : Nat.card G = 4 * q * r) (hD : Nat.card (_root_.commutator G) = q * r)
    {M : Subgroup G} [M.Normal] (hM_not : ¬ _root_.commutator G ≤ M) : ¬ 4 ∣ Nat.card M := by
  intro ⟨k, hk⟩; let D := _root_.commutator G
  have hk_dvd : k ∣ q * r := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp
    (by rw [← hk, ← mul_assoc, ← hG]; exact Subgroup.card_subgroup_dvd_card M)
  rcases dvd_two_primes_cases hq hr hk_dvd with rfl | hkq | hkr | rfl
  · have hM4 : Nat.card M = 4 := by simpa using hk
    have hcop4 : Nat.Coprime 4 (q * r) := Nat.Coprime.mul_right
      (((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left 2)
      (((Nat.coprime_primes Nat.prime_two hr).mpr (by omega)).pow_left 2)
    have hMD_disj : Disjoint M D := disjoint_iff.mpr (Subgroup.eq_bot_of_card_eq _
      (Nat.dvd_one.mp (hcop4.gcd_eq_one ▸ Nat.dvd_gcd
        (hM4 ▸ Subgroup.card_dvd_of_le inf_le_left) (hD ▸ Subgroup.card_dvd_of_le inf_le_right))))
    have hMD_sup : M ⊔ D = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      have h := card_sup_mul_card_inf M D
      rw [hMD_disj.eq_bot, Subgroup.card_bot, mul_one, hM4, hD] at h; rw [h, hG, mul_assoc])
    have hcomm_MD : ∀ m ∈ M, ∀ d ∈ D, Commute m d := fun m hm d hd' ↦
      commutatorElement_eq_one_iff_mul_comm.mp (by
        rw [← Subgroup.mem_bot, ← Subgroup.commutator_eq_bot_of_disjoint hMD_disj]
        exact Subgroup.commutator_mem_commutator hm hd')
    have : IsMulCommutative M :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using hM4)
    have hD_le : D ≤ (_root_.commutator D).map D.subtype := by
      change _root_.commutator G ≤ _; rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨g₁, g₂, rfl⟩
      obtain ⟨m₁, hm1, d₁, hd1, rfl⟩ :=
        Subgroup.mem_sup_of_normal_left.mp (hMD_sup ▸ Subgroup.mem_top g₁)
      obtain ⟨m₂, hm2, d₂, hd2, rfl⟩ :=
        Subgroup.mem_sup_of_normal_left.mp (hMD_sup ▸ Subgroup.mem_top g₂)
      have hm12 : Commute m₁ m₂ := congrArg Subtype.val (mul_comm' (⟨m₁, hm1⟩ : M) ⟨m₂, hm2⟩)
      have h1 : m₁ * d₁ * (m₂ * d₂) = m₁ * m₂ * (d₁ * d₂) := by
        rw [mul_assoc, ← mul_assoc d₁, (hcomm_MD m₂ hm2 d₁ hd1).symm.eq,
          mul_assoc, ← mul_assoc m₁]
      have h2 : (m₁ * d₁)⁻¹ * (m₂ * d₂)⁻¹ = d₁⁻¹ * d₂⁻¹ * (m₁ * m₂)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, hm12.eq, mul_inv_rev, mul_assoc d₁⁻¹,
          ← mul_assoc m₁⁻¹, (hcomm_MD m₁ hm1 d₂ hd2).inv_left.inv_right.eq]; simp only [mul_assoc]
      have h3 : Commute (m₁ * m₂) (d₁ * d₂ * d₁⁻¹ * d₂⁻¹) := hcomm_MD _ (M.mul_mem hm1 hm2) _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      have hce : ⁅m₁ * d₁, m₂ * d₂⁆ = ⁅d₁, d₂⁆ := by
        rw [commutatorElement_def, commutatorElement_def, mul_assoc (m₁ * d₁ * (m₂ * d₂)), h1, h2,
          ← mul_assoc (m₁ * m₂ * _), mul_assoc (m₁ * m₂), ← mul_assoc (d₁ * d₂), h3.eq, mul_assoc,
          mul_inv_cancel, mul_one]
      rw [hce]; exact ⟨⁅⟨d₁, hd1⟩, ⟨d₂, hd2⟩⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    have hD_lt : _root_.commutator D < ⊤ :=
      @Group.IsSolvable.commutator_lt_top_of_nontrivial D _ inferInstance
        (Finite.one_lt_card_iff_nontrivial.mp (by rw [hD]; nlinarith only [hq2, hr2]))
    exact hD_lt.ne (Subgroup.eq_top_of_card_eq _ (le_antisymm
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
      (by rw [← card_map_subtype D (_root_.commutator D)]
          exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hD_le))))
  · exact not_prime_index_of_not_commutator_le hM_not
      ((index_eq_of_card_mul (hkq ▸ hk) hG.symm : M.index = r) ▸ hr)
  · exact not_prime_index_of_not_commutator_le hM_not
      ((index_eq_of_card_mul (hkr ▸ hk) (by rw [hG]; ring) : M.index = q) ▸ hq)
  · exact hM_not ((Subgroup.eq_top_of_card_eq M (by rw [hk, hG]; ring)) ▸ le_top)

private lemma card_mem_of_four_qr {G : Type*} [Group G] [Finite G]
    (hsolv : Group.IsSolvable G) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q)
    (hr2 : 2 < r) (hG : Nat.card G = 4 * q * r) (hD : Nat.card (_root_.commutator G) = q * r)
    {M : Subgroup G} [M.Normal] (hM_ne : M ≠ ⊥) (hM_not : ¬ _root_.commutator G ≤ M) :
    Nat.card M ∈ ({2, q, r, 2 * q, 2 * r} : Finset ℕ) := by
  have hM_not4 := not_four_dvd_card_of_four_qr hsolv hq hr hq2 hr2 hG hD hM_not
  have hM_dvd : Nat.card M ∣ 4 * q * r := hG ▸ Subgroup.card_subgroup_dvd_card M
  have hM_gt1 : 1 < Nat.card M :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hM_ne)
  by_cases h2 : 2 ∣ Nat.card M
  · obtain ⟨k, hk⟩ := h2
    have hk_dvd : k ∣ q * r :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨m, hm⟩ ↦ hM_not4 ⟨m, by omega⟩).symm
        |>.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
          (by rw [← hk]; convert hM_dvd using 1; ring))
    rcases dvd_two_primes_cases hq hr hk_dvd with rfl | rfl | rfl | rfl <;> try (simp [hk]; done)
    have hidx : M.index = 2 := index_eq_of_card_mul hk (by rw [hG]; ring)
    exact (not_prime_index_of_not_commutator_le hM_not (hidx ▸ Nat.prime_two)).elim
  · have hqr_dvd : Nat.card M ∣ q * r :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 2).dvd_of_dvd_mul_left
        (by rwa [mul_assoc] at hM_dvd)
    rcases dvd_two_primes_cases hq hr hqr_dvd with h1 | hq' | hr' | hqr'
    · omega
    · simp [hq']
    · simp [hr']
    · have hidx : M.index = 4 := index_eq_of_card_mul hqr' (by rw [hG]; ring)
      exact absurd (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
        (by rw [← Subgroup.index_eq_card, hidx]; norm_num))
        (not_isMulCommutative_quotient_of_not_commutator_le hM_not)

private lemma card_injOn_of_four_qr {G : Type*} [Group G] [Finite G]
    (hsolv : Group.IsSolvable G) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q)
    (hr2 : 2 < r) (hqr : q < r) (hG : Nat.card G = 4 * q * r)
    (hD : Nat.card (_root_.commutator G) = q * r)
    {E : Finset (Subgroup.normalSublattice G)}
    (hE_iff : ∀ M, M ∈ E ↔ M ≠ ⊥ ∧ ¬ (_root_.commutator G ≤ (M : Subgroup G))) :
    Set.InjOn (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G)) E := by
  have hnot_dvd4p : ∀ {l t : ℕ}, l.Prime → t.Prime → 2 < l → l ≠ t → ¬ l ∣ 4 * t :=
    fun {l t} hl ht _ hlt h ↦ hl.ne_one (Nat.dvd_one.mp ((Nat.Coprime.mul_right
      (((Nat.coprime_primes hl Nat.prime_two).mpr (by omega)).pow_right 2)
      ((Nat.coprime_primes hl ht).mpr hlt)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h))
  have hinf_lt : ∀ {c : ℕ} {M₁ M₂ : Subgroup.normalSublattice G}, M₁ ≠ M₂ →
      Nat.card (M₁ : Subgroup G) = c → Nat.card (M₂ : Subgroup G) = c →
      Nat.card ↥((M₁ : Subgroup G) ⊓ M₂) < c := fun {c} {M₁ M₂} hne hc1 hc2 ↦ by
    have hle : Nat.card ↥((M₁ : Subgroup G) ⊓ M₂) ≤ c :=
      hc1 ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le inf_le_left)
    by_contra hlt; exact hne (Subtype.ext (eq_of_le_of_card_eq ((eq_of_le_of_card_eq
      (inf_le_left : (M₁ : Subgroup G) ⊓ M₂ ≤ M₁) (by omega)) ▸ inf_le_right)
      (hc1.trans hc2.symm)))
  have hprime_sup : ∀ {l : ℕ}, l.Prime → ∀ {M₁ M₂ : Subgroup.normalSublattice G}, M₁ ≠ M₂ →
      Nat.card (M₁ : Subgroup G) = l → Nat.card (M₂ : Subgroup G) = l →
      Nat.card ↥((M₁ : Subgroup G) ⊔ M₂) = l ^ 2 := fun {l} hl {M₁ M₂} hne hc1 hc2 ↦ by
    have _ := Subgroup.mem_normalSublattice_iff.mp M₁.property
    have _ := Subgroup.mem_normalSublattice_iff.mp M₂.property; have hU_lt := hinf_lt hne hc1 hc2
    have hU1 : Nat.card ↥((M₁ : Subgroup G) ⊓ M₂) = 1 := ((Nat.dvd_prime hl).mp
      (hc1 ▸ Subgroup.card_dvd_of_le (inf_le_left : (M₁ : Subgroup G) ⊓ M₂ ≤ M₁))).resolve_right
      (by omega)
    have h := card_sup_mul_card_inf (M₁ : Subgroup G) M₂; rwa [hU1, mul_one, hc1, hc2, ← sq] at h
  have hprime_odd : ∀ {l t : ℕ}, l.Prime → t.Prime → 2 < l → l ≠ t → 4 * q * r = 4 * l * t →
      ∀ M₁ ∈ E, ∀ M₂ ∈ E, Nat.card (M₁ : Subgroup G) = l →
        Nat.card (M₂ : Subgroup G) = l → M₁ = M₂ :=
    fun {l t} hl ht hl2 hlt h4eq M₁ _ M₂ _ hc1 hc2 ↦ by
      by_contra hne; have hsup_card := hprime_sup hl hne hc1 hc2
      have hvd : l ^ 2 ∣ 4 * l * t := h4eq ▸ hG ▸ hsup_card ▸ Subgroup.card_subgroup_dvd_card _
      exact hnot_dvd4p hl ht hl2 hlt ((Nat.mul_dvd_mul_iff_left hl.pos).mp
        (by rw [sq] at hvd; convert hvd using 1; ring))
  have h2prime : ∀ {l t : ℕ}, l.Prime → t.Prime → 2 < l → 2 < t → l ≠ t →
      4 * q * r = 4 * l * t → ∀ M₁ ∈ E, ∀ M₂ ∈ E, Nat.card (M₁ : Subgroup G) = 2 * l →
        Nat.card (M₂ : Subgroup G) = 2 * l → M₁ = M₂ :=
    fun {l t} hl ht hl2 _ hlt h4eq M₁ _ M₂ _ hc1 hc2 ↦ by
      by_contra hne; have _ := Subgroup.mem_normalSublattice_iff.mp M₁.property
      have _ := Subgroup.mem_normalSublattice_iff.mp M₂.property; have hU_lt := hinf_lt hne hc1 hc2
      let U := (M₁ : Subgroup G) ⊓ M₂
      have hmul := card_sup_mul_card_inf (M₁ : Subgroup G) M₂; rw [hc1, hc2] at hmul
      obtain ⟨m, hm⟩ : l ∣ Nat.card U := by
        by_contra hnd
        have hl2_sup : l ^ 2 ∣ Nat.card ↥((M₁ : Subgroup G) ⊔ M₂) :=
          ((hl.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_right
            ⟨4, by rw [hmul]; ring⟩
        exact hnot_dvd4p hl ht hl2 hlt ((Nat.mul_dvd_mul_iff_left hl.pos).mp (by
          rw [sq] at hl2_sup
          convert hl2_sup.trans (h4eq ▸ hG ▸ Subgroup.card_subgroup_dvd_card _) using 1; ring))
      have hm1 : m = 1 := ((Nat.dvd_prime Nat.prime_two).mp ((Nat.mul_dvd_mul_iff_left hl.pos).mp
        (by rw [← hm]; convert (hc1 ▸ Subgroup.card_dvd_of_le
          (inf_le_left : (M₁ : Subgroup G) ⊓ M₂ ≤ M₁)) using 1; ring))).resolve_right
        (fun hm2 ↦ by rw [hm2, mul_two] at hm; change Nat.card U < 2 * l at hU_lt; omega)
      have hsup_card : Nat.card ↥((M₁ : Subgroup G) ⊔ M₂) = 4 * l := by
        rw [show Nat.card U = l by rw [hm, hm1, mul_one]] at hmul
        exact Nat.eq_of_mul_eq_mul_right hl.pos (by nlinarith only [hmul])
      have hD_sup : _root_.commutator G ≤ (M₁ : Subgroup G) ⊔ M₂ := by
        by_contra hnot; exact not_prime_index_of_not_commutator_le hnot
          (index_eq_of_card_mul hsup_card (by rw [hG, h4eq]) ▸ ht)
      have ht4 : t ∣ 4 := (Nat.mul_dvd_mul_iff_left hl.pos).mp (by
        have h := Subgroup.card_dvd_of_le hD_sup
        rw [hD, hsup_card, show q * r = l * t from
          Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by linarith only [h4eq]),
          mul_comm 4 l] at h; exact h)
      have := Nat.le_of_dvd (by decide) ht4
      rcases (by omega : t = 3 ∨ t = 4) with rfl | rfl <;>
        [exact absurd ht4 (by decide); exact (by decide : ¬ Nat.Prime 4) ht]
  intro M₁ hM1 M₂ hM2 hcard
  have hM1_ne : (M₁ : Subgroup G) ≠ ⊥ := fun h ↦ ((hE_iff M₁).mp hM1).1 (Subtype.ext h)
  have _ := Subgroup.mem_normalSublattice_iff.mp M₁.property
  have _ := Subgroup.mem_normalSublattice_iff.mp M₂.property
  rcases by simpa [Finset.mem_insert, Finset.mem_singleton] using
      card_mem_of_four_qr hsolv hq hr hq2 hr2 hG hD hM1_ne ((hE_iff M₁).mp hM1).2
    with h2 | hq1 | hr1 | h2q | h2r
  · by_contra hne; have hsup4 := hprime_sup Nat.prime_two hne h2 (hcard.symm.trans h2)
    have hnot : ¬ _root_.commutator G ≤ (M₁ : Subgroup G) ⊔ M₂ := fun h ↦ by
      have := Nat.le_of_dvd (by decide) (hD ▸ hsup4 ▸ Subgroup.card_dvd_of_le h)
      nlinarith only [this, hq2, hr2]
    exact not_four_dvd_card_of_four_qr hsolv hq hr hq2 hr2 hG hD hnot (by rw [hsup4]; decide)
  · exact hprime_odd hq hr hq2 hqr.ne rfl M₁ hM1 M₂ hM2 hq1 (hcard.symm.trans hq1)
  · exact hprime_odd hr hq hr2 hqr.ne.symm (by ring) M₁ hM1 M₂ hM2 hr1 (hcard.symm.trans hr1)
  · exact h2prime hq hr hq2 hr2 hqr.ne rfl M₁ hM1 M₂ hM2 h2q (hcard.symm.trans h2q)
  · exact h2prime hr hq hr2 hq2 hqr.ne.symm (by ring) M₁ hM1 M₂ hM2 h2r (hcard.symm.trans h2r)

private lemma two_mem_of_six_mem_four_qr {G : Type*} [Group G] [Finite G]
    (hL : IsLeinster G) {r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hG : Nat.card G = 4 * 3 * r) (hD : Nat.card (_root_.commutator G) = 3 * r)
    (hd : Nat.card (G ⧸ _root_.commutator G) = 4) {E : Finset (Subgroup.normalSublattice G)}
    (hE_iff : ∀ M, M ∈ E ↔ M ≠ ⊥ ∧ ¬ (_root_.commutator G ≤ (M : Subgroup G)))
    {M : Subgroup.normalSublattice G} (_hME : M ∈ E) (hM6 : Nat.card (M : Subgroup G) = 6) :
    ∃ K ∈ E, Nat.card (K : Subgroup G) = 2 := by
  let D := _root_.commutator G; have hM_norm := Subgroup.mem_normalSublattice_iff.mp M.property
  let Q3 : Subgroup G := (M : Subgroup G) ⊓ D
  obtain ⟨m, hm⟩ := hD ▸ Subgroup.card_dvd_of_le (le_sup_right : D ≤ (M : Subgroup G) ⊔ D)
  have hmul := card_sup_mul_card_inf (M : Subgroup G) D; rw [hM6, hD, hm] at hmul
  have hm4 : m ∣ 4 := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3 * r)).mp
    (by rw [← hm]; convert (hG ▸ Subgroup.card_subgroup_dvd_card _) using 1; ring)
  have hm6 : m ∣ 6 := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3 * r)).mp
    ⟨Nat.card Q3, by rw [show 3 * r * 6 = 6 * (3 * r) by ring, ← hmul, mul_assoc]⟩
  have hm2 : m = 2 := ((Nat.dvd_prime Nat.prime_two).mp
    ((by decide : Nat.gcd 4 6 = 2) ▸ Nat.dvd_gcd hm4 hm6)).resolve_left fun hm1 ↦ by
    have hsup : (M : Subgroup G) ⊔ D = D := (eq_of_le_of_card_eq
      (le_sup_right : D ≤ (M : Subgroup G) ⊔ D) (by rw [hD, hm, hm1, mul_one])).symm
    have hr2_dvd : 2 ∣ r := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      (by rw [show 3 * 2 = 6 by decide, ← hM6, ← hD]
          exact Subgroup.card_dvd_of_le (le_sup_left.trans hsup.le))
    have := (Nat.dvd_prime hr).mp hr2_dvd; omega
  have hQ3 : Nat.card Q3 = 3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * r * 2)
    (by have h := hmul; rw [hm2] at h; change 3 * r * 2 * Nat.card Q3 = 6 * (3 * r) at h
        linarith only [h])
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hAut : Nat.card (MulAut Q3) = 2 := by
    rw [(isCyclic_of_prime_card hQ3).card_mulAut, hQ3]; decide
  have : IsMulCommutative (MulAut Q3) :=
    (@isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ hAut).isMulCommutative
  let φ : G →* MulAut Q3 := MulAut.conjNormal
  have hDk : D ≤ φ.ker := by
    dsimp only [D]; rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩; change φ ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]; exact mul_comm' _ _
  let ψ : (G ⧸ D) →* MulAut Q3 := QuotientGroup.lift D φ hDk
  have hcyc : IsCyclic (G ⧸ D) :=
    isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := G ⧸ D)
  have hord_z : orderOf z = 4 := by
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' (Subgroup.zpowers z)).mpr hz,
      Subgroup.card_top, hd]
  let f : (M : Subgroup G) →* (G ⧸ D) := (QuotientGroup.mk' D).comp (M : Subgroup G).subtype
  let A := Q3.subgroupOf (M : Subgroup G)
  have hA_card : Nat.card A = 3 := by
    have hm : A.map (M : Subgroup G).subtype = Q3 := by ext x; simp [A, Q3, and_comm]
    rw [← card_map_subtype (M : Subgroup G) A, hm, hQ3]
  have hf_ker : f.ker = A := by
    ext ⟨x, hx⟩; simp [f, A, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Q3]; rfl
  have hf_rng : Nat.card f.range = 2 := by
    have h := f.ker.card_mul_index; rw [Subgroup.index_ker, hf_ker, hA_card, hM6] at h; omega
  have hm_conj : ∀ m ∈ (M : Subgroup G), ∀ y ∈ Q3, m * y * m⁻¹ = y := fun m hm' y hy ↦ by
    have hfm2 : (f ⟨m, hm'⟩) ^ 2 = 1 := congrArg Subtype.val
      (hf_rng ▸ pow_card_eq_one' (x := (⟨f ⟨m, hm'⟩, ⟨⟨m, hm'⟩, rfl⟩⟩ : f.range)))
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hz (f ⟨m, hm'⟩))
    obtain ⟨j, hj⟩ := show (2 : ℤ) ∣ k by
      have := hord_z ▸ orderOf_dvd_iff_zpow_eq_one.mpr
        (by rw [zpow_mul, zpow_two, ← sq, hk, hfm2] : z ^ (k * (2 : ℤ)) = 1); omega
    have hφm : φ m = 1 := by
      rw [show φ m = ψ (f ⟨m, hm'⟩) from rfl, ← hk, hj, mul_comm (2 : ℤ) j, zpow_mul,
        zpow_two, ← sq, map_pow, ← hAut]; exact pow_card_eq_one'
    simpa [φ, MulAut.conjNormal_apply] using congrArg (fun α : MulAut Q3 ↦ (α ⟨y, hy⟩ : G)) hφm
  have _ : A.Normal := Subgroup.Normal.comap inferInstance _
  have hAZ : A ≤ Subgroup.center (M : Subgroup G) := fun ⟨c, hc⟩ hcm ↦
    Subgroup.mem_center_iff.mpr fun ⟨m, hm⟩ ↦
      Subtype.ext (mul_inv_eq_iff_eq_mul.mp (hm_conj m hm c hcm))
  have : IsMulCommutative (M : Subgroup G) := isMulCommutative_of_le_center_of_isCyclic hAZ
    (@isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ ((Subgroup.index_eq_card A).trans
      (index_eq_of_card_mul hA_card (by linarith [hM6]))))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk_ord⟩ :=
    exists_prime_orderOf_dvd_card' (G := (M : Subgroup G)) 2 (by rw [hM6]; decide)
  let K : Subgroup G := Subgroup.zpowers k.val
  have hk_ord1 : orderOf k.val = 2 := (Subgroup.orderOf_mk k.val k.property).symm ▸ hk_ord
  have hK_card : Nat.card K = 2 := by rw [Nat.card_zpowers, hk_ord1]
  have hK_norm : K.Normal := ⟨fun _ hn g ↦ by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    let k' : (M : Subgroup G) := ⟨g * k.val * g⁻¹, hM_norm.conj_mem k.val k.property g⟩
    have _ : (Subgroup.zpowers k).Normal := Subgroup.normal_of_isMulCommutative _
    have heq := Subgroup.eq_of_normal_of_card_eq_of_squarefree (G := (M : Subgroup G))
      (M := Subgroup.zpowers k') (N := Subgroup.zpowers k) (hM6 ▸ squarefree_six)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hk_ord, Subgroup.orderOf_mk]
          exact (MulEquiv.orderOf_eq (MulAut.conj g) k.val).trans hk_ord1)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers k')
    rw [← conj_zpow]
    exact K.zpow_mem (Subgroup.mem_zpowers_iff.mpr ⟨j, by simpa using congrArg Subtype.val hj⟩) i⟩
  refine ⟨⟨K, Subgroup.mem_normalSublattice_iff.mpr hK_norm⟩, (hE_iff _).mpr ⟨fun h ↦ ?_,
    fun h ↦ by
      have := Nat.le_of_dvd (by decide) (hD ▸ hK_card ▸ Subgroup.card_dvd_of_le h); omega⟩,
    hK_card⟩
  have := congrArg (fun L : Subgroup.normalSublattice G ↦ Nat.card (L : Subgroup G)) h
  change Nat.card K = Nat.card (⊥ : Subgroup G) at this; rw [hK_card, Subgroup.card_bot] at this
  omega

private lemma four_qr_contradiction {G : Type*} [Group G] [Finite G]
    (hsolv : Group.IsSolvable G) (hL : IsLeinster G)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : 2 < q) (hr2 : 2 < r) (hqr : q < r)
    (hG : Nat.card G = 4 * q * r) (hD : Nat.card (_root_.commutator G) = q * r)
    (hd : Nat.card (G ⧸ _root_.commutator G) = 4) {E : Finset (Subgroup.normalSublattice G)}
    (hE_iff : ∀ M, M ∈ E ↔ M ≠ ⊥ ∧ ¬ (_root_.commutator G ≤ (M : Subgroup G)))
    (hE_le : E.card ≤ 3) (hE_sum : ∑ M ∈ E, Nat.card (M : Subgroup G) = q * r - 1) : False := by
  classical
  have hE_inj := card_injOn_of_four_qr hsolv hq hr hq2 hr2 hqr hG hD hE_iff
  let S := E.image (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G))
  have hS_card : S.card ≤ 3 := (Finset.card_image_of_injOn hE_inj).symm ▸ hE_le
  have hS_sum1 : ∑ n ∈ S, n + 1 = q * r := by
    have : ∑ n ∈ S, n = q * r - 1 :=
      (Finset.sum_image fun _ hx _ hy h ↦ hE_inj hx hy h).trans hE_sum
    have := Nat.mul_pos hq.pos hr.pos; omega
  have hS_sub : ∀ n ∈ S, n = 2 ∨ n = q ∨ n = r ∨ n = 2 * q ∨ n = 2 * r := fun n hn ↦ by
    obtain ⟨M, hME, rfl⟩ := Finset.mem_image.mp hn
    have _ := Subgroup.mem_normalSublattice_iff.mp M.property
    simpa [Finset.mem_insert, Finset.mem_singleton] using card_mem_of_four_qr hsolv hq hr hq2 hr2
      hG hD (fun h ↦ ((hE_iff M).mp hME).1 (Subtype.ext h)) ((hE_iff M).mp hME).2
  by_cases hq5 : 5 ≤ q
  · have hr7 : 7 ≤ r := by have : r ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hr); omega
    let g : ℕ → ℕ := fun n ↦ r + (if n = 2 * r then r else 0) + (if n = 2 * q then q else 0)
    have hg : ∀ n ∈ S, n ≤ g n := fun n hn ↦ by
      dsimp only [g]; rcases hS_sub n hn with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega
    have hite : ∀ a c : ℕ, (∑ n ∈ S, if n = a then c else 0) ≤ c :=
      fun a c ↦ by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    have hS_le : ∑ n ∈ S, n ≤ 4 * r + q := by
      have h1 := Finset.sum_le_sum hg
      simp only [g, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      linarith [Nat.mul_le_mul_right r hS_card, hite (2 * r) r, hite (2 * q) q]
    by_cases hq6 : 6 ≤ q <;> nlinarith only [hS_sum1, hS_le, hq5, hqr, hr7, hq6]
  · have hq3 : q = 3 := by have : q ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hq); omega
    subst hq3; have hr5 := five_le_of_prime_ne_two_ne_three hr (by omega) (by omega)
    by_cases h6S : 6 ∈ S
    · obtain ⟨M, hME, hM6⟩ := Finset.mem_image.mp h6S
      obtain ⟨K, hKE, hK2⟩ := two_mem_of_six_mem_four_qr hL hr hr2 hG hD hd hE_iff hME hM6
      have h2S : 2 ∈ S := Finset.mem_image.mpr ⟨K, hKE, hK2⟩
      have h6Se : 6 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h6S⟩
      let R := (S.erase 2).erase 6
      have hR9 : ∑ n ∈ R, n + 9 = 3 * r := by
        have := Finset.add_sum_erase S (fun n ↦ n) h2S
        have := Finset.add_sum_erase (S.erase 2) (fun n ↦ n) h6Se; dsimp [R]; omega
      have hRc : R.card ≤ 1 := by
        have := Finset.card_erase_add_one h2S; have := Finset.card_erase_add_one h6Se
        dsimp [R]; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hRc (Finset.card_pos.mpr
        (Finset.nonempty_of_ne_empty fun h ↦ by rw [h, Finset.sum_empty] at hR9; omega)))
      have hyR : y ∈ R := hy ▸ Finset.mem_singleton_self y
      have : y + 9 = 3 * r := by rwa [hy, Finset.sum_singleton] at hR9
      rcases hS_sub y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)) with
        rfl | rfl | rfl | h6y | rfl <;> first
        | exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hyR)).1 rfl
        | exact (by decide : ¬ Nat.Prime 4) ((by omega : r = 4) ▸ hr)
        | omega | exact (Finset.mem_erase.mp hyR).1 (by omega)
        | exact (by decide : ¬ Nat.Prime 9) ((by omega : r = 9) ▸ hr)
    · by_cases h2rS : 2 * r ∈ S
      · have hsS := Finset.add_sum_erase S (fun n ↦ n) h2rS; let R := S.erase (2 * r)
        have hR1 : ∑ n ∈ R, n + 1 = r := by dsimp [R] at *; omega
        have hrR : r ∉ R := fun hrR ↦ by have := Finset.add_sum_erase R (fun n ↦ n) hrR; omega
        have hR_sub : R ⊆ {2, 3} := fun n hn ↦ by
          rcases hS_sub n (Finset.mem_of_mem_erase hn) with rfl | rfl | rfl | h6 | h2r <;>
            simp_all [R]
        have hR_le : ∑ n ∈ R, n ≤ 5 := (Finset.sum_le_sum_of_subset hR_sub).trans (by simp)
        have : r = 5 := by have : r ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hr); omega
        exact (by decide : ∀ T ∈ ({2, 3} : Finset ℕ).powerset, ∑ n ∈ T, n ≠ 4)
          R (Finset.mem_powerset.mpr hR_sub) (by omega)
      · have hS_sub' : S ⊆ {2, 3, r} := fun n hn ↦ by
          rcases hS_sub n hn with rfl | rfl | rfl | h6 | h2r <;> simp_all
        have hS_le : ∑ n ∈ S, n ≤ 2 + 3 + r := (Finset.sum_le_sum_of_subset hS_sub').trans
          (by rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; omega)
        omega

private lemma false_of_card_eq_sixty_commutator_six_normal_five {G : Type*} [Group G] [Finite G]
    (hG60 : Nat.card G = 60) (hD6 : Nat.card (_root_.commutator G) = 6)
    {N : Subgroup G} [N.Normal] (hN5 : Nat.card N = 5) : False := by
  let D := _root_.commutator G; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hD6]; decide)
  let P : Subgroup D := Subgroup.zpowers x
  have hP_card : Nat.card P = 3 := by rw [Nat.card_zpowers, hx]
  have _ : P.Normal := Subgroup.normal_of_index_eq_two
    (index_eq_of_card_mul hP_card (by linarith [hD6] : 3 * 2 = Nat.card D))
  let S : Subgroup G := P.map D.subtype
  have hS_card : Nat.card S = 3 := by rw [card_map_subtype, hP_card]
  have _ : S.Normal := ⟨fun _ hs g ↦ by
    rcases hs with ⟨y, hy, rfl⟩; let φ := MulAut.conjNormal (H := D) g
    have heq : P.map φ.toMonoidHom = P := Subgroup.eq_of_normal_of_card_eq_of_squarefree
      (hD6 ▸ squarefree_six) (Nat.card_congr (φ.subgroupMap P).toEquiv).symm
    exact ⟨φ y, heq ▸ Subgroup.mem_map_of_mem φ.toMonoidHom hy, MulAut.conjNormal_apply g y⟩⟩
  have hNS_inf : N ⊓ S = ⊥ := Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp (Nat.dvd_gcd
    (hN5 ▸ Subgroup.card_dvd_of_le inf_le_left) (hS_card ▸ Subgroup.card_dvd_of_le inf_le_right)))
  have hNS_card : Nat.card ↥(N ⊔ S) = 15 := by
    have h := card_sup_mul_card_inf N S
    rwa [hNS_inf, Subgroup.card_bot, mul_one, hN5, hS_card] at h
  have hD_le : D ≤ N ⊔ S := by
    by_contra hnot; exact not_isMulCommutative_quotient_of_not_commutator_le hnot
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by
        rw [← Subgroup.index_eq_card, index_eq_of_card_mul hNS_card (k := 4) (by rw [hG60])]
        norm_num))
  exact absurd (hD6 ▸ hNS_card ▸ Subgroup.card_dvd_of_le hD_le) (by decide)

private lemma abelianization_two_primes_five {G : Type*} [Group G] [Finite G]
    (hG30 : 30 < Nat.card G) (hnot8 : ¬ 8 ∣ Nat.card G)
    {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    {I E : Finset (Subgroup.normalSublattice G)}
    (hE_iff : ∀ M, M ∈ E ↔ M ≠ ⊥ ∧ ¬ (_root_.commutator G ≤ (M : Subgroup G)))
    (hE_le : E.card ≤ 2) (hsum_eq : (∑ M ∈ I, Nat.card (M : Subgroup G)) + 1 +
      (∑ M ∈ E, Nat.card (M : Subgroup G)) = Nat.card G)
    (hI_sum : ∑ M ∈ I, Nat.card (M : Subgroup G) =
      Nat.card (_root_.commutator G) * ∑ k ∈ (a * b).divisors.erase (a * b), k)
    (hNd : Nat.card (_root_.commutator G) * (a * b) = Nat.card G)
    (hD4 : a = 2 → 4 ≤ Nat.card (_root_.commutator G)) :
    a = 2 ∧ b = 5 ∧ ∑ M ∈ I, Nat.card (M : Subgroup G) = Nat.card (_root_.commutator G) * 8 ∧
      Nat.card (_root_.commutator G) * 10 = Nat.card G ∧
      ∀ M ∈ E, 10 ≤ (M : Subgroup G).index := by
  classical
  have hI_ab : ∑ M ∈ I, Nat.card (M : Subgroup G) =
      Nat.card (_root_.commutator G) * (1 + a + b) := by
    rw [hI_sum, divisors_two_primes_erase ha hb hab,
      Finset.sum_insert (by simp [ha.ne_one.symm, hb.ne_one.symm]), Finset.sum_pair hab.ne]; ring
  obtain ⟨rfl, hb5⟩ : a = 2 ∧ 5 ≤ b := by
    by_cases ha2 : a = 2
    · refine ⟨ha2, ?_⟩; by_contra hlt5
      have hb3 : b = 3 := by
        have := hb.two_le; by_contra; exact (by decide : ¬ Nat.Prime 4) ((by omega : b = 4) ▸ hb)
      rw [ha2, hb3] at hI_ab hNd; omega
    · exfalso; have ha3 : 3 ≤ a := by have := ha.two_le; omega
      have hb5 := five_le_of_prime_ne_two_ne_three hb (by omega) (by omega)
      have hI_bd : 30 * ∑ M ∈ I, Nat.card (M : Subgroup G) ≤ 18 * Nat.card G := by
        have h15 : 15 * (1 + a + b) ≤ 9 * (a * b) := by nlinarith only [ha3, hb5]
        rw [hI_ab, ← hNd]; nlinarith only [h15]
      have hE6 := mul_sum_card_le_of_le_index hE_le fun M hME ↦
        have := Subgroup.mem_normalSublattice_iff.mp M.property
        six_le_index_of_not_commutator_le ((hE_iff M).mp hME).2
      omega
  have hD4' := hD4 rfl
  have h10 : ∀ M ∈ E, 10 ≤ (M : Subgroup G).index := fun M hME ↦ by
    have := Subgroup.mem_normalSublattice_iff.mp M.property
    refine ten_le_index_of_not_eight_dvd hnot8 ((hE_iff M).mp hME).2 fun hM6 ↦ ?_
    let D := _root_.commutator G; change 4 ≤ Nat.card D at hD4'
    have hinf := card_commutator_inf_eq_of_index_eq_six hM6 ((hE_iff M).mp hME).2
    let N : Subgroup G := D ⊓ (M : Subgroup G); change 3 * Nat.card N = Nat.card D at hinf
    let LN : Subgroup.normalSublattice G :=
      ⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
    have hNpos : 0 < Nat.card N := Nat.card_pos
    have hLNE : LN ∈ E := (hE_iff LN).mpr
      ⟨fun h ↦ by
         have hc : Nat.card N = 1 := by
           rw [show N = ⊥ from congrArg Subtype.val h, Subgroup.card_bot]
         omega,
       fun h ↦ by
         have hle : Nat.card D ≤ Nat.card N :=
           Nat.le_of_dvd hNpos (Subgroup.card_dvd_of_le (show D ≤ N from h))
         omega⟩
    have hMm := (M : Subgroup G).card_mul_index; rw [hM6] at hMm
    have hne : LN ≠ M := fun h ↦ by
      have h' : N = (M : Subgroup G) := congrArg Subtype.val h
      rw [← h'] at hMm; nlinarith only [hNpos, hNd, hinf, hMm, hb5]
    have hE_eq : E = {LN, M} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hLNE, Finset.singleton_subset_iff.mpr hME⟩)
      (by rw [Finset.card_pair hne]; exact hE_le)).symm
    have h6 : 6 * (∑ M ∈ I, Nat.card (M : Subgroup G) + 1 +
        ∑ K ∈ E, Nat.card (K : Subgroup G)) = 6 * Nat.card G := by rw [hsum_eq]
    rw [hI_ab, hE_eq, Finset.sum_pair hne, mul_add, mul_add] at h6
    have hrel : 20 * Nat.card D + 6 = 4 * (Nat.card D * b) := by
      linarith only [h6, hNd, hinf, hMm]
    have : Nat.card D * 6 ≤ Nat.card D * b := Nat.mul_le_mul_left _ (by
      have : b ≠ 5 := fun h5 ↦ by rw [h5] at hrel; omega
      omega)
    omega
  have hb5' : b = 5 := by
    by_contra hne; have hb6 : b ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hb)
    nlinarith only [hsum_eq, hI_ab, hNd, mul_sum_card_le_of_le_index hE_le h10,
      (by omega : 7 ≤ b), hD4']
  subst hb5'; exact ⟨rfl, rfl, by simpa using hI_ab, by simpa using hNd, h10⟩

/-! ### 4. Lower Bound on $\tau(G)$ for Leinster Groups of Order $p^2 q r$ -/

/-- If $G$ is a Leinster group of order $p^2 q r$ with $p, q, r$ pairwise distinct primes, then
$G$ has more than $7$ normal subgroups. -/
theorem seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_prime_sq_mul_prime_mul_prime
    {G : Type*} [Group G] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcard : Nat.card G = p ^ 2 * q * r) (hL : IsLeinster G) :
    7 < normalSubgroupCount G := by
  classical
  have := hL.finite
  have hG60 : 60 ≤ Nat.card G :=
    hcard ▸ sixty_le_prime_sq_mul_prime_mul_prime hp hq hr hpq hpr hqr
  have hnot8 : ¬ 8 ∣ Nat.card G :=
    hcard ▸ not_eight_dvd_prime_sq_mul_prime_mul_prime hp hq hr hpq hpr hqr
  by_cases hcomm : IsMulCommutative G
  · rw [normalSubgroupCount_of_isCyclic
      (isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).1, hcard,
      card_divisors_prime_sq_mul_prime_mul_prime hp hq hr hpq hpr hqr]; omega
  · have hsolv := isSolvable_of_not_isSimpleGroup_of_card_eq_prime_sq_mul_prime_mul_prime
      hL.not_isSimpleGroup hp hq hr hcard
    obtain ⟨I, E, hE_iff, hI_card, hcount, hsum_eq, hI_sum, hNd, hd1, h1D⟩ :=
      exists_partition_commutator hL hcomm hsolv
    by_contra h7; push Not at h7
    have hd_lt : Nat.card (G ⧸ _root_.commutator G) < p ^ 2 * q * r := by
      nlinarith only [hNd, hcard, h1D, hd1]
    have hd_dvd : Nat.card (G ⧸ _root_.commutator G) ∣ p ^ 2 * q * r :=
      ⟨Nat.card (_root_.commutator G), (hNd.trans hcard).symm.trans (mul_comm _ _)⟩
    rcases dvd_prime_sq_mul_prime_mul_prime_cases hp hq hr hpq hpr hqr hd1 hd_lt hd_dvd
        (by omega : (Nat.card (G ⧸ _root_.commutator G)).divisors.card ≤ 6) with
      ⟨c, hc, hdc, _⟩ | ⟨a, b, ha, hb, hab, hd_eq, _⟩ | ⟨hd_eq, _⟩ | ⟨a, ha, hd_eq, _⟩
    · have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      have hDc : Nat.card (_root_.commutator G) = c := Nat.eq_of_mul_eq_mul_right
        (by omega : 0 < Nat.card (G ⧸ _root_.commutator G))
        (by rw [hNd, hcard, ← hdc, mul_comm c])
      have hIc : c ∣ ∑ M ∈ I, Nat.card (M : Subgroup G) := ⟨_, by rw [hI_sum, hDc]⟩
      have hG_eq : ∑ M ∈ I, Nat.card (M : Subgroup G) + 1 = Nat.card G := by
        simpa [hE0] using hsum_eq
      exact hc.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hIc).mp
        (by rw [hG_eq, ← hNd, ← hDc]; exact dvd_mul_right _ _)))
    · have hD6 : a = 2 → 6 ≤ Nat.card (_root_.commutator G) := fun ha2 ↦ by
        by_contra hlt; have : Nat.card (_root_.commutator G) < 6 := by omega
        rw [hd_eq, ha2] at hNd
        have hbad : ∀ {l : ℕ}, l.Prime → Nat.card (_root_.commutator G) = l → False :=
          fun {l} hl hlD ↦ not_prime_of_mul_two_primes_eq hp hq hr hpq hpr hqr Nat.prime_two hb
            (by omega) hl (by rw [← hlD, hNd, hcard])
        interval_cases hDc : Nat.card (_root_.commutator G) <;>
          [exact hbad Nat.prime_two rfl; exact hbad Nat.prime_three rfl;
           exact hnot8 ⟨b, by rw [← hNd]; ring⟩; exact hbad (by decide : Nat.Prime 5) rfl]
      obtain ⟨rfl, rfl, hI_val, hNd', h10⟩ := abelianization_two_primes_five (by omega) hnot8
        ha hb hab hE_iff (by omega) hsum_eq (hd_eq ▸ hI_sum) (hd_eq ▸ hNd)
        (fun h ↦ by have := hD6 h; omega)
      have hD6' : 6 ≤ Nat.card (_root_.commutator G) := hD6 rfl
      by_cases hE1 : E.card ≤ 1
      · nlinarith only [hsum_eq, hI_val, hNd', mul_sum_card_le_of_le_index hE1 h10, hG60]
      · obtain ⟨M₁, M₂, hne, hEeq⟩ := Finset.card_eq_two.mp (by omega : E.card = 2)
        have hle_D : ∀ M ∈ E, Nat.card (M : Subgroup G) ≤ Nat.card (_root_.commutator G) :=
          fun M hM ↦ by
            have hm := (M : Subgroup G).card_mul_index
            have := h10 M hM; nlinarith only [hm, this, hNd']
        have := hle_D M₁ (hEeq ▸ Finset.mem_insert_self M₁ {M₂})
        have := hle_D M₂ (hEeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self M₂))
        have hE_sum' : Nat.card (M₁ : Subgroup G) + Nat.card (M₂ : Subgroup G) + 1 =
            2 * Nat.card (_root_.commutator G) := by
          rw [hEeq, Finset.sum_pair hne, hI_val, ← hNd'] at hsum_eq; omega
        obtain ⟨N, _, hN_card⟩ :
            ∃ N ∈ E, Nat.card (N : Subgroup G) = Nat.card (_root_.commutator G) - 1 :=
          if hM1D : Nat.card (M₁ : Subgroup G) = Nat.card (_root_.commutator G) then
            ⟨M₂, hEeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self M₂), by omega⟩
          else ⟨M₁, hEeq ▸ Finset.mem_insert_self M₁ {M₂}, by omega⟩
        let k := Nat.card (_root_.commutator G) - 1
        have hDk : Nat.card (_root_.commutator G) = k + 1 :=
          (Nat.sub_add_cancel (by omega : 1 ≤ Nat.card (_root_.commutator G))).symm
        have hNk : k ∣ 10 * (k + 1) := by
          rw [mul_comm 10, ← hDk, hNd']; dsimp only [k]; rw [← hN_card]
          exact Subgroup.card_subgroup_dvd_card _
        have hk10 : k ∣ 10 :=
          (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)).dvd_of_dvd_mul_right hNk
        have hk_le : k ≤ 10 := Nat.le_of_dvd (by decide) hk10; have hk5 : 5 ≤ k := by omega
        have _ : (N : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp N.property
        interval_cases hk : k <;> first
          | exact absurd hk10 (by decide)
          | exact false_of_card_eq_sixty_commutator_six_normal_five
              (by linarith only [hNd', hDk, hk]) (by omega) (N := (N : Subgroup G)) (by omega)
          | exact not_prime_of_mul_two_primes_eq hp hq hr hpq hpr hqr Nat.prime_two hb
              (by decide) (by decide : Nat.Prime 11)
              (by rw [show 11 = Nat.card (_root_.commutator G) by omega, hNd', hcard])
    · rw [hd_eq] at hI_sum hNd
      have hD_qr : Nat.card (_root_.commutator G) = q * r :=
        Nat.eq_of_mul_eq_mul_right (sq_pos_of_pos hp.pos) (by rw [hNd, hcard]; ring)
      have hsq_div : (p ^ 2).divisors.erase (p ^ 2) = {1, p} := by
        rw [Nat.divisors_prime_pow hp 2, show Finset.range 3 = {0, 1, 2} by decide]
        have := hp.two_le; have : p < p ^ 2 := by nlinarith only [this]
        ext x; simp; omega
      have hI_val : ∑ M ∈ I, Nat.card (M : Subgroup G) =
          Nat.card (_root_.commutator G) * (1 + p) := by
        rw [hI_sum, hsq_div, Finset.sum_pair hp.ne_one.symm]
      by_cases hp2 : p = 2
      · have hG4 : Nat.card G = 4 * q * r := by rw [hcard, hp2]; norm_num
        have hq2 : 2 < q := by have := hq.two_le; omega
        have hr2 : 2 < r := by have := hr.two_le; omega
        have hd4 : Nat.card (G ⧸ _root_.commutator G) = 4 := by rw [hd_eq, hp2]; norm_num
        have hE_sum : ∑ M ∈ E, Nat.card (M : Subgroup G) = q * r - 1 := by
          rw [hI_val, hD_qr, hp2, hG4] at hsum_eq
          exact (Nat.sub_eq_of_eq_add (by linarith only [hsum_eq])).symm
        rcases lt_or_gt_of_ne hqr with hlt | hlt
        · exact four_qr_contradiction hsolv hL hq hr hq2 hr2 hlt hG4 hD_qr hd4 hE_iff
            (by omega) hE_sum
        · exact four_qr_contradiction hsolv hL hr hq hr2 hq2 hlt (by rw [hG4]; ring)
            (by rw [hD_qr]; ring) hd4 hE_iff (by omega) (by rw [hE_sum, mul_comm])
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hqr6 : 6 ≤ Nat.card (_root_.commutator G) := by
          rw [hD_qr]; by_cases hq2 : q = 2
          · have : 3 ≤ r := by have := hr.two_le; omega
            nlinarith only [hq2, this]
          · have : 3 ≤ q := by have := hq.two_le; omega
            nlinarith only [this, hr.two_le]
        have hE6 := mul_sum_card_le_of_le_index (by omega : E.card ≤ 3) fun M hME ↦
          have := Subgroup.mem_normalSublattice_iff.mp M.property
          six_le_index_of_not_commutator_le ((hE_iff M).mp hME).2
        have hI_le : 2 * ∑ M ∈ I, Nat.card (M : Subgroup G) + Nat.card (_root_.commutator G) ≤
            Nat.card G := by
          rw [hI_val, ← hNd]
          nlinarith only [show 2 * (1 + p) + 1 ≤ p ^ 2 by nlinarith only [hp3]]
        omega
    · rw [hd_eq] at hI_sum hNd
      have hI_val : ∑ M ∈ I, Nat.card (M : Subgroup G) = Nat.card (_root_.commutator G) := by
        rw [hI_sum, divisors_prime_erase ha, Finset.sum_singleton, mul_one]
      by_cases ha2 : a = 2
      · have hD_idx : (_root_.commutator G).index = 2 :=
          (Subgroup.index_eq_card _).trans (hd_eq.trans ha2)
        have h10_ne6 : ∀ M ∈ E, (M : Subgroup G).index ≠ 6 → 10 ≤ (M : Subgroup G).index :=
          fun M hME h6' ↦ have := Subgroup.mem_normalSublattice_iff.mp M.property
            ten_le_index_of_not_eight_dvd hnot8 ((hE_iff M).mp hME).2 h6'
        by_cases hex : ∃ M₀ ∈ E, (M₀ : Subgroup G).index = 6
        · obtain ⟨M₀, hM₀E, hM₀6⟩ := hex
          have hEr_idx : ∀ M ∈ E.erase M₀, 10 ≤ (M : Subgroup G).index := fun M hM ↦ by
            have hME := Finset.mem_of_mem_erase hM; refine h10_ne6 M hME fun h6 ↦ ?_
            have := Subgroup.mem_normalSublattice_iff.mp M.property
            have := Subgroup.mem_normalSublattice_iff.mp M₀.property
            have := eight_le_normalSubgroupCount_of_two_index_six (by omega) hD_idx
              (fun h ↦ (Finset.mem_erase.mp hM).1 (Subtype.ext h)) h6 hM₀6
              ((hE_iff M).mp hME).2 ((hE_iff M₀).mp hM₀E).2; omega
          have hE_split := (Finset.add_sum_erase E (fun M ↦ Nat.card (M : Subgroup G)) hM₀E).symm
          have hM₀_card : 6 * Nat.card (M₀ : Subgroup G) = Nat.card G := by
            have := (M₀ : Subgroup G).card_mul_index; rw [hM₀6] at this; linarith only [this]
          have hEr_sum := mul_sum_card_le_of_le_index
            (by have := Finset.card_erase_add_one hM₀E; omega : (E.erase M₀).card ≤ 3) hEr_idx
          nlinarith only [hsum_eq, hI_val, hNd, ha2, hE_split, hM₀_card, hEr_sum, hG60]
        · push Not at hex
          nlinarith only [hsum_eq, hI_val, hNd, ha2, mul_sum_card_le_of_le_index
            (by omega : E.card ≤ 4) (fun M hME ↦ h10_ne6 M hME (hex M hME)), hG60]
      · have ha3 : 3 ≤ a := by have := ha.two_le; omega
        have hE12 := mul_sum_card_le_of_le_index (by omega : E.card ≤ 4) fun M hME ↦
          have := Subgroup.mem_normalSublattice_iff.mp M.property
          twelve_le_index_of_prime_abelianization hsolv ha ha3 hd_eq ((hE_iff M).mp hME).2
        nlinarith only [hsum_eq, hI_val, hNd, ha3, hE12, hG60]

/-! ### 5. Lower Bound on $\tau(G)$ for Squarefree Leinster Groups of Four Distinct Primes -/

/-- If $G$ is a Leinster group of squarefree order $p q r s$ with primes $p < q < r < s$, then
$G$ has more than $7$ normal subgroups. -/
theorem seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_four_distinct_primes
    {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hL : IsLeinster G) :
    7 < normalSubgroupCount G := by
  classical
  have := hL.finite
  have hsq : Squarefree (Nat.card G) := by
    have hc : ∀ {u v : ℕ}, u.Prime → v.Prime → u < v → u.Coprime v :=
      fun hu hv h ↦ (Nat.coprime_primes hu hv).mpr h.ne
    rw [hcard]; exact (Nat.squarefree_mul (((hc hp hs (by omega)).mul_left
      (hc hq hs (by omega))).mul_left (hc hr hs hrs))).mpr ⟨(Nat.squarefree_mul
        ((hc hp hr (by omega)).mul_left (hc hq hr hqr))).mpr ⟨(Nat.squarefree_mul
          (hc hp hq hpq)).mpr ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩, hs.squarefree⟩
  have hG210 : 210 ≤ Nat.card G := by
    have := hp.two_le; have : 3 ≤ q := by omega
    have := five_le_of_prime_ne_two_ne_three hr (by omega) (by omega)
    have : 7 ≤ s := by have : s ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hs); omega
    exact hcard ▸ (by decide : 210 ≤ 2 * 3 * 5 * 7).trans (by gcongr)
  have hnot8 : ¬ 8 ∣ Nat.card G := fun h ↦ (by decide : ¬ Squarefree 8) (hsq.squarefree_of_dvd h)
  by_cases hcomm : IsMulCommutative G
  · rw [normalSubgroupCount_of_isCyclic
      (isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).1, hcard,
      card_divisors_four_primes hp hq hr hs hpq hqr hrs]; omega
  · have hsolv := isSolvable_of_squarefree hsq
    obtain ⟨I, E, hE_iff, hI_card, hcount, hsum_eq, hI_sum, hNd, hd1, h1D⟩ :=
      exists_partition_commutator hL hcomm hsolv
    by_contra h7; push Not at h7
    have hd_dvd : Nat.card (G ⧸ _root_.commutator G) ∣ p * q * r * s :=
      ⟨Nat.card (_root_.commutator G), (hNd.trans hcard).symm.trans (mul_comm _ _)⟩
    rcases dvd_four_primes_cases hp hq hr hs hpq hqr hrs hd1 hd_dvd
        (by omega : (Nat.card (G ⧸ _root_.commutator G)).divisors.card ≤ 6) with
      ⟨a, b, ha, hb, hab, hd_eq, _⟩ | ⟨a, ha, hd_eq, _⟩
    · have hD4 : a = 2 → 4 ≤ Nat.card (_root_.commutator G) := fun ha2 ↦ by
        by_contra hlt; have : Nat.card (_root_.commutator G) < 4 := by omega
        rw [hd_eq, ha2] at hNd
        interval_cases hDc : Nat.card (_root_.commutator G)
        · have h4 : 4 ∣ Nat.card G := ⟨b, by rw [← hNd]; ring⟩
          exact absurd (hsq.squarefree_of_dvd h4 2 (by decide)) (by decide)
        · have h16 := card_divisors_four_primes hp hq hr hs hpq hqr hrs
          rw [← hcard, ← hNd] at h16
          by_cases hb3 : b = 3
          · have h9 : 9 ∣ Nat.card G := ⟨2, by rw [← hNd, hb3]⟩
            exact absurd (hsq.squarefree_of_dvd h9 3 (by decide)) (by decide)
          · have h8 := card_divisors_three_primes Nat.prime_three Nat.prime_two hb
              (by decide) (Ne.symm hb3) (by omega)
            rw [show 3 * 2 * b = 3 * (2 * b) by ring] at h8; omega
      obtain ⟨rfl, rfl, hI_val, hNd', h10⟩ := abelianization_two_primes_five (by omega) hnot8
        ha hb hab hE_iff (by omega) hsum_eq (hd_eq ▸ hI_sum) (hd_eq ▸ hNd) hD4
      have h14 : ∀ M ∈ E, 14 ≤ (M : Subgroup G).index := fun M hME ↦ by
        have := Subgroup.mem_normalSublattice_iff.mp M.property
        have hMn := ((hE_iff M).mp hME).2; have h10' := h10 M hME
        by_contra hlt; have hlt' : (M : Subgroup G).index < 14 := by omega
        interval_cases hi : (M : Subgroup G).index
        · exact hMn (Subgroup.eq_of_normal_of_card_eq_of_squarefree hsq
            (card_eq_of_index_mul hi hNd').symm).le
        · exact not_prime_index_of_not_commutator_le hMn (hi ▸ by decide)
        · exact absurd (hsq.squarefree_of_dvd
            (hi ▸ Subgroup.index_dvd_card (H := (M : Subgroup G))) 2 (by decide)) (by decide)
        · exact not_prime_index_of_not_commutator_le hMn (hi ▸ by decide)
      nlinarith only [hsum_eq, hI_val, hNd',
        mul_sum_card_le_of_le_index (by omega : E.card ≤ 2) h14, hG210]
    · rw [hd_eq] at hI_sum hNd
      have hI_val : ∑ M ∈ I, Nat.card (M : Subgroup G) = Nat.card (_root_.commutator G) := by
        rw [hI_sum, divisors_prime_erase ha, Finset.sum_singleton, mul_one]
      let idx : Subgroup.normalSublattice G → ℕ := fun M ↦ (M : Subgroup G).index
      have h_inj : Set.InjOn idx E := fun M₁ _ M₂ _ heq ↦ Subtype.ext (by
        have := Subgroup.mem_normalSublattice_iff.mp M₁.property
        have := Subgroup.mem_normalSublattice_iff.mp M₂.property; dsimp only [idx] at heq
        exact Subgroup.eq_of_normal_of_card_eq_of_squarefree hsq (Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (by rw [(M₁ : Subgroup G).card_mul_index, ← (M₂ : Subgroup G).card_mul_index, heq])))
      let S := E.image idx
      have hS_mem : ∀ n ∈ S, 6 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ n ∣ Nat.card G := fun n hn ↦ by
        obtain ⟨M, hME, rfl⟩ := Finset.mem_image.mp hn
        have := Subgroup.mem_normalSublattice_iff.mp M.property; have hMn := ((hE_iff M).mp hME).2
        exact ⟨six_le_index_of_not_commutator_le hMn, not_prime_index_of_not_commutator_le hMn,
          hsq.squarefree_of_dvd (Subgroup.index_dvd_card (H := (M : Subgroup G))),
          Subgroup.index_dvd_card (H := (M : Subgroup G))⟩
      have hE_sum : ∑ M ∈ E, Nat.card (M : Subgroup G) = ∑ n ∈ S, Nat.card G / n := by
        rw [Finset.sum_image (fun x hx y hy hxy ↦ h_inj hx hy hxy)]
        exact Finset.sum_congr rfl fun M _ ↦ (Nat.div_eq_of_eq_mul_left
          (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (M : Subgroup G).card_mul_index.symm).symm
      have h_wt := sum_weighted_indices_le_of_squarefree
        ((Finset.card_image_of_injOn h_inj).symm ▸ (by omega : E.card ≤ 4)) hS_mem
      have h2D : 2 * Nat.card (_root_.commutator G) ≤ Nat.card G := by
        have := ha.two_le; nlinarith only [this, hNd]
      nlinarith only [hsum_eq, hI_val, hE_sum, h_wt, h2D, hG210]

end Group
