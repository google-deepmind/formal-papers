module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import PaperLib.GroupTheory.SpecificGroups.DihedralPermutability
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import Mathlib.Tactic.Positivity
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Two

/-!
# Subgroup-Lattice, Normal-Subgroup, and Permutability Reductions for $Q_{2^m}$ and $SD_k$

This module establishes exact structural reductions for the subgroup lattices, normal subgroup
lattices, permutable-partner sets, permutable-pair counts, and subgroup commutativity degrees of
the generalized quaternion $2$-groups `QuaternionGroup (2 ^ k)` ($|Q_{2^k}| = 2^{k+2}$) and the
semidihedral $2$-groups `SemidihedralGroup k` ($|SD_k| = 2^{k+4}$) in terms of their central
dihedral quotients `DihedralGroup (2 ^ k)` and `DihedralGroup (2 ^ (k + 2))`:

1. **Generalized quaternion $2$-groups (`QuaternionGroup (2 ^ k)`)**:
   Every nontrivial subgroup $H \neq \bot$ of `QuaternionGroup (2 ^ k)` contains the unique
   involution `a (2 ^ k)` (`QuaternionGroup.zpowers_a_le_of_ne_bot`, and
   `QuaternionGroup.center_le_of_ne_bot` for $1 \le k$). Consequently, the central dihedral
   quotient `QuaternionGroup.toDihedralHom (2 ^ k)` yields explicit bijections
   `Subgroup (QuaternionGroup (2 ^ k)) ≃ Option (Subgroup (DihedralGroup (2 ^ k)))` and on normal
   sublattices, giving $|\mathcal{L}(Q_{2^k})| = 2^{k+1} + k + 1$,
   $|\mathcal{N}(Q_{2^k})| = k + 5$ ($1 \le k$), exact fiberwise permutable-partner counts, and the
   exact subgroup commutativity degree bridge expressing $sd(Q_{2^k})$ in terms of $sd(D_{2^k})$
   and $|\mathcal{L}(D_{2^k})|$.

2. **Semidihedral $2$-groups (`SemidihedralGroup k`)**:
   Every subgroup $H \le SD_k$ not containing $Z(SD_k)$ meets the cyclic index-$2$ base subgroup
   trivially, so $H = \bot$ or $H = \langle (2j, 1) \rangle$ for a unique
   $j \in \mathbb{Z}/2^{k+2}\mathbb{Z}$. None of the $2^{k+2}$ non-central order-$2$ subgroups
   `cosetInvolutionSubgroup k j` is normal; each permutes with exactly two subgroups in its own
   family ($j$ and $j + 2^{k+1}$) and with a subgroup $K \ge Z(SD_k)$ if and only if its dihedral
   image $\langle sr_{-2j} \rangle$ permutes with $K/Z(SD_k)$ in $D_{2^{k+2}}$ (giving exactly
   $3k + 8$ such partners $K \ge Z(SD_k)$ and $3k + 11$ partners in $SD_k$ overall). This yields
   $|\mathcal{L}(SD_k)| = 3 \cdot 2^{k+2} + k + 3$, $|\mathcal{N}(SD_k)| = k + 7$, and the exact
   permutable-pair and subgroup commutativity degree reduction of $SD_k$ to $D_{2^{k+2}}$.

## Main declarations

* **Generalized quaternion $2$-groups**: `QuaternionGroup.zpowers_a_le_of_ne_bot`,
  `center_le_of_ne_bot`, `subgroupEquivOptionDihedral`, `card_subgroups_two_pow_eq_succ_dihedral`,
  `card_subgroups_two_pow`, `normalSublatticeEquivOptionDihedral`,
  `card_normalSublattice_two_pow_eq_succ_dihedral`, `card_normalSublattice_two_pow`,
  `permutableSubgroupSetEquivOption`, `natCard_permutableSubgroupSet_bot`,
  `natCard_permutableSubgroupSet`, `natCard_permutableSubgroupSet_comap`,
  `natCard_permutablePairs_two_pow`, `subgroupCommutativityDegree_two_pow_eq`.
* **Semidihedral $2$-groups**: `SemidihedralGroup.instFinite`, `toDihedralHom_surjective`,
  `cosetInvolution`, `cosetInvolutionSubgroup`,
  `eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le`, `subgroupEquiv`,
  `card_subgroups_eq_dihedral`, `card_subgroups`, `normalSublatticeEquivOptionDihedral`,
  `card_normalSublattice_eq_succ_dihedral`, `card_normalSublattice`,
  `arePermutable_cosetInvolutionSubgroup_iff`, `arePermutable_cosetInvolutionSubgroup_comap_iff`,
  `natCard_permutableSubgroupSet_bot`, `natCard_permutableSubgroupSet_cosetInvolutionSubgroup`,
  `natCard_permutableSubgroupSet_comap`, `natCard_permutablePairs_eq_dihedral`,
  `natCard_permutablePairs`, `subgroupCommutativityDegree_eq`.
-/

public section

open Subgroup
open scoped Pointwise

/-! ### 1. Private Permutability, Counting, and Dihedral $2$-Group Helpers -/

section PrivateHelpers

private def subtypeSumEquiv {α β : Type*} (P : α ⊕ β → Prop) :
    {x : α ⊕ β // P x} ≃ {a : α // P (Sum.inl a)} ⊕ {b : β // P (Sum.inr b)} where
  toFun | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩ | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩ | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
  right_inv | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl

private lemma natCard_option (α : Type*) [Finite α] :
    Nat.card (Option α) = 1 + Nat.card α := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} α), Nat.card_sum, @Nat.card_unique PUnit.{1} _,
    add_comm]

private lemma natCard_eq_two_of_iff_or {α : Type*} {P : α → Prop} {a b : α} (hab : b ≠ a)
    (hP : ∀ x, P x ↔ x = a ∨ x = b) : Nat.card {x : α // P x} = 2 := by
  classical
  let e : Bool ≃ {x : α // P x} :=
    { toFun := fun t ↦
        if t then ⟨b, (hP b).mpr (Or.inr rfl)⟩ else ⟨a, (hP a).mpr (Or.inl rfl)⟩
      invFun := fun x ↦ decide (x.val ≠ a)
      left_inv := fun t ↦ by cases t with | false => simp | true => exact decide_eq_true hab
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases (hP x).mp hx with rfl | rfl
        · simp
        · apply Subtype.ext; dsimp only; simp only [decide_eq_true hab, ↓reduceIte] }
  rw [← Nat.card_congr e]; simp

private lemma sum_natCard_fiber_comm {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) :
    ∑ b : β, Nat.card {a : α // R a b} = ∑ a : α, Nat.card {b : β // R a b} := by
  classical
  let P := {p : α × β // R p.1 p.2}
  let _ : ∀ b : β, Fintype {a : α // R a b} := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ a : α, Fintype {b : β // R a b} := fun _ ↦ Fintype.ofFinite _
  have hL : ∑ b : β, Nat.card {a : α // R a b} = Nat.card P := by
    let e : P ≃ Σ b : β, {a : α // R a b} :=
      ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, ⟨a, h⟩⟩, fun ⟨b, ⟨a, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
  have hR : ∑ a : α, Nat.card {b : β // R a b} = Nat.card P := by
    let e : P ≃ Σ a : α, {b : β // R a b} :=
      ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩, fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
  rw [hL, hR]

private lemma arePermutable_sup_left_iff_of_le {G : Type*} [Group G] {H K N : Subgroup G}
    [N.Normal] (hNK : N ≤ K) :
    Subgroup.ArePermutable (H ⊔ N) K ↔ Subgroup.ArePermutable H K := by
  have hHN : Subgroup.ArePermutable H N := Subgroup.ArePermutable.of_normal_right H
  have hsup1 : ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G) := hHN.coe_sup_eq_mul
  have hsup2 : ((H ⊔ N : Subgroup G) : Set G) = (N : Set G) * (H : Set G) := hsup1.trans hHN
  have hNK1 : (N : Set G) * (K : Set G) = (K : Set G) :=
    Set.Subset.antisymm (Subgroup.mul_subset hNK subset_rfl)
      fun k hk ↦ ⟨1, N.one_mem, k, hk, one_mul k⟩
  have hNK2 : (K : Set G) * (N : Set G) = (K : Set G) :=
    Set.Subset.antisymm (Subgroup.mul_subset subset_rfl hNK)
      fun k hk ↦ ⟨k, hk, 1, N.one_mem, mul_one k⟩
  rw [Subgroup.arePermutable_iff, Subgroup.arePermutable_iff,
    show ((H ⊔ N : Subgroup G) : Set G) * (K : Set G) = (H : Set G) * (K : Set G) by
      rw [hsup1, mul_assoc, hNK1],
    show (K : Set G) * ((H ⊔ N : Subgroup G) : Set G) = (K : Set G) * (H : Set G) by
      rw [hsup2, ← mul_assoc, hNK2]]

private lemma arePermutable_map_iff_of_ker_le {G G' : Type*} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Surjective f) {H K : Subgroup G} (hK : f.ker ≤ K) :
    Subgroup.ArePermutable (H.map f) (K.map f) ↔ Subgroup.ArePermutable H K := by
  rw [← Subgroup.arePermutable_comap_iff_of_surjective hf,
    Subgroup.comap_map_eq, Subgroup.comap_map_eq_self hK]
  exact @arePermutable_sup_left_iff_of_le G _ H K f.ker (MonoidHom.normal_ker f) hK

private lemma mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg2 : g ^ 2 = 1) (z : G) :
    z ∈ Subgroup.zpowers g ↔ z = 1 ∨ z = g := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_,
    fun h ↦ h.elim (fun hz ↦ ⟨0, by simp [hz]⟩) (fun hz ↦ ⟨1, by simp [hz]⟩)⟩
  have hpow : g ^ (2 * (k / 2)) = 1 := by rw [zpow_mul, zpow_ofNat, hg2, one_zpow]
  have hk2 : g ^ (k % 2) = z := by
    rw [← hk, ← mul_one (g ^ (k % 2)), ← hpow, ← zpow_add, Int.emod_add_mul_ediv]
  have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
  have hlt : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
  · left; rw [← hk2, h, zpow_zero]
  · right; rw [← hk2, h, zpow_one]

private lemma arePermutable_zpowers_involution_iff {G : Type*} [Group G] {x y : G}
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) (hy2 : y ^ 2 = 1) (hy1 : y ≠ 1) :
    Subgroup.ArePermutable (Subgroup.zpowers x) (Subgroup.zpowers y) ↔ Commute x y := by
  refine ⟨fun hperm ↦ ?_, fun hcomm ↦ ?_⟩
  · have hxy : x * y ∈ (Subgroup.zpowers y : Set G) * (Subgroup.zpowers x : Set G) :=
      hperm ▸ ⟨x, Subgroup.mem_zpowers x, y, Subgroup.mem_zpowers y, rfl⟩
    rcases Set.mem_mul.mp hxy with ⟨a, ha, b, hb, hab⟩
    rcases (mem_zpowers_of_sq_eq_one hy2 a).mp ha with rfl | ha <;>
    rcases (mem_zpowers_of_sq_eq_one hx2 b).mp hb with rfl | hb
    · have hyx : y = x := by
        calc y = x⁻¹ * (x * y) := by rw [inv_mul_cancel_left]
          _ = x⁻¹ := by rw [← hab, one_mul, mul_one]
          _ = x := inv_eq_of_mul_eq_one_right (sq x ▸ hx2)
      rw [Commute, SemiconjBy, hyx]
    · rw [one_mul, hb] at hab
      exact absurd (mul_left_cancel (hab.symm.trans (mul_one x).symm)) hy1
    · rw [mul_one, ha] at hab
      exact absurd (mul_right_cancel (hab.symm.trans (one_mul y).symm)) hx1
    · rw [ha, hb] at hab; exact hab.symm
  · have hsub : ∀ {u v : G}, u ^ 2 = 1 → v ^ 2 = 1 → Commute u v →
        (Subgroup.zpowers u : Set G) * (Subgroup.zpowers v : Set G) ⊆
          (Subgroup.zpowers v : Set G) * (Subgroup.zpowers u : Set G) := by
      intro u v hu hv huv z hz
      simp only [Set.mem_mul, SetLike.mem_coe, mem_zpowers_of_sq_eq_one hu,
        mem_zpowers_of_sq_eq_one hv] at hz ⊢
      rcases hz with ⟨a, ha | ha, b, hb | hb, rfl⟩
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by rw [ha, hb]⟩
      · exact ⟨v, Or.inr rfl, 1, Or.inl rfl, by rw [ha, hb, one_mul, mul_one]⟩
      · exact ⟨1, Or.inl rfl, u, Or.inr rfl, by rw [ha, hb, one_mul, mul_one]⟩
      · exact ⟨v, Or.inr rfl, u, Or.inr rfl, by rw [ha, hb, huv.eq]⟩
    exact Set.Subset.antisymm (hsub hx2 hy2 hcomm) (hsub hy2 hx2 hcomm.symm)

private noncomputable def normalSublatticeEquivOptionOfSurjective {G G' : Type*} [Group G]
    [Group G'] (f : G →* G') (hf : Function.Surjective f)
    (hker_le : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → f.ker ≤ N)
    (hcomap_ne : ∀ K : Subgroup G', K.comap f ≠ ⊥) :
    Subgroup.normalSublattice G ≃ Option (Subgroup.normalSublattice G') := by
  classical
  exact
    { toFun := fun N ↦
        if hN : (N : Subgroup G) = ⊥ then none
        else
          some ⟨(N : Subgroup G).map f,
            Subgroup.mem_normalSublattice_iff.mpr
              (Subgroup.Normal.map (Subgroup.mem_normalSublattice_iff.mp N.property) f hf)⟩
      invFun
        | none => ⟨⊥, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
        | some K =>
            ⟨(K : Subgroup G').comap f,
              Subgroup.mem_normalSublattice_iff.mpr
                (let _ : (K : Subgroup G').Normal := Subgroup.mem_normalSublattice_iff.mp K.property
                 Subgroup.normal_comap f)⟩
      left_inv := fun N ↦ by
        by_cases hN : (N : Subgroup G) = ⊥
        · simp only [hN, ↓reduceDIte]; exact Subtype.ext hN.symm
        · simp only [hN, ↓reduceDIte]
          exact Subtype.ext (Subgroup.comap_map_eq_self
            (hker_le _ (Subgroup.mem_normalSublattice_iff.mp N.property) hN))
      right_inv := by
        rintro (rfl | K)
        · simp
        · simp only [hcomap_ne (K : Subgroup G'), ↓reduceDIte]
          exact congrArg some (Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hf _)) }

private lemma exists_orderOf_eq_two_of_ne_bot {G : Type*} [Group G] {m : ℕ}
    (hG : Nat.card G = 2 ^ m) {H : Subgroup G} (hH : H ≠ ⊥) :
    ∃ x ∈ H, orderOf x = 2 := by
  classical
  have hcard_dvd : Nat.card H ∣ 2 ^ m := hG ▸ H.card_subgroup_dvd_card
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  let _ : Fintype H := Fintype.ofFinite H
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦ hH (Subgroup.eq_bot_of_card_eq H h1)
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcard_dvd
  have h2_dvd : 2 ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, hr]
    have : 1 ≤ r := by
      by_contra h0; rw [show r = 0 by omega, pow_zero] at hr; exact hne1 hr
    exact dvd_pow_self 2 (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd
  exact ⟨x.val, x.property, by rwa [Subgroup.orderOf_coe]⟩

private lemma natCard_permutablePairs_eq_sum {G : Type*} [Group G] [Fintype (Subgroup G)] :
    Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} =
      ∑ H : Subgroup G, Nat.card (Group.permutableSubgroupSet G H) := by
  classical
  let e : {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} ≃
      Σ H : Subgroup G, Group.permutableSubgroupSet G H :=
    ⟨fun ⟨⟨H, K⟩, h⟩ ↦ ⟨H, ⟨K, h⟩⟩, fun ⟨H, ⟨K, h⟩⟩ ↦ ⟨⟨H, K⟩, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : ∀ H : Subgroup G, Fintype (Group.permutableSubgroupSet G H) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

private lemma sum_two_pow_range (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), 2 ^ i) + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma card_subgroups_dihedral_two_pow (m : ℕ) :
    Nat.card (Subgroup (DihedralGroup (2 ^ m))) = 2 ^ (m + 1) + m := by
  have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (pow_ne_zero m (by decide))
  rw [DihedralGroup.card_subgroups hpos,
    ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  simp only [mul_one, mul_zero, pow_zero, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have := sum_two_pow_range m; omega

private lemma zpowers_sr_eq_dihedralSubgroup_one (n : ℕ) (s : ZMod n) :
    Subgroup.zpowers (DihedralGroup.sr s) = DihedralGroup.dihedralSubgroup n 1 s := by
  refine le_antisymm
    (Subgroup.zpowers_le.mpr (DihedralGroup.sr_mem_dihedralSubgroup n 1 s)) ?_
  rw [DihedralGroup.dihedralSubgroup_def, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [Nat.div_one, ZMod.natCast_self, ← DihedralGroup.one_def]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers (DihedralGroup.sr s)

private lemma natCard_permutableSubgroupSet_dihedral_sr (m : ℕ) (s : ZMod (2 ^ m)) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ m))
      (Subgroup.zpowers (DihedralGroup.sr s))) = 3 * m + 2 := by
  rw [zpowers_sr_eq_dihedralSubgroup_one (2 ^ m) s]
  rcases m with _ | m
  · have h := DihedralGroup.natCard_permutableSubgroupSet_two_pow (k := 0) (j := 0) le_rfl s
    simpa using h
  · have h := DihedralGroup.natCard_permutableSubgroupSet_two_pow_of_lt
      (k := m + 1) (j := 0) (Nat.succ_pos m) s
    rw [pow_zero] at h
    rw [h]
    omega

end PrivateHelpers

/-! ### 2. Generalized Quaternion $2$-Groups `QuaternionGroup (2 ^ k)` -/

namespace QuaternionGroup

/-- Every nontrivial subgroup of `QuaternionGroup (2 ^ k)` ($k \in \mathbb{N}$) contains the
unique involution subgroup $\langle a_{2^k} \rangle$. -/
theorem zpowers_a_le_of_ne_bot {k : ℕ} {H : Subgroup (QuaternionGroup (2 ^ k))} (hH : H ≠ ⊥) :
    Subgroup.zpowers (a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) ≤ H := by
  obtain ⟨x, hxH, hx_ord⟩ := exists_orderOf_eq_two_of_ne_bot (nat_card_two_pow k) hH
  have hx_eq : x = a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) :=
    (orderOf_eq_two_iff (pow_ne_zero k (by decide))).mp hx_ord
  rw [Subgroup.zpowers_le, ← hx_eq]
  exact hxH

/-- For every $k \ge 1$, every nontrivial subgroup of `QuaternionGroup (2 ^ k)` contains its
center $Z(Q_{2^k})$. -/
theorem center_le_of_ne_bot {k : ℕ} (hk : 1 ≤ k) {H : Subgroup (QuaternionGroup (2 ^ k))}
    (hH : H ≠ ⊥) : Subgroup.center (QuaternionGroup (2 ^ k)) ≤ H := by
  have h2le : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [center_eq_zpowers_a h2le]
  exact zpowers_a_le_of_ne_bot hH

private lemma comap_toDihedralHom_ne_bot (k : ℕ) (K : Subgroup (DihedralGroup (2 ^ k))) :
    K.comap (toDihedralHom (2 ^ k)) ≠ ⊥ := by
  intro hbot
  have ha_mem : a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) ∈ K.comap (toDihedralHom (2 ^ k)) :=
    Subgroup.ker_le_comap (toDihedralHom (2 ^ k)) K
      (by rw [ker_toDihedralHom]; exact Subgroup.mem_zpowers _)
  rw [hbot, Subgroup.mem_bot] at ha_mem
  have hord : orderOf (a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) = 2 :=
    (orderOf_eq_two_iff (pow_ne_zero k (by decide))).mpr rfl
  rw [ha_mem, orderOf_one] at hord
  exact absurd hord (by decide)

/-- Explicit bijection between the subgroup lattice of `QuaternionGroup (2 ^ k)` and
`Option (Subgroup (DihedralGroup (2 ^ k)))`, sending `⊥` to `none` and every nontrivial subgroup
$H \neq \bot$ to its image in the dihedral quotient `DihedralGroup (2 ^ k)`. -/
noncomputable def subgroupEquivOptionDihedral (k : ℕ) :
    Subgroup (QuaternionGroup (2 ^ k)) ≃ Option (Subgroup (DihedralGroup (2 ^ k))) := by
  classical
  exact
    { toFun := fun H ↦ if H = ⊥ then none else some (H.map (toDihedralHom (2 ^ k)))
      invFun
        | none => ⊥
        | some K => K.comap (toDihedralHom (2 ^ k))
      left_inv := fun H ↦ by
        by_cases hH : H = ⊥
        · simp [hH]
        · simp only [hH, ↓reduceIte]
          exact Subgroup.comap_map_eq_self
            ((ker_toDihedralHom (2 ^ k)).trans_le (zpowers_a_le_of_ne_bot hH))
      right_inv := by
        rintro (rfl | K)
        · simp
        · simp only [comap_toDihedralHom_ne_bot k K, ↓reduceIte]
          exact congrArg some
            (Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective (2 ^ k)) K) }

/-- `subgroupEquivOptionDihedral k` sends `⊥` to `none`. -/
@[simp]
theorem subgroupEquivOptionDihedral_bot (k : ℕ) :
    subgroupEquivOptionDihedral k ⊥ = none := by
  classical
  simp [subgroupEquivOptionDihedral]

/-- On any nontrivial subgroup $H \neq \bot$, `subgroupEquivOptionDihedral k H` equals
`some (H.map (toDihedralHom (2 ^ k)))`. -/
theorem subgroupEquivOptionDihedral_of_ne_bot {k : ℕ}
    {H : Subgroup (QuaternionGroup (2 ^ k))} (hH : H ≠ ⊥) :
    subgroupEquivOptionDihedral k H = some (H.map (toDihedralHom (2 ^ k))) := by
  classical
  simp [subgroupEquivOptionDihedral, hH]

/-- The inverse of `subgroupEquivOptionDihedral k` sends `none` to `⊥`. -/
@[simp]
theorem subgroupEquivOptionDihedral_symm_none (k : ℕ) :
    (subgroupEquivOptionDihedral k).symm none = ⊥ := by rfl

/-- The inverse of `subgroupEquivOptionDihedral k` sends `some K` to
`K.comap (toDihedralHom (2 ^ k))`. -/
@[simp]
theorem subgroupEquivOptionDihedral_symm_some (k : ℕ) (K : Subgroup (DihedralGroup (2 ^ k))) :
    (subgroupEquivOptionDihedral k).symm (some K) = K.comap (toDihedralHom (2 ^ k)) := by rfl

/-- For every $k \in \mathbb{N}$, $|\mathcal{L}(Q_{2^k})| = 1 + |\mathcal{L}(D_{2^k})|$. -/
theorem card_subgroups_two_pow_eq_succ_dihedral (k : ℕ) :
    Nat.card (Subgroup (QuaternionGroup (2 ^ k))) =
      1 + Nat.card (Subgroup (DihedralGroup (2 ^ k))) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [Nat.card_congr (subgroupEquivOptionDihedral k), natCard_option]

/-- Exact subgroup count of generalized quaternion $2$-groups: for every $k \in \mathbb{N}$,
$|\mathcal{L}(Q_{2^k})| = 2^{k+1} + k + 1$. -/
theorem card_subgroups_two_pow (k : ℕ) :
    Nat.card (Subgroup (QuaternionGroup (2 ^ k))) = 2 ^ (k + 1) + k + 1 := by
  rw [card_subgroups_two_pow_eq_succ_dihedral, card_subgroups_dihedral_two_pow]
  omega

/-- Explicit bijection between `Subgroup.normalSublattice (QuaternionGroup (2 ^ k))` and
`Option (Subgroup.normalSublattice (DihedralGroup (2 ^ k)))`. -/
noncomputable def normalSublatticeEquivOptionDihedral (k : ℕ) :
    Subgroup.normalSublattice (QuaternionGroup (2 ^ k)) ≃
      Option (Subgroup.normalSublattice (DihedralGroup (2 ^ k))) :=
  normalSublatticeEquivOptionOfSurjective (toDihedralHom (2 ^ k))
    (toDihedralHom_surjective (2 ^ k))
    (fun _ _ hne ↦ (ker_toDihedralHom (2 ^ k)).trans_le (zpowers_a_le_of_ne_bot hne))
    (comap_toDihedralHom_ne_bot k)

/-- `normalSublatticeEquivOptionDihedral k` sends `⊥` to `none`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_bot (k : ℕ) :
    normalSublatticeEquivOptionDihedral k ⊥ = none := by
  dsimp only [normalSublatticeEquivOptionDihedral, normalSublatticeEquivOptionOfSurjective]
  exact dite_eq_left rfl

/-- On any nontrivial normal subgroup $N \neq \bot$, `normalSublatticeEquivOptionDihedral k N`
sends $N$ to `some` of its dihedral quotient image. -/
theorem normalSublatticeEquivOptionDihedral_of_ne_bot {k : ℕ}
    {N : Subgroup.normalSublattice (QuaternionGroup (2 ^ k))}
    (hN : (N : Subgroup (QuaternionGroup (2 ^ k))) ≠ ⊥) :
    normalSublatticeEquivOptionDihedral k N =
      some ⟨(N : Subgroup (QuaternionGroup (2 ^ k))).map (toDihedralHom (2 ^ k)),
        Subgroup.mem_normalSublattice_iff.mpr
          (Subgroup.Normal.map (Subgroup.mem_normalSublattice_iff.mp N.property)
            (toDihedralHom (2 ^ k)) (toDihedralHom_surjective (2 ^ k)))⟩ := by
  dsimp only [normalSublatticeEquivOptionDihedral, normalSublatticeEquivOptionOfSurjective]
  exact dite_eq_right hN

/-- The inverse of `normalSublatticeEquivOptionDihedral k` sends `none` to `⊥`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_symm_none (k : ℕ) :
    ((normalSublatticeEquivOptionDihedral k).symm none : Subgroup (QuaternionGroup (2 ^ k))) =
      ⊥ := by rfl

/-- The inverse of `normalSublatticeEquivOptionDihedral k` sends `some K` to the pullback of $K$
along `toDihedralHom (2 ^ k)`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_symm_some (k : ℕ)
    (K : Subgroup.normalSublattice (DihedralGroup (2 ^ k))) :
    ((normalSublatticeEquivOptionDihedral k).symm (some K) :
      Subgroup (QuaternionGroup (2 ^ k))) =
      (K : Subgroup (DihedralGroup (2 ^ k))).comap (toDihedralHom (2 ^ k)) := by rfl

/-- For every $k \in \mathbb{N}$, $|\mathcal{N}(Q_{2^k})| = 1 + |\mathcal{N}(D_{2^k})|$. -/
theorem card_normalSublattice_two_pow_eq_succ_dihedral (k : ℕ) :
    Nat.card (Subgroup.normalSublattice (QuaternionGroup (2 ^ k))) =
      1 + Nat.card (Subgroup.normalSublattice (DihedralGroup (2 ^ k))) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [Nat.card_congr (normalSublatticeEquivOptionDihedral k), natCard_option]

/-- Exact normal-subgroup count of generalized quaternion $2$-groups: for every $k \ge 1$
(order $2^{k+2} \ge 8$), $|\mathcal{N}(Q_{2^k})| = k + 5$. (The hypothesis $1 \le k$ is sharp,
since `QuaternionGroup 1` $\simeq C_4$ has $3 \neq 5$ normal subgroups.) -/
theorem card_normalSublattice_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Subgroup.normalSublattice (QuaternionGroup (2 ^ k))) = k + 5 := by
  rw [card_normalSublattice_two_pow_eq_succ_dihedral,
    DihedralGroup.card_normalSublattice_two_pow hk]
  omega

/-- For any subgroup $H \le Q_{2^k}$ (including $H = \bot$), the set $\mathcal{C}_{Q_{2^k}}(H)$
of subgroups permuting with $H$ is in bijection with `Option` of
$\mathcal{C}_{D_{2^k}}(H.\mathrm{map}\ q)$ via `toDihedralHom (2 ^ k)`. -/
noncomputable def permutableSubgroupSetEquivOption {k : ℕ}
    (H : Subgroup (QuaternionGroup (2 ^ k))) :
    Group.permutableSubgroupSet (QuaternionGroup (2 ^ k)) H ≃
      Option (Group.permutableSubgroupSet (DihedralGroup (2 ^ k))
        (H.map (toDihedralHom (2 ^ k)))) := by
  classical
  exact
    { toFun := fun ⟨K, hK⟩ ↦
        if hKbot : K = ⊥ then none
        else
          some ⟨K.map (toDihedralHom (2 ^ k)),
            (Group.mem_permutableSubgroupSet_iff.mp hK).map (toDihedralHom (2 ^ k))⟩
      invFun
        | none => ⟨⊥, Group.bot_mem_permutableSubgroupSet H⟩
        | some ⟨K', hK'⟩ =>
            ⟨K'.comap (toDihedralHom (2 ^ k)), by
              rw [Group.mem_permutableSubgroupSet_iff,
                ← arePermutable_map_iff_of_ker_le (toDihedralHom_surjective (2 ^ k))
                  (Subgroup.ker_le_comap (toDihedralHom (2 ^ k)) K'),
                Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective (2 ^ k)) K']
              exact hK'⟩
      left_inv := fun ⟨K, _⟩ ↦ by
        by_cases hKbot : K = ⊥
        · simp only [hKbot, ↓reduceDIte]
        · simp only [hKbot, ↓reduceDIte]
          exact Subtype.ext (Subgroup.comap_map_eq_self
            ((ker_toDihedralHom (2 ^ k)).trans_le (zpowers_a_le_of_ne_bot hKbot)))
      right_inv := by
        rintro (rfl | ⟨K', _⟩)
        · simp
        · simp only [comap_toDihedralHom_ne_bot k K', ↓reduceDIte]
          exact congrArg some (Subtype.ext
            (Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective (2 ^ k)) K')) }

/-- The trivial subgroup `⊥` of `QuaternionGroup (2 ^ k)` permutes with all $2^{k+1} + k + 1$
subgroups. -/
theorem natCard_permutableSubgroupSet_bot (k : ℕ) :
    Nat.card (Group.permutableSubgroupSet (QuaternionGroup (2 ^ k)) ⊥) = 2 ^ (k + 1) + k + 1 := by
  have huniv : Group.permutableSubgroupSet (QuaternionGroup (2 ^ k)) ⊥ = Set.univ := by ext K; simp
  rw [huniv, Nat.card_congr (Equiv.Set.univ _), card_subgroups_two_pow]

/-- For every subgroup $H \le Q_{2^k}$,
$|\mathcal{C}_{Q_{2^k}}(H)| = 1 + |\mathcal{C}_{D_{2^k}}(H.\mathrm{map}\ q)|$. -/
theorem natCard_permutableSubgroupSet {k : ℕ} (H : Subgroup (QuaternionGroup (2 ^ k))) :
    Nat.card (Group.permutableSubgroupSet (QuaternionGroup (2 ^ k)) H) =
      1 + Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ k))
        (H.map (toDihedralHom (2 ^ k)))) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [Nat.card_congr (permutableSubgroupSetEquivOption H), natCard_option]

/-- Pullback form of `natCard_permutableSubgroupSet`: for any subgroup $K \le D_{2^k}$,
$|\mathcal{C}_{Q_{2^k}}(K.\mathrm{comap}\ q)| = 1 + |\mathcal{C}_{D_{2^k}}(K)|$. -/
theorem natCard_permutableSubgroupSet_comap (k : ℕ) (K : Subgroup (DihedralGroup (2 ^ k))) :
    Nat.card (Group.permutableSubgroupSet (QuaternionGroup (2 ^ k))
        (K.comap (toDihedralHom (2 ^ k)))) =
      1 + Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ k)) K) := by
  rw [natCard_permutableSubgroupSet,
    Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective (2 ^ k)) K]

/-- Exact permutable-pair reduction from `QuaternionGroup (2 ^ k)` to `DihedralGroup (2 ^ k)`:
$|\mathcal{P}(Q_{2^k})| = |\mathcal{P}(D_{2^k})| + 2|\mathcal{L}(D_{2^k})| + 1$. -/
theorem natCard_permutablePairs_two_pow (k : ℕ) :
    Nat.card {p : Subgroup (QuaternionGroup (2 ^ k)) × Subgroup (QuaternionGroup (2 ^ k)) //
        Subgroup.ArePermutable p.1 p.2} =
      Nat.card {p : Subgroup (DihedralGroup (2 ^ k)) × Subgroup (DihedralGroup (2 ^ k)) //
          Subgroup.ArePermutable p.1 p.2} +
        2 * Nat.card (Subgroup (DihedralGroup (2 ^ k))) + 1 := by
  classical
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let _ : Fintype (Subgroup (QuaternionGroup (2 ^ k))) := Fintype.ofFinite _
  let _ : Fintype (Subgroup (DihedralGroup (2 ^ k))) := Fintype.ofFinite _
  rw [natCard_permutablePairs_eq_sum, natCard_permutablePairs_eq_sum,
    Fintype.sum_equiv (subgroupEquivOptionDihedral k) _
      (fun o ↦ Nat.card (Group.permutableSubgroupSet (QuaternionGroup (2 ^ k))
        ((subgroupEquivOptionDihedral k).symm o)))
      (fun H ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_option]
  simp only [subgroupEquivOptionDihedral_symm_none, subgroupEquivOptionDihedral_symm_some,
    natCard_permutableSubgroupSet_comap]
  have hbot : Nat.card (Group.permutableSubgroupSet (QuaternionGroup (2 ^ k)) ⊥) =
      1 + Nat.card (Subgroup (DihedralGroup (2 ^ k))) := by
    rw [natCard_permutableSubgroupSet_bot, card_subgroups_dihedral_two_pow]; omega
  rw [hbot, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  omega

/-- **Subgroup commutativity degree reduction for generalized quaternion $2$-groups**:
$sd(Q_{2^k})$ expressed in terms of $sd(D_{2^k})$ and $|\mathcal{L}(D_{2^k})|$. -/
theorem subgroupCommutativityDegree_two_pow_eq (k : ℕ) :
    Group.subgroupCommutativityDegree (QuaternionGroup (2 ^ k)) =
      (Group.subgroupCommutativityDegree (DihedralGroup (2 ^ k)) *
          (Nat.card (Subgroup (DihedralGroup (2 ^ k))) : ℚ) ^ 2 +
        2 * (Nat.card (Subgroup (DihedralGroup (2 ^ k))) : ℚ) + 1) /
        ((Nat.card (Subgroup (DihedralGroup (2 ^ k))) : ℚ) + 1) ^ 2 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [Group.subgroupCommutativityDegree_def, Group.subgroupCommutativityDegree_def,
    natCard_permutablePairs_two_pow, card_subgroups_two_pow_eq_succ_dihedral]
  have hD_ne : (Nat.card (Subgroup (DihedralGroup (2 ^ k))) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (Subgroup (DihedralGroup (2 ^ k))) := Nat.card_pos
    positivity
  push_cast
  field_simp [hD_ne]
  ring

end QuaternionGroup

/-! ### 3. Semidihedral $2$-Groups `SemidihedralGroup k` -/

namespace SemidihedralGroup

/-- Every semidihedral $2$-group `SemidihedralGroup k` is finite (of cardinality $2^{k+4}$). -/
instance instFinite (k : ℕ) : Finite (SemidihedralGroup k) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card k]; positivity)

/-- For every $k \in \mathbb{N}$, `SemidihedralGroup.toDihedralHom k` is surjective. -/
theorem toDihedralHom_surjective (k : ℕ) : Function.Surjective (toDihedralHom k) := by
  intro y
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((quotientCenterMulEquiv k).symm y)
  exact ⟨g, by rw [← quotientCenterMulEquiv_mk, hg, MulEquiv.apply_symm_apply]⟩

/-- The $j$-th non-central involution $(2j, 1) \in SD_k$ for
$j \in \mathbb{Z}/2^{k+2}\mathbb{Z}$. -/
def cosetInvolution (k : ℕ) (j : ZMod (2 ^ (k + 2))) : SemidihedralGroup k :=
  ⟨Multiplicative.ofAdd (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))), Multiplicative.ofAdd 1⟩

/-- Definitional formula for `SemidihedralGroup.cosetInvolution`. -/
theorem cosetInvolution_def (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    cosetInvolution k j =
      ⟨Multiplicative.ofAdd (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))),
        Multiplicative.ofAdd 1⟩ := by rfl

/-- Left coordinate of `SemidihedralGroup.cosetInvolution k j`. -/
@[simp]
theorem left_cosetInvolution (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (cosetInvolution k j).left =
      Multiplicative.ofAdd (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))) := by rfl

/-- Right coordinate of `SemidihedralGroup.cosetInvolution k j`. -/
@[simp]
theorem right_cosetInvolution (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (cosetInvolution k j).right = Multiplicative.ofAdd (1 : ZMod 2) := by rfl

private lemma val_two_mul_val_eq (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))).val = 2 * j.val := by
  have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
  have := j.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

/-- Every non-central involution `cosetInvolution k j` has exact order $2$. -/
theorem orderOf_cosetInvolution (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    orderOf (cosetInvolution k j) = 2 := by
  refine orderOf_coset_of_even k ?_
  rw [val_two_mul_val_eq]
  exact ⟨j.val, two_mul j.val⟩

/-- Every `cosetInvolution k j` satisfies `(cosetInvolution k j) ^ 2 = 1`. -/
theorem cosetInvolution_sq (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (cosetInvolution k j) ^ 2 = 1 := by
  simpa only [orderOf_cosetInvolution k j] using pow_orderOf_eq_one (cosetInvolution k j)

/-- Every `cosetInvolution k j` is nontrivial. -/
theorem cosetInvolution_ne_one (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    cosetInvolution k j ≠ 1 := by
  intro h1
  have hord := orderOf_cosetInvolution k j
  rw [h1, orderOf_one] at hord
  exact absurd hord (by decide)

/-- The map `j ↦ cosetInvolution k j` is injective on `ZMod (2 ^ (k + 2))`. -/
theorem cosetInvolution_injective (k : ℕ) : Function.Injective (cosetInvolution k) := by
  intro j₁ j₂ h
  have hl := congrArg (fun g : SemidihedralGroup k ↦ (Multiplicative.toAdd g.left).val) h
  simp only [left_cosetInvolution, toAdd_ofAdd, val_two_mul_val_eq] at hl
  exact ZMod.val_injective (2 ^ (k + 2)) (by omega)

/-- Evaluation of `SemidihedralGroup.toDihedralHom k` on `cosetInvolution k j`. -/
@[simp]
theorem toDihedralHom_cosetInvolution (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    toDihedralHom k (cosetInvolution k j) = DihedralGroup.sr (-(2 * j)) := by
  rw [cosetInvolution_def, toDihedralHom_mk_ofAdd_one]
  congr 2
  rw [map_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

/-- The non-central order-$2$ subgroup $\langle (2j, 1) \rangle \le SD_k$ generated by
`cosetInvolution k j`. -/
def cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) : Subgroup (SemidihedralGroup k) :=
  Subgroup.zpowers (cosetInvolution k j)

/-- Definitional formula for `SemidihedralGroup.cosetInvolutionSubgroup`. -/
theorem cosetInvolutionSubgroup_def (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    cosetInvolutionSubgroup k j = Subgroup.zpowers (cosetInvolution k j) := by rfl

/-- Every `cosetInvolutionSubgroup k j` has cardinality $2$. -/
theorem natCard_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    Nat.card (cosetInvolutionSubgroup k j) = 2 := by
  rw [cosetInvolutionSubgroup_def, Nat.card_zpowers, orderOf_cosetInvolution]

/-- Every `cosetInvolutionSubgroup k j` is nontrivial. -/
theorem cosetInvolutionSubgroup_ne_bot (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    cosetInvolutionSubgroup k j ≠ ⊥ := by
  intro hbot
  have hcard := natCard_cosetInvolutionSubgroup k j
  rw [hbot, Subgroup.card_bot] at hcard
  exact absurd hcard (by decide)

/-- No `cosetInvolutionSubgroup k j` contains the center $Z(SD_k)$. -/
theorem not_center_le_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    ¬ Subgroup.center (SemidihedralGroup k) ≤ cosetInvolutionSubgroup k j := by
  intro hle
  let z : SemidihedralGroup k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)))
  have hz_mem : z ∈ Subgroup.center (SemidihedralGroup k) := by
    rw [center_eq_zpowers]; exact Subgroup.mem_zpowers z
  rcases (mem_zpowers_of_sq_eq_one (cosetInvolution_sq k j) z).mp (hle hz_mem) with hz1 | hzc
  · have hl := congrArg (fun g : SemidihedralGroup k ↦ Multiplicative.toAdd g.left) hz1
    simp only [z, SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
      toAdd_one] at hl
    have hdvd : 2 ^ (k + 3) ∣ 2 ^ (k + 2) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hl)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  · have hr := congrArg SemidirectProduct.right hzc
    simp only [z, SemidirectProduct.right_inl, right_cosetInvolution] at hr
    exact absurd (Multiplicative.ofAdd.injective hr.symm) (by decide)

/-- The map `j ↦ cosetInvolutionSubgroup k j` is injective on `ZMod (2 ^ (k + 2))`. -/
theorem cosetInvolutionSubgroup_injective (k : ℕ) :
    Function.Injective (cosetInvolutionSubgroup k) := by
  intro j₁ j₂ h
  have hmem : cosetInvolution k j₁ ∈ cosetInvolutionSubgroup k j₂ := by
    rw [← h, cosetInvolutionSubgroup_def]; exact Subgroup.mem_zpowers _
  rcases (mem_zpowers_of_sq_eq_one (cosetInvolution_sq k j₂) _).mp hmem with h1 | heq
  · exact absurd h1 (cosetInvolution_ne_one k j₁)
  · exact cosetInvolution_injective k heq

/-- None of the $2^{k+2}$ non-central order-$2$ subgroups `cosetInvolutionSubgroup k j` is normal
in `SemidihedralGroup k`. -/
theorem not_normal_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    ¬ (cosetInvolutionSubgroup k j).Normal := by
  intro hnorm
  let a : SemidihedralGroup k :=
    SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ (k + 3))))
  let x := cosetInvolution k j
  have hconj_mem := hnorm.conj_mem x (Subgroup.mem_zpowers x) a
  have ha_inv : a⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-1 : ZMod (2 ^ (k + 3)))) :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  have hconj_eq : a * x * a⁻¹ =
      ⟨Multiplicative.ofAdd (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3))) + 2 -
        (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)), Multiplicative.ofAdd 1⟩ := by
    rw [ha_inv]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simp [a, x, cosetInvolution_def])
    simp only [a, x, cosetInvolution_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one, MulAut.one_apply,
      toAdd_mul, toAdd_ofAdd, SplitMetacyclicGroup.action_apply_toAdd, hcast1, zpow_one,
      val_scaleUnit]
    ring
  rcases (mem_zpowers_of_sq_eq_one (cosetInvolution_sq k j) (a * x * a⁻¹)).mp hconj_mem with
    h1 | hsame
  · rw [hconj_eq] at h1
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h1
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  · rw [hconj_eq] at hsame
    have hl := congrArg (fun g : SemidihedralGroup k ↦ Multiplicative.toAdd g.left) hsame
    simp only [left_cosetInvolution, toAdd_ofAdd] at hl
    have h2eq : ((2 : ℕ) : ZMod (2 ^ (k + 3))) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) := by
      push_cast; linear_combination hl
    have h4le : 4 ≤ 2 ^ (k + 2) :=
      (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
    have hval := congrArg ZMod.val h2eq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega

/-- Image of `cosetInvolutionSubgroup k j` under `SemidihedralGroup.toDihedralHom k`. -/
@[simp]
theorem map_toDihedralHom_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (cosetInvolutionSubgroup k j).map (toDihedralHom k) =
      Subgroup.zpowers (DihedralGroup.sr (-(2 * j))) := by
  rw [cosetInvolutionSubgroup_def, MonoidHom.map_zpowers, toDihedralHom_cosetInvolution]

/-- **Classification of non-central-containing subgroups of `SemidihedralGroup k`**: any subgroup
$H \le SD_k$ that does not contain $Z(SD_k)$ is either trivial or equals
`cosetInvolutionSubgroup k j` for some $j \in \mathbb{Z}/2^{k+2}\mathbb{Z}$. -/
theorem eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le {k : ℕ}
    {H : Subgroup (SemidihedralGroup k)} (hH : ¬ Subgroup.center (SemidihedralGroup k) ≤ H) :
    H = ⊥ ∨ ∃ j : ZMod (2 ^ (k + 2)), H = cosetInvolutionSubgroup k j := by
  let B := SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2 (scaleUnit k) (scaleUnit_sq k)
  have hHB : H ⊓ B = ⊥ := by
    by_contra hne
    obtain ⟨x, hxHB, hx_ord⟩ := exists_orderOf_eq_two_of_ne_bot (nat_card k) hne
    have hx_sq : x ^ 2 = 1 := by simpa only [hx_ord] using pow_orderOf_eq_one x
    have hx_ne1 : x ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hx_ord; exact absurd hx_ord (by decide)
    let i : ZMod (2 ^ (k + 3)) := Multiplicative.toAdd x.left
    have hx_inl : x = SemidirectProduct.inl (Multiplicative.ofAdd i) :=
      SemidirectProduct.ext (by simp [i]) hxHB.2
    rw [hx_inl, ← map_pow, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_injective.eq_iff,
      sq, ← ofAdd_add, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      add_eq_zero_iff_neg_eq, ZMod.neg_eq_self_iff] at hx_sq
    rcases hx_sq with hi0 | hiv
    · exact hx_ne1 (by rw [hx_inl, hi0, ofAdd_zero, map_one])
    · have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
      have hi_eq : i = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
        rw [← ZMod.natCast_zmod_val i, show i.val = 2 ^ (k + 2) by omega]; push_cast; rfl
      exact hH (by rw [center_eq_zpowers, Subgroup.zpowers_le, ← hi_eq, ← hx_inl]; exact hxHB.1)
  have hinj : Function.Injective (SemidirectProduct.rightHom.comp H.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨g, hg⟩ hker
    exact Subtype.ext (by have : g ∈ H ⊓ B := ⟨hg, hker⟩; rwa [hHB, Subgroup.mem_bot] at this)
  have hcard_le : Nat.card H ≤ 2 :=
    (Nat.card_le_card_of_injective _ hinj).trans
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have hcard_pos : 0 < Nat.card H := Nat.card_pos
  rcases (show Nat.card H = 1 ∨ Nat.card H = 2 by omega) with h1 | h2
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H h1)
  · right
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card h2)
    have hx_ord : orderOf (x : SemidihedralGroup k) = 2 := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hx, Subgroup.card_top, h2]
    have hx_ne1 : (x : SemidihedralGroup k) ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hx_ord; exact absurd hx_ord (by decide)
    have hx_right : (x : SemidihedralGroup k).right = Multiplicative.ofAdd 1 :=
      (Multiplicative.eq_one_or_eq_ofAdd_one _).resolve_left fun hr1 ↦ hx_ne1 (by
        have : (x : SemidihedralGroup k) ∈ H ⊓ B := ⟨x.property, hr1⟩; rwa [hHB, mem_bot] at this)
    let i : ZMod (2 ^ (k + 3)) := Multiplicative.toAdd (x : SemidihedralGroup k).left
    have hx_eq : (x : SemidihedralGroup k) = ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ :=
      SemidirectProduct.ext (by simp [i]) hx_right
    have hi_even : Even i.val := (Nat.even_or_odd i.val).resolve_right fun ho ↦ by
      have h4 := orderOf_coset_of_odd k ho; rw [← hx_eq, hx_ord] at h4; exact absurd h4 (by decide)
    let j : ZMod (2 ^ (k + 2)) := ((i.val / 2 : ℕ) : ZMod (2 ^ (k + 2)))
    have hj_val : j.val = i.val / 2 := by
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
      have := i.val_lt; exact ZMod.val_natCast_of_lt (by omega)
    have hx_ci : (x : SemidihedralGroup k) = cosetInvolution k j := by
      rw [hx_eq, cosetInvolution_def]
      refine SemidirectProduct.ext ?_ rfl
      congr 1; rw [hj_val, Nat.two_mul_div_two_of_even hi_even, ZMod.natCast_zmod_val]
    refine ⟨j, (Subgroup.eq_of_le_of_card_ge ?_
      (by rw [h2, natCard_cosetInvolutionSubgroup])).symm⟩
    rw [cosetInvolutionSubgroup_def, Subgroup.zpowers_le, ← hx_ci]; exact x.property

private lemma comap_toDihedralHom_center_le (k : ℕ)
    (K : Subgroup (DihedralGroup (2 ^ (k + 2)))) :
    Subgroup.center (SemidihedralGroup k) ≤ K.comap (toDihedralHom k) := by
  rw [← ker_toDihedralHom k]
  exact Subgroup.ker_le_comap (toDihedralHom k) K

/-- Explicit tripartite bijection classifying all subgroups of `SemidihedralGroup k`:
- `Sum.inl ()` corresponds to `⊥`,
- `Sum.inr (Sum.inl j)` corresponds to `cosetInvolutionSubgroup k j`,
- `Sum.inr (Sum.inr K)` corresponds to `K.comap (toDihedralHom k)` (the subgroups containing
  $Z(SD_k)$). -/
noncomputable def subgroupEquiv (k : ℕ) :
    Subgroup (SemidihedralGroup k) ≃
      Unit ⊕ ZMod (2 ^ (k + 2)) ⊕ Subgroup (DihedralGroup (2 ^ (k + 2))) := by
  classical
  exact
    { toFun := fun H ↦
        if hZ : Subgroup.center (SemidihedralGroup k) ≤ H then
          Sum.inr (Sum.inr (H.map (toDihedralHom k)))
        else if hbot : H = ⊥ then
          Sum.inl ()
        else
          Sum.inr (Sum.inl ((eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le hZ).resolve_left
            hbot).choose)
      invFun
        | Sum.inl () => ⊥
        | Sum.inr (Sum.inl j) => cosetInvolutionSubgroup k j
        | Sum.inr (Sum.inr K) => K.comap (toDihedralHom k)
      left_inv := fun H ↦ by
        by_cases hZ : Subgroup.center (SemidihedralGroup k) ≤ H
        · simp only [hZ, ↓reduceDIte]
          exact Subgroup.comap_map_eq_self ((ker_toDihedralHom k).trans_le hZ)
        · by_cases hbot : H = ⊥
          · subst hbot; simp only [hZ, ↓reduceDIte]
          · simp only [hZ, hbot, ↓reduceDIte]
            exact ((eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le hZ).resolve_left
              hbot).choose_spec.symm
      right_inv := by
        rintro (⟨⟩ | j | K)
        · have hnotZ : ¬ Subgroup.center (SemidihedralGroup k) ≤ ⊥ := fun hle ↦ by
            have hcard := natCard_center k
            rw [le_bot_iff.mp hle, Subgroup.card_bot] at hcard; exact absurd hcard (by decide)
          simp [hnotZ]
        · have hnotZ := not_center_le_cosetInvolutionSubgroup k j
          have hne := cosetInvolutionSubgroup_ne_bot k j
          simp only [hnotZ, hne, ↓reduceDIte]
          congr 2
          exact (cosetInvolutionSubgroup_injective k
            (((eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le hnotZ).resolve_left
              hne).choose_spec)).symm
        · simp only [comap_toDihedralHom_center_le k K, ↓reduceDIte]
          congr 2
          exact Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective k) K }

/-- `SemidihedralGroup.subgroupEquiv k` sends `⊥` to `Sum.inl ()`. -/
@[simp]
theorem subgroupEquiv_bot (k : ℕ) : subgroupEquiv k ⊥ = Sum.inl () :=
  (subgroupEquiv k).apply_symm_apply (Sum.inl ())

/-- `SemidihedralGroup.subgroupEquiv k` sends `cosetInvolutionSubgroup k j` to
`Sum.inr (Sum.inl j)`. -/
@[simp]
theorem subgroupEquiv_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    subgroupEquiv k (cosetInvolutionSubgroup k j) = Sum.inr (Sum.inl j) :=
  (subgroupEquiv k).apply_symm_apply (Sum.inr (Sum.inl j))

/-- On any subgroup $H \ge Z(SD_k)$, `SemidihedralGroup.subgroupEquiv k H` equals
`Sum.inr (Sum.inr (H.map (toDihedralHom k)))`. -/
theorem subgroupEquiv_of_center_le {k : ℕ} {H : Subgroup (SemidihedralGroup k)}
    (hZ : Subgroup.center (SemidihedralGroup k) ≤ H) :
    subgroupEquiv k H = Sum.inr (Sum.inr (H.map (toDihedralHom k))) := by
  dsimp only [subgroupEquiv]
  exact dite_eq_left hZ

/-- Inverse evaluation of `SemidihedralGroup.subgroupEquiv k` on `Sum.inl ()`. -/
@[simp]
theorem subgroupEquiv_symm_inl (k : ℕ) : (subgroupEquiv k).symm (Sum.inl ()) = ⊥ := by rfl

/-- Inverse evaluation of `SemidihedralGroup.subgroupEquiv k` on `Sum.inr (Sum.inl j)`. -/
@[simp]
theorem subgroupEquiv_symm_inr_inl (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    (subgroupEquiv k).symm (Sum.inr (Sum.inl j)) = cosetInvolutionSubgroup k j := by rfl

/-- Inverse evaluation of `SemidihedralGroup.subgroupEquiv k` on `Sum.inr (Sum.inr K)`. -/
@[simp]
theorem subgroupEquiv_symm_inr_inr (k : ℕ) (K : Subgroup (DihedralGroup (2 ^ (k + 2)))) :
    (subgroupEquiv k).symm (Sum.inr (Sum.inr K)) = K.comap (toDihedralHom k) := by rfl

/-- For every $k \in \mathbb{N}$,
$|\mathcal{L}(SD_k)| = 1 + 2^{k+2} + |\mathcal{L}(D_{2^{k+2}})|$. -/
theorem card_subgroups_eq_dihedral (k : ℕ) :
    Nat.card (Subgroup (SemidihedralGroup k)) =
      1 + 2 ^ (k + 2) + Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) := by
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero (k + 2) (by decide)⟩
  rw [Nat.card_congr (subgroupEquiv k), Nat.card_sum, Nat.card_sum, Nat.card_unique,
    Nat.card_zmod, add_assoc]

/-- Exact subgroup count of semidihedral $2$-groups: for every $k \in \mathbb{N}$
(order $2^{k+4}$), $|\mathcal{L}(SD_k)| = 3 \cdot 2^{k+2} + k + 3$. -/
theorem card_subgroups (k : ℕ) :
    Nat.card (Subgroup (SemidihedralGroup k)) = 3 * 2 ^ (k + 2) + k + 3 := by
  rw [card_subgroups_eq_dihedral, card_subgroups_dihedral_two_pow]
  have hpow : 2 ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
  omega

private lemma center_le_of_normal_ne_bot {k : ℕ} {H : Subgroup (SemidihedralGroup k)}
    (hN : H.Normal) (hne : H ≠ ⊥) : Subgroup.center (SemidihedralGroup k) ≤ H := by
  by_contra hnotZ
  rcases eq_bot_or_eq_cosetInvolutionSubgroup_of_not_center_le hnotZ with hbot | ⟨j, rfl⟩
  · exact hne hbot
  · exact not_normal_cosetInvolutionSubgroup k j hN

private lemma comap_toDihedralHom_ne_bot (k : ℕ)
    (K : Subgroup (DihedralGroup (2 ^ (k + 2)))) :
    K.comap (toDihedralHom k) ≠ ⊥ := by
  intro hbot
  have hZ := comap_toDihedralHom_center_le k K
  rw [hbot, le_bot_iff] at hZ
  have hcard := natCard_center k
  rw [hZ, Subgroup.card_bot] at hcard; exact absurd hcard (by decide)

/-- Explicit bijection between `Subgroup.normalSublattice (SemidihedralGroup k)` and
`Option (Subgroup.normalSublattice (DihedralGroup (2 ^ (k + 2))))`. -/
noncomputable def normalSublatticeEquivOptionDihedral (k : ℕ) :
    Subgroup.normalSublattice (SemidihedralGroup k) ≃
      Option (Subgroup.normalSublattice (DihedralGroup (2 ^ (k + 2)))) :=
  normalSublatticeEquivOptionOfSurjective (toDihedralHom k) (toDihedralHom_surjective k)
    (fun _ hN hne ↦ (ker_toDihedralHom k).trans_le (center_le_of_normal_ne_bot hN hne))
    (comap_toDihedralHom_ne_bot k)

/-- `SemidihedralGroup.normalSublatticeEquivOptionDihedral k` sends `⊥` to `none`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_bot (k : ℕ) :
    normalSublatticeEquivOptionDihedral k ⊥ = none := by
  dsimp only [normalSublatticeEquivOptionDihedral, normalSublatticeEquivOptionOfSurjective]
  exact dite_eq_left rfl

/-- On any nontrivial normal subgroup $N \neq \bot$ of `SemidihedralGroup k`,
`normalSublatticeEquivOptionDihedral k N` equals `some` of its dihedral quotient image. -/
theorem normalSublatticeEquivOptionDihedral_of_ne_bot {k : ℕ}
    {N : Subgroup.normalSublattice (SemidihedralGroup k)}
    (hN : (N : Subgroup (SemidihedralGroup k)) ≠ ⊥) :
    normalSublatticeEquivOptionDihedral k N =
      some ⟨(N : Subgroup (SemidihedralGroup k)).map (toDihedralHom k),
        Subgroup.mem_normalSublattice_iff.mpr
          (Subgroup.Normal.map (Subgroup.mem_normalSublattice_iff.mp N.property)
            (toDihedralHom k) (toDihedralHom_surjective k))⟩ := by
  dsimp only [normalSublatticeEquivOptionDihedral, normalSublatticeEquivOptionOfSurjective]
  exact dite_eq_right hN

/-- The inverse of `SemidihedralGroup.normalSublatticeEquivOptionDihedral k` sends `none` to
`⊥`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_symm_none (k : ℕ) :
    ((normalSublatticeEquivOptionDihedral k).symm none : Subgroup (SemidihedralGroup k)) = ⊥ := by
  rfl

/-- The inverse of `SemidihedralGroup.normalSublatticeEquivOptionDihedral k` sends `some K` to
the pullback of $K$ along `toDihedralHom k`. -/
@[simp]
theorem normalSublatticeEquivOptionDihedral_symm_some (k : ℕ)
    (K : Subgroup.normalSublattice (DihedralGroup (2 ^ (k + 2)))) :
    ((normalSublatticeEquivOptionDihedral k).symm (some K) : Subgroup (SemidihedralGroup k)) =
      (K : Subgroup (DihedralGroup (2 ^ (k + 2)))).comap (toDihedralHom k) := by rfl

/-- For every $k \in \mathbb{N}$,
$|\mathcal{N}(SD_k)| = 1 + |\mathcal{N}(D_{2^{k+2}})|$. -/
theorem card_normalSublattice_eq_succ_dihedral (k : ℕ) :
    Nat.card (Subgroup.normalSublattice (SemidihedralGroup k)) =
      1 + Nat.card (Subgroup.normalSublattice (DihedralGroup (2 ^ (k + 2)))) := by
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero (k + 2) (by decide)⟩
  rw [Nat.card_congr (normalSublatticeEquivOptionDihedral k), natCard_option]

/-- Exact normal-subgroup count of semidihedral $2$-groups: for every $k \in \mathbb{N}$
(order $2^{k+4}$), $|\mathcal{N}(SD_k)| = k + 7$. -/
theorem card_normalSublattice (k : ℕ) :
    Nat.card (Subgroup.normalSublattice (SemidihedralGroup k)) = k + 7 := by
  rw [card_normalSublattice_eq_succ_dihedral,
    DihedralGroup.card_normalSublattice_two_pow (by omega : 1 ≤ k + 2)]
  omega

/-- Two non-central order-$2$ subgroups `cosetInvolutionSubgroup k j₁` and
`cosetInvolutionSubgroup k j₂` permute if and only if $j_2 = j_1$ or $j_2 = j_1 + 2^{k+1}$ in
$\mathbb{Z}/2^{k+2}\mathbb{Z}$. -/
theorem arePermutable_cosetInvolutionSubgroup_iff (k : ℕ) (j₁ j₂ : ZMod (2 ^ (k + 2))) :
    Subgroup.ArePermutable (cosetInvolutionSubgroup k j₁) (cosetInvolutionSubgroup k j₂) ↔
      j₂ = j₁ ∨ j₂ = j₁ + ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) := by
  rw [cosetInvolutionSubgroup_def, cosetInvolutionSubgroup_def,
    arePermutable_zpowers_involution_iff
      (cosetInvolution_sq k j₁) (cosetInvolution_ne_one k j₁)
      (cosetInvolution_sq k j₂) (cosetInvolution_ne_one k j₂)]
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  have hmul_left : ∀ a b : ZMod (2 ^ (k + 2)),
      Multiplicative.toAdd (cosetInvolution k a * cosetInvolution k b).left =
        ((2 * a.val : ℕ) : ZMod (2 ^ (k + 3))) - ((2 * b.val : ℕ) : ZMod (2 ^ (k + 3))) := by
    intro a b
    simp only [cosetInvolution_def, SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
      SplitMetacyclicGroup.action_apply_toAdd, hcast1, zpow_one, val_scaleUnit]
    have hzero : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * ((2 * b.val : ℕ) : ZMod (2 ^ (k + 3))) =
        0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ← pow_succ,
        show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
          exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)), zero_mul]
    linear_combination hzero
  have hcomm_iff : Commute (cosetInvolution k j₁) (cosetInvolution k j₂) ↔ 2 * (j₂ - j₁) = 0 := by
    rw [Commute, SemiconjBy]
    have hEq_iff : cosetInvolution k j₁ * cosetInvolution k j₂ =
        cosetInvolution k j₂ * cosetInvolution k j₁ ↔
        Multiplicative.toAdd (cosetInvolution k j₁ * cosetInvolution k j₂).left =
          Multiplicative.toAdd (cosetInvolution k j₂ * cosetInvolution k j₁).left :=
      ⟨fun h ↦ congrArg (fun g : SemidihedralGroup k ↦ Multiplicative.toAdd g.left) h,
        fun hl ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective hl)
          (by simp [cosetInvolution_def, SemidirectProduct.mul_right])⟩
    rw [hEq_iff, hmul_left j₁ j₂, hmul_left j₂ j₁]
    have h4 : (((2 * j₁.val : ℕ) : ZMod (2 ^ (k + 3))) -
          ((2 * j₂.val : ℕ) : ZMod (2 ^ (k + 3))) =
        ((2 * j₂.val : ℕ) : ZMod (2 ^ (k + 3))) -
          ((2 * j₁.val : ℕ) : ZMod (2 ^ (k + 3)))) ↔
        ((4 * ((j₂.val : ℤ) - (j₁.val : ℤ)) : ℤ) : ZMod (2 ^ (k + 3))) = 0 :=
      ⟨fun h ↦ by push_cast at h ⊢; linear_combination -h,
        fun h ↦ by push_cast at h ⊢; linear_combination -h⟩
    rw [h4, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2_eq : 2 * (j₂ - j₁) =
        ((2 * ((j₂.val : ℤ) - (j₁.val : ℤ)) : ℤ) : ZMod (2 ^ (k + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h2_eq, ZMod.intCast_zmod_eq_zero_iff_dvd,
      show ((2 ^ (k + 3) : ℕ) : ℤ) = 2 * ((2 ^ (k + 2) : ℕ) : ℤ) by rw [pow_succ']; push_cast; rfl,
      show (4 : ℤ) * ((j₂.val : ℤ) - (j₁.val : ℤ)) =
        2 * (2 * ((j₂.val : ℤ) - (j₁.val : ℤ))) by ring]
    exact mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)
  rw [hcomm_iff]
  have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
  have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  rw [two_mul, add_eq_zero_iff_neg_eq, ZMod.neg_eq_self_iff]
  refine or_congr sub_eq_zero ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : j₂ - j₁ = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) := by
      rw [← ZMod.natCast_zmod_val (j₂ - j₁), show (j₂ - j₁).val = 2 ^ (k + 1) by omega]
    exact eq_add_of_sub_eq' hsub
  · rw [h, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt, hpow]

/-- A non-central order-$2$ subgroup `cosetInvolutionSubgroup k j` permutes with a pullback
subgroup `K.comap (toDihedralHom k)` if and only if $\langle sr_{-2j} \rangle$ permutes with $K$
in `DihedralGroup (2 ^ (k + 2))`. -/
theorem arePermutable_cosetInvolutionSubgroup_comap_iff (k : ℕ) (j : ZMod (2 ^ (k + 2)))
    (K : Subgroup (DihedralGroup (2 ^ (k + 2)))) :
    Subgroup.ArePermutable (cosetInvolutionSubgroup k j) (K.comap (toDihedralHom k)) ↔
      Subgroup.ArePermutable (Subgroup.zpowers (DihedralGroup.sr (-(2 * j)))) K := by
  rw [← arePermutable_map_iff_of_ker_le (toDihedralHom_surjective k)
    (Subgroup.ker_le_comap (toDihedralHom k) K),
    map_toDihedralHom_cosetInvolutionSubgroup,
    Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective k) K]

/-- The trivial subgroup `⊥` of `SemidihedralGroup k` permutes with all $3 \cdot 2^{k+2} + k + 3$
subgroups. -/
theorem natCard_permutableSubgroupSet_bot (k : ℕ) :
    Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k) ⊥) = 3 * 2 ^ (k + 2) + k + 3 := by
  have huniv : Group.permutableSubgroupSet (SemidihedralGroup k) ⊥ = Set.univ := by ext K; simp
  rw [huniv, Nat.card_congr (Equiv.Set.univ _), card_subgroups]

private lemma natCard_permutableSubgroupSet_split (k : ℕ) (H : Subgroup (SemidihedralGroup k)) :
    Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k) H) =
      1 +
        Nat.card {j : ZMod (2 ^ (k + 2)) //
          Subgroup.ArePermutable H (cosetInvolutionSubgroup k j)} +
        Nat.card {K : Subgroup (DihedralGroup (2 ^ (k + 2))) //
          Subgroup.ArePermutable H (K.comap (toDihedralHom k))} := by
  let P : Unit ⊕ ZMod (2 ^ (k + 2)) ⊕ Subgroup (DihedralGroup (2 ^ (k + 2))) → Prop :=
    fun s ↦ Subgroup.ArePermutable H ((subgroupEquiv k).symm s)
  let e1 : Group.permutableSubgroupSet (SemidihedralGroup k) H ≃ {s // P s} :=
    Equiv.subtypeEquiv (subgroupEquiv k) (fun M ↦ by simp [P])
  let e2 := (subtypeSumEquiv P).trans (Equiv.sumCongr (Equiv.refl _) (subtypeSumEquiv _))
  rw [Nat.card_congr (e1.trans e2), Nat.card_sum, Nat.card_sum]
  have hU : Unique {u : Unit // P (Sum.inl u)} :=
    ⟨⟨⟨(), Subgroup.arePermutable_bot_right H⟩⟩, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
  rw [Nat.card_unique, add_assoc]
  simp only [P, subgroupEquiv_symm_inr_inl, subgroupEquiv_symm_inr_inr]

/-- Every non-central order-$2$ subgroup `cosetInvolutionSubgroup k j` of `SemidihedralGroup k`
permutes with exactly $3k + 11$ subgroups of `SemidihedralGroup k` ($1$ trivial subgroup, $2$
non-central order-$2$ subgroups, and $3k + 8$ subgroups containing $Z(SD_k)$). -/
theorem natCard_permutableSubgroupSet_cosetInvolutionSubgroup (k : ℕ) (j : ZMod (2 ^ (k + 2))) :
    Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k) (cosetInvolutionSubgroup k j)) =
      3 * k + 11 := by
  rw [natCard_permutableSubgroupSet_split]
  have hPair :
      Nat.card {j' : ZMod (2 ^ (k + 2)) //
        Subgroup.ArePermutable (cosetInvolutionSubgroup k j) (cosetInvolutionSubgroup k j')} =
        2 := by
    have hne : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) ≠ 0 := fun h0 ↦ by
      have hle : 2 ^ (k + 2) ≤ 2 ^ (k + 1) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero (k + 1) (by decide)))
          ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hlt : 2 ^ (k + 1) < 2 ^ (k + 2) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (k + 1))
      omega
    have hne' : j + ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) ≠ j := fun heq ↦
      hne (by simpa using congrArg (· - j) heq)
    exact natCard_eq_two_of_iff_or hne' (arePermutable_cosetInvolutionSubgroup_iff k j)
  have hDihed :
      Nat.card {K : Subgroup (DihedralGroup (2 ^ (k + 2))) //
        Subgroup.ArePermutable (cosetInvolutionSubgroup k j) (K.comap (toDihedralHom k))} =
        3 * (k + 2) + 2 := by
    rw [← natCard_permutableSubgroupSet_dihedral_sr (k + 2) (-(2 * j))]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦
      arePermutable_cosetInvolutionSubgroup_comap_iff k j K)
  rw [hPair, hDihed]
  omega

/-- Fiberwise permutable-partner count for a subgroup `K.comap (toDihedralHom k)` containing
$Z(SD_k)$. -/
theorem natCard_permutableSubgroupSet_comap (k : ℕ)
    (K : Subgroup (DihedralGroup (2 ^ (k + 2)))) :
    Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k) (K.comap (toDihedralHom k))) =
      1 +
        Nat.card {j : ZMod (2 ^ (k + 2)) //
          Subgroup.ArePermutable (Subgroup.zpowers (DihedralGroup.sr (-(2 * j)))) K} +
        Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ (k + 2))) K) := by
  rw [natCard_permutableSubgroupSet_split]
  congr 1
  · congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦
      ⟨fun h ↦ (arePermutable_cosetInvolutionSubgroup_comap_iff k j K).mp h.symm,
        fun h ↦ ((arePermutable_cosetInvolutionSubgroup_comap_iff k j K).mpr h).symm⟩)
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun K' ↦
      Subgroup.arePermutable_comap_iff_of_surjective (toDihedralHom_surjective k))

/-- Exact permutable-pair reduction from `SemidihedralGroup k` to `DihedralGroup (2 ^ (k + 2))`
(retaining $|\mathcal{L}(D_{2^{k+2}})|$ explicitly). -/
theorem natCard_permutablePairs_eq_dihedral (k : ℕ) :
    Nat.card {p : Subgroup (SemidihedralGroup k) × Subgroup (SemidihedralGroup k) //
        Subgroup.ArePermutable p.1 p.2} =
      Nat.card {p : Subgroup (DihedralGroup (2 ^ (k + 2))) ×
          Subgroup (DihedralGroup (2 ^ (k + 2))) // Subgroup.ArePermutable p.1 p.2} +
        2 * Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) + 1 +
        (6 * k + 20) * 2 ^ (k + 2) := by
  classical
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero (k + 2) (by decide)⟩
  let _ : Fintype (Subgroup (SemidihedralGroup k)) := Fintype.ofFinite _
  let _ : Fintype (Subgroup (DihedralGroup (2 ^ (k + 2)))) := Fintype.ofFinite _
  rw [natCard_permutablePairs_eq_sum, natCard_permutablePairs_eq_sum,
    Fintype.sum_equiv (subgroupEquiv k) _
      (fun s ↦ Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k)
        ((subgroupEquiv k).symm s)))
      (fun H ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    show (default : Unit) = () from rfl]
  simp only [subgroupEquiv_symm_inl, subgroupEquiv_symm_inr_inl, subgroupEquiv_symm_inr_inr,
    natCard_permutableSubgroupSet_cosetInvolutionSubgroup, natCard_permutableSubgroupSet_comap]
  have hbot : Nat.card (Group.permutableSubgroupSet (SemidihedralGroup k) ⊥) =
      1 + 2 ^ (k + 2) + Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) := by
    rw [natCard_permutableSubgroupSet_bot, card_subgroups_dihedral_two_pow]
    have hpow : 2 ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
    omega
  have hsum_coset : ∑ _j : ZMod (2 ^ (k + 2)), (3 * k + 11) = 2 ^ (k + 2) * (3 * k + 11) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hsum_cross :
      ∑ K : Subgroup (DihedralGroup (2 ^ (k + 2))),
          Nat.card {j : ZMod (2 ^ (k + 2)) //
            Subgroup.ArePermutable (Subgroup.zpowers (DihedralGroup.sr (-(2 * j)))) K} =
        2 ^ (k + 2) * (3 * k + 8) := by
    rw [sum_natCard_fiber_comm]
    have hterm : ∀ j : ZMod (2 ^ (k + 2)),
        Nat.card {K : Subgroup (DihedralGroup (2 ^ (k + 2))) //
          Subgroup.ArePermutable (Subgroup.zpowers (DihedralGroup.sr (-(2 * j)))) K} =
          3 * (k + 2) + 2 :=
      fun j ↦ natCard_permutableSubgroupSet_dihedral_sr (k + 2) (-(2 * j))
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
  rw [hbot, hsum_coset, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_cross,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  ring

/-- Exact permutable-pair reduction from `SemidihedralGroup k` to `DihedralGroup (2 ^ (k + 2))`:
$|\mathcal{P}(SD_k)| = |\mathcal{P}(D_{2^{k+2}})| + (6k + 24) \cdot 2^{k+2} + 2k + 5$. -/
theorem natCard_permutablePairs (k : ℕ) :
    Nat.card {p : Subgroup (SemidihedralGroup k) × Subgroup (SemidihedralGroup k) //
        Subgroup.ArePermutable p.1 p.2} =
      Nat.card {p : Subgroup (DihedralGroup (2 ^ (k + 2))) ×
          Subgroup (DihedralGroup (2 ^ (k + 2))) // Subgroup.ArePermutable p.1 p.2} +
        (6 * k + 24) * 2 ^ (k + 2) + 2 * k + 5 := by
  rw [natCard_permutablePairs_eq_dihedral, card_subgroups_dihedral_two_pow]
  have hpow : 2 ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
  rw [hpow]; ring

/-- **Subgroup commutativity degree reduction for semidihedral $2$-groups**:
$sd(SD_k)$ expressed in terms of $sd(D_{2^{k+2}})$ and $|\mathcal{L}(D_{2^{k+2}})|$. -/
theorem subgroupCommutativityDegree_eq (k : ℕ) :
    Group.subgroupCommutativityDegree (SemidihedralGroup k) =
      (Group.subgroupCommutativityDegree (DihedralGroup (2 ^ (k + 2))) *
          (Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) : ℚ) ^ 2 +
        (6 * (k : ℚ) + 24) * (2 : ℚ) ^ (k + 2) + 2 * (k : ℚ) + 5) /
        (3 * (2 : ℚ) ^ (k + 2) + (k : ℚ) + 3) ^ 2 := by
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero (k + 2) (by decide)⟩
  rw [Group.subgroupCommutativityDegree_def, Group.subgroupCommutativityDegree_def,
    natCard_permutablePairs, card_subgroups]
  have hD_ne : (Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (Subgroup (DihedralGroup (2 ^ (k + 2)))) := Nat.card_pos
    positivity
  push_cast
  field_simp [hD_ne]

end SemidihedralGroup

end
