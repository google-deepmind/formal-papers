/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Dihedral Group Embeddings, Index-`2` Recognition, and Cayley's Odd-Index-`2` Lemma

This module provides reusable finite group-theoretic tools centered on dihedral groups and
index-`2` subgroups:

1. **Dihedral embeddings and index-`2` recognition**: divisibility embeddings
   $\mathrm{DihedralGroup}(m) \hookrightarrow \mathrm{DihedralGroup}(n)$ for $m \mid n$,
   embeddings of finite cyclic groups of order dividing $n$ and groups of order $2$ into
   $\mathrm{DihedralGroup}(n)$, and recognition of $\mathrm{DihedralGroup}(\lvert C \rvert)$
   from an index-$2$ cyclic subgroup $C \le G$ inverted by an outer involution.
2. **Cayley's odd-index-`2` normal subgroup lemma**: every finite group of order $2m$ with $m$
   odd admits a normal subgroup of index $2$ and cardinality $m$ via the sign of the left regular
   permutation representation at an element of order $2$.

## Main declarations

* `DihedralGroup.embedOfDvd`, `DihedralGroup.embedOfDvd_def`, `DihedralGroup.embedOfDvd_r`,
  `DihedralGroup.embedOfDvd_sr`, `DihedralGroup.embedOfDvd_injective`.
* `DihedralGroup.exists_subgroup_mulEquiv_of_isCyclic_dvd`,
  `DihedralGroup.exists_subgroup_mulEquiv_of_card_eq_two`,
  `DihedralGroup.exists_subgroup_mulEquiv_of_mulEquiv_dvd`,
  `DihedralGroup.mulEquiv_of_index_two_isCyclic`.
* `Subgroup.exists_normal_index_two_of_natCard_eq_two_mul_odd`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-! ### 1. Dihedral group embeddings and index-`2` recognition -/

namespace DihedralGroup

section EmbeddingsAndRecognition

private lemma zmod_scale_add {m n : ℕ} [NeZero m] (h : m ∣ n) (i j : ZMod m) :
    (((n / m) * (i + j).val : ℕ) : ZMod n) =
      (((n / m) * i.val : ℕ) : ZMod n) + (((n / m) * j.val : ℕ) : ZMod n) := by
  have hmk : (n / m) * m = n := Nat.div_mul_cancel h
  have hdiv : i.val + j.val = m * ((i.val + j.val) / m) + (i + j).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod (i.val + j.val) m).symm
  have hmul : (n / m) * (i.val + j.val) =
      n * ((i.val + j.val) / m) + (n / m) * (i + j).val := by
    calc (n / m) * (i.val + j.val)
        = (n / m) * (m * ((i.val + j.val) / m) + (i + j).val) := by nth_rw 1 [hdiv]
      _ = ((n / m) * m) * ((i.val + j.val) / m) + (n / m) * (i + j).val := by ring
      _ = n * ((i.val + j.val) / m) + (n / m) * (i + j).val := by rw [hmk]
  have hcast := congrArg (Nat.cast (R := ZMod n)) hmul
  push_cast at hcast ⊢
  rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
  rw [← hcast, mul_add]

private lemma zmod_scale_sub {m n : ℕ} [NeZero m] (h : m ∣ n) (i j : ZMod m) :
    (((n / m) * (j - i).val : ℕ) : ZMod n) =
      (((n / m) * j.val : ℕ) : ZMod n) - (((n / m) * i.val : ℕ) : ZMod n) := by
  apply eq_sub_of_add_eq
  rw [← zmod_scale_add h (j - i) i, sub_add_cancel]

private lemma zmod_scale_injective {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    Function.Injective (fun i : ZMod m ↦ (((n / m) * i.val : ℕ) : ZMod n)) := by
  intro i j hij
  dsimp only at hij
  have hsub : (((n / m) * (i - j).val : ℕ) : ZMod n) = 0 := by
    rw [zmod_scale_sub h j i, hij, sub_self]
  have hmk : (n / m) * m = n := Nat.div_mul_cancel h
  have hk_pos : 0 < n / m := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, zero_mul] at hmk; exact (NeZero.ne n) hmk.symm
  have hlt : (n / m) * (i - j).val < n :=
    (Nat.mul_lt_mul_of_pos_left (i - j).val_lt hk_pos).trans_eq hmk
  have hval := congrArg ZMod.val hsub
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  have h0 : (i - j).val = 0 := (Nat.mul_eq_zero.mp hval).resolve_left hk_pos.ne'
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (i - j)).mp h0)

/-- Canonical group homomorphism `DihedralGroup m →* DihedralGroup n` associated to `m ∣ n`,
rescaling rotation and reflection indices by `n / m`. -/
def embedOfDvd {m n : ℕ} [NeZero m] (h : m ∣ n) :
    DihedralGroup m →* DihedralGroup n where
  toFun x := match x with
    | r i => r (((n / m) * i.val : ℕ) : ZMod n)
    | sr i => sr (((n / m) * i.val : ℕ) : ZMod n)
  map_one' := by
    change r (((n / m) * (0 : ZMod m).val : ℕ) : ZMod n) = 1
    rw [one_def]
    simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact congrArg r (zmod_scale_add h i j)
    · exact congrArg sr (zmod_scale_sub h i j)
    · exact congrArg sr (zmod_scale_add h i j)
    · exact congrArg r (zmod_scale_sub h i j)

/-- Definitional characterization of `DihedralGroup.embedOfDvd` on rotations and reflections. -/
theorem embedOfDvd_def {m n : ℕ} [NeZero m] (h : m ∣ n) (x : DihedralGroup m) :
    embedOfDvd h x = match x with
      | r i => r (((n / m) * i.val : ℕ) : ZMod n)
      | sr i => sr (((n / m) * i.val : ℕ) : ZMod n) := by
  rw [embedOfDvd]; rfl

@[simp, grind =]
theorem embedOfDvd_r {m n : ℕ} [NeZero m] (h : m ∣ n) (i : ZMod m) :
    embedOfDvd h (r i) = r (((n / m) * i.val : ℕ) : ZMod n) := by
  rw [embedOfDvd_def]

@[simp, grind =]
theorem embedOfDvd_sr {m n : ℕ} [NeZero m] (h : m ∣ n) (i : ZMod m) :
    embedOfDvd h (sr i) = sr (((n / m) * i.val : ℕ) : ZMod n) := by
  rw [embedOfDvd_def]

/-- The divisibility homomorphism `DihedralGroup.embedOfDvd h` is injective. -/
theorem embedOfDvd_injective {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    Function.Injective (embedOfDvd h) := by
  rintro (i | i) (j | j) hEq
  · rw [embedOfDvd_r, embedOfDvd_r] at hEq
    exact congrArg r (zmod_scale_injective h (r.inj hEq))
  · rw [embedOfDvd_r, embedOfDvd_sr] at hEq; cases hEq
  · rw [embedOfDvd_sr, embedOfDvd_r] at hEq; cases hEq
  · rw [embedOfDvd_sr, embedOfDvd_sr] at hEq
    exact congrArg sr (zmod_scale_injective h (sr.inj hEq))

/-- Every finite cyclic group `G` of cardinality dividing `n` (`n ≠ 0`) is isomorphic to a
subgroup of `DihedralGroup n`. -/
theorem exists_subgroup_mulEquiv_of_isCyclic_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} [NeZero n] (hdvd : Nat.card G ∣ n) :
    ∃ K : Subgroup (DihedralGroup n), Nonempty (G ≃* K) := by
  have hm : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let x : DihedralGroup n := embedOfDvd hdvd (r (1 : ZMod (Nat.card G)))
  have hx_ord : orderOf x = Nat.card G := by
    dsimp only [x]
    rw [orderOf_injective (embedOfDvd hdvd) (embedOfDvd_injective hdvd), orderOf_r_one]
  refine ⟨Subgroup.zpowers x, ⟨mulEquivOfCyclicCardEq ?_⟩⟩
  rw [Nat.card_zpowers, hx_ord]

/-- Every group `G` of cardinality `2` is isomorphic to the reflection subgroup generated by
`sr 0` in `DihedralGroup n` for any `n : ℕ`. -/
theorem exists_subgroup_mulEquiv_of_card_eq_two {G : Type*} [Group G]
    (h2 : Nat.card G = 2) (n : ℕ) :
    ∃ K : Subgroup (DihedralGroup n), Nonempty (G ≃* K) := by
  have hcyc : IsCyclic G := isCyclic_of_prime_card h2
  refine ⟨Subgroup.zpowers (sr (0 : ZMod n)), ⟨mulEquivOfCyclicCardEq ?_⟩⟩
  rw [Nat.card_zpowers, orderOf_sr, h2]

/-- If `G ≃* DihedralGroup m` and `m ∣ n` (`m, n ≠ 0`), then `G` is isomorphic to a subgroup of
`DihedralGroup n`. -/
theorem exists_subgroup_mulEquiv_of_mulEquiv_dvd {G : Type*} [Group G]
    {m n : ℕ} [NeZero m] [NeZero n] (he : Nonempty (G ≃* DihedralGroup m)) (hdvd : m ∣ n) :
    ∃ K : Subgroup (DihedralGroup n), Nonempty (G ≃* K) := by
  obtain ⟨e⟩ := he
  exact ⟨(embedOfDvd hdvd).range,
    ⟨e.trans (mulEquivRangeOfInjective (embedOfDvd hdvd) (embedOfDvd_injective hdvd))⟩⟩

/-- **Dihedral recognition from an index-`2` cyclic subgroup.** If `C ≤ G` is a cyclic subgroup of
index `2` in a finite group `G` and `τ ∉ C` satisfies `τ ^ 2 = 1` and conjugates every `c ∈ C` to
`c⁻¹`, then `G ≃* DihedralGroup (Nat.card C)`. -/
theorem mulEquiv_of_index_two_isCyclic {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} [IsCyclic C] (hidx : C.index = 2) {τ : G} (hτC : τ ∉ C)
    (hτ2 : τ ^ 2 = 1) (hconj : ∀ c ∈ C, τ * c * τ⁻¹ = c⁻¹) :
    Nonempty (G ≃* DihedralGroup (Nat.card C)) := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  set g : G := g₀.val
  have hg_ord : orderOf g = Nat.card C := by rw [← hg₀, Subgroup.orderOf_coe]
  have hs : τ * τ = 1 := by rwa [← sq]
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hs
  have ht : (τ * g) * (τ * g) = 1 := by
    calc (τ * g) * (τ * g) = (τ * g * τ⁻¹) * g := by rw [hτ_inv]; group
      _ = g⁻¹ * g := by rw [hconj g g₀.property]
      _ = 1 := inv_mul_cancel g
  have hs1 : τ ≠ 1 := fun h1 ↦ hτC (h1 ▸ C.one_mem)
  have ht1 : τ * g ≠ 1 := fun h1 ↦ hτC ((eq_inv_of_mul_eq_one_left h1) ▸ C.inv_mem g₀.property)
  have hst : τ * (τ * g) = g := by rw [← mul_assoc, hs, one_mul]
  have hst_ord : orderOf (τ * (τ * g)) = Nat.card C := by rw [hst, hg_ord]
  have hgen : Subgroup.closure ({τ, τ * g} : Set G) = ⊤ := by
    set K := Subgroup.closure ({τ, τ * g} : Set G)
    have hτK : τ ∈ K := Subgroup.subset_closure (by simp)
    have hgK : g ∈ K := hst ▸ K.mul_mem hτK (Subgroup.subset_closure (by simp))
    have hCK : C ≤ K := by
      have hzC : Subgroup.zpowers g₀ = ⊤ :=
        Subgroup.eq_of_le_of_card_ge le_top (by rw [Nat.card_zpowers, hg₀, Subgroup.card_top])
      intro x hx
      have hxz : (⟨x, hx⟩ : C) ∈ Subgroup.zpowers g₀ := by rw [hzC]; trivial
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hxz
      have hxe : x = g ^ z := (congrArg Subtype.val hz).symm
      rw [hxe]
      exact K.zpow_mem hgK z
    have hcard_G : Nat.card G = 2 * Nat.card C := by
      have hm := C.card_mul_index; rw [hidx] at hm; omega
    have hpos : 0 < Nat.card C := Nat.card_pos
    have hlt_card : Nat.card C < Nat.card K := by
      have hne : C.subgroupOf K ≠ ⊤ := fun htop ↦
        hτC (show (⟨τ, hτK⟩ : K) ∈ C.subgroupOf K by rw [htop]; trivial)
      have hidx_gt : 1 < (C.subgroupOf K).index := by
        have h0 : (C.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have h1 : (C.subgroupOf K).index ≠ 1 := mt Subgroup.index_eq_one.mp hne
        omega
      have hm := (C.subgroupOf K).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCK).toEquiv] at hm
      nlinarith
    obtain ⟨c, hc⟩ := hcard_G ▸ K.card_subgroup_dvd_card
    have hc1 : c = 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [mul_zero] at hc; omega
      · have hpos_c : 1 ≤ c := Nat.pos_of_ne_zero hc0
        nlinarith
    rw [hc1, mul_one] at hc
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard_G, hc])
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hst_ord hgen).symm⟩

end EmbeddingsAndRecognition

end DihedralGroup

/-! ### 2. Cayley's odd-index-`2` normal subgroup lemma -/

namespace Subgroup

section CayleyOddIndexTwo

/-- **Cayley's odd-index-`2` normal subgroup lemma.** Every finite group `G` of cardinality `2 * m`
with `m` odd contains a normal subgroup `N` of index `2` and cardinality `m`. -/
theorem exists_normal_index_two_of_natCard_eq_two_mul_odd {G : Type*} [Group G] [Finite G]
    {m : ℕ} (hm : Odd m) (hcard : Nat.card G = 2 * m) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = 2 ∧ Nat.card N = m := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 ⟨m, hcard⟩
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ht_ord; omega
  have ht_sq : t ^ 2 = 1 := by rw [← ht_ord, pow_orderOf_eq_one]
  let φ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  let σ : Equiv.Perm G := MulAction.toPermHom G G t
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; rw [← map_pow, ht_sq, map_one]
  have hσ_fp : Fintype.card (Function.fixedPoints σ) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ ↦
      ht_ne1 (mul_right_cancel ((hx : t * x = x).trans (one_mul x).symm))⟩
  have hφt : φ t = -1 := by
    change Equiv.Perm.sign σ = -1
    rw [Equiv.Perm.sign_of_pow_two_eq_one hσ_sq, hσ_fp, Nat.sub_zero,
      ← Nat.card_eq_fintype_card, hcard, Nat.mul_div_right m zero_lt_two, hm.neg_one_pow]
  have hsurj : Function.Surjective φ := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨t, hφt⟩
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  refine ⟨φ.ker, φ.normal_ker, hidx, ?_⟩
  have hmul := φ.ker.card_mul_index
  rw [hidx, hcard] at hmul; omega

end CayleyOddIndexTwo

end Subgroup

end
