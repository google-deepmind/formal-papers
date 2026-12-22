module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.Index

import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.GroupTheory.Index.Basic

/-!
# Coprime Subgroup Indices, Coset Product Decompositions, Normalized Joins, and Prime Parts

This module develops arithmetic divisibility, coprimality, product-set decomposition,
normalized-join modularity, and prime-part preservation laws for subgroup indices
(`Subgroup.index`) and relative indices (`Subgroup.relIndex`), together with their additive
counterparts (`AddSubgroup.index`, `AddSubgroup.relIndex`). Because `Subgroup.index` and
`Subgroup.relIndex` take the value `0` on infinite coset spaces, all coprimality, normalized-join,
and prime-part statements are proved unconditionally in `ℕ` without ambient finiteness assumptions
where mathematically valid, and with sharp `FiniteIndex` hypotheses for the coset product-set
equivalences.

## Main declarations

- `Subgroup.lcm_index_dvd_index_inf`, `AddSubgroup.lcm_index_dvd_index_inf`:
  `Nat.lcm H.index K.index ∣ (H ⊓ K).index` unconditionally.
- `Subgroup.lcm_relIndex_dvd_relIndex_inf`, `AddSubgroup.lcm_relIndex_dvd_relIndex_inf`:
  `Nat.lcm (H.relIndex L) (K.relIndex L) ∣ (H ⊓ K).relIndex L` unconditionally.
- `Subgroup.lcm_index_le_index_inf`, `AddSubgroup.lcm_index_le_index_inf`:
  `Nat.lcm H.index K.index ≤ (H ⊓ K).index` for finite-index subgroups `H` and `K`.
- `Subgroup.index_inf_eq_mul_of_coprime`, `AddSubgroup.index_inf_eq_mul_of_coprime`:
  `(H ⊓ K).index = H.index * K.index` unconditionally when `H.index.Coprime K.index`.
- `Subgroup.relIndex_eq_index_of_coprime`, `AddSubgroup.relIndex_eq_index_of_coprime`:
  `H.relIndex K = H.index` unconditionally when `H.index.Coprime K.index`.
- `Subgroup.relIndex_inf_eq_mul_of_coprime`, `AddSubgroup.relIndex_inf_eq_mul_of_coprime`:
  `(H ⊓ K).relIndex L = H.relIndex L * K.relIndex L` when `(H.relIndex L).Coprime (K.relIndex L)`.
- `Subgroup.relIndex_inf_right_eq_of_coprime`, `AddSubgroup.relIndex_inf_right_eq_of_coprime`:
  `H.relIndex (K ⊓ L) = H.relIndex L` when `(H.relIndex L).Coprime (K.relIndex L)`.
- `Subgroup.right_mul_coe_eq_univ_iff_relIndex_eq_index`,
  `AddSubgroup.right_add_coe_eq_univ_iff_relIndex_eq_index`,
  `Subgroup.mul_coe_eq_univ_iff_relIndex_eq_index`,
  `AddSubgroup.add_coe_eq_univ_iff_relIndex_eq_index`:
  characterizations of `(K : Set G) * (H : Set G) = Set.univ` and
  `(H : Set G) * (K : Set G) = Set.univ` by `H.relIndex K = H.index` under `[H.FiniteIndex]`.
- `Subgroup.index_inf_eq_mul_iff_mul_coe_eq_univ`,
  `AddSubgroup.index_inf_eq_mul_iff_add_coe_eq_univ`:
  `(H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ` for finite-index
  subgroups `H` and `K`.
- `Subgroup.mul_coe_eq_univ_of_coprime_index`, `AddSubgroup.add_coe_eq_univ_of_coprime_index`,
  `Subgroup.sup_eq_top_of_coprime_index`, `AddSubgroup.sup_eq_top_of_coprime_index`,
  `Subgroup.codisjoint_of_coprime_index`, `AddSubgroup.codisjoint_of_coprime_index`:
  coprime indices force `(H : Set G) * (K : Set G) = Set.univ`, `H ⊔ K = ⊤`, and `Codisjoint H K`
  (dual to `Subgroup.disjoint_of_coprime_natCard`).
- `Subgroup.relIndex_mul_index_sup_of_le_normalizer`,
  `AddSubgroup.relIndex_mul_index_sup_of_le_normalizer`,
  `Subgroup.index_inf_mul_index_sup_of_le_normalizer`,
  `AddSubgroup.index_inf_mul_index_sup_of_le_normalizer`,
  `Subgroup.index_inf_mul_index_sup_of_normal`,
  `AddSubgroup.index_inf_mul_index_sup_of_normal`:
  unconditional modular index identities across a join when `H ≤ normalizer N` or `[N.Normal]`.
- `Subgroup.ordProj_natCard_eq_of_not_dvd_index`,
  `Subgroup.ordProj_index_eq_of_not_dvd_relIndex`:
  dual `p`-part (`ordProj[p]`) preservation for subgroup orders and indices, complementing
  `Subgroup.ordProj_index_eq_ordProj_natCard` from `TauCeti.GroupTheory.Index.PrimePart`.
- `AddSubgroup.int_coprime_zmultiples_index_witness`,
  `AddSubgroup.int_noncoprime_zmultiples_index_witness`:
  concrete non-vacuity and sharpness witnesses on `ℤ`.

## References

* Nir Lazarovich, *Finite index rigidity of hyperbolic groups*, arXiv:2302.04484 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Subgroup

section LcmAndCoprime

variable {G : Type*} [Group G]

/-- For any subgroups `H, K, L ≤ G`, the least common multiple of the relative indices of `H` and
`K` in `L` divides the relative index of `H ⊓ K` in `L`. No finiteness assumption is required. -/
@[to_additive /-- For any additive subgroups `H, K, L ≤ G`, the least common multiple of the
relative indices of `H` and `K` in `L` divides the relative index of `H ⊓ K` in `L`. No finiteness
assumption is required. -/]
theorem lcm_relIndex_dvd_relIndex_inf (H K L : Subgroup G) :
    Nat.lcm (H.relIndex L) (K.relIndex L) ∣ (H ⊓ K).relIndex L :=
  Nat.lcm_dvd (relIndex_dvd_of_le_left L inf_le_left) (relIndex_dvd_of_le_left L inf_le_right)

/-- For any subgroups `H, K ≤ G`, the least common multiple of `H.index` and `K.index` divides
`(H ⊓ K).index`. No finiteness assumption is required. -/
@[to_additive /-- For any additive subgroups `H, K ≤ G`, the least common multiple of `H.index` and
`K.index` divides `(H ⊓ K).index`. No finiteness assumption is required. -/]
theorem lcm_index_dvd_index_inf (H K : Subgroup G) :
    Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
  Nat.lcm_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)

/-- For finite-index subgroups `H, K ≤ G`, the index of `H ⊓ K` is bounded below by
`Nat.lcm H.index K.index`. -/
@[to_additive /-- For finite-index additive subgroups `H, K ≤ G`, the index of `H ⊓ K` is bounded
below by `Nat.lcm H.index K.index`. -/]
theorem lcm_index_le_index_inf (H K : Subgroup G) [H.FiniteIndex] [K.FiniteIndex] :
    Nat.lcm H.index K.index ≤ (H ⊓ K).index :=
  Nat.le_of_dvd index_pos (lcm_index_dvd_index_inf H K)

/-- If the relative indices of `H` and `K` in `L` are coprime in `ℕ`, then the relative index of
`H ⊓ K` in `L` equals the product `H.relIndex L * K.relIndex L`. No finiteness hypothesis is
required: when either relative index is `0`, coprimality forces the other to equal `1`. -/
@[to_additive relIndex_inf_eq_mul_of_coprime
  /-- If the relative indices of additive subgroups `H` and `K` in `L` are coprime in `ℕ`, then
  the relative index of `H ⊓ K` in `L` equals `H.relIndex L * K.relIndex L`. No finiteness
  hypothesis is required. -/]
theorem relIndex_inf_eq_mul_of_coprime {H K L : Subgroup G}
    (hcop : (H.relIndex L).Coprime (K.relIndex L)) :
    (H ⊓ K).relIndex L = H.relIndex L * K.relIndex L := by
  rcases eq_or_ne (H.relIndex L) 0 with hH0 | hH0
  · have hK1 : K.relIndex L = 1 := (Nat.coprime_zero_left _).mp (hH0 ▸ hcop)
    have hLK : L ≤ K := relIndex_eq_one.mp hK1
    have hinf : (H ⊓ K).relIndex L = H.relIndex L := by
      rw [← inf_relIndex_right, ← H.inf_relIndex_right, inf_assoc, inf_eq_right.mpr hLK]
    rw [hinf, hH0, zero_mul]
  rcases eq_or_ne (K.relIndex L) 0 with hK0 | hK0
  · have hH1 : H.relIndex L = 1 := (Nat.coprime_zero_right _).mp (hK0 ▸ hcop)
    have hLH : L ≤ H := relIndex_eq_one.mp hH1
    have hinf : (H ⊓ K).relIndex L = K.relIndex L := by
      rw [← inf_relIndex_right, ← K.inf_relIndex_right, inf_right_comm, inf_eq_right.mpr hLH,
        inf_comm]
    rw [hinf, hK0, mul_zero]
  refine le_antisymm relIndex_inf_le ?_
  rw [← hcop.lcm_eq_mul]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (relIndex_inf_ne_zero hH0 hK0))
    (lcm_relIndex_dvd_relIndex_inf H K L)

/-- If the relative indices of `H` and `K` in `L` are coprime in `ℕ`, then restricting from `L` to
`K ⊓ L` preserves the relative index of `H`: `H.relIndex (K ⊓ L) = H.relIndex L`. -/
@[to_additive /-- If the relative indices of additive subgroups `H` and `K` in `L` are coprime in
`ℕ`, then `H.relIndex (K ⊓ L) = H.relIndex L`. -/]
theorem relIndex_inf_right_eq_of_coprime {H K L : Subgroup G}
    (hcop : (H.relIndex L).Coprime (K.relIndex L)) :
    H.relIndex (K ⊓ L) = H.relIndex L := by
  rcases eq_or_ne (K.relIndex L) 0 with hK0 | hK0
  · have hH1 : H.relIndex L = 1 := (Nat.coprime_zero_right _).mp (hK0 ▸ hcop)
    have hKLH : K ⊓ L ≤ H := inf_le_right.trans (relIndex_eq_one.mp hH1)
    rw [hH1, relIndex_eq_one.mpr hKLH]
  · refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hK0) ?_
    rw [relIndex_inf_mul_relIndex, relIndex_inf_eq_mul_of_coprime hcop]

/-- If `H, K ≤ G` have coprime indices in `ℕ`, then `(H ⊓ K).index = H.index * K.index`
unconditionally (including when one of `H` or `K` has infinite index `0` and the other equals
`⊤`). -/
@[to_additive index_inf_eq_mul_of_coprime
  /-- If additive subgroups `H, K ≤ G` have coprime indices in `ℕ`, then
  `(H ⊓ K).index = H.index * K.index` unconditionally. -/]
theorem index_inf_eq_mul_of_coprime {H K : Subgroup G} (hcop : H.index.Coprime K.index) :
    (H ⊓ K).index = H.index * K.index := by
  simpa only [relIndex_top_right] using
    relIndex_inf_eq_mul_of_coprime (L := ⊤) (by simpa only [relIndex_top_right] using hcop)

/-- If `H, K ≤ G` have coprime indices in `ℕ`, then `H.relIndex K = H.index` unconditionally. -/
@[to_additive
  /-- If additive subgroups `H, K ≤ G` have coprime indices in `ℕ`, then
  `H.relIndex K = H.index` unconditionally. -/]
theorem relIndex_eq_index_of_coprime {H K : Subgroup G} (hcop : H.index.Coprime K.index) :
    H.relIndex K = H.index := by
  simpa only [inf_top_eq, relIndex_top_right] using
    relIndex_inf_right_eq_of_coprime (L := ⊤) (by simpa only [relIndex_top_right] using hcop)

end LcmAndCoprime

section ProductSet

variable {G : Type*} [Group G]

@[to_additive]
private lemma mul_coe_eq_univ_comm (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = Set.univ ↔ (K : Set G) * (H : Set G) = Set.univ := by
  have aux (A B : Subgroup G) (h : (A : Set G) * (B : Set G) = Set.univ) :
      (B : Set G) * (A : Set G) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true]
    have hg : g⁻¹ ∈ (A : Set G) * (B : Set G) := by rw [h]; trivial
    rcases Set.mem_mul.mp hg with ⟨a, ha, b, hb, hab⟩
    refine Set.mem_mul.mpr ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    rw [← mul_inv_rev, hab, inv_inv]
  exact ⟨aux H K, aux K H⟩

/-- For subgroups `H, K ≤ G` with `[H.FiniteIndex]`, the pointwise product
`(K : Set G) * (H : Set G)` covers `G` if and only if `H.relIndex K = H.index`. -/
@[to_additive
  /-- For additive subgroups `H, K ≤ G` with `[H.FiniteIndex]`, the pointwise sum
  `(K : Set G) + (H : Set G)` covers `G` if and only if `H.relIndex K = H.index`. -/]
theorem right_mul_coe_eq_univ_iff_relIndex_eq_index {H K : Subgroup G} [H.FiniteIndex] :
    (K : Set G) * (H : Set G) = Set.univ ↔ H.relIndex K = H.index := by
  let f : K ⧸ H.subgroupOf K → G ⧸ H :=
    Quotient.map' (fun k : K ↦ (k : G)) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h k₁ =>
    induction q₂ using Quotient.inductionOn with | h k₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
  have hf_surj : Function.Surjective f ↔ (K : Set G) * (H : Set G) = Set.univ := by
    constructor
    · intro hsurj
      ext g
      simp only [Set.mem_univ, iff_true]
      obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk g)
      induction q using Quotient.inductionOn with | h k =>
      have hk : (k : G)⁻¹ * g ∈ H := QuotientGroup.eq.mp hq
      exact Set.mem_mul.mpr ⟨k, k.property, (k : G)⁻¹ * g, hk, by simp⟩
    · intro hmul q
      induction q using Quotient.inductionOn with | h g =>
      have hg : g ∈ (K : Set G) * (H : Set G) := by rw [hmul]; trivial
      rcases Set.mem_mul.mp hg with ⟨k, hk, h, hh, rfl⟩
      refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
      change QuotientGroup.mk (s := H) k = QuotientGroup.mk (s := H) (k * h)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hh
  rw [← hf_surj]
  let _ : Fintype (G ⧸ H) := fintypeQuotientOfFiniteIndex
  let _ : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  rw [relIndex, index_eq_card, index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨fun hs ↦ Fintype.card_of_bijective ⟨hf_inj, hs⟩,
    fun hc ↦ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hc⟩).2⟩

/-- For subgroups `H, K ≤ G` with `[H.FiniteIndex]`, the pointwise product
`(H : Set G) * (K : Set G)` covers `G` if and only if `H.relIndex K = H.index`. -/
@[to_additive
  /-- For additive subgroups `H, K ≤ G` with `[H.FiniteIndex]`, the pointwise sum
  `(H : Set G) + (K : Set G)` covers `G` if and only if `H.relIndex K = H.index`. -/]
theorem mul_coe_eq_univ_iff_relIndex_eq_index {H K : Subgroup G} [H.FiniteIndex] :
    (H : Set G) * (K : Set G) = Set.univ ↔ H.relIndex K = H.index := by
  rw [mul_coe_eq_univ_comm, right_mul_coe_eq_univ_iff_relIndex_eq_index]

/-- For finite-index subgroups `H, K ≤ G`, the intersection index attains the product bound
`(H ⊓ K).index = H.index * K.index` if and only if `(H : Set G) * (K : Set G) = Set.univ`. -/
@[to_additive index_inf_eq_mul_iff_add_coe_eq_univ
  /-- For finite-index additive subgroups `H, K ≤ G`, `(H ⊓ K).index = H.index * K.index` holds if
  and only if `(H : Set G) + (K : Set G) = Set.univ`. -/]
theorem index_inf_eq_mul_iff_mul_coe_eq_univ {H K : Subgroup G} [H.FiniteIndex] [K.FiniteIndex] :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  rw [index_inf, mul_left_inj' K.index_ne_zero, mul_coe_eq_univ_iff_relIndex_eq_index]

/-- If `H, K ≤ G` have coprime indices in `ℕ`, then `(H : Set G) * (K : Set G) = Set.univ`. No
finiteness hypothesis is required. -/
@[to_additive
  /-- If additive subgroups `H, K ≤ G` have coprime indices in `ℕ`, then
  `(H : Set G) + (K : Set G) = Set.univ`. No finiteness hypothesis is required. -/]
theorem mul_coe_eq_univ_of_coprime_index {H K : Subgroup G} (hcop : H.index.Coprime K.index) :
    (H : Set G) * (K : Set G) = Set.univ := by
  rcases eq_or_ne H.index 0 with hH0 | hH0
  · have hK : K = ⊤ := index_eq_one.mp ((Nat.coprime_zero_left _).mp (hH0 ▸ hcop))
    subst hK
    ext g
    simp only [coe_top, Set.mem_univ, iff_true]
    exact Set.mem_mul.mpr ⟨1, H.one_mem, g, trivial, one_mul g⟩
  · have _ : H.FiniteIndex := ⟨hH0⟩
    exact mul_coe_eq_univ_iff_relIndex_eq_index.mpr (relIndex_eq_index_of_coprime hcop)

/-- If `H, K ≤ G` have coprime indices in `ℕ`, then their subgroup join is the whole group:
`H ⊔ K = ⊤`. -/
@[to_additive
  /-- If additive subgroups `H, K ≤ G` have coprime indices in `ℕ`, then `H ⊔ K = ⊤`. -/]
theorem sup_eq_top_of_coprime_index {H K : Subgroup G} (hcop : H.index.Coprime K.index) :
    H ⊔ K = ⊤ := by
  rw [sup_eq_closure_mul, mul_coe_eq_univ_of_coprime_index hcop, closure_univ]

/-- Dual to `Subgroup.disjoint_of_coprime_natCard`: subgroups `H, K ≤ G` of coprime index in `ℕ`
are codisjoint in the subgroup lattice. -/
@[to_additive
  /-- Dual to `AddSubgroup.disjoint_of_coprime_natCard`: additive subgroups `H, K ≤ G` of coprime
  index in `ℕ` are codisjoint in the additive subgroup lattice. -/]
theorem codisjoint_of_coprime_index {H K : Subgroup G} (hcop : H.index.Coprime K.index) :
    Codisjoint H K :=
  codisjoint_iff.mpr (sup_eq_top_of_coprime_index hcop)

end ProductSet

section NormalizedJoin

variable {G : Type*} [Group G]

/-- If `H` normalizes `N`, then `H.relIndex N * (H ⊔ N).index = H.index` unconditionally. -/
@[to_additive relIndex_mul_index_sup_of_le_normalizer
  /-- If an additive subgroup `H` normalizes `N`, then `H.relIndex N * (H ⊔ N).index = H.index`
  unconditionally. -/]
theorem relIndex_mul_index_sup_of_le_normalizer {H N : Subgroup G} (hH : H ≤ normalizer N) :
    H.relIndex N * (H ⊔ N).index = H.index := by
  rw [← relIndex_sup_of_le_normalizer hH, relIndex_mul_index le_sup_left]

/-- Modular index identity for a normalized join: if `H ≤ normalizer N`, then
`(H ⊓ N).index * (H ⊔ N).index = H.index * N.index` unconditionally in `ℕ`. -/
@[to_additive index_inf_mul_index_sup_of_le_normalizer
  /-- Modular index identity for a normalized additive join: if `H ≤ normalizer N`, then
  `(H ⊓ N).index * (H ⊔ N).index = H.index * N.index` unconditionally in `ℕ`. -/]
theorem index_inf_mul_index_sup_of_le_normalizer {H N : Subgroup G} (hH : H ≤ normalizer N) :
    (H ⊓ N).index * (H ⊔ N).index = H.index * N.index := by
  calc
    (H ⊓ N).index * (H ⊔ N).index
      = (H.relIndex N * N.index) * (H ⊔ N).index := by rw [index_inf]
    _ = (H.relIndex N * (H ⊔ N).index) * N.index := by ac_rfl
    _ = H.index * N.index := by rw [relIndex_mul_index_sup_of_le_normalizer hH]

/-- Modular index identity when the right subgroup is normal: for any `H, N ≤ G` with `[N.Normal]`,
`(H ⊓ N).index * (H ⊔ N).index = H.index * N.index` unconditionally in `ℕ`. -/
@[to_additive index_inf_mul_index_sup_of_normal
  /-- Modular index identity when the right additive subgroup is normal: for any `H, N ≤ G` with
  `[N.Normal]`, `(H ⊓ N).index * (H ⊔ N).index = H.index * N.index` unconditionally in `ℕ`. -/]
theorem index_inf_mul_index_sup_of_normal (H N : Subgroup G) [N.Normal] :
    (H ⊓ N).index * (H ⊔ N).index = H.index * N.index :=
  index_inf_mul_index_sup_of_le_normalizer le_normalizer_of_normal

end NormalizedJoin

section PrimePart

variable {G : Type*} [Group G]

/-- Dual to `Subgroup.ordProj_index_eq_ordProj_natCard`: if `p` does not divide the index of
`S ≤ G`, then `Nat.card S` and `Nat.card G` have the same `p`-part `ordProj[p]`. Neither primality
of `p` nor finiteness of `G` is required. -/
theorem ordProj_natCard_eq_of_not_dvd_index (S : Subgroup G) {p : ℕ} (hS : ¬ p ∣ S.index) :
    ordProj[p] (Nat.card S) = ordProj[p] (Nat.card G) := by
  have hS₀ : S.index ≠ 0 := fun h ↦ hS (h ▸ dvd_zero p)
  rcases eq_or_ne (Nat.card S) 0 with h | h
  · simp [← S.card_mul_index, h]
  rw [← S.card_mul_index, Nat.factorization_mul h hS₀, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hS, add_zero]

/-- Tower preservation of `p`-parts for subgroup indices: for `A ≤ B ≤ G`, if `p` does not divide
the relative index `A.relIndex B`, then `ordProj[p] A.index = ordProj[p] B.index`. Neither
primality of `p` nor finiteness of indices is required. -/
theorem ordProj_index_eq_of_not_dvd_relIndex {A B : Subgroup G} (h : A ≤ B) {p : ℕ}
    (hp : ¬ p ∣ A.relIndex B) :
    ordProj[p] A.index = ordProj[p] B.index := by
  have hrel₀ : A.relIndex B ≠ 0 := fun h0 ↦ hp (h0 ▸ dvd_zero p)
  rcases eq_or_ne B.index 0 with hB0 | hB0
  · simp [← A.relIndex_mul_index h, hB0]
  rw [← A.relIndex_mul_index h, Nat.factorization_mul hrel₀ hB0, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp, zero_add]

end PrimePart

end Subgroup

namespace AddSubgroup

/-- Concrete non-vacuity witness on the nontrivial group `ℤ`: the subgroups `2ℤ` and `3ℤ` have
coprime indices `2` and `3`, intersection index `(2ℤ ⊓ 3ℤ).index = 6 = 2 * 3`, and join
`2ℤ ⊔ 3ℤ = ⊤`. -/
theorem int_coprime_zmultiples_index_witness :
    Nontrivial ℤ ∧
      ∃ H K : AddSubgroup ℤ,
        H = zmultiples (2 : ℤ) ∧
        K = zmultiples (3 : ℤ) ∧
        H.index.Coprime K.index ∧
        (H ⊓ K).index = 6 ∧
        (H ⊓ K).index = H.index * K.index ∧
        H ⊔ K = ⊤ := by
  have hcop : (zmultiples (2 : ℤ)).index.Coprime (zmultiples (3 : ℤ)).index := by
    rw [Int.index_zmultiples, Int.index_zmultiples]
    decide
  refine ⟨inferInstance, zmultiples (2 : ℤ), zmultiples (3 : ℤ), rfl, rfl, hcop, ?_,
    index_inf_eq_mul_of_coprime hcop, sup_eq_top_of_coprime_index hcop⟩
  rw [Int.zmultiples_inf, Int.index_zmultiples]
  decide

/-- Concrete sharpness witness on the nontrivial group `ℤ`: the subgroups `2ℤ` and `4ℤ` have
non-coprime indices `2` and `4`, intersection index `(2ℤ ⊓ 4ℤ).index = 4 ≠ 2 * 4`, and proper join
`2ℤ ⊔ 4ℤ ≠ ⊤`. -/
theorem int_noncoprime_zmultiples_index_witness :
    Nontrivial ℤ ∧
      ∃ H K : AddSubgroup ℤ,
        H = zmultiples (2 : ℤ) ∧
        K = zmultiples (4 : ℤ) ∧
        ¬ H.index.Coprime K.index ∧
        (H ⊓ K).index = 4 ∧
        (H ⊓ K).index ≠ H.index * K.index ∧
        H ⊔ K ≠ ⊤ := by
  refine ⟨inferInstance, zmultiples (2 : ℤ), zmultiples (4 : ℤ), rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Int.index_zmultiples, Int.index_zmultiples]
    decide
  · rw [Int.zmultiples_inf, Int.index_zmultiples]
    decide
  · rw [Int.zmultiples_inf, Int.index_zmultiples, Int.index_zmultiples, Int.index_zmultiples]
    decide
  · intro htop
    have hidx : (zmultiples (2 : ℤ) ⊔ zmultiples (4 : ℤ)).index = 1 :=
      index_eq_one.mpr htop
    rw [Int.zmultiples_sup, Int.index_zmultiples] at hidx
    exact absurd hidx (by decide)

end AddSubgroup
