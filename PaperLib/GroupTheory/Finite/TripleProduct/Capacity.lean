module

public import PaperLib.GroupTheory.Finite.TripleProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fintype.Perm

/-!
# Cardinality Bounds, TPP Capacities, and Neumann's Bound for Triple Product Triples

This module develops pairwise and abelian cardinality bounds for triple product property (TPP)
triples, introduces the subset and subgroup TPP capacities and ratios of a finite group, proves
Neumann's universal capacity bound, and evaluates the exact capacities and ratios on the symmetric
group `Equiv.Perm (Fin 3)`, proved under standard Lean axioms:

1. **Pairwise inverse-product injectivity and Neumann's sum-product bound**: for any TPP triple
   `(S, T, U)` in an arbitrary group `G`, each pairwise map `(x, y) ↦ x⁻¹ * y` is injective, so
   `Nat.card (S⁻¹ * T) = Nat.card S * Nat.card T` (and `Nat.card (S * T) = Nat.card S * Nat.card T`
   whenever `S⁻¹ = S`, in particular for subgroups). When `G` is finite, Neumann's sum-product
   inequality `Nat.card S * (Nat.card T + Nat.card U - 1) ≤ Nat.card G` holds, and equality
   `Nat.card S * Nat.card T = Nat.card G` forces `Nat.card U = 1` (hence `U = {1}` for basic TPP
   triples).
2. **Abelian group triple-product injectivity**: when `[IsMulCommutative G]` holds (covering both
   commutative groups and abelian subgroups `H ≤ G`), `(s, t, u) ↦ s⁻¹ * t * u` is injective on
   `S × T × U`, giving `Nat.card (S⁻¹ * T * U) = Nat.card S * Nat.card T * Nat.card U`, subgroup
   join cardinality `Nat.card (S ⊔ T ⊔ U) = Nat.card S * Nat.card T * Nat.card U`, and the upper
   bound `Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G` for finite `G`.
3. **TPP capacities and ratios**: `PaperLib.Group.tppSizes G` and
   `PaperLib.Group.subgroupTppSizes G` record realized triple sizes
   `Nat.card S * Nat.card T * Nat.card U`, and for `[Finite G]` their suprema define
   `PaperLib.Group.tppCapacity G`, `PaperLib.Group.subgroupTppCapacity G`,
   `PaperLib.Group.tppRatio G`, and `PaperLib.Group.subgroupTppRatio G`, together with attainment,
   monotonicity, exact abelian evaluations (`tppCapacity G = Nat.card G`, `tppRatio G = 1`), and
   `MulEquiv` invariance.
4. **Neumann's universal capacity bound**: for every finite group `G`,
   `(PaperLib.Group.tppCapacity G : ℝ) ≤ ((1 + Real.sqrt (1 + 8 * Nat.card G)) / 4) ^ 3`, which is
   strictly less than `(Nat.card G : ℝ) ^ (3 / 2 : ℝ)` whenever `G` is nontrivial.
5. **Non-abelian benchmark (`Equiv.Perm (Fin 3)`)**: the three transposition subgroups of
   `Equiv.Perm (Fin 3)` form a subgroup TPP triple of size `8`, matching Neumann's bound at
   `Nat.card G = 6` and proving
   `PaperLib.Group.subgroupTppCapacity (Equiv.Perm (Fin 3)) =`
   `PaperLib.Group.tppCapacity (Equiv.Perm (Fin 3)) = 8` and
   `PaperLib.Group.subgroupTppRatio (Equiv.Perm (Fin 3)) =`
   `PaperLib.Group.tppRatio (Equiv.Perm (Fin 3)) = 4 / 3`.

## Main definitions

- `PaperLib.Group.tppSizes`, `PaperLib.Group.subgroupTppSizes`: sets of realized triple sizes
  `Nat.card S * Nat.card T * Nat.card U` for subset and subgroup TPP triples.
- `PaperLib.Group.tppCapacity`, `PaperLib.Group.subgroupTppCapacity`: the subset TPP capacity
  `β(G)` and subgroup TPP capacity `β₀(G)`.
- `PaperLib.Group.tppRatio`, `PaperLib.Group.subgroupTppRatio`: the normalized TPP ratio
  `ρ(G) = β(G) / |G|` and subgroup TPP ratio `ρ₀(G) = β₀(G) / |G|`.

## Main results

- **Pairwise injectivity and Neumann's sum-product bound**:
  `PaperLib.Set.IsTripleProduct.injective_inv_mul_left_mid`,
  `PaperLib.Set.IsTripleProduct.injective_inv_mul_mid_right`,
  `PaperLib.Set.IsTripleProduct.injective_inv_mul_left_right`,
  `PaperLib.Set.IsTripleProduct.natCard_inv_mul_left_mid`,
  `PaperLib.Set.IsTripleProduct.natCard_inv_mul_mid_right`,
  `PaperLib.Set.IsTripleProduct.natCard_inv_mul_left_right`,
  `PaperLib.Set.IsTripleProduct.natCard_mul_of_inv_eq_self`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_mul_left_mid`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_mul_mid_right`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_mul_left_right`,
  `PaperLib.Set.IsTripleProduct.natCard_mul_le`,
  `PaperLib.Set.IsTripleProduct.natCard_mid_mul_right_le`,
  `PaperLib.Set.IsTripleProduct.natCard_left_mul_right_le`,
  `PaperLib.Set.IsTripleProduct.natCard_mul_add_sub_one_le`,
  `PaperLib.Set.IsTripleProduct.natCard_right_eq_one_of_natCard_mul_eq`,
  `PaperLib.Set.IsBasicTripleProduct.right_eq_singleton_one_of_natCard_mul_eq`.
- **Abelian triple-product injectivity and subgroup joins**:
  `PaperLib.Set.IsTripleProduct.injective_inv_mul_mul`,
  `PaperLib.Set.IsTripleProduct.natCard_inv_mul_mul`,
  `PaperLib.Set.IsTripleProduct.natCard_triple_mul_le`,
  `PaperLib.Subgroup.coe_sup_of_isMulCommutative`,
  `PaperLib.Subgroup.coe_sup_three_of_isMulCommutative`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_sup_three`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_triple_mul_le`.
- **TPP capacity bounds, abelian evaluations, and isomorphism invariance**:
  `PaperLib.Group.exists_isTripleProduct_natCard_eq_tppCapacity`,
  `PaperLib.Group.exists_isTripleProduct_natCard_eq_subgroupTppCapacity`,
  `PaperLib.Set.IsTripleProduct.natCard_mul_le_tppCapacity`,
  `PaperLib.Subgroup.IsTripleProduct.natCard_mul_le_subgroupTppCapacity`,
  `PaperLib.Group.tppCapacity_le_iff`, `PaperLib.Group.subgroupTppCapacity_le_iff`,
  `PaperLib.Group.tppRatio_le_iff`, `PaperLib.Group.subgroupTppRatio_le_iff`,
  `PaperLib.Group.tppCapacity_of_isMulCommutative`,
  `PaperLib.Group.subgroupTppCapacity_of_isMulCommutative`,
  `PaperLib.Group.tppRatio_of_isMulCommutative`,
  `PaperLib.Group.subgroupTppRatio_of_isMulCommutative`,
  `PaperLib.MulEquiv.tppSizes_eq`, `PaperLib.MulEquiv.subgroupTppSizes_eq`,
  `PaperLib.MulEquiv.tppCapacity_eq`, `PaperLib.MulEquiv.subgroupTppCapacity_eq`,
  `PaperLib.MulEquiv.tppRatio_eq`, `PaperLib.MulEquiv.subgroupTppRatio_eq`.
- **Neumann's universal capacity bound and `S₃` benchmark**:
  `PaperLib.Group.tppCapacity_le_neumannBound`,
  `PaperLib.Group.neumannBound_lt_rpow_three_halves`,
  `PaperLib.Group.tppCapacity_lt_natCard_rpow_three_halves`,
  `PaperLib.Group.subgroupTppCapacity_perm_fin_three`,
  `PaperLib.Group.tppCapacity_perm_fin_three`,
  `PaperLib.Group.subgroupTppRatio_perm_fin_three`,
  `PaperLib.Group.tppRatio_perm_fin_three`,
  `PaperLib.Group.tppCapacity_perm_fin_three_eq_neumannBound`.

## References

- H. Cohn and C. Umans, *A group-theoretic approach to fast matrix multiplication*,
  44th Annual IEEE Symposium on Foundations of Computer Science (2003),
  `doi:10.1109/SFCS.2003.1238217`.
- P. M. Neumann, *A note on the triple product property for subsets of finite groups*,
  LMS J. Comput. Math. 14 (2011), `doi:10.1112/S1461157010000288`.
- I. Hedtke and S. Murthy, *Search and test algorithms for triple product property triples*,
  Groups Complex. Cryptol. 4 (2012), `doi:10.1515/gcc-2012-0006`.
- S. R. Murthy, *A note on the triple product property for finite groups with abelian normal
  subgroups of prime index* (2025), `arXiv:2512.16730`, `doi:10.48550/arXiv.2512.16730`.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Pairwise Inverse-Product Injectivity and Neumann's Sum-Product Bound -/

namespace Set

section PairwiseGeneral

variable {G : Type*} [Group G]

/-- For any TPP triple `(S, T, U)` in a group `G`, the pairwise inverse-product map
`(s, t) ↦ s⁻¹ * t` on `S × T` is injective. -/
theorem IsTripleProduct.injective_inv_mul_left_mid {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Function.Injective (fun p : S × T ↦ (p.1 : G)⁻¹ * (p.2 : G)) := by
  intro p q hpq
  dsimp only at hpq
  rcases h.nonempty_right with ⟨u, hu⟩
  have hmul : (q.1 : G) * (p.1 : G)⁻¹ * ((p.2 : G) * (q.2 : G)⁻¹) * (u * u⁻¹) = 1 := by
    have hst : (q.1 : G) * ((p.1 : G)⁻¹ * (p.2 : G)) * (q.2 : G)⁻¹ = 1 := by
      rw [hpq]
      simp
    simpa [mul_assoc] using hst
  rcases h.eq_of_mul_eq_one p.1.property q.1.property q.2.property p.2.property hu hu hmul with
      ⟨hs, ht, -⟩
  exact Prod.ext (Subtype.ext hs) (Subtype.ext ht.symm)

/-- For any TPP triple `(S, T, U)` in a group `G`, the pairwise inverse-product map
`(t, u) ↦ t⁻¹ * u` on `T × U` is injective. -/
theorem IsTripleProduct.injective_inv_mul_mid_right {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Function.Injective (fun p : T × U ↦ (p.1 : G)⁻¹ * (p.2 : G)) :=
  h.rotate.injective_inv_mul_left_mid

/-- For any TPP triple `(S, T, U)` in a group `G`, the pairwise inverse-product map
`(s, u) ↦ s⁻¹ * u` on `S × U` is injective. -/
theorem IsTripleProduct.injective_inv_mul_left_right {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Function.Injective (fun p : S × U ↦ (p.1 : G)⁻¹ * (p.2 : G)) :=
  h.swap_mid_right.injective_inv_mul_left_mid

/-- For any TPP triple `(S, T, U)` in a group `G`, the pointwise product `S⁻¹ * T` has cardinality
`Nat.card S * Nat.card T`. -/
theorem IsTripleProduct.natCard_inv_mul_left_mid {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card (S⁻¹ * T) = Nat.card S * Nat.card T := by
  let f : S × T → (S⁻¹ * T : Set G) :=
    fun p ↦ ⟨(p.1 : G)⁻¹ * (p.2 : G),
      _root_.Set.mul_mem_mul (_root_.Set.inv_mem_inv.mpr p.1.property) p.2.property⟩
  have hinj : Function.Injective f := fun p q hpq ↦
    h.injective_inv_mul_left_mid (congr_arg Subtype.val hpq)
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    rcases _root_.Set.mem_mul.mp hg with ⟨a, ha, t, ht, rfl⟩
    refine ⟨(⟨a⁻¹, _root_.Set.mem_inv.mp ha⟩, ⟨t, ht⟩), Subtype.ext ?_⟩
    simp [f]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans (Nat.card_prod S T)

/-- For any TPP triple `(S, T, U)` in a group `G`, the pointwise product `T⁻¹ * U` has cardinality
`Nat.card T * Nat.card U`. -/
theorem IsTripleProduct.natCard_inv_mul_mid_right {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card (T⁻¹ * U) = Nat.card T * Nat.card U :=
  h.rotate.natCard_inv_mul_left_mid

/-- For any TPP triple `(S, T, U)` in a group `G`, the pointwise product `S⁻¹ * U` has cardinality
`Nat.card S * Nat.card U`. -/
theorem IsTripleProduct.natCard_inv_mul_left_right {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card (S⁻¹ * U) = Nat.card S * Nat.card U :=
  h.swap_mid_right.natCard_inv_mul_left_mid

/-- If `(S, T, U)` is a TPP triple in `G` and `S` is symmetric under inversion (`S⁻¹ = S`), then
`Nat.card (S * T) = Nat.card S * Nat.card T`. -/
theorem IsTripleProduct.natCard_mul_of_inv_eq_self {S T U : Set G}
    (h : IsTripleProduct S T U) (hS : S⁻¹ = S) :
    Nat.card (S * T) = Nat.card S * Nat.card T :=
  calc Nat.card (S * T)
      = Nat.card (S⁻¹ * T) := by rw [hS]
    _ = Nat.card S * Nat.card T := h.natCard_inv_mul_left_mid

end PairwiseGeneral

end Set

namespace Subgroup

section PairwiseGeneral

variable {G : Type*} [Group G]

/-- For any subgroup TPP triple `(S, T, U)` in a group `G`, the pointwise product `(S : Set G) * T`
has cardinality `Nat.card S * Nat.card T`. -/
theorem IsTripleProduct.natCard_mul_left_mid {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Nat.card ((S : Set G) * (T : Set G)) = Nat.card S * Nat.card T :=
  h.isBasicTripleProduct.isTripleProduct.natCard_mul_of_inv_eq_self (by ext x; simp)

/-- For any subgroup TPP triple `(S, T, U)` in a group `G`, the pointwise product `(T : Set G) * U`
has cardinality `Nat.card T * Nat.card U`. -/
theorem IsTripleProduct.natCard_mul_mid_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Nat.card ((T : Set G) * (U : Set G)) = Nat.card T * Nat.card U :=
  h.rotate.natCard_mul_left_mid

/-- For any subgroup TPP triple `(S, T, U)` in a group `G`, the pointwise product `(S : Set G) * U`
has cardinality `Nat.card S * Nat.card U`. -/
theorem IsTripleProduct.natCard_mul_left_right {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Nat.card ((S : Set G) * (U : Set G)) = Nat.card S * Nat.card U :=
  h.swap_mid_right.natCard_mul_left_mid

end PairwiseGeneral

end Subgroup

namespace Set

section PairwiseFinite

variable {G : Type*} [Group G] [Finite G]

/-- In a finite group `G`, any TPP triple `(S, T, U)` satisfies
`Nat.card S * Nat.card T ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_mul_le {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card T ≤ Nat.card G := by
  rw [← h.natCard_inv_mul_left_mid]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- In a finite group `G`, any TPP triple `(S, T, U)` satisfies
`Nat.card T * Nat.card U ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_mid_mul_right_le {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card T * Nat.card U ≤ Nat.card G :=
  h.rotate.natCard_mul_le

/-- In a finite group `G`, any TPP triple `(S, T, U)` satisfies
`Nat.card S * Nat.card U ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_left_mul_right_le {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card U ≤ Nat.card G :=
  h.swap_mid_right.natCard_mul_le

/-- **Neumann's sum-product bound**: for any TPP triple `(S, T, U)` in a finite group `G`,
`Nat.card S * (Nat.card T + Nat.card U - 1) ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_mul_add_sub_one_le {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card S * (Nat.card T + Nat.card U - 1) ≤ Nat.card G := by
  classical
  rcases h.nonempty_left with ⟨s₀, hs₀⟩
  rcases h.nonempty_mid with ⟨t₀, ht₀⟩
  rcases h.nonempty_right with ⟨u₀, hu₀⟩
  let T' : Set G := T * {t₀⁻¹}
  let U' : Set G := U * {u₀⁻¹}
  have hbas : IsBasicTripleProduct (S * {s₀⁻¹}) T' U' := h.toBasic hs₀ ht₀ hu₀
  have h1T' : (1 : G) ∈ T' := hbas.one_mem_mid
  have h1U' : (1 : G) ∈ U' := hbas.one_mem_right
  have hinter : T' ∩ U' = {1} := hbas.inter_mid_right_eq_singleton_one
  have hSTU' : IsTripleProduct S T' U' := by
    simpa [T', U'] using h.translate 1 t₀⁻¹ u₀⁻¹ 1
  have hinj : Function.Injective (fun p : S × (T' ∪ U' : Set G) ↦ (p.1 : G)⁻¹ * (p.2 : G)) := by
    have cross : ∀ {s₁ s₂ w₁ w₂ : G}, s₁ ∈ S → s₂ ∈ S → w₁ ∈ T' → w₂ ∈ U' →
        s₁⁻¹ * w₁ = s₂⁻¹ * w₂ → s₁ = s₂ ∧ w₁ = w₂ := by
      intro s₁ s₂ w₁ w₂ hs₁ hs₂ hw₁ hw₂ heq
      have hmul : s₂ * s₁⁻¹ * (w₁ * (1 : G)⁻¹) * ((1 : G) * w₂⁻¹) = 1 := by
        have hstep : s₂ * s₁⁻¹ * w₁ * w₂⁻¹ = 1 := by
          rw [mul_assoc s₂ s₁⁻¹ w₁, heq]
          simp
        simpa using hstep
      rcases hSTU'.eq_of_mul_eq_one hs₁ hs₂ h1T' hw₁ hw₂ h1U' hmul with ⟨hs_eq, hw₁_eq, hw₂_eq⟩
      exact ⟨hs_eq, hw₁_eq.symm.trans hw₂_eq.symm⟩
    intro p q hpq
    dsimp only at hpq
    rcases p with ⟨⟨s₁, hs₁⟩, ⟨w₁, hw₁ | hw₁⟩⟩ <;>
      rcases q with ⟨⟨s₂, hs₂⟩, ⟨w₂, hw₂ | hw₂⟩⟩
    · have heq := @IsTripleProduct.injective_inv_mul_left_mid G _ S T' U' hSTU'
        (⟨s₁, hs₁⟩, ⟨w₁, hw₁⟩) (⟨s₂, hs₂⟩, ⟨w₂, hw₂⟩) hpq
      rcases Prod.mk.inj heq with ⟨hs_eq, hw_eq⟩
      exact Prod.ext hs_eq (Subtype.ext (congr_arg (Subtype.val : T' → G) hw_eq))
    · rcases cross hs₁ hs₂ hw₁ hw₂ hpq with ⟨rfl, rfl⟩
      rfl
    · rcases cross hs₂ hs₁ hw₂ hw₁ hpq.symm with ⟨rfl, rfl⟩
      rfl
    · have heq := @IsTripleProduct.injective_inv_mul_left_right G _ S T' U' hSTU'
        (⟨s₁, hs₁⟩, ⟨w₁, hw₁⟩) (⟨s₂, hs₂⟩, ⟨w₂, hw₂⟩) hpq
      rcases Prod.mk.inj heq with ⟨hs_eq, hw_eq⟩
      exact Prod.ext hs_eq (Subtype.ext (congr_arg (Subtype.val : U' → G) hw_eq))
  have hcard_inter : Nat.card (T' ∩ U' : Set G) = 1 := by
    rw [hinter]
    exact Nat.card_unique
  have hcard_T' : Nat.card T' = Nat.card (T' \ U' : Set G) + 1 := by
    have hsplit : (T' \ U') ∪ (T' ∩ U') = T' := _root_.Set.sdiff_union_inter T' U'
    have hdisj : Disjoint (T' \ U') (T' ∩ U') := _root_.Set.disjoint_sdiff_inter
    calc Nat.card T'
        = Nat.card ((T' \ U') ∪ (T' ∩ U') : Set G) := by rw [hsplit]
      _ = Nat.card ((T' \ U' : Set G) ⊕ (T' ∩ U' : Set G)) :=
          Nat.card_congr (Equiv.Set.union hdisj)
      _ = Nat.card (T' \ U' : Set G) + Nat.card (T' ∩ U' : Set G) := Nat.card_sum
      _ = Nat.card (T' \ U' : Set G) + 1 := by rw [hcard_inter]
  have hcard_union : Nat.card (T' ∪ U' : Set G) = Nat.card T + Nat.card U - 1 := by
    have hsplit : (T' \ U') ∪ U' = T' ∪ U' := _root_.Set.sdiff_union_self
    have hdisj : Disjoint (T' \ U') U' := _root_.Set.disjoint_sdiff_left
    have hunion : Nat.card (T' ∪ U' : Set G) = Nat.card (T' \ U' : Set G) + Nat.card U' :=
      calc Nat.card (T' ∪ U' : Set G)
          = Nat.card ((T' \ U') ∪ U' : Set G) := by rw [hsplit]
        _ = Nat.card ((T' \ U' : Set G) ⊕ U') := Nat.card_congr (Equiv.Set.union hdisj)
        _ = Nat.card (T' \ U' : Set G) + Nat.card U' := Nat.card_sum
    have hT_eq : Nat.card T' = Nat.card T := natCard_mul_singleton T t₀⁻¹
    have hU_eq : Nat.card U' = Nat.card U := natCard_mul_singleton U u₀⁻¹
    omega
  calc Nat.card S * (Nat.card T + Nat.card U - 1)
      = Nat.card S * Nat.card (T' ∪ U' : Set G) := by rw [hcard_union]
    _ = Nat.card (S × (T' ∪ U' : Set G)) := (Nat.card_prod S (T' ∪ U' : Set G)).symm
    _ ≤ Nat.card G := Nat.card_le_card_of_injective _ hinj

/-- If `(S, T, U)` is a TPP triple in a finite group `G` attaining pairwise equality
`Nat.card S * Nat.card T = Nat.card G`, then `Nat.card U = 1`. -/
theorem IsTripleProduct.natCard_right_eq_one_of_natCard_mul_eq {S T U : Set G}
    (h : IsTripleProduct S T U) (heq : Nat.card S * Nat.card T = Nat.card G) :
    Nat.card U = 1 := by
  have hS_nonempty : Nonempty S := h.nonempty_left.to_subtype
  have hU_nonempty : Nonempty U := h.nonempty_right.to_subtype
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have hU_pos : 0 < Nat.card U := Nat.card_pos
  have hneumann : Nat.card S * (Nat.card T + Nat.card U - 1) ≤ Nat.card S * Nat.card T :=
    heq ▸ h.natCard_mul_add_sub_one_le
  have hle : Nat.card T + Nat.card U - 1 ≤ Nat.card T :=
    Nat.le_of_mul_le_mul_left hneumann hS_pos
  omega

/-- If `(S, T, U)` is a basic TPP triple in a finite group `G` attaining pairwise equality
`Nat.card S * Nat.card T = Nat.card G`, then `U = {1}`. -/
theorem IsBasicTripleProduct.right_eq_singleton_one_of_natCard_mul_eq {S T U : Set G}
    (h : IsBasicTripleProduct S T U) (heq : Nat.card S * Nat.card T = Nat.card G) :
    U = {1} := by
  have hU1 : Nat.card U = 1 := h.isTripleProduct.natCard_right_eq_one_of_natCard_mul_eq heq
  rcases Nat.card_eq_one_iff_exists.mp hU1 with ⟨x, hx⟩
  have hsub : U.Subsingleton := fun a ha b hb ↦ by
    have ha' : (⟨a, ha⟩ : U) = x := hx ⟨a, ha⟩
    have hb' : (⟨b, hb⟩ : U) = x := hx ⟨b, hb⟩
    exact congr_arg Subtype.val (ha'.trans hb'.symm)
  exact hsub.eq_singleton_of_mem h.one_mem_right

end PairwiseFinite

/-! ### 2. Abelian Group Triple-Product Injectivity -/

section AbelianGeneral

variable {G : Type*} [Group G] [IsMulCommutative G]

/-- In a group `G` with commutative multiplication (`[IsMulCommutative G]`), for any TPP triple
`(S, T, U)`, the triple product map `(s, t, u) ↦ s⁻¹ * t * u` on `S × T × U` is injective. -/
theorem IsTripleProduct.injective_inv_mul_mul {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Function.Injective (fun p : S × T × U ↦ (p.1 : G)⁻¹ * (p.2.1 : G) * (p.2.2 : G)) := by
  intro p q hpq
  let s : G := p.1
  let s' : G := q.1
  let t : G := q.2.1
  let t' : G := p.2.1
  let u : G := q.2.2
  let u' : G := p.2.2
  have heq : s⁻¹ * t' * u' = s'⁻¹ * t * u := hpq
  have hmul : s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 := by
    calc s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹)
        = s' * (s⁻¹ * (t' * (t⁻¹ * u'))) * u⁻¹ := by simp [mul_assoc]
      _ = s' * (s⁻¹ * (t' * (u' * t⁻¹))) * u⁻¹ := by rw [mul_comm' t⁻¹ u']
      _ = s' * (s⁻¹ * t' * u') * (t⁻¹ * u⁻¹) := by simp [mul_assoc]
      _ = s' * (s'⁻¹ * t * u) * (t⁻¹ * u⁻¹) := by rw [heq]
      _ = t * (u * t⁻¹) * u⁻¹ := by simp [mul_assoc]
      _ = t * (t⁻¹ * u) * u⁻¹ := by rw [mul_comm' u t⁻¹]
      _ = 1 := by simp
  rcases h.eq_of_mul_eq_one p.1.property q.1.property q.2.1.property p.2.1.property q.2.2.property
      p.2.2.property hmul with ⟨hs, ht, hu⟩
  exact Prod.ext (Subtype.ext hs) (Prod.ext (Subtype.ext ht.symm) (Subtype.ext hu.symm))

/-- In a group `G` with commutative multiplication (`[IsMulCommutative G]`), for any TPP triple
`(S, T, U)`, the pointwise triple product `S⁻¹ * T * U` has cardinality
`Nat.card S * Nat.card T * Nat.card U`. -/
theorem IsTripleProduct.natCard_inv_mul_mul {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card (S⁻¹ * T * U) = Nat.card S * Nat.card T * Nat.card U := by
  let f : S × T × U → (S⁻¹ * T * U : Set G) := fun p ↦
    ⟨(p.1 : G)⁻¹ * (p.2.1 : G) * (p.2.2 : G),
      _root_.Set.mul_mem_mul
        (_root_.Set.mul_mem_mul
            (_root_.Set.inv_mem_inv.mpr p.1.property) p.2.1.property) p.2.2.property⟩
  have hinj : Function.Injective f := fun p q hpq ↦
    h.injective_inv_mul_mul (congr_arg Subtype.val hpq)
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    rcases _root_.Set.mem_mul.mp hg with ⟨x, hx, u, hu, rfl⟩
    rcases _root_.Set.mem_mul.mp hx with ⟨a, ha, t, ht, rfl⟩
    refine ⟨(⟨a⁻¹, _root_.Set.mem_inv.mp ha⟩, ⟨t, ht⟩, ⟨u, hu⟩), Subtype.ext ?_⟩
    simp [f]
  calc Nat.card (S⁻¹ * T * U)
      = Nat.card (S × T × U) :=
          (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
    _ = Nat.card S * (Nat.card T * Nat.card U) := by rw [Nat.card_prod, Nat.card_prod]
    _ = Nat.card S * Nat.card T * Nat.card U := (mul_assoc _ _ _).symm

end AbelianGeneral

section AbelianFinite

variable {G : Type*} [Group G] [IsMulCommutative G] [Finite G]

/-- In a finite group `G` with commutative multiplication (`[IsMulCommutative G]`), every TPP
triple `(S, T, U)` satisfies `Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_triple_mul_le {S T U : Set G}
    (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G := by
  rw [← h.natCard_inv_mul_mul]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end AbelianFinite

end Set

namespace Subgroup

section AbelianSubgroupJoin

variable {G : Type*} [Group G] [IsMulCommutative G]

/-- In a group `G` with commutative multiplication (`[IsMulCommutative G]`), the carrier of the
join `S ⊔ T` of two subgroups equals their pointwise product `(S : Set G) * T`. -/
theorem coe_sup_of_isMulCommutative (S T : Subgroup G) :
    ((S ⊔ T : Subgroup G) : Set G) = (S : Set G) * (T : Set G) := by
  let H : Subgroup G :=
    { carrier := (S : Set G) * (T : Set G)
      one_mem' := ⟨1, S.one_mem, 1, T.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, rfl⟩
        refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, t₁ * t₂, T.mul_mem ht₁ ht₂, ?_⟩
        calc (s₁ * s₂) * (t₁ * t₂)
            = s₁ * (s₂ * t₁) * t₂ := by simp [mul_assoc]
          _ = s₁ * (t₁ * s₂) * t₂ := by rw [mul_comm' s₂ t₁]
          _ = (s₁ * t₁) * (s₂ * t₂) := by simp [mul_assoc]
      inv_mem' := by
        rintro _ ⟨s, hs, t, ht, rfl⟩
        refine ⟨s⁻¹, S.inv_mem hs, t⁻¹, T.inv_mem ht, ?_⟩
        change s⁻¹ * t⁻¹ = (s * t)⁻¹
        rw [mul_inv_rev, mul_comm' s⁻¹ t⁻¹] }
  refine _root_.Set.Subset.antisymm ?_ ?_
  · have hSH : S ≤ H := fun s hs ↦ ⟨s, hs, 1, T.one_mem, mul_one s⟩
    have hTH : T ≤ H := fun t ht ↦ ⟨1, S.one_mem, t, ht, one_mul t⟩
    exact sup_le hSH hTH
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact (S ⊔ T).mul_mem
      (_root_.Subgroup.mem_sup_left hs) (_root_.Subgroup.mem_sup_right ht)

/-- In a group `G` with commutative multiplication (`[IsMulCommutative G]`), the carrier of the
join `S ⊔ T ⊔ U` of three subgroups equals `(S : Set G) * T * U`. -/
theorem coe_sup_three_of_isMulCommutative (S T U : Subgroup G) :
    ((S ⊔ T ⊔ U : Subgroup G) : Set G) = (S : Set G) * (T : Set G) * (U : Set G) := by
  rw [coe_sup_of_isMulCommutative (S ⊔ T) U, coe_sup_of_isMulCommutative S T]

/-- For any subgroup TPP triple `(S, T, U)` in a group `G` with commutative multiplication
(`[IsMulCommutative G]`), the join `S ⊔ T ⊔ U` has cardinality
`Nat.card S * Nat.card T * Nat.card U`. -/
theorem IsTripleProduct.natCard_sup_three {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Nat.card (S ⊔ T ⊔ U : Subgroup G) = Nat.card S * Nat.card T * Nat.card U := by
  have hinv : (S : Set G)⁻¹ = (S : Set G) := by ext x; simp
  change Nat.card ((S ⊔ T ⊔ U : Subgroup G) : Set G) = Nat.card S * Nat.card T * Nat.card U
  rw [coe_sup_three_of_isMulCommutative S T U, ← hinv]
  exact h.isBasicTripleProduct.isTripleProduct.natCard_inv_mul_mul

end AbelianSubgroupJoin

section AbelianSubgroupFinite

variable {G : Type*} [Group G] [IsMulCommutative G] [Finite G]

/-- In a finite group `G` with commutative multiplication (`[IsMulCommutative G]`), every subgroup
TPP triple `(S, T, U)` satisfies `Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G`. -/
theorem IsTripleProduct.natCard_triple_mul_le {S T U : Subgroup G}
    (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card T * Nat.card U ≤ Nat.card G :=
  h.isBasicTripleProduct.isTripleProduct.natCard_triple_mul_le

end AbelianSubgroupFinite

end Subgroup

/-! ### 3. TPP Capacities and Ratios -/

namespace Group

section Sizes

/-- The set of triple sizes `Nat.card S * Nat.card T * Nat.card U` realized by subset TPP triples
`(S, T, U)` in a group `G`. -/
def tppSizes (G : Type*) [Group G] : Set ℕ :=
  { n : ℕ | ∃ S T U : Set G, Set.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n }

/-- Definitional unfolding of `PaperLib.Group.tppSizes`. -/
theorem tppSizes_def (G : Type*) [Group G] :
    tppSizes G =
      { n : ℕ | ∃ S T U : Set G,
        Set.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n } := by
  rfl

/-- Membership characterization for `PaperLib.Group.tppSizes`. -/
@[grind =]
theorem mem_tppSizes_iff {G : Type*} [Group G] {n : ℕ} :
    n ∈ tppSizes G ↔
      ∃ S T U : Set G, Set.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n := by
  rfl

/-- The set of triple sizes `Nat.card S * Nat.card T * Nat.card U` realized by subgroup TPP triples
`(S, T, U)` in a group `G`. -/
def subgroupTppSizes (G : Type*) [Group G] : Set ℕ :=
  { n : ℕ | ∃ S T U : Subgroup G,
    Subgroup.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n }

/-- Definitional unfolding of `PaperLib.Group.subgroupTppSizes`. -/
theorem subgroupTppSizes_def (G : Type*) [Group G] :
    subgroupTppSizes G =
      { n : ℕ | ∃ S T U : Subgroup G,
        Subgroup.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n } := by
  rfl

/-- Membership characterization for `PaperLib.Group.subgroupTppSizes`. -/
@[grind =]
theorem mem_subgroupTppSizes_iff {G : Type*} [Group G] {n : ℕ} :
    n ∈ subgroupTppSizes G ↔
      ∃ S T U : Subgroup G,
        Subgroup.IsTripleProduct S T U ∧ Nat.card S * Nat.card T * Nat.card U = n := by
  rfl

/-- Every subgroup TPP triple size is also a subset TPP triple size. -/
theorem subgroupTppSizes_subset_tppSizes (G : Type*) [Group G] :
    subgroupTppSizes G ⊆ tppSizes G := by
  rintro n ⟨S, T, U, h, rfl⟩
  exact ⟨S, T, U, h.isBasicTripleProduct.isTripleProduct, rfl⟩

/-- Every group `G` realizes `Nat.card G` as a subgroup TPP triple size via `(⊤, ⊥, ⊥)`. -/
theorem natCard_mem_subgroupTppSizes (G : Type*) [Group G] :
    Nat.card G ∈ subgroupTppSizes G := by
  refine ⟨⊤, ⊥, ⊥, Subgroup.isTripleProduct_top_bot_bot, ?_⟩
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr _root_.Subgroup.topEquiv.toEquiv
  have hbot : Nat.card (⊥ : Subgroup G) = 1 := Nat.card_unique
  rw [htop, hbot, mul_one, mul_one]

/-- The set `PaperLib.Group.subgroupTppSizes G` of subgroup TPP triple sizes is nonempty. -/
theorem subgroupTppSizes_nonempty (G : Type*) [Group G] :
    (subgroupTppSizes G).Nonempty :=
  ⟨Nat.card G, natCard_mem_subgroupTppSizes G⟩

/-- The set `PaperLib.Group.tppSizes G` of subset TPP triple sizes is nonempty. -/
theorem tppSizes_nonempty (G : Type*) [Group G] :
    (tppSizes G).Nonempty :=
  (subgroupTppSizes_nonempty G).mono (subgroupTppSizes_subset_tppSizes G)

/-- For a finite group `G`, the set `PaperLib.Group.tppSizes G` is bounded above (by
`Nat.card G ^ 3`). -/
theorem bddAbove_tppSizes (G : Type*) [Group G] [Finite G] :
    BddAbove (tppSizes G) := by
  refine ⟨Nat.card G ^ 3, ?_⟩
  rintro n ⟨S, T, U, -, rfl⟩
  have hS : Nat.card S ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hT : Nat.card T ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hU : Nat.card U ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  calc Nat.card S * Nat.card T * Nat.card U
      ≤ Nat.card G * Nat.card G * Nat.card G := Nat.mul_le_mul (Nat.mul_le_mul hS hT) hU
    _ = Nat.card G ^ 3 := by ring

/-- For a finite group `G`, the set `PaperLib.Group.subgroupTppSizes G` is bounded above. -/
theorem bddAbove_subgroupTppSizes (G : Type*) [Group G] [Finite G] :
    BddAbove (subgroupTppSizes G) :=
  (bddAbove_tppSizes G).mono (subgroupTppSizes_subset_tppSizes G)

end Sizes

section Capacities

/-- The *TPP capacity* `β(G)` of a group `G`, defined as the supremum of
`Nat.card S * Nat.card T * Nat.card U` over all subset TPP triples `(S, T, U)` of `G`. -/
noncomputable def tppCapacity (G : Type*) [Group G] : ℕ :=
  sSup (tppSizes G)

/-- Definitional unfolding of `PaperLib.Group.tppCapacity`. -/
theorem tppCapacity_def (G : Type*) [Group G] :
    tppCapacity G = sSup (tppSizes G) := by
  rfl

/-- The *subgroup TPP capacity* `β₀(G)` of a group `G`, defined as the supremum of
`Nat.card S * Nat.card T * Nat.card U` over all subgroup TPP triples `(S, T, U)` of `G`. -/
noncomputable def subgroupTppCapacity (G : Type*) [Group G] : ℕ :=
  sSup (subgroupTppSizes G)

/-- Definitional unfolding of `PaperLib.Group.subgroupTppCapacity`. -/
theorem subgroupTppCapacity_def (G : Type*) [Group G] :
    subgroupTppCapacity G = sSup (subgroupTppSizes G) := by
  rfl

/-- The *TPP ratio* `ρ(G) = β(G) / |G|` of a group `G`. -/
noncomputable def tppRatio (G : Type*) [Group G] : ℝ :=
  (tppCapacity G : ℝ) / (Nat.card G : ℝ)

/-- Definitional unfolding of `PaperLib.Group.tppRatio`. -/
theorem tppRatio_def (G : Type*) [Group G] :
    tppRatio G = (tppCapacity G : ℝ) / (Nat.card G : ℝ) := by
  rfl

/-- The *subgroup TPP ratio* `ρ₀(G) = β₀(G) / |G|` of a group `G`. -/
noncomputable def subgroupTppRatio (G : Type*) [Group G] : ℝ :=
  (subgroupTppCapacity G : ℝ) / (Nat.card G : ℝ)

/-- Definitional unfolding of `PaperLib.Group.subgroupTppRatio`. -/
theorem subgroupTppRatio_def (G : Type*) [Group G] :
    subgroupTppRatio G = (subgroupTppCapacity G : ℝ) / (Nat.card G : ℝ) := by
  rfl

/-- In a finite group `G`, the TPP capacity `PaperLib.Group.tppCapacity G` belongs to
`PaperLib.Group.tppSizes G`. -/
theorem tppCapacity_mem_tppSizes (G : Type*) [Group G] [Finite G] :
    tppCapacity G ∈ tppSizes G :=
  Nat.sSup_mem (tppSizes_nonempty G) (bddAbove_tppSizes G)

/-- Every finite group `G` attains `PaperLib.Group.tppCapacity G` on some subset TPP triple
`(S, T, U)`. -/
theorem exists_isTripleProduct_natCard_eq_tppCapacity (G : Type*) [Group G] [Finite G] :
    ∃ S T U : Set G, Set.IsTripleProduct S T U ∧
      Nat.card S * Nat.card T * Nat.card U = tppCapacity G :=
  (mem_tppSizes_iff).mp (tppCapacity_mem_tppSizes G)

/-- In a finite group `G`, the subgroup TPP capacity `PaperLib.Group.subgroupTppCapacity G` belongs
to `PaperLib.Group.subgroupTppSizes G`. -/
theorem subgroupTppCapacity_mem_subgroupTppSizes (G : Type*) [Group G] [Finite G] :
    subgroupTppCapacity G ∈ subgroupTppSizes G :=
  Nat.sSup_mem (subgroupTppSizes_nonempty G) (bddAbove_subgroupTppSizes G)

/-- Every finite group `G` attains `PaperLib.Group.subgroupTppCapacity G` on some subgroup TPP
triple `(S, T, U)`. -/
theorem exists_isTripleProduct_natCard_eq_subgroupTppCapacity (G : Type*) [Group G] [Finite G] :
    ∃ S T U : Subgroup G, Subgroup.IsTripleProduct S T U ∧
      Nat.card S * Nat.card T * Nat.card U = subgroupTppCapacity G :=
  (mem_subgroupTppSizes_iff).mp (subgroupTppCapacity_mem_subgroupTppSizes G)

end Capacities

end Group

namespace Set

/-- The size of any subset TPP triple in a finite group `G` is at most
`PaperLib.Group.tppCapacity G`. -/
theorem IsTripleProduct.natCard_mul_le_tppCapacity
    {G : Type*} [Group G] [Finite G] {S T U : Set G} (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card T * Nat.card U ≤ Group.tppCapacity G :=
  le_csSup (Group.bddAbove_tppSizes G) ⟨S, T, U, h, rfl⟩

end Set

namespace Subgroup

/-- The size of any subgroup TPP triple in a finite group `G` is at most
`PaperLib.Group.subgroupTppCapacity G`. -/
theorem IsTripleProduct.natCard_mul_le_subgroupTppCapacity
    {G : Type*} [Group G] [Finite G] {S T U : Subgroup G} (h : IsTripleProduct S T U) :
    Nat.card S * Nat.card T * Nat.card U ≤ Group.subgroupTppCapacity G :=
  le_csSup (Group.bddAbove_subgroupTppSizes G) ⟨S, T, U, h, rfl⟩

end Subgroup

namespace Group

section CapacityBounds

/-- `PaperLib.Group.tppCapacity G ≤ B` if and only if every subset TPP triple of `G` has size at
most `B`. -/
theorem tppCapacity_le_iff {G : Type*} [Group G] [Finite G] {B : ℕ} :
    tppCapacity G ≤ B ↔
      ∀ S T U : Set G, Set.IsTripleProduct S T U → Nat.card S * Nat.card T * Nat.card U ≤ B := by
  rw [tppCapacity_def, csSup_le_iff (bddAbove_tppSizes G) (tppSizes_nonempty G)]
  refine ⟨fun h S T U hSTU ↦ h (Nat.card S * Nat.card T * Nat.card U) ⟨S, T, U, hSTU, rfl⟩, ?_⟩
  rintro h n ⟨S, T, U, hSTU, rfl⟩
  exact h S T U hSTU

/-- `PaperLib.Group.subgroupTppCapacity G ≤ B` if and only if every subgroup TPP triple of `G` has
size at most `B`. -/
theorem subgroupTppCapacity_le_iff {G : Type*} [Group G] [Finite G] {B : ℕ} :
    subgroupTppCapacity G ≤ B ↔
      ∀ S T U : Subgroup G,
        Subgroup.IsTripleProduct S T U → Nat.card S * Nat.card T * Nat.card U ≤ B := by
  rw [subgroupTppCapacity_def,
    csSup_le_iff (bddAbove_subgroupTppSizes G) (subgroupTppSizes_nonempty G)]
  refine ⟨fun h S T U hSTU ↦ h (Nat.card S * Nat.card T * Nat.card U) ⟨S, T, U, hSTU, rfl⟩, ?_⟩
  rintro h n ⟨S, T, U, hSTU, rfl⟩
  exact h S T U hSTU

/-- `PaperLib.Group.tppRatio G ≤ r` if and only if `(tppCapacity G : ℝ) ≤ r * Nat.card G`. -/
theorem tppRatio_le_iff {G : Type*} [Group G] [Finite G] {r : ℝ} :
    tppRatio G ≤ r ↔ (tppCapacity G : ℝ) ≤ r * (Nat.card G : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  exact div_le_iff₀ hpos

/-- `PaperLib.Group.subgroupTppRatio G ≤ r` if and only if
`(subgroupTppCapacity G : ℝ) ≤ r * Nat.card G`. -/
theorem subgroupTppRatio_le_iff {G : Type*} [Group G] [Finite G] {r : ℝ} :
    subgroupTppRatio G ≤ r ↔ (subgroupTppCapacity G : ℝ) ≤ r * (Nat.card G : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  exact div_le_iff₀ hpos

/-- `PaperLib.Group.tppRatio G = r` if and only if `(tppCapacity G : ℝ) = r * Nat.card G`. -/
theorem tppRatio_eq_iff {G : Type*} [Group G] [Finite G] {r : ℝ} :
    tppRatio G = r ↔ (tppCapacity G : ℝ) = r * (Nat.card G : ℝ) := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact div_eq_iff hne

/-- `PaperLib.Group.subgroupTppRatio G = r` if and only if
`(subgroupTppCapacity G : ℝ) = r * Nat.card G`. -/
theorem subgroupTppRatio_eq_iff {G : Type*} [Group G] [Finite G] {r : ℝ} :
    subgroupTppRatio G = r ↔ (subgroupTppCapacity G : ℝ) = r * (Nat.card G : ℝ) := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact div_eq_iff hne

/-- For every finite group `G`, `Nat.card G ≤ PaperLib.Group.subgroupTppCapacity G`. -/
theorem natCard_le_subgroupTppCapacity (G : Type*) [Group G] [Finite G] :
    Nat.card G ≤ subgroupTppCapacity G :=
  le_csSup (bddAbove_subgroupTppSizes G) (natCard_mem_subgroupTppSizes G)

/-- For every finite group `G`,
`PaperLib.Group.subgroupTppCapacity G ≤ PaperLib.Group.tppCapacity G`. -/
theorem subgroupTppCapacity_le_tppCapacity (G : Type*) [Group G] [Finite G] :
    subgroupTppCapacity G ≤ tppCapacity G :=
  csSup_le_csSup (bddAbove_tppSizes G) (subgroupTppSizes_nonempty G)
    (subgroupTppSizes_subset_tppSizes G)

/-- For every finite group `G`, `1 ≤ PaperLib.Group.subgroupTppRatio G`. -/
theorem one_le_subgroupTppRatio (G : Type*) [Group G] [Finite G] :
    1 ≤ subgroupTppRatio G := by
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [subgroupTppRatio_def, one_le_div hpos]
  exact Nat.cast_le.mpr (natCard_le_subgroupTppCapacity G)

/-- For every finite group `G`,
`PaperLib.Group.subgroupTppRatio G ≤ PaperLib.Group.tppRatio G`. -/
theorem subgroupTppRatio_le_tppRatio (G : Type*) [Group G] [Finite G] :
    subgroupTppRatio G ≤ tppRatio G := by
  have hnonneg : (0 : ℝ) ≤ (Nat.card G : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (subgroupTppCapacity_le_tppCapacity G)) hnonneg

/-- For every finite group `G`, `0 < PaperLib.Group.subgroupTppCapacity G`. -/
theorem subgroupTppCapacity_pos (G : Type*) [Group G] [Finite G] :
    0 < subgroupTppCapacity G :=
  lt_of_lt_of_le Nat.card_pos (natCard_le_subgroupTppCapacity G)

/-- For every finite group `G`, `0 < PaperLib.Group.tppCapacity G`. -/
theorem tppCapacity_pos (G : Type*) [Group G] [Finite G] :
    0 < tppCapacity G :=
  lt_of_lt_of_le (subgroupTppCapacity_pos G) (subgroupTppCapacity_le_tppCapacity G)

/-- The TPP capacity of any finite group `G` with commutative multiplication equals `Nat.card G`. -/
@[simp]
theorem tppCapacity_of_isMulCommutative (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    tppCapacity G = Nat.card G :=
  le_antisymm
    (tppCapacity_le_iff.mpr fun _ _ _ h ↦ h.natCard_triple_mul_le)
    ((natCard_le_subgroupTppCapacity G).trans (subgroupTppCapacity_le_tppCapacity G))

/-- The subgroup TPP capacity of any finite group `G` with commutative multiplication equals
`Nat.card G`. -/
@[simp]
theorem subgroupTppCapacity_of_isMulCommutative (G : Type*) [Group G] [Finite G]
    [IsMulCommutative G] :
    subgroupTppCapacity G = Nat.card G :=
  le_antisymm
    ((subgroupTppCapacity_le_tppCapacity G).trans_eq (tppCapacity_of_isMulCommutative G))
    (natCard_le_subgroupTppCapacity G)

/-- The TPP ratio of any finite group `G` with commutative multiplication equals `1`. -/
@[simp]
theorem tppRatio_of_isMulCommutative (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    tppRatio G = 1 := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [tppRatio_def, tppCapacity_of_isMulCommutative, div_self hne]

/-- The subgroup TPP ratio of any finite group `G` with commutative multiplication equals `1`. -/
@[simp]
theorem subgroupTppRatio_of_isMulCommutative (G : Type*) [Group G] [Finite G]
    [IsMulCommutative G] :
    subgroupTppRatio G = 1 := by
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupTppRatio_def, subgroupTppCapacity_of_isMulCommutative, div_self hne]

end CapacityBounds

end Group

namespace MulEquiv

section Invariance

private lemma tppSizes_subset_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.tppSizes G ⊆ Group.tppSizes G' := by
  rintro n ⟨S, T, U, h, rfl⟩
  refine ⟨e '' S, e '' T, e '' U, (isTripleProduct_image_iff e).mpr h, ?_⟩
  have hcard : ∀ X : Set G, Nat.card (e '' X) = Nat.card X := fun X ↦
    (Nat.card_congr (Equiv.Set.image e X e.injective)).symm
  rw [hcard, hcard, hcard]

/-- Group isomorphisms preserve the set of subset TPP triple sizes. -/
theorem tppSizes_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.tppSizes G = Group.tppSizes G' :=
  _root_.Set.Subset.antisymm (tppSizes_subset_of_mulEquiv e) (tppSizes_subset_of_mulEquiv e.symm)

private lemma subgroupTppSizes_subset_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') :
    Group.subgroupTppSizes G ⊆ Group.subgroupTppSizes G' := by
  rintro n ⟨S, T, U, h, rfl⟩
  refine ⟨S.map (e : G →* G'), T.map (e : G →* G'), U.map (e : G →* G'),
    (subgroupIsTripleProduct_map_iff e).mpr h, ?_⟩
  have hcard : ∀ K : Subgroup G, Nat.card (K.map (e : G →* G')) = Nat.card K := fun K ↦
    (Nat.card_congr (K.equivMapOfInjective (e : G →* G') e.injective).toEquiv).symm
  rw [hcard, hcard, hcard]

/-- Group isomorphisms preserve the set of subgroup TPP triple sizes. -/
theorem subgroupTppSizes_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.subgroupTppSizes G = Group.subgroupTppSizes G' :=
  _root_.Set.Subset.antisymm
    (subgroupTppSizes_subset_of_mulEquiv e) (subgroupTppSizes_subset_of_mulEquiv e.symm)

/-- Isomorphic groups have equal TPP capacities. -/
theorem tppCapacity_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.tppCapacity G = Group.tppCapacity G' := by
  rw [Group.tppCapacity_def, Group.tppCapacity_def, tppSizes_eq e]

/-- Isomorphic groups have equal subgroup TPP capacities. -/
theorem subgroupTppCapacity_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.subgroupTppCapacity G = Group.subgroupTppCapacity G' := by
  rw [Group.subgroupTppCapacity_def, Group.subgroupTppCapacity_def, subgroupTppSizes_eq e]

/-- Isomorphic groups have equal TPP ratios. -/
theorem tppRatio_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.tppRatio G = Group.tppRatio G' := by
  rw [Group.tppRatio_def, Group.tppRatio_def, tppCapacity_eq e, Nat.card_congr e.toEquiv]

/-- Isomorphic groups have equal subgroup TPP ratios. -/
theorem subgroupTppRatio_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.subgroupTppRatio G = Group.subgroupTppRatio G' := by
  rw [Group.subgroupTppRatio_def, Group.subgroupTppRatio_def, subgroupTppCapacity_eq e,
    Nat.card_congr e.toEquiv]

end Invariance

end MulEquiv

/-! ### 4. Neumann's Universal Capacity Bound -/

namespace Group

section NeumannBound

private lemma neumann_real_bound {x y z n t : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (ht1 : 1 ≤ t) (htn : 2 * t ^ 2 - t = n) (hbound : z * (x + y - 1) ≤ n) :
    x * y * z ≤ t ^ 3 := by
  by_contra! hgt
  have htz : t < z := by
    by_contra! hzt
    have hxt : x ≤ t := hxz.trans hzt
    have hyt : y ≤ t := hyz.trans hzt
    have hxy_le : x * y ≤ t * t := mul_le_mul hxt hyt (by linarith) (by linarith)
    have hxyz_le : x * y * z ≤ t ^ 3 := by
      calc x * y * z ≤ t * t * z := mul_le_mul_of_nonneg_right hxy_le (by linarith)
        _ ≤ t * t * t := mul_le_mul_of_nonneg_left hzt (by positivity)
        _ = t ^ 3 := by ring
    linarith only [hxyz_le, hgt]
  have hn_le_t3 : n ≤ t ^ 3 := by
    have hdiff : t ^ 3 - (2 * t ^ 2 - t) = t * (t - 1) ^ 2 := by ring
    have hnonneg : 0 ≤ t ^ 3 - (2 * t ^ 2 - t) :=
      hdiff ▸ mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [hnonneg, htn]
  by_cases hz_ge : t ^ 3 ≤ z
  · by_cases hxy2 : x + y ≤ 2
    · have hx1 : x = 1 := by linarith
      have hy1 : y = 1 := by linarith
      rw [hx1, hy1] at hgt hbound
      linarith
    · push Not at hxy2
      have hz_lt : z < z * (x + y - 1) := by nlinarith
      linarith
  · push Not at hz_ge
    let r : ℝ := Real.sqrt t
    let w : ℝ := Real.sqrt z
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg t
    have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg z
    have hr2 : r ^ 2 = t := Real.sq_sqrt (by linarith)
    have hw2 : w ^ 2 = z := Real.sq_sqrt (by linarith)
    have hr1 : 1 ≤ r := by nlinarith
    have hrw : r < w := by nlinarith
    have hwr3 : w < r ^ 3 := by
      have hw2_lt : w ^ 2 < (r ^ 3) ^ 2 := by
        calc w ^ 2 = z := hw2
          _ < t ^ 3 := hz_ge
          _ = (r ^ 2) ^ 3 := by rw [hr2]
          _ = (r ^ 3) ^ 2 := by ring
      have hr3_nonneg : 0 ≤ r ^ 3 := by positivity
      exact lt_of_pow_lt_pow_left₀ 2 hr3_nonneg hw2_lt
    have hsq_lt : (2 * r ^ 3 * w) ^ 2 < (z * (x + y)) ^ 2 := by
      have hamgm : 4 * x * y ≤ (x + y) ^ 2 := by
        have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
        linarith
      have hz_pos : 0 < z := by linarith
      calc (2 * r ^ 3 * w) ^ 2
          = 4 * (r ^ 2) ^ 3 * w ^ 2 := by ring
        _ = 4 * t ^ 3 * z := by rw [hr2, hw2]
        _ < 4 * (x * y * z) * z := mul_lt_mul_of_pos_right (by linarith) hz_pos
        _ = z ^ 2 * (4 * x * y) := by ring
        _ ≤ z ^ 2 * (x + y) ^ 2 := mul_le_mul_of_nonneg_left hamgm (sq_nonneg z)
        _ = (z * (x + y)) ^ 2 := by ring
    have hlin_lt : 2 * r ^ 3 * w < z * (x + y) := by
      have h1 : 0 ≤ 2 * r ^ 3 * w := by positivity
      have h2 : 0 ≤ z * (x + y) := by nlinarith
      nlinarith
    have hfac1 : 0 < w - r := sub_pos.mpr hrw
    have hfac2 : 0 < 2 * r ^ 3 - r - w := by
      have hr3_ge : r ≤ r ^ 3 := by
        have hdiff : r ^ 3 - r = r * (r - 1) * (r + 1) := by ring
        have hprod : 0 ≤ r ^ 3 - r :=
          hdiff ▸ mul_nonneg (mul_nonneg hr_nonneg (sub_nonneg.mpr hr1)) (by linarith)
        linarith only [hprod]
      linarith only [hr3_ge, hwr3]
    have hprod_pos : 0 < (w - r) * (2 * r ^ 3 - r - w) := mul_pos hfac1 hfac2
    have hident : 2 * r ^ 3 * w - w ^ 2 = (2 * r ^ 4 - r ^ 2) + (w - r) * (2 * r ^ 3 - r - w) := by
      ring
    have hr4 : 2 * r ^ 4 - r ^ 2 = n := by
      calc 2 * r ^ 4 - r ^ 2
          = 2 * (r ^ 2) ^ 2 - r ^ 2 := by ring
        _ = 2 * t ^ 2 - t := by rw [hr2]
        _ = n := htn
    have hlt_lhs : n < 2 * r ^ 3 * w - w ^ 2 := by
      rw [← hr4, hident]
      linarith only [hprod_pos]
    linarith only [hlt_lhs, hlin_lt, hw2, hbound]

private lemma natCard_triple_le_neumann_aux {G : Type*} [Group G] [Finite G]
    {S T U : Set G} (h : Set.IsTripleProduct S T U)
    (hSU : Nat.card S ≤ Nat.card U) (hTU : Nat.card T ≤ Nat.card U) :
    ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ) ≤
      ((1 + Real.sqrt (1 + 8 * (Nat.card G : ℝ))) / 4) ^ 3 := by
  let n : ℝ := (Nat.card G : ℝ)
  let t : ℝ := (1 + Real.sqrt (1 + 8 * n)) / 4
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Nat.card_pos
  have hsqrt3 : 3 ≤ Real.sqrt (1 + 8 * n) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have ht1 : 1 ≤ t := by
    dsimp [t]
    linarith
  have htn : 2 * t ^ 2 - t = n := by
    have hsq : Real.sqrt (1 + 8 * n) ^ 2 = 1 + 8 * n := Real.sq_sqrt (by linarith)
    dsimp [t]
    nlinarith
  have hS_ne : Nonempty S := h.nonempty_left.to_subtype
  have hT_ne : Nonempty T := h.nonempty_mid.to_subtype
  have hS1 : 1 ≤ Nat.card S := Nat.card_pos
  have hT1 : 1 ≤ Nat.card T := Nat.card_pos
  have hsum : Nat.card U * (Nat.card T + Nat.card S - 1) ≤ Nat.card G :=
    h.swap_left_right.natCard_mul_add_sub_one_le
  have hsum_real : (Nat.card U : ℝ) * ((Nat.card S : ℝ) + (Nat.card T : ℝ) - 1) ≤ n := by
    have hsub_pos : 1 ≤ Nat.card T + Nat.card S := by omega
    have hcast : ((Nat.card U * (Nat.card T + Nat.card S - 1) : ℕ) : ℝ) ≤ n :=
      Nat.cast_le.mpr hsum
    rw [Nat.cast_mul, Nat.cast_sub hsub_pos, Nat.cast_add, Nat.cast_one,
      add_comm (Nat.card T : ℝ)] at hcast
    exact hcast
  have hres := neumann_real_bound
    (x := (Nat.card S : ℝ)) (y := (Nat.card T : ℝ)) (z := (Nat.card U : ℝ))
    (Nat.one_le_cast.mpr hS1) (Nat.one_le_cast.mpr hT1)
    (Nat.cast_le.mpr hSU) (Nat.cast_le.mpr hTU)
    ht1 htn hsum_real
  simpa [Nat.cast_mul, t, n] using hres

/-- **Neumann's universal capacity bound**: for every finite group `G`,
`(PaperLib.Group.tppCapacity G : ℝ) ≤ ((1 + √(1 + 8 * |G|)) / 4) ^ 3`. -/
theorem tppCapacity_le_neumannBound (G : Type*) [Group G] [Finite G] :
    (tppCapacity G : ℝ) ≤ ((1 + Real.sqrt (1 + 8 * (Nat.card G : ℝ))) / 4) ^ 3 := by
  rcases exists_isTripleProduct_natCard_eq_tppCapacity G with ⟨S, T, U, h, hcard⟩
  rw [← hcard]
  have hmax : (Nat.card S ≤ Nat.card U ∧ Nat.card T ≤ Nat.card U) ∨
      (Nat.card S ≤ Nat.card T ∧ Nat.card U ≤ Nat.card T) ∨
      (Nat.card T ≤ Nat.card S ∧ Nat.card U ≤ Nat.card S) := by
    omega
  rcases hmax with ⟨hSU, hTU⟩ | ⟨hST, hUT⟩ | ⟨hTS, hUS⟩
  · exact natCard_triple_le_neumann_aux h hSU hTU
  · have hswap := natCard_triple_le_neumann_aux h.swap_mid_right hST hUT
    calc ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ)
        = ((Nat.card S * Nat.card U * Nat.card T : ℕ) : ℝ) := by
            push_cast
            ring
      _ ≤ ((1 + Real.sqrt (1 + 8 * (Nat.card G : ℝ))) / 4) ^ 3 := hswap
  · have hrot := natCard_triple_le_neumann_aux h.rotate hTS hUS
    calc ((Nat.card S * Nat.card T * Nat.card U : ℕ) : ℝ)
        = ((Nat.card T * Nat.card U * Nat.card S : ℕ) : ℝ) := by
            push_cast
            ring
      _ ≤ ((1 + Real.sqrt (1 + 8 * (Nat.card G : ℝ))) / 4) ^ 3 := hrot

/-- For every nontrivial finite type `G`, Neumann's bound is strictly smaller than
`(|G| : ℝ) ^ (3 / 2)`. -/
theorem neumannBound_lt_rpow_three_halves (G : Type*) [Finite G] [Nontrivial G] :
    ((1 + Real.sqrt (1 + 8 * (Nat.card G : ℝ))) / 4) ^ 3 <
      (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) := by
  let n : ℝ := (Nat.card G : ℝ)
  have hn_gt1 : 1 < n := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hn_nonneg : 0 ≤ n := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hn_gt1
  have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_nonneg
  have hsq_lt : 1 + 8 * n < (4 * Real.sqrt n - 1) ^ 2 := by
    have hpos : 0 < 8 * Real.sqrt n * (Real.sqrt n - 1) :=
      mul_pos (by linarith) (sub_pos.mpr hsqrt_gt1)
    nlinarith
  have hsqrt_lt : Real.sqrt (1 + 8 * n) < 4 * Real.sqrt n - 1 :=
    (Real.sqrt_lt' (by linarith)).mpr hsq_lt
  have hbase_lt : (1 + Real.sqrt (1 + 8 * n)) / 4 < Real.sqrt n := by linarith
  have hbase_nonneg : 0 ≤ (1 + Real.sqrt (1 + 8 * n)) / 4 := by positivity
  have hpow_lt : ((1 + Real.sqrt (1 + 8 * n)) / 4) ^ 3 < Real.sqrt n ^ 3 :=
    pow_lt_pow_left₀ hbase_lt hbase_nonneg (by norm_num)
  have hrpow_eq : Real.sqrt n ^ 3 = n ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
    norm_num
  exact hpow_lt.trans_eq hrpow_eq

/-- For every nontrivial finite group `G`,
`(PaperLib.Group.tppCapacity G : ℝ) < (|G| : ℝ) ^ (3 / 2)`. -/
theorem tppCapacity_lt_natCard_rpow_three_halves (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    (tppCapacity G : ℝ) < (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) :=
  (tppCapacity_le_neumannBound G).trans_lt (neumannBound_lt_rpow_three_halves G)

end NeumannBound

/-! ### 5. Non-Abelian Benchmark Witness (`Equiv.Perm (Fin 3)`) -/

section PermFinThree

private lemma coe_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g : G} (hg : g * g = 1) :
    (_root_.Subgroup.zpowers g : Set G) = {1, g} := by
  let H : Subgroup G :=
    { carrier := {1, g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl (mul_one 1)
        · rw [_root_.Set.mem_singleton_iff.mp hb]
          exact Or.inr (one_mul g)
        · rw [_root_.Set.mem_singleton_iff.mp ha]
          exact Or.inr (mul_one g)
        · rw [_root_.Set.mem_singleton_iff.mp ha, _root_.Set.mem_singleton_iff.mp hb]
          exact Or.inl hg
      inv_mem' := by
        intro a ha
        rcases ha with rfl | ha
        · exact Or.inl inv_one
        · rw [_root_.Set.mem_singleton_iff.mp ha]
          exact Or.inr (inv_eq_of_mul_eq_one_right hg) }
  refine _root_.Set.Subset.antisymm ?_ ?_
  · have hle : _root_.Subgroup.zpowers g ≤ H := _root_.Subgroup.zpowers_le.mpr (Or.inr rfl)
    exact hle
  · intro x hx
    rcases hx with rfl | hx
    · exact (_root_.Subgroup.zpowers g).one_mem
    · rw [_root_.Set.mem_singleton_iff.mp hx]
      exact _root_.Subgroup.mem_zpowers g

private lemma natCard_zpowers_of_mul_self_eq_one {G : Type*} [Group G] {g : G}
    (hg : g * g = 1) (hne : g ≠ 1) :
    Nat.card (_root_.Subgroup.zpowers g) = 2 := by
  classical
  change Nat.card (_root_.Subgroup.zpowers g : Set G) = 2
  rw [coe_zpowers_of_mul_self_eq_one hg]
  let e : Bool ≃ ({1, g} : Set G) :=
    { toFun := fun b ↦ if b then ⟨g, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
      invFun := fun x ↦ decide (x.val = g)
      left_inv := fun b ↦ by
        cases b
        · simp [hne.symm]
        · simp
      right_inv := by
        rintro ⟨x, rfl | hx⟩
        · simp [hne.symm]
        · have hxg : x = g := _root_.Set.mem_singleton_iff.mp hx
          subst hxg
          simp }
  exact (Nat.card_congr e).symm.trans (by simp)

private lemma natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma neumannBound_perm_fin_three :
    ((1 + Real.sqrt (1 + 8 * (Nat.card (Equiv.Perm (Fin 3)) : ℝ))) / 4) ^ 3 = 8 := by
  rw [natCard_perm_fin_three]
  have h49 : (1 : ℝ) + 8 * ((6 : ℕ) : ℝ) = (7 : ℝ) ^ 2 := by norm_num
  rw [h49, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma tppCapacity_perm_fin_three_le :
    tppCapacity (Equiv.Perm (Fin 3)) ≤ 8 := by
  have hneumann := tppCapacity_le_neumannBound (Equiv.Perm (Fin 3))
  rw [neumannBound_perm_fin_three] at hneumann
  exact_mod_cast hneumann

/-- The subgroup TPP capacity of `Equiv.Perm (Fin 3)` equals `8`, attained by the three
transposition subgroups and matching Neumann's upper bound at `|G| = 6`. -/
theorem subgroupTppCapacity_perm_fin_three :
    subgroupTppCapacity (Equiv.Perm (Fin 3)) = 8 := by
  let τ₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let τ₀₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let S : Subgroup (Equiv.Perm (Fin 3)) := _root_.Subgroup.zpowers τ₀₁
  let T : Subgroup (Equiv.Perm (Fin 3)) := _root_.Subgroup.zpowers τ₁₂
  let U : Subgroup (Equiv.Perm (Fin 3)) := _root_.Subgroup.zpowers τ₀₂
  have h01_sq : τ₀₁ * τ₀₁ = 1 := Equiv.swap_mul_self 0 1
  have h12_sq : τ₁₂ * τ₁₂ = 1 := Equiv.swap_mul_self 1 2
  have h02_sq : τ₀₂ * τ₀₂ = 1 := Equiv.swap_mul_self 0 2
  have hS_mem : ∀ x, x ∈ S ↔ x = 1 ∨ x = τ₀₁ := fun x ↦ by
    change x ∈ (S : Set (Equiv.Perm (Fin 3))) ↔ x = 1 ∨ x = τ₀₁
    rw [coe_zpowers_of_mul_self_eq_one h01_sq]
    simp
  have hT_mem : ∀ x, x ∈ T ↔ x = 1 ∨ x = τ₁₂ := fun x ↦ by
    change x ∈ (T : Set (Equiv.Perm (Fin 3))) ↔ x = 1 ∨ x = τ₁₂
    rw [coe_zpowers_of_mul_self_eq_one h12_sq]
    simp
  have hU_mem : ∀ x, x ∈ U ↔ x = 1 ∨ x = τ₀₂ := fun x ↦ by
    change x ∈ (U : Set (Equiv.Perm (Fin 3))) ↔ x = 1 ∨ x = τ₀₂
    rw [coe_zpowers_of_mul_self_eq_one h02_sq]
    simp
  have htpp : Subgroup.IsTripleProduct S T U := by
    rw [Subgroup.isTripleProduct_iff]
    intro s hs t ht u hu hstu
    rcases (hS_mem s).mp hs with rfl | rfl <;>
      rcases (hT_mem t).mp ht with rfl | rfl <;>
      rcases (hU_mem u).mp hu with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 1) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 0) (by decide)
    · exact absurd (DFunLike.congr_fun hstu 1) (by decide)
  have hcardS : Nat.card S = 2 :=
    natCard_zpowers_of_mul_self_eq_one h01_sq fun h ↦
      absurd (DFunLike.congr_fun h 0) (by decide)
  have hcardT : Nat.card T = 2 :=
    natCard_zpowers_of_mul_self_eq_one h12_sq fun h ↦
      absurd (DFunLike.congr_fun h 1) (by decide)
  have hcardU : Nat.card U = 2 :=
    natCard_zpowers_of_mul_self_eq_one h02_sq fun h ↦
      absurd (DFunLike.congr_fun h 0) (by decide)
  have hge : 8 ≤ subgroupTppCapacity (Equiv.Perm (Fin 3)) := by
    have hle := htpp.natCard_mul_le_subgroupTppCapacity
    rwa [hcardS, hcardT, hcardU] at hle
  exact le_antisymm
    ((subgroupTppCapacity_le_tppCapacity (Equiv.Perm (Fin 3))).trans
      tppCapacity_perm_fin_three_le) hge

/-- The subset TPP capacity of `Equiv.Perm (Fin 3)` equals `8`. -/
theorem tppCapacity_perm_fin_three :
    tppCapacity (Equiv.Perm (Fin 3)) = 8 :=
  le_antisymm tppCapacity_perm_fin_three_le
    (subgroupTppCapacity_perm_fin_three ▸
      subgroupTppCapacity_le_tppCapacity (Equiv.Perm (Fin 3)))

/-- The subgroup TPP ratio of `Equiv.Perm (Fin 3)` equals `4 / 3`. -/
theorem subgroupTppRatio_perm_fin_three :
    subgroupTppRatio (Equiv.Perm (Fin 3)) = 4 / 3 := by
  rw [subgroupTppRatio_def, subgroupTppCapacity_perm_fin_three, natCard_perm_fin_three]
  norm_num

/-- The subset TPP ratio of `Equiv.Perm (Fin 3)` equals `4 / 3`. -/
theorem tppRatio_perm_fin_three :
    tppRatio (Equiv.Perm (Fin 3)) = 4 / 3 := by
  rw [tppRatio_def, tppCapacity_perm_fin_three, natCard_perm_fin_three]
  norm_num

/-- Neumann's universal capacity bound holds with equality on `Equiv.Perm (Fin 3)`. -/
theorem tppCapacity_perm_fin_three_eq_neumannBound :
    (tppCapacity (Equiv.Perm (Fin 3)) : ℝ) =
      ((1 + Real.sqrt (1 + 8 * (Nat.card (Equiv.Perm (Fin 3)) : ℝ))) / 4) ^ 3 := by
  rw [tppCapacity_perm_fin_three, neumannBound_perm_fin_three]
  norm_num

end PermFinThree

end Group

end PaperLib
