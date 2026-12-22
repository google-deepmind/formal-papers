module

public import PaperLib.GroupTheory.Coset.SubgroupCover
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import TauCeti.Algebra.Group.Primary.Decomposition

/-!
# Coprime-Order Product and Primary-Component Subgroup Covering Formulas

This module establishes product splitting and exact minimum/infimum formulas for subgroup covering
numbers (`Subgroup.coveringNumber` and `AddSubgroup.coveringNumber`) of coprime-order direct
products and finite commutative groups:

1. **Coprime-torsion and coprime-cardinality product formulas**: building on
   `AreCoprimeMulTorsion.eq_prod_map` and `AreCoprimeAddTorsion.eq_prod_map`, any finite subgroup
   cover of a direct product splits into Cartesian rectangles, giving
   `AreCoprimeMulTorsion.coveringNumber_prod`, `Subgroup.coveringNumber_prod_of_coprime`, and the
   cardinality-coprime splitting `Subgroup.eq_prod_map_of_coprime` (together with `@[to_additive]`
   counterparts).
2. **Finite product and primary-component infimum formulas**: for any finite family of pairwise
   coprime-order groups, `Subgroup.coveringNumber_pi_of_pairwise_coprime` reduces the covering
   number to `⨅ i, coveringNumber (G i)`, and combining with
   `TauCeti.AddCommGroup.primaryDecomposition` yields
   `AddSubgroup.coveringNumber_eq_iInf_primaryComponent` for any finite abelian group `A`.

## Main declarations

- `AreCoprimeMulTorsion.coveringNumber_prod`, `AreCoprimeAddTorsion.coveringNumber_prod`
- `Subgroup.eq_prod_map_of_coprime`, `AddSubgroup.eq_prod_map_of_coprime`
- `Subgroup.coveringNumber_prod_of_coprime`, `AddSubgroup.coveringNumber_prod_of_coprime`
- `Subgroup.coveringNumber_pi_of_pairwise_coprime`,
  `AddSubgroup.coveringNumber_pi_of_pairwise_coprime`
- `AddSubgroup.coveringNumber_eq_iInf_primaryComponent`

## References

* Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*, arXiv:2508.05455 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

section SetProductCover

/-- If `α₁ × α₂` is covered by `n` Cartesian rectangles `S₁ i ×ˢ S₂ i`, each proper in at least one
coordinate, then either a proper subfamily of `S₁` of size `≤ n` covers `α₁` or a proper subfamily
of `S₂` of size `≤ n` covers `α₂`. -/
private theorem exists_fin_cover_of_prod_cover {α₁ α₂ : Type*} {n : ℕ}
    (S₁ : Fin n → Set α₁) (S₂ : Fin n → Set α₂)
    (hne : ∀ i, S₁ i ≠ Set.univ ∨ S₂ i ≠ Set.univ)
    (hcov : (⋃ i, S₁ i ×ˢ S₂ i) = Set.univ) :
    (∃ (m : ℕ) (f : Fin m → Fin n),
      m ≤ n ∧ (∀ j, S₁ (f j) ≠ Set.univ) ∧ (⋃ j, S₁ (f j)) = Set.univ) ∨
    (∃ (m : ℕ) (g : Fin m → Fin n),
      m ≤ n ∧ (∀ j, S₂ (g j) ≠ Set.univ) ∧ (⋃ j, S₂ (g j)) = Set.univ) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ S₁ i ≠ Set.univ
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ S₂ i ≠ Set.univ
  have hAB : (⋃ i ∈ A, S₁ i) = Set.univ ∨ (⋃ j ∈ B, S₂ j) = Set.univ := by
    by_contra! hnot
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_compl.mpr hnot.1
    obtain ⟨x₂, hx₂⟩ := Set.nonempty_compl.mpr hnot.2
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (x₁, x₂))
    rcases hne k with hk₁ | hk₂
    · exact hx₁ (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₁⟩, hk.1⟩)
    · exact hx₂ (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₂⟩, hk.2⟩)
  rcases hAB with hA | hB
  · left
    let e := A.equivFin
    refine ⟨A.card, fun j ↦ (e.symm j).val, by simpa using A.card_le_univ,
      fun j ↦ (Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
    ext x₁; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hiA, hxi⟩ := Set.mem_iUnion₂.mp (hA.symm ▸ Set.mem_univ x₁)
    exact ⟨e ⟨i, hiA⟩, by simpa using hxi⟩
  · right
    let e := B.equivFin
    refine ⟨B.card, fun j ↦ (e.symm j).val, by simpa using B.card_le_univ,
      fun j ↦ (Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
    ext x₂; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hjB, hxj⟩ := Set.mem_iUnion₂.mp (hB.symm ▸ Set.mem_univ x₂)
    exact ⟨e ⟨j, hjB⟩, by simpa using hxj⟩

end SetProductCover

section TorsionCoprime

/-- **Exact minimum formula for coprime-torsion group products**: under
`AreCoprimeMulTorsion G₁ G₂`, `Subgroup.coveringNumber (G₁ × G₂)` equals the minimum of the
two factor covering numbers. -/
@[to_additive
  /-- **Exact minimum formula for coprime-torsion additive group products**: under
  `AreCoprimeAddTorsion G₁ G₂`, `AddSubgroup.coveringNumber (G₁ × G₂)` equals the minimum of the
  two factor covering numbers. -/]
theorem AreCoprimeMulTorsion.coveringNumber_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) :
    Subgroup.coveringNumber (G₁ × G₂) =
      min (Subgroup.coveringNumber G₁) (Subgroup.coveringNumber G₂) := by
  refine le_antisymm
    (le_min
      (Subgroup.coveringNumber_le_of_surjective (MonoidHom.fst G₁ G₂) fun x ↦ ⟨(x, 1), rfl⟩)
      (Subgroup.coveringNumber_le_of_surjective (MonoidHom.snd G₁ G₂) fun y ↦ ⟨(1, y), rfl⟩)) ?_
  rw [Subgroup.le_coveringNumber_iff]
  intro n H hproper hcov
  let H₁ : Fin n → Subgroup G₁ := fun i ↦ (H i).map (MonoidHom.fst G₁ G₂)
  let H₂ : Fin n → Subgroup G₂ := fun i ↦ (H i).map (MonoidHom.snd G₁ G₂)
  have hsplit : ∀ i, H i = (H₁ i).prod (H₂ i) := fun i ↦ hcop.eq_prod_map (H i)
  have hne : ∀ i, (H₁ i : Set G₁) ≠ Set.univ ∨ (H₂ i : Set G₂) ≠ Set.univ := by
    intro i; by_contra! hboth
    exact hproper i (by
      rw [hsplit i, SetLike.coe_injective (hboth.1.trans Subgroup.coe_top.symm),
        SetLike.coe_injective (hboth.2.trans Subgroup.coe_top.symm), Subgroup.top_prod_top])
  have hcov_prod : (⋃ i, (H₁ i : Set G₁) ×ˢ (H₂ i : Set G₂)) = Set.univ := by
    simpa only [← Subgroup.coe_prod, ← hsplit] using hcov
  rcases exists_fin_cover_of_prod_cover (fun i ↦ (H₁ i : Set G₁)) (fun i ↦ (H₂ i : Set G₂))
      hne hcov_prod with ⟨m, f, hmn, hprop₁, hcov₁⟩ | ⟨m, g, hmn, hprop₂, hcov₂⟩
  · refine (min_le_left _ _).trans ((Subgroup.coveringNumber_le_of_cover (fun j ↦ H₁ (f j))
      (fun j htop ↦ hprop₁ j (htop ▸ Subgroup.coe_top)) hcov₁).trans (Nat.cast_le.mpr hmn))
  · refine (min_le_right _ _).trans ((Subgroup.coveringNumber_le_of_cover (fun j ↦ H₂ (g j))
      (fun j htop ↦ hprop₂ j (htop ▸ Subgroup.coe_top)) hcov₂).trans (Nat.cast_le.mpr hmn))

end TorsionCoprime

namespace Subgroup

section CoprimeProd

/-- If `(Nat.card G₁).Coprime (Nat.card G₂)`, then either one factor is a subsingleton or both
factors satisfy `AreCoprimeMulTorsion G₁ G₂`; in particular every subgroup `H` of `G₁ × G₂` equals
the product of its coordinate projections `(H.map fst).prod (H.map snd)`. -/
@[to_additive eq_prod_map_of_coprime /-- If `(Nat.card G₁).Coprime (Nat.card G₂)`, every additive
subgroup `H` of `G₁ × G₂` equals the product of its coordinate projections
`(H.map fst).prod (H.map snd)`. -/]
theorem eq_prod_map_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) (H : Subgroup (G₁ × G₂)) :
    H = (H.map (MonoidHom.fst G₁ G₂)).prod (H.map (MonoidHom.snd G₁ G₂)) := by
  by_cases h1 : Nat.card G₁ = 0
  · have h2 : Nat.card G₂ = 1 := by simpa [h1] using hcop
    have : Subsingleton G₂ := Nat.card_eq_one_iff_unique.mp h2 |>.1
    refine le_antisymm (fun x hx ↦ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) ?_
    rintro ⟨x₁, y₂⟩ ⟨⟨⟨x₁', y₁'⟩, hx₁, hx₁_eq⟩, -⟩
    have hx1 : x₁' = x₁ := hx₁_eq
    have hy2 : y₁' = y₂ := Subsingleton.elim y₁' y₂
    rwa [← hx1, ← hy2]
  · by_cases h2 : Nat.card G₂ = 0
    · have h1' : Nat.card G₁ = 1 := by simpa [h2] using hcop
      have : Subsingleton G₁ := Nat.card_eq_one_iff_unique.mp h1' |>.1
      refine le_antisymm (fun x hx ↦ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) ?_
      rintro ⟨x₁, y₂⟩ ⟨-, ⟨⟨x₂', y₂'⟩, hy₂, hy₂_eq⟩⟩
      have hx1 : x₂' = x₁ := Subsingleton.elim x₂' x₁
      have hy2 : y₂' = y₂ := hy₂_eq
      rwa [← hx1, ← hy2]
    · have _ : Finite G₁ := Nat.finite_of_card_ne_zero h1
      have _ : Finite G₂ := Nat.finite_of_card_ne_zero h2
      have htor : AreCoprimeMulTorsion G₁ G₂ := by
        refine ⟨fun g₁ ↦ isOfFinOrder_of_finite g₁, fun g₂ ↦ isOfFinOrder_of_finite g₂,
          fun g₁ g₂ ↦ hcop.coprime_dvd_left (_root_.orderOf_dvd_natCard g₁) |>.coprime_dvd_right
            (_root_.orderOf_dvd_natCard g₂)⟩
      exact htor.eq_prod_map H

/-- **Exact minimum formula for coprime-order group products**: if `(Nat.card G₁).Coprime
(Nat.card G₂)`, then `coveringNumber (G₁ × G₂) = min (coveringNumber G₁) (coveringNumber G₂)`. -/
@[to_additive coveringNumber_prod_of_coprime /-- **Exact minimum formula for coprime-order additive
group products**: if `(Nat.card G₁).Coprime (Nat.card G₂)`, then
`AddSubgroup.coveringNumber (G₁ × G₂) = min (AddSubgroup.coveringNumber G₁)
(AddSubgroup.coveringNumber G₂)`. -/]
theorem coveringNumber_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    coveringNumber (G₁ × G₂) = min (coveringNumber G₁) (coveringNumber G₂) := by
  by_cases h1 : Nat.card G₁ = 0
  · have h2 : Nat.card G₂ = 1 := by simpa [h1] using hcop
    have : Subsingleton G₂ := Nat.card_eq_one_iff_unique.mp h2 |>.1
    have e : G₁ × G₂ ≃* G₁ :=
      { toFun := Prod.fst, invFun := fun x ↦ (x, 1),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _),
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    rw [coveringNumber_congr e, coveringNumber_eq_top_of_subsingleton (G := G₂), min_top_right]
  · by_cases h2 : Nat.card G₂ = 0
    · have h1' : Nat.card G₁ = 1 := by simpa [h2] using hcop
      have : Subsingleton G₁ := Nat.card_eq_one_iff_unique.mp h1' |>.1
      have e : G₁ × G₂ ≃* G₂ :=
        { toFun := Prod.snd, invFun := fun y ↦ (1, y),
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl,
          right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      rw [coveringNumber_congr e, coveringNumber_eq_top_of_subsingleton (G := G₁),
        min_top_left]
    · have _ : Finite G₁ := Nat.finite_of_card_ne_zero h1
      have _ : Finite G₂ := Nat.finite_of_card_ne_zero h2
      have htor : AreCoprimeMulTorsion G₁ G₂ :=
        ⟨fun g₁ ↦ isOfFinOrder_of_finite g₁, fun g₂ ↦ isOfFinOrder_of_finite g₂,
          fun g₁ g₂ ↦ hcop.coprime_dvd_left (_root_.orderOf_dvd_natCard g₁) |>.coprime_dvd_right
            (_root_.orderOf_dvd_natCard g₂)⟩
      exact htor.coveringNumber_prod

@[to_additive]
private def piFinsetInsertMulEquiv {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    {a : ι} {t : Finset ι} (ha : a ∉ t) :
    (∀ i : ↥(insert a t), G i.val) ≃* G a × (∀ j : ↥t, G j.val) where
  toFun f := (f ⟨a, Finset.mem_insert_self a t⟩, fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem
      j.property⟩)
  invFun p i :=
    if h : i.val = a then Eq.rec (motive := fun x _ ↦ G x) p.1 h.symm
    else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
  left_inv f := by
    ext ⟨i, hi⟩
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    refine Prod.ext (by simp) ?_
    ext ⟨j, hj⟩
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    simp [hja]
  map_mul' _ _ := rfl

/-- **Exact infimum formula for finite products of pairwise coprime-order groups**. -/
@[to_additive /-- **Exact infimum formula for finite products of pairwise coprime-order additive
groups**. -/]
theorem coveringNumber_pi_of_pairwise_coprime {ι : Type*} [Finite ι] (G : ι → Type*)
    [∀ i, Group (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    coveringNumber (∀ i, G i) = ⨅ i, coveringNumber (G i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι,
      coveringNumber (∀ i : ↥s, G i.val) = ⨅ i ∈ s, coveringNumber (G i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coveringNumber_eq_top_of_subsingleton]
    | @insert a t ha ih =>
      have hcop_prod : (Nat.card (G a)).Coprime (Nat.card (∀ j : ↥t, G j.val)) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_right fun j _ ↦ hcop (fun h ↦ ha (h ▸ j.property))
      rw [coveringNumber_congr (piFinsetInsertMulEquiv G ha),
        coveringNumber_prod_of_coprime hcop_prod, ih, Finset.iInf_insert]
  let univEquiv : (∀ i, G i) ≃* (∀ i : ↥(Finset.univ : Finset ι), G i.val) :=
    { toFun := fun f i ↦ f i.val
      invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [coveringNumber_congr univEquiv, key Finset.univ]
  simp

end CoprimeProd

end Subgroup

namespace AddSubgroup

/-- For any finite commutative additive group `A`, `AddSubgroup.coveringNumber A` equals the
infimum of `AddSubgroup.coveringNumber (AddCommGroup.primaryComponent A p.1)` over prime factors
`p` of `Nat.card A`. -/
theorem coveringNumber_eq_iInf_primaryComponent (A : Type*) [AddCommGroup A] [Finite A] :
    coveringNumber A =
      ⨅ p : (Nat.card A).primeFactors, coveringNumber (AddCommGroup.primaryComponent A p.val) := by
  rw [← (TauCeti.AddCommGroup.primaryDecomposition A).addSubgroupCoveringNumber_eq]
  refine coveringNumber_pi_of_pairwise_coprime _ fun p q hpq ↦ ?_
  dsimp only
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  rw [TauCeti.AddCommGroup.natCard_primaryComponent A hp,
    TauCeti.AddCommGroup.natCard_primaryComponent A hq]
  exact ((Nat.coprime_primes hp hq).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _

end AddSubgroup
