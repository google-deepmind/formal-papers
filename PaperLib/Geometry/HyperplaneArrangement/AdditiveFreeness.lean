/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditionDeletion
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Combinatorial Invariance, Additive Freeness, and Subspace Avoidance for Arrangements

This module develops three foundational pillars for central hyperplane arrangements
`A : Finset (ℙ K (Module.Dual K V))` over arbitrary fields:

1. **Intersection-lattice combinatorics under order isomorphisms**: atoms of `Flat A` correspond
   bijectively to hyperplanes of `A`; any order isomorphism `φ : Flat A ≃o Flat B` (across
   possibly distinct fields `K₁, K₂` and ambient spaces `V₁, V₂`) induces a canonical hyperplane
   bijection `flatOrderIsoHyperplaneEquiv φ : A ≃ B`, preserves flat ranks, arrangement rank,
   modular pairs, modular flats, supersolvability, Möbius values, essentialized characteristic
   polynomials, subarrangement flat lattices (`flatOrderIsoSubarrangement`), restriction flat
   lattices (`flatOrderIsoRestrictOfOrderIso`), and center-containment relations.
2. **Combinatorial invariance of inductive freeness**: if `Flat A ≃o Flat B` for central
   arrangements in finite-dimensional vector spaces (over possibly different fields), then `A` is
   inductively free if and only if `B` is inductively free, and their essentializations share the
   same multiset of exponents.
3. **Additively free arrangements and subspace avoidance**: free filtrations (`IsFreeFiltration`),
   additive freeness (`IsAdditivelyFree`), the hierarchy
   `IsSupersolvable → IsInductivelyFree → IsAdditivelyFree → IsFreeCentral`, equivalence of
   additive and inductive freeness in ambient dimension at most `3`, and linear subspace avoidance
   over infinite fields (`subspace_subset_biUnion_iff_of_infinite`), together with sharpness over
   `ZMod 2`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Atoms and lattice isomorphisms**: `Flat.ofHyperplane_injective`, `Flat.rank_eq_zero_iff`,
  `Flat.isAtom_iff_rank_eq_one`, `Flat.isAtom_iff_exists_hyperplane`,
  `flatOrderIsoHyperplaneEquiv`, `flatOrderIso_card_eq`, `flatOrderIso_rank_eq`,
  `flatOrderIso_arrangement_rank_eq`, `flatOrderIso_mobius_eq`,
  `flatOrderIso_charPolyCentral_essentialize_eq`, `flatOrderIso_charPolyCentral_mul_eq`,
  `mapSubarrangement`, `rank_mapSubarrangement`, `center_mapSubarrangement_le_hyperplane_iff`,
  `flatOrderIsoSubarrangement`, `flatOrderIsoRestrictOfOrderIso`,
  `card_restrictCentral_insert_mapSubarrangement`, `isSupersolvable_iff_of_flatOrderIso`.
- **Combinatorial invariance of inductive freeness**: `rank_restrictCentral`,
  `IsInductivelyFree.of_flatOrderIso`, `isInductivelyFree_iff_of_flatOrderIso`,
  `IsInductivelyFree.exponents_essentialize_eq_of_flatOrderIso`,
  `IsInductivelyFree.exponents_eq_of_flatOrderIso_of_finrank_eq`.
- **Additive freeness**: `IsFreeFiltration`, `IsAdditivelyFree`, `IsAdditivelyFree.isFreeCentral`,
  `isAdditivelyFree_empty`, `isAdditivelyFree_mapCentral_iff`, `IsAdditivelyFree.of_erase`,
  `isAdditivelyFree_iff_exists_erase`, `IsInductivelyFree.isAdditivelyFree`,
  `IsSupersolvable.isAdditivelyFree`, `isAdditivelyFree_of_rank_le_two`,
  `isAdditivelyFree_of_finrank_le_two`,
  `isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three`,
  `isInductivelyFree_iff_isAdditivelyFree_of_finrank_eq_three`.
- **Subspace avoidance and witnesses**: `subspace_subset_biUnion_iff_of_infinite`,
  `center_subset_biUnion_hyperplane_iff_of_infinite`, `isAdditivelyFree_coordPlanesCentral`,
  `not_isAdditivelyFree_genericFourPlanesCentral`, `exists_subspace_subset_biUnion_not_le_zmod2`.

## Source correspondence

- Orlik, P., Terao, H. (1992), *Arrangements of Hyperplanes*, Grundlehren der mathematischen
  Wissenschaften, Vol. 300, Springer-Verlag.
- Eisenbud, D. (1995), *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts
  in Mathematics, Vol. 150, Springer-Verlag.
- Cuntz, M., Hoge, T. (2015), *Freeable arrangements*, *Proc. Amer. Math. Soc.* 143, 35–43.
- Abe, T. (2019), *Addition–deletion theorem for free hyperplane arrangements and combinatorics*,
  *J. Algebra* 519, 1–19.

## References

* Torsten Hoge, Gerhard Roehrle, *MAT-Freeness is not combinatorial*, arXiv:2512.04613 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_injective mem_hyperplane_iff_rep
  finrank_quotient_hyperplane)

/-! ### 1. Atoms and Lattice-Isomorphism Combinatorics of `Flat A` -/

section AtomsAndCovering
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The map sending each hyperplane of `A` to its rank-`1` flat in `Flat A` is injective. -/
theorem Flat.ofHyperplane_injective (A : Finset (ℙ K (Dual K V))) :
    Function.Injective fun x : A ↦ Flat.ofHyperplane A x.property := fun _ _ h ↦
  Subtype.ext <| hyperplane_injective <| by
    simpa [Flat.subspace_ofHyperplane] using congrArg Flat.subspace h

/-- A flat in `Flat A` has rank `0` if and only if it is the bottom flat `⊥`. -/
@[simp] theorem Flat.rank_eq_zero_iff {A : Finset (ℙ K (Dual K V))} {X : Flat A} :
    X.rank = 0 ↔ X = ⊥ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ Flat.rank_bot A⟩
  have hlt := Flat.rank_lt_of_lt (bot_lt_iff_ne_bot.mpr hne)
  rw [Flat.rank_bot, h] at hlt
  exact lt_irrefl 0 hlt

/-- Every hyperplane `H ∈ A` determines an atom of `Flat A`. -/
theorem Flat.isAtom_ofHyperplane {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : IsAtom (Flat.ofHyperplane A hH) := by
  refine ⟨fun h ↦ by have := congrArg Flat.rank h; simp at this, fun Y hY ↦ ?_⟩
  have hlt := Flat.rank_lt_of_lt hY
  rw [Flat.rank_ofHyperplane] at hlt
  exact Flat.rank_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)

/-- A flat of `A` is an atom of `Flat A` if and only if its rank is `1`. -/
theorem Flat.isAtom_iff_rank_eq_one {A : Finset (ℙ K (Dual K V))} {X : Flat A} :
    IsAtom X ↔ X.rank = 1 := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hpos : 0 < X.rank := Nat.pos_of_ne_zero (mt Flat.rank_eq_zero_iff.mp hX.1)
    have hne : (localize A X.subspace).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hem ↦ by
      have hr := rank_localize_flat X
      rw [hem, rank_empty] at hr
      omega
    obtain ⟨H, hH⟩ := hne
    obtain ⟨hHA, hle⟩ := mem_localize_iff.mp hH
    have hle' : Flat.ofHyperplane A hHA ≤ X := (Flat.ofHyperplane_le_iff hHA).mpr hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · rw [← heq, Flat.rank_ofHyperplane]
    · exact absurd (hX.2 _ hlt) (Flat.isAtom_ofHyperplane hHA).1
  · obtain ⟨H, hH, rfl⟩ := Flat.exists_ofHyperplane_eq_of_rank_one hX
    exact Flat.isAtom_ofHyperplane hH

/-- A flat of `A` is an atom of `Flat A` if and only if it is induced by a hyperplane in `A`. -/
theorem Flat.isAtom_iff_exists_hyperplane {A : Finset (ℙ K (Dual K V))} {X : Flat A} :
    IsAtom X ↔ ∃ (H : ℙ K (Dual K V)) (hH : H ∈ A), Flat.ofHyperplane A hH = X := by
  rw [Flat.isAtom_iff_rank_eq_one]
  exact ⟨Flat.exists_ofHyperplane_eq_of_rank_one,
    fun ⟨_, hH, h⟩ ↦ h ▸ Flat.rank_ofHyperplane A hH⟩

/-- Inclusion of subarrangements induces inclusion of flat finsets. -/
theorem flatFinset_mono {S A : Finset (ℙ K (Dual K V))} (hS : S ⊆ A) :
    flatFinset S ⊆ flatFinset A := fun _ hX ↦ by
  obtain ⟨T, hTS, rfl⟩ := mem_flatFinset_iff.mp hX
  exact mem_flatFinset_iff.mpr ⟨T, hTS.trans hS, rfl⟩

private lemma rank_eq_add_one_of_covBy {A : Finset (ℙ K (Dual K V))} {X Y : Flat A}
    (h : X ⋖ Y) : Y.rank = X.rank + 1 := by
  classical
  have hnsub : ¬ localize A Y.subspace ⊆ localize A X.subspace := fun hsub ↦ by
    have hle : X.subspace ≤ Y.subspace := by
      rw [← center_localize_flat X, ← center_localize_flat Y]
      exact center_mono hsub
    exact not_le_of_gt (Flat.lt_iff.mp h.lt) hle
  obtain ⟨H, hHY, hHX⟩ := Finset.not_subset.mp hnsub
  obtain ⟨hHA, hYleH⟩ := mem_localize_iff.mp hHY
  have hnXleH : ¬ Flat.ofHyperplane A hHA ≤ X := fun hle ↦
    hHX (mem_localize_iff.mpr ⟨hHA, (Flat.ofHyperplane_le_iff hHA).mp hle⟩)
  let Z : Flat A := X ⊔ Flat.ofHyperplane A hHA
  have hXZ : X < Z := lt_of_le_of_ne le_sup_left fun heq ↦ hnXleH (heq ▸ le_sup_right)
  have hZY : Z ≤ Y := sup_le h.le ((Flat.ofHyperplane_le_iff hHA).mpr hYleH)
  have hZY_eq : Z = Y := eq_of_le_of_not_lt hZY (h.2 hXZ)
  have hmod := Flat.rank_sup_add_rank_inf_le X (Flat.ofHyperplane A hHA)
  rw [Flat.rank_ofHyperplane] at hmod
  have hlt := Flat.rank_lt_of_lt hXZ
  change Z.rank + _ ≤ _ at hmod
  rw [← hZY_eq]
  omega

private lemma exists_covBy_of_ne_bot {A : Finset (ℙ K (Dual K V))} {X : Flat A} (hX : X ≠ ⊥) :
    ∃ Y : Flat A, Y ⋖ X := by
  classical
  let S : Finset (Flat A) := Finset.univ.filter (· < X)
  have hbot : (⊥ : Flat A) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hX⟩
  obtain ⟨Y, hYS, hmax⟩ := Finset.exists_max_image S Flat.rank ⟨⊥, hbot⟩
  refine ⟨Y, (Finset.mem_filter.mp hYS).2, fun Z hYZ hZX ↦ ?_⟩
  have hZS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZX⟩
  exact not_lt_of_ge (hmax Z hZS) (Flat.rank_lt_of_lt hYZ)

private lemma subspace_finset_sup {A : Finset (ℙ K (Dual K V))} {α : Type*} (s : Finset α)
    (f : α → Flat A) : (s.sup f).subspace = ⨅ a ∈ s, (f a).subspace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Flat.subspace_sup, ih, Finset.iInf_insert]

/-- For any `H ∈ A`, restricting `A` to `H` decreases the arrangement rank by `1`. -/
theorem rank_restrictCentral {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    rank (restrictCentral A H) + 1 = rank A := by
  let f : ↥(hyperplane H) →ₗ[K] V ⧸ center A := (center A).mkQ.comp (hyperplane H).subtype
  have hker : LinearMap.ker f = center (restrictCentral A H) := by
    rw [center_restrictCentral]
    ext ⟨v, hv⟩
    simp [f]
  have hrange : LinearMap.range f = (hyperplane H).map (center A).mkQ := by
    ext q
    simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.val, u.property, hu⟩, fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, hq⟩⟩
  have hquot : rank (restrictCentral A H) = finrank K ↥((hyperplane H).map (center A).mkQ) := by
    rw [rank_def, ← hker, ← hrange]
    exact (LinearMap.quotKerEquivRange f).finrank_eq
  have hcodim : finrank K ((V ⧸ center A) ⧸ (hyperplane H).map (center A).mkQ) = 1 := by
    rw [(Submodule.quotientQuotientEquivQuotient (center A) (hyperplane H)
      (center_le_hyperplane hH)).finrank_eq]
    exact finrank_quotient_hyperplane H
  have hsum := Submodule.finrank_quotient_add_finrank ((hyperplane H).map (center A).mkQ)
  rw [hcodim, ← hquot, ← rank_def] at hsum
  omega

end AtomsAndCovering

section FlatOrderIso
variable {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Field K₂] [AddCommGroup V₂] [Module K₂ V₂]
  {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}

private lemma isAtom_orderIso {α β : Type*} [PartialOrder α] [OrderBot α]
    [PartialOrder β] [OrderBot β] (φ : α ≃o β) {x : α} (hx : IsAtom x) : IsAtom (φ x) := by
  refine ⟨fun h ↦ hx.1 (φ.injective (h.trans (map_bot φ).symm)), fun y hy ↦ ?_⟩
  have hlt : φ.symm y < x := by
    simpa using (OrderIso.lt_iff_lt φ.symm).mpr hy
  simpa [hx.2 (φ.symm y) hlt] using (φ.apply_symm_apply y).symm

private noncomputable def flatOrderIsoHyperplaneFun (φ : Flat A ≃o Flat B) (x : A) : B :=
  have hex : ∃ y : B, Flat.ofHyperplane B y.property = φ (Flat.ofHyperplane A x.property) := by
    obtain ⟨H', hH', hEq⟩ := Flat.isAtom_iff_exists_hyperplane.mp
      (isAtom_orderIso φ (Flat.isAtom_ofHyperplane x.property))
    exact ⟨⟨H', hH'⟩, hEq⟩
  Classical.choose hex

private lemma flatOrderIsoHyperplaneFun_spec (φ : Flat A ≃o Flat B) (x : A) :
    Flat.ofHyperplane B (flatOrderIsoHyperplaneFun φ x).property =
        φ (Flat.ofHyperplane A x.property) := by
  have hex : ∃ y : B, Flat.ofHyperplane B y.property = φ (Flat.ofHyperplane A x.property) := by
    obtain ⟨H', hH', hEq⟩ := Flat.isAtom_iff_exists_hyperplane.mp
      (isAtom_orderIso φ (Flat.isAtom_ofHyperplane x.property))
    exact ⟨⟨H', hH'⟩, hEq⟩
  exact Classical.choose_spec hex

/-- An order isomorphism `φ : Flat A ≃o Flat B` between intersection lattices induces a canonical
bijection `A ≃ B` between the hyperplanes of `A` and `B`. -/
noncomputable def flatOrderIsoHyperplaneEquiv (φ : Flat A ≃o Flat B) : A ≃ B where
  toFun := flatOrderIsoHyperplaneFun φ
  invFun := flatOrderIsoHyperplaneFun φ.symm
  left_inv x := Flat.ofHyperplane_injective A <| by
    dsimp only
    rw [flatOrderIsoHyperplaneFun_spec φ.symm, flatOrderIsoHyperplaneFun_spec φ,
      φ.symm_apply_apply]
  right_inv y := Flat.ofHyperplane_injective B <| by
    dsimp only
    rw [flatOrderIsoHyperplaneFun_spec φ, flatOrderIsoHyperplaneFun_spec φ.symm,
      φ.apply_symm_apply]

@[simp] theorem flatOrderIsoHyperplaneEquiv_ofHyperplane (φ : Flat A ≃o Flat B) (x : A) :
    φ (Flat.ofHyperplane A x.property) =
        Flat.ofHyperplane B (flatOrderIsoHyperplaneEquiv φ x).property :=
  (flatOrderIsoHyperplaneFun_spec φ x).symm

@[simp] theorem flatOrderIsoHyperplaneEquiv_symm (φ : Flat A ≃o Flat B) :
    (flatOrderIsoHyperplaneEquiv φ).symm = flatOrderIsoHyperplaneEquiv φ.symm := by rfl

/-- Central arrangements with order-isomorphic intersection lattices have the same number of
hyperplanes. -/
theorem flatOrderIso_card_eq (φ : Flat A ≃o Flat B) : A.card = B.card := by
  simpa using Fintype.card_congr (flatOrderIsoHyperplaneEquiv φ)

private lemma covBy_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (φ : α ≃o β)
    {x y : α} (h : x ⋖ y) : φ x ⋖ φ y := by
  refine ⟨φ.lt_iff_lt.mpr h.1, fun z hxz hzy ↦ @h.2 (φ.symm z) ?_ ?_⟩
  · simpa using φ.symm.lt_iff_lt.mpr hxz
  · simpa using φ.symm.lt_iff_lt.mpr hzy

/-- Every order isomorphism between intersection lattices preserves flat ranks. -/
@[simp] theorem flatOrderIso_rank_eq (φ : Flat A ≃o Flat B) (X : Flat A) :
    (φ X).rank = X.rank := by
  suffices ∀ n : ℕ, ∀ Z : Flat A, Z.rank = n → (φ Z).rank = n from this X.rank X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z hZn
    by_cases hbot : Z = ⊥
    · subst hbot
      rw [map_bot, Flat.rank_bot, ← hZn, Flat.rank_bot]
    · obtain ⟨Y, hcov⟩ := exists_covBy_of_ne_bot hbot
      have hrankZ := rank_eq_add_one_of_covBy hcov
      have hrankφZ := rank_eq_add_one_of_covBy (covBy_orderIso φ hcov)
      have hYlt : Y.rank < n := by omega
      rw [hrankφZ, ih Y.rank hYlt Y rfl]
      omega

/-- Central arrangements with order-isomorphic intersection lattices have equal rank. -/
theorem flatOrderIso_arrangement_rank_eq (φ : Flat A ≃o Flat B) : rank A = rank B := by
  rw [← Flat.rank_top A, ← Flat.rank_top B, ← map_top φ, flatOrderIso_rank_eq]

/-- Order isomorphisms between intersection lattices preserve modular pairs of flats. -/
theorem isModularPair_iff_of_flatOrderIso (φ : Flat A ≃o Flat B) (X Y : Flat A) :
    IsModularPair B (φ X) (φ Y) ↔ IsModularPair A X Y := by
  rw [isModularPair_def, isModularPair_def, ← map_sup φ, ← map_inf φ,
    flatOrderIso_rank_eq, flatOrderIso_rank_eq, flatOrderIso_rank_eq, flatOrderIso_rank_eq]

/-- Order isomorphisms between intersection lattices preserve modular flats. -/
theorem isModularFlat_iff_of_flatOrderIso (φ : Flat A ≃o Flat B) (X : Flat A) :
    IsModularFlat B (φ X) ↔ IsModularFlat A X := by
  rw [isModularFlat_def, isModularFlat_def]
  refine ⟨fun h Y ↦ (isModularPair_iff_of_flatOrderIso φ X Y).mp (h (φ Y)), fun h Z ↦ ?_⟩
  simpa using (isModularPair_iff_of_flatOrderIso φ X (φ.symm Z)).mpr (h (φ.symm Z))

/-- Supersolvability of a central hyperplane arrangement is an invariant of its intersection
lattice across arbitrary fields and ambient vector spaces. -/
theorem IsSupersolvable.of_flatOrderIso (φ : Flat A ≃o Flat B) (hA : IsSupersolvable A) :
    IsSupersolvable B := by
  obtain ⟨c, hc0, hclast, hcmono, hcrank, hcmod⟩ := (isSupersolvable_def A).mp hA
  have hrk : rank A = rank B := flatOrderIso_arrangement_rank_eq φ
  refine (isSupersolvable_def B).mpr
    ⟨fun i ↦ φ (c (i.cast (congrArg (· + 1) hrk.symm))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hc0]
  · simp [Fin.cast_last, hclast]
  · intro i j hij
    exact φ.lt_iff_lt.mpr (hcmono hij)
  · intro i
    rw [flatOrderIso_rank_eq, hcrank]
    rfl
  · intro i
    exact (isModularFlat_iff_of_flatOrderIso φ _).mpr (hcmod _)

/-- Two central arrangements with isomorphic intersection lattices are simultaneously
supersolvable or non-supersolvable. -/
theorem isSupersolvable_iff_of_flatOrderIso (φ : Flat A ≃o Flat B) :
    IsSupersolvable A ↔ IsSupersolvable B :=
  ⟨IsSupersolvable.of_flatOrderIso φ, IsSupersolvable.of_flatOrderIso φ.symm⟩

/-- Every order isomorphism between intersection lattices preserves the Möbius function. -/
theorem flatOrderIso_mobius_eq (φ : Flat A ≃o Flat B) (X Y : Flat A) :
    mobius B (φ X) (φ Y) = mobius A X Y := by
  classical
  suffices ∀ n : ℕ, ∀ Z : Flat A, Z.rank = n → mobius B (φ X) (φ Z) = mobius A X Z from
    this Y.rank Y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z hZn
    by_cases hle : X ≤ Z
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [mobius_self, mobius_self]
      · rw [mobius_eq_neg_sum_Ico (φ.lt_iff_lt.mpr hlt), mobius_eq_neg_sum_Ico hlt]
        congr 1
        refine Finset.sum_bij (fun W _ ↦ φ.symm W) (fun W hW ↦ ?_)
          (fun _ _ _ _ h ↦ φ.symm.injective h)
          (fun U hU ↦ ⟨φ U, ?_, φ.symm_apply_apply U⟩) fun W hW ↦ ?_
        · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hW
          exact Finset.mem_Ico.mpr
            ⟨by simpa using φ.symm.le_iff_le.mpr h1, by simpa using φ.symm.lt_iff_lt.mpr h2⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hU
          exact Finset.mem_Ico.mpr ⟨φ.le_iff_le.mpr h1, φ.lt_iff_lt.mpr h2⟩
        · have hltZ : φ.symm W < Z := by
            simpa using φ.symm.lt_iff_lt.mpr (Finset.mem_Ico.mp hW).2
          have hrlt : (φ.symm W).rank < n := hZn ▸ Flat.rank_lt_of_lt hltZ
          simpa using ih (φ.symm W).rank hrlt (φ.symm W) rfl
    · rw [mobius_of_not_le (mt φ.le_iff_le.mp hle), mobius_of_not_le hle]

/-- Central arrangements with isomorphic intersection lattices in ambient vector spaces of equal
finite dimension have the same characteristic polynomial. -/
theorem flatOrderIso_charPolyCentral_eq_of_finrank_eq [Module.Finite K₁ V₁] [Module.Finite K₂ V₂]
    (φ : Flat A ≃o Flat B) (hdim : finrank K₁ V₁ = finrank K₂ V₂) :
    charPolyCentral A = charPolyCentral B := by
  rw [charPolyCentral_def, charPolyCentral_def]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun X ↦ ?_
  have hm : mobius A ⊥ X = mobius B ⊥ (φ X) := by
    rw [← flatOrderIso_mobius_eq φ ⊥ X, map_bot]
  have hd1 := Submodule.finrank_quotient_add_finrank X.subspace
  have hd2 := Submodule.finrank_quotient_add_finrank (φ X).subspace
  rw [← Flat.rank_def] at hd1 hd2
  have hsub : finrank K₁ X.subspace = finrank K₂ (φ X).subspace := by
    have hr := flatOrderIso_rank_eq φ X
    omega
  simp [hm, hsub]

/-- Central arrangements with isomorphic intersection lattices always have identical essentialized
characteristic polynomials, with no finite-dimensionality assumption on the ambient spaces. -/
theorem flatOrderIso_charPolyCentral_essentialize_eq (φ : Flat A ≃o Flat B) :
    charPolyCentral (essentialize A) = charPolyCentral (essentialize B) := by
  let ψ : Flat (essentialize A) ≃o Flat (essentialize B) :=
    (flatOrderIsoEssentialize A).symm.trans (φ.trans (flatOrderIsoEssentialize B))
  apply flatOrderIso_charPolyCentral_eq_of_finrank_eq ψ
  rw [← rank_def, ← rank_def]
  exact flatOrderIso_arrangement_rank_eq φ

/-- Characteristic polynomial identity across an intersection-lattice isomorphism between
arrangements in ambient spaces of possibly different finite dimensions. -/
theorem flatOrderIso_charPolyCentral_mul_eq [Module.Finite K₁ V₁] [Module.Finite K₂ V₂]
    (φ : Flat A ≃o Flat B) :
    charPolyCentral B * Polynomial.X ^ (finrank K₁ V₁ - rank A) =
      charPolyCentral A * Polynomial.X ^ (finrank K₂ V₂ - rank B) := by
  have hcA : finrank K₁ (center A) = finrank K₁ V₁ - rank A := by
    have := rank_add_finrank_center A; omega
  have hcB : finrank K₂ (center B) = finrank K₂ V₂ - rank B := by
    have := rank_add_finrank_center B; omega
  rw [charPolyCentral_essentialize A, charPolyCentral_essentialize B, hcA, hcB,
    flatOrderIso_charPolyCentral_essentialize_eq φ]
  ring

/-! ### 2. Subarrangements, Restrictions, and Center Containment under `φ` -/

/-- Transport a subarrangement `S` across an intersection-lattice order isomorphism
`φ : Flat A ≃o Flat B` via `flatOrderIsoHyperplaneEquiv φ`. -/
noncomputable def mapSubarrangement (φ : Flat A ≃o Flat B)
    (S : Finset (ℙ K₁ (Dual K₁ V₁))) : Finset (ℙ K₂ (Dual K₂ V₂)) := by
  classical
  exact (A.attach.filter fun x ↦ x.val ∈ S).image fun x ↦ (flatOrderIsoHyperplaneEquiv φ x).val

lemma mapSubarrangement_def [DecidableEq (ℙ K₁ (Dual K₁ V₁))] [DecidableEq (ℙ K₂ (Dual K₂ V₂))]
    (φ : Flat A ≃o Flat B) (S : Finset (ℙ K₁ (Dual K₁ V₁))) :
    mapSubarrangement φ S =
      (A.attach.filter fun x ↦ x.val ∈ S).image fun x ↦ (flatOrderIsoHyperplaneEquiv φ x).val := by
  classical
  ext H'
  simp [mapSubarrangement]

@[simp, grind =] theorem mem_mapSubarrangement_iff (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} {H' : ℙ K₂ (Dual K₂ V₂)} :
    H' ∈ mapSubarrangement φ S ↔
      ∃ (H : ℙ K₁ (Dual K₁ V₁)) (hHA : H ∈ A),
        H ∈ S ∧ (flatOrderIsoHyperplaneEquiv φ ⟨H, hHA⟩).val = H' := by
  classical
  simp only [mapSubarrangement, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  exact ⟨fun ⟨x, hxS, hxEq⟩ ↦ ⟨x.val, x.property, hxS, hxEq⟩,
    fun ⟨H, hHA, hHS, hEq⟩ ↦ ⟨⟨H, hHA⟩, hHS, hEq⟩⟩

/-- Every transported subarrangement is a subset of `B`. -/
theorem mapSubarrangement_subset (φ : Flat A ≃o Flat B) (S : Finset (ℙ K₁ (Dual K₁ V₁))) :
    mapSubarrangement φ S ⊆ B := fun _ hH' ↦ by
  obtain ⟨H, hHA, -, rfl⟩ := (mem_mapSubarrangement_iff φ).mp hH'
  exact (flatOrderIsoHyperplaneEquiv φ ⟨H, hHA⟩).property

@[simp] theorem mapSubarrangement_empty (φ : Flat A ≃o Flat B) :
    mapSubarrangement φ ∅ = ∅ := by
  ext H'
  simp

@[simp] theorem mapSubarrangement_self (φ : Flat A ≃o Flat B) :
    mapSubarrangement φ A = B := by
  ext H'
  rw [mem_mapSubarrangement_iff]
  constructor
  · rintro ⟨H, hHA, -, rfl⟩
    exact (flatOrderIsoHyperplaneEquiv φ ⟨H, hHA⟩).property
  · intro hH'B
    let x := (flatOrderIsoHyperplaneEquiv φ).symm ⟨H', hH'B⟩
    exact ⟨x.val, x.property, x.property,
      congrArg Subtype.val ((flatOrderIsoHyperplaneEquiv φ).apply_symm_apply _)⟩

/-- `mapSubarrangement φ` is monotone with respect to subset inclusion. -/
theorem mapSubarrangement_mono (φ : Flat A ≃o Flat B)
    {S T : Finset (ℙ K₁ (Dual K₁ V₁))} (h : S ⊆ T) :
    mapSubarrangement φ S ⊆ mapSubarrangement φ T := fun _ hH' ↦ by
  obtain ⟨H, hHA, hHS, rfl⟩ := (mem_mapSubarrangement_iff φ).mp hH'
  exact (mem_mapSubarrangement_iff φ).mpr ⟨H, hHA, h hHS, rfl⟩

/-- `mapSubarrangement φ` preserves cardinality on subsets of `A`. -/
theorem card_mapSubarrangement (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) :
    (mapSubarrangement φ S).card = S.card := by
  classical
  rw [mapSubarrangement_def]
  have hinj : Function.Injective (fun x : {x // x ∈ A} ↦ (flatOrderIsoHyperplaneEquiv φ x).val) :=
    fun x y h ↦ (flatOrderIsoHyperplaneEquiv φ).injective (Subtype.ext h)
  rw [Finset.card_image_of_injective _ hinj]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun H hHS ↦
    ⟨⟨H, hS hHS⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hHS⟩, rfl⟩

theorem mapSubarrangement_insert [DecidableEq (ℙ K₁ (Dual K₁ V₁))]
    [DecidableEq (ℙ K₂ (Dual K₂ V₂))] (φ : Flat A ≃o Flat B) {H : ℙ K₁ (Dual K₁ V₁)}
    (hH : H ∈ A) (S : Finset (ℙ K₁ (Dual K₁ V₁))) :
    mapSubarrangement φ (insert H S) =
      insert (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val (mapSubarrangement φ S) := by
  ext H'
  simp only [mem_mapSubarrangement_iff, Finset.mem_insert]
  constructor
  · rintro ⟨J, hJA, hJS, rfl⟩
    rcases hJS with rfl | hJS
    · exact Or.inl rfl
    · exact Or.inr ⟨J, hJA, hJS, rfl⟩
  · rintro (rfl | ⟨J, hJA, hJS, rfl⟩)
    · exact ⟨H, hH, Or.inl rfl, rfl⟩
    · exact ⟨J, hJA, Or.inr hJS, rfl⟩

theorem mapSubarrangement_erase [DecidableEq (ℙ K₁ (Dual K₁ V₁))]
    [DecidableEq (ℙ K₂ (Dual K₂ V₂))] (φ : Flat A ≃o Flat B) {H : ℙ K₁ (Dual K₁ V₁)}
    (hH : H ∈ A) (S : Finset (ℙ K₁ (Dual K₁ V₁))) :
    mapSubarrangement φ (S.erase H) =
      (mapSubarrangement φ S).erase (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val := by
  ext H'
  simp only [mem_mapSubarrangement_iff, Finset.mem_erase]
  constructor
  · rintro ⟨J, hJA, ⟨hne, hJS⟩, rfl⟩
    refine ⟨fun hEq ↦ hne ?_, ⟨J, hJA, hJS, rfl⟩⟩
    exact congrArg Subtype.val ((flatOrderIsoHyperplaneEquiv φ).injective (Subtype.ext hEq))
  · rintro ⟨hne, ⟨J, hJA, hJS, rfl⟩⟩
    refine ⟨J, hJA, ⟨fun hEq ↦ ?_, hJS⟩, rfl⟩
    subst hEq
    exact hne rfl

@[simp] theorem mapSubarrangement_symm (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) :
    mapSubarrangement φ.symm (mapSubarrangement φ S) = S := by
  ext H
  rw [mem_mapSubarrangement_iff]
  constructor
  · rintro ⟨H', hH'B, hmem, rfl⟩
    obtain ⟨J, hJA, hJS, hJH'⟩ := (mem_mapSubarrangement_iff φ).mp hmem
    have hEq : (⟨H', hH'B⟩ : B) = flatOrderIsoHyperplaneEquiv φ ⟨J, hJA⟩ := Subtype.ext hJH'.symm
    rw [hEq, ← flatOrderIsoHyperplaneEquiv_symm, Equiv.symm_apply_apply]
    exact hJS
  · intro hHS
    let y := flatOrderIsoHyperplaneEquiv φ ⟨H, hS hHS⟩
    refine ⟨y.val, y.property, (mem_mapSubarrangement_iff φ).mpr ⟨H, hS hHS, hHS, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((flatOrderIsoHyperplaneEquiv φ).symm_apply_apply ⟨H, hS hHS⟩)

private noncomputable def supAtoms {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A S : Finset (ℙ K (Dual K V))) : Flat A := by
  classical
  exact (A.attach.filter fun x ↦ x.val ∈ S).sup fun x ↦ Flat.ofHyperplane A x.property

private lemma subspace_supAtoms {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A S : Finset (ℙ K (Dual K V))} (hS : S ⊆ A) :
    (supAtoms A S).subspace = center S := by
  classical
  rw [supAtoms, subspace_finset_sup]
  ext v
  simp only [Submodule.mem_iInf, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.forall,
    Flat.subspace_ofHyperplane, mem_center_iff]
  exact ⟨fun h H hHS ↦ h H (hS hHS) hHS, fun h H _ hHS ↦ h H hHS⟩

private lemma map_finset_sup_orderIso {α β γ : Type*} [SemilatticeSup β] [OrderBot β]
    [SemilatticeSup γ] [OrderBot γ] (φ : β ≃o γ) (s : Finset α) (f : α → β) :
    φ (s.sup f) = s.sup (φ ∘ f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [Finset.sup_insert, map_sup, ih]

private lemma map_supAtoms (φ : Flat A ≃o Flat B) (S : Finset (ℙ K₁ (Dual K₁ V₁))) :
    φ (supAtoms A S) = supAtoms B (mapSubarrangement φ S) := by
  classical
  rw [supAtoms, map_finset_sup_orderIso, supAtoms]
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    have hHS : x.val ∈ S := (Finset.mem_filter.mp hx).2
    let y : B := flatOrderIsoHyperplaneEquiv φ x
    have hy : y ∈ B.attach.filter (fun z ↦ z.val ∈ mapSubarrangement φ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (mem_mapSubarrangement_iff φ).mpr ⟨x.val, x.property, hHS, rfl⟩⟩
    simpa [Function.comp_apply, y] using
      Finset.le_sup (f := fun z : B ↦ Flat.ofHyperplane B z.property) hy
  · refine Finset.sup_le fun y hy ↦ ?_
    obtain ⟨H, hHA, hHS, hEq⟩ := (mem_mapSubarrangement_iff φ).mp (Finset.mem_filter.mp hy).2
    have hx : (⟨H, hHA⟩ : A) ∈ A.attach.filter (fun z ↦ z.val ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hHS⟩
    have hyEq : y = flatOrderIsoHyperplaneEquiv φ ⟨H, hHA⟩ := Subtype.ext hEq.symm
    have hle := Finset.le_sup
      (f := (φ ∘ fun z : A ↦ Flat.ofHyperplane A z.property)) hx
    change φ (Flat.ofHyperplane A hHA) ≤ _ at hle
    rwa [flatOrderIsoHyperplaneEquiv_ofHyperplane φ ⟨H, hHA⟩, ← hyEq] at hle

/-- Transporting a subarrangement `S ⊆ A` across `φ : Flat A ≃o Flat B` preserves its rank. -/
theorem rank_mapSubarrangement (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) :
    rank (mapSubarrangement φ S) = rank S := by
  have h1 : (supAtoms A S).rank = rank S := by
    rw [Flat.rank_def, subspace_supAtoms hS, rank_def]
  have h2 : (supAtoms B (mapSubarrangement φ S)).rank = rank (mapSubarrangement φ S) := by
    rw [Flat.rank_def, subspace_supAtoms (mapSubarrangement_subset φ S), rank_def]
  rw [← h1, ← h2, ← map_supAtoms φ S, flatOrderIso_rank_eq]

/-- Center-containment of hyperplanes is preserved under intersection-lattice isomorphism. -/
theorem center_mapSubarrangement_le_hyperplane_iff (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) {H : ℙ K₁ (Dual K₁ V₁)} (hH : H ∈ A) :
    center (mapSubarrangement φ S) ≤ hyperplane (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val ↔
      center S ≤ hyperplane H := by
  rw [← subspace_supAtoms hS, ← subspace_supAtoms (mapSubarrangement_subset φ S),
    ← Flat.ofHyperplane_le_iff hH,
    ← Flat.ofHyperplane_le_iff (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).property,
    ← flatOrderIsoHyperplaneEquiv_ofHyperplane φ ⟨H, hH⟩, ← map_supAtoms φ S, φ.le_iff_le]

private lemma map_subspace_mem_flatFinset_mapSubarrangement (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) {W : Submodule K₁ V₁} (hW : W ∈ flatFinset S) :
    (φ (Flat.ofSubspace W (flatFinset_mono hS hW))).subspace ∈
      flatFinset (mapSubarrangement φ S) := by
  obtain ⟨T, hTS, rfl⟩ := mem_flatFinset_iff.mp hW
  have hEq : Flat.ofSubspace (center T) (flatFinset_mono hS hW) = supAtoms A T :=
    Flat.ext <| by rw [Flat.subspace_ofSubspace, subspace_supAtoms (hTS.trans hS)]
  rw [hEq, map_supAtoms φ T, subspace_supAtoms (mapSubarrangement_subset φ T)]
  exact mem_flatFinset_iff.mpr ⟨mapSubarrangement φ T, mapSubarrangement_mono φ hTS, rfl⟩

private lemma ofSubspace_subspace_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : Finset (ℙ K (Dual K V))} (Z : Flat C) {W : Submodule K V}
    (hZW : W = Z.subspace) (hW : W ∈ flatFinset C) :
    Flat.ofSubspace W hW = Z :=
  Flat.ext ((Flat.subspace_ofSubspace W hW).trans hZW)

/-- An order isomorphism `φ : Flat A ≃o Flat B` restricts to an order isomorphism between the
intersection lattices of `S` and `mapSubarrangement φ S` for any `S ⊆ A`. -/
noncomputable def flatOrderIsoSubarrangement (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) :
    Flat S ≃o Flat (mapSubarrangement φ S) where
  toFun X := Flat.ofSubspace
    (φ (Flat.ofSubspace X.subspace (flatFinset_mono hS X.subspace_mem_flatFinset))).subspace
    (map_subspace_mem_flatFinset_mapSubarrangement φ hS X.subspace_mem_flatFinset)
  invFun Y := Flat.ofSubspace
    (φ.symm (Flat.ofSubspace Y.subspace
      (flatFinset_mono (mapSubarrangement_subset φ S) Y.subspace_mem_flatFinset))).subspace
    (by
      have hmem := map_subspace_mem_flatFinset_mapSubarrangement φ.symm
        (mapSubarrangement_subset φ S) Y.subspace_mem_flatFinset
      rwa [mapSubarrangement_symm φ hS] at hmem)
  left_inv X := Flat.ext <| by
    dsimp only
    rw [Flat.subspace_ofSubspace, ofSubspace_subspace_eq _ (Flat.subspace_ofSubspace _ _),
      φ.symm_apply_apply, Flat.subspace_ofSubspace]
  right_inv Y := Flat.ext <| by
    dsimp only
    rw [Flat.subspace_ofSubspace, ofSubspace_subspace_eq _ (Flat.subspace_ofSubspace _ _),
      φ.apply_symm_apply, Flat.subspace_ofSubspace]
  map_rel_iff' := fun {X₁ X₂} ↦ by
    rw [Flat.le_iff, Equiv.coe_fn_mk, Flat.subspace_ofSubspace, Flat.subspace_ofSubspace,
      ← Flat.le_iff, φ.le_iff_le, Flat.le_iff, Flat.subspace_ofSubspace, Flat.subspace_ofSubspace,
      ← Flat.le_iff]

@[simp] theorem subspace_flatOrderIsoSubarrangement (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) (X : Flat S) :
    (flatOrderIsoSubarrangement φ hS X).subspace =
      (φ (Flat.ofSubspace X.subspace (flatFinset_mono hS X.subspace_mem_flatFinset))).subspace :=
  Flat.subspace_ofSubspace _ _

private def orderIsoIciOfFlatOrderIso (φ : Flat A ≃o Flat B) (x : A) :
    Set.Ici (Flat.ofHyperplane A x.property) ≃o
      Set.Ici (Flat.ofHyperplane B (flatOrderIsoHyperplaneEquiv φ x).property) where
  toFun Z := ⟨φ Z.val, by
    simpa [flatOrderIsoHyperplaneEquiv_ofHyperplane] using φ.le_iff_le.mpr Z.property⟩
  invFun W := ⟨φ.symm W.val, φ.le_iff_le.mp <| by
    rw [flatOrderIsoHyperplaneEquiv_ofHyperplane φ x, φ.apply_symm_apply]
    exact W.property⟩
  left_inv Z := Subtype.ext (φ.symm_apply_apply Z.val)
  right_inv W := Subtype.ext (φ.apply_symm_apply W.val)
  map_rel_iff' := φ.le_iff_le

/-- An order isomorphism `φ : Flat A ≃o Flat B` induces an order isomorphism between the
intersection lattices of the restrictions `restrictCentral A x.1` and
`restrictCentral B (flatOrderIsoHyperplaneEquiv φ x).1` for every `x : A`. -/
noncomputable def flatOrderIsoRestrictOfOrderIso (φ : Flat A ≃o Flat B) (x : A) :
    Flat (restrictCentral A x.val) ≃o
      Flat (restrictCentral B (flatOrderIsoHyperplaneEquiv φ x).val) :=
  (flatOrderIsoRestrict x.property).trans
    ((orderIsoIciOfFlatOrderIso φ x).trans
      (flatOrderIsoRestrict (flatOrderIsoHyperplaneEquiv φ x).property).symm)

/-- Corresponding hyperplanes under `φ : Flat A ≃o Flat B` have restrictions of equal
cardinality. -/
theorem card_restrictCentral_eq_of_flatOrderIso (φ : Flat A ≃o Flat B) (x : A) :
    (restrictCentral A x.val).card =
      (restrictCentral B (flatOrderIsoHyperplaneEquiv φ x).val).card :=
  flatOrderIso_card_eq (flatOrderIsoRestrictOfOrderIso φ x)

/-- Restriction cardinality on subarrangements `insert H S ⊆ A` is preserved under `φ`. -/
theorem card_restrictCentral_insert_mapSubarrangement [DecidableEq (ℙ K₁ (Dual K₁ V₁))]
    [DecidableEq (ℙ K₂ (Dual K₂ V₂))] (φ : Flat A ≃o Flat B)
    {S : Finset (ℙ K₁ (Dual K₁ V₁))} (hS : S ⊆ A) {H : ℙ K₁ (Dual K₁ V₁)} (hH : H ∈ A) :
    (restrictCentral (insert H S) H).card =
      (restrictCentral
        (insert (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val (mapSubarrangement φ S))
        (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val).card := by
  have hins : insert H S ⊆ A := Finset.insert_subset hH hS
  let ψ := flatOrderIsoSubarrangement φ hins
  let x₀ : ↥(insert H S) := ⟨H, Finset.mem_insert_self H S⟩
  have hpt : (flatOrderIsoHyperplaneEquiv ψ x₀).val =
      (flatOrderIsoHyperplaneEquiv φ ⟨H, hH⟩).val := by
    apply hyperplane_injective
    have h1 := congrArg Flat.subspace (flatOrderIsoHyperplaneEquiv_ofHyperplane ψ x₀)
    rw [Flat.subspace_ofHyperplane, subspace_flatOrderIsoSubarrangement] at h1
    have h2 : Flat.ofSubspace (Flat.ofHyperplane (insert H S) x₀.property).subspace
        (flatFinset_mono hins (Flat.ofHyperplane
            (insert H S) x₀.property).subspace_mem_flatFinset) =
        Flat.ofHyperplane A (⟨H, hH⟩ : A).property := Flat.ext <| by
      rw [Flat.subspace_ofSubspace, Flat.subspace_ofHyperplane, Flat.subspace_ofHyperplane]
    rw [h2, flatOrderIsoHyperplaneEquiv_ofHyperplane φ ⟨H, hH⟩, Flat.subspace_ofHyperplane] at h1
    exact h1.symm
  have hcard := card_restrictCentral_eq_of_flatOrderIso ψ x₀
  rwa [hpt, mapSubarrangement_insert φ hH S] at hcard

end FlatOrderIso

/-! ### 3. Combinatorial Invariance of Inductive Freeness -/

section InductiveFreenessInvariance

private lemma exists_equiv_prod_restrict_erase_of_not_center_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hnot : ¬ center (A.erase H) ≤ hyperplane H) :
    ∃ e : V ≃ₗ[K] ↥(hyperplane H) × K,
      mapCentral e (A.erase H) = prodCentral (restrictCentral A H) ∅ := by
  have ⟨v₀, hv₀c, hv₀H⟩ : ∃ v₀ ∈ center (A.erase H), v₀ ∉ hyperplane H := by
    by_contra h; push Not at h; exact hnot h
  have hrep0 : H.rep v₀ ≠ 0 := mt mem_hyperplane_iff_rep.mpr hv₀H
  let e : V ≃ₗ[K] ↥(hyperplane H) × K :=
    { toFun := fun v ↦ (⟨v - (H.rep v / H.rep v₀) • v₀, by
        rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hrep0, sub_self]⟩, H.rep v / H.rep v₀)
      invFun := fun p ↦ p.1.val + p.2 • v₀
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [add_div, add_smul]; abel))
        (by simp [add_div])
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [mul_div_assoc, mul_smul, smul_sub]))
        (by simp [mul_div_assoc])
      left_inv := fun _ ↦ by simp
      right_inv := fun p ↦
        have hp : H.rep p.1.val = 0 := mem_hyperplane_iff_rep.mp p.1.property
        Prod.ext (Subtype.ext (by simp [hp, mul_div_cancel_right₀ _ hrep0]))
          (by simp [hp, mul_div_cancel_right₀ _ hrep0]) }
  have hhyp : ∀ {J : ℙ K (Dual K V)} (hJ : J ∈ A.erase H) (hne : J ≠ H),
      mapDual e J = inlDual (restrictPoint hne) := fun {J} hJ hne ↦
    hyperplane_injective <| by
      ext p
      simp only [hyperplane_inlDual, hyperplane_mapDual, Submodule.mem_map_equiv,
        hyperplane_restrictPoint, Submodule.mem_prod, Submodule.mem_top, and_true,
        Submodule.mem_comap, Submodule.coe_subtype]
      have hvJ := Submodule.smul_mem (hyperplane J) p.2 (center_le_hyperplane hJ hv₀c)
      change p.1.val + p.2 • v₀ ∈ hyperplane J ↔ p.1.val ∈ hyperplane J
      exact ⟨fun h ↦ by simpa using (hyperplane J).sub_mem h hvJ,
        fun h ↦ (hyperplane J).add_mem h hvJ⟩
  refine ⟨e, ?_⟩
  ext K'
  rw [mem_mapCentral_iff_exists, mem_prodCentral_iff]
  simp only [Finset.notMem_empty, false_and, exists_false, or_false]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    have hne : J ≠ H := Finset.ne_of_mem_erase hJ
    exact ⟨restrictPoint hne,
      mem_restrictCentral_iff.mpr ⟨J, Finset.mem_of_mem_erase hJ, hne, rfl⟩, (hhyp hJ hne).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨J, hJA, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    have hJ : J ∈ A.erase H := Finset.mem_erase.mpr ⟨hne, hJA⟩
    exact ⟨J, hJ, hhyp hJ hne⟩

private lemma finrank_center_restrictCentral {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : finrank K (center (restrictCentral A H)) = finrank K (center A) := by
  have h1 := rank_add_finrank_center (restrictCentral A H)
  have h2 := rank_add_finrank_center A
  have h3 := rank_restrictCentral hH
  have h4 := Submodule.finrank_quotient_add_finrank (hyperplane H)
  rw [finrank_quotient_hyperplane H] at h4
  omega

private lemma multiset_le_of_add_left {α : Type*} (m s t : Multiset α) (h : m + s ≤ m + t) :
    s ≤ t := by
  classical
  rw [Multiset.le_iff_count] at h ⊢
  intro a
  have ha := h a
  simp only [Multiset.count_add] at ha
  omega

private lemma exponents_essentialize_empty {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] :
    exponents (essentialize (∅ : Finset (ℙ K (Dual K V)))) = 0 := by
  have hfree : IsFreeCentral (essentialize (∅ : Finset (ℙ K (Dual K V)))) :=
    (isFreeCentral_essentialize_iff _).mpr isFreeCentral_empty
  apply Multiset.card_eq_zero.mp
  rw [hfree.card_exponents, ← rank_def, rank_empty]

private lemma coloop_exponents_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq (ℙ K (Dual K V))] {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hnot : ¬ center (A.erase H) ≤ hyperplane H)
    (hF' : IsFreeCentral (A.erase H)) (hF'' : IsFreeCentral (restrictCentral A H)) :
    exponents (A.erase H) = exponents (restrictCentral A H) + {0} ∧
      exponents (essentialize A) = exponents (essentialize (restrictCentral A H)) + {1} := by
  obtain ⟨e, he⟩ := exists_equiv_prod_restrict_erase_of_not_center_le hnot
  have hE' : exponents (A.erase H) = exponents (restrictCentral A H) + {0} := by
    rw [← exponents_mapCentral e (A.erase H), he,
      exponents_prodCentral hF'' (isFreeCentral_empty (V := K)), exponents_empty,
      Module.finrank_self]
    rfl
  have hFA : IsFreeCentral A := isFreeCentral_of_erase_of_restrict hH hF' hF'' hE' rfl
  have hEA : exponents A = exponents (restrictCentral A H) + {1} :=
    exponents_of_erase_of_restrict hH hF' hF'' hE' rfl
  rw [exponents_eq_replicate_zero_add_essentialize hFA,
    exponents_eq_replicate_zero_add_essentialize hF'',
    finrank_center_restrictCentral hH, add_assoc] at hEA
  exact ⟨hE', add_left_cancel hEA⟩

private lemma noncoloop_exponents_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq (ℙ K (Dual K V))] {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hle : center (A.erase H) ≤ hyperplane H)
    (hF' : IsFreeCentral (A.erase H)) (hF'' : IsFreeCentral (restrictCentral A H)) {d : ℕ}
    (hEd : exponents (essentialize (A.erase H)) =
      exponents (essentialize (restrictCentral A H)) + {d}) :
    exponents (essentialize A) = exponents (essentialize (restrictCentral A H)) + {d + 1} := by
  have hcent : center (A.erase H) = center A := by
    conv_rhs => rw [← Finset.insert_erase hH, center_insert]
    exact (inf_eq_right.mpr hle).symm
  have hfc : finrank K ↥(center (A.erase H)) = finrank K ↥(center A) := by rw [hcent]
  have hE' : exponents (A.erase H) = exponents (restrictCentral A H) + {d} := by
    rw [exponents_eq_replicate_zero_add_essentialize hF',
      exponents_eq_replicate_zero_add_essentialize hF'', hfc,
      finrank_center_restrictCentral hH, hEd, add_assoc]
  have hFA : IsFreeCentral A := isFreeCentral_of_erase_of_restrict hH hF' hF'' hE' rfl
  have hEA : exponents A = exponents (restrictCentral A H) + {d + 1} :=
    exponents_of_erase_of_restrict hH hF' hF'' hE' rfl
  rw [exponents_eq_replicate_zero_add_essentialize hFA,
    exponents_eq_replicate_zero_add_essentialize hF'',
    finrank_center_restrictCentral hH, add_assoc] at hEA
  exact add_left_cancel hEA

private lemma isInductivelyFree_and_exponents_of_flatOrderIso
    {K₁ : Type*} [Field K₁] {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    {K₂ : Type*} [Field K₂] {A : Finset (ℙ K₁ (Dual K₁ V₁))} (hA : IsInductivelyFree A) :
    ∀ {V₂ : Type*} [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
      {B : Finset (ℙ K₂ (Dual K₂ V₂))} (_ : Flat A ≃o Flat B),
      IsInductivelyFree B ∧ exponents (essentialize B) = exponents (essentialize A) := by
  induction hA with
  | empty =>
    intro V₂ _ _ _ B φ
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by rw [← flatOrderIso_card_eq φ]; simp)
    subst hB0
    exact ⟨.empty, by rw [exponents_essentialize_empty, exponents_essentialize_empty]⟩
  | @step V₁ _ _ _ A A' H hH hA' hIF' hIF'' hE ih' ih'' =>
    intro V₂ _ _ _ B φ
    classical
    have hEq : A' = A.erase H := Finset.ext fun J ↦ by rw [hA', Finset.mem_erase, and_comm]
    subst hEq
    let x : A := ⟨H, hH⟩
    let y : B := flatOrderIsoHyperplaneEquiv φ x
    have hmap : mapSubarrangement φ (A.erase H) = B.erase y.val := by
      rw [mapSubarrangement_erase φ hH A, mapSubarrangement_self]
    let φ' : Flat (A.erase H) ≃o Flat (B.erase y.val) :=
      (flatOrderIsoSubarrangement φ (Finset.erase_subset H A)).trans (hmap ▸ OrderIso.refl _)
    obtain ⟨hIF_B', hExp_B'⟩ := ih' φ'
    obtain ⟨hIF_B'', hExp_B''⟩ := ih'' (flatOrderIsoRestrictOfOrderIso φ x)
    by_cases hle : center (A.erase H) ≤ hyperplane H
    · have hleB : center (B.erase y.val) ≤ hyperplane y.val := by
        rw [← hmap]
        exact (center_mapSubarrangement_le_hyperplane_iff φ (Finset.erase_subset H A) hH).mpr hle
      have hcentA : center (A.erase H) = center A := by
        conv_rhs => rw [← Finset.insert_erase hH, center_insert]
        exact (inf_eq_right.mpr hle).symm
      have hcentB : center (B.erase y.val) = center B := by
        conv_rhs => rw [← Finset.insert_erase y.property, center_insert]
        exact (inf_eq_right.mpr hleB).symm
      have hle_essA : exponents (essentialize (restrictCentral A H)) ≤
          exponents (essentialize (A.erase H)) := by
        apply multiset_le_of_add_left (Multiset.replicate (finrank K₁ (center A)) 0)
        have h1 := exponents_eq_replicate_zero_add_essentialize hIF''.isFreeCentral
        have h2 := exponents_eq_replicate_zero_add_essentialize hIF'.isFreeCentral
        have hfcA : finrank K₁ ↥(center (A.erase H)) = finrank K₁ ↥(center A) := by rw [hcentA]
        rw [finrank_center_restrictCentral hH] at h1
        rw [hfcA] at h2
        rwa [← h1, ← h2]
      have hEB : exponents (restrictCentral B y.val) ≤ exponents (B.erase y.val) := by
        have hfcB : finrank K₂ ↥(center (B.erase y.val)) = finrank K₂ ↥(center B) := by rw [hcentB]
        rw [exponents_eq_replicate_zero_add_essentialize hIF_B''.isFreeCentral,
          exponents_eq_replicate_zero_add_essentialize hIF_B'.isFreeCentral,
          finrank_center_restrictCentral y.property, hfcB, hExp_B'', hExp_B']
        exact add_le_add le_rfl hle_essA
      have hcard_sub : (exponents (essentialize (A.erase H)) -
          exponents (essentialize (restrictCentral A H))).card = 1 := by
        have hc1 := ((isFreeCentral_essentialize_iff _).mpr hIF'.isFreeCentral).card_exponents
        have hc2 := ((isFreeCentral_essentialize_iff _).mpr hIF''.isFreeCentral).card_exponents
        have hrkA' : finrank K₁ (V₁ ⧸ center (A.erase H)) = rank A := by
          rw [hcentA, ← rank_def]
        rw [hrkA'] at hc1
        rw [← rank_def] at hc2
        have hr := rank_restrictCentral hH
        rw [Multiset.card_sub hle_essA, hc1, hc2]
        omega
      obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp hcard_sub
      have hEdA : exponents (essentialize (A.erase H)) =
          exponents (essentialize (restrictCentral A H)) + {d} := by
        rw [← hd, add_comm, Multiset.sub_add_cancel hle_essA]
      have hEdB : exponents (essentialize (B.erase y.val)) =
          exponents (essentialize (restrictCentral B y.val)) + {d} := by
        rw [hExp_B', hExp_B'', hEdA]
      refine ⟨.of_erase y.property hIF_B' hIF_B'' hEB, ?_⟩
      rw [noncoloop_exponents_step y.property hleB hIF_B'.isFreeCentral hIF_B''.isFreeCentral hEdB,
        noncoloop_exponents_step hH hle hIF'.isFreeCentral hIF''.isFreeCentral hEdA, hExp_B'']
    · have hnotB : ¬ center (B.erase y.val) ≤ hyperplane y.val := by
        rw [← hmap]
        exact mt (center_mapSubarrangement_le_hyperplane_iff φ
          (Finset.erase_subset H A) hH).mp hle
      obtain ⟨_, hEssA⟩ := coloop_exponents_step hH hle hIF'.isFreeCentral hIF''.isFreeCentral
      obtain ⟨hEB', hEssB⟩ :=
        coloop_exponents_step y.property hnotB hIF_B'.isFreeCentral hIF_B''.isFreeCentral
      refine ⟨.of_erase y.property hIF_B' hIF_B'' (hEB' ▸ Multiset.le_add_right _ _), ?_⟩
      rw [hEssB, hEssA, hExp_B'']

/-- **Combinatorial invariance of inductive freeness** (Cuntz–Hoge): if `A` is inductively free
and `Flat A ≃o Flat B` (over possibly different fields and ambient dimensions), then `B` is
inductively free. -/
theorem IsInductivelyFree.of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsInductivelyFree A) : IsInductivelyFree B :=
  (isInductivelyFree_and_exponents_of_flatOrderIso hA φ).1

/-- Inductive freeness is preserved and reflected by intersection-lattice order isomorphisms. -/
theorem isInductivelyFree_iff_of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) : IsInductivelyFree A ↔ IsInductivelyFree B :=
  ⟨IsInductivelyFree.of_flatOrderIso φ, IsInductivelyFree.of_flatOrderIso φ.symm⟩

/-- If `A` is inductively free and `Flat A ≃o Flat B`, the essentializations of `A` and `B` have
identical multisets of exponents. -/
theorem IsInductivelyFree.exponents_essentialize_eq_of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsInductivelyFree A) :
    exponents (essentialize B) = exponents (essentialize A) :=
  (isInductivelyFree_and_exponents_of_flatOrderIso hA φ).2

/-- If `A` is inductively free and `Flat A ≃o Flat B` in ambient spaces of equal finite dimension,
then `B` has the same exponents as `A`. -/
theorem IsInductivelyFree.exponents_eq_of_flatOrderIso_of_finrank_eq
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hdim : finrank K₁ V₁ = finrank K₂ V₂) (hA : IsInductivelyFree A) :
    exponents B = exponents A := by
  have hB : IsInductivelyFree B := hA.of_flatOrderIso φ
  have hc : finrank K₂ (center B) = finrank K₁ (center A) := by
    have h1 := rank_add_finrank_center A
    have h2 := rank_add_finrank_center B
    have hr := flatOrderIso_arrangement_rank_eq φ
    omega
  rw [exponents_eq_replicate_zero_add_essentialize hB.isFreeCentral,
    exponents_eq_replicate_zero_add_essentialize hA.isFreeCentral, hc,
    hA.exponents_essentialize_eq_of_flatOrderIso φ]

end InductiveFreenessInvariance

/-! ### 4. Additively Free Arrangements -/

section AdditiveFreenessDefs
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A filtration `F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))` of a central arrangement `A` is
a *free filtration* if it starts at `∅`, ends at `A`, increases monotonically by one hyperplane at
each step, and every term `F i` is a free central arrangement. -/
def IsFreeFiltration (A : Finset (ℙ K (Dual K V)))
    (F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))) : Prop :=
  F 0 = ∅ ∧ F (Fin.last A.card) = A ∧
    (∀ i : Fin A.card, F i.castSucc ⊆ F i.succ) ∧
    (∀ i : Fin (A.card + 1), (F i).card = i.val ∧ IsFreeCentral (F i))

lemma isFreeFiltration_def (A : Finset (ℙ K (Dual K V)))
    (F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))) :
    IsFreeFiltration A F ↔ F 0 = ∅ ∧ F (Fin.last A.card) = A ∧
      (∀ i : Fin A.card, F i.castSucc ⊆ F i.succ) ∧
      (∀ i : Fin (A.card + 1), (F i).card = i.val ∧ IsFreeCentral (F i)) := Iff.rfl

/-- Unfolding equivalence for `IsFreeFiltration`. -/
theorem isFreeFiltration_iff (A : Finset (ℙ K (Dual K V)))
    (F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))) :
    IsFreeFiltration A F ↔ F 0 = ∅ ∧ F (Fin.last A.card) = A ∧
      (∀ i : Fin A.card, F i.castSucc ⊆ F i.succ) ∧
      (∀ i : Fin (A.card + 1), (F i).card = i.val ∧ IsFreeCentral (F i)) := Iff.rfl

namespace IsFreeFiltration

/-- Initial term `F 0 = ∅` of a free filtration. -/
theorem empty {A : Finset (ℙ K (Dual K V))} {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) : F 0 = ∅ := hF.1

/-- Terminal term `F (Fin.last A.card) = A` of a free filtration. -/
theorem last {A : Finset (ℙ K (Dual K V))} {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) : F (Fin.last A.card) = A := hF.2.1

/-- Stepwise inclusion `F i.castSucc ⊆ F i.succ` of a free filtration. -/
theorem step_subset {A : Finset (ℙ K (Dual K V))}
    {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) (i : Fin A.card) : F i.castSucc ⊆ F i.succ := hF.2.2.1 i

/-- Each stage `F i` of a free filtration has cardinality `i`. -/
theorem card_eq {A : Finset (ℙ K (Dual K V))} {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) (i : Fin (A.card + 1)) : (F i).card = i.val := (hF.2.2.2 i).1

/-- Each stage `F i` of a free filtration is a free arrangement. -/
theorem isFreeCentral_step {A : Finset (ℙ K (Dual K V))}
    {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) (i : Fin (A.card + 1)) : IsFreeCentral (F i) := (hF.2.2.2 i).2

/-- Every free filtration is monotone. -/
theorem monotone {A : Finset (ℙ K (Dual K V))} {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) : Monotone F := Fin.monotone_iff_le_succ.mpr hF.step_subset

/-- Every stage of a free filtration of `A` is a subset of `A`. -/
theorem subset {A : Finset (ℙ K (Dual K V))} {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsFreeFiltration A F) (i : Fin (A.card + 1)) : F i ⊆ A :=
  hF.last ▸ hF.monotone (Fin.le_last i)

/-- Transporting a free filtration along a linear equivalence yields a free filtration. -/
theorem mapCentral [Module.Finite K V] {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (e : V ≃ₗ[K] W) {A : Finset (ℙ K (Dual K V))}
    {F : Fin (A.card + 1) → Finset (ℙ K (Dual K V))} (hF : IsFreeFiltration A F) :
    IsFreeFiltration (HyperplaneArrangement.mapCentral e A)
      (fun i ↦ HyperplaneArrangement.mapCentral e
        (F (i.cast (congrArg (· + 1) (card_mapCentral e A))))) := by
  refine ⟨by simp [hF.empty], by simp [Fin.cast_last, hF.last], fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · intro H' hH'
    obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    exact (mem_mapCentral_iff_exists e).mpr
      ⟨H, hF.step_subset (i.cast (card_mapCentral e A)) hH, rfl⟩
  · rw [card_mapCentral, hF.card_eq]
    rfl
  · exact (isFreeCentral_mapCentral_iff e _).mpr (hF.isFreeCentral_step _)

end IsFreeFiltration

/-- A central hyperplane arrangement `A` is *additively free* (Abe) if it admits a free filtration
from `∅` to `A`. -/
def IsAdditivelyFree (A : Finset (ℙ K (Dual K V))) : Prop :=
  ∃ F : Fin (A.card + 1) → Finset (ℙ K (Dual K V)), IsFreeFiltration A F

lemma isAdditivelyFree_def (A : Finset (ℙ K (Dual K V))) :
    IsAdditivelyFree A ↔
      ∃ F : Fin (A.card + 1) → Finset (ℙ K (Dual K V)), IsFreeFiltration A F := Iff.rfl

/-- Unfolding equivalence for `IsAdditivelyFree`. -/
theorem isAdditivelyFree_iff (A : Finset (ℙ K (Dual K V))) :
    IsAdditivelyFree A ↔
      ∃ F : Fin (A.card + 1) → Finset (ℙ K (Dual K V)), IsFreeFiltration A F := Iff.rfl

/-- Every additively free central arrangement is free. -/
theorem IsAdditivelyFree.isFreeCentral {A : Finset (ℙ K (Dual K V))} (h : IsAdditivelyFree A) :
    IsFreeCentral A := by
  obtain ⟨F, hF⟩ := h
  exact hF.last ▸ hF.isFreeCentral_step (Fin.last A.card)

/-- Extending an additively free deletion `A.erase H` to a free arrangement `A` yields an
additively free arrangement. -/
theorem IsAdditivelyFree.of_erase [DecidableEq (ℙ K (Dual K V))] {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hAF' : IsAdditivelyFree (A.erase H))
    (hFree : IsFreeCentral A) : IsAdditivelyFree A := by
  obtain ⟨F', hF'⟩ := hAF'
  have hk : (A.erase H).card + 1 = A.card := Finset.card_erase_add_one hH
  have hpos : 0 < A.card := by omega
  let F : Fin (A.card + 1) → Finset (ℙ K (Dual K V)) := fun i ↦
    if hi : i.val < A.card then F' ⟨i.val, by omega⟩ else A
  refine ⟨F, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [F, Fin.val_zero, hpos, ↓reduceDIte]
    exact hF'.empty
  · simp [F]
  · simp only [F, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte]
    split_ifs with hsucc
    · exact hF'.step_subset ⟨i.val, by omega⟩
    · have hlast : (⟨i.val, by omega⟩ : Fin ((A.erase H).card + 1)) =
          Fin.last (A.erase H).card := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      rw [hlast, hF'.last]
      exact Finset.erase_subset H A
  · dsimp only [F]
    split_ifs with hi
    · exact ⟨hF'.card_eq ⟨i.val, by omega⟩, hF'.isFreeCentral_step ⟨i.val, by omega⟩⟩
    · have hiEq : A.card = i.val := by have := i.isLt; omega
      exact ⟨hiEq, hFree⟩

/-- Adding `H ∉ A` to an additively free arrangement `A` yields an additively free arrangement
whenever `insert H A` is free. -/
theorem IsAdditivelyFree.of_insert [DecidableEq (ℙ K (Dual K V))] {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∉ A) (hAF : IsAdditivelyFree A)
    (hFree : IsFreeCentral (insert H A)) : IsAdditivelyFree (insert H A) :=
  IsAdditivelyFree.of_erase (Finset.mem_insert_self H A)
    (by rwa [Finset.erase_insert hH]) hFree

end AdditiveFreenessDefs

section AdditiveFreeness
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The empty arrangement is additively free. -/
@[simp] theorem isAdditivelyFree_empty : IsAdditivelyFree (∅ : Finset (ℙ K (Dual K V))) :=
  ⟨fun _ ↦ ∅, rfl, rfl, fun i ↦ Fin.elim0 i, fun i ↦ by
    have hi : i.val = 0 := by
      have hlt := i.isLt
      simp at hlt
      omega
    exact ⟨by simp [hi], isFreeCentral_empty⟩⟩

private lemma isAdditivelyFree_mapCentral {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (e : V ≃ₗ[K] W) {A : Finset (ℙ K (Dual K V))}
    (h : IsAdditivelyFree A) : IsAdditivelyFree (mapCentral e A) :=
  let ⟨_, hF⟩ := h
  ⟨_, hF.mapCentral e⟩

/-- Additive freeness is invariant under linear equivalence. -/
@[simp] theorem isAdditivelyFree_mapCentral_iff {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    IsAdditivelyFree (mapCentral e A) ↔ IsAdditivelyFree A :=
  ⟨fun h ↦ by simpa [mapCentral_symm_mapCentral] using isAdditivelyFree_mapCentral e.symm h,
    isAdditivelyFree_mapCentral e⟩

/-- Recursive characterization of additive freeness: `A` is additively free if and only if
`A = ∅` or `A` is free and admits a hyperplane `H ∈ A` with `A.erase H` additively free. -/
theorem isAdditivelyFree_iff_exists_erase [DecidableEq (ℙ K (Dual K V))]
    (A : Finset (ℙ K (Dual K V))) :
    IsAdditivelyFree A ↔
      A = ∅ ∨ (IsFreeCentral A ∧ ∃ H ∈ A, IsAdditivelyFree (A.erase H)) := by
  refine ⟨fun hAF ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : A = ∅
    · exact Or.inl h0
    · refine Or.inr ⟨hAF.isFreeCentral, ?_⟩
      obtain ⟨F, hF⟩ := hAF
      have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
      let i₀ : Fin A.card := ⟨A.card - 1, Nat.sub_lt hpos zero_lt_one⟩
      have hi₀_succ : i₀.succ = Fin.last A.card := Fin.ext (by simp [i₀]; omega)
      have hsub : F i₀.castSucc ⊆ A := by
        have hst := hF.step_subset i₀
        rwa [hi₀_succ, hF.last] at hst
      have hcard_sdiff : (A \ F i₀.castSucc).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hF.card_eq]
        simp [i₀]
        omega
      obtain ⟨H, hH_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hH_mem_sdiff : H ∈ A \ F i₀.castSucc := hH_eq ▸ Finset.mem_singleton_self H
      obtain ⟨hHA, hHnot⟩ := Finset.mem_sdiff.mp hH_mem_sdiff
      have hA_erase : F i₀.castSucc = A.erase H := by
        ext J
        refine ⟨fun hJ ↦ Finset.mem_erase.mpr ⟨fun hJH ↦ hHnot (hJH ▸ hJ), hsub hJ⟩,
          fun hJ ↦ by_contra fun hnJ ↦ ?_⟩
        obtain ⟨hne, hJA⟩ := Finset.mem_erase.mp hJ
        have : J ∈ ({H} : Finset _) := hH_eq ▸ Finset.mem_sdiff.mpr ⟨hJA, hnJ⟩
        exact hne (Finset.mem_singleton.mp this)
      have hk : (A.erase H).card + 1 = A.card := Finset.card_erase_add_one hHA
      refine ⟨H, hHA, fun j ↦ F ⟨j.val, by omega⟩, hF.empty, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        have hlast : (⟨(Fin.last (A.erase H).card).val, by omega⟩ : Fin (A.card + 1)) =
            i₀.castSucc := Fin.ext (by simp [i₀]; omega)
        rw [hlast, hA_erase]
      · exact hF.step_subset ⟨j.val, by omega⟩
      · exact ⟨hF.card_eq _, hF.isFreeCentral_step _⟩
  · rcases h with rfl | ⟨hFree, H, hH, hAF'⟩
    · exact isAdditivelyFree_empty
    · exact IsAdditivelyFree.of_erase hH hAF' hFree

/-- Every inductively free central arrangement is additively free. -/
theorem IsInductivelyFree.isAdditivelyFree {A : Finset (ℙ K (Dual K V))}
    (h : IsInductivelyFree A) : IsAdditivelyFree A := by
  induction h with
  | empty => exact isAdditivelyFree_empty
  | @step V _ _ _ A A' H hH hA' hIF' hIF'' hE ih' _ =>
    classical
    have hEq : A' = A.erase H := Finset.ext fun J ↦ by rw [hA', Finset.mem_erase, and_comm]
    exact IsAdditivelyFree.of_erase hH (hEq ▸ ih')
      (IsInductivelyFree.step hH hA' hIF' hIF'' hE).isFreeCentral

/-- Every supersolvable central arrangement in a finite-dimensional vector space is additively
free. -/
theorem IsSupersolvable.isAdditivelyFree {A : Finset (ℙ K (Dual K V))} (h : IsSupersolvable A) :
    IsAdditivelyFree A :=
  h.isInductivelyFree.isAdditivelyFree

/-- Every central arrangement of rank at most `2` is additively free. -/
theorem isAdditivelyFree_of_rank_le_two {A : Finset (ℙ K (Dual K V))} (h : rank A ≤ 2) :
    IsAdditivelyFree A :=
  (isSupersolvable_of_rank_le_two h).isAdditivelyFree

/-- Every central arrangement in an ambient space of dimension at most `2` is additively free. -/
theorem isAdditivelyFree_of_finrank_le_two (hdim : finrank K V ≤ 2)
    (A : Finset (ℙ K (Dual K V))) : IsAdditivelyFree A :=
  isAdditivelyFree_of_rank_le_two ((rank_le_finrank A).trans hdim)

/-- In ambient dimension at most `3`, inductive freeness and additive freeness coincide (because
every restriction lies in a hyperplane of dimension at most `2` and is therefore supersolvable and
inductively free). -/
theorem isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three (hdim : finrank K V ≤ 3)
    (A : Finset (ℙ K (Dual K V))) : IsInductivelyFree A ↔ IsAdditivelyFree A := by
  refine ⟨IsInductivelyFree.isAdditivelyFree, fun hAF ↦ ?_⟩
  classical
  suffices ∀ n : ℕ, ∀ B : Finset (ℙ K (Dual K V)), B.card = n → IsAdditivelyFree B →
      IsInductivelyFree B from this A.card A rfl hAF
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hBn hB
    rcases (isAdditivelyFree_iff_exists_erase B).mp hB with rfl | ⟨hFreeB, H, hHB, hAF'⟩
    · exact .empty
    · have hlt : (B.erase H).card < n := hBn ▸ Finset.card_erase_lt_of_mem hHB
      have hIF' : IsInductivelyFree (B.erase H) := ih _ hlt (B.erase H) rfl hAF'
      have hdimH : finrank K ↥(hyperplane H) ≤ 2 := by
        have hq := Submodule.finrank_quotient_add_finrank (hyperplane H)
        rw [finrank_quotient_hyperplane H] at hq
        omega
      have hIF'' : IsInductivelyFree (restrictCentral B H) :=
        (isSupersolvable_of_rank_le_two
          ((rank_le_finrank (restrictCentral B H)).trans hdimH)).isInductivelyFree
      exact .of_erase hHB hIF' hIF''
        (exponents_restrictCentral_le_erase hHB hFreeB hIF'.isFreeCentral)

/-- In a `3`-dimensional ambient vector space, a central hyperplane arrangement is inductively
free if and only if it is additively free. -/
theorem isInductivelyFree_iff_isAdditivelyFree_of_finrank_eq_three (hdim : finrank K V = 3)
    (A : Finset (ℙ K (Dual K V))) : IsInductivelyFree A ↔ IsAdditivelyFree A :=
  isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three hdim.le A

end AdditiveFreeness

/-- For central arrangements in ambient spaces of dimension at most `3`, additive freeness is
preserved and reflected by intersection-lattice order isomorphisms. -/
theorem isAdditivelyFree_iff_of_flatOrderIso_of_finrank_le_three
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (hdim₁ : finrank K₁ V₁ ≤ 3) (hdim₂ : finrank K₂ V₂ ≤ 3) (φ : Flat A ≃o Flat B) :
    IsAdditivelyFree A ↔ IsAdditivelyFree B := by
  rw [← isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three hdim₁,
    ← isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three hdim₂]
  exact isInductivelyFree_iff_of_flatOrderIso φ

/-! ### 5. Subspace Avoidance over Infinite Fields and Witnesses -/

section SubspaceAvoidance

private lemma exists_mem_notMem_of_forall_not_le {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (s : Finset ι) (W : ι → Submodule K V) (X : Submodule K V)
    (h : ∀ i ∈ s, ¬ X ≤ W i) : ∃ x ∈ X, ∀ i ∈ s, x ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, X.zero_mem, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨v, hvX, hvs⟩ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∈ W a
    · obtain ⟨w, hwX, hwa⟩ : ∃ w ∈ X, w ∉ W a := by
        by_contra hle
        push Not at hle
        exact h a (Finset.mem_insert_self a s) hle
      let bad : ι → K := fun i ↦ Classical.epsilon fun t : K ↦ v + t • w ∈ W i
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a s).image bad)
      refine ⟨v + t • w, X.add_mem hvX (X.smul_mem t hwX), fun i hi hmem ↦ ?_⟩
      have ht₀ : v + bad i • w ∈ W i :=
        Classical.epsilon_spec (p := fun t' : K ↦ v + t' • w ∈ W i) ⟨t, hmem⟩
      have hne : t ≠ bad i := fun heq ↦ ht (heq ▸ Finset.mem_image_of_mem bad hi)
      have hdiff : (t - bad i) • w ∈ W i := by
        have hsub := (W i).sub_mem hmem ht₀
        rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub
      have hwWi : w ∈ W i := by
        simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using (W i).smul_mem (t - bad i)⁻¹ hdiff
      have hvWi : v ∈ W i := by
        simpa using (W i).sub_mem hmem ((W i).smul_mem t hwWi)
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hwa hwWi
      · exact hvs i his hvWi
    · refine ⟨v, hvX, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hvs i his

/-- **Subspace avoidance over an infinite field** (Eisenbud): over an infinite field `K`, a linear
subspace `X` is contained in a finite union of linear subspaces `W i` (`i ∈ s`) if and only if `X`
is contained in one of the `W i`. -/
theorem subspace_subset_biUnion_iff_of_infinite {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (s : Finset ι) (W : ι → Submodule K V) (X : Submodule K V) :
    ((X : Set V) ⊆ ⋃ i ∈ s, (W i : Set V)) ↔ ∃ i ∈ s, X ≤ W i := by
  refine ⟨fun hsub ↦ by_contra fun hnot ↦ ?_, fun ⟨i, hi, hle⟩ x hx ↦ Set.mem_biUnion hi (hle hx)⟩
  push Not at hnot
  obtain ⟨x, hxX, hxnot⟩ := exists_mem_notMem_of_forall_not_le s W X hnot
  obtain ⟨i, hi, hxWi⟩ := Set.mem_iUnion₂.mp (hsub hxX)
  exact hxnot i hi hxWi

/-- Over an infinite field `K`, the center of a subarrangement `S` is contained in the union of
the hyperplanes in `A'` if and only if `center S ≤ hyperplane H` for some `H ∈ A'`. -/
theorem center_subset_biUnion_hyperplane_iff_of_infinite {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (A' S : Finset (ℙ K (Dual K V))) :
    ((center S : Set V) ⊆ ⋃ H ∈ A', (hyperplane H : Set V)) ↔
      ∃ H ∈ A', center S ≤ hyperplane H :=
  subspace_subset_biUnion_iff_of_infinite A' hyperplane (center S)

end SubspaceAvoidance

section Witnesses

/-- Positive witness: the coordinate-line arrangement `coordPlanesCentral K` in `Fin 2 → K` is
additively free over every field `K`. -/
theorem isAdditivelyFree_coordPlanesCentral (K : Type*) [Field K] :
    IsAdditivelyFree (coordPlanesCentral K) :=
  isAdditivelyFree_of_finrank_le_two (by simp) (coordPlanesCentral K)

/-- Positive witness: the braid arrangement `braidCentral K ℓ` is additively free over every field
`K` and in every dimension `ℓ`. -/
theorem isAdditivelyFree_braidCentral (K : Type*) [Field K] (ℓ : ℕ) :
    IsAdditivelyFree (braidCentral K ℓ) :=
  (isInductivelyFree_braidCentral K ℓ).isAdditivelyFree

/-- Negative witness: the four generic planes `{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in
`Fin 3 → K` are not additively free over any field `K`. -/
theorem not_isAdditivelyFree_genericFourPlanesCentral (K : Type*) [Field K] :
    ¬ IsAdditivelyFree (genericFourPlanesCentral K) :=
  fun h ↦ not_isFreeCentral_genericFourPlanesCentral K h.isFreeCentral

private def zmod2Line : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2)
  | 0 => LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) (0 : Fin 2))
  | 1 => LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) (1 : Fin 2))
  | 2 => LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) (0 : Fin 2) +
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) (1 : Fin 2))

/-- Sharpness witness for `subspace_subset_biUnion_iff_of_infinite`: over the finite field
`ZMod 2`, the full plane `Fin 2 → ZMod 2` is covered by three proper lines, showing that the
`[Infinite K]` hypothesis cannot be omitted. -/
theorem exists_subspace_subset_biUnion_not_le_zmod2 :
    ∃ W : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)) ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin 3)), (W i : Set (Fin 2 → ZMod 2))) ∧
      ¬ ∃ i ∈ (Finset.univ : Finset (Fin 3)),
        (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≤ W i := by
  refine ⟨zmod2Line, fun v _ ↦ ?_, ?_⟩
  · rw [Set.mem_iUnion₂]
    by_cases hv0 : v 0 = 0
    · exact ⟨0, Finset.mem_univ _, LinearMap.mem_ker.mpr hv0⟩
    · by_cases hv1 : v 1 = 0
      · exact ⟨1, Finset.mem_univ _, LinearMap.mem_ker.mpr hv1⟩
      · refine ⟨2, Finset.mem_univ _, LinearMap.mem_ker.mpr ?_⟩
        simp only [LinearMap.add_apply, LinearMap.proj_apply]
        have hx : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        rw [hx (v 0) hv0, hx (v 1) hv1]
        decide
  · rintro ⟨i, -, hi⟩
    fin_cases i
    · have h := hi (Submodule.mem_top (x := (fun j : Fin 2 ↦ if j = 0 then 1 else 0)))
      simp [zmod2Line] at h
    · have h := hi (Submodule.mem_top (x := (fun j : Fin 2 ↦ if j = 1 then 1 else 0)))
      simp [zmod2Line] at h
    · have h := hi (Submodule.mem_top (x := (fun j : Fin 2 ↦ if j = 0 then 1 else 0)))
      simp [zmod2Line] at h

end Witnesses

end HyperplaneArrangement
