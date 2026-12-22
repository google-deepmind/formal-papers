/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Rota's Sign Alternation, Subspace Arrangements, and Finite-Field Point Counting

This module establishes two foundational extensions of `CharacteristicPolynomial`:

1. **Rota's sign-alternation theorem for central hyperplane arrangements (`rota_mobius_bot_pos`)**:
   by strong induction on arrangement cardinality using deletion–restriction
   `mobius_deletion_restriction`, every flat `Y : Flat A` satisfies
   `0 < (-1 : ℤ) ^ Y.rank * mobius A ⊥ Y`. In finite-dimensional ambient spaces, this implies
   nonnegativity `0 ≤ (-1 : ℤ) ^ finrank K V * (charPolyCentral A).eval (-t)` for all `0 ≤ t`.
2. **Intersection lattices and characteristic polynomials of finite linear subspace arrangements**:
   modeling a finite linear subspace arrangement directly as `A : Finset (Submodule K V)`, defines
   the intersection lattice `SubspaceFlat A` (ordered by reverse inclusion), its Möbius function
   `subspaceMobius`, and its characteristic polynomial `charPolySubspace A`. Proves invariance
   under adjoining `⊤`, order-isomorphism and characteristic-polynomial agreement with
   `charPolyCentral` for codimension-`1` hyperplane arrangements (yielding Rota nonnegativity at
   `-t` whenever every `H ∈ A` satisfies `H = ⊤ ∨ finrank K (V ⧸ H) = 1`), and finite-field
   Möbius-inversion point counting `charPolySubspace_eval_eq_natCard_complement` over any finite
   field `F` when `∀ H ∈ A, H ≠ ⊤`.

## Main declarations

- `HyperplaneArrangement.rota_mobius_bot_pos`,
  `HyperplaneArrangement.sign_eval_neg_charPolyCentral_nonneg`: Rota's strict sign alternation on
  `Flat A` and nonnegativity of `(-1)^dim V * χ(A, -t)` for `0 ≤ t`.
- `HyperplaneArrangement.subspaceFlatFinset`, `HyperplaneArrangement.SubspaceFlat`,
  `HyperplaneArrangement.SubspaceFlat.subspace`, `HyperplaneArrangement.subspaceMobius`,
  `HyperplaneArrangement.minSubspaceFlat`, `HyperplaneArrangement.charPolySubspace`: intersection
  lattice, Möbius function, minimal-flat map, and characteristic polynomial for subspace
  arrangements `A : Finset (Submodule K V)`.
- `HyperplaneArrangement.subspaceOrderIsoHyperplane`,
  `HyperplaneArrangement.charPolySubspace_image_hyperplane`,
  `HyperplaneArrangement.charPolySubspace_insert_top`,
  `HyperplaneArrangement.rota_subspaceMobius_bot_pos_of_hyperplane`,
  `HyperplaneArrangement.sign_eval_neg_charPolySubspace_nonneg`,
  `HyperplaneArrangement.charPolySubspace_eval_eq_natCard_complement`: hyperplane embedding,
  `⊤`-insertion invariance, hyperplane sign alternation, and finite-field complement counting.
- `HyperplaneArrangement.twoSkewLinesSubspaceArr`: codimension-`2` subspace arrangement witness
  showing sharpness of the codimension-`1` hypothesis in `sign_eval_neg_charPolySubspace_nonneg`.

## References

* Chaithra P, Shushma Rani, R. Venkatesh, *Marked multi-colorings and marked chromatic
  polynomials of hypergraphs and subspace arrangements*, arXiv:2507.20847 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open Polynomial (C)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  finrank_quotient_hyperplane)

/-! ### Private helpers -/

private lemma mu_congr_orderIso' {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

private lemma mu_congr_decEq' {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (d₁ d₂ : DecidableEq α) (x y : α) :
    (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₁) x y = (@IncidenceAlgebra.mu ℤ α _ _ _ _ d₂) x y :=
  @mu_congr_orderIso' α α _ _ d₂ _ _ d₁ (OrderIso.refl α) x y

private lemma flat_rank_restrict_add_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A) {Y : Flat A}
    (hY : Y.subspace ≤ hyperplane H) :
    ((flatOrderIsoRestrict hH).symm
      ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr hY)⟩).rank + 1 = Y.rank := by
  let Z := (flatOrderIsoRestrict hH).symm
    ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr hY)⟩
  have hZ_sub : Z.subspace = Y.subspace.comap (hyperplane H).subtype :=
    subspace_flatOrderIsoRestrict_symm hH
      ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr hY)⟩
  let f : ↥(hyperplane H) →ₗ[K] (V ⧸ Y.subspace) := Y.subspace.mkQ.comp (hyperplane H).subtype
  have hker : LinearMap.ker f = Z.subspace := by
    ext ⟨v, hv⟩; simp [f, hZ_sub, Submodule.mem_comap]
  let g : (↥(hyperplane H) ⧸ Z.subspace) →ₗ[K] (V ⧸ Y.subspace) :=
    Z.subspace.liftQ f hker.ge
  have hginj : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self])
  have hgrange : LinearMap.range g = (hyperplane H).map Y.subspace.mkQ := by
    ext q; simp only [g, LinearMap.mem_range, Submodule.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with | H v =>
      exact ⟨v.val, v.property, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, rfl⟩
  let fac : (V ⧸ Y.subspace) →ₗ[K] (V ⧸ hyperplane H) := Submodule.factor hY
  have hfac_surj : Function.Surjective fac := Submodule.factor_surjective hY
  have hfac_ker : LinearMap.ker fac = (hyperplane H).map Y.subspace.mkQ := by
    ext q
    induction q using Submodule.Quotient.induction_on with | H v =>
    simp only [fac, LinearMap.mem_ker]
    exact ⟨fun hv ↦ Submodule.mem_map_of_mem ((Submodule.Quotient.mk_eq_zero (hyperplane H)).mp hv),
      fun hv ↦ by
        obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
        have hdiff : u - v ∈ Y.subspace := (Submodule.Quotient.eq Y.subspace).mp huv
        exact (Submodule.Quotient.mk_eq_zero (hyperplane H)).mpr (by
          simpa using (hyperplane H).sub_mem hu (hY hdiff))⟩
  have _ : Module.Finite K (V ⧸ Y.subspace) := instModuleFiniteQuotientFlat Y
  have hrn := LinearMap.finrank_range_add_finrank_ker fac
  rw [LinearMap.range_eq_top.mpr hfac_surj, finrank_top, finrank_quotient_hyperplane H,
    hfac_ker, ← hgrange] at hrn
  have hfg : finrank K (↥(hyperplane H) ⧸ Z.subspace) = finrank K (LinearMap.range g) :=
    (LinearEquiv.ofInjective g hginj).finrank_eq
  rw [Flat.rank_def, Flat.rank_def]
  change finrank K (↥(hyperplane H) ⧸ Z.subspace) + 1 = finrank K (V ⧸ Y.subspace)
  omega

private lemma mem_flatFinset_erase_or_le_hyperplane {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {A : Finset (ℙ K (Dual K V))} [DecidableEq (ℙ K (Dual K V))]
    {H : ℙ K (Dual K V)} (Y : Flat A) :
    Y.subspace ∈ flatFinset (A.erase H) ∨ Y.subspace ≤ hyperplane H := by
  obtain ⟨S, hSA, hSY⟩ := mem_flatFinset_iff.mp Y.subspace_mem_flatFinset
  by_cases hHS : H ∈ S
  · exact Or.inr (hSY ▸ center_le_hyperplane hHS)
  · exact Or.inl (mem_flatFinset_iff.mpr
      ⟨S, fun K hK ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hHS (hEq ▸ hK), hSA hK⟩, hSY⟩)

/-! ### 1. Rota's Sign Alternation Theorem -/

section RotaSignAlternation

private lemma rota_mobius_bot_pos_aux {K : Type*} [Field K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] (A : Finset (ℙ K (Dual K V))),
      A.card = m → ∀ (Y : Flat A), 0 < (-1 : ℤ) ^ Y.rank * mobius A ⊥ Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ A hm Y
    classical
    by_cases hA : A = ∅
    · subst hA
      have hY : Y = ⊥ := Flat.ext (by
        obtain ⟨S, hS, hSY⟩ := mem_flatFinset_iff.mp Y.subspace_mem_flatFinset
        rw [Finset.subset_empty.mp hS, center_empty] at hSY
        exact hSY.symm)
      subst hY
      simp
    · obtain ⟨H, hH⟩ := Finset.ne_empty_iff_nonempty.mp hA
      have hm_lt : (A.erase H).card < m := hm ▸ Finset.card_erase_lt_of_mem hH
      have hrest_lt : (restrictCentral A H).card < m := by
        have hle := card_restrictCentral_le_sub_one hH
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨H, hH⟩
        omega
      have hmr := mobius_deletion_restriction hH Y
      by_cases h₁ : Y.subspace ∈ flatFinset (A.erase H) <;>
        by_cases h₂ : Y.subspace ≤ hyperplane H
      · have hpos₁ : 0 < (-1 : ℤ) ^ Y.rank *
            mobius (A.erase H) ⊥ (Flat.ofSubspace Y.subspace h₁) := by
          have hraw := ih _ hm_lt (A.erase H) rfl (Flat.ofSubspace Y.subspace h₁)
          rw [Flat.rank_def, Flat.subspace_ofSubspace] at hraw
          rwa [Flat.rank_def]
        let Z := (flatOrderIsoRestrict hH).symm
          ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr h₂)⟩
        have hpos₂ := ih _ hrest_lt (restrictCentral A H) rfl Z
        have hrank := flat_rank_restrict_add_one hH h₂
        have hsign : (-1 : ℤ) ^ Y.rank = -((-1 : ℤ) ^ Z.rank) := by
          rw [← hrank, pow_succ]; ring
        have hmul : (-1 : ℤ) ^ Y.rank * mobius A ⊥ Y =
            (-1 : ℤ) ^ Y.rank * mobius (A.erase H) ⊥ (Flat.ofSubspace Y.subspace h₁) +
            (-1 : ℤ) ^ Z.rank * mobius (restrictCentral A H) ⊥ Z := by
          rw [hmr, dite_eq_left h₁, dite_eq_left h₂, mul_sub]
          have hneg : (-1 : ℤ) ^ Y.rank * mobius (restrictCentral A H) ⊥ Z =
              -((-1 : ℤ) ^ Z.rank * mobius (restrictCentral A H) ⊥ Z) := by
            rw [hsign]; ring
          rw [hneg]
          ring
        rw [hmul]
        linarith
      · have hpos₁ : 0 < (-1 : ℤ) ^ Y.rank *
            mobius (A.erase H) ⊥ (Flat.ofSubspace Y.subspace h₁) := by
          have hraw := ih _ hm_lt (A.erase H) rfl (Flat.ofSubspace Y.subspace h₁)
          rw [Flat.rank_def, Flat.subspace_ofSubspace] at hraw
          rwa [Flat.rank_def]
        rw [hmr, dite_eq_left h₁, dite_eq_right h₂, sub_zero]
        exact hpos₁
      · let Z := (flatOrderIsoRestrict hH).symm
          ⟨Y, Set.mem_Ici.mpr ((Flat.ofHyperplane_le_iff hH).mpr h₂)⟩
        have hpos₂ := ih _ hrest_lt (restrictCentral A H) rfl Z
        have hrank := flat_rank_restrict_add_one hH h₂
        have hsign : (-1 : ℤ) ^ Y.rank = -((-1 : ℤ) ^ Z.rank) := by
          rw [← hrank, pow_succ]; ring
        rw [hmr, dite_eq_right h₁, dite_eq_left h₂, zero_sub, mul_neg, hsign]
        simpa using hpos₂
      · exfalso
        exact (mem_flatFinset_erase_or_le_hyperplane (H := H) Y).elim h₁ h₂

/-- **Rota's Sign Alternation Theorem**: for any finite central hyperplane arrangement `A` over an
arbitrary field `K` and any flat `Y : Flat A`, `(-1) ^ Y.rank * mobius A ⊥ Y > 0`. -/
theorem rota_mobius_bot_pos {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (Y : Flat A) :
    0 < (-1 : ℤ) ^ Y.rank * mobius A ⊥ Y :=
  rota_mobius_bot_pos_aux A.card A rfl Y

/-- Evaluating `charPolyCentral A` at `-t` (`t ≥ 0`) gives alternating sign `(-1) ^ dim V`:
`0 ≤ (-1) ^ finrank K V * (charPolyCentral A).eval (-t)`. -/
theorem sign_eval_neg_charPolyCentral_nonneg {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (A : Finset (ℙ K (Dual K V))) {t : ℤ} (ht : 0 ≤ t) :
    0 ≤ (-1 : ℤ) ^ finrank K V * (charPolyCentral A).eval (-t) := by
  rw [charPolyCentral_def, show Polynomial.eval (-t) _ =
      Polynomial.eval₂ (RingHom.id ℤ) (-t) _ from rfl, Polynomial.eval₂_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_nonneg fun X _ ↦ ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.id_apply, Polynomial.eval₂_pow,
    Polynomial.eval₂_X]
  have hdim : X.rank + finrank K X.subspace = finrank K V := by
    rw [Flat.rank_def]
    exact Submodule.finrank_quotient_add_finrank X.subspace
  have hneg : (-t) ^ finrank K X.subspace =
      (-1 : ℤ) ^ finrank K X.subspace * t ^ finrank K X.subspace := by
    rw [← neg_one_mul t, mul_pow]
  have hsq : (-1 : ℤ) ^ finrank K X.subspace * (-1 : ℤ) ^ finrank K X.subspace = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hrew : (-1 : ℤ) ^ finrank K V * (mobius A ⊥ X * (-t) ^ finrank K X.subspace) =
      ((-1 : ℤ) ^ X.rank * mobius A ⊥ X) * t ^ finrank K X.subspace := by
    rw [← hdim, pow_add, hneg]
    calc
      ((-1 : ℤ) ^ X.rank * (-1 : ℤ) ^ finrank K X.subspace) *
          (mobius A ⊥ X * ((-1 : ℤ) ^ finrank K X.subspace * t ^ finrank K X.subspace))
        = ((-1 : ℤ) ^ X.rank * mobius A ⊥ X) *
            ((-1 : ℤ) ^ finrank K X.subspace * (-1 : ℤ) ^ finrank K X.subspace) *
            t ^ finrank K X.subspace := by ring
      _ = ((-1 : ℤ) ^ X.rank * mobius A ⊥ X) * t ^ finrank K X.subspace := by rw [hsq, mul_one]
  rw [hrew]
  exact mul_nonneg (rota_mobius_bot_pos A X).le (pow_nonneg ht _)

end RotaSignAlternation

/-! ### 2. Linear Subspace Arrangements and Intersection Lattice -/

section SubspaceFlatLattice

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- Finite set of all intersections of subcollections of a finite linear subspace arrangement
`A : Finset (Submodule K V)`. -/
noncomputable def subspaceFlatFinset (A : Finset (Submodule K V)) : Finset (Submodule K V) := by
  classical exact A.powerset.image fun S ↦ ⨅ H ∈ S, H

lemma subspaceFlatFinset_def (A : Finset (Submodule K V)) [DecidableEq (Submodule K V)] :
    subspaceFlatFinset A = A.powerset.image fun S ↦ ⨅ H ∈ S, H := by
  classical ext X; simp [subspaceFlatFinset]

@[simp, grind =] theorem mem_subspaceFlatFinset_iff {A : Finset (Submodule K V)}
    {X : Submodule K V} :
    X ∈ subspaceFlatFinset A ↔ ∃ S ⊆ A, (⨅ H ∈ S, H) = X := by
  classical simp [subspaceFlatFinset]

theorem top_mem_subspaceFlatFinset (A : Finset (Submodule K V)) :
    (⊤ : Submodule K V) ∈ subspaceFlatFinset A :=
  mem_subspaceFlatFinset_iff.mpr ⟨∅, Finset.empty_subset A, by simp⟩

theorem iInf_mem_subspaceFlatFinset (A : Finset (Submodule K V)) :
    (⨅ H ∈ A, H) ∈ subspaceFlatFinset A :=
  mem_subspaceFlatFinset_iff.mpr ⟨A, Finset.Subset.rfl, rfl⟩

theorem mem_subspaceFlatFinset_of_mem {A : Finset (Submodule K V)} {H : Submodule K V}
    (hH : H ∈ A) : H ∈ subspaceFlatFinset A :=
  mem_subspaceFlatFinset_iff.mpr ⟨{H}, Finset.singleton_subset_iff.mpr hH, by simp⟩

theorem inf_mem_subspaceFlatFinset {A : Finset (Submodule K V)} {X Y : Submodule K V}
    (hX : X ∈ subspaceFlatFinset A) (hY : Y ∈ subspaceFlatFinset A) :
    X ⊓ Y ∈ subspaceFlatFinset A := by
  classical
  obtain ⟨S, hS, rfl⟩ := mem_subspaceFlatFinset_iff.mp hX
  obtain ⟨T, hT, rfl⟩ := mem_subspaceFlatFinset_iff.mp hY
  refine mem_subspaceFlatFinset_iff.mpr ⟨S ∪ T, Finset.union_subset hS hT, ?_⟩
  ext v; simp only [Submodule.mem_iInf, Submodule.mem_inf, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun H hHS ↦ h H (.inl hHS), fun H hHT ↦ h H (.inr hHT)⟩,
    fun ⟨h₁, h₂⟩ H hH ↦ hH.elim (h₁ H) (h₂ H)⟩

theorem iInf_le_of_mem_subspaceFlatFinset {A : Finset (Submodule K V)} {X : Submodule K V}
    (hX : X ∈ subspaceFlatFinset A) : (⨅ H ∈ A, H) ≤ X := by
  obtain ⟨S, hSA, rfl⟩ := mem_subspaceFlatFinset_iff.mp hX
  exact le_iInf fun H ↦ le_iInf fun hHS ↦ iInf₂_le H (hSA hHS)

/-- Adjoining the ambient space `⊤` to `A` does not change `subspaceFlatFinset A`. -/
@[simp] theorem subspaceFlatFinset_insert_top [DecidableEq (Submodule K V)]
    (A : Finset (Submodule K V)) :
    subspaceFlatFinset (insert (⊤ : Submodule K V) A) = subspaceFlatFinset A := by
  ext X; simp only [mem_subspaceFlatFinset_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.erase ⊤, fun H hH ↦
      ((Finset.mem_insert.mp (hS (Finset.mem_erase.mp hH).2)).resolve_left
        (Finset.mem_erase.mp hH).1), ?_⟩
    ext v; simp only [Submodule.mem_iInf, Finset.mem_erase]
    exact ⟨fun h H hHS ↦ by
        by_cases htop : H = ⊤
        · subst htop; trivial
        · exact h H ⟨htop, hHS⟩,
      fun h H hH ↦ h H hH.2⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS.trans (Finset.subset_insert _ _), rfl⟩

/-- The intersection lattice `L(A)` of a finite linear subspace arrangement `A`, ordered by
reverse inclusion (`X ≤ Y ↔ Y.subspace ≤ X.subspace`). -/
@[expose] def SubspaceFlat (A : Finset (Submodule K V)) : Type _ :=
  {X : (Submodule K V)ᵒᵈ // OrderDual.ofDual X ∈ subspaceFlatFinset A}

variable {A : Finset (Submodule K V)}

/-- The underlying subspace of `X : SubspaceFlat A`. -/
@[expose] def SubspaceFlat.subspace (X : SubspaceFlat A) : Submodule K V := OrderDual.ofDual X.val

lemma SubspaceFlat.subspace_def (X : SubspaceFlat A) : X.subspace = OrderDual.ofDual X.val := by rfl

@[ext] theorem SubspaceFlat.ext {X Y : SubspaceFlat A} (h : X.subspace = Y.subspace) : X = Y :=
  Subtype.ext (OrderDual.ofDual_inj.mp h)

theorem SubspaceFlat.subspace_injective (A : Finset (Submodule K V)) :
    Function.Injective (SubspaceFlat.subspace (A := A)) := fun _ _ h ↦ SubspaceFlat.ext h

theorem SubspaceFlat.subspace_mem_subspaceFlatFinset (X : SubspaceFlat A) :
    X.subspace ∈ subspaceFlatFinset A := X.property

/-- Construct a flat of `A` from a subspace `W ∈ subspaceFlatFinset A`. -/
def SubspaceFlat.ofSubspace (W : Submodule K V) (hW : W ∈ subspaceFlatFinset A) :
    SubspaceFlat A := ⟨OrderDual.toDual W, hW⟩

@[simp, grind =] theorem SubspaceFlat.subspace_ofSubspace (W : Submodule K V)
    (hW : W ∈ subspaceFlatFinset A) : (SubspaceFlat.ofSubspace W hW).subspace = W := by rfl

/-- Every finite subspace arrangement has finitely many flats. -/
noncomputable instance instFintypeSubspaceFlat (A : Finset (Submodule K V)) :
    Fintype (SubspaceFlat A) :=
  Fintype.ofEquiv {X : Submodule K V // X ∈ subspaceFlatFinset A}
    { toFun := fun X ↦ ⟨OrderDual.toDual X.val, X.property⟩
      invFun := fun X ↦ ⟨X.subspace, X.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Reverse-inclusion partial order on `SubspaceFlat A`. -/
instance instPartialOrderSubspaceFlat (A : Finset (Submodule K V)) :
    PartialOrder (SubspaceFlat A) :=
  Subtype.partialOrder _

@[simp, grind =] theorem SubspaceFlat.le_iff {X Y : SubspaceFlat A} :
    X ≤ Y ↔ Y.subspace ≤ X.subspace := Iff.rfl

@[simp, grind =] theorem SubspaceFlat.lt_iff {X Y : SubspaceFlat A} :
    X < Y ↔ Y.subspace < X.subspace := Iff.rfl

/-- Bounded-order structure on `SubspaceFlat A` (`⊥` is `⊤`, `⊤` is `⨅ H ∈ A, H`). -/
instance instBoundedOrderSubspaceFlat (A : Finset (Submodule K V)) :
    BoundedOrder (SubspaceFlat A) where
  bot := ⟨OrderDual.toDual ⊤, top_mem_subspaceFlatFinset A⟩
  bot_le _ := SubspaceFlat.le_iff.mpr le_top
  top := ⟨OrderDual.toDual (⨅ H ∈ A, H), iInf_mem_subspaceFlatFinset A⟩
  le_top X := SubspaceFlat.le_iff.mpr (iInf_le_of_mem_subspaceFlatFinset X.property)

@[simp, grind =] theorem SubspaceFlat.subspace_bot (A : Finset (Submodule K V)) :
    (⊥ : SubspaceFlat A).subspace = ⊤ := by rfl

@[simp, grind =] theorem SubspaceFlat.subspace_top (A : Finset (Submodule K V)) :
    (⊤ : SubspaceFlat A).subspace = ⨅ H ∈ A, H := by rfl

/-- Localization of a subspace arrangement `A` at a subspace `W`: all `H ∈ A` containing `W`. -/
noncomputable def subspaceLocalize (A : Finset (Submodule K V)) (W : Submodule K V) :
    Finset (Submodule K V) := by
  classical exact A.filter fun H ↦ W ≤ H

@[simp, grind =] theorem mem_subspaceLocalize_iff {A : Finset (Submodule K V)}
    {W H : Submodule K V} : H ∈ subspaceLocalize A W ↔ H ∈ A ∧ W ≤ H := by
  classical simp [subspaceLocalize]

theorem subspaceLocalize_subset (A : Finset (Submodule K V)) (W : Submodule K V) :
    subspaceLocalize A W ⊆ A := fun _ hH ↦ (mem_subspaceLocalize_iff.mp hH).1

/-- Lattice structure on `SubspaceFlat A`: join is intersection `X.subspace ⊓ Y.subspace` and
meet is the intersection of all `H ∈ A` containing `X.subspace ⊔ Y.subspace`. -/
noncomputable instance instLatticeSubspaceFlat (A : Finset (Submodule K V)) :
    Lattice (SubspaceFlat A) :=
  { instPartialOrderSubspaceFlat A with
    sup := fun X Y ↦
      ⟨OrderDual.toDual (X.subspace ⊓ Y.subspace), inf_mem_subspaceFlatFinset X.property Y.property⟩
    le_sup_left := fun _ _ ↦ SubspaceFlat.le_iff.mpr inf_le_left
    le_sup_right := fun _ _ ↦ SubspaceFlat.le_iff.mpr inf_le_right
    sup_le := fun _ _ _ hX hY ↦ SubspaceFlat.le_iff.mpr
      (le_inf (SubspaceFlat.le_iff.mp hX) (SubspaceFlat.le_iff.mp hY))
    inf := fun X Y ↦
      ⟨OrderDual.toDual (⨅ H ∈ subspaceLocalize A (X.subspace ⊔ Y.subspace), H),
        mem_subspaceFlatFinset_iff.mpr ⟨_, subspaceLocalize_subset A _, rfl⟩⟩
    inf_le_left := fun _ _ ↦ SubspaceFlat.le_iff.mpr
      (le_sup_left.trans (le_iInf fun _ ↦ le_iInf fun hH ↦ (mem_subspaceLocalize_iff.mp hH).2))
    inf_le_right := fun _ _ ↦ SubspaceFlat.le_iff.mpr
      (le_sup_right.trans (le_iInf fun _ ↦ le_iInf fun hH ↦ (mem_subspaceLocalize_iff.mp hH).2))
    le_inf := fun Z _ _ hZX hZY ↦ SubspaceFlat.le_iff.mpr (by
      obtain ⟨S, hSA, hSZ⟩ := mem_subspaceFlatFinset_iff.mp Z.subspace_mem_subspaceFlatFinset
      rw [← hSZ]
      refine le_iInf fun H ↦ le_iInf fun hHS ↦ iInf₂_le_of_le H
        (mem_subspaceLocalize_iff.mpr ⟨hSA hHS,
          (sup_le (SubspaceFlat.le_iff.mp hZX) (SubspaceFlat.le_iff.mp hZY)).trans
            (hSZ ▸ iInf₂_le H hHS)⟩) le_rfl) }

@[simp, grind =] theorem SubspaceFlat.subspace_sup (X Y : SubspaceFlat A) :
    (X ⊔ Y).subspace = X.subspace ⊓ Y.subspace := by rfl

@[simp, grind =] theorem SubspaceFlat.mem_subspace_inf {X Y : SubspaceFlat A} {v : V} :
    v ∈ (X ⊓ Y).subspace ↔ ∀ H ∈ A, X.subspace ⊔ Y.subspace ≤ H → v ∈ H := by
  change v ∈ (⨅ H ∈ subspaceLocalize A (X.subspace ⊔ Y.subspace), H) ↔ _
  simp only [Submodule.mem_iInf, mem_subspaceLocalize_iff, and_imp]

/-- Locally finite order structure on `SubspaceFlat A`. -/
noncomputable instance instLocallyFiniteOrderSubspaceFlat (A : Finset (Submodule K V)) :
    LocallyFiniteOrder (SubspaceFlat A) := by
  classical exact Fintype.toLocallyFiniteOrder

/-- Integer-valued Möbius function on `SubspaceFlat A`. -/
noncomputable def subspaceMobius (A : Finset (Submodule K V)) (X Y : SubspaceFlat A) : ℤ := by
  classical exact (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SubspaceFlat A)) X Y

lemma subspaceMobius_def (A : Finset (Submodule K V)) [DecidableEq (SubspaceFlat A)]
    (X Y : SubspaceFlat A) :
    subspaceMobius A X Y = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SubspaceFlat A)) X Y :=
  mu_congr_decEq' _ _ X Y

@[simp] theorem subspaceMobius_self (A : Finset (Submodule K V)) (X : SubspaceFlat A) :
    subspaceMobius A X X = 1 := by
  classical rw [subspaceMobius_def]; exact IncidenceAlgebra.mu_self X

theorem subspaceMobius_of_not_le {X Y : SubspaceFlat A} (h : ¬ X ≤ Y) :
    subspaceMobius A X Y = 0 := by
  classical
  rw [subspaceMobius_def]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le
    (f := (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SubspaceFlat A))) h

theorem sum_subspaceMobius_Icc (X Y : SubspaceFlat A) [Decidable (X = Y)] :
    ∑ Z ∈ Finset.Icc X Y, subspaceMobius A X Z = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · classical
    simp only [subspaceMobius_def]; rw [IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ), ite_eq_right h]

theorem sum_subspaceMobius_Icc_left (X Y : SubspaceFlat A) [Decidable (X = Y)] :
    ∑ Z ∈ Finset.Icc X Y, subspaceMobius A Z Y = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · classical
    simp only [subspaceMobius_def]; rw [IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ), ite_eq_right h]

/-- The smallest flat (largest in `SubspaceFlat A`) containing `v : V`, given by intersecting all
`H ∈ A` with `v ∈ H`. -/
noncomputable def minSubspaceFlat (A : Finset (Submodule K V)) (v : V) : SubspaceFlat A := by
  classical
  exact SubspaceFlat.ofSubspace (⨅ H ∈ A.filter (fun H ↦ v ∈ H), H)
    (mem_subspaceFlatFinset_iff.mpr ⟨_, Finset.filter_subset _ _, rfl⟩)

lemma subspace_minSubspaceFlat (A : Finset (Submodule K V)) (v : V)
    [DecidablePred fun H : Submodule K V ↦ v ∈ H] :
    (minSubspaceFlat A v).subspace = ⨅ H ∈ A.filter (fun H ↦ v ∈ H), H := by
  classical
  ext x
  simp [minSubspaceFlat, SubspaceFlat.subspace_ofSubspace, Submodule.mem_iInf, Finset.mem_filter]

/-- A vector `v` lies in `X.subspace` if and only if `X ≤ minSubspaceFlat A v` in the
intersection lattice. -/
theorem mem_subspace_iff_le_minSubspaceFlat {X : SubspaceFlat A} {v : V} :
    v ∈ X.subspace ↔ X ≤ minSubspaceFlat A v := by
  classical
  rw [SubspaceFlat.le_iff, subspace_minSubspaceFlat]
  refine ⟨fun hv ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨S, hSA, hSX⟩ := mem_subspaceFlatFinset_iff.mp X.subspace_mem_subspaceFlatFinset
    rw [← hSX]
    refine le_iInf fun H ↦ le_iInf fun hHS ↦ iInf₂_le_of_le H (Finset.mem_filter.mpr ⟨hSA hHS, ?_⟩)
      le_rfl
    have hv' : v ∈ ⨅ K' ∈ S, K' := hSX ▸ hv
    simp only [Submodule.mem_iInf] at hv'
    exact hv' H hHS
  · apply hle
    simp only [Submodule.mem_iInf, Finset.mem_filter]
    exact fun _ hH ↦ hH.2

/-- When every subspace in `A` is proper (`H ≠ ⊤`), `minSubspaceFlat A v = ⊥` if and only if
`v` avoids every `H ∈ A`. -/
theorem minSubspaceFlat_eq_bot_iff {A : Finset (Submodule K V)} (hproper : ∀ H ∈ A, H ≠ ⊤)
    {v : V} : minSubspaceFlat A v = ⊥ ↔ ∀ H ∈ A, v ∉ H := by
  classical
  refine ⟨fun h H hHA hv ↦ ?_, fun h ↦ SubspaceFlat.ext (by
    rw [subspace_minSubspaceFlat, SubspaceFlat.subspace_bot]
    have hempty : A.filter (fun H ↦ v ∈ H) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun H hHA hv ↦ h H hHA hv
    simp [hempty])⟩
  have hle : (minSubspaceFlat A v).subspace ≤ H := by
    rw [subspace_minSubspaceFlat]
    exact iInf₂_le H (Finset.mem_filter.mpr ⟨hHA, hv⟩)
  rw [h, SubspaceFlat.subspace_bot] at hle
  exact hproper H hHA (top_unique hle)

end SubspaceFlatLattice

/-! ### 3. Characteristic Polynomial, Hyperplane Bridge, and Finite-Field Point Counting -/

section SubspaceCharPoly

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Characteristic polynomial `χ(A, t) = ∑_{X ∈ L(A)} μ(⊥, X) t^{finrank K X}` of a finite
linear subspace arrangement `A : Finset (Submodule K V)`. -/
noncomputable def charPolySubspace (A : Finset (Submodule K V)) : Polynomial ℤ :=
  ∑ X : SubspaceFlat A, C (subspaceMobius A ⊥ X) * Polynomial.X ^ finrank K X.subspace

lemma charPolySubspace_def (A : Finset (Submodule K V)) :
    charPolySubspace A =
      ∑ X : SubspaceFlat A, C (subspaceMobius A ⊥ X) * Polynomial.X ^ finrank K X.subspace := by
  rfl

@[simp] theorem charPolySubspace_empty :
    charPolySubspace (∅ : Finset (Submodule K V)) = Polynomial.X ^ finrank K V := by
  rw [charPolySubspace_def]
  have huniv : (Finset.univ : Finset (SubspaceFlat (∅ : Finset (Submodule K V)))) = {⊥} := by
    ext X; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    obtain ⟨S, hS, hSX⟩ := mem_subspaceFlatFinset_iff.mp X.subspace_mem_subspaceFlatFinset
    rw [Finset.subset_empty.mp hS] at hSX
    exact SubspaceFlat.ext (by simpa using hSX.symm)
  rw [huniv, Finset.sum_singleton, subspaceMobius_self, map_one, one_mul,
    SubspaceFlat.subspace_bot, finrank_top]

/-- Adjoining `⊤` to a subspace arrangement does not change its characteristic polynomial. -/
@[simp] theorem charPolySubspace_insert_top [DecidableEq (Submodule K V)]
    (A : Finset (Submodule K V)) :
    charPolySubspace (insert (⊤ : Submodule K V) A) = charPolySubspace A := by
  let e : SubspaceFlat (insert (⊤ : Submodule K V) A) ≃o SubspaceFlat A :=
    { toFun := fun X ↦ SubspaceFlat.ofSubspace X.subspace
        ((subspaceFlatFinset_insert_top A) ▸ X.subspace_mem_subspaceFlatFinset)
      invFun := fun Y ↦ SubspaceFlat.ofSubspace Y.subspace
        ((subspaceFlatFinset_insert_top A).symm ▸ Y.subspace_mem_subspaceFlatFinset)
      left_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      right_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      map_rel_iff' := Iff.rfl }
  rw [charPolySubspace_def, charPolySubspace_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun X ↦ ?_
  have hbot : e ⊥ = ⊥ := SubspaceFlat.ext (by simp [e])
  have hmu : subspaceMobius A ⊥ (e X) = subspaceMobius (insert (⊤ : Submodule K V) A) ⊥ X := by
    classical
    rw [subspaceMobius_def, subspaceMobius_def, ← hbot]
    exact mu_congr_orderIso' e ⊥ X
  have he_sub : ∀ Z, (e Z).subspace = Z.subspace := fun _ ↦ SubspaceFlat.subspace_ofSubspace _ _
  rw [OrderIso.coe_toEquiv, hmu, he_sub]

/-- Order isomorphism `Flat A ≃o SubspaceFlat (A.image hyperplane)` for any
central hyperplane arrangement `A`. -/
noncomputable def subspaceOrderIsoHyperplane (A : Finset (ℙ K (Dual K V))) :
    Flat A ≃o SubspaceFlat (A.image hyperplane) := by
  classical
  have hset : flatFinset A = subspaceFlatFinset (A.image hyperplane) := by
    ext X; rw [mem_flatFinset_iff, mem_subspaceFlatFinset_iff]; constructor
    · rintro ⟨S, hSA, hSX⟩
      refine ⟨S.image hyperplane, Finset.image_subset_image hSA, ?_⟩
      rw [← hSX, center_def]; ext v; simp
    · rintro ⟨T, hTA, hTX⟩
      let S := A.filter fun H ↦ hyperplane H ∈ T
      refine ⟨S, Finset.filter_subset _ _, ?_⟩
      rw [← hTX, center_def]; ext v; simp only [Submodule.mem_iInf]
      exact ⟨fun h W hWT ↦ by
          obtain ⟨H, hHA, rfl⟩ := Finset.mem_image.mp (hTA hWT)
          exact h H (Finset.mem_filter.mpr ⟨hHA, hWT⟩),
        fun h H hHS ↦ h (hyperplane H) (Finset.mem_filter.mp hHS).2⟩
  exact
    { toFun := fun X ↦ SubspaceFlat.ofSubspace X.subspace (hset ▸ X.subspace_mem_flatFinset)
      invFun := fun Y ↦ Flat.ofSubspace Y.subspace (hset.symm ▸ Y.subspace_mem_subspaceFlatFinset)
      left_inv := fun _ ↦ Flat.ext (by simp)
      right_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      map_rel_iff' := Iff.rfl }

@[simp, grind =] theorem subspace_subspaceOrderIsoHyperplane (A : Finset (ℙ K (Dual K V)))
    (X : Flat A) : (subspaceOrderIsoHyperplane A X).subspace = X.subspace := by rfl

/-- The subspace-arrangement characteristic polynomial of `A.image hyperplane`
equals `charPolyCentral A`. -/
@[simp] theorem charPolySubspace_image_hyperplane (A : Finset (ℙ K (Dual K V))) :
    charPolySubspace (A.image hyperplane) = charPolyCentral A := by
  rw [charPolySubspace_def, charPolyCentral_def]
  refine (Fintype.sum_equiv (subspaceOrderIsoHyperplane A).toEquiv _ _ fun X ↦ ?_).symm
  have hbot : subspaceOrderIsoHyperplane A ⊥ = ⊥ := SubspaceFlat.ext (by simp)
  have hmu : subspaceMobius (A.image hyperplane) ⊥
      (subspaceOrderIsoHyperplane A X) = mobius A ⊥ X := by
    classical
    rw [subspaceMobius_def, mobius_def, ← hbot]
    exact mu_congr_orderIso' (subspaceOrderIsoHyperplane A) ⊥ X
  rw [OrderIso.coe_toEquiv, hmu, subspace_subspaceOrderIsoHyperplane]

private lemma exists_hyperplane_eq_of_finrank_quotient_eq_one {W : Submodule K V}
    (hW : finrank K (V ⧸ W) = 1) : ∃ H : ℙ K (Dual K V), hyperplane H = W := by
  have : Module.Finite K (V ⧸ W) := FiniteDimensional.of_finrank_eq_succ hW
  let b := Module.finBasisOfFinrankEq K (V ⧸ W) hW
  have hφ :
      ((LinearMap.proj (R := K) (0 : Fin 1)).comp b.equivFun.toLinearMap).comp W.mkQ ≠ 0 := by
    intro h0
    have hv := LinearMap.congr_fun h0 (Quotient.out (b.equivFun.symm (fun _ ↦ (1 : K))))
    simp [Submodule.mkQ_apply] at hv
  let f : Dual K V :=
    ((LinearMap.proj (R := K) (0 : Fin 1)).comp b.equivFun.toLinearMap).comp W.mkQ
  refine ⟨Projectivization.mk K f hφ, ?_⟩
  rw [hyperplane_mk]
  ext v
  rw [LinearMap.mem_ker]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply,
    Submodule.mkQ_apply]
  constructor
  · intro hv
    have hall : b.equivFun (Submodule.Quotient.mk v) = 0 := funext fun i ↦ by
      fin_cases i; exact hv
    have hq0 : (Submodule.Quotient.mk v : V ⧸ W) = 0 := b.equivFun.injective (by simpa using hall)
    exact (Submodule.Quotient.mk_eq_zero W).mp hq0
  · intro hv
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hv, map_zero, Pi.zero_apply]

private lemma exists_central_hyperplane_image_eq {A : Finset (Submodule K V)}
    (hH : ∀ H ∈ A, H = ⊤ ∨ finrank K (V ⧸ H) = 1) :
    ∃ B : Finset (ℙ K (Dual K V)),
      subspaceFlatFinset A = subspaceFlatFinset (B.image hyperplane) := by
  classical
  let A' := A.erase ⊤
  have hH' : ∀ H ∈ A', ∃ P : ℙ K (Dual K V), hyperplane P = H := fun H hmem ↦
    exists_hyperplane_eq_of_finrank_quotient_eq_one
      ((hH H (Finset.mem_erase.mp hmem).2).resolve_left (Finset.mem_erase.mp hmem).1)
  choose p hp using fun H : ↥A' ↦ hH' H.val H.property
  refine ⟨A'.attach.image p, ?_⟩
  have himg : (A'.attach.image p).image hyperplane = A' := by
    ext H; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨P, ⟨K, hK, hPK⟩, hPH⟩ ↦ hPH ▸ hPK ▸ (hp ⟨K, hK⟩) ▸ hK,
      fun hHA' ↦ ⟨p ⟨H, hHA'⟩, ⟨H, hHA', rfl⟩, hp ⟨H, hHA'⟩⟩⟩
  rw [himg]
  by_cases htop : (⊤ : Submodule K V) ∈ A
  · rw [← Finset.insert_erase htop, subspaceFlatFinset_insert_top]
  · change subspaceFlatFinset A = subspaceFlatFinset (A.erase ⊤)
    rw [Finset.erase_eq_of_notMem htop]

/-- **Rota sign alternation for subspace arrangements of hyperplanes**: if every `H ∈ A` is either
`⊤` or of codimension `1` (`finrank K (V ⧸ H) = 1`), then `0 < (-1) ^ finrank K (V ⧸ Y.subspace) *
subspaceMobius A ⊥ Y` for every `Y : SubspaceFlat A`. -/
theorem rota_subspaceMobius_bot_pos_of_hyperplane (A : Finset (Submodule K V))
    (hH : ∀ H ∈ A, H = ⊤ ∨ finrank K (V ⧸ H) = 1) (Y : SubspaceFlat A) :
    0 < (-1 : ℤ) ^ finrank K (V ⧸ Y.subspace) * subspaceMobius A ⊥ Y := by
  classical
  obtain ⟨B, hflat⟩ := exists_central_hyperplane_image_eq hH
  let e : SubspaceFlat A ≃o SubspaceFlat (B.image hyperplane) :=
    { toFun := fun X ↦
        SubspaceFlat.ofSubspace X.subspace (hflat ▸ X.subspace_mem_subspaceFlatFinset)
      invFun := fun Z ↦ SubspaceFlat.ofSubspace Z.subspace
        (hflat.symm ▸ Z.subspace_mem_subspaceFlatFinset)
      left_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      right_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      map_rel_iff' := Iff.rfl }
  have he_symm : ∀ X, (e.symm X).subspace = X.subspace :=
    fun _ ↦ SubspaceFlat.subspace_ofSubspace _ _
  let iso := (subspaceOrderIsoHyperplane B).trans e.symm
  let Z : Flat B := iso.symm Y
  have hY : iso Z = Y := iso.apply_symm_apply Y
  have hZ_sub : Z.subspace = Y.subspace := by
    have hsub := congrArg SubspaceFlat.subspace hY
    dsimp only [iso, OrderIso.trans_apply] at hsub
    rwa [he_symm, subspace_subspaceOrderIsoHyperplane] at hsub
  have hbot : iso ⊥ = ⊥ := SubspaceFlat.ext (by
    dsimp only [iso, OrderIso.trans_apply]
    rw [he_symm, subspace_subspaceOrderIsoHyperplane, Flat.subspace_bot, SubspaceFlat.subspace_bot])
  have hmu : subspaceMobius A ⊥ Y = mobius B ⊥ Z := by
    rw [subspaceMobius_def, mobius_def, ← hY, ← hbot]
    exact mu_congr_orderIso' iso ⊥ Z
  have hrank : Z.rank = finrank K (V ⧸ Y.subspace) := by rw [Flat.rank_def, hZ_sub]
  rw [hmu, ← hrank]
  exact rota_mobius_bot_pos B Z

/-- **Rota sign nonnegativity for hyperplane arrangements** expressed as `Finset (Submodule K V)`:
if `[Module.Finite K V]` and every `H ∈ A` satisfies `H = ⊤ ∨ finrank K (V ⧸ H) = 1`, then
`0 ≤ (-1 : ℤ) ^ finrank K V * (charPolySubspace A).eval (-t)` for all `0 ≤ t`. -/
theorem sign_eval_neg_charPolySubspace_nonneg [Module.Finite K V]
    (A : Finset (Submodule K V)) (hH : ∀ H ∈ A, H = ⊤ ∨ finrank K (V ⧸ H) = 1)
    {t : ℤ} (ht : 0 ≤ t) :
    0 ≤ (-1 : ℤ) ^ finrank K V * (charPolySubspace A).eval (-t) := by
  classical
  obtain ⟨B, hflat⟩ := exists_central_hyperplane_image_eq hH
  let e : SubspaceFlat A ≃o SubspaceFlat (B.image hyperplane) :=
    { toFun := fun X ↦
        SubspaceFlat.ofSubspace X.subspace (hflat ▸ X.subspace_mem_subspaceFlatFinset)
      invFun := fun Z ↦ SubspaceFlat.ofSubspace Z.subspace
        (hflat.symm ▸ Z.subspace_mem_subspaceFlatFinset)
      left_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      right_inv := fun _ ↦ SubspaceFlat.ext (by simp)
      map_rel_iff' := Iff.rfl }
  have hpoly : charPolySubspace A = charPolyCentral B := by
    rw [← charPolySubspace_image_hyperplane B, charPolySubspace_def, charPolySubspace_def]
    refine Fintype.sum_equiv e.toEquiv _ _ fun X ↦ ?_
    have hbot : e ⊥ = ⊥ := SubspaceFlat.ext (by simp [e])
    have hmu : subspaceMobius (B.image hyperplane) ⊥ (e X) =
        subspaceMobius A ⊥ X := by
      rw [subspaceMobius_def, subspaceMobius_def, ← hbot]
      exact mu_congr_orderIso' e ⊥ X
    have he_sub : ∀ Z, (e Z).subspace = Z.subspace := fun _ ↦ SubspaceFlat.subspace_ofSubspace _ _
    rw [OrderIso.coe_toEquiv, hmu, he_sub]
  rw [hpoly]
  exact sign_eval_neg_charPolyCentral_nonneg B ht

end SubspaceCharPoly

section FiniteFieldPointCount

/-- **Finite-field complement counting for subspace arrangements**: over any finite field `F` and
finite-dimensional vector space `V`, if every subspace `H ∈ A` is proper (`H ≠ ⊤`), then
`(charPolySubspace A).eval (Fintype.card F : ℤ) = Nat.card {v : V // ∀ H ∈ A, v ∉ H}`. -/
theorem charPolySubspace_eval_eq_natCard_complement {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (A : Finset (Submodule F V)) (hproper : ∀ H ∈ A, H ≠ ⊤) :
    (charPolySubspace A).eval (Fintype.card F : ℤ) =
      (Nat.card {v : V // ∀ H ∈ A, v ∉ H} : ℤ) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let f : SubspaceFlat A → ℤ := fun X ↦
    ((Finset.univ.filter fun v : V ↦ minSubspaceFlat A v = X).card : ℤ)
  let g : SubspaceFlat A → ℤ := fun X ↦
    ((Fintype.card F : ℤ) ^ finrank F X.subspace)
  have hg_eq : ∀ X : SubspaceFlat A, g X =
      ((Finset.univ.filter fun v : V ↦ v ∈ X.subspace).card : ℤ) := fun X ↦ by
    have _ : Fintype X.subspace := Fintype.ofFinite X.subspace
    have hcard : Fintype.card X.subspace = Fintype.card F ^ finrank F X.subspace :=
      Module.card_eq_pow_finrank
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ X.subspace).card =
        Fintype.card X.subspace := by
      rw [← Fintype.card_subtype]
    rw [hfilt, hcard, Nat.cast_pow]
  have hg_sum : ∀ X : SubspaceFlat A, g X = ∑ Y ∈ Finset.Ici X, f Y := fun X ↦ by
    rw [hg_eq]
    have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ X.subspace) =
        Finset.univ.filter (fun v : V ↦ minSubspaceFlat A v ∈ Finset.Ici X) := by
      ext v; simp [mem_subspace_iff_le_minSubspaceFlat]
    rw [hfilt]
    have hpart : ((Finset.univ.filter fun v : V ↦ minSubspaceFlat A v ∈ Finset.Ici X).card : ℤ) =
        ∑ Y ∈ Finset.Ici X,
          ((Finset.univ.filter fun v : V ↦ minSubspaceFlat A v = Y).card : ℤ) := by
      norm_cast
      simp_rw [Finset.card_filter]
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : minSubspaceFlat A v ∈ Finset.Ici X
      · simp only [hv, ↓reduceIte]
        rw [Finset.sum_eq_single (minSubspaceFlat A v)]
        · simp
        · intro Y _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hv).elim
      · simp only [hv, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun Y hY ↦ by
          simp [show minSubspaceFlat A v ≠ Y from fun hEq ↦ hv (hEq ▸ hY)]
    exact hpart
  have hbot := IncidenceAlgebra.moebius_inversion_top (𝕜 := ℤ) f g hg_sum ⊥
  have hchar : (charPolySubspace A).eval (Fintype.card F : ℤ) =
      ∑ Y ∈ Finset.Ici (⊥ : SubspaceFlat A), subspaceMobius A ⊥ Y * g Y := by
    rw [charPolySubspace_def, show Polynomial.eval (Fintype.card F : ℤ) _ =
      Polynomial.eval₂ (RingHom.id ℤ) (Fintype.card F : ℤ) _ from rfl,
      Polynomial.eval₂_finsetSum]
    have hIci : Finset.Ici (⊥ : SubspaceFlat A) = Finset.univ := by ext Y; simp
    rw [hIci]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.id_apply, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, g]
  simp only [subspaceMobius_def] at hchar
  rw [hchar, ← hbot]
  have hcomp : Finset.univ.filter (fun v : V ↦ minSubspaceFlat A v = ⊥) =
      Finset.univ.filter (fun v : V ↦ ∀ H ∈ A, v ∉ H) := by
    ext v; simp [minSubspaceFlat_eq_bot_iff hproper]
  simp only [f, hcomp, Nat.card_eq_fintype_card, Fintype.card_subtype]

end FiniteFieldPointCount

/-! ### 4. Non-vacuity and Sharpness Witnesses -/

section Witnesses

private def lineSubspace (K : Type*) [Field K] (i : Fin 3) : Submodule K (Fin 3 → K) :=
  Submodule.span K {Pi.single i (1 : K)}

private lemma mem_lineSubspace_iff {K : Type*} [Field K] (i : Fin 3) (x : Fin 3 → K) :
    x ∈ lineSubspace K i ↔ ∃ c : K, x = c • Pi.single i (1 : K) := by
  simp [lineSubspace, Submodule.mem_span_singleton, eq_comm]

private lemma lineSubspace_zero_ne_two (K : Type*) [Field K] :
    lineSubspace K 0 ≠ lineSubspace K 2 := fun h ↦ by
  have hmem : Pi.single (0 : Fin 3) (1 : K) ∈ lineSubspace K 2 :=
    h ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 2 _).mp hmem
  have hv := congrFun hc 0
  simp at hv

private lemma lineSubspace_inf_eq_bot (K : Type*) [Field K] :
    lineSubspace K 0 ⊓ lineSubspace K 2 = ⊥ := by
  ext x; simp only [Submodule.mem_inf, Submodule.mem_bot, mem_lineSubspace_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
  rintro ⟨⟨c₀, rfl⟩, ⟨c₂, hEq⟩⟩
  have hv := congrFun hEq 0
  simp at hv
  simp [hv]

/-- Two 1-dimensional lines (`codim = 2` subspaces) in `Fin 3 → K`: witnesses both general
subspace-arrangement point counting (`q^3 - 2q + 1`) and sharpness of the codimension-`1`
hypothesis in `sign_eval_neg_charPolySubspace_nonneg`. -/
noncomputable def twoSkewLinesSubspaceArr (K : Type*) [Field K] :
    Finset (Submodule K (Fin 3 → K)) := by
  classical exact {lineSubspace K 0, lineSubspace K 2}

private lemma flatFinset_twoSkewLinesSubspaceArr (K : Type*) [Field K] :
    subspaceFlatFinset (twoSkewLinesSubspaceArr K) =
      {⊤, lineSubspace K 0, lineSubspace K 2, ⊥} := by
  classical
  ext X
  simp only [mem_subspaceFlatFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases h0 : lineSubspace K 0 ∈ S <;> by_cases h2 : lineSubspace K 2 ∈ S
    · have hEq : S = {lineSubspace K 0, lineSubspace K 2} := by
        ext H; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by simpa [twoSkewLinesSubspaceArr] using hS h,
          fun h ↦ h.elim (fun he ↦ he ▸ h0) (fun he ↦ he ▸ h2)⟩
      rw [hEq, Finset.iInf_insert, Finset.iInf_singleton, lineSubspace_inf_eq_bot]
      simp
    · have hEq : S = {lineSubspace K 0} := by
        ext H; simp only [Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun he ↦ he ▸ h0⟩
        have hm := hS h
        simp only [twoSkewLinesSubspaceArr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · rfl
        · exact (h2 h).elim
      rw [hEq, Finset.iInf_singleton]; simp
    · have hEq : S = {lineSubspace K 2} := by
        ext H; simp only [Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun he ↦ he ▸ h2⟩
        have hm := hS h
        simp only [twoSkewLinesSubspaceArr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact (h0 h).elim
        · rfl
      rw [hEq, Finset.iInf_singleton]; simp
    · have hEq : S = ∅ := Finset.eq_empty_of_forall_notMem fun H hH ↦ by
        have hm := hS hH
        simp only [twoSkewLinesSubspaceArr, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact h0 hH
        · exact h2 hH
      rw [hEq]; simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{lineSubspace K 0}, by simp [twoSkewLinesSubspaceArr], by simp⟩
    · exact ⟨{lineSubspace K 2}, by simp [twoSkewLinesSubspaceArr], by simp⟩
    · exact ⟨{lineSubspace K 0, lineSubspace K 2}, by simp [twoSkewLinesSubspaceArr], by
        rw [Finset.iInf_insert, Finset.iInf_singleton, lineSubspace_inf_eq_bot]⟩

/-- The characteristic polynomial of two 1-dimensional subspaces `{span {e₀}, span {e₂}}` in
`Fin 3 → K` is `X^3 - 2 * X + 1`. -/
theorem charPolySubspace_twoSkewLinesSubspaceArr (K : Type*) [Field K] :
    charPolySubspace (twoSkewLinesSubspaceArr K) = Polynomial.X ^ 3 - 2 * Polynomial.X + 1 := by
  classical
  let A := twoSkewLinesSubspaceArr K
  let L0 : SubspaceFlat A := SubspaceFlat.ofSubspace (lineSubspace K 0)
    (mem_subspaceFlatFinset_of_mem (by simp [A, twoSkewLinesSubspaceArr]))
  let L2 : SubspaceFlat A := SubspaceFlat.ofSubspace (lineSubspace K 2)
    (mem_subspaceFlatFinset_of_mem (by simp [A, twoSkewLinesSubspaceArr]))
  have hbot_lt_L0 : (⊥ : SubspaceFlat A) < L0 := by
    rw [SubspaceFlat.lt_iff, SubspaceFlat.subspace_bot, SubspaceFlat.subspace_ofSubspace,
      lt_top_iff_ne_top]
    intro htop
    have hmem : Pi.single (1 : Fin 3) (1 : K) ∈ lineSubspace K 0 := htop ▸ trivial
    obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 0 _).mp hmem
    have hv := congrFun hc 1; simp at hv
  have hbot_lt_L2 : (⊥ : SubspaceFlat A) < L2 := by
    rw [SubspaceFlat.lt_iff, SubspaceFlat.subspace_bot, SubspaceFlat.subspace_ofSubspace,
      lt_top_iff_ne_top]
    intro htop
    have hmem : Pi.single (1 : Fin 3) (1 : K) ∈ lineSubspace K 2 := htop ▸ trivial
    obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 2 _).mp hmem
    have hv := congrFun hc 1; simp at hv
  have htop_eq : (⨅ H ∈ A, H) = (⊥ : Submodule K (Fin 3 → K)) := by
    change ⨅ H ∈ ({lineSubspace K 0, lineSubspace K 2} : Finset _), H = ⊥
    rw [Finset.iInf_insert, Finset.iInf_singleton, lineSubspace_inf_eq_bot]
  have hL0_lt_top : L0 < (⊤ : SubspaceFlat A) := by
    rw [SubspaceFlat.lt_iff, SubspaceFlat.subspace_top, SubspaceFlat.subspace_ofSubspace,
      htop_eq, bot_lt_iff_ne_bot]
    intro hbot
    have hmem : Pi.single (0 : Fin 3) (1 : K) ∈ lineSubspace K 0 := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have hv := congrFun hmem 0; simp at hv
  have hL2_lt_top : L2 < (⊤ : SubspaceFlat A) := by
    rw [SubspaceFlat.lt_iff, SubspaceFlat.subspace_top, SubspaceFlat.subspace_ofSubspace,
      htop_eq, bot_lt_iff_ne_bot]
    intro hbot
    have hmem : Pi.single (2 : Fin 3) (1 : K) ∈ lineSubspace K 2 := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have hv := congrFun hmem 2; simp at hv
  have hL0_ne_L2 : L0 ≠ L2 := fun h ↦
    lineSubspace_zero_ne_two K (congrArg SubspaceFlat.subspace h)
  have hnot_L0_L2 : ¬ L0 ≤ L2 := fun h ↦ by
    have hmem : Pi.single (2 : Fin 3) (1 : K) ∈ lineSubspace K 0 :=
      (SubspaceFlat.le_iff.mp h) (Submodule.subset_span rfl)
    obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 0 _).mp hmem
    have hv := congrFun hc 2; simp at hv
  have hnot_L2_L0 : ¬ L2 ≤ L0 := fun h ↦ by
    have hmem : Pi.single (0 : Fin 3) (1 : K) ∈ lineSubspace K 2 :=
      (SubspaceFlat.le_iff.mp h) (Submodule.subset_span rfl)
    obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 2 _).mp hmem
    have hv := congrFun hc 0; simp at hv
  have huniv : (Finset.univ : Finset (SubspaceFlat A)) = {⊥, L0, L2, ⊤} := by
    ext X; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx := X.subspace_mem_subspaceFlatFinset
    rw [flatFinset_twoSkewLinesSubspaceArr] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · exact Or.inl (SubspaceFlat.ext h)
    · exact Or.inr (Or.inl (SubspaceFlat.ext h))
    · exact Or.inr (Or.inr (Or.inl (SubspaceFlat.ext h)))
    · exact Or.inr (Or.inr (Or.inr (SubspaceFlat.ext (h.trans htop_eq.symm))))
  have hIco_L0 : Finset.Ico (⊥ : SubspaceFlat A) L0 = {⊥} := by
    ext X; simp only [Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨le_rfl, hbot_lt_L0⟩⟩
    have hx := huniv ▸ Finset.mem_univ X
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact (hlt.ne rfl).elim
    · exact (hnot_L2_L0 hlt.le).elim
    · exact (not_le_of_gt hlt (le_top : L0 ≤ ⊤)).elim
  have hIco_L2 : Finset.Ico (⊥ : SubspaceFlat A) L2 = {⊥} := by
    ext X; simp only [Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨le_rfl, hbot_lt_L2⟩⟩
    have hx := huniv ▸ Finset.mem_univ X
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact (hnot_L0_L2 hlt.le).elim
    · exact (hlt.ne rfl).elim
    · exact (not_le_of_gt hlt (le_top : L2 ≤ ⊤)).elim
  have hIco_top : Finset.Ico (⊥ : SubspaceFlat A) ⊤ = {⊥, L0, L2} := by
    ext X; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, ?_⟩
    · have hx := huniv ▸ Finset.mem_univ X
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hlt.ne rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨le_rfl, hbot_lt_L0.trans hL0_lt_top⟩
      · exact ⟨bot_le, hL0_lt_top⟩
      · exact ⟨bot_le, hL2_lt_top⟩
  have hmu_L0 : subspaceMobius A ⊥ L0 = -1 := by
    rw [subspaceMobius_def, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hbot_lt_L0.ne, hIco_L0,
      Finset.sum_singleton, IncidenceAlgebra.mu_self]
  have hmu_L2 : subspaceMobius A ⊥ L2 = -1 := by
    rw [subspaceMobius_def, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hbot_lt_L2.ne, hIco_L2,
      Finset.sum_singleton, IncidenceAlgebra.mu_self]
  have hmu_top : subspaceMobius A ⊥ ⊤ = 1 := by
    rw [subspaceMobius_def,
      IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (hbot_lt_L0.trans hL0_lt_top).ne,
      hIco_top, Finset.sum_insert (by simp [hbot_lt_L0.ne, hbot_lt_L2.ne]),
      Finset.sum_insert (by simp [hL0_ne_L2]), Finset.sum_singleton]
    have hm0 : (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SubspaceFlat A)) ⊥ L0 = -1 := by
      rwa [← subspaceMobius_def]
    have hm2 : (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (SubspaceFlat A)) ⊥ L2 = -1 := by
      rwa [← subspaceMobius_def]
    rw [IncidenceAlgebra.mu_self, hm0, hm2]; norm_num
  have hdim0 : finrank K L0.subspace = 1 := by
    rw [SubspaceFlat.subspace_ofSubspace, lineSubspace, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  have hdim2 : finrank K L2.subspace = 1 := by
    rw [SubspaceFlat.subspace_ofSubspace, lineSubspace, finrank_span_singleton]
    intro h0; have := congrFun h0 2; simp at this
  have hdim_top : finrank K (⊤ : SubspaceFlat A).subspace = 0 := by
    rw [SubspaceFlat.subspace_top, htop_eq, finrank_bot]
  rw [charPolySubspace_def, huniv]
  rw [Finset.sum_insert (by simp [hbot_lt_L0.ne, hbot_lt_L2.ne, (hbot_lt_L0.trans hL0_lt_top).ne]),
    Finset.sum_insert (by simp [hL0_ne_L2, hL0_lt_top.ne]),
    Finset.sum_insert (by simp [hL2_lt_top.ne]), Finset.sum_singleton]
  rw [subspaceMobius_self, hmu_L0, hmu_L2, hmu_top, SubspaceFlat.subspace_bot, finrank_top,
    Module.finrank_fin_fun, hdim0, hdim2, hdim_top]
  simp only [map_one, one_mul, map_neg, neg_mul, pow_one, pow_zero, mul_one]
  ring

/-- Sharpness witness for `sign_eval_neg_charPolySubspace_nonneg`: for `twoSkewLinesSubspaceArr K`
in `Fin 3 → K` (two codimension-`2` subspaces), `(-1)^3 * χ(A, -1) = -2 < 0`. -/
theorem sign_eval_neg_charPolySubspace_twoSkewLines_neg (K : Type*) [Field K] :
    (-1 : ℤ) ^ finrank K (Fin 3 → K) *
      (charPolySubspace (twoSkewLinesSubspaceArr K)).eval (-1) < 0 := by
  rw [Module.finrank_fin_fun, charPolySubspace_twoSkewLinesSubspaceArr]
  norm_num

/-- Positive finite-field point-counting witness for `twoSkewLinesSubspaceArr (ZMod 3)`:
`(charPolySubspace A).eval 3 = 22 = |(ZMod 3)^3 \ (L₀ ∪ L₂)|`. -/
theorem charPolySubspace_twoSkewLines_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (charPolySubspace (twoSkewLinesSubspaceArr (ZMod 3))).eval 3 = 22 ∧
      Nat.card {v : Fin 3 → ZMod 3 // ∀ H ∈ twoSkewLinesSubspaceArr (ZMod 3), v ∉ H} = 22 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have heval : (charPolySubspace (twoSkewLinesSubspaceArr (ZMod 3))).eval 3 = 22 := by
    rw [charPolySubspace_twoSkewLinesSubspaceArr]
    norm_num
  have hprop : ∀ H ∈ twoSkewLinesSubspaceArr (ZMod 3), H ≠ ⊤ := by
    classical
    intro H hH htop
    have h0 : lineSubspace (ZMod 3) 0 ≠ ⊤ := fun h ↦ by
      have hmem : Pi.single (1 : Fin 3) (1 : ZMod 3) ∈ lineSubspace (ZMod 3) 0 := h ▸ trivial
      obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 0 _).mp hmem
      have hv := congrFun hc 1; simp at hv
    have h2 : lineSubspace (ZMod 3) 2 ≠ ⊤ := fun h ↦ by
      have hmem : Pi.single (1 : Fin 3) (1 : ZMod 3) ∈ lineSubspace (ZMod 3) 2 := h ▸ trivial
      obtain ⟨c, hc⟩ := (mem_lineSubspace_iff 2 _).mp hmem
      have hv := congrFun hc 1; simp at hv
    simp only [twoSkewLinesSubspaceArr, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact h0 htop
    · exact h2 htop
  have hcnt := charPolySubspace_eval_eq_natCard_complement (twoSkewLinesSubspaceArr (ZMod 3)) hprop
  rw [ZMod.card, Nat.cast_ofNat, heval] at hcnt
  dsimp only
  exact ⟨heval, by omega⟩

end Witnesses

end HyperplaneArrangement
