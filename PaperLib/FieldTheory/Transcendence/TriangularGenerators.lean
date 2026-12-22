/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Transcendence.PurelyTranscendental

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Triangular Transformations of Free Generating Families in Field Extensions

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
free generating families of field extensions `F / K`, triangular transformations along well-founded
linear orders, tower combination via `Sum.elim`, transfer and embedding pull-back lemmas, and base
change of multivariate polynomial algebraic independence over field extensions.

## Main definitions

* `Algebra.IsFreeGeneratingFamily`: predicate asserting that an indexed family `ξ : ι → F` is
  algebraically independent over `K` and satisfies `IntermediateField.adjoin K (Set.range ξ) = ⊤`.
* `Algebra.IsTriangularTransform`: triangular transformation from `ξ : ι → F` to `η : ι → F`
  along a linear order on `ι`, meaning each `η a` has the form `φ * ξ a + ψ` with `φ ≠ 0` and
  `φ, ψ ∈ IntermediateField.adjoin K (ξ '' {b | b < a})`.

## Main results

* `Algebra.isFreeGeneratingFamily_iff`, `Algebra.isTriangularTransform_iff`: unfolding
  characterizations of free generating families and triangular transformations.
* `Algebra.IsFreeGeneratingFamily.isPurelyTranscendental`,
  `Algebra.IsFreeGeneratingFamily.isTranscendenceBasis`: every free generating family witnesses
  `Algebra.IsPurelyTranscendental K F` and forms a transcendence basis of `F / K`.
* `Algebra.IsTriangularTransform.adjoin_Iic_eq`, `Algebra.IsTriangularTransform.adjoin_Iio_eq`,
  `Algebra.IsTriangularTransform.adjoin_range_eq`: along any `[WellFoundedLT ι]`, triangular
  transformations preserve all closed and open initial subfields as well as the full generated
  intermediate field.
* `Algebra.IsTriangularTransform.algebraicIndependent`,
  `Algebra.IsTriangularTransform.isFreeGeneratingFamily`,
  `Algebra.IsTriangularTransform.isPurelyTranscendental`: invariance of algebraic independence, free
  generation, and pure transcendence under triangular transformations along `[WellFoundedLT ι]`.
* `Algebra.IsFreeGeneratingFamily.sumElim_comp`: tower combination of free generating families via
  `Sum.elim (algebraMap E F ∘ b) ξ`.
* `Algebra.IsFreeGeneratingFamily.of_algHom_injective`,
  `Algebra.IsFreeGeneratingFamily.map_algEquiv`, `Algebra.isFreeGeneratingFamily_equiv`:
  pull-back along injective `K`-algebra homomorphisms and transfer along field isomorphisms and
  index equivalences.
* `Algebra.algebraicIndependent_mvPolynomial_map_fractionRing`: persistence of algebraic
  independence of multivariate polynomials over a field extension `E / K` in
  `FractionRing (MvPolynomial σ E)`.

## References

* N. Bourbaki, *Algebra. II. Chapters 4--7*, Springer-Verlag, Berlin, 1990, ISBN 3-540-19375-8.
* S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, New
  York, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* N. Jacobson, *Basic Algebra. II*, 2nd ed., W. H. Freeman and Company, New York, 1989,
  ISBN 0-7167-1933-9.
* P. M. Cohn, *Basic Algebra: Groups, Rings and Fields*, Springer, London, 2003,
  doi:10.1007/978-0-85729-428-9, ISBN 1-85233-587-4.
* T. Miyata, *Invariants of Certain Groups I*, Nagoya Math. J. **41** (1971), 69–73,
  doi:10.1017/s0027763000014069.
* A. N. Panov, *Fields of $U$-invariants of matrix tuples*, arXiv:2404.04944 (2024) (source
  licensed under CC BY 4.0).

## Tags

field extension, purely transcendental, transcendence basis, algebraic independence, triangular
transformation, free generating family
-/

public section

universe u v w

open IntermediateField

namespace Algebra

section FreeGeneratingFamily

variable (K : Type u) {F : Type v} {ι : Type w} [Field K] [Field F] [Algebra K F]

/-- A family `ξ : ι → F` is a system of free generators of the field extension `F / K` if `ξ` is
algebraically independent over `K` and generates `F` as an intermediate field over `K`. -/
@[expose] def IsFreeGeneratingFamily (ξ : ι → F) : Prop :=
  AlgebraicIndependent K ξ ∧ IntermediateField.adjoin K (Set.range ξ) = ⊤

/-- Unfolding characterization of `Algebra.IsFreeGeneratingFamily`. -/
@[simp]
lemma isFreeGeneratingFamily_iff {ξ : ι → F} :
    IsFreeGeneratingFamily K ξ ↔
      AlgebraicIndependent K ξ ∧ IntermediateField.adjoin K (Set.range ξ) = ⊤ :=
  Iff.rfl

variable {K}

/-- A free generating family `ξ : ι → F` witnesses that `F / K` is purely transcendental. -/
theorem IsFreeGeneratingFamily.isPurelyTranscendental {ξ : ι → F}
    (hξ : IsFreeGeneratingFamily K ξ) :
    PaperLib.Algebra.IsPurelyTranscendental K F :=
  PaperLib.Algebra.IsPurelyTranscendental.of_algebraicIndependent hξ.1 hξ.2

/-- A free generating family `ξ : ι → F` forms a transcendence basis of `F / K`. -/
theorem IsFreeGeneratingFamily.isTranscendenceBasis {ξ : ι → F}
    (hξ : IsFreeGeneratingFamily K ξ) :
    IsTranscendenceBasis K ξ := by
  rw [hξ.1.isTranscendenceBasis_iff_isAlgebraic,
    ← IntermediateField.isAlgebraic_adjoin_iff_top, hξ.2]
  exact ⟨fun x ↦ isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField K F))⟩

/-- Transfer of `Algebra.IsFreeGeneratingFamily` along a `K`-algebra isomorphism. -/
theorem IsFreeGeneratingFamily.map_algEquiv {F' : Type*} [Field F'] [Algebra K F']
    (e : F ≃ₐ[K] F') {ξ : ι → F} (hξ : IsFreeGeneratingFamily K ξ) :
    IsFreeGeneratingFamily K (e ∘ ξ) := by
  refine ⟨hξ.1.map' (f := e.toAlgHom) e.injective, ?_⟩
  rw [Set.range_comp]
  change IntermediateField.adjoin K (e.toAlgHom '' Set.range ξ) = ⊤
  rw [← IntermediateField.adjoin_map, hξ.2, ← AlgHom.fieldRange_eq_map]
  exact AlgHom.fieldRange_eq_top.mpr e.surjective

/-- Pull-back of `Algebra.IsFreeGeneratingFamily` along an injective `K`-algebra homomorphism. -/
theorem IsFreeGeneratingFamily.of_algHom_injective {F' : Type*} [Field F'] [Algebra K F']
    (φ : F →ₐ[K] F') (hφ : Function.Injective φ) {ξ : ι → F}
    (hξ : IsFreeGeneratingFamily K (φ ∘ ξ)) :
    IsFreeGeneratingFamily K ξ := by
  refine ⟨hξ.1.of_comp φ, ?_⟩
  rw [← top_le_iff]
  intro x _
  have hx : φ x ∈ IntermediateField.adjoin K (Set.range (φ ∘ ξ)) := hξ.2 ▸ trivial
  rw [Set.range_comp, ← IntermediateField.adjoin_map, IntermediateField.mem_map] at hx
  rcases hx with ⟨y, hy, hyx⟩
  exact hφ hyx ▸ hy

/-- Transfer of `Algebra.IsFreeGeneratingFamily` along an equivalence of index types. -/
theorem isFreeGeneratingFamily_equiv {ι' : Type*} (e : ι ≃ ι') {ξ : ι' → F} :
    IsFreeGeneratingFamily K (ξ ∘ e) ↔ IsFreeGeneratingFamily K ξ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨h.1.comp e e.injective, ?_⟩⟩
  · exact (algebraicIndependent_equiv' e rfl).mp h.1
  · have hrange : Set.range (ξ ∘ e) = Set.range ξ := by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    exact hrange ▸ h.2
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    exact h.2

end FreeGeneratingFamily

section TriangularTransform

variable (K : Type u) {F : Type v} {ι : Type w}
  [Field K] [Field F] [Algebra K F] [LinearOrder ι]

/-- A family `η : ι → F` is obtained from `ξ : ι → F` by a triangular transformation relative to
the linear order on `ι` if each `η a` equals `φ * ξ a + ψ` for some `φ ≠ 0` and `φ, ψ` in the
intermediate field generated over `K` by `{ξ b | b < a}`. -/
@[expose] def IsTriangularTransform (ξ η : ι → F) : Prop :=
  ∀ a : ι, ∃ φ ∈ IntermediateField.adjoin K (ξ '' {b : ι | b < a}),
    ∃ ψ ∈ IntermediateField.adjoin K (ξ '' {b : ι | b < a}),
      φ ≠ 0 ∧ η a = φ * ξ a + ψ

/-- Unfolding characterization of `Algebra.IsTriangularTransform`. -/
@[simp]
lemma isTriangularTransform_iff {ξ η : ι → F} :
    IsTriangularTransform K ξ η ↔
      ∀ a : ι, ∃ φ ∈ IntermediateField.adjoin K (ξ '' {b : ι | b < a}),
        ∃ ψ ∈ IntermediateField.adjoin K (ξ '' {b : ι | b < a}),
          φ ≠ 0 ∧ η a = φ * ξ a + ψ :=
  Iff.rfl

variable {K}

private lemma adjoin_Iio_le_adjoin_Iic (ξ : ι → F) (a : ι) :
    IntermediateField.adjoin K (ξ '' {b : ι | b < a}) ≤
      IntermediateField.adjoin K (ξ '' {b : ι | b ≤ a}) :=
  IntermediateField.adjoin.mono K _ _ (Set.image_mono fun _ hb ↦ le_of_lt hb)

private theorem IsTriangularTransform.mem_adjoin_Iic_aux [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (a : ι) :
    η a ∈ IntermediateField.adjoin K (ξ '' {b : ι | b ≤ a}) ∧
      ξ a ∈ IntermediateField.adjoin K (η '' {b : ι | b ≤ a}) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨φ, hφ, ψ, hψ, hφ_ne, hη⟩ := htri a
    have hη_mem : η a ∈ IntermediateField.adjoin K (ξ '' {b : ι | b ≤ a}) := by
      rw [hη]
      exact add_mem (mul_mem (adjoin_Iio_le_adjoin_Iic ξ a hφ)
        (IntermediateField.subset_adjoin K _ ⟨a, le_rfl, rfl⟩))
        (adjoin_Iio_le_adjoin_Iic ξ a hψ)
    have hle : IntermediateField.adjoin K (ξ '' {b : ι | b < a}) ≤
        IntermediateField.adjoin K (η '' {b : ι | b ≤ a}) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨b, hba, rfl⟩
      exact IntermediateField.adjoin.mono K _ _
        (Set.image_mono fun _ hcb ↦ le_trans hcb (le_of_lt hba)) (ih b hba).2
    have hξ_eq : ξ a = φ⁻¹ * (η a - ψ) := by
      rw [hη, add_sub_cancel_right, inv_mul_cancel_left₀ hφ_ne]
    have hξ_mem : ξ a ∈ IntermediateField.adjoin K (η '' {b : ι | b ≤ a}) :=
      hξ_eq ▸ mul_mem (inv_mem (hle hφ))
        (sub_mem (IntermediateField.subset_adjoin K _ ⟨a, le_rfl, rfl⟩) (hle hψ))
    exact ⟨hη_mem, hξ_mem⟩

private lemma IsTriangularTransform.adjoin_image_mono [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) {S T : Set ι}
    (hST : ∀ b ∈ S, ∀ c ≤ b, c ∈ T) :
    IntermediateField.adjoin K (η '' S) ≤ IntermediateField.adjoin K (ξ '' T) := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨b, hb, rfl⟩
  exact IntermediateField.adjoin.mono K _ _
    (Set.image_mono fun c hcb ↦ hST b hb c hcb) (htri.mem_adjoin_Iic_aux b).1

private lemma IsTriangularTransform.adjoin_image_mono_symm [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) {S T : Set ι}
    (hST : ∀ b ∈ S, ∀ c ≤ b, c ∈ T) :
    IntermediateField.adjoin K (ξ '' S) ≤ IntermediateField.adjoin K (η '' T) := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨b, hb, rfl⟩
  exact IntermediateField.adjoin.mono K _ _
    (Set.image_mono fun c hcb ↦ hST b hb c hcb) (htri.mem_adjoin_Iic_aux b).2

/-- Along a well-founded linear order, a triangular transformation preserves all closed initial
generated subfields `K({ξ b | b ≤ a})`. -/
theorem IsTriangularTransform.adjoin_Iic_eq [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (a : ι) :
    IntermediateField.adjoin K (η '' {b : ι | b ≤ a}) =
      IntermediateField.adjoin K (ξ '' {b : ι | b ≤ a}) :=
  le_antisymm
    (htri.adjoin_image_mono fun _ hba _ hcb ↦ le_trans hcb hba)
    (htri.adjoin_image_mono_symm fun _ hba _ hcb ↦ le_trans hcb hba)

/-- Along a well-founded linear order, a triangular transformation preserves all open initial
generated subfields `K({ξ b | b < a})`. -/
theorem IsTriangularTransform.adjoin_Iio_eq [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (a : ι) :
    IntermediateField.adjoin K (η '' {b : ι | b < a}) =
      IntermediateField.adjoin K (ξ '' {b : ι | b < a}) :=
  le_antisymm
    (htri.adjoin_image_mono fun _ hba _ hcb ↦ lt_of_le_of_lt hcb hba)
    (htri.adjoin_image_mono_symm fun _ hba _ hcb ↦ lt_of_le_of_lt hcb hba)

/-- Along a well-founded linear order, a triangular transformation preserves the full intermediate
field generated over `K`. -/
theorem IsTriangularTransform.adjoin_range_eq [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) :
    IntermediateField.adjoin K (Set.range η) = IntermediateField.adjoin K (Set.range ξ) := by
  rw [← Set.image_univ, ← Set.image_univ]
  exact le_antisymm
    (htri.adjoin_image_mono fun _ _ _ _ ↦ trivial)
    (htri.adjoin_image_mono_symm fun _ _ _ _ ↦ trivial)

private lemma transcendental_of_linear_eq {E : Type*} [Field E] [Algebra E F]
    {x y φ ψ : F} (hx : Transcendental E x) (hφ : φ ∈ (algebraMap E F).fieldRange)
    (hψ : ψ ∈ (algebraMap E F).fieldRange) (hφ_ne : φ ≠ 0) (heq : y = φ * x + ψ) :
    Transcendental E y := by
  rcases hφ with ⟨φ₀, rfl⟩
  rcases hψ with ⟨ψ₀, rfl⟩
  intro hy
  have hx_eq : x = algebraMap E F φ₀⁻¹ * (y - algebraMap E F ψ₀) := by
    rw [heq, add_sub_cancel_right, map_inv₀, inv_mul_cancel_left₀ hφ_ne]
  exact hx (hx_eq ▸ (isAlgebraic_algebraMap φ₀⁻¹).mul (hy.sub (isAlgebraic_algebraMap ψ₀)))

private lemma algebraicIndependent_finset_of_isTriangularTransform [WellFoundedLT ι]
    {ξ η : ι → F} (hξ : AlgebraicIndependent K ξ) (htri : IsTriangularTransform K ξ η)
    (s : Finset ι) :
    AlgebraicIndependent K (fun x : s ↦ η x) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | hs_ne
    · exact algebraicIndependent_empty_type
    · -- Step 1: Remove the maximum index `a = max s` and invoke the inductive hypothesis.
      set a := s.max' hs_ne
      set s' := s.erase a
      have hs'_card : s'.card < n := hn ▸ Finset.card_erase_lt_of_mem (Finset.max'_mem s hs_ne)
      let S' : Set ι := ↑s'
      have hs'_ind : AlgebraicIndepOn K η S' := ih s'.card hs'_card s' rfl
      have hs_eq : insert a S' = (s : Set ι) := by
        have h1 : insert a s' = s := Finset.insert_erase (Finset.max'_mem s hs_ne)
        exact (Finset.coe_insert a s').symm.trans (congrArg ((↑) : Finset ι → Set ι) h1)
      -- Step 2: Show `η a` is transcendental over `E = K({ξ b | b < a})` and `K(η '' S')`.
      obtain ⟨φ, hφ, ψ, hψ, hφ_ne, hη⟩ := htri a
      set E := IntermediateField.adjoin K (ξ '' {b : ι | b < a})
      have htrans_ξ : Transcendental E (ξ a) := by
        rw [IntermediateField.transcendental_adjoin_iff]
        have hins_ind : AlgebraicIndepOn K ξ (insert a {b : ι | b < a}) :=
          hξ.comp Subtype.val Subtype.val_injective
        exact ((AlgebraicIndepOn.insert_iff (lt_irrefl a)).mp hins_ind).2
      have htrans_η_E : Transcendental E (η a) :=
        transcendental_of_linear_eq htrans_ξ ⟨⟨φ, hφ⟩, rfl⟩ ⟨⟨ψ, hψ⟩, rfl⟩ hφ_ne hη
      have hs'_sub_E : IntermediateField.adjoin K (η '' S') ≤ E := by
        have h1 : IntermediateField.adjoin K (η '' S') ≤
            IntermediateField.adjoin K (η '' {b : ι | b < a}) := by
          refine IntermediateField.adjoin.mono K _ _ (Set.image_mono fun b hb ↦ ?_)
          exact lt_of_le_of_ne (Finset.le_max' s b (Finset.mem_of_mem_erase hb))
            (Finset.ne_of_mem_erase hb)
        exact h1.trans (le_of_eq (htri.adjoin_Iio_eq a))
      have htrans_η : Transcendental (↥(Algebra.adjoin K (η '' S'))) (η a) := by
        refine (IntermediateField.transcendental_adjoin_iff
          (F := K) (E := F) (s := η '' S') (x := η a)).mp ?_
        rintro ⟨P, hP_ne, hP_eval⟩
        apply htrans_η_E
        refine ⟨P.map (IntermediateField.inclusion hs'_sub_E), Polynomial.map_ne_zero hP_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hP_eval
      -- Step 3: Adjoin `η a` to `η '' S'` and transport along `insert a S' = s`.
      have hins : AlgebraicIndependent K (fun x : ↥(insert a S') ↦ η x.val) :=
        hs'_ind.insert htrans_η
      let e : (s : Set ι) ≃ ↥(insert a S') :=
        ⟨fun x ↦ ⟨x.val, hs_eq.symm ▸ x.property⟩, fun x ↦ ⟨x.val, hs_eq ▸ x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (algebraicIndependent_equiv'
        (f := fun x : ↥(insert a S') ↦ η x.val) (g := fun x : s ↦ η x.val) e rfl).mpr hins

/-- Along a well-founded linear order, a triangular transformation preserves algebraic independence
over `K`. -/
theorem IsTriangularTransform.algebraicIndependent [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (hξ : AlgebraicIndependent K ξ) :
    AlgebraicIndependent K η := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  lift t to Finset ι using ht
  exact algebraicIndependent_finset_of_isTriangularTransform hξ htri t

/-- Along a well-founded linear order, if `ξ` freely generates `F / K` and `η` is obtained from
`ξ` by a triangular transformation, then `η` also freely generates `F / K`. -/
theorem IsTriangularTransform.isFreeGeneratingFamily [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (hξ : IsFreeGeneratingFamily K ξ) :
    IsFreeGeneratingFamily K η :=
  ⟨htri.algebraicIndependent hξ.1, htri.adjoin_range_eq.trans hξ.2⟩

/-- Along a well-founded linear order, a triangular transformation of a free generating family
yields a purely transcendental extension. -/
theorem IsTriangularTransform.isPurelyTranscendental [WellFoundedLT ι]
    {ξ η : ι → F} (htri : IsTriangularTransform K ξ η) (hξ : IsFreeGeneratingFamily K ξ) :
    PaperLib.Algebra.IsPurelyTranscendental K F :=
  (htri.isFreeGeneratingFamily hξ).isPurelyTranscendental

end TriangularTransform

section TowerSumElim

/-- In a tower of fields `K → E → F`, combining a free generating family `b : κ → E` of `E / K`
with a free generating family `ξ : ι → F` of `F / E` produces a free generating family
`Sum.elim (algebraMap E F ∘ b) ξ : κ ⊕ ι → F` of `F / K`. -/
theorem IsFreeGeneratingFamily.sumElim_comp
    {K : Type u} {E : Type v} {F : Type w} {κ ι : Type*}
    [Field K] [Field E] [Field F] [Algebra K E] [Algebra E F] [Algebra K F]
    [IsScalarTower K E F]
    {b : κ → E} (hb : IsFreeGeneratingFamily K b)
    {ξ : ι → F} (hξ : IsFreeGeneratingFamily E ξ) :
    IsFreeGeneratingFamily K (Sum.elim (algebraMap E F ∘ b) ξ) := by
  refine ⟨?_, ?_⟩
  · have hswap : Sum.elim ξ (algebraMap E F ∘ b) ∘ Equiv.sumComm κ ι =
        Sum.elim (algebraMap E F ∘ b) ξ := by
      ext x
      rcases x with x | x <;> rfl
    exact (algebraicIndependent_equiv' (Equiv.sumComm κ ι) hswap).mpr (hb.1.sumElim_comp hξ.1)
  · rw [← top_le_iff]
    have hE_le : IntermediateField.adjoin K (Set.range (algebraMap E F ∘ b)) =
        (⊥ : IntermediateField E F).restrictScalars K := by
      change IntermediateField.adjoin K (Set.range ((IsScalarTower.toAlgHom K E F) ∘ b)) = _
      rw [Set.range_comp, ← IntermediateField.adjoin_map, hb.2]
      ext x
      change (∃ y ∈ (⊤ : IntermediateField K E), algebraMap E F y = x) ↔
        x ∈ (⊥ : IntermediateField E F)
      simp [IntermediateField.mem_bot]
    have h_range : Set.range (Sum.elim (algebraMap E F ∘ b) ξ) =
        Set.range (algebraMap E F ∘ b) ∪ Set.range ξ := by
      ext x
      simp [Set.mem_range]
    rw [h_range, IntermediateField.adjoin_union, hE_le]
    let L :=
      (⊥ : IntermediateField E F).restrictScalars K ⊔ IntermediateField.adjoin K (Set.range ξ)
    intro x _
    have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ.2 ▸ trivial
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range ξ)
      (motive := fun y _ ↦ y ∈ L)
      (fun y hy ↦ (le_sup_right : IntermediateField.adjoin K (Set.range ξ) ≤ L)
        (IntermediateField.subset_adjoin K _ hy))
      (fun e ↦ (le_sup_left : (⊥ : IntermediateField E F).restrictScalars K ≤ L) ⟨e, rfl⟩)
      (fun _ _ _ _ hy hz ↦ add_mem hy hz)
      (fun _ _ hy ↦ inv_mem hy)
      (fun _ _ _ _ hy hz ↦ mul_mem hy hz) hx

private noncomputable def coeffProj {K : Type u} {E : Type v} {ι : Type*}
    [Field K] [Field E] (f : E → K) (p : MvPolynomial ι E) : MvPolynomial ι K :=
  ∑ m ∈ MvPolynomial.support p, MvPolynomial.monomial m (f (p.coeff m))

private lemma coeff_coeffProj {K : Type u} {E : Type v} {ι : Type*}
    [Field K] [Field E] (f : E → K) (hf : f 0 = 0) (p : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (coeffProj f p).coeff m = f (p.coeff m) := by
  classical
  unfold coeffProj
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ MvPolynomial.support p
  · rw [Finset.sum_eq_single m]
    · simp
    · intro x _ hxm
      simp [hxm.symm]
    · intro hm'
      exact absurd hm hm'
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, hf]
    · intro x hx
      have hxm : x ≠ m := fun h ↦ hm (h ▸ hx)
      simp [hxm.symm]

/-- Base change of algebraic independence for multivariate polynomials into the fraction field
over an extension field `E / K`. -/
theorem algebraicIndependent_mvPolynomial_map_fractionRing
    {K : Type u} {E : Type v} {σ ι : Type*}
    [Field K] [Field E] [Algebra K E]
    {B : ι → MvPolynomial σ K} (hB : AlgebraicIndependent K B) :
    AlgebraicIndependent E (fun i : ι ↦
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
        (MvPolynomial.map (algebraMap K E) (B i))) := by
  classical
  have hpoly : AlgebraicIndependent E (fun i : ι ↦ MvPolynomial.map (algebraMap K E) (B i)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    -- Step 1: Decompose `p` in a finite `K`-basis of the span `V ⊆ E` of its coefficients.
    let V : Submodule K E :=
      Submodule.span K (Set.image (fun m ↦ p.coeff m) (MvPolynomial.support p : Set (ι →₀ ℕ)))
    have hfin : FiniteDimensional K V :=
      FiniteDimensional.span_of_finite K ((MvPolynomial.support p).finite_toSet.image _)
    let d := Module.finrank K V
    let b : Module.Basis (Fin d) K V := Module.finBasis K V
    let proj : Fin d → (E → K) := fun k c ↦ if hc : c ∈ V then b.coord k ⟨c, hc⟩ else 0
    have hproj0 : ∀ k, proj k 0 = 0 := fun k ↦ by
      dsimp [proj]
      split_ifs with h
      · exact map_zero (b.coord k)
      · exact absurd V.zero_mem h
    have hp_eq : p = ∑ k : Fin d,
        MvPolynomial.C (b k : E) * MvPolynomial.map (algebraMap K E) (coeffProj (proj k) p) := by
      ext m
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      by_cases hm : m ∈ MvPolynomial.support p
      · have hmV : p.coeff m ∈ V := Submodule.subset_span ⟨m, hm, rfl⟩
        have hcoord : ∀ k, (coeffProj (proj k) p).coeff m = b.coord k ⟨p.coeff m, hmV⟩ := by
          intro k
          rw [coeff_coeffProj (proj k) (hproj0 k)]
          simp [proj, hmV]
        simp_rw [hcoord, b.coord_apply]
        have hval := congrArg V.subtype (b.sum_repr ⟨p.coeff m, hmV⟩)
        rw [map_sum] at hval
        simp_rw [map_smul, Algebra.smul_def, mul_comm (algebraMap K E _)] at hval
        exact hval.symm
      · have hm0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
        have hzero : ∀ k, (coeffProj (proj k) p).coeff m = 0 := fun k ↦ by
          rw [coeff_coeffProj (proj k) (hproj0 k), hm0, hproj0 k]
        simp [hm0, hzero]
    -- Step 2: Evaluate each `K`-polynomial projection at `B` and use linear independence of `b`.
    have hmap_eval : ∀ k, MvPolynomial.aeval (fun i ↦ MvPolynomial.map (algebraMap K E) (B i))
        (MvPolynomial.map (algebraMap K E) (coeffProj (proj k) p)) =
        MvPolynomial.map (algebraMap K E)
          (MvPolynomial.aeval B (coeffProj (proj k) p)) := by
      intro k
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.map_aeval]
      congr 1
      ext c
      simp [MvPolynomial.algebraMap_eq]
    rw [hp_eq] at hp
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, hmap_eval] at hp
    have hpk0 : ∀ k : Fin d, coeffProj (proj k) p = 0 := by
      intro k
      apply algebraicIndependent_iff.mp hB
      ext mon
      have hmon : (∑ j : Fin d, MvPolynomial.C (b j : E) *
          MvPolynomial.map (algebraMap K E)
            (MvPolynomial.aeval B (coeffProj (proj j) p))).coeff mon = 0 :=
        congrArg (fun x : MvPolynomial σ E ↦ x.coeff mon) hp
      rw [MvPolynomial.coeff_sum] at hmon
      simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hmon
      have hlin := linearIndependent_iff'.mp b.linearIndependent Finset.univ
        (fun j ↦ (MvPolynomial.aeval B (coeffProj (proj j) p)).coeff mon)
      refine hlin ?_ k (Finset.mem_univ k)
      apply Subtype.ext
      change V.subtype (∑ j : Fin d,
        (MvPolynomial.aeval B (coeffProj (proj j) p)).coeff mon • b j) = V.subtype 0
      rw [map_sum, map_zero]
      simp_rw [map_smul, Algebra.smul_def, mul_comm (algebraMap K E _)]
      exact hmon
    rw [hp_eq]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hpk0 k, map_zero, mul_zero]
  exact hpoly.map'
    (f := IsScalarTower.toAlgHom E (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)))
    (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)))

end TowerSumElim

end Algebra
