module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Abelian Difference Sets, Paley Quadratic Residues, Development, and Multipliers

This module develops $(v, k, l)$-difference sets in finite additive groups, their translation and
automorphism invariance, trivial difference-set families, development into symmetric
$(v, k, l)$-BIBDs (`Finset.IsBIBD`, `Finset.IsSymmetricBIBD`, `Configuration.IsBlockDesign`, and
`Configuration.IsSymmetricConfig`), Paley quadratic residue difference sets in finite fields of
order $q \equiv 3 \pmod 4$, and difference-set multiplier groups including Hall's coprime
fixed-translate theorem.

## Main declarations

- `Finset.IsDifferenceSet`, `Finset.differenceSetDevelopment`, `Finset.IsDifferenceSetMultiplier`,
  `Finset.IsNumericalMultiplier`, `AddEquiv.nsmulAddEquiv`: difference sets, development block
  family, and automorphism/numerical multipliers.
- `Finset.IsDifferenceSet.mul_sub_one_eq`, `AddEquiv.isDifferenceSet_map_iff`,
  `Finset.paleySevenDiffSet`: counting identity, invariance, trivial families, and `{1, 2, 4}`.
- `Finset.IsDifferenceSet.injective_image_add_right`,
  `Finset.IsDifferenceSet.card_differenceSetDevelopment`,
  `Finset.IsDifferenceSet.card_filter_subset_differenceSetDevelopment`,
  `Finset.IsDifferenceSet.isBIBD_differenceSetDevelopment`,
  `Finset.IsDifferenceSet.isSymmetricBIBD_differenceSetDevelopment`,
  `Finset.IsDifferenceSet.isBlockDesign_differenceSetDevelopment`,
  `Finset.IsDifferenceSet.isSymmetricConfig_differenceSetDevelopment`: development of an abelian
  difference set into a symmetric $(v, k, l)$-BIBD and symmetric block configuration.
- `FiniteField.quadraticResiduesSubgroup`, `FiniteField.quadraticResidues`,
  `FiniteField.quadraticNonResidues`, `FiniteField.card_quadraticResidues`,
  `FiniteField.isDifferenceSet_quadraticResidues`,
  `FiniteField.isSymmetricBIBD_differenceSetDevelopment_quadraticResidues`,
  `FiniteField.isBlockDesign_differenceSetDevelopment_quadraticResidues`,
  `FiniteField.isSymmetricConfig_differenceSetDevelopment_quadraticResidues`: quadratic residues,
  character/Legendre characterizations, and the Paley difference set and symmetric BIBD.
- `Finset.differenceSetMultiplierAddSubgroup`, `Finset.differenceSetMultiplierSubgroup`,
  `Finset.IsDifferenceSetMultiplier.toCollineation`, `Finset.existsUnique_translate_sum_eq_zero`,
  `Finset.IsDifferenceSetMultiplier.image_translate_eq_of_sum_eq_zero`,
  `Finset.existsUnique_translate_fixed_by_all_multipliers`,
  `FiniteField.isDifferenceSetMultiplier_toAddEquiv₀_quadraticResidues`: multiplier subgroups,
  induced collineations, Hall's coprime fixed-translate theorem, and Paley multipliers.
-/

@[expose] public section

namespace Finset
section DifferenceSetDefs
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
/-- A finite subset `D` of a finite additive group `G` is a `(v, k, l)`-difference set if
`Fintype.card G = v`, `#D = k`, and every nonzero `d ∈ G` has `l` representations `x - y = d` with
`(x, y) ∈ D ×ˢ D`. -/
def IsDifferenceSet (v k l : ℕ) (D : Finset G) : Prop :=
  Fintype.card G = v ∧ #D = k ∧ ∀ d : G, d ≠ 0 → #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) = l

/-- Propositional equality unfolding `Finset.IsDifferenceSet`. -/
lemma isDifferenceSet_def (v k l : ℕ) (D : Finset G) :
    D.IsDifferenceSet v k l = (Fintype.card G = v ∧ #D = k ∧
      ∀ d : G, d ≠ 0 → #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) = l) := rfl

/-- Characterization of a `(v, k, l)`-difference set by group size, subset size, and uniform
nonzero difference counts. -/
@[simp, grind =] lemma isDifferenceSet_iff {v k l : ℕ} {D : Finset G} :
    D.IsDifferenceSet v k l ↔ Fintype.card G = v ∧ #D = k ∧
      ∀ d : G, d ≠ 0 → #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) = l := Iff.rfl

/-- The carrier group `G` of a `(v, k, l)`-difference set has cardinality `v`. -/
lemma IsDifferenceSet.card_group {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    Fintype.card G = v := hD.1

/-- Every `(v, k, l)`-difference set `D` has cardinality `k`. -/
lemma IsDifferenceSet.card {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    #D = k := hD.2.1

/-- Every nonzero `d ∈ G` has `l` representations `x - y = d` in a `(v, k, l)`-difference set. -/
lemma IsDifferenceSet.card_filter_sub_eq {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l)
    {d : G} (hd : d ≠ 0) : #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) = l := hD.2.2 d hd

/-- The development `dev(D) = {D + g | g ∈ G}` of right translates of `D` in `G`. -/
def differenceSetDevelopment (D : Finset G) : Finset (Finset G) :=
  univ.image fun g : G ↦ D.image (· + g)

/-- Definitional unfolding of `Finset.differenceSetDevelopment`. -/
lemma differenceSetDevelopment_def (D : Finset G) :
    D.differenceSetDevelopment = univ.image fun g : G ↦ D.image (· + g) := rfl

/-- A block `β` lies in `Finset.differenceSetDevelopment D` iff `β = D + g` for some `g : G`. -/
@[simp, grind =] lemma mem_differenceSetDevelopment_iff {D β : Finset G} :
    β ∈ D.differenceSetDevelopment ↔ ∃ g : G, D.image (· + g) = β := by
  simp [differenceSetDevelopment]
end DifferenceSetDefs

section MultiplierDefs
variable {G : Type*} [AddGroup G] [DecidableEq G]
/-- An additive group automorphism `φ : G ≃+ G` is a difference set multiplier of `D ⊆ G` if
`φ(D) = D + g` for some `g ∈ G`. -/
def IsDifferenceSetMultiplier (φ : G ≃+ G) (D : Finset G) : Prop :=
  ∃ g : G, D.image φ = D.image (· + g)

/-- Propositional equality unfolding `Finset.IsDifferenceSetMultiplier`. -/
lemma isDifferenceSetMultiplier_def (φ : G ≃+ G) (D : Finset G) :
    IsDifferenceSetMultiplier φ D = ∃ g : G, D.image φ = D.image (· + g) := rfl

/-- Characterization of `Finset.IsDifferenceSetMultiplier` as existence of a translate `g : G`
with `φ(D) = D + g`. -/
@[simp, grind =] lemma isDifferenceSetMultiplier_iff {φ : G ≃+ G} {D : Finset G} :
    IsDifferenceSetMultiplier φ D ↔ ∃ g : G, D.image φ = D.image (· + g) := Iff.rfl

/-- A natural number `t` is a numerical multiplier of `D ⊆ G` if `t.Coprime (Fintype.card G)` and
`t • D = D + g` for some `g ∈ G`. -/
def IsNumericalMultiplier [Fintype G] (t : ℕ) (D : Finset G) : Prop :=
  Nat.Coprime t (Fintype.card G) ∧ ∃ g : G, D.image (t • ·) = D.image (· + g)

/-- Propositional equality unfolding `Finset.IsNumericalMultiplier`. -/
lemma isNumericalMultiplier_def [Fintype G] (t : ℕ) (D : Finset G) :
    IsNumericalMultiplier t D =
      (Nat.Coprime t (Fintype.card G) ∧ ∃ g : G, D.image (t • ·) = D.image (· + g)) := rfl

/-- Characterization of `Finset.IsNumericalMultiplier` by coprimality to `|G|` and existence of a
translate `g : G` with `t • D = D + g`. -/
@[simp, grind =] lemma isNumericalMultiplier_iff [Fintype G] {t : ℕ} {D : Finset G} :
    IsNumericalMultiplier t D ↔
      Nat.Coprime t (Fintype.card G) ∧ ∃ g : G, D.image (t • ·) = D.image (· + g) := Iff.rfl
end MultiplierDefs
end Finset

namespace AddEquiv
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- For `t` coprime to `Fintype.card G`, `x ↦ t • x` is an additive automorphism of `G`. -/
noncomputable def nsmulAddEquiv {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) : G ≃+ G :=
  { nsmulCoprime ((Nat.card_eq_fintype_card (α := G)).symm ▸ ht.symm) with
    map_add' := fun x y ↦ nsmul_add x y t }

/-- Forward evaluation of `AddEquiv.nsmulAddEquiv ht` as scalar multiplication `t • x`. -/
@[simp, grind =] lemma nsmulAddEquiv_apply {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) (x : G) :
    nsmulAddEquiv ht x = t • x := rfl

/-- Inverse evaluation of `AddEquiv.nsmulAddEquiv ht` via the Bézout coefficient
`(Fintype.card G).gcdB t`. -/
@[simp, grind =] lemma nsmulAddEquiv_symm_apply {t : ℕ} (ht : Nat.Coprime t (Fintype.card G))
    (x : G) : (nsmulAddEquiv ht).symm x = (Fintype.card G).gcdB t • x := by
  change (Nat.card G).gcdB t • x = _
  rw [Nat.card_eq_fintype_card]
end AddEquiv

namespace Finset
section NumericalMultiplierBridge
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- For `t` coprime to `Fintype.card G`, `t` is a numerical multiplier of `D` iff
`AddEquiv.nsmulAddEquiv ht` is a difference set multiplier of `D`. -/
theorem isNumericalMultiplier_iff_isDifferenceSetMultiplier {t : ℕ}
    (ht : Nat.Coprime t (Fintype.card G)) {D : Finset G} :
    IsNumericalMultiplier t D ↔ IsDifferenceSetMultiplier (AddEquiv.nsmulAddEquiv ht) D :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩

/-- Every numerical multiplier of `D` induces a difference set multiplier via `nsmulAddEquiv`. -/
theorem IsNumericalMultiplier.isDifferenceSetMultiplier {t : ℕ} {D : Finset G}
    (h : IsNumericalMultiplier t D) :
    IsDifferenceSetMultiplier (AddEquiv.nsmulAddEquiv h.1) D := h.2
end NumericalMultiplierBridge

section CountingAndInvariance
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
  {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
/-- Every `(v, k, l)`-difference set `D ⊆ G` satisfies `k * (k - 1) = l * (v - 1)`. -/
theorem IsDifferenceSet.mul_sub_one_eq {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    k * (k - 1) = l * (v - 1) := by
  have hoff : #D.offDiag = ∑ d ∈ (univ : Finset G).erase 0,
      #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) := by
    rw [card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 - p.2)
      (s := D.offDiag) (t := (univ : Finset G).erase 0)]
    · refine sum_congr rfl fun d hd ↦ congr_arg Finset.card ?_
      ext ⟨x, y⟩; simp only [mem_filter, mem_offDiag, mem_product, and_congr_left_iff]
      intro hxy; have hd0 : d ≠ 0 := (mem_erase.mp hd).1
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
        fun h ↦ ⟨h.1, h.2, fun hEq ↦ hd0 (by rw [← hxy, hEq, sub_self])⟩⟩
    · intro p hp; rw [mem_coe, mem_offDiag] at hp
      exact mem_coe.mpr (mem_erase.mpr ⟨sub_ne_zero.mpr hp.2.2, mem_univ _⟩)
  have hsum : ∑ d ∈ (univ : Finset G).erase 0,
      #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) = (v - 1) * l := by
    rw [sum_congr rfl fun _ hd ↦ hD.card_filter_sub_eq (mem_erase.mp hd).1, sum_const,
      card_erase_of_mem (mem_univ 0), card_univ, hD.card_group, smul_eq_mul]
  have hcard : #D.offDiag = k * (k - 1) := by
    rw [offDiag_card, hD.card, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcard, hoff, hsum, Nat.mul_comm]

/-- Right translation by `g ∈ G` preserves `(v, k, l)`-difference sets. -/
theorem IsDifferenceSet.image_add_right {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l)
    (g : G) : (D.image (· + g)).IsDifferenceSet v k l := by
  refine ⟨hD.card_group, ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective D (add_left_injective g), hD.card]
  · rw [← hD.card_filter_sub_eq hd]
    refine Finset.card_bij (fun p _ ↦ (p.1 - g, p.2 - g)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp ⊢
      rcases mem_image.mp hp.1.1 with ⟨x₀, hx₀, rfl⟩; rcases mem_image.mp hp.1.2 with ⟨y₀, hy₀, rfl⟩
      simp only [add_sub_cancel_right]; exact ⟨⟨hx₀, hy₀⟩, by rw [← hp.2, add_sub_add_right_eq_sub]⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      injection heq with hx hy; exact Prod.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy)
    · rintro ⟨x₀, y₀⟩ hp; rw [mem_filter, mem_product] at hp
      refine ⟨(x₀ + g, y₀ + g), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩,
        by dsimp; rw [add_sub_add_right_eq_sub, hp.2]⟩, by simp⟩

/-- Transporting a `(v, k, l)`-difference set along `e : G ≃+ H` yields a `(v, k, l)`-difference
set. -/
lemma _root_.AddEquiv.isDifferenceSet_map (e : G ≃+ H) {v k l : ℕ} {D : Finset G}
    (h : D.IsDifferenceSet v k l) : (D.map e.toEmbedding).IsDifferenceSet v k l := by
  have hcardG : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  refine ⟨hcardG.symm ▸ h.card_group, by simpa using h.card, fun d hd ↦ ?_⟩
  have hed : e.symm d ≠ 0 := by simpa using hd
  rw [← h.card_filter_sub_eq hed]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨x', y'⟩ hp; rw [mem_filter, mem_product] at hp ⊢
    rcases mem_map.mp hp.1.1 with ⟨x, hx, rfl⟩; rcases mem_map.mp hp.1.2 with ⟨y, hy, rfl⟩
    dsimp at hp ⊢; rw [e.symm_apply_apply, e.symm_apply_apply]
    exact ⟨⟨hx, hy⟩, e.injective (by rw [map_sub, hp.2, e.apply_symm_apply])⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    injection heq with hx hy; exact Prod.ext (e.symm.injective hx) (e.symm.injective hy)
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp
    refine ⟨(e x, e y), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩,
      by dsimp at hp ⊢; rw [← map_sub, hp.2, e.apply_symm_apply]⟩, by simp⟩

/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsDifferenceSet`. -/
theorem _root_.AddEquiv.isDifferenceSet_map_iff (e : G ≃+ H) {v k l : ℕ} {D : Finset G} :
    (D.map e.toEmbedding).IsDifferenceSet v k l ↔ D.IsDifferenceSet v k l := by
  refine ⟨fun h ↦ ?_, AddEquiv.isDifferenceSet_map e⟩
  have h' := AddEquiv.isDifferenceSet_map e.symm h
  have heq : (D.map e.toEmbedding).map e.symm.toEmbedding = D := by ext x; simp
  rwa [heq] at h'

/-- Any singleton `{a} ⊆ G` is a `(Fintype.card G, 1, 0)`-difference set. -/
theorem isDifferenceSet_singleton (a : G) :
    ({a} : Finset G).IsDifferenceSet (Fintype.card G) 1 0 := by
  refine ⟨rfl, card_singleton a, fun d hd ↦ ?_⟩
  rw [card_eq_zero, filter_eq_empty_iff]; rintro ⟨x, y⟩ hxy
  rw [mem_product, mem_singleton, mem_singleton] at hxy
  dsimp at hxy ⊢; rw [hxy.1, hxy.2, sub_self]; exact hd.symm

/-- The full group `univ : Finset G` is a `(Fintype.card G, Fintype.card G, Fintype.card G)`
difference set. -/
theorem isDifferenceSet_univ :
    (univ : Finset G).IsDifferenceSet (Fintype.card G) (Fintype.card G) (Fintype.card G) := by
  refine ⟨rfl, card_univ, fun d _ ↦ ?_⟩
  rw [← card_univ]; refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ _; exact mem_univ y
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : y₁ = y₂); rw [mem_filter] at hp₁ hp₂
    exact Prod.ext (sub_left_inj.mp (hp₁.2.trans hp₂.2.symm)) rfl
  · intro y _; exact ⟨(d + y, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      add_sub_cancel_right d y⟩, rfl⟩

/-- For any `a ∈ G`, the punctured group `univ.erase a` is a
`(Fintype.card G, Fintype.card G - 1, Fintype.card G - 2)`-difference set (guarding `2 ≤ |G|` in
applications so `|G| - 2` avoids natural-number subtraction clamping). -/
theorem isDifferenceSet_univ_erase (a : G) :
    ((univ : Finset G).erase a).IsDifferenceSet
      (Fintype.card G) (Fintype.card G - 1) (Fintype.card G - 2) := by
  refine ⟨rfl, by rw [card_erase_of_mem (mem_univ a), card_univ], fun d hd ↦ ?_⟩
  have hmem : -d + a ∈ (univ : Finset G).erase a :=
    mem_erase.mpr ⟨fun h ↦ hd (by simpa using h), mem_univ _⟩
  have hcard : #(((univ : Finset G).erase a).erase (-d + a)) = Fintype.card G - 2 := by
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ a), card_univ]; omega
  rw [← hcard]; refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product, mem_erase, mem_erase] at hp
    rw [mem_erase, mem_erase]; dsimp at hp ⊢
    exact ⟨fun hy ↦ hp.1.1.1 (by rw [eq_add_of_sub_eq hp.2, hy, add_neg_cancel_left]),
      hp.1.2.1, mem_univ _⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : y₁ = y₂); rw [mem_filter] at hp₁ hp₂
    exact Prod.ext (sub_left_inj.mp (hp₁.2.trans hp₂.2.symm)) rfl
  · intro y hy; rw [mem_erase, mem_erase] at hy; refine ⟨(d + y, y), ?_, rfl⟩
    rw [mem_filter, mem_product, mem_erase, mem_erase]; dsimp
    exact ⟨⟨⟨fun hdy ↦ hy.1 (eq_neg_add_of_add_eq hdy), mem_univ _⟩, ⟨hy.2.1, mem_univ _⟩⟩,
      add_sub_cancel_right d y⟩
end CountingAndInvariance

section AbelianInvariance
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- Left translation by `g ∈ G` preserves `(v, k, l)`-difference sets in an abelian group. -/
theorem IsDifferenceSet.image_add_left {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l)
    (g : G) : (D.image (g + ·)).IsDifferenceSet v k l := by
  have heq : D.image (g + ·) = D.image (· + g) := by ext x; simp [add_comm]
  exact heq ▸ hD.image_add_right g

/-- Negation preserves `(v, k, l)`-difference sets in an abelian group. -/
theorem IsDifferenceSet.image_neg {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    (D.image (- ·)).IsDifferenceSet v k l := by
  have heq : D.image (- ·) = D.map (AddEquiv.neg G).toEmbedding := by
    ext x; simp [neg_eq_iff_eq_neg]
  rw [heq]; exact (AddEquiv.isDifferenceSet_map_iff (AddEquiv.neg G)).mpr hD
end AbelianInvariance

section PaleySevenWitnesses
/-- The quadratic residue difference set `{1, 2, 4}` in `ZMod 7`. -/
def paleySevenDiffSet : Finset (ZMod 7) := {1, 2, 4}

/-- Definitional unfolding of `Finset.paleySevenDiffSet`. -/
lemma paleySevenDiffSet_def : paleySevenDiffSet = ({1, 2, 4} : Finset (ZMod 7)) := rfl

/-- An element of `ZMod 7` lies in `Finset.paleySevenDiffSet` iff it equals `1`, `2`, or `4`. -/
@[simp, grind =] lemma mem_paleySevenDiffSet {x : ZMod 7} :
    x ∈ paleySevenDiffSet ↔ x = 1 ∨ x = 2 ∨ x = 4 := by simp [paleySevenDiffSet]

/-- The Paley difference set `Finset.paleySevenDiffSet` has cardinality `3`. -/
@[simp, grind =] lemma card_paleySevenDiffSet : #paleySevenDiffSet = 3 := by decide

/-- The subset `{1, 2, 4}` in `ZMod 7` is a `(7, 3, 1)`-difference set. -/
theorem isDifferenceSet_paleySevenDiffSet :
    paleySevenDiffSet.IsDifferenceSet 7 3 1 := by rw [isDifferenceSet_iff, ZMod.card 7]; decide

/-- Positive non-vacuity witness: there exists a `(7, 3, 1)`-difference set in `ZMod 7`. -/
lemma exists_isDifferenceSet_zmod_seven : ∃ D : Finset (ZMod 7), D.IsDifferenceSet 7 3 1 :=
  ⟨paleySevenDiffSet, isDifferenceSet_paleySevenDiffSet⟩

/-- Negative non-tautology witness: `{0, 1, 2}` in `ZMod 7` is not a `(7, 3, 1)`-difference set. -/
theorem not_isDifferenceSet_zero_one_two_zmod_seven :
    ¬ ({0, 1, 2} : Finset (ZMod 7)).IsDifferenceSet 7 3 1 := by
  rw [isDifferenceSet_iff, ZMod.card 7]; decide
end PaleySevenWitnesses

section DifferenceSetDevelopment
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- Every `(v, k, l)`-difference set with `2 ≤ k` satisfies `0 < l`. -/
lemma IsDifferenceSet.pos {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) :
    0 < l := by
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  rw [hD.mul_sub_one_eq] at hpos; exact Nat.pos_of_mul_pos_right hpos

/-- Every `(v, k, l)`-difference set with `2 ≤ k` and `k < v` satisfies `l < k`. -/
lemma IsDifferenceSet.lt_card {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l)
    (hk : 2 ≤ k) (hkv : k < v) : l < k := by
  have hlt : l * (v - 1) < k * (v - 1) := by
    rw [← hD.mul_sub_one_eq]; exact (Nat.mul_lt_mul_left (by omega)).mpr (by omega)
  exact (Nat.mul_lt_mul_right (by omega)).mp hlt

/-- When `2 ≤ k < v`, right translation `g ↦ D.image (· + g)` of `D` is injective on `G`. -/
theorem IsDifferenceSet.injective_image_add_right {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    Function.Injective fun g : G ↦ D.image (· + g) := by
  intro g₁ g₂ heq; dsimp at heq; by_contra hne
  have hd : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
  have hle : k ≤ l := by
    rw [← hD.card, ← hD.card_filter_sub_eq hd]
    refine Finset.card_le_card_of_injOn (fun y ↦ (y + (g₁ - g₂), y)) ?_
      (fun _ _ _ _ h ↦ by injection h)
    intro y hy; rw [mem_coe] at hy; rw [mem_coe, mem_filter, mem_product]
    have hy1 : y + g₁ ∈ D.image (· + g₁) := mem_image_of_mem _ hy
    rw [heq, mem_image] at hy1; rcases hy1 with ⟨x, hx, hxg⟩
    have hx' : x = y + (g₁ - g₂) := by
      rw [← add_sub_cancel_right x g₂, hxg, add_sub_assoc]
    exact ⟨⟨by simpa [hx'] using hx, hy⟩, add_sub_cancel_left y (g₁ - g₂)⟩
  exact (not_le_of_gt (hD.lt_card hk hkv)) hle

/-- The development of a `(v, k, l)`-difference set `D ⊆ G` with `2 ≤ k < v` has cardinality `v`. -/
theorem IsDifferenceSet.card_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    #D.differenceSetDevelopment = v := by
  rw [differenceSetDevelopment, card_image_of_injective _ (hD.injective_image_add_right hk hkv),
    card_univ, hD.card_group]

/-- Every block in `D.differenceSetDevelopment` of a `(v, k, l)`-difference set has size `k`. -/
lemma IsDifferenceSet.card_mem_differenceSetDevelopment {v k l : ℕ} {D β : Finset G}
    (hD : D.IsDifferenceSet v k l) (hβ : β ∈ D.differenceSetDevelopment) : #β = k := by
  rcases mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩
  rw [card_image_of_injective D (add_left_injective g), hD.card]

/-- Every `2`-subset `T ⊆ G` lies in `l` blocks of `D.differenceSetDevelopment` when `2 ≤ k < v`. -/
theorem IsDifferenceSet.card_filter_subset_differenceSetDevelopment {v k l : ℕ} {D T : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) (hT : #T = 2) :
    #(D.differenceSetDevelopment.filter fun β ↦ T ⊆ β) = l := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT; have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [differenceSetDevelopment, filter_image,
    card_image_of_injective _ (fun g₁ g₂ h ↦ hD.injective_image_add_right hk hkv h),
    ← hD.card_filter_sub_eq hdiff]
  refine Finset.card_bij (fun g _ ↦ (a - g, b - g)) ?_ ?_ ?_
  · intro g hg; rw [mem_filter] at hg
    rcases mem_image.mp (hg.2 (mem_insert_self a {b})) with ⟨x, hx, rfl⟩
    rcases mem_image.mp (hg.2 (mem_insert_of_mem (mem_singleton_self b))) with ⟨y, hy, rfl⟩
    rw [mem_filter, mem_product]; simp only [add_sub_cancel_right]; exact ⟨⟨hx, hy⟩, by abel⟩
  · intro g₁ _ g₂ _ heq; injection heq with ha _; exact sub_right_inj.mp ha
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp; dsimp at hp; refine ⟨a - x, ?_, ?_⟩
    · rw [mem_filter]; refine ⟨mem_univ _, fun z hz ↦ ?_⟩
      rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
      · exact mem_image.mpr ⟨x, hp.1.1, by abel⟩
      · exact mem_image.mpr ⟨y, hp.1.2, by
          calc y + (a - x) = a - (x - y) := by abel
            _ = a - (a - z) := by rw [hp.2]
            _ = z := by abel⟩
    · refine Prod.ext (sub_sub_cancel a x) ?_
      calc b - (a - x) = x - (a - b) := by abel
        _ = x - (x - y) := by rw [hp.2]
        _ = y := by abel

/-- Development of an abelian `(v, k, l)`-difference set (`2 ≤ k < v`) into a `(v, k, l)`-BIBD. -/
theorem IsDifferenceSet.isBIBD_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    (D.differenceSetDevelopment).IsBIBD v k l :=
  isBIBD_iff.mpr ⟨hD.card_group, hD.pos hk, fun _ hβ ↦ hD.card_mem_differenceSetDevelopment hβ,
    fun _ hT ↦ hD.card_filter_subset_differenceSetDevelopment hk hkv hT⟩

/-- Development of an abelian `(v, k, l)`-difference set (`2 ≤ k < v`) into a symmetric BIBD. -/
theorem IsDifferenceSet.isSymmetricBIBD_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    (D.differenceSetDevelopment).IsSymmetricBIBD v k l :=
  ⟨hD.isBIBD_differenceSetDevelopment hk hkv, hD.card_differenceSetDevelopment hk hkv⟩

/-- In `(G, D.differenceSetDevelopment)`, every block has `pointCount` equal to `k`. -/
lemma IsDifferenceSet.pointCount_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (β : D.differenceSetDevelopment) :
    Configuration.pointCount G β = k :=
  (pointCount_blockSubtype _ β).trans (hD.card_mem_differenceSetDevelopment β.property)

/-- When `2 ≤ k < v`, distinct points in `D.differenceSetDevelopment` have `pairLineCount = l`. -/
lemma IsDifferenceSet.pairLineCount_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) {p₁ p₂ : G} (hne : p₁ ≠ p₂) :
    Configuration.pairLineCount D.differenceSetDevelopment p₁ p₂ = l :=
  (pairLineCount_blockSubtype_eq_card_filter _ p₁ p₂).trans
    (hD.card_filter_subset_differenceSetDevelopment hk hkv (card_pair hne))

/-- `(G, D.differenceSetDevelopment)` is `k`-line-regular for any `(v, k, l)`-difference set `D`. -/
theorem IsDifferenceSet.isLineRegular_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) : Configuration.IsLineRegular G D.differenceSetDevelopment k :=
  { pointCount_eq := hD.pointCount_differenceSetDevelopment }

/-- `(G, D.differenceSetDevelopment)` is `l`-pairwise balanced when `2 ≤ k < v`. -/
theorem IsDifferenceSet.isPairwiseBalanced_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    Configuration.IsPairwiseBalanced G D.differenceSetDevelopment l :=
  { pairLineCount_eq := hD.pairLineCount_differenceSetDevelopment hk hkv }

/-- `(G, D.differenceSetDevelopment)` is a `(k, l)`-block design when `2 ≤ k < v`. -/
theorem IsDifferenceSet.isBlockDesign_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    Configuration.IsBlockDesign G D.differenceSetDevelopment k l :=
  (hD.isBIBD_differenceSetDevelopment hk hkv).configurationIsBlockDesign

/-- `(G, D.differenceSetDevelopment)` is `k`-symmetric when `2 ≤ k < v`. -/
theorem IsDifferenceSet.isSymmetricConfig_differenceSetDevelopment {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    Configuration.IsSymmetricConfig G D.differenceSetDevelopment k :=
  (hD.isSymmetricBIBD_differenceSetDevelopment hk hkv).configurationIsSymmetricConfig (by omega)

/-- In `ZMod 7`, the development of `{1, 2, 4}` consists of the `7` Fano translates. -/
theorem differenceSetDevelopment_paleySevenDiffSet_eq :
    paleySevenDiffSet.differenceSetDevelopment =
      {{1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {0, 4, 5}, {1, 5, 6}, {0, 2, 6}, {0, 1, 3}} := by decide

/-- The development of `{1, 2, 4}` in `ZMod 7` is a `(7, 3, 1)`-BIBD. -/
theorem isBIBD_differenceSetDevelopment_paleySevenDiffSet :
    paleySevenDiffSet.differenceSetDevelopment.IsBIBD 7 3 1 :=
  isDifferenceSet_paleySevenDiffSet.isBIBD_differenceSetDevelopment (by decide) (by decide)

/-- The development of `{1, 2, 4}` in `ZMod 7` is a symmetric `(7, 3, 1)`-BIBD. -/
theorem isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet :
    paleySevenDiffSet.differenceSetDevelopment.IsSymmetricBIBD 7 3 1 :=
  isDifferenceSet_paleySevenDiffSet.isSymmetricBIBD_differenceSetDevelopment (by decide) (by decide)

/-- The development of `{1, 2, 4}` in `ZMod 7` is a `(3, 1)`-block design. -/
theorem isBlockDesign_differenceSetDevelopment_paleySevenDiffSet :
    Configuration.IsBlockDesign (ZMod 7) paleySevenDiffSet.differenceSetDevelopment 3 1 :=
  isDifferenceSet_paleySevenDiffSet.isBlockDesign_differenceSetDevelopment (by decide) (by decide)

/-- The development of `{1, 2, 4}` in `ZMod 7` is `3`-symmetric. -/
theorem isSymmetricConfig_differenceSetDevelopment_paleySevenDiffSet :
    Configuration.IsSymmetricConfig (ZMod 7) paleySevenDiffSet.differenceSetDevelopment 3 :=
  isDifferenceSet_paleySevenDiffSet.isSymmetricConfig_differenceSetDevelopment (by decide)
    (by decide)
end DifferenceSetDevelopment
end Finset

namespace FiniteField
open Finset
section QuadraticResidues
variable {F : Type*} [Field F]
/-- When `ringChar F ≠ 2`, the product of two non-squares in `F` is a square. -/
lemma isSquare_mul_of_not_isSquare [Finite F] (hF : ringChar F ≠ 2) {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  cases nonempty_fintype F
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb IsSquare.zero
  rw [FiniteField.isSquare_iff hF (mul_ne_zero ha0 hb0), ← Nat.card_eq_fintype_card, mul_pow,
    TauCeti.FiniteField.pow_card_div_two_eq_neg_one ha,
    TauCeti.FiniteField.pow_card_div_two_eq_neg_one hb, neg_one_mul, neg_neg]

/-- Any finite field `F` with `Fintype.card F % 4 = 3` has `ringChar F ≠ 2`. -/
lemma ringChar_ne_two_of_card_mod_four_eq_three [Fintype F] (hq : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := fun h ↦ by have := (FiniteField.even_card_iff_char_two (F := F)).mp h; omega

/-- When `Fintype.card F % 4 = 3`, `-1` is not a square in `F`. -/
theorem not_isSquare_neg_one_of_card_mod_four_eq_three [Fintype F] (hq : Fintype.card F % 4 = 3) :
    ¬ IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.not.mpr (not_ne_iff.mpr hq)

/-- When `Fintype.card F % 4 = 3` and `x ≠ 0`, `IsSquare (-x) ↔ ¬ IsSquare x`. -/
theorem isSquare_neg_iff_not_isSquare [Fintype F] (hq : Fintype.card F % 4 = 3) {x : F}
    (hx : x ≠ 0) : IsSquare (-x) ↔ ¬ IsSquare x := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hq
  have hnsq1 : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four_eq_three hq
  refine ⟨fun hsq hsqx ↦ hnsq1 ?_, fun hnsqx ↦ ?_⟩
  · have hmul : IsSquare ((-x) * x⁻¹) := hsq.mul hsqx.inv; rwa [neg_mul, mul_inv_cancel₀ hx] at hmul
  · have hmul := isSquare_mul_of_not_isSquare hF hnsq1 hnsqx; rwa [neg_one_mul] at hmul

variable (F) in
/-- Subgroup of `Fˣ` consisting of units whose underlying element in `F` is a square. -/
def quadraticResiduesSubgroup : Subgroup Fˣ where
  carrier := {u : Fˣ | IsSquare (u : F)}
  mul_mem' ha hb := by rw [Set.mem_ofPred_eq, Units.val_mul]; exact ha.mul hb
  one_mem' := by rw [Set.mem_ofPred_eq, Units.val_one]; exact IsSquare.one
  inv_mem' ha := by rw [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val]; exact ha.inv

variable (F) in
/-- Carrier equality unfolding `FiniteField.quadraticResiduesSubgroup`. -/
lemma quadraticResiduesSubgroup_def :
    (quadraticResiduesSubgroup F : Set Fˣ) = {u : Fˣ | IsSquare (u : F)} := rfl

/-- A unit `u : Fˣ` belongs to `FiniteField.quadraticResiduesSubgroup F` iff `(u : F)` is a
square. -/
@[simp, grind =] lemma mem_quadraticResiduesSubgroup_iff {u : Fˣ} :
    u ∈ quadraticResiduesSubgroup F ↔ IsSquare (u : F) := Iff.rfl

variable [Fintype F] [DecidableEq F]
variable (F) in
/-- The finite set `QR(F) = {x ∈ F | x ≠ 0 ∧ IsSquare x}` of quadratic residues in `F`. -/
def quadraticResidues : Finset F := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x

variable (F) in
/-- The finite set `NR(F) = {x ∈ F | x ≠ 0 ∧ ¬ IsSquare x}` of quadratic non-residues in `F`. -/
def quadraticNonResidues : Finset F := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ ¬ IsSquare x

variable (F) in
/-- Definitional unfolding of `FiniteField.quadraticResidues`. -/
lemma quadraticResidues_def :
    quadraticResidues F = Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x := rfl

variable (F) in
/-- Definitional unfolding of `FiniteField.quadraticNonResidues`. -/
lemma quadraticNonResidues_def :
    quadraticNonResidues F = Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ ¬ IsSquare x := rfl

/-- An element `x : F` belongs to `FiniteField.quadraticResidues F` iff `x ≠ 0` and `x` is a
square. -/
@[simp, grind =] lemma mem_quadraticResidues_iff {x : F} :
    x ∈ quadraticResidues F ↔ x ≠ 0 ∧ IsSquare x := by simp [quadraticResidues]

/-- An element `x : F` belongs to `FiniteField.quadraticNonResidues F` iff `x ≠ 0` and `x` is not
a square. -/
@[simp, grind =] lemma mem_quadraticNonResidues_iff {x : F} :
    x ∈ quadraticNonResidues F ↔ x ≠ 0 ∧ ¬ IsSquare x := by simp [quadraticNonResidues]

/-- Zero does not belong to `quadraticResidues F`. -/
lemma zero_notMem_quadraticResidues : (0 : F) ∉ quadraticResidues F := by simp

/-- Zero does not belong to `quadraticNonResidues F`. -/
lemma zero_notMem_quadraticNonResidues : (0 : F) ∉ quadraticNonResidues F := by simp

/-- `quadraticResidues F` and `quadraticNonResidues F` are disjoint. -/
lemma disjoint_quadraticResidues_quadraticNonResidues :
    Disjoint (quadraticResidues F) (quadraticNonResidues F) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (mem_quadraticNonResidues_iff.mp hx2).2 (mem_quadraticResidues_iff.mp hx1).2

/-- `quadraticResidues F ∪ quadraticNonResidues F = Finset.univ.erase 0`. -/
lemma union_quadraticResidues_quadraticNonResidues :
    quadraticResidues F ∪ quadraticNonResidues F = (Finset.univ : Finset F).erase 0 := by
  ext x; simp only [Finset.mem_union, mem_quadraticResidues_iff, mem_quadraticNonResidues_iff,
    Finset.mem_erase, Finset.mem_univ, and_true]; by_cases hsq : IsSquare x <;> simp [hsq]

/-- One belongs to `quadraticResidues F`. -/
lemma one_mem_quadraticResidues : (1 : F) ∈ quadraticResidues F := by simp

/-- `quadraticResidues F` is closed under multiplication. -/
lemma mul_mem_quadraticResidues {x y : F} (hx : x ∈ quadraticResidues F)
    (hy : y ∈ quadraticResidues F) : x * y ∈ quadraticResidues F := by
  rw [mem_quadraticResidues_iff] at hx hy ⊢; exact ⟨mul_ne_zero hx.1 hy.1, hx.2.mul hy.2⟩

/-- `quadraticResidues F` is closed under multiplicative inversion. -/
lemma inv_mem_quadraticResidues {x : F} (hx : x ∈ quadraticResidues F) :
    x⁻¹ ∈ quadraticResidues F := by
  rw [mem_quadraticResidues_iff] at hx ⊢; exact ⟨inv_ne_zero hx.1, hx.2.inv⟩

/-- `u ∈ quadraticResiduesSubgroup F ↔ (u : F) ∈ quadraticResidues F`. -/
theorem mem_quadraticResiduesSubgroup_iff_mem_quadraticResidues {u : Fˣ} :
    u ∈ quadraticResiduesSubgroup F ↔ (u : F) ∈ quadraticResidues F := by simp [u.ne_zero]

/-- `x ∈ quadraticResidues F ↔ quadraticChar F x = 1`. -/
theorem mem_quadraticResidues_iff_quadraticChar_eq_one {x : F} :
    x ∈ quadraticResidues F ↔ quadraticChar F x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [mem_quadraticResidues_iff, and_iff_right hx, quadraticChar_one_iff_isSquare hx]

/-- `x ∈ quadraticNonResidues F ↔ quadraticChar F x = -1`. -/
theorem mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one {x : F} :
    x ∈ quadraticNonResidues F ↔ quadraticChar F x = -1 := by
  rw [mem_quadraticNonResidues_iff, quadraticChar_neg_one_iff_not_isSquare]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rintro rfl; exact h IsSquare.zero, h⟩⟩

/-- When `ringChar F ≠ 2`, `#(quadraticResidues F) = #(quadraticNonResidues F)`. -/
lemma card_quadraticResidues_eq_card_quadraticNonResidues (hF : ringChar F ≠ 2) :
    #(quadraticResidues F) = #(quadraticNonResidues F) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  refine Finset.card_bij (fun x _ ↦ a * x) ?_ ?_ ?_
  · intro x hx; rw [mem_quadraticResidues_iff] at hx; rw [mem_quadraticNonResidues_iff]
    refine ⟨mul_ne_zero ha0 hx.1, fun hsq ↦ ha ?_⟩
    have hmul : IsSquare ((a * x) * x⁻¹) := hsq.mul hx.2.inv
    rwa [mul_inv_cancel_right₀ hx.1] at hmul
  · intro _ _ _ _ heq; exact mul_left_cancel₀ ha0 heq
  · intro y hy; rw [mem_quadraticNonResidues_iff] at hy
    refine ⟨a⁻¹ * y, mem_quadraticResidues_iff.mpr ⟨mul_ne_zero (inv_ne_zero ha0) hy.1,
      isSquare_mul_of_not_isSquare hF (fun hsq ↦ ha (by simpa using hsq.inv)) hy.2⟩,
      mul_inv_cancel_left₀ ha0 y⟩

/-- When `ringChar F ≠ 2`, `#(quadraticResidues F) = (Fintype.card F - 1) / 2`. -/
theorem card_quadraticResidues (hF : ringChar F ≠ 2) :
    #(quadraticResidues F) = (Fintype.card F - 1) / 2 := by
  have hunion := congr_arg Finset.card (union_quadraticResidues_quadraticNonResidues (F := F))
  rw [Finset.card_union_of_disjoint disjoint_quadraticResidues_quadraticNonResidues,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    ← card_quadraticResidues_eq_card_quadraticNonResidues hF] at hunion; omega

/-- When `ringChar F ≠ 2`, `#(quadraticNonResidues F) = (Fintype.card F - 1) / 2`. -/
theorem card_quadraticNonResidues (hF : ringChar F ≠ 2) :
    #(quadraticNonResidues F) = (Fintype.card F - 1) / 2 := by
  rw [← card_quadraticResidues_eq_card_quadraticNonResidues hF, card_quadraticResidues hF]

/-- When `Fintype.card F % 4 = 3`, `#(quadraticResidues F) = (Fintype.card F - 1) / 2`. -/
theorem card_quadraticResidues_of_card_mod_four_eq_three (hq : Fintype.card F % 4 = 3) :
    #(quadraticResidues F) = (Fintype.card F - 1) / 2 :=
  card_quadraticResidues (ringChar_ne_two_of_card_mod_four_eq_three hq)

/-- When `Fintype.card F % 4 = 3`, `-1 ∉ quadraticResidues F`. -/
theorem notMem_quadraticResidues_neg_one_of_card_mod_four_eq_three (hq : Fintype.card F % 4 = 3) :
    (-1 : F) ∉ quadraticResidues F :=
  fun h ↦ not_isSquare_neg_one_of_card_mod_four_eq_three hq (mem_quadraticResidues_iff.mp h).2

/-- When `Fintype.card F % 4 = 3`, `-x ∈ quadraticNonResidues F ↔ x ∈ quadraticResidues F`. -/
theorem mem_quadraticNonResidues_neg_iff_mem_quadraticResidues (hq : Fintype.card F % 4 = 3)
    (x : F) : -x ∈ quadraticNonResidues F ↔ x ∈ quadraticResidues F := by
  rw [mem_quadraticNonResidues_iff, mem_quadraticResidues_iff, neg_ne_zero]
  exact and_congr_right fun hx ↦ by rw [isSquare_neg_iff_not_isSquare hq hx, not_not]

/-- When `Fintype.card F % 4 = 3`, `-x ∈ quadraticResidues F ↔ x ∈ quadraticNonResidues F`. -/
theorem mem_quadraticResidues_neg_iff_mem_quadraticNonResidues (hq : Fintype.card F % 4 = 3)
    (x : F) : -x ∈ quadraticResidues F ↔ x ∈ quadraticNonResidues F := by
  rw [← mem_quadraticNonResidues_neg_iff_mem_quadraticResidues hq (-x), neg_neg]

/-- When `Fintype.card F % 4 = 3`, `(quadraticResidues F).image (- ·) = quadraticNonResidues F`. -/
theorem image_neg_quadraticResidues_eq_quadraticNonResidues (hq : Fintype.card F % 4 = 3) :
    (quadraticResidues F).image (- ·) = quadraticNonResidues F := by
  ext x; rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (mem_quadraticNonResidues_neg_iff_mem_quadraticResidues hq y).mpr hy,
    fun hx ↦ ⟨-x, (mem_quadraticResidues_neg_iff_mem_quadraticNonResidues hq x).mpr hx, neg_neg x⟩⟩

private lemma card_filter_sub_eq_one_quadraticResidues (hq : Fintype.card F % 4 = 3) {d : F}
    (hd : d ≠ 0) :
    #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = d) =
      #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = 1) := by
  by_cases hdq : IsSquare d
  · have hdQR : d ∈ quadraticResidues F := mem_quadraticResidues_iff.mpr ⟨hd, hdq⟩
    have hdinvQR : d⁻¹ ∈ quadraticResidues F := inv_mem_quadraticResidues hdQR
    refine Finset.card_bij (fun p _ ↦ (p.1 * d⁻¹, p.2 * d⁻¹)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨mul_mem_quadraticResidues hp.1.1 hdinvQR,
        mul_mem_quadraticResidues hp.1.2 hdinvQR⟩, ?_⟩
      dsimp at hp ⊢; rw [← sub_mul, hp.2, mul_inv_cancel₀ hd]
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq; injection heq with hx hy
      exact Prod.ext (mul_right_cancel₀ (inv_ne_zero hd) hx) (mul_right_cancel₀ (inv_ne_zero hd) hy)
    · rintro ⟨u, v⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(u * d, v * d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mul_mem_quadraticResidues hp.1.1 hdQR, mul_mem_quadraticResidues hp.1.2 hdQR⟩,
        by dsimp at hp ⊢; rw [← sub_mul, hp.2, one_mul]⟩,
        by ext <;> exact mul_inv_cancel_right₀ hd _⟩
  · have hnd0 : -d ≠ 0 := neg_ne_zero.mpr hd
    have hndQR : -d ∈ quadraticResidues F :=
      mem_quadraticResidues_iff.mpr ⟨hnd0, (isSquare_neg_iff_not_isSquare hq hd).mpr hdq⟩
    have hndinvQR : (-d)⁻¹ ∈ quadraticResidues F := inv_mem_quadraticResidues hndQR
    refine Finset.card_bij (fun p _ ↦ (p.2 * (-d)⁻¹, p.1 * (-d)⁻¹)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨mul_mem_quadraticResidues hp.1.2 hndinvQR,
        mul_mem_quadraticResidues hp.1.1 hndinvQR⟩, ?_⟩
      dsimp at hp ⊢; rw [← sub_mul, ← neg_sub, hp.2, mul_inv_cancel₀ hnd0]
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq; injection heq with hy hx
      exact Prod.ext (mul_right_cancel₀ (inv_ne_zero hnd0) hx)
        (mul_right_cancel₀ (inv_ne_zero hnd0) hy)
    · rintro ⟨u, v⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(v * (-d), u * (-d)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mul_mem_quadraticResidues hp.1.2 hndQR, mul_mem_quadraticResidues hp.1.1 hndQR⟩, ?_⟩,
        by ext <;> exact mul_inv_cancel_right₀ hnd0 _⟩
      dsimp at hp ⊢; calc v * -d - u * -d = -(u - v) * -d := by ring
        _ = -1 * -d := by rw [hp.2]
        _ = d := by ring

/-- When `Fintype.card F % 4 = 3`, every nonzero `d : F` has `(Fintype.card F - 3) / 4`
difference representations in `quadraticResidues F`. -/
theorem card_filter_sub_eq_quadraticResidues (hq : Fintype.card F % 4 = 3) {d : F} (hd : d ≠ 0) :
    #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = d) =
      (Fintype.card F - 3) / 4 := by
  have hD : (quadraticResidues F).IsDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = 1) :=
    ⟨rfl, card_quadraticResidues_of_card_mod_four_eq_three hq,
      fun _ hc ↦ card_filter_sub_eq_one_quadraticResidues hq hc⟩
  have hmul := hD.mul_sub_one_eq; rw [card_filter_sub_eq_one_quadraticResidues hq hd]
  have harith : (Fintype.card F - 1) / 2 * ((Fintype.card F - 1) / 2 - 1) =
      (Fintype.card F - 3) / 4 * (Fintype.card F - 1) := by
    set m := (Fintype.card F - 3) / 4
    rw [show (Fintype.card F - 1) / 2 - 1 = 2 * m by omega,
      show (Fintype.card F - 1) / 2 = 2 * m + 1 by omega,
      show Fintype.card F - 1 = 4 * m + 2 by omega]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) (hmul.symm.trans harith)

/-- **Paley difference set theorem**: when `Fintype.card F % 4 = 3`, `quadraticResidues F` is a
`(Fintype.card F, (Fintype.card F - 1) / 2, (Fintype.card F - 3) / 4)`-difference set in `F`. -/
theorem isDifferenceSet_quadraticResidues (hq : Fintype.card F % 4 = 3) :
    (quadraticResidues F).IsDifferenceSet
      (Fintype.card F) ((Fintype.card F - 1) / 2) ((Fintype.card F - 3) / 4) :=
  ⟨rfl, card_quadraticResidues_of_card_mod_four_eq_three hq,
    fun _ hd ↦ card_filter_sub_eq_quadraticResidues hq hd⟩

/-- For `Fintype.card F % 4 = 3` and `3 < Fintype.card F`, every `2`-subset `T ⊆ F` lies in
`(Fintype.card F - 3) / 4` blocks of `(quadraticResidues F).differenceSetDevelopment`. -/
theorem card_filter_subset_differenceSetDevelopment_quadraticResidues
    (hq : Fintype.card F % 4 = 3) (hq3 : 3 < Fintype.card F) {T : Finset F} (hT : #T = 2) :
    #((quadraticResidues F).differenceSetDevelopment.filter fun β ↦ T ⊆ β) =
      (Fintype.card F - 3) / 4 :=
  (isDifferenceSet_quadraticResidues hq).card_filter_subset_differenceSetDevelopment
    (by omega) (by omega) hT

/-- For `Fintype.card F % 4 = 3` and `3 < Fintype.card F`, `(quadraticResidues F)` develops into a
`(Fintype.card F, (Fintype.card F - 1) / 2, (Fintype.card F - 3) / 4)`-BIBD on `F`. -/
theorem isBIBD_differenceSetDevelopment_quadraticResidues (hq : Fintype.card F % 4 = 3)
    (hq3 : 3 < Fintype.card F) :
    ((quadraticResidues F).differenceSetDevelopment).IsBIBD
      (Fintype.card F) ((Fintype.card F - 1) / 2) ((Fintype.card F - 3) / 4) :=
  (isDifferenceSet_quadraticResidues hq).isBIBD_differenceSetDevelopment (by omega) (by omega)

/-- **Paley symmetric BIBD theorem**: for `Fintype.card F % 4 = 3` and `3 < Fintype.card F`,
`((quadraticResidues F).differenceSetDevelopment)` is a symmetric
`(Fintype.card F, (Fintype.card F - 1) / 2, (Fintype.card F - 3) / 4)`-BIBD on `F`. -/
theorem isSymmetricBIBD_differenceSetDevelopment_quadraticResidues (hq : Fintype.card F % 4 = 3)
    (hq3 : 3 < Fintype.card F) :
    ((quadraticResidues F).differenceSetDevelopment).IsSymmetricBIBD
      (Fintype.card F) ((Fintype.card F - 1) / 2) ((Fintype.card F - 3) / 4) :=
  (isDifferenceSet_quadraticResidues hq).isSymmetricBIBD_differenceSetDevelopment (by omega)
    (by omega)

/-- For `Fintype.card F % 4 = 3` and `3 < Fintype.card F`, `(quadraticResidues F)` develops into a
`((Fintype.card F - 1) / 2, (Fintype.card F - 3) / 4)`-block design on `F`. -/
theorem isBlockDesign_differenceSetDevelopment_quadraticResidues (hq : Fintype.card F % 4 = 3)
    (hq3 : 3 < Fintype.card F) :
    Configuration.IsBlockDesign F (quadraticResidues F).differenceSetDevelopment
      ((Fintype.card F - 1) / 2) ((Fintype.card F - 3) / 4) :=
  (isDifferenceSet_quadraticResidues hq).isBlockDesign_differenceSetDevelopment (by omega)
    (by omega)

/-- For `Fintype.card F % 4 = 3` and `3 < Fintype.card F`, `(quadraticResidues F)` develops into a
`((Fintype.card F - 1) / 2)`-symmetric configuration on `F`. -/
theorem isSymmetricConfig_differenceSetDevelopment_quadraticResidues (hq : Fintype.card F % 4 = 3)
    (hq3 : 3 < Fintype.card F) :
    Configuration.IsSymmetricConfig F (quadraticResidues F).differenceSetDevelopment
      ((Fintype.card F - 1) / 2) :=
  (isDifferenceSet_quadraticResidues hq).isSymmetricConfig_differenceSetDevelopment (by omega)
    (by omega)

/-- Local primality witness `Fact (Nat.Prime 7)` used to form the `Field (ZMod 7)` instance in
`FiniteField.quadraticResidues_zmod_seven_eq_paleySevenDiffSet`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- In `ZMod 7`, `quadraticResidues (ZMod 7)` equals `Finset.paleySevenDiffSet = {1, 2, 4}`. -/
theorem quadraticResidues_zmod_seven_eq_paleySevenDiffSet :
    quadraticResidues (ZMod 7) = Finset.paleySevenDiffSet := by decide
end QuadraticResidues

section LegendreSymbolQuadraticResidues
variable {p : ℕ} [Fact p.Prime]
/-- For prime `p`, `(a : ZMod p) ∈ quadraticResidues (ZMod p) ↔ legendreSym p a = 1`. -/
theorem mem_quadraticResidues_zmod_iff_legendreSym_eq_one {a : ℤ} :
    (a : ZMod p) ∈ quadraticResidues (ZMod p) ↔ legendreSym p a = 1 := by
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, legendreSym, ha, quadraticChar_zero]; simp
  · rw [mem_quadraticResidues_iff, and_iff_right ha, (legendreSym.eq_one_iff p ha).symm]

/-- For prime `p`, `(a : ZMod p) ∈ quadraticNonResidues (ZMod p) ↔ legendreSym p a = -1`. -/
theorem mem_quadraticNonResidues_zmod_iff_legendreSym_eq_neg_one {a : ℤ} :
    (a : ZMod p) ∈ quadraticNonResidues (ZMod p) ↔ legendreSym p a = -1 := by
  rw [mem_quadraticNonResidues_iff, legendreSym.eq_neg_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by intro h0; rw [h0] at h; exact h IsSquare.zero, h⟩⟩

/-- For an odd prime `p`, `#(quadraticResidues (ZMod p)) = (p - 1) / 2`. -/
theorem card_quadraticResidues_zmod (hp : p ≠ 2) :
    #(quadraticResidues (ZMod p)) = (p - 1) / 2 := by
  rw [card_quadraticResidues (by rw [ZMod.ringChar_zmod_n]; exact hp), ZMod.card p]

/-- For an odd prime `p`, `#(quadraticNonResidues (ZMod p)) = (p - 1) / 2`. -/
theorem card_quadraticNonResidues_zmod (hp : p ≠ 2) :
    #(quadraticNonResidues (ZMod p)) = (p - 1) / 2 := by
  rw [card_quadraticNonResidues (by rw [ZMod.ringChar_zmod_n]; exact hp), ZMod.card p]
end LegendreSymbolQuadraticResidues

end FiniteField

namespace Finset
section MultiplierSubgroup
variable {G : Type*} [AddGroup G] [DecidableEq G]
/-- Applying `φ : G ≃+ G` to a right translate `D + g` yields `φ(D) + φ(g)`. -/
lemma image_addEquiv_image_add_right (φ : G ≃+ G) (D : Finset G) (g : G) :
    (D.image (· + g)).image φ = (D.image φ).image (· + φ g) := by
  ext y; simp only [mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨φ x, ⟨x, hx, rfl⟩, (map_add φ x g).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x + g, ⟨x, hx, rfl⟩, map_add φ x g⟩

/-- The identity automorphism is a multiplier of every subset `D ⊆ G`. -/
theorem isDifferenceSetMultiplier_refl (D : Finset G) :
    IsDifferenceSetMultiplier (AddEquiv.refl G) D := ⟨0, by ext x; simp⟩

/-- Composition of two difference set multipliers of `D` is a multiplier of `D`. -/
theorem IsDifferenceSetMultiplier.trans {φ ψ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) (hψ : IsDifferenceSetMultiplier ψ D) :
    IsDifferenceSetMultiplier (φ.trans ψ) D := by
  rcases hφ with ⟨g₁, hg₁⟩; rcases hψ with ⟨g₂, hg₂⟩; refine ⟨g₂ + ψ g₁, ?_⟩
  have hcomp : D.image (φ.trans ψ) = (D.image φ).image ψ := by ext x; simp
  rw [hcomp, hg₁, image_addEquiv_image_add_right, hg₂]; ext x; simp [add_assoc]

/-- Inverse of a difference set multiplier of `D` is a multiplier of `D`. -/
theorem IsDifferenceSetMultiplier.symm {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) : IsDifferenceSetMultiplier φ.symm D := by
  rcases hφ with ⟨g, hg⟩; refine ⟨-(φ.symm g), ?_⟩
  have hinj : (D.image φ.symm).image φ = (D.image (· + -(φ.symm g))).image φ := by
    have hlhs : (D.image φ.symm).image φ = D := by ext x; simp
    rw [hlhs, image_addEquiv_image_add_right, map_neg, φ.apply_symm_apply, hg]; ext x
    simp only [mem_image]; refine ⟨fun hx ↦ ⟨x + g, ⟨x, hx, rfl⟩, add_neg_cancel_right x g⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [add_neg_cancel_right]
  have h1 : ((D.image φ.symm).image φ).image φ.symm = D.image φ.symm := by ext x; simp
  have h2 : ((D.image (· + -(φ.symm g))).image φ).image φ.symm =
      D.image (· + -(φ.symm g)) := by ext x; simp
  rw [← h1, hinj, h2]

/-- Additive subgroup of `G ≃+ G` (`AddAut G`) of difference set multipliers of `D`. -/
def differenceSetMultiplierAddSubgroup (D : Finset G) : AddSubgroup (G ≃+ G) where
  carrier := {φ : G ≃+ G | IsDifferenceSetMultiplier φ D}
  add_mem' hφ hψ := by rw [Set.mem_ofPred_eq, AddAut.add_def]; exact hψ.trans hφ
  zero_mem' := by rw [Set.mem_ofPred_eq, AddAut.zero_def]; exact isDifferenceSetMultiplier_refl D
  neg_mem' hφ := by rw [Set.mem_ofPred_eq, AddAut.neg_def]; exact hφ.symm

/-- Carrier equality unfolding `Finset.differenceSetMultiplierAddSubgroup`. -/
lemma differenceSetMultiplierAddSubgroup_def (D : Finset G) :
    (differenceSetMultiplierAddSubgroup D : Set (G ≃+ G)) =
      {φ : G ≃+ G | IsDifferenceSetMultiplier φ D} := rfl

/-- An automorphism `φ` belongs to `Finset.differenceSetMultiplierAddSubgroup D` iff it is a
difference set multiplier of `D`. -/
@[simp, grind =] lemma mem_differenceSetMultiplierAddSubgroup_iff {φ : G ≃+ G} {D : Finset G} :
    φ ∈ differenceSetMultiplierAddSubgroup D ↔ IsDifferenceSetMultiplier φ D := Iff.rfl

/-- Multiplicative subgroup of `Multiplicative (G ≃+ G)` of difference set multipliers of `D`. -/
def differenceSetMultiplierSubgroup (D : Finset G) : Subgroup (Multiplicative (G ≃+ G)) :=
  (differenceSetMultiplierAddSubgroup D).toSubgroup

/-- Carrier equality unfolding `Finset.differenceSetMultiplierSubgroup`. -/
lemma differenceSetMultiplierSubgroup_def (D : Finset G) :
    (differenceSetMultiplierSubgroup D : Set (Multiplicative (G ≃+ G))) =
      {φ : Multiplicative (G ≃+ G) | IsDifferenceSetMultiplier (Multiplicative.toAdd φ) D} := rfl

/-- An element `φ` belongs to `Finset.differenceSetMultiplierSubgroup D` iff
`Multiplicative.toAdd φ` is a difference set multiplier of `D`. -/
@[simp, grind =] lemma mem_differenceSetMultiplierSubgroup_iff {φ : Multiplicative (G ≃+ G)}
    {D : Finset G} : φ ∈ differenceSetMultiplierSubgroup D ↔
      IsDifferenceSetMultiplier (Multiplicative.toAdd φ) D := Iff.rfl

/-- Compatibility of `differenceSetMultiplierAddSubgroup` and `differenceSetMultiplierSubgroup`. -/
theorem toSubgroup_differenceSetMultiplierAddSubgroup (D : Finset G) :
    AddSubgroup.toSubgroup (differenceSetMultiplierAddSubgroup D) =
      differenceSetMultiplierSubgroup D := rfl
variable [Fintype G]
/-- Every multiplier of `D` maps blocks of `D.differenceSetDevelopment` into itself. -/
theorem IsDifferenceSetMultiplier.image_mem_differenceSetDevelopment {φ : G ≃+ G} {D β : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) (hβ : β ∈ D.differenceSetDevelopment) :
    β.image φ ∈ D.differenceSetDevelopment := by
  rcases hφ with ⟨h, hh⟩; rcases mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩
  rw [mem_differenceSetDevelopment_iff, image_addEquiv_image_add_right, hh]
  exact ⟨h + φ g, by ext x; simp [add_assoc]⟩

/-- Every multiplier of `D` permutes `D.differenceSetDevelopment`. -/
theorem IsDifferenceSetMultiplier.image_differenceSetDevelopment_eq {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) :
    D.differenceSetDevelopment.image (fun β ↦ β.image φ) = D.differenceSetDevelopment := by
  ext β; simp only [mem_image]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ h ▸ hφ.image_mem_differenceSetDevelopment hγ,
    fun hβ ↦ ⟨β.image φ.symm, hφ.symm.image_mem_differenceSetDevelopment hβ, by ext x; simp⟩⟩

/-- Permutation of `D.differenceSetDevelopment` induced by a multiplier `φ` of `D`. -/
def IsDifferenceSetMultiplier.developmentEquiv {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) :
    D.differenceSetDevelopment ≃ D.differenceSetDevelopment :=
  ⟨fun β ↦ ⟨β.val.image φ, hφ.image_mem_differenceSetDevelopment β.property⟩,
    fun β ↦ ⟨β.val.image φ.symm, hφ.symm.image_mem_differenceSetDevelopment β.property⟩,
    fun _ ↦ Subtype.ext (by ext x; simp), fun _ ↦ Subtype.ext (by ext x; simp)⟩

/-- Forward block action of `Finset.IsDifferenceSetMultiplier.developmentEquiv`. -/
@[simp, grind =] lemma IsDifferenceSetMultiplier.coe_developmentEquiv {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) (β : D.differenceSetDevelopment) :
    (hφ.developmentEquiv β : Finset G) = β.val.image φ := rfl

/-- Inverse block action of `Finset.IsDifferenceSetMultiplier.developmentEquiv`. -/
@[simp, grind =] lemma IsDifferenceSetMultiplier.coe_developmentEquiv_symm {φ : G ≃+ G}
    {D : Finset G} (hφ : IsDifferenceSetMultiplier φ D) (β : D.differenceSetDevelopment) :
    (hφ.developmentEquiv.symm β : Finset G) = β.val.image φ.symm := rfl

/-- Every difference set multiplier `φ` induces a `Configuration.Collineation` of `dev(D)`. -/
def IsDifferenceSetMultiplier.toCollineation {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) :
    Configuration.Collineation G D.differenceSetDevelopment where
  pointEquiv := φ.toEquiv
  lineEquiv := hφ.developmentEquiv
  mem_iff' {p l} := by change φ p ∈ l.val.image φ ↔ p ∈ l.val; simp

/-- Definitional unfolding of `Finset.IsDifferenceSetMultiplier.toCollineation`. -/
lemma IsDifferenceSetMultiplier.toCollineation_def {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) :
    hφ.toCollineation = ⟨⟨φ.toEquiv, hφ.developmentEquiv, hφ.toCollineation.mem_iff'⟩⟩ := rfl

/-- The point permutation of `Finset.IsDifferenceSetMultiplier.toCollineation` is `φ.toEquiv`. -/
@[simp, grind =] lemma IsDifferenceSetMultiplier.toCollineation_pointEquiv {φ : G ≃+ G}
    {D : Finset G} (hφ : IsDifferenceSetMultiplier φ D) :
    hφ.toCollineation.pointEquiv = φ.toEquiv := rfl

/-- The line permutation of `Finset.IsDifferenceSetMultiplier.toCollineation` is
`hφ.developmentEquiv`. -/
@[simp, grind =] lemma IsDifferenceSetMultiplier.toCollineation_lineEquiv {φ : G ≃+ G}
    {D : Finset G} (hφ : IsDifferenceSetMultiplier φ D) :
    hφ.toCollineation.lineEquiv = hφ.developmentEquiv := rfl
end MultiplierSubgroup

section FixedTranslateTheorem
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
/-- Sum of the elements of a translate `D + g` equals `(∑ x ∈ D, x) + #D • g`. -/
lemma sum_image_add_right (D : Finset G) (g : G) :
    ∑ y ∈ D.image (· + g), y = (∑ x ∈ D, x) + #D • g := by
  rw [sum_image (fun _ _ _ _ h ↦ add_right_cancel h), sum_add_distrib, sum_const]
variable [Fintype G]
/-- If `(#D).Coprime (Fintype.card G)`, a unique `g : G` satisfies `∑ y ∈ D + g, y = 0`. -/
theorem existsUnique_translate_sum_eq_zero {D : Finset G} (hk : Nat.Coprime #D (Fintype.card G)) :
    ∃! g : G, ∑ y ∈ D.image (· + g), y = 0 := by
  let g₀ : G := -((AddEquiv.nsmulAddEquiv hk).symm (∑ x ∈ D, x))
  have hg₀ : ∑ x ∈ D.image (· + g₀), x = 0 := by
    rw [sum_image_add_right, ← AddEquiv.nsmulAddEquiv_apply hk, map_neg,
      (AddEquiv.nsmulAddEquiv hk).apply_symm_apply, add_neg_cancel]
  refine ⟨g₀, hg₀, fun g (hg : ∑ x ∈ D.image (· + g), x = 0) ↦ ?_⟩
  rw [sum_image_add_right] at hg
  have hg' : AddEquiv.nsmulAddEquiv hk g = -(∑ x ∈ D, x) := eq_neg_of_add_eq_zero_right hg
  rw [← (AddEquiv.nsmulAddEquiv hk).symm_apply_apply g, hg', map_neg]

/-- If `(#D).Coprime (Fintype.card G)` and `∑ x ∈ D, x = 0`, every multiplier `φ` fixes `D`. -/
theorem IsDifferenceSetMultiplier.image_eq_self_of_sum_eq_zero {φ : G ≃+ G} {D : Finset G}
    (hφ : IsDifferenceSetMultiplier φ D) (hk : Nat.Coprime #D (Fintype.card G))
    (hsum : ∑ x ∈ D, x = 0) : D.image φ = D := by
  rcases hφ with ⟨g, hg⟩
  have hsum_img : ∑ x ∈ D.image φ, x = 0 := by
    rw [sum_image (fun _ _ _ _ h ↦ φ.injective h), ← map_sum φ, hsum, map_zero]
  rw [hg, sum_image_add_right, hsum, zero_add] at hsum_img
  have hg0 : g = 0 := (AddEquiv.nsmulAddEquiv hk).injective (by simpa using hsum_img)
  rw [hg, hg0]; ext x; simp

/-- **Hall's coprime fixed-translate theorem**: if `(#D).Coprime (Fintype.card G)` and `D + g` sums
to `0`, every difference set multiplier `φ` of `D` fixes `D + g` setwise. -/
theorem IsDifferenceSetMultiplier.image_translate_eq_of_sum_eq_zero {φ : G ≃+ G} {D : Finset G}
    {g : G} (hφ : IsDifferenceSetMultiplier φ D) (hk : Nat.Coprime #D (Fintype.card G))
    (hsum : ∑ y ∈ D.image (· + g), y = 0) : (D.image (· + g)).image φ = D.image (· + g) := by
  have hφ' : IsDifferenceSetMultiplier φ (D.image (· + g)) := by
    rcases hφ with ⟨h, hh⟩; refine ⟨φ g + h - g, ?_⟩
    rw [image_addEquiv_image_add_right, hh]; ext x; simp only [mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y + g, ⟨y, hy, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y + h, ⟨y, hy, rfl⟩, by abel⟩
  have hk' : Nat.Coprime #(D.image (· + g)) (Fintype.card G) := by
    rwa [card_image_of_injective D (add_left_injective g)]
  exact hφ'.image_eq_self_of_sum_eq_zero hk' hsum

/-- If `(#D).Coprime (Fintype.card G)`, the unique zero-sum translate `D + g` is fixed setwise by
every difference set multiplier of `D`. -/
theorem existsUnique_translate_fixed_by_all_multipliers {D : Finset G}
    (hk : Nat.Coprime #D (Fintype.card G)) :
    ∃! g : G, (∑ y ∈ D.image (· + g), y = 0) ∧
      ∀ φ : G ≃+ G, IsDifferenceSetMultiplier φ D →
        (D.image (· + g)).image φ = D.image (· + g) := by
  obtain ⟨g₀, hg₀, huniq⟩ := existsUnique_translate_sum_eq_zero hk
  exact ⟨g₀, ⟨hg₀, fun _ hφ ↦ hφ.image_translate_eq_of_sum_eq_zero hk hg₀⟩,
    fun g ⟨hg, _⟩ ↦ huniq g hg⟩

/-- In `ZMod 7`, `t = 2` is a numerical multiplier of `{1, 2, 4}`. -/
theorem isNumericalMultiplier_two_paleySevenDiffSet :
    IsNumericalMultiplier 2 paleySevenDiffSet := ⟨by decide, 0, by decide⟩

/-- In `ZMod 7`, `t = 3` is not a numerical multiplier of `{1, 2, 4}`. -/
theorem not_isNumericalMultiplier_three_paleySevenDiffSet :
    ¬ IsNumericalMultiplier 3 paleySevenDiffSet := by
  rw [isNumericalMultiplier_iff, ZMod.card 7, not_and]; intro _; decide
end FixedTranslateTheorem
end Finset

namespace FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
/-- Left multiplication by any `a ∈ quadraticResidues F` fixes `quadraticResidues F` setwise. -/
theorem image_mul_left_quadraticResidues {a : F} (ha : a ∈ quadraticResidues F) :
    (quadraticResidues F).image (a * ·) = quadraticResidues F := by
  have ha0 : a ≠ 0 := (mem_quadraticResidues_iff.mp ha).1
  ext x; simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ mul_mem_quadraticResidues ha hy, fun hx ↦
    ⟨a⁻¹ * x, mul_mem_quadraticResidues (inv_mem_quadraticResidues ha) hx,
      mul_inv_cancel_left₀ ha0 x⟩⟩

/-- For `a ∈ quadraticResidues F`, left multiplication by `a` via `DistribMulAction.toAddEquiv₀` is
a difference set multiplier of `quadraticResidues F`. -/
theorem isDifferenceSetMultiplier_toAddEquiv₀_quadraticResidues {a : F}
    (ha : a ∈ quadraticResidues F) :
    Finset.IsDifferenceSetMultiplier
      (DistribMulAction.toAddEquiv₀ F a (mem_quadraticResidues_iff.mp ha).1)
      (quadraticResidues F) := by
  refine ⟨0, ?_⟩
  change (quadraticResidues F).image (a * ·) = (quadraticResidues F).image (· + 0)
  rw [image_mul_left_quadraticResidues ha]; ext x; simp
end FiniteField
