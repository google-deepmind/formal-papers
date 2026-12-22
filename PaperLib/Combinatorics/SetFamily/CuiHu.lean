module

public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Tactic.Linarith

/-!
# Strictly Abundant Elements and the Cui-Hu Conjecture

This module defines the set of strictly abundant elements (`PaperLib.Finset.strictAbundantElements`)
of a finite set family — elements appearing in strictly more than half of the family's sets — and
formalizes the Cui-Hu Conjecture (Cui and Hu, *Adv. Math. (China)* 50(6):829–851, 2021) at the
level of an individual family (`PaperLib.Finset.CuiHuConjectureFor`), at fixed ground-set size `n`
(`PaperLib.Finset.CuiHuConjectureAt`), and globally (`PaperLib.Finset.CuiHuConjecture`). We prove
ground-set equivalences across arbitrary types, the conditional implication that the Cui-Hu
Conjecture implies Frankl's Union-Closed Sets Conjecture
(`PaperLib.Finset.CuiHuConjecture.franklUnionClosedConjecture`), and unconditional base cases and
hypothesis-sharpness counterexamples.

## Main declarations

* `PaperLib.Finset.strictAbundantElements`, `PaperLib.Finset.strictAbundantElements_def`,
  `PaperLib.Finset.mem_strictAbundantElements`, `PaperLib.Finset.strictAbundantElements_empty`,
  `PaperLib.Finset.strictAbundantElements_subset_biUnion`,
  `PaperLib.Finset.strictAbundantElements_image_map`,
  `PaperLib.Finset.card_strictAbundantElements_image_map`,
  `PaperLib.Finset.hasAbundantElement_of_strictAbundantElements_nonempty`.
* `PaperLib.Finset.CuiHuConjectureFor`, `PaperLib.Finset.cuiHuConjectureFor_def`,
  `PaperLib.Finset.cuiHuConjectureFor_iff`, `PaperLib.Finset.CuiHuConjectureAt`,
  `PaperLib.Finset.cuiHuConjectureAt_def`, `PaperLib.Finset.cuiHuConjectureAt_iff`,
  `PaperLib.Finset.CuiHuConjecture`, `PaperLib.Finset.cuiHuConjecture_def`,
  `PaperLib.Finset.cuiHuConjecture_iff`.
* `PaperLib.Finset.cuiHuConjectureAt_mono`, `PaperLib.Finset.cuiHuConjectureAt_iff_fintype`,
  `PaperLib.Finset.cuiHuConjecture_iff_forall_type`,
  `PaperLib.Finset.CuiHuConjecture.two_le_card_strictAbundantElements`,
  `PaperLib.Finset.CuiHuConjecture.franklUnionClosedConjecture`.
* `PaperLib.Finset.cuiHuConjectureFor_singleton`, `PaperLib.Finset.cuiHuConjectureAt_zero`,
  `PaperLib.Finset.cuiHuConjectureAt_one`, `PaperLib.Finset.cuiHuConjectureAt_two`,
  `PaperLib.Finset.not_two_le_card_strictAbundantElements_singleton_singleton`.

## References

* Z. Cui and Z. Hu, *Adv. Math. (China)* 50(6):829–851, 2021.
* Konrad Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, Cambridge, 1997, `doi:10.1017/cbo9780511574719`.
* Martin Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer, Berlin, 1997,
  `doi:10.1007/978-3-642-59101-3`.
* Henning Bruhn and Oliver Schaudt, *The Journey of the Union-Closed Sets Conjecture*, Graphs and
  Combinatorics 31 (2015), 2043–2074, `doi:10.1007/s00373-014-1515-0`.
* Stijn Cambie, *Progress on the union-closed conjecture and offsprings in winter 2022-2023*,
  arXiv:2306.12351 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Finset

section StrictAbundant

variable {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}

/-- The finite set of *strictly abundant elements* of a set family `ℱ`: elements `x` in the union
support `ℱ.biUnion id` appearing in strictly more than half of the sets of `ℱ`
(`#ℱ < 2 * memberFreq ℱ x`). -/
def strictAbundantElements (ℱ : Finset (Finset α)) : Finset α :=
  (ℱ.biUnion id).filter (fun x ↦ #ℱ < 2 * memberFreq ℱ x)

theorem strictAbundantElements_def (ℱ : Finset (Finset α)) :
    strictAbundantElements ℱ = (ℱ.biUnion id).filter (fun x ↦ #ℱ < 2 * memberFreq ℱ x) := by
  rfl

@[grind =]
theorem mem_strictAbundantElements {x : α} :
    x ∈ strictAbundantElements ℱ ↔ x ∈ ℱ.biUnion id ∧ #ℱ < 2 * memberFreq ℱ x := by
  rw [strictAbundantElements_def, mem_filter]

@[simp, grind =]
theorem strictAbundantElements_empty :
    strictAbundantElements (∅ : Finset (Finset α)) = ∅ := by
  simp [strictAbundantElements_def]

/-- Every strictly abundant element of `ℱ` belongs to the union support `ℱ.biUnion id`. -/
theorem strictAbundantElements_subset_biUnion (ℱ : Finset (Finset α)) :
    strictAbundantElements ℱ ⊆ ℱ.biUnion id :=
  filter_subset _ _

/-- Transport of `strictAbundantElements` along an injective ground-set embedding `e : α ↪ β`. -/
theorem strictAbundantElements_image_map {β : Type*} [DecidableEq β]
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    strictAbundantElements (ℱ.image (fun A : Finset α ↦ A.map e)) =
      (strictAbundantElements ℱ).map e := by
  have hcard : #(ℱ.image (fun A : Finset α ↦ A.map e)) = #ℱ :=
    card_image_of_injective ℱ (fun _ _ h ↦ map_injective e h)
  ext y
  simp only [mem_strictAbundantElements, mem_biUnion, mem_image, id_eq, mem_map]
  constructor
  · rintro ⟨⟨_, ⟨A, hA, rfl⟩, hy⟩, hfreq⟩
    obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
    rw [hcard, memberFreq_image_map] at hfreq
    exact ⟨x, ⟨⟨A, hA, hxA⟩, hfreq⟩, rfl⟩
  · rintro ⟨x, ⟨⟨A, hA, hxA⟩, hfreq⟩, rfl⟩
    rw [hcard, memberFreq_image_map]
    exact ⟨⟨A.map e, ⟨A, hA, rfl⟩, mem_map_of_mem e hxA⟩, hfreq⟩

/-- Invariance of the number of strictly abundant elements under an injective ground-set map. -/
@[simp, grind =]
theorem card_strictAbundantElements_image_map {β : Type*} [DecidableEq β]
    (ℱ : Finset (Finset α)) (e : α ↪ β) :
    #(strictAbundantElements (ℱ.image (fun A : Finset α ↦ A.map e))) =
      #(strictAbundantElements ℱ) := by
  rw [strictAbundantElements_image_map, card_map]

/-- If `ℱ` has at least one strictly abundant element, then `ℱ` has an abundant element. -/
theorem hasAbundantElement_of_strictAbundantElements_nonempty
    (h : (strictAbundantElements ℱ).Nonempty) : HasAbundantElement ℱ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hxU, hlt⟩ := mem_strictAbundantElements.mp hx
  exact hasAbundantElement_iff.mpr ⟨x, hxU, Nat.le_of_lt hlt⟩

end StrictAbundant

section ConjectureDefs

/-- Pointwise **Cui-Hu Property** for a finite set family `ℱ`: if `ℱ` is union-closed, nonempty,
and every member `A ∈ ℱ` has cardinality at least `2`, then `ℱ` has at least two strictly abundant
elements (`2 ≤ #(strictAbundantElements ℱ)`). -/
def CuiHuConjectureFor {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) → 2 ≤ #(strictAbundantElements ℱ)

theorem cuiHuConjectureFor_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    CuiHuConjectureFor ℱ =
      (IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
        2 ≤ #(strictAbundantElements ℱ)) := by
  rfl

@[grind =]
theorem cuiHuConjectureFor_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    CuiHuConjectureFor ℱ ↔
      (IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
        2 ≤ #(strictAbundantElements ℱ)) := by
  rfl

/-- **Cui-Hu Conjecture** at ambient ground-set size `n : ℕ`. -/
def CuiHuConjectureAt (n : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n)), CuiHuConjectureFor ℱ

theorem cuiHuConjectureAt_def (n : ℕ) :
    CuiHuConjectureAt n = (∀ ℱ : Finset (Finset (Fin n)), CuiHuConjectureFor ℱ) := by
  rfl

@[grind =]
theorem cuiHuConjectureAt_iff (n : ℕ) :
    CuiHuConjectureAt n ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
          2 ≤ #(strictAbundantElements ℱ) := by
  rfl

/-- **Cui-Hu Conjecture** (Z. Cui and Z. Hu, *Adv. Math. (China)* 50(6):829–851, 2021): in every
finite nonempty union-closed family of sets whose smallest member has cardinality at least `2`,
there are at least two elements each belonging to strictly more than half of the sets of the
family. -/
def CuiHuConjecture : Prop := ∀ n : ℕ, CuiHuConjectureAt n

theorem cuiHuConjecture_def :
    CuiHuConjecture = (∀ n : ℕ, CuiHuConjectureAt n) := by
  rfl

@[grind =]
theorem cuiHuConjecture_iff :
    CuiHuConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
          2 ≤ #(strictAbundantElements ℱ) := by
  rfl

end ConjectureDefs

section EquivalencesAndFrankl

private lemma cuiHuConjectureFor_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (e : α ↪ β) :
    CuiHuConjectureFor (ℱ.image (fun A : Finset α ↦ A.map e)) ↔ CuiHuConjectureFor ℱ := by
  have hne : (ℱ.image (fun A : Finset α ↦ A.map e)).Nonempty ↔ ℱ.Nonempty := image_nonempty
  have hcard : (∀ B ∈ ℱ.image (fun A : Finset α ↦ A.map e), 2 ≤ #B) ↔ (∀ A ∈ ℱ, 2 ≤ #A) := by
    simp
  simp only [cuiHuConjectureFor_iff, isUnionClosed_image_map_iff e, hne, hcard,
    card_strictAbundantElements_image_map]

/-- `CuiHuConjectureAt` is antitone in the ambient ground-set size. -/
theorem cuiHuConjectureAt_mono {m n : ℕ} (hmn : m ≤ n)
    (hn : CuiHuConjectureAt n) : CuiHuConjectureAt m := fun ℱ ↦
  (cuiHuConjectureFor_image_map_iff (ℱ := ℱ) (Fin.castLEEmb hmn)).mp (hn _)

/-- Equivalence between `CuiHuConjectureAt n` on `Fin n` and on any `n`-element type. -/
theorem cuiHuConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : Fintype.card α = n) :
    CuiHuConjectureAt n ↔ ∀ ℱ : Finset (Finset α), CuiHuConjectureFor ℱ := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  exact ⟨fun h ℱ ↦ (cuiHuConjectureFor_image_map_iff (ℱ := ℱ) e.toEmbedding).mp (h _),
    fun h ℱ ↦ (cuiHuConjectureFor_image_map_iff (ℱ := ℱ) e.symm.toEmbedding).mp (h _)⟩

private lemma exists_fin_family_image_map_eq_cuiHu {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ∃ (n : ℕ) (j : Fin n ↪ α) (ℱ' : Finset (Finset (Fin n))),
      ℱ'.image (fun A : Finset (Fin n) ↦ A.map j) = ℱ := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin (Fintype.card ↥U) := Fintype.equivFin ↥U
  let j : Fin (Fintype.card ↥U) ↪ α :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let g : Finset α → Finset (Fin (Fintype.card ↥U)) := fun A ↦ univ.filter (fun i ↦ j i ∈ A)
  refine ⟨Fintype.card ↥U, j, ℱ.image g, ?_⟩
  have hmap : ∀ A ∈ ℱ, (g A).map j = A := fun A hA ↦ by
    ext x; simp only [g, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hi, rfl⟩; exact hi
    · exact fun hxA ↦ ⟨e ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩⟩, by simpa [j] using hxA, by simp [j]⟩
  ext A; simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; rw [hmap B hB]; exact hB
  · exact fun hA ↦ ⟨g A, ⟨A, hA, rfl⟩, hmap A hA⟩

/-- **Universe-Polymorphic Ground-Set Equivalence**: `CuiHuConjecture` holds if and only if
`CuiHuConjectureFor ℱ` holds for every `ℱ : Finset (Finset α)` over `α : Type u`. -/
theorem cuiHuConjecture_iff_forall_type.{u} :
    CuiHuConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)), CuiHuConjectureFor ℱ := by
  refine ⟨fun h {α} _ ℱ ↦ ?_, fun h n ℱ ↦
    (cuiHuConjectureFor_image_map_iff (ℱ := ℱ) (Equiv.ulift.{u}.symm.toEmbedding)).mp (h _)⟩
  obtain ⟨n, j, ℱ', hℱ'⟩ := exists_fin_family_image_map_eq_cuiHu ℱ
  rw [← hℱ', cuiHuConjectureFor_image_map_iff]; exact h n ℱ'

/-- Conditional elimination of `CuiHuConjecture` over an arbitrary ground type `α`. -/
theorem CuiHuConjecture.two_le_card_strictAbundantElements {α : Type*} [DecidableEq α]
    (hconj : CuiHuConjecture) {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hne : ℱ.Nonempty) (hcard : ∀ A ∈ ℱ, 2 ≤ #A) :
    2 ≤ #(strictAbundantElements ℱ) :=
  cuiHuConjecture_iff_forall_type.mp hconj ℱ huc hne hcard

private def dupSet {α : Type*} (A : Finset α) : Finset (α × Bool) :=
  A ×ˢ (univ : Finset Bool)

private lemma dupSet_injective {α : Type*} : Function.Injective (dupSet (α := α)) := by
  intro A B h
  ext x
  simpa [dupSet] using congrArg ((x, false) ∈ ·) h

private lemma dupSet_union {α : Type*} [DecidableEq α] (A B : Finset α) :
    dupSet (A ∪ B) = dupSet A ∪ dupSet B := by
  ext ⟨x, b⟩
  simp [dupSet]

private lemma card_dupSet {α : Type*} (A : Finset α) : #(dupSet A) = 2 * #A := by
  rw [dupSet, card_product, card_univ, Fintype.card_bool, mul_comm]

private lemma memberFreq_image_dupSet {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (p : α × Bool) :
    memberFreq (ℱ.image dupSet) p = memberFreq ℱ p.1 := by
  have hfilter : (ℱ.image dupSet).filter (p ∈ ·) = (ℱ.filter (p.1 ∈ ·)).image dupSet := by
    ext S
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hp⟩
      exact ⟨A, ⟨hA, (mem_product.mp hp).1⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hp⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, mem_product.mpr ⟨hp, mem_univ p.2⟩⟩
  rw [memberFreq_def, hfilter, card_image_of_injective _ dupSet_injective, memberFreq_def]

/-- **The Cui-Hu Conjecture Implies Frankl's Union-Closed Sets Conjecture**: assuming
`CuiHuConjecture`, every finite union-closed family containing at least one nonempty set has an
abundant element. -/
theorem CuiHuConjecture.franklUnionClosedConjecture
    (hconj : CuiHuConjecture) : FranklUnionClosedConjecture := by
  rw [franklUnionClosedConjecture_iff_empty_notMem]
  intro n ℱ huc hne hemp
  let 𝒢 : Finset (Finset (Fin n × Bool)) := ℱ.image dupSet
  have h𝒢_uc : IsUnionClosed 𝒢 := by
    rw [isUnionClosed_iff]
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    rw [← dupSet_union]
    exact mem_image_of_mem dupSet (huc.union_mem hA hB)
  have h𝒢_ne : 𝒢.Nonempty := hne.image dupSet
  have h𝒢_card : ∀ S ∈ 𝒢, 2 ≤ #S := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    have hAne : A.Nonempty := ne_empty_iff_nonempty.mp fun h0 ↦ hemp (h0 ▸ hA)
    have hA1 : 1 ≤ #A := card_pos.mpr hAne
    rw [card_dupSet]
    omega
  have h2 : 2 ≤ #(strictAbundantElements 𝒢) :=
    hconj.two_le_card_strictAbundantElements h𝒢_uc h𝒢_ne h𝒢_card
  have hpos : 0 < #(strictAbundantElements 𝒢) := by omega
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨_, hlt⟩ := mem_strictAbundantElements.mp hp
  rw [card_image_of_injective ℱ dupSet_injective, memberFreq_image_dupSet] at hlt
  exact (hasAbundantElement_iff_exists hne).mpr ⟨p.1, Nat.le_of_lt hlt⟩

end EquivalencesAndFrankl

section BaseCasesAndSharpness

variable {α : Type*} [DecidableEq α]

/-- Every singleton family `{A}` satisfies `CuiHuConjectureFor`. -/
theorem cuiHuConjectureFor_singleton (A : Finset α) :
    CuiHuConjectureFor ({A} : Finset (Finset α)) := by
  intro _ _ hcard
  have hA2 : 2 ≤ #A := hcard A (mem_singleton_self A)
  have hsub : A ⊆ strictAbundantElements ({A} : Finset (Finset α)) := by
    intro x hx
    rw [mem_strictAbundantElements]
    refine ⟨mem_biUnion.mpr ⟨A, mem_singleton_self A, hx⟩, ?_⟩
    rw [card_singleton, memberFreq_def, filter_singleton]
    simp [hx]
  exact le_trans hA2 (card_le_card hsub)

/-- `CuiHuConjectureAt 0` holds unconditionally. -/
theorem cuiHuConjectureAt_zero : CuiHuConjectureAt 0 := by
  intro ℱ _ ⟨A, hA⟩ hcard
  have h1 := hcard A hA
  have h2 : #A ≤ 0 := le_trans (card_le_univ A) (by simp)
  omega

/-- `CuiHuConjectureAt 1` holds unconditionally. -/
theorem cuiHuConjectureAt_one : CuiHuConjectureAt 1 := by
  intro ℱ _ ⟨A, hA⟩ hcard
  have h1 := hcard A hA
  have h2 : #A ≤ 1 := le_trans (card_le_univ A) (by simp)
  omega

/-- `CuiHuConjectureAt 2` holds unconditionally. -/
theorem cuiHuConjectureAt_two : CuiHuConjectureAt 2 := by
  intro ℱ huc ⟨A₀, hA₀⟩ hcard
  have h_eq_univ : ∀ A ∈ ℱ, A = (univ : Finset (Fin 2)) := by
    intro A hA
    apply eq_univ_of_card
    have h1 := hcard A hA
    have h2 : #A ≤ 2 := le_trans (card_le_univ A) (by simp)
    rw [Fintype.card_fin]
    omega
  have hℱ_eq : ℱ = {(univ : Finset (Fin 2))} := by
    ext A
    simp only [mem_singleton]
    exact ⟨fun hA ↦ h_eq_univ A hA, fun hEq ↦ hEq ▸ (h_eq_univ A₀ hA₀ ▸ hA₀)⟩
  rw [hℱ_eq] at huc hcard ⊢
  exact cuiHuConjectureFor_singleton (univ : Finset (Fin 2)) huc (singleton_nonempty _) hcard

/-- Sharpness of the minimum set-size bound `2 ≤ #A`: on `Fin 2`, the singleton family `{{0}}`
is union-closed, nonempty, and consists of nonempty sets (`1 ≤ #A`), yet has only `1 < 2`
strictly abundant element. -/
theorem not_two_le_card_strictAbundantElements_singleton_singleton :
    IsUnionClosed ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))) ∧
    ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))).Nonempty ∧
    (∀ A ∈ ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))), 1 ≤ #A) ∧
    ¬ 2 ≤ #(strictAbundantElements ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2)))) := by
  refine ⟨isUnionClosed_singleton _, singleton_nonempty _, ?_, ?_⟩
  · intro A hA
    rw [mem_singleton.mp hA, card_singleton]
  · have hsub : strictAbundantElements ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))) ⊆
        ({0} : Finset (Fin 2)) := by
      simpa using strictAbundantElements_subset_biUnion
        ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2)))
    have hle :
        #(strictAbundantElements ({({0} : Finset (Fin 2))} : Finset (Finset (Fin 2)))) ≤ 1 :=
      le_trans (card_le_card hsub) (by simp)
    omega

end BaseCasesAndSharpness

end PaperLib.Finset
