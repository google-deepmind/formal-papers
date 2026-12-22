module

public import Mathlib.Combinatorics.KatonaCircle
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Permutation Separation and Bollobás's Set-Pairs Inequality

This module formalizes linear separation of finite set pairs by bijections (`Numbering X`) and
Bollobás's set-pairs inequality (two-families theorem) at full universe generality:
1. **Linear separation of pairs and cross-disjoint families**: `PaperLib.Numbering.SeparatesPair`,
   the separating locus `PaperLib.Numbering.separatingFinset`, and the universe-polymorphic
   predicate `PaperLib.Finset.IsCrossDisjointPairs` over an arbitrary ground type `α` (requiring
   neither finiteness nor decidable equality on `α`).
2. **Monotonicity and disjointness of separating loci**: antitonicity in both set arguments,
   disjointness `Disjoint A B` from existence of a separating bijection, and pairwise disjointness
   of `PaperLib.Numbering.separatingFinset` across any cross-disjoint family.
3. **Exact enumeration of separating bijections**: characterization via `Numbering.IsPrefix` when
   `A ∪ B = Finset.univ` (`#(separatingFinset A B) = (#A)! * (#B)!`) and the unconditional fiber
   enumeration identity `#(separatingFinset A B) * (#A + #B).choose #A = (Fintype.card X)!` for any
   disjoint pair `A, B ⊆ X`.
4. **Bollobás's set-pairs inequality, LYM deduction, and sharpness**: weighted sum bound
   `∑ i, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1` in any strictly ordered semifield `𝕜`,
   automatic finiteness of `ι` and `Nat.card ι ≤ (a + b).choose a` under uniform size bounds,
   Lubell–Yamamoto–Meshalkin (LYM) deduction for antichains, complementary sharpness on
   `S.powersetCard a`, and `[Nontrivial]` witnesses including the cyclic counterexample on `Fin 3`
   for weak disjunctive cross-intersection.

## Main declarations

- `PaperLib.Numbering.SeparatesPair`, `PaperLib.Numbering.separatesPair_def`,
  `PaperLib.Numbering.separatesPair_iff`, `PaperLib.Numbering.separatingFinset`,
  `PaperLib.Numbering.separatingFinset_def`, `PaperLib.Numbering.mem_separatingFinset`:
  linear separation of `(A, B)` by `f : Numbering X` and its `Finset` locus.
- `PaperLib.Finset.IsCrossDisjointPairs`, `PaperLib.Finset.isCrossDisjointPairs_def`,
  `PaperLib.Finset.isCrossDisjointPairs_iff`, `PaperLib.Finset.IsCrossDisjointPairs.disjoint`,
  `PaperLib.Finset.IsCrossDisjointPairs.not_disjoint`,
  `PaperLib.Finset.IsCrossDisjointPairs.symm`,
  `PaperLib.Finset.IsCrossDisjointPairs.comp_injective`: cross-disjoint set-pair families on
  arbitrary `α`.
- `PaperLib.Numbering.SeparatesPair.mono`, `PaperLib.Numbering.separatingFinset_anti`,
  `PaperLib.Numbering.SeparatesPair.disjoint`,
  `PaperLib.Numbering.disjoint_of_separatingFinset_nonempty`,
  `PaperLib.Numbering.separatingFinset_eq_empty_of_not_disjoint`,
  `PaperLib.Numbering.SeparatesPair.not_and_of_not_disjoint`,
  `PaperLib.Numbering.disjoint_separatingFinset`,
  `PaperLib.Numbering.pairwiseDisjoint_separatingFinset`: monotonicity and disjointness of
  separating loci.
- `PaperLib.Numbering.separatesPair_iff_isPrefix`,
  `PaperLib.Numbering.separatingFinset_eq_prefixed`,
  `PaperLib.Numbering.card_separatingFinset_of_union_eq_univ`,
  `PaperLib.Numbering.card_separatingFinset_mul_choose`: exact factorial and binomial enumeration
  of separating bijections.
- `PaperLib.Nat.choose_add_pos`, `PaperLib.Nat.one_le_choose_add`, `PaperLib.Nat.choose_add_mono`:
  positivity and two-variable monotonicity of `(x + y).choose x`.
- `PaperLib.Finset.sum_inv_choose_add_le_one_of_isCrossDisjointPairs`,
  `PaperLib.Finset.card_le_choose_add_of_isCrossDisjointPairs`,
  `PaperLib.Finset.finite_of_isCrossDisjointPairs_of_card_le`,
  `PaperLib.Finset.natCard_le_choose_add_of_isCrossDisjointPairs`: Bollobás's set-pairs inequality
  and uniform two-families bound.
- `PaperLib.Finset.isCrossDisjointPairs_compl_of_isAntichain`,
  `PaperLib.Finset.sum_inv_choose_le_one_of_isAntichain`,
  `PaperLib.Finset.isCrossDisjointPairs_powersetCard_sdiff`,
  `PaperLib.Finset.card_powersetCard_eq_choose_add`,
  `PaperLib.Finset.sum_inv_choose_add_powersetCard_sdiff_eq_one`: LYM inequality and complementary
  sharpness.
- `PaperLib.Numbering.exists_separatesPair_and_not_separatesPair`,
  `PaperLib.Finset.exists_isCrossDisjointPairs_int`,
  `PaperLib.Finset.exists_not_isCrossDisjointPairs_int`,
  `PaperLib.Finset.exists_disjunctive_not_isCrossDisjointPairs_fin_three`: `[Nontrivial]` witnesses
  and two-sided cross-intersection counterexample.

## References

* Sayan Goswami, *An inductive proof of the Bollobás two family theorem*, arXiv:2210.17072
  (2022) (source licensed under CC BY 4.0).
-/

public section

open _root_.Fintype _root_.Finset _root_.Nat

namespace PaperLib

private lemma card_subtype_eq_of_forall {α : Type*} {p : α → Prop} [DecidablePred p]
    {s : Finset α} (h : ∀ x ∈ s, p x) : #(s.subtype p) = #s := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem h]

namespace Finset

section CrossDisjoint

variable {α ι : Type*}

/-- An indexed family of pairs `(A i, B i)` of finite subsets of an arbitrary type `α` is
*cross-disjoint* (a Bollobás set-pair family) if `Disjoint (A i) (B i)` for every `i` and
`¬ Disjoint (A i) (B j)` for all distinct indices `i ≠ j`. -/
@[expose]
def IsCrossDisjointPairs (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ Pairwise fun i j ↦ ¬ Disjoint (A i) (B j)

/-- Definitional unfolding of `PaperLib.Finset.IsCrossDisjointPairs`. -/
lemma isCrossDisjointPairs_def (A B : ι → Finset α) :
    IsCrossDisjointPairs A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ Pairwise fun i j ↦ ¬ Disjoint (A i) (B j)) :=
  rfl

/-- Characterization of `PaperLib.Finset.IsCrossDisjointPairs` by diagonal disjointness and
off-diagonal non-disjointness. -/
@[grind =]
lemma isCrossDisjointPairs_iff {A B : ι → Finset α} :
    IsCrossDisjointPairs A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ Pairwise fun i j ↦ ¬ Disjoint (A i) (B j) :=
  Iff.rfl

/-- In a cross-disjoint pair family `(A, B)`, each pair `(A i, B i)` is disjoint. -/
lemma IsCrossDisjointPairs.disjoint {A B : ι → Finset α} (h : IsCrossDisjointPairs A B) (i : ι) :
    Disjoint (A i) (B i) :=
  h.1 i

/-- In a cross-disjoint pair family `(A, B)`, distinct indices `i ≠ j` satisfy
`¬ Disjoint (A i) (B j)`. -/
lemma IsCrossDisjointPairs.not_disjoint {A B : ι → Finset α} (h : IsCrossDisjointPairs A B)
    {i j : ι} (hij : i ≠ j) : ¬ Disjoint (A i) (B j) :=
  h.2 hij

/-- Swapping `A` and `B` preserves `PaperLib.Finset.IsCrossDisjointPairs`. -/
lemma IsCrossDisjointPairs.symm {A B : ι → Finset α} (h : IsCrossDisjointPairs A B) :
    IsCrossDisjointPairs B A :=
  ⟨fun i ↦ (h.1 i).symm, fun _ _ hij hdisj ↦ h.2 hij.symm hdisj.symm⟩

/-- Pulling back a cross-disjoint pair family along an injective index map preserves
`PaperLib.Finset.IsCrossDisjointPairs`. -/
lemma IsCrossDisjointPairs.comp_injective {ι' : Type*} {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) {e : ι' → ι} (he : Function.Injective e) :
    IsCrossDisjointPairs (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.1 (e i), fun _ _ hij ↦ h.2 (he.ne hij)⟩

end CrossDisjoint

end Finset

namespace Numbering

section Separation

variable {X : Type*} [Fintype X]

/-- A bijection `f : Numbering X` (`X ≃ Fin (Fintype.card X)`) *separates* the pair `(A, B)` of
subsets of `X` if every element of `A` precedes every element of `B` under `f`. -/
@[expose]
def SeparatesPair (f : Numbering X) (A B : Finset X) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → f x < f y

/-- Definitional unfolding of `PaperLib.Numbering.SeparatesPair`. -/
lemma separatesPair_def (f : Numbering X) (A B : Finset X) :
    SeparatesPair f A B = (∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → f x < f y) :=
  rfl

/-- Elementwise characterization of `PaperLib.Numbering.SeparatesPair`. -/
@[grind =]
lemma separatesPair_iff {f : Numbering X} {A B : Finset X} :
    SeparatesPair f A B ↔ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → f x < f y :=
  Iff.rfl

/-- Every numbering vacuously separates `(∅, B)`. -/
lemma separatesPair_empty_left (f : Numbering X) (B : Finset X) :
    SeparatesPair f ∅ B := by
  simp [separatesPair_iff]

/-- Every numbering vacuously separates `(A, ∅)`. -/
lemma separatesPair_empty_right (f : Numbering X) (A : Finset X) :
    SeparatesPair f A ∅ := by
  simp [separatesPair_iff]

/-- Decidability of `PaperLib.Numbering.SeparatesPair` on finite subsets. -/
instance instDecidableSeparatesPair (f : Numbering X) (A B : Finset X) :
    Decidable (SeparatesPair f A B) :=
  inferInstanceAs <| Decidable (∀ x ∈ A, ∀ y ∈ B, f x < f y)

/-- Linear separation is antitone in both set arguments: restricting `A₂` to `A₁ ⊆ A₂` and `B₂` to
`B₁ ⊆ B₂` preserves `SeparatesPair`. -/
lemma SeparatesPair.mono {f : Numbering X} {A₁ A₂ B₁ B₂ : Finset X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hf : SeparatesPair f A₂ B₂) :
    SeparatesPair f A₁ B₁ :=
  fun _ hx _ hy ↦ hf (hA hx) (hB hy)

/-- Any pair `(A, B)` separated by some numbering `f : Numbering X` is disjoint. -/
lemma SeparatesPair.disjoint {f : Numbering X} {A B : Finset X} (hf : SeparatesPair f A B) :
    Disjoint A B :=
  Finset.disjoint_left.2 fun _ hxA hxB ↦ (hf hxA hxB).false

/-- No numbering `f : Numbering X` can simultaneously separate `(A₁, B₁)` and `(A₂, B₂)` when
`¬ Disjoint A₁ B₂` and `¬ Disjoint A₂ B₁`. -/
lemma SeparatesPair.not_and_of_not_disjoint {f : Numbering X} {A₁ B₁ A₂ B₂ : Finset X}
    (h₁₂ : ¬ Disjoint A₁ B₂) (h₂₁ : ¬ Disjoint A₂ B₁) :
    ¬ (SeparatesPair f A₁ B₁ ∧ SeparatesPair f A₂ B₂) := by
  rw [Finset.not_disjoint_iff] at h₁₂ h₂₁
  rcases h₁₂ with ⟨x, hxA₁, hxB₂⟩
  rcases h₂₁ with ⟨y, hyA₂, hyB₁⟩
  rintro ⟨hf₁, hf₂⟩
  exact lt_asymm (hf₁ hxA₁ hyB₁) (hf₂ hyA₂ hxB₂)

end Separation

section SeparatingFinset

open _root_.Numbering

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finite set of all bijections `f : Numbering X` that separate `(A, B)`. -/
@[expose]
def separatingFinset (A B : Finset X) : Finset (Numbering X) :=
  {f | SeparatesPair f A B}

/-- Definitional unfolding of `PaperLib.Numbering.separatingFinset`. -/
lemma separatingFinset_def (A B : Finset X) :
    separatingFinset A B = ({f | SeparatesPair f A B} : Finset (Numbering X)) :=
  rfl

/-- Membership in `separatingFinset A B`: `f` lies in the separating locus iff `f` separates
`(A, B)`. -/
@[simp, grind =]
lemma mem_separatingFinset {f : Numbering X} {A B : Finset X} :
    f ∈ separatingFinset A B ↔ SeparatesPair f A B := by
  simp [separatingFinset]

/-- Enlarging `A₁ ⊆ A₂` and `B₁ ⊆ B₂` shrinks the separating locus `separatingFinset`. -/
lemma separatingFinset_anti {A₁ A₂ B₁ B₂ : Finset X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    separatingFinset A₂ B₂ ⊆ separatingFinset A₁ B₁ :=
  fun _ hf ↦ mem_separatingFinset.2 <| (mem_separatingFinset.1 hf).mono hA hB

/-- Nonemptiness of `separatingFinset A B` implies `Disjoint A B`. -/
lemma disjoint_of_separatingFinset_nonempty {A B : Finset X}
    (h : (separatingFinset A B).Nonempty) : Disjoint A B :=
  let ⟨_, hf⟩ := h
  (mem_separatingFinset.1 hf).disjoint

/-- If `A` and `B` are not disjoint, then no numbering separates `(A, B)`, so
`separatingFinset A B = ∅`. -/
@[simp]
lemma separatingFinset_eq_empty_of_not_disjoint {A B : Finset X} (h : ¬ Disjoint A B) :
    separatingFinset A B = ∅ :=
  Finset.not_nonempty_iff_eq_empty.1 fun hne ↦ h (disjoint_of_separatingFinset_nonempty hne)

/-- If `¬ Disjoint A₁ B₂` and `¬ Disjoint A₂ B₁`, then `separatingFinset A₁ B₁` and
`separatingFinset A₂ B₂` are disjoint. -/
lemma disjoint_separatingFinset {A₁ B₁ A₂ B₂ : Finset X}
    (h₁₂ : ¬ Disjoint A₁ B₂) (h₂₁ : ¬ Disjoint A₂ B₁) :
    Disjoint (separatingFinset A₁ B₁) (separatingFinset A₂ B₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  exact SeparatesPair.not_and_of_not_disjoint h₁₂ h₂₁
    ⟨mem_separatingFinset.1 hf₁, mem_separatingFinset.1 hf₂⟩

/-- Across any cross-disjoint set-pair family `(A, B)` on `X`, the separating loci
`separatingFinset (A i) (B i)` are pairwise disjoint. -/
lemma pairwiseDisjoint_separatingFinset {ι : Type*} {A B : ι → Finset X}
    (h : Finset.IsCrossDisjointPairs A B) :
    Pairwise fun i j ↦ Disjoint (separatingFinset (A i) (B i)) (separatingFinset (A j) (B j)) :=
  fun _ _ hij ↦ disjoint_separatingFinset (h.not_disjoint hij) (h.not_disjoint hij.symm)

/-- When `Disjoint A B` and `A ∪ B = Finset.univ`, a numbering `f : Numbering X` separates `(A, B)`
if and only if `A` is an initial prefix of `f` (`f.IsPrefix A`). -/
lemma separatesPair_iff_isPrefix {f : Numbering X} {A B : Finset X}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    SeparatesPair f A B ↔ f.IsPrefix A := by
  have hB : B = Aᶜ := by
    ext x
    have hx : x ∈ A ∪ B := hunion ▸ Finset.mem_univ x
    simp only [Finset.mem_compl, Finset.mem_union] at hx ⊢
    exact ⟨fun hxB hxA ↦ Finset.disjoint_left.1 hdisj hxA hxB,
      fun hxA ↦ hx.resolve_left hxA⟩
  subst hB
  constructor
  · intro hf
    have hlt : ∀ x ∈ A, (f x : ℕ) < #A := by
      intro x hxA
      by_contra! hge
      have hle : #A + 1 ≤ Fintype.card X := Nat.succ_le_of_lt (hge.trans_lt (f x).isLt)
      have hsub :
          Aᶜ.image (fun y ↦ (f y : ℕ)) ⊆
            Finset.range (Fintype.card X) \ Finset.range (#A + 1) := by
        intro k hk
        rcases Finset.mem_image.1 hk with ⟨y, hyB, rfl⟩
        refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (f y).isLt, ?_⟩
        rw [Finset.mem_range, not_lt]
        exact Nat.succ_le_of_lt (hge.trans_lt (hf hxA hyB))
      have hcard₁ : #(Aᶜ.image fun y ↦ (f y : ℕ)) = #(Aᶜ) :=
        Finset.card_image_of_injective _ (Fin.val_injective.comp f.injective)
      have hcard₂ := Finset.card_le_card hsub
      rw [hcard₁, Finset.card_sdiff_of_subset (Finset.range_mono hle),
        Finset.card_range, Finset.card_range, Finset.card_compl] at hcard₂
      omega
    have himg : A.image (fun x ↦ (f x : ℕ)) = Finset.range #A :=
      Finset.eq_of_subset_of_card_le
        (fun k hk ↦ by
          rcases Finset.mem_image.1 hk with ⟨x, hxA, rfl⟩
          exact Finset.mem_range.2 (hlt x hxA))
        (by
          rw [Finset.card_range]
          exact (Finset.card_image_of_injective A fun _ _ h ↦ f.injective (Fin.ext h)).ge)
    intro x
    refine ⟨hlt x, fun hx ↦ ?_⟩
    have hxmem : (f x : ℕ) ∈ A.image (fun z ↦ (f z : ℕ)) := himg ▸ Finset.mem_range.2 hx
    rcases Finset.mem_image.1 hxmem with ⟨z, hzA, hfz⟩
    exact f.injective (Fin.ext hfz) ▸ hzA
  · intro hf x hxA y hyB
    have hx : (f x : ℕ) < #A := (hf x).1 hxA
    have hy : ¬ (f y : ℕ) < #A := mt (hf y).2 (Finset.mem_compl.1 hyB)
    exact Fin.mk_lt_mk.2 (hx.trans_le (not_lt.1 hy))

/-- When `Disjoint A B` and `A ∪ B = Finset.univ`, `separatingFinset A B` coincides with
`prefixed A`. -/
lemma separatingFinset_eq_prefixed {A B : Finset X}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    separatingFinset A B = prefixed A := by
  ext f
  rw [mem_separatingFinset, mem_prefixed, separatesPair_iff_isPrefix hdisj hunion]

/-- When `Disjoint A B` and `A ∪ B = Finset.univ`, the number of separating bijections equals
`(#A)! * (#B)!`. -/
lemma card_separatingFinset_of_union_eq_univ {A B : Finset X}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    #(separatingFinset A B) = (#A)! * (#B)! := by
  have hcard : Fintype.card X - #A = #B := by
    have hsum : #A + #B = Fintype.card X := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  rw [separatingFinset_eq_prefixed hdisj hunion, card_prefixed, hcard]

private def restrictOutside (U : Finset X) (f : Numbering X) :
    ↥(Uᶜ) ↪ Fin (Fintype.card X) where
  toFun x := f x.val
  inj' := f.injective.comp Subtype.val_injective

@[simp]
private lemma restrictOutside_apply (U : Finset X) (f : Numbering X) (x : ↥(Uᶜ)) :
    restrictOutside U f x = f x.val :=
  rfl

private lemma card_compl_map_restrict (U : Finset X) (g : ↥(Uᶜ) ↪ Fin (Fintype.card X)) :
    #((Finset.univ.map g)ᶜ) = Fintype.card ↥U := by
  rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
    Nat.sub_sub_self (Finset.card_le_univ U)]

private noncomputable def fiberEquivNumbering (U : Finset X) (g : ↥(Uᶜ) ↪ Fin (Fintype.card X)) :
    {f : Numbering X // restrictOutside U f = g} ≃ Numbering ↥U := by
  let R : Finset (Fin (Fintype.card X)) := (Finset.univ.map g)ᶜ
  let θ : Fin (Fintype.card ↥U) ≃o ↥R := R.orderIsoOfFin (card_compl_map_restrict U g)
  refine
    { toFun := fun f ↦
        { toFun := fun u ↦ θ.symm ⟨f.val u.val, ?_⟩
          invFun := fun k ↦ ⟨f.val.symm (θ k).val, ?_⟩
          left_inv := fun u ↦ by simp
          right_inv := fun k ↦ by simp }
      invFun := fun h ↦
        ⟨{ toFun := fun x ↦ if hx : x ∈ U then (θ (h ⟨x, hx⟩)).val else g ⟨x, Finset.mem_compl.2 hx⟩
           invFun := fun y ↦
             if hy : y ∈ R then (h.symm (θ.symm ⟨y, hy⟩)).val
             else
               (Finset.mem_map.1 (Finset.notMem_compl.1 hy)).choose.val
           left_inv := fun x ↦ ?_
           right_inv := fun y ↦ ?_ }, ?_⟩
      left_inv := fun f ↦ ?_
      right_inv := fun h ↦ ?_ }
  · rw [Finset.mem_compl, Finset.mem_map]
    rintro ⟨z, -, hfz⟩
    have hfg : f.val z.val = g z := DFunLike.congr_fun f.property z
    have hzeq : z.val = u.val := f.val.injective (hfg.trans hfz)
    exact (Finset.mem_compl.1 z.property) (hzeq ▸ u.property)
  · by_contra hxU
    have hmem : (θ k).val ∈ Finset.univ.map g := by
      let z : ↥(Uᶜ) := ⟨f.val.symm (θ k).val, Finset.mem_compl.2 hxU⟩
      have hfg : f.val z.val = g z := DFunLike.congr_fun f.property z
      exact Finset.mem_map.2 ⟨z, Finset.mem_univ z,
        hfg.symm.trans (f.val.apply_symm_apply (θ k).val)⟩
    exact (Finset.mem_compl.1 (θ k).property) hmem
  · by_cases hx : x ∈ U
    · have hmem : (θ (h ⟨x, hx⟩)).val ∈ R := (θ (h ⟨x, hx⟩)).property
      simp [hx, hmem]
    · have hnotR : g ⟨x, Finset.mem_compl.2 hx⟩ ∉ R := by
        rw [Finset.mem_compl, not_not]
        exact Finset.mem_map.2 ⟨⟨x, Finset.mem_compl.2 hx⟩, Finset.mem_univ _, rfl⟩
      simp only [hx, ↓reduceDIte, hnotR]
      have hspec := (Finset.mem_map.1 (Finset.notMem_compl.1 hnotR)).choose_spec
      exact congrArg Subtype.val (g.injective hspec.2)
  · by_cases hy : y ∈ R
    · have hxU : (h.symm (θ.symm ⟨y, hy⟩)).val ∈ U := (h.symm (θ.symm ⟨y, hy⟩)).property
      simp [hy, hxU]
    · have hspec := (Finset.mem_map.1 (Finset.notMem_compl.1 hy)).choose_spec
      have hxnotU : ¬ (Finset.mem_map.1 (Finset.notMem_compl.1 hy)).choose.val ∈ U :=
        Finset.mem_compl.1 (Finset.mem_map.1 (Finset.notMem_compl.1 hy)).choose.property
      simp only [hy, ↓reduceDIte, hxnotU]
      exact hspec.2
  · ext z
    have hz : ¬ z.val ∈ U := Finset.mem_compl.1 z.property
    simp [hz]
  · apply Subtype.ext
    ext x : 1
    by_cases hx : x ∈ U
    · simp [hx]
    · have hfg : f.val x = g ⟨x, Finset.mem_compl.2 hx⟩ :=
        DFunLike.congr_fun f.property ⟨x, Finset.mem_compl.2 hx⟩
      simp [hx, hfg]
  · ext u
    simp

private lemma fiberEquivNumbering_separatesPair_iff {A B : Finset X}
    (g : ↥((A ∪ B)ᶜ) ↪ Fin (Fintype.card X))
    (f : {f : Numbering X // restrictOutside (A ∪ B) f = g}) :
    SeparatesPair f.val A B ↔
      SeparatesPair (fiberEquivNumbering (A ∪ B) g f)
        (A.subtype (· ∈ A ∪ B)) (B.subtype (· ∈ A ∪ B)) := by
  let R : Finset (Fin (Fintype.card X)) := (Finset.univ.map g)ᶜ
  let θ : Fin (Fintype.card ↥(A ∪ B)) ≃o ↥R :=
    R.orderIsoOfFin (card_compl_map_restrict (A ∪ B) g)
  constructor
  · intro hf u hu v hv
    have hxA : u.val ∈ A := Finset.mem_subtype.1 hu
    have hyB : v.val ∈ B := Finset.mem_subtype.1 hv
    exact θ.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 (hf hxA hyB))
  · intro hf x hxA y hyB
    have hu : (⟨x, Finset.mem_union_left B hxA⟩ : ↥(A ∪ B)) ∈ A.subtype (· ∈ A ∪ B) :=
      Finset.mem_subtype.2 hxA
    have hv : (⟨y, Finset.mem_union_right A hyB⟩ : ↥(A ∪ B)) ∈ B.subtype (· ∈ A ∪ B) :=
      Finset.mem_subtype.2 hyB
    exact Subtype.mk_lt_mk.1 (θ.symm.lt_iff_lt.1 (hf hu hv))

/-- For any disjoint subsets `A, B ⊆ X` of a finite type `X`, the number of bijections
`f : Numbering X` separating `(A, B)` satisfies the exact factorial-binomial identity
`#(separatingFinset A B) * (#A + #B).choose #A = (Fintype.card X)!`. -/
theorem card_separatingFinset_mul_choose {A B : Finset X} (hdisj : Disjoint A B) :
    #(separatingFinset A B) * (#A + #B).choose #A = (Fintype.card X)! := by
  let U : Finset X := A ∪ B
  let A' : Finset ↥U := A.subtype (· ∈ U)
  let B' : Finset ↥U := B.subtype (· ∈ U)
  have hA' : #A' = #A := card_subtype_eq_of_forall fun _ hx ↦ Finset.subset_union_left hx
  have hB' : #B' = #B := card_subtype_eq_of_forall fun _ hx ↦ Finset.subset_union_right hx
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro u huA huB
    exact Finset.disjoint_left.1 hdisj (Finset.mem_subtype.1 huA) (Finset.mem_subtype.1 huB)
  have hunion' : A' ∪ B' = Finset.univ := by
    ext u
    simp only [A', B', Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    exact Finset.mem_union.1 u.property
  have hfiber : ∀ g : ↥(Uᶜ) ↪ Fin (Fintype.card X),
      #({f ∈ separatingFinset A B | restrictOutside U f = g}) * (#A + #B).choose #A =
        #({f : Numbering X | restrictOutside U f = g}) := by
    intro g
    have hsep_card :
        #({f ∈ separatingFinset A B | restrictOutside U f = g}) = #(separatingFinset A' B') := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun f ↦ ⟨fiberEquivNumbering U g ⟨f.val, (Finset.mem_filter.1 f.property).2⟩,
            mem_separatingFinset.2 <|
              (fiberEquivNumbering_separatesPair_iff g ⟨f.val,
                (Finset.mem_filter.1 f.property).2⟩).1
                (mem_separatingFinset.1 (Finset.mem_filter.1 f.property).1)⟩
          invFun := fun h ↦ ⟨((fiberEquivNumbering U g).symm h.val).val,
            Finset.mem_filter.2
              ⟨mem_separatingFinset.2 <| by
                have hiff := fiberEquivNumbering_separatesPair_iff g
                  ((fiberEquivNumbering U g).symm h.val)
                rw [Equiv.apply_symm_apply] at hiff
                exact hiff.2 (mem_separatingFinset.1 h.property),
               ((fiberEquivNumbering U g).symm h.val).property⟩⟩
          left_inv := fun f ↦ by
            apply Subtype.ext
            simp only [Equiv.symm_apply_apply]
          right_inv := fun h ↦ by
            apply Subtype.ext
            exact (fiberEquivNumbering U g).apply_symm_apply h.val }
    have htot_card : #({f : Numbering X | restrictOutside U f = g}) = (#A + #B)! := by
      rw [← Fintype.card_subtype, Fintype.card_congr (fiberEquivNumbering U g),
        Fintype.card_numbering, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    rw [hsep_card, card_separatingFinset_of_union_eq_univ hdisj' hunion', hA', hB', htot_card,
      Nat.mul_comm, ← Nat.mul_assoc, Nat.choose_symm_add,
      Nat.add_choose_mul_factorial_mul_factorial]
  calc
    #(separatingFinset A B) * (#A + #B).choose #A
        = (∑ g : ↥(Uᶜ) ↪ Fin (Fintype.card X),
            #({f ∈ separatingFinset A B | restrictOutside U f = g})) *
            (#A + #B).choose #A := by
          rw [← Finset.card_eq_sum_card_fiberwise
            (f := restrictOutside U) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ g : ↥(Uᶜ) ↪ Fin (Fintype.card X),
          #({f ∈ separatingFinset A B | restrictOutside U f = g}) * (#A + #B).choose #A :=
        Finset.sum_mul _ _ _
    _ = ∑ g : ↥(Uᶜ) ↪ Fin (Fintype.card X), #({f : Numbering X | restrictOutside U f = g}) :=
        Finset.sum_congr rfl fun g _ ↦ hfiber g
    _ = #(Finset.univ : Finset (Numbering X)) := by
        symm
        simpa [Finset.filter_univ_mem] using
          Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Numbering X)))
            (f := restrictOutside U) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    _ = (Fintype.card X)! := by rw [Finset.card_univ, Fintype.card_numbering]

end SeparatingFinset

end Numbering

namespace Nat

/-- For all natural numbers `x` and `y`, the central-sum binomial coefficient `(x + y).choose x`
is strictly positive. -/
lemma choose_add_pos (x y : ℕ) : 0 < (x + y).choose x :=
  Nat.choose_pos (Nat.le_add_right x y)

/-- For all natural numbers `x` and `y`, `1 ≤ (x + y).choose x`. -/
lemma one_le_choose_add (x y : ℕ) : 1 ≤ (x + y).choose x :=
  choose_add_pos x y

/-- Two-variable monotonicity of `(x + y).choose x`: if `x ≤ a` and `y ≤ b`, then
`(x + y).choose x ≤ (a + b).choose a`. -/
lemma choose_add_mono {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    (x + y).choose x ≤ (a + b).choose a :=
  calc
    (x + y).choose x ≤ (x + b).choose x := Nat.choose_le_choose x (Nat.add_le_add_left hy x)
    _ = (x + b).choose b := Nat.choose_symm_add
    _ ≤ (a + b).choose b := Nat.choose_le_choose b (Nat.add_le_add_right hx b)
    _ = (a + b).choose a := Nat.choose_symm_add.symm

end Nat

namespace Finset

section Bollobas

/-- **Bollobás's Set-Pairs Inequality**: for any finite index type `ι`, any arbitrary (possibly
infinite) ground type `α`, any cross-disjoint family `(A i, B i)` of finite subsets of `α`, and any
strictly ordered semifield `𝕜`,
`∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1`. -/
theorem sum_inv_choose_add_le_one_of_isCrossDisjointPairs
    {α ι 𝕜 : Type*} [Fintype ι] [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (h : IsCrossDisjointPairs A B) :
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 := by
  classical
  let U : Finset α := Finset.univ.biUnion fun i ↦ A i ∪ B i
  let A' : ι → Finset ↥U := fun i ↦ (A i).subtype (· ∈ U)
  let B' : ι → Finset ↥U := fun i ↦ (B i).subtype (· ∈ U)
  have hsubA : ∀ i, A i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩
  have hsubB : ∀ i, B i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hx⟩
  have hcardA : ∀ i, #(A' i) = #(A i) := fun i ↦
    card_subtype_eq_of_forall fun _ hx ↦ hsubA i hx
  have hcardB : ∀ i, #(B' i) = #(B i) := fun i ↦
    card_subtype_eq_of_forall fun _ hx ↦ hsubB i hx
  have hcross' : IsCrossDisjointPairs A' B' := by
    refine ⟨fun i ↦ ?_, fun i j hij hdisj ↦ h.not_disjoint hij ?_⟩
    · rw [Finset.disjoint_left]
      intro u huA huB
      exact Finset.disjoint_left.1 (h.disjoint i)
        (Finset.mem_subtype.1 huA) (Finset.mem_subtype.1 huB)
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      let u : ↥U := ⟨x, hsubA i hxA⟩
      have huA : u ∈ A' i := Finset.mem_subtype.2 hxA
      have huB : u ∈ B' j := Finset.mem_subtype.2 hxB
      exact Finset.disjoint_left.1 hdisj huA huB
  have hsum_sep :
      ∑ i : ι, #(Numbering.separatingFinset (A' i) (B' i)) ≤ (Fintype.card ↥U)! := by
    calc
      ∑ i : ι, #(Numbering.separatingFinset (A' i) (B' i))
          = #(Finset.univ.biUnion fun i ↦ Numbering.separatingFinset (A' i) (B' i)) := by
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            exact Numbering.pairwiseDisjoint_separatingFinset hcross' hij
      _ ≤ #(Finset.univ : Finset (Numbering ↥U)) :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card ↥U)! := by rw [Finset.card_univ, Fintype.card_numbering]
  have hfac_pos : (0 : 𝕜) < ((Fintype.card ↥U)! : 𝕜) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hterm : ∀ i : ι,
      (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) =
        (#(Numbering.separatingFinset (A' i) (B' i)) : 𝕜) / ((Fintype.card ↥U)! : 𝕜) := by
    intro i
    have hchoose_ne : (((#(A i) + #(B i)).choose #(A i) : 𝕜)) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_add_pos #(A i) #(B i)).ne'
    have hid :
        (#(Numbering.separatingFinset (A' i) (B' i)) : 𝕜) *
          (((#(A i) + #(B i)).choose #(A i) : 𝕜)) = ((Fintype.card ↥U)! : 𝕜) := by
      have hnat := Numbering.card_separatingFinset_mul_choose (hcross'.disjoint i)
      rw [hcardA i, hcardB i] at hnat
      exact_mod_cast hnat
    apply mul_left_cancel₀ hchoose_ne
    rw [mul_inv_cancel₀ hchoose_ne, mul_div_assoc', mul_comm, hid, div_self hfac_pos.ne']
  calc
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹)
        = ∑ i : ι,
            (#(Numbering.separatingFinset (A' i) (B' i)) : 𝕜) / ((Fintype.card ↥U)! : 𝕜) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : ι, (#(Numbering.separatingFinset (A' i) (B' i)) : 𝕜)) /
          ((Fintype.card ↥U)! : 𝕜) := (Finset.sum_div _ _ _).symm
    _ ≤ ((Fintype.card ↥U)! : 𝕜) / ((Fintype.card ↥U)! : 𝕜) := by
          refine div_le_div_of_nonneg_right ?_ hfac_pos.le
          rw [← Nat.cast_sum]
          exact Nat.cast_le.2 hsum_sep
    _ = 1 := div_self hfac_pos.ne'

/-- **Bollobás's Two-Families Bound (`Fintype` form)**: if `(A i, B i)` is a cross-disjoint family
on an arbitrary type `α` with `#(A i) ≤ a` and `#(B i) ≤ b` for all `i : ι`, then
`Fintype.card ι ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isCrossDisjointPairs
    {α ι : Type*} [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  have hpos : (0 : ℚ) < ((a + b).choose a : ℚ) := Nat.cast_pos.2 (Nat.choose_add_pos a b)
  have hle : (Fintype.card ι : ℚ) * (((a + b).choose a : ℚ)⁻¹) ≤ 1 := by
    calc
      (Fintype.card ι : ℚ) * (((a + b).choose a : ℚ)⁻¹)
          = ∑ _i : ι, (((a + b).choose a : ℚ)⁻¹) := by
            simp
      _ ≤ ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi_pos : (0 : ℚ) < ((#(A i) + #(B i)).choose #(A i) : ℚ) :=
              Nat.cast_pos.2 (Nat.choose_add_pos #(A i) #(B i))
            have hi_le :
                ((#(A i) + #(B i)).choose #(A i) : ℚ) ≤ ((a + b).choose a : ℚ) := by
              exact_mod_cast Nat.choose_add_mono (hA i) (hB i)
            exact inv_anti₀ hi_pos hi_le
      _ ≤ 1 := sum_inv_choose_add_le_one_of_isCrossDisjointPairs h
  have hmul : (Fintype.card ι : ℚ) ≤ ((a + b).choose a : ℚ) := by
    have := mul_le_mul_of_nonneg_right hle hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  exact_mod_cast hmul

/-- Any index type `ι` carrying a cross-disjoint set-pair family `(A, B)` with uniform cardinality
bounds `#(A i) ≤ a` and `#(B i) ≤ b` is automatically `Finite`. -/
theorem finite_of_isCrossDisjointPairs_of_card_le
    {α ι : Type*} {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Finite ι := by
  by_contra hinf
  have : Infinite ι := not_finite_iff_infinite.1 hinf
  let e : Fin ((a + b).choose a + 1) ↪ ι :=
    (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
  have hcard := card_le_choose_add_of_isCrossDisjointPairs
    (h.comp_injective e.injective) (fun k ↦ hA (e k)) (fun k ↦ hB (e k))
  rw [Fintype.card_fin] at hcard
  omega

/-- **Bollobás's Two-Families Bound (`Nat.card` form)**: without assuming `[Finite ι]` in advance,
any cross-disjoint family `(A i, B i)` with `#(A i) ≤ a` and `#(B i) ≤ b` has `Finite ι` and
`Nat.card ι ≤ (a + b).choose a`. -/
theorem natCard_le_choose_add_of_isCrossDisjointPairs
    {α ι : Type*} {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Nat.card ι ≤ (a + b).choose a := by
  have : Finite ι := finite_of_isCrossDisjointPairs_of_card_le h hA hB
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  exact card_le_choose_add_of_isCrossDisjointPairs h hA hB

end Bollobas

section LYMAndSharpness

/-- For any antichain `𝒜` of subsets of a finite type `X`, the family of pairs `(A, Aᶜ)` indexed by
`A : 𝒜` is cross-disjoint. -/
lemma isCrossDisjointPairs_compl_of_isAntichain
    {X : Type*} [Fintype X] [DecidableEq X] {𝒜 : Finset (Finset X)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset X))) :
    IsCrossDisjointPairs (fun A : 𝒜 ↦ A.val) (fun A : 𝒜 ↦ A.valᶜ) := by
  refine ⟨fun A ↦ disjoint_compl_right, fun A B hAB hdisj ↦ ?_⟩
  have hsub : A.val ⊆ B.val := fun x hxA ↦ by
    by_contra hxB
    exact Finset.disjoint_left.1 hdisj hxA (Finset.mem_compl.2 hxB)
  exact h𝒜 A.property B.property (Subtype.coe_ne_coe.2 hAB) hsub

/-- **Lubell–Yamamoto–Meshalkin (LYM) Inequality** deduced from Bollobás's set-pairs inequality:
for any antichain `𝒜` of subsets of a finite type `X` and any strictly ordered semifield `𝕜`,
`∑ A ∈ 𝒜, (((Fintype.card X).choose #A : 𝕜)⁻¹) ≤ 1`. -/
theorem sum_inv_choose_le_one_of_isAntichain
    {X 𝕜 : Type*} [Fintype X] [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {𝒜 : Finset (Finset X)} (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset X))) :
    ∑ A ∈ 𝒜, (((Fintype.card X).choose #A : 𝕜)⁻¹) ≤ 1 := by
  classical
  have hbol := sum_inv_choose_add_le_one_of_isCrossDisjointPairs
    (𝕜 := 𝕜) (isCrossDisjointPairs_compl_of_isAntichain h𝒜)
  rw [← Finset.sum_coe_sort 𝒜]
  refine le_trans (le_of_eq ?_) hbol
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hcard : #A.val + #(A.valᶜ) = Fintype.card X := by
    rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ A.val)]
  rw [hcard]

/-- On any finite subset `S : Finset α` and any `a : ℕ`, the complementary pairs `(A, S \ A)`
indexed by `A : S.powersetCard a` form a cross-disjoint family. -/
lemma isCrossDisjointPairs_powersetCard_sdiff
    {α : Type*} [DecidableEq α] (S : Finset α) (a : ℕ) :
    IsCrossDisjointPairs
      (fun x : S.powersetCard a ↦ x.val) (fun x : S.powersetCard a ↦ S \ x.val) := by
  refine ⟨fun x ↦ disjoint_sdiff_self_right, fun x y hxy hdisj ↦ hxy <| Subtype.ext ?_⟩
  have hx := Finset.mem_powersetCard.1 x.property
  have hy := Finset.mem_powersetCard.1 y.property
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hx.2, hy.2])
  by_contra hzy
  exact Finset.disjoint_left.1 hdisj hz (Finset.mem_sdiff.2 ⟨hx.1 hz, hzy⟩)

/-- When `#S = a + b`, the index type `S.powersetCard a` has cardinality `(a + b).choose a`, and
every pair `(x.1, S \ x.1)` has sizes `#x.1 = a` and `#(S \ x.1) = b`. -/
lemma card_powersetCard_eq_choose_add
    {α : Type*} [DecidableEq α] {S : Finset α} {a b : ℕ} (hS : #S = a + b) :
    Fintype.card (S.powersetCard a) = (a + b).choose a ∧
      ∀ x : S.powersetCard a, #x.val = a ∧ #(S \ x.val) = b := by
  refine ⟨by rw [Fintype.card_coe, Finset.card_powersetCard, hS], fun x ↦ ?_⟩
  have hx := Finset.mem_powersetCard.1 x.property
  refine ⟨hx.2, ?_⟩
  rw [Finset.card_sdiff_of_subset hx.1, hS, hx.2, Nat.add_sub_cancel_left]

/-- **Complementary Sharpness of Bollobás's Set-Pairs Inequality**: when `#S = a + b`, the
complementary family `(x.1, S \ x.1)` indexed by `x : S.powersetCard a` attains exact equality
`∑ x : S.powersetCard a, (((#x.1 + #(S \ x.1)).choose #x.1 : 𝕜)⁻¹) = 1` in every strictly ordered
semifield `𝕜`. -/
theorem sum_inv_choose_add_powersetCard_sdiff_eq_one
    {α 𝕜 : Type*} [DecidableEq α] [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {S : Finset α} {a b : ℕ} (hS : #S = a + b) :
    ∑ x : S.powersetCard a, (((#x.val + #(S \ x.val)).choose #x.val : 𝕜)⁻¹) = 1 := by
  obtain ⟨hcard, hsizes⟩ := card_powersetCard_eq_choose_add hS
  have hpos : (((a + b).choose a : 𝕜)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_add_pos a b).ne'
  calc
    ∑ x : S.powersetCard a, (((#x.val + #(S \ x.val)).choose #x.val : 𝕜)⁻¹)
        = ∑ _x : S.powersetCard a, (((a + b).choose a : 𝕜)⁻¹) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [(hsizes x).1, (hsizes x).2]
    _ = (Fintype.card (S.powersetCard a) : 𝕜) * (((a + b).choose a : 𝕜)⁻¹) := by
          simp
    _ = ((a + b).choose a : 𝕜) * (((a + b).choose a : 𝕜)⁻¹) := by
          rw [hcard]
    _ = 1 := mul_inv_cancel₀ hpos

end LYMAndSharpness

end Finset

section Witnesses

/-- Nontrivial positive and negative witness for `PaperLib.Numbering.SeparatesPair` on `Fin 2`. -/
theorem Numbering.exists_separatesPair_and_not_separatesPair :
    Nontrivial (Fin 2) ∧
      (∃ f : _root_.Numbering (Fin 2), Numbering.SeparatesPair f {0} {1}) ∧
      (∃ g : _root_.Numbering (Fin 2), ¬ Numbering.SeparatesPair g {0} {1}) := by
  refine ⟨inferInstance, ⟨Equiv.refl (Fin 2), ?_⟩, ⟨Equiv.swap 0 1, ?_⟩⟩
  · intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    decide
  · intro hg
    have hlt := hg (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 1)
    revert hlt
    decide

/-- Nontrivial positive witness for `PaperLib.Finset.IsCrossDisjointPairs` on the infinite ground
type `ℤ`. -/
theorem Finset.exists_isCrossDisjointPairs_int :
    Nontrivial ℤ ∧
      ∃ A B : Fin 2 → Finset ℤ, Finset.IsCrossDisjointPairs A B := by
  refine ⟨inferInstance, fun i ↦ if i = 0 then {0} else {1},
    fun i ↦ if i = 0 then {1} else {0}, by decide, ?_⟩
  intro i j hij
  revert i j hij
  decide

/-- Nontrivial negative witness for `PaperLib.Finset.IsCrossDisjointPairs` on `ℤ`. -/
theorem Finset.exists_not_isCrossDisjointPairs_int :
    Nontrivial ℤ ∧
      ∃ A B : Fin 2 → Finset ℤ, ¬ Finset.IsCrossDisjointPairs A B := by
  refine ⟨inferInstance, fun _ ↦ {0}, fun _ ↦ {0}, ?_⟩
  intro h
  exact (Finset.singleton_nonempty (0 : ℤ)).ne_empty
    ((Finset.disjoint_self_iff_empty {0}).1 (h.disjoint 0))

/-- Cyclic 3-pair witness on `Fin 3`: the pairs `({0}, {1})`, `({1}, {2})`, `({2}, {0})` are each
disjoint of sizes `a = b = 1` and satisfy the weak symmetric disjunctive cross-intersection
condition `¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)` for all `i ≠ j`, yet have
`3 > (1 + 1).choose 1 = 2` pairs and fail `IsCrossDisjointPairs`. -/
theorem Finset.exists_disjunctive_not_isCrossDisjointPairs_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 3 → Finset (Fin 3),
        (∀ i, Disjoint (A i) (B i)) ∧
        (∀ i, #(A i) = 1 ∧ #(B i) = 1) ∧
        (Pairwise fun i j ↦ ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)) ∧
        ¬ Finset.IsCrossDisjointPairs A B ∧
        (1 + 1).choose 1 < Fintype.card (Fin 3) := by
  refine ⟨inferInstance, fun i ↦ {i}, fun i ↦ {i + 1},
    by decide, by decide, ?_, ?_, by decide⟩
  · intro i j hij
    revert i j hij
    decide
  · intro h
    have h01 : ¬ Disjoint ({0} : Finset (Fin 3)) {1 + 1} :=
      h.not_disjoint (by decide : (0 : Fin 3) ≠ 1)
    revert h01
    decide

end Witnesses

end PaperLib
