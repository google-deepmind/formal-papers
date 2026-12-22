module

public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Hausdorff's Independent Family Theorem

This module formalizes independent families of subsets of full cardinality and proves Hausdorff's
Independent Family Theorem in $\mathrm{ZFC}$ (Jech, *Set Theory*, Lemma 7.7):

1. **Full-cardinality independent families**: a collection
   $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ is independent (`Set.IsIndependentFamily ℱ`) if for
   all disjoint finite subfamilies $A, B \subseteq \mathcal{F}$, the elementary Boolean combination
   $\bigl(\bigcap_{X \in A} X\bigr) \cap \bigl(\bigcap_{Y \in B} Y^c\bigr)$ has cardinality
   $\#\alpha$. We provide unfolding lemmas (`Set.isIndependentFamily_def`,
   `Set.isIndependentFamily_iff`), monotonicity (`Set.IsIndependentFamily.mono`), nonemptiness and
   infinitude of finite Boolean combinations, indexed-family characterizations
   (`Set.IsIndependentFamily.card_biInter_compl_of_injective`,
   `Set.isIndependentFamily_range_iff_of_injective`), equivalence invariance
   (`Set.isIndependentFamily_image_equiv_iff`), and positive and negative non-vacuity witnesses on
   $\mathbb{N}$.
2. **Hausdorff's Independent Family Theorem**: for every infinite type $\alpha$, there exists an
   independent family $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ of cardinality $2^{\#\alpha}$
   (`Set.exists_isIndependentFamily_card_two_pow`), with the cardinal specialization on
   `κ.ord.ToType` for every infinite cardinal $\kappa \ge \aleph_0$
   (`Cardinal.exists_isIndependentFamily_card_two_pow`).

## Main declarations

- `Set.IsIndependentFamily`, `Set.isIndependentFamily_def`, `Set.isIndependentFamily_iff`
- `Set.IsIndependentFamily.mono`, `Set.IsIndependentFamily.nonempty_inter_compl`,
  `Set.IsIndependentFamily.infinite_inter_compl`,
  `Set.IsIndependentFamily.card_biInter_compl_of_injective`,
  `Set.isIndependentFamily_range_iff_of_injective`, `Set.isIndependentFamily_image_equiv_iff`
- `Set.isIndependentFamily_empty`, `Set.isIndependentFamily_singleton_even_nat`,
  `Set.not_isIndependentFamily_of_univ_mem`, `Set.not_isIndependentFamily_of_empty_mem`,
  `Set.not_isIndependentFamily_singleton_univ_nat`
- `Set.exists_isIndependentFamily_card_two_pow`, `Cardinal.exists_isIndependentFamily_card_two_pow`
-/

@[expose] public section

open Function Set
open scoped Cardinal

universe u

namespace Set

section Definitions

variable {α : Type u}

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ is *independent* (of full cardinality) if
for all disjoint finite subfamilies $A, B \subseteq \mathcal{F}$, the Boolean intersection
$\bigl(\bigcap_{X \in A} X\bigr) \cap \bigl(\bigcap_{Y \in B} Y^c\bigr)$ has cardinality
$\#\alpha$. -/
def IsIndependentFamily (ℱ : Set (Set α)) : Prop :=
  ∀ A B : Finset (Set α), (A : Set (Set α)) ⊆ ℱ → (B : Set (Set α)) ⊆ ℱ → Disjoint A B →
    #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set α) = #α

/-- Definitional unfolding of `Set.IsIndependentFamily`. -/
theorem isIndependentFamily_def (ℱ : Set (Set α)) :
    IsIndependentFamily ℱ =
      (∀ A B : Finset (Set α), (A : Set (Set α)) ⊆ ℱ → (B : Set (Set α)) ⊆ ℱ → Disjoint A B →
        #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set α) = #α) :=
  rfl

/-- Logical equivalence unfolding `Set.IsIndependentFamily`. -/
@[simp, grind =]
theorem isIndependentFamily_iff {ℱ : Set (Set α)} :
    IsIndependentFamily ℱ ↔
      ∀ A B : Finset (Set α), (A : Set (Set α)) ⊆ ℱ → (B : Set (Set α)) ⊆ ℱ → Disjoint A B →
        #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set α) = #α :=
  Iff.rfl

/-- Independence is downward closed under inclusion of families. -/
theorem IsIndependentFamily.mono {ℱ₁ ℱ₂ : Set (Set α)} (hℱ₂ : IsIndependentFamily ℱ₂)
    (hsub : ℱ₁ ⊆ ℱ₂) : IsIndependentFamily ℱ₁ :=
  fun A B hA hB hdisj ↦ hℱ₂ A B (hA.trans hsub) (hB.trans hsub) hdisj

/-- On a nonempty type, every disjoint finite Boolean combination from an independent family is
nonempty. -/
theorem IsIndependentFamily.nonempty_inter_compl [Nonempty α] {ℱ : Set (Set α)}
    (hℱ : IsIndependentFamily ℱ) {A B : Finset (Set α)} (hA : (A : Set (Set α)) ⊆ ℱ)
    (hB : (B : Set (Set α)) ⊆ ℱ) (hdisj : Disjoint A B) :
    ((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ)).Nonempty := by
  have hne : #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set α) ≠ 0 := by
    rw [hℱ A B hA hB hdisj]
    exact Cardinal.mk_ne_zero α
  exact Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne)

/-- On an infinite type, every disjoint finite Boolean combination from an independent family is
infinite. -/
theorem IsIndependentFamily.infinite_inter_compl [Infinite α] {ℱ : Set (Set α)}
    (hℱ : IsIndependentFamily ℱ) {A B : Finset (Set α)} (hA : (A : Set (Set α)) ⊆ ℱ)
    (hB : (B : Set (Set α)) ⊆ ℱ) (hdisj : Disjoint A B) :
    ((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ)).Infinite := by
  have hle : ℵ₀ ≤ #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set α) := by
    rw [hℱ A B hA hB hdisj]
    exact Cardinal.infinite_iff.mp ‹Infinite α›
  exact Set.infinite_coe_iff.mp (Cardinal.infinite_iff.mpr hle)

/-- Indexed-family form of independence: if `f : ι → Set α` is injective with range contained in an
independent family `ℱ`, then every disjoint pair of finite index sets `I, J : Finset ι` produces a
Boolean combination of cardinality `#α`. -/
theorem IsIndependentFamily.card_biInter_compl_of_injective {ι : Type*} {f : ι → Set α}
    (hf : Injective f) {ℱ : Set (Set α)} (hℱ : IsIndependentFamily ℱ) (hmem : range f ⊆ ℱ)
    {I J : Finset ι} (hdisj : Disjoint I J) :
    #((⋂ i ∈ I, f i) ∩ (⋂ j ∈ J, (f j)ᶜ) : Set α) = #α := by
  let A : Finset (Set α) := I.map ⟨f, hf⟩
  let B : Finset (Set α) := J.map ⟨f, hf⟩
  have hA : (A : Set (Set α)) ⊆ ℱ := by
    intro X hX
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hX) with ⟨i, -, rfl⟩
    exact hmem (mem_range_self i)
  have hB : (B : Set (Set α)) ⊆ ℱ := by
    intro Y hY
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hY) with ⟨j, -, rfl⟩
    exact hmem (mem_range_self j)
  have hAB : Disjoint A B := (Finset.disjoint_map ⟨f, hf⟩).mpr hdisj
  have heq : (⋂ i ∈ I, f i) ∩ (⋂ j ∈ J, (f j)ᶜ) = (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) := by
    ext x
    simp [A, B]
  rw [heq]
  exact hℱ A B hA hB hAB

/-- Characterization of independence for the range of an injective family `f : ι → Set α` directly
in terms of disjoint finite subsets of the index type `ι`. -/
theorem isIndependentFamily_range_iff_of_injective {ι : Type*} {f : ι → Set α} (hf : Injective f) :
    IsIndependentFamily (range f) ↔
      ∀ I J : Finset ι, Disjoint I J →
        #((⋂ i ∈ I, f i) ∩ (⋂ j ∈ J, (f j)ᶜ) : Set α) = #α := by
  refine ⟨fun h I J hdisj ↦ h.card_biInter_compl_of_injective hf subset_rfl hdisj, ?_⟩
  classical
  intro h A B hA hB hdisj
  choose gA hgA using fun X : A ↦ hA X.property
  choose gB hgB using fun Y : B ↦ hB Y.property
  have hgA_inj : Injective gA := fun X₁ X₂ hX ↦
    Subtype.ext (by rw [← hgA X₁, ← hgA X₂, hX])
  have hgB_inj : Injective gB := fun Y₁ Y₂ hY ↦
    Subtype.ext (by rw [← hgB Y₁, ← hgB Y₂, hY])
  let I : Finset ι := A.attach.map ⟨gA, hgA_inj⟩
  let J : Finset ι := B.attach.map ⟨gB, hgB_inj⟩
  have hIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hiI hiJ
    rcases Finset.mem_map.mp hiI with ⟨X, -, rfl⟩
    rcases Finset.mem_map.mp hiJ with ⟨Y, -, hXY⟩
    have hXeqY : X.val = Y.val := by
      rw [← hgA X, ← hgB Y]
      exact congrArg f hXY.symm
    exact Finset.disjoint_left.mp hdisj X.property (hXeqY ▸ Y.property)
  have heq : (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) = (⋂ i ∈ I, f i) ∩ (⋂ j ∈ J, (f j)ᶜ) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rcases Finset.mem_map.mp hi with ⟨X, -, rfl⟩
        simpa [hgA X] using hxA X.val X.property
      · rcases Finset.mem_map.mp hj with ⟨Y, -, rfl⟩
        simpa [hgB Y] using hxB Y.val Y.property
    · rintro ⟨hxI, hxJ⟩
      refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
      · have hi : gA ⟨X, hX⟩ ∈ I :=
          Finset.mem_map.mpr ⟨⟨X, hX⟩, Finset.mem_attach _ _, rfl⟩
        simpa [hgA ⟨X, hX⟩] using hxI (gA ⟨X, hX⟩) hi
      · have hj : gB ⟨Y, hY⟩ ∈ J :=
          Finset.mem_map.mpr ⟨⟨Y, hY⟩, Finset.mem_attach _ _, rfl⟩
        simpa [hgB ⟨Y, hY⟩] using hxJ (gB ⟨Y, hY⟩) hj
  rw [heq]
  exact h I J hIJ

private lemma isIndependentFamily_image_equiv {β : Type u} (e : α ≃ β) {ℱ : Set (Set α)}
    (hℱ : IsIndependentFamily ℱ) :
    IsIndependentFamily ((fun X ↦ e '' X) '' ℱ) := by
  let pre : Set β ↪ Set α := ⟨fun Y ↦ e ⁻¹' Y, e.surjective.preimage_injective⟩
  intro A B hA hB hdisj
  let A' : Finset (Set α) := A.map pre
  let B' : Finset (Set α) := B.map pre
  have hA' : (A' : Set (Set α)) ⊆ ℱ := by
    intro X hX
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hX) with ⟨Y, hY, rfl⟩
    rcases hA hY with ⟨X₀, hX₀, rfl⟩
    simpa [pre, e.preimage_image] using hX₀
  have hB' : (B' : Set (Set α)) ⊆ ℱ := by
    intro X hX
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hX) with ⟨Y, hY, rfl⟩
    rcases hB hY with ⟨X₀, hX₀, rfl⟩
    simpa [pre, e.preimage_image] using hX₀
  have hpre : e ⁻¹' ((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ)) = (⋂ X ∈ A', X) ∩ (⋂ Y ∈ B', Yᶜ) := by
    ext x
    simp [A', B', pre]
  have hcard_eq : #((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set β) =
      #(e ⁻¹' ((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ)) : Set α) := by
    refine Cardinal.mk_congr
      { toFun := fun y ↦ ⟨e.symm y.val, by simpa only [mem_preimage,
        e.apply_symm_apply] using y.property⟩
        invFun := fun x ↦ ⟨e x.val, x.property⟩
        left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
        right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val) }
  rw [hcard_eq, hpre, hℱ A' B' hA' hB' ((Finset.disjoint_map pre).mpr hdisj), Cardinal.mk_congr e]

/-- Independence of a set family is invariant under transporting sets along a bijection
`e : α ≃ β`. -/
theorem isIndependentFamily_image_equiv_iff {β : Type u} (e : α ≃ β) (ℱ : Set (Set α)) :
    IsIndependentFamily ((fun X ↦ e '' X) '' ℱ) ↔ IsIndependentFamily ℱ := by
  refine ⟨fun h ↦ ?_, isIndependentFamily_image_equiv e⟩
  have hback : ((fun Y ↦ e.symm '' Y) '' ((fun X ↦ e '' X) '' ℱ)) = ℱ := by
    ext X
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨X₀, hX₀, rfl⟩, rfl⟩
      simpa [← image_comp] using hX₀
    · intro hX
      exact ⟨e '' X, ⟨X, hX, rfl⟩, by simp [← image_comp]⟩
  rw [← hback]
  exact isIndependentFamily_image_equiv e.symm h

end Definitions

/-! ### Positive and negative non-vacuity witnesses -/

section Witnesses

/-- The empty family of subsets of any type $\alpha$ is vacuously independent. -/
theorem isIndependentFamily_empty (α : Type u) : IsIndependentFamily (∅ : Set (Set α)) := by
  intro A B hA hB _
  have hA0 : A = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hA)
  have hB0 : B = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hB)
  subst hA0
  subst hB0
  simp

/-- Concrete nonempty positive witness on $\mathbb{N}$: the singleton family consisting of the even
natural numbers is independent. -/
theorem isIndependentFamily_singleton_even_nat :
    IsIndependentFamily ({{n : ℕ | n % 2 = 0}} : Set (Set ℕ)) := by
  let E : Set ℕ := {n : ℕ | n % 2 = 0}
  have hE_card : #(E : Set ℕ) = #ℕ := by
    refine le_antisymm (Cardinal.mk_set_le E) ?_
    let f : ℕ → E := fun n ↦ ⟨2 * n, by simp [E]⟩
    have hf : Injective f := fun m n h ↦ by
      have h' : 2 * m = 2 * n := congrArg Subtype.val h
      omega
    exact Cardinal.mk_le_of_injective hf
  have hEc_card : #(Eᶜ : Set ℕ) = #ℕ := by
    refine le_antisymm (Cardinal.mk_set_le Eᶜ) ?_
    let f : ℕ → (Eᶜ : Set ℕ) := fun n ↦ ⟨2 * n + 1, by simp [E]⟩
    have hf : Injective f := fun m n h ↦ by
      have h' : 2 * m + 1 = 2 * n + 1 := congrArg Subtype.val h
      omega
    exact Cardinal.mk_le_of_injective hf
  intro A B hA hB hdisj
  have hA_cases : A = ∅ ∨ A = {E} := by
    by_cases hEA : E ∈ A
    · right
      ext X
      simp only [Finset.mem_singleton]
      exact ⟨fun hX ↦ mem_singleton_iff.mp (hA hX), fun hX ↦ hX ▸ hEA⟩
    · left
      ext X
      simp only [Finset.notMem_empty, iff_false]
      intro hX
      have hXE : X = E := mem_singleton_iff.mp (hA hX)
      exact hEA (hXE ▸ hX)
  have hB_cases : B = ∅ ∨ B = {E} := by
    by_cases hEB : E ∈ B
    · right
      ext Y
      simp only [Finset.mem_singleton]
      exact ⟨fun hY ↦ mem_singleton_iff.mp (hB hY), fun hY ↦ hY ▸ hEB⟩
    · left
      ext Y
      simp only [Finset.notMem_empty, iff_false]
      intro hY
      have hYE : Y = E := mem_singleton_iff.mp (hB hY)
      exact hEB (hYE ▸ hY)
  rcases hA_cases with rfl | rfl <;> rcases hB_cases with rfl | rfl
  · simp
  · simpa using hEc_card
  · simpa using hE_card
  · exact (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self E)
      (Finset.mem_singleton_self E)).elim

/-- On a nonempty type, no independent family can contain `Set.univ`. -/
theorem not_isIndependentFamily_of_univ_mem {α : Type u} [Nonempty α] {ℱ : Set (Set α)}
    (huniv : Set.univ ∈ ℱ) : ¬ IsIndependentFamily ℱ := by
  intro hℱ
  have hcard := hℱ ∅ {Set.univ} (by simp) (by simpa using huniv) (Finset.disjoint_empty_left _)
  have hzero : #((⋂ X ∈ (∅ : Finset (Set α)), X) ∩ (⋂ Y ∈ ({Set.univ} : Finset (Set α)), Yᶜ) :
      Set α) = 0 := by
    simp
  rw [hzero] at hcard
  exact Cardinal.mk_ne_zero α hcard.symm

/-- On a nonempty type, no independent family can contain `∅`. -/
theorem not_isIndependentFamily_of_empty_mem {α : Type u} [Nonempty α] {ℱ : Set (Set α)}
    (hempty : ∅ ∈ ℱ) : ¬ IsIndependentFamily ℱ := by
  intro hℱ
  have hcard := hℱ {∅} ∅ (by simpa using hempty) (by simp) (Finset.disjoint_empty_right _)
  have hzero : #((⋂ X ∈ ({∅} : Finset (Set α)), X) ∩ (⋂ Y ∈ (∅ : Finset (Set α)), Yᶜ) :
      Set α) = 0 := by
    simp
  rw [hzero] at hcard
  exact Cardinal.mk_ne_zero α hcard.symm

/-- Concrete negative non-tautology witness on $\mathbb{N}$: `{Set.univ}` is not an independent
family because `Set.univᶜ = ∅` has cardinality $0 \ne \aleph_0$. -/
theorem not_isIndependentFamily_singleton_univ_nat :
    ¬ IsIndependentFamily ({Set.univ} : Set (Set ℕ)) :=
  not_isIndependentFamily_of_univ_mem (mem_singleton Set.univ)

end Witnesses

/-! ### Hausdorff's Independent Family Theorem -/

section Hausdorff

private lemma exists_finset_sep_of_finset_set {α : Type u} (S : Finset (Set α)) :
    ∃ F₀ : Finset α, ∀ X ∈ S, ∀ Y ∈ S,
      X ∩ (F₀ : Set α) = Y ∩ (F₀ : Set α) → X = Y := by
  classical
  refine Finset.induction_on S ⟨∅, by simp⟩ fun X T hXT ⟨F₀, hF₀⟩ ↦ ?_
  have hdiff : ∀ Y : T, ∃ a : α, ¬ (a ∈ X ↔ a ∈ Y.val) := fun Y ↦ by
    by_contra! hall
    exact hXT ((Set.ext hall) ▸ Y.property)
  choose witness hwitness using hdiff
  let F₁ : Finset α := F₀ ∪ Finset.univ.image witness
  refine ⟨F₁, fun A hA B hB hAB ↦ ?_⟩
  have hmem_iff : ∀ a ∈ F₁, a ∈ A ↔ a ∈ B := fun a ha ↦ by
    have h := congrArg (a ∈ ·) hAB
    simpa only [eq_iff_iff, mem_inter_iff, Finset.mem_coe, ha, and_true] using h
  rcases Finset.mem_insert.mp hA with rfl | hAT <;>
    rcases Finset.mem_insert.mp hB with rfl | hBT
  · rfl
  · exact (hwitness ⟨B, hBT⟩ (hmem_iff _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).elim
  · exact (hwitness ⟨A, hAT⟩ (hmem_iff _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).symm).elim
  · refine hF₀ A hAT B hBT (Set.ext fun a ↦ ?_)
    simp only [mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨haA, haF⟩ ↦ ⟨(hmem_iff a (Finset.mem_union_left _ haF)).mp haA, haF⟩,
      fun ⟨haB, haF⟩ ↦ ⟨(hmem_iff a (Finset.mem_union_left _ haF)).mpr haB, haF⟩⟩

private lemma mk_compl_finset_eq_of_infinite {α : Type u} [Infinite α] (F : Finset α) :
    #((F : Set α)ᶜ : Set α) = #α := by
  classical
  refine le_antisymm (Cardinal.mk_set_le _) ?_
  by_contra! hlt
  have hF_lt : #(F : Set α) < #α := by
    have hF_fin : #(F : Set α) < ℵ₀ := Cardinal.mk_lt_aleph0_iff.mpr F.finite_toSet
    exact hF_fin.trans_le (Cardinal.infinite_iff.mp ‹Infinite α›)
  have hsum : #(F : Set α) + #((F : Set α)ᶜ : Set α) = #α := by
    simpa [Cardinal.mk_sum] using Cardinal.mk_congr (Equiv.Set.sumCompl (F : Set α))
  exact (Cardinal.add_lt_of_lt (Cardinal.infinite_iff.mp ‹Infinite α›) hF_lt hlt).ne hsum

/-- **Hausdorff's Independent Family Theorem**: on every infinite type $\alpha$, there exists a
full-cardinality independent family $\mathcal{F} \subseteq \mathcal{P}(\alpha)$ with
$\#\mathcal{F} = 2^{\#\alpha}$. -/
theorem exists_isIndependentFamily_card_two_pow (α : Type u) [Infinite α] :
    ∃ ℱ : Set (Set α), IsIndependentFamily ℱ ∧ #ℱ = 2 ^ #α := by
  classical
  let P : Type u := { p : Finset α × Finset (Finset α) // ∀ S ∈ p.2, S ⊆ p.1 }
  have hP_card : #P = #α := by
    refine le_antisymm ?_ ?_
    · have hpair : #(Finset α × Finset (Finset α)) = #α := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
          Cardinal.mk_finset_of_infinite (Finset α), Cardinal.mk_finset_of_infinite α,
          Cardinal.mul_eq_self (Cardinal.infinite_iff.mp ‹Infinite α›)]
      exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq hpair
    · let ι : α → P := fun a ↦ ⟨({a}, ∅), by simp⟩
      have hι : Injective ι := fun a b hab ↦
        Finset.singleton_injective (congrArg (fun p : P ↦ p.val.1) hab)
      exact Cardinal.mk_le_of_injective hι
  let e : P ≃ α := Classical.choice (Cardinal.eq.mp hP_card)
  let I : Set α → Set P := fun X ↦ { p : P | p.val.1.filter (· ∈ X) ∈ p.val.2 }
  have hI_inj : Injective I := by
    have hsub : ∀ {X Y : Set α}, I X = I Y → X ⊆ Y := by
      intro X Y hXY a haX
      let p : P := ⟨({a}, {{a}}), by simp⟩
      have hpX : p ∈ I X := by
        change ({a} : Finset α).filter (· ∈ X) ∈ ({({a} : Finset α)} : Finset (Finset α))
        simp [haX]
      have hpY : p ∈ I Y := hXY ▸ hpX
      change ({a} : Finset α).filter (· ∈ Y) ∈ ({({a} : Finset α)} : Finset (Finset α)) at hpY
      by_contra haY
      have hfilt : ({a} : Finset α).filter (· ∈ Y) = ∅ := by simp [haY]
      rw [hfilt, Finset.mem_singleton] at hpY
      exact (Finset.singleton_nonempty a).ne_empty hpY.symm
    exact fun X Y hXY ↦ Subset.antisymm (hsub hXY) (hsub hXY.symm)
  have hI_indep : IsIndependentFamily (range I) := by
    rw [isIndependentFamily_range_iff_of_injective hI_inj]
    intro A B hdisj
    refine le_antisymm (Cardinal.mk_subtype_le _) ?_
    obtain ⟨F₀, hF₀⟩ := exists_finset_sep_of_finset_set (A ∪ B)
    let pOf : {a : α // a ∉ F₀} → P := fun a ↦
      ⟨(insert a.val F₀, A.image (fun X ↦ (insert a.val F₀).filter (· ∈ X))), by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨X, -, rfl⟩
        exact Finset.filter_subset _ _⟩
    have hpOf_mem : ∀ a : {a : α // a ∉ F₀},
        pOf a ∈ (⋂ X ∈ A, I X) ∩ (⋂ Y ∈ B, (I Y)ᶜ) := by
      intro a
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
      refine ⟨fun X hX ↦ ?_, fun Y hY hmem ↦ ?_⟩
      · exact Finset.mem_image_of_mem (fun Z ↦ (insert a.val F₀).filter (· ∈ Z)) hX
      · rcases Finset.mem_image.mp hmem with ⟨X, hX, hfilt⟩
        have hsep : X ∩ (F₀ : Set α) = Y ∩ (F₀ : Set α) := by
          ext z
          simp only [mem_inter_iff, Finset.mem_coe]
          refine ⟨fun ⟨hzX, hzF⟩ ↦ ⟨?_, hzF⟩, fun ⟨hzY, hzF⟩ ↦ ⟨?_, hzF⟩⟩
          · have hz : z ∈ (insert a.val F₀).filter (· ∈ X) :=
              Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hzF, hzX⟩
            rw [hfilt] at hz
            exact (Finset.mem_filter.mp hz).2
          · have hz : z ∈ (insert a.val F₀).filter (· ∈ Y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hzF, hzY⟩
            rw [← hfilt] at hz
            exact (Finset.mem_filter.mp hz).2
        have hXY : X = Y := hF₀ X (Finset.mem_union_left _ hX) Y (Finset.mem_union_right _ hY) hsep
        exact Finset.disjoint_left.mp hdisj hX (hXY ▸ hY)
    let f : {a : α // a ∉ F₀} → ((⋂ X ∈ A, I X) ∩ (⋂ Y ∈ B, (I Y)ᶜ) : Set P) :=
      fun a ↦ ⟨pOf a, hpOf_mem a⟩
    have hf_inj : Injective f := by
      intro a b hab
      have hF : insert a.val F₀ = insert b.val F₀ := congrArg (fun x ↦ x.val.val.1) hab
      have ha_mem : a.val ∈ insert b.val F₀ := hF ▸ Finset.mem_insert_self a.val F₀
      rcases Finset.mem_insert.mp ha_mem with h | haF₀
      · exact Subtype.ext h
      · exact (a.property haF₀).elim
    calc #P = #α := hP_card
      _ = #((F₀ : Set α)ᶜ : Set α) := (mk_compl_finset_eq_of_infinite F₀).symm
      _ ≤ #((⋂ X ∈ A, I X) ∩ (⋂ Y ∈ B, (I Y)ᶜ) : Set P) := Cardinal.mk_le_of_injective hf_inj
  let ℱ : Set (Set α) := (fun S ↦ e '' S) '' range I
  refine ⟨ℱ, (isIndependentFamily_image_equiv_iff e (range I)).mpr hI_indep, ?_⟩
  have hcard1 : #ℱ = #(range I) :=
    Cardinal.mk_image_eq e.injective.image_injective
  have hcard2 : #(range I) = #(Set α) := Cardinal.mk_range_eq I hI_inj
  rw [hcard1, hcard2, Cardinal.mk_set]

end Hausdorff

end Set

namespace Cardinal

/-- **Hausdorff's Independent Family Theorem** (cardinal form): for every infinite cardinal
$\kappa \ge \aleph_0$, there exists an independent family
$\mathcal{F} \subseteq \mathcal{P}(\kappa.\mathrm{ord}.\mathrm{ToType})$ of cardinality
$2^\kappa$. -/
theorem exists_isIndependentFamily_card_two_pow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ ℱ : Set (Set κ.ord.ToType), Set.IsIndependentFamily ℱ ∧ #ℱ = 2 ^ κ := by
  have hinf : Infinite κ.ord.ToType :=
    Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_ord_toType])
  obtain ⟨ℱ, hℱ, hcard⟩ := Set.exists_isIndependentFamily_card_two_pow κ.ord.ToType
  exact ⟨ℱ, hℱ, by rwa [Cardinal.mk_ord_toType] at hcard⟩

end Cardinal
