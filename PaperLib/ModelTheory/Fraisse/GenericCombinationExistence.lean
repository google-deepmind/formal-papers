module

public import PaperLib.ModelTheory.Fraisse.GenericCombination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.ModelTheory.Equivalence
import TauCeti.ModelTheory.BackAndForth.Countable

/-!
# Existence Characterization for Generic Combinations of $\omega$-Categorical Structures

This module proves the Bodirsky–Greiner existence characterization ([BG20], Proposition 1.1) for
generic combinations of countably infinite $\omega$-categorical structures over disjoint countable
relational signatures `L₁` and `L₂`:

1. **Permutation-invariant sufficient condition**:
   `exists_isGenericCombination_of_isPreservedByAllPermutations_left` and
   `exists_isGenericCombination_of_isPreservedByAllPermutations_right`.
2. **No-algebraicity back-and-forth construction**:
   `exists_isGenericCombination_of_hasNoAlgebraicity`, constructing a bijection `π : M₁ ≃ M₂` via a
   countable step-by-step finite-bijection chain meeting every parameter-stabilizer orbit pair.
3. **Full equivalence (`exists_isGenericCombination_iff`)**: two countably infinite
   $\omega$-categorical structures with disjoint countable relational signatures admit a generic
   combination if and only if either both have no algebraicity or one has algebraicity and the
   other is preserved by all permutations.

## Main results

* `PaperLib.ModelTheory.exists_isGenericCombination_of_isPreservedByAllPermutations_left`,
  `PaperLib.ModelTheory.exists_isGenericCombination_of_isPreservedByAllPermutations_right`:
  existence of generic combinations when one factor is preserved by all permutations.
* `PaperLib.ModelTheory.exists_isGenericCombination_of_hasNoAlgebraicity`: existence of generic
  combinations when both factors have no algebraicity.
* `PaperLib.ModelTheory.exists_isGenericCombination_iff`: necessary and sufficient condition for
  the existence of a generic combination.

## References

* M. Bodirsky and J. Greiner, "Complexity of combinations of qualitative constraint satisfaction
  problems", *Logical Methods in Computer Science* 16(1), 2020, Proposition 1.1.
* Manuel Bodirsky, Johannes Greiner, Jakub Rydval, *Tractable Combinations of Temporal CSPs*,
  arXiv:2012.05682 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u₁ v₁ u₂ v₂ w₁ w₂ w w'

namespace PaperLib.ModelTheory

open FirstOrder FirstOrder.Language

section Helpers

private theorem factor_tuple_injective {X : Type*} {n : ℕ} (x : Fin n → X) :
    ∃ (k : ℕ) (p : Fin n → Fin k) (a : Fin k → X),
      Function.Surjective p ∧ Function.Injective a ∧ x = a ∘ p := by
  classical
  let s : Finset X := Finset.univ.image x
  let e : Fin s.card ≃ s := s.equivFin.symm
  let a : Fin s.card → X := fun j => (e j).val
  let p : Fin n → Fin s.card :=
    fun i => e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  refine ⟨s.card, p, a, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).property
    refine ⟨i, ?_⟩
    dsimp [p]
    apply e.injective
    simp [hi]
  · intro j₁ j₂ hj
    exact e.injective (Subtype.ext hj)
  · ext i
    simp [a, p]

private noncomputable def fgEquivRelationalOfInj {L : Language.{u₁, v₁}} [L.IsRelational]
    {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {k : ℕ} (a : Fin k → M) (b : Fin k → N)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hrel : ∀ {r : ℕ} (R : L.Relations r) (xs : Fin r → Fin k),
      Structure.RelMap R (b ∘ xs) ↔ Structure.RelMap R (a ∘ xs)) :
    L.FGEquiv M N := by
  classical
  let domSub : L.Substructure M := Substructure.closure L (Set.range a)
  let codSub : L.Substructure N := Substructure.closure L (Set.range b)
  have hdom : (domSub : Set M) = Set.range a := Substructure.closure_eq_of_isRelational L _
  have hcod : (codSub : Set N) = Set.range b := Substructure.closure_eq_of_isRelational L _
  have hidxA : ∀ x : domSub, ∃ i : Fin k, a i = x.val := fun x => by
    have hx : x.val ∈ (domSub : Set M) := x.property
    rwa [hdom] at hx
  have hidxB : ∀ y : codSub, ∃ i : Fin k, b i = y.val := fun y => by
    have hy : y.val ∈ (codSub : Set N) := y.property
    rwa [hcod] at hy
  let toFun : domSub → codSub := fun x =>
    ⟨b (hidxA x).choose, by change _ ∈ (codSub : Set N); rw [hcod]; exact ⟨_, rfl⟩⟩
  let invFun : codSub → domSub := fun y =>
    ⟨a (hidxB y).choose, by change _ ∈ (domSub : Set M); rw [hdom]; exact ⟨_, rfl⟩⟩
  refine ⟨⟨domSub, codSub, {
    toFun := toFun
    invFun := invFun
    left_inv := fun x => Subtype.ext <| by
      have h1 : (hidxB (toFun x)).choose = (hidxA x).choose :=
        hb (hidxB (toFun x)).choose_spec
      change a (hidxB (toFun x)).choose = x.val
      rw [h1]
      exact (hidxA x).choose_spec
    right_inv := fun y => Subtype.ext <| by
      have h1 : (hidxA (invFun y)).choose = (hidxB y).choose :=
        ha (hidxA (invFun y)).choose_spec
      change b (hidxA (invFun y)).choose = y.val
      rw [h1]
      exact (hidxB y).choose_spec
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun {r} R xs => by
      change Structure.RelMap R (b ∘ fun c => (hidxA (xs c)).choose) ↔
        Structure.RelMap R fun c => (xs c).val
      rw [hrel R fun c => (hidxA (xs c)).choose]
      refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun c => ?_))
      exact (hidxA (xs c)).choose_spec
  }⟩, Substructure.fg_closure (Set.finite_range a)⟩

private theorem mem_fgEquivRelationalOfInj_dom {L : Language.{u₁, v₁}} [L.IsRelational]
    {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {k : ℕ} (a : Fin k → M) (b : Fin k → N)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hrel : ∀ {r : ℕ} (R : L.Relations r) (xs : Fin r → Fin k),
      Structure.RelMap R (b ∘ xs) ↔ Structure.RelMap R (a ∘ xs))
    {m : M} :
    m ∈ (fgEquivRelationalOfInj a b ha hb hrel).val.dom ↔ m ∈ Set.range a := by
  rw [← SetLike.mem_coe]
  change m ∈ (Substructure.closure L (Set.range a) : Set M) ↔ m ∈ Set.range a
  rw [Substructure.closure_eq_of_isRelational L (Set.range a)]

private theorem fgEquivRelationalOfInj_apply {L : Language.{u₁, v₁}} [L.IsRelational]
    {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    {k : ℕ} (a : Fin k → M) (b : Fin k → N)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hrel : ∀ {r : ℕ} (R : L.Relations r) (xs : Fin r → Fin k),
      Structure.RelMap R (b ∘ xs) ↔ Structure.RelMap R (a ∘ xs))
    (i : Fin k) :
    ((fgEquivRelationalOfInj a b ha hb hrel).val.toEquiv
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩).val = b i := by
  classical
  change b _ = b i
  congr 1
  apply ha
  have hdom : (Substructure.closure L (Set.range a) : Set M) = Set.range a :=
    Substructure.closure_eq_of_isRelational L _
  have hmem : a i ∈ (Substructure.closure L (Set.range a) : Set M) :=
    Substructure.subset_closure ⟨i, rfl⟩
  have hidx : ∃ j : Fin k, a j = a i := by rwa [hdom] at hmem
  exact hidx.choose_spec

private theorem snoc_injective {X : Type*} {k : ℕ} {a : Fin k → X} {m : X}
    (ha : Function.Injective a) (hm : m ∉ Set.range a) :
    Function.Injective (Fin.snoc a m) := by
  intro i j hij
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (hm ⟨_, hij.symm⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (hm ⟨_, hij⟩)
  · simp only [Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (ha hij)

private structure FinBij (M₁ : Type w₁) (M₂ : Type w₂) where
  dom : Finset M₁
  cod : Finset M₂
  toEquiv : dom ≃ cod

private noncomputable def finBijInsertPair {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] (g : FinBij M₁ M₂) {m₁ : M₁} {m₂ : M₂}
    (hm₁ : m₁ ∉ g.dom) (hm₂ : m₂ ∉ g.cod) : FinBij M₁ M₂ where
  dom := insert m₁ g.dom
  cod := insert m₂ g.cod
  toEquiv := {
    toFun := fun x =>
      if h : x.val = m₁ then ⟨m₂, Finset.mem_insert_self m₂ g.cod⟩
      else ⟨(g.toEquiv ⟨x.val, Finset.mem_of_mem_insert_of_ne x.property h⟩).val,
        Finset.mem_insert_of_mem (g.toEquiv _).property⟩
    invFun := fun y =>
      if h : y.val = m₂ then ⟨m₁, Finset.mem_insert_self m₁ g.dom⟩
      else ⟨(g.toEquiv.symm ⟨y.val, Finset.mem_of_mem_insert_of_ne y.property h⟩).val,
        Finset.mem_insert_of_mem (g.toEquiv.symm _).property⟩
    left_inv := fun x => Subtype.ext <| by
      by_cases hx : x.val = m₁
      · simp [hx]
      · have hne : (g.toEquiv ⟨x.val, Finset.mem_of_mem_insert_of_ne x.property hx⟩).val ≠ m₂ :=
          fun heq => hm₂ (heq ▸ (g.toEquiv _).property)
        simp [hx, hne]
    right_inv := fun y => Subtype.ext <| by
      by_cases hy : y.val = m₂
      · simp [hy]
      · have hne :
            (g.toEquiv.symm ⟨y.val, Finset.mem_of_mem_insert_of_ne y.property hy⟩).val ≠ m₁ :=
          fun heq => hm₁ (heq ▸ (g.toEquiv.symm _).property)
        simp [hy, hne]
  }

private def FinBij.Le {M₁ : Type w₁} {M₂ : Type w₂} (g₁ g₂ : FinBij M₁ M₂) : Prop :=
  ∃ (hd : g₁.dom ⊆ g₂.dom) (_ : g₁.cod ⊆ g₂.cod),
    ∀ (x : M₁) (hx : x ∈ g₁.dom), (g₂.toEquiv ⟨x, hd hx⟩).val = (g₁.toEquiv ⟨x, hx⟩).val

private theorem FinBij.le_refl {M₁ : Type w₁} {M₂ : Type w₂} (g : FinBij M₁ M₂) : g.Le g :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ _ => rfl⟩

private theorem FinBij.le_trans {M₁ : Type w₁} {M₂ : Type w₂}
    {g₁ g₂ g₃ : FinBij M₁ M₂} (h₁₂ : g₁.Le g₂) (h₂₃ : g₂.Le g₃) : g₁.Le g₃ := by
  rcases h₁₂ with ⟨hd₁, hc₁, he₁⟩
  rcases h₂₃ with ⟨hd₂, hc₂, he₂⟩
  exact ⟨hd₁.trans hd₂, hc₁.trans hc₂, fun x hx => (he₂ x (hd₁ hx)).trans (he₁ x hx)⟩

private theorem finBijInsertPair_spec {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] (g : FinBij M₁ M₂) {m₁ : M₁} {m₂ : M₂}
    (hm₁ : m₁ ∉ g.dom) (hm₂ : m₂ ∉ g.cod) :
    g.Le (finBijInsertPair g hm₁ hm₂) ∧
      ((finBijInsertPair g hm₁ hm₂).toEquiv
        ⟨m₁, Finset.mem_insert_self m₁ g.dom⟩).val = m₂ := by
  refine ⟨⟨Finset.subset_insert _ _, Finset.subset_insert _ _, fun x hx => ?_⟩, ?_⟩
  · have hne : x ≠ m₁ := fun h => hm₁ (h ▸ hx)
    exact congrArg Subtype.val (dite_eq_right hne)
  · exact congrArg Subtype.val (dite_eq_left (rfl : m₁ = m₁))

private noncomputable def finBijInsertDom {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₂] (g : FinBij M₁ M₂) (m₁ : M₁) : FinBij M₁ M₂ := by
  by_cases hm₁ : m₁ ∈ g.dom
  · exact g
  · exact finBijInsertPair g hm₁ (Infinite.exists_notMem_finset g.cod).choose_spec

private theorem finBijInsertDom_mem_and_le {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₂] (g : FinBij M₁ M₂) (m₁ : M₁) :
    m₁ ∈ (finBijInsertDom g m₁).dom ∧ g.Le (finBijInsertDom g m₁) := by
  dsimp [finBijInsertDom]
  split_ifs with hm₁
  · exact ⟨hm₁, FinBij.le_refl g⟩
  · exact ⟨Finset.mem_insert_self m₁ g.dom, (finBijInsertPair_spec g hm₁ _).1⟩

private noncomputable def finBijInsertCod {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₁] (g : FinBij M₁ M₂) (m₂ : M₂) : FinBij M₁ M₂ := by
  by_cases hm₂ : m₂ ∈ g.cod
  · exact g
  · exact finBijInsertPair g (Infinite.exists_notMem_finset g.dom).choose_spec hm₂

private theorem finBijInsertCod_mem_and_le {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₁] (g : FinBij M₁ M₂) (m₂ : M₂) :
    m₂ ∈ (finBijInsertCod g m₂).cod ∧ g.Le (finBijInsertCod g m₂) := by
  dsimp [finBijInsertCod]
  split_ifs with hm₂
  · exact ⟨hm₂, FinBij.le_refl g⟩
  · exact ⟨Finset.mem_insert_self m₂ g.cod, (finBijInsertPair_spec g _ hm₂).1⟩

private noncomputable def finBijInsertList {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₂] : FinBij M₁ M₂ → List M₁ → FinBij M₁ M₂
  | g, [] => g
  | g, x :: xs => finBijInsertList (finBijInsertDom g x) xs

private theorem finBijInsertList_spec {M₁ : Type w₁} {M₂ : Type w₂} [DecidableEq M₁]
    [DecidableEq M₂] [Infinite M₂] (g : FinBij M₁ M₂) (xs : List M₁) :
    g.Le (finBijInsertList g xs) ∧ ∀ x ∈ xs, x ∈ (finBijInsertList g xs).dom := by
  induction xs generalizing g with
  | nil => exact ⟨FinBij.le_refl g, fun _ h => nomatch h⟩
  | cons x xs ih =>
    have h1 := finBijInsertDom_mem_and_le g x
    have h2 := ih (finBijInsertDom g x)
    refine ⟨FinBij.le_trans h1.2 h2.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2.1.1 h1.1
    · exact h2.2 y hy

end Helpers

section Existence

/-- If one of two countably infinite $\omega$-categorical relational structures is preserved by all
permutations, then they have a generic combination. -/
theorem exists_isGenericCombination_of_isPreservedByAllPermutations_left
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational]
    {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    (hperm₁ : IsPreservedByAllPermutations L₁ M₁) :
    ∃ (S : (L₁.sum L₂).Structure M₂), @IsGenericCombination L₁ L₂ M₁ _ M₂ _ M₂ S := by
  have : Countable M₁ := hcat₁.1
  have : Infinite M₁ := hcat₁.2.1
  have : Countable M₂ := hcat₂.1
  have : Infinite M₂ := hcat₂.2.1
  let _ : Encodable M₁ := Encodable.ofCountable M₁
  let _ : Encodable M₂ := Encodable.ofCountable M₂
  let e : M₁ ≃ M₂ := (Denumerable.ofEncodableOfInfinite M₁).eqv.trans
    (Denumerable.ofEncodableOfInfinite M₂).eqv.symm
  let s₁OnM₂ : L₁.Structure M₂ := _root_.Equiv.inducedStructure e
  let S : (L₁.sum L₂).Structure M₂ := @PaperLib.ModelTheory.sumStructure L₁ L₂ M₂ s₁OnM₂ _
  let _ : (L₁.sum L₂).Structure M₂ := S
  have heq_right : rightReduct L₁ L₂ M₂ = ‹L₂.Structure M₂› :=
    @rightReduct_sumStructure L₁ L₂ M₂ s₁OnM₂ _
  let _ : L₁.Structure M₂ := leftReduct L₁ L₂ M₂
  let _ : L₂.Structure M₂ := rightReduct L₁ L₂ M₂
  let iso₁ : @Language.Equiv L₁ M₁ M₂ _ (leftReduct L₁ L₂ M₂) :=
    { toEquiv := e
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => by
        change @Structure.RelMap L₁ M₁ _ _ R (e.symm ∘ (e ∘ xs)) ↔
          @Structure.RelMap L₁ M₁ _ _ R xs
        simp [Function.comp_def] }
  have hperm_M₂ : ∀ σ : M₂ ≃ M₂,
      ∃ g₁ : @Language.Equiv L₁ M₂ M₂ (leftReduct L₁ L₂ M₂) (leftReduct L₁ L₂ M₂),
        ∀ x, g₁ x = σ x := by
    intro σ
    obtain ⟨g, hg⟩ := hperm₁ (e.trans (σ.trans e.symm))
    refine ⟨(iso₁.comp g).comp iso₁.symm, fun x => ?_⟩
    change e (g (e.symm x)) = σ x
    rw [hg]
    simp [e]
  refine ⟨S, ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · exact (iso₁.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mp
      (Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl)
  · rw [heq_right]
    exact Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  · intro k a b ha hb
    classical
    let sA : Finset M₂ := Finset.univ.image a
    let sB : Finset M₂ := Finset.univ.image b
    let A : Set M₂ := (sA : Set M₂)
    let B : Set M₂ := (sB : Set M₂)
    have hmemA : ∀ x : A, ∃ i : Fin k, a i = x.val :=
      fun x => Finset.mem_image.mp x.property |>.imp fun _ h => h.2
    have hmemB : ∀ y : B, ∃ i : Fin k, b i = y.val :=
      fun y => Finset.mem_image.mp y.property |>.imp fun _ h => h.2
    let eFinFun : A → B :=
      fun x => ⟨b (hmemA x).choose, Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
    let eFinInv : B → A :=
      fun y => ⟨a (hmemB y).choose, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    let eFin : A ≃ B :=
      { toFun := eFinFun
        invFun := eFinInv
        left_inv := fun x => Subtype.ext <| by
          have h1 : (hmemB (eFinFun x)).choose = (hmemA x).choose :=
            hb (hmemB (eFinFun x)).choose_spec
          change a (hmemB (eFinFun x)).choose = x.val
          rw [h1]
          exact (hmemA x).choose_spec
        right_inv := fun y => Subtype.ext <| by
          have h1 : (hmemA (eFinInv y)).choose = (hmemB y).choose :=
            ha (hmemA (eFinInv y)).choose_spec
          change b (hmemA (eFinInv y)).choose = y.val
          rw [h1]
          exact (hmemB y).choose_spec }
    have hinfA : Aᶜ.Infinite := sA.finite_toSet.infinite_compl
    have hinfB : Bᶜ.Infinite := sB.finite_toSet.infinite_compl
    have : Infinite (Aᶜ : Set M₂) := hinfA.to_subtype
    have : Infinite (Bᶜ : Set M₂) := hinfB.to_subtype
    let eCompl : (Aᶜ : Set M₂) ≃ (Bᶜ : Set M₂) :=
      (Denumerable.ofEncodableOfInfinite _).eqv.trans
        (Denumerable.ofEncodableOfInfinite _).eqv.symm
    let σ : M₂ ≃ M₂ :=
      (_root_.Equiv.Set.sumCompl A).symm.trans
        ((_root_.Equiv.sumCongr eFin eCompl).trans (_root_.Equiv.Set.sumCompl B))
    obtain ⟨g₁, hg₁⟩ := hperm_M₂ σ
    refine ⟨b, ⟨g₁, funext fun i => ?_⟩,
      ⟨@Language.Equiv.refl L₂ M₂ (rightReduct L₁ L₂ M₂), rfl⟩⟩
    rw [Function.comp_apply, hg₁]
    have hai : a i ∈ A := Finset.mem_image_of_mem a (Finset.mem_univ i)
    dsimp [σ]
    rw [_root_.Equiv.Set.sumCompl_symm_apply_of_mem hai]
    change (eFin ⟨a i, hai⟩).val = b i
    exact congrArg b (ha (hmemA ⟨a i, hai⟩).choose_spec)
  · intro k a _
    ext x
    constructor
    · rintro ⟨_, ⟨g₂, rfl⟩⟩
      obtain ⟨g₁, hg₁⟩ := hperm_M₂ g₂.toEquiv
      exact ⟨equivSumOfReducts g₁ g₂ hg₁, funext fun i => hg₁ (a i)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨equivLeftReduct g, rfl⟩, ⟨equivRightReduct g, rfl⟩⟩

/-- Symmetric version of `exists_isGenericCombination_of_isPreservedByAllPermutations_left`. -/
theorem exists_isGenericCombination_of_isPreservedByAllPermutations_right
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    (hperm₂ : IsPreservedByAllPermutations L₂ M₂) :
    ∃ (S : (L₁.sum L₂).Structure M₁), @IsGenericCombination L₁ L₂ M₁ _ M₂ _ M₁ S := by
  obtain ⟨S', hS'⟩ := exists_isGenericCombination_of_isPreservedByAllPermutations_left
    hcat₂ hcat₁ hperm₂
  let swapS : (L₁.sum L₂).Structure M₁ := {
    funMap := fun f => isEmptyElim f
    RelMap := fun R xs => match R with
      | .inl r₁ => @Structure.RelMap (L₂.sum L₁) M₁ S' _ (.inr r₁) xs
      | .inr r₂ => @Structure.RelMap (L₂.sum L₁) M₁ S' _ (.inl r₂) xs
  }
  let _ : (L₁.sum L₂).Structure M₁ := swapS
  let _ : (L₂.sum L₁).Structure M₁ := S'
  have hl : @leftReduct L₁ L₂ M₁ swapS = @rightReduct L₂ L₁ M₁ S' := by
    ext n f xs
    · exact isEmptyElim f
    · rfl
  have hr : @rightReduct L₁ L₂ M₁ swapS = @leftReduct L₂ L₁ M₁ S' := by
    ext n f xs
    · exact isEmptyElim f
    · rfl
  refine ⟨swapS, ⟨hS'.countable, hS'.nonempty, hl ▸ hS'.models_right, hr ▸ hS'.models_left,
    fun k a b ha hb => ?_, fun k a ha => ?_⟩⟩
  · obtain ⟨c, hc₂, hc₁⟩ := hS'.orbit_inter_nonempty k b a hb ha
    exact ⟨c, hl ▸ hc₁, hr ▸ hc₂⟩
  · rw [hl, hr, Set.inter_comm, hS'.orbit_inter_eq k a ha]
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨{ toEquiv := g.toEquiv
               map_fun' := fun f => isEmptyElim f
               map_rel' := fun R xs => by
                 rcases R with r₂ | r₁
                 · exact g.map_rel (.inr r₂) xs
                 · exact g.map_rel (.inl r₁) xs }, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨{ toEquiv := g.toEquiv
               map_fun' := fun f => isEmptyElim f
               map_rel' := fun R xs => by
                 rcases R with r₁ | r₂
                 · exact g.map_rel (.inr r₁) xs
                 · exact g.map_rel (.inl r₂) xs }, rfl⟩

/-- If both `M₁` and `M₂` are countably infinite $\omega$-categorical relational structures with no
algebraicity over countable signatures, then they admit a generic combination on carrier `M₁`. -/
theorem exists_isGenericCombination_of_hasNoAlgebraicity
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Countable (Σ l, L₁.Relations l)] [Countable (Σ l, L₂.Relations l)]
    {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    (hna₁ : HasNoAlgebraicity L₁ M₁) (hna₂ : HasNoAlgebraicity L₂ M₂) :
    ∃ (S : (L₁.sum L₂).Structure M₁), @IsGenericCombination L₁ L₂ M₁ _ M₂ _ M₁ S := by
  classical
  have : Countable M₁ := hcat₁.1
  have : Infinite M₁ := hcat₁.2.1
  have : Countable M₂ := hcat₂.1
  have : Infinite M₂ := hcat₂.2.1
  let Task := M₁ ⊕ M₂ ⊕ (Σ k : ℕ, (Fin k → M₁) × M₁ × M₂)
  let _ : Encodable Task := Encodable.ofCountable Task
  let stepBij : ℕ → FinBij M₁ M₂ → FinBij M₁ M₂ := fun s g =>
    match Encodable.decode (α := Task) s with
    | none => g
    | some (.inl m₁) => finBijInsertDom g m₁
    | some (.inr (.inl m₂)) => finBijInsertCod g m₂
    | some (.inr (.inr ⟨k, c, u₁, u₂⟩)) =>
      let g' := finBijInsertList g (List.ofFn c)
      let hc_dom : ∀ i : Fin k, c i ∈ g'.dom := fun i =>
        (finBijInsertList_spec g (List.ofFn c)).2 (c i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      let c₂ : Fin k → M₂ := fun i => (g'.toEquiv ⟨c i, hc_dom i⟩).val
      if hc : Function.Injective c ∧ u₁ ∉ Set.range c ∧ u₂ ∉ Set.range c₂ then
        let O₁ := {y : M₁ | ∃ h₁ : M₁ ≃[L₁] M₁, h₁ ∘ c = c ∧ h₁ u₁ = y}
        let O₂ := {z : M₂ | ∃ h₂ : M₂ ≃[L₂] M₂, h₂ ∘ c₂ = c₂ ∧ h₂ u₂ = z}
        have hO₁ : O₁.Infinite := hna₁.infinite_stabilizer_orbit hcat₁ c hc.2.1
        have hO₂ : O₂.Infinite := hna₂.infinite_stabilizer_orbit hcat₂ c₂ hc.2.2
        have hex₁ : (O₁ \ (g'.dom : Set M₁)).Nonempty :=
          (hO₁.sdiff g'.dom.finite_toSet).nonempty
        have hex₂ : (O₂ \ (g'.cod : Set M₂)).Nonempty :=
          (hO₂.sdiff g'.cod.finite_toSet).nonempty
        finBijInsertPair g' hex₁.some_mem.2 hex₂.some_mem.2
      else g'
  let chain : ℕ → FinBij M₁ M₂ :=
    Nat.rec ⟨∅, ∅, _root_.Equiv.equivOfIsEmpty _ _⟩ stepBij
  have hchain_step : ∀ s : ℕ, (chain s).Le (chain (s + 1)) := by
    intro s
    change (chain s).Le (stepBij s (chain s))
    dsimp only [stepBij]
    cases hd : Encodable.decode (α := Task) s with
    | none => exact FinBij.le_refl _
    | some t =>
      rcases t with m₁ | m₂ | ⟨k, c, u₁, u₂⟩
      · exact (finBijInsertDom_mem_and_le _ m₁).2
      · exact (finBijInsertCod_mem_and_le _ m₂).2
      · dsimp only
        have hlist := (finBijInsertList_spec (chain s) (List.ofFn c)).1
        split_ifs with hc
        · exact FinBij.le_trans hlist (finBijInsertPair_spec _ _ _).1
        · exact hlist
  have hchain_le : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → (chain s₁).Le (chain s₂) := by
    intro s₁ s₂ hle
    induction s₂, hle using Nat.le_induction with
    | base => exact FinBij.le_refl _
    | succ s₂ _ ih => exact FinBij.le_trans ih (hchain_step s₂)
  have hdom_all : ∀ m₁ : M₁, ∃ s : ℕ, m₁ ∈ (chain s).dom := by
    intro m₁
    let s := Encodable.encode (Sum.inl m₁ : Task)
    refine ⟨s + 1, ?_⟩
    change m₁ ∈ (stepBij s (chain s)).dom
    simp only [stepBij, s, Encodable.encodek]
    exact (finBijInsertDom_mem_and_le (chain s) m₁).1
  have hcod_all : ∀ m₂ : M₂, ∃ s : ℕ, m₂ ∈ (chain s).cod := by
    intro m₂
    let s := Encodable.encode (Sum.inr (Sum.inl m₂) : Task)
    refine ⟨s + 1, ?_⟩
    change m₂ ∈ (stepBij s (chain s)).cod
    simp only [stepBij, s, Encodable.encodek]
    exact (finBijInsertCod_mem_and_le (chain s) m₂).1
  let πFun : M₁ → M₂ := fun x =>
    ((chain (hdom_all x).choose).toEquiv ⟨x, (hdom_all x).choose_spec⟩).val
  have hπ_agree : ∀ (s : ℕ) (x : M₁) (hx : x ∈ (chain s).dom),
      πFun x = ((chain s).toEquiv ⟨x, hx⟩).val := by
    intro s x hx
    dsimp [πFun]
    let s₀ := (hdom_all x).choose
    rcases le_total s s₀ with hle | hle
    · exact (hchain_le hle).2.2 x hx
    · exact ((hchain_le hle).2.2 x (hdom_all x).choose_spec).symm
  let πInv : M₂ → M₁ := fun y =>
    ((chain (hcod_all y).choose).toEquiv.symm ⟨y, (hcod_all y).choose_spec⟩).val
  let π : M₁ ≃ M₂ := {
    toFun := πFun
    invFun := πInv
    left_inv := fun x => by
      let s := max (hdom_all x).choose (hcod_all (πFun x)).choose
      have hx : x ∈ (chain s).dom := (hchain_le (le_max_left _ _)).1 (hdom_all x).choose_spec
      have hπx : πFun x = ((chain s).toEquiv ⟨x, hx⟩).val := hπ_agree s x hx
      dsimp [πInv]
      let s₁ := (hcod_all (πFun x)).choose
      have hs₁ : s₁ ≤ s := le_max_right _ _
      set z := (chain s₁).toEquiv.symm ⟨πFun x, (hcod_all (πFun x)).choose_spec⟩
      have hz_dom : z.val ∈ (chain s).dom := (hchain_le hs₁).1 z.property
      have hz_val : ((chain s).toEquiv ⟨z.val, hz_dom⟩).val = πFun x := by
        rw [(hchain_le hs₁).2.2 z.val z.property]
        exact congrArg Subtype.val ((chain s₁).toEquiv.apply_symm_apply _)
      have hinj := (chain s).toEquiv.injective (Subtype.ext (hz_val.trans hπx))
      exact congrArg Subtype.val hinj
    right_inv := fun y => by
      let s₁ := (hcod_all y).choose
      set z := (chain s₁).toEquiv.symm ⟨y, (hcod_all y).choose_spec⟩
      change πFun z.val = y
      rw [hπ_agree s₁ z.val z.property]
      exact congrArg Subtype.val ((chain s₁).toEquiv.apply_symm_apply _)
  }
  have hπ_ext : ∀ (k : ℕ) (c : Fin k → M₁) (u₁ : M₁) (u₂ : M₂),
      Function.Injective c → u₁ ∉ Set.range c → u₂ ∉ Set.range (π ∘ c) →
        ∃ (y : M₁) (h₁ : M₁ ≃[L₁] M₁) (h₂ : M₂ ≃[L₂] M₂),
          h₁ ∘ c = c ∧ h₁ u₁ = y ∧ h₂ ∘ (π ∘ c) = π ∘ c ∧ h₂ u₂ = π y := by
    intro k c u₁ u₂ hc_inj hu₁ hu₂
    let s := Encodable.encode (Sum.inr (Sum.inr ⟨k, c, u₁, u₂⟩) : Task)
    let g' := finBijInsertList (chain s) (List.ofFn c)
    have hg'_dom : ∀ i : Fin k, c i ∈ g'.dom := fun i =>
      (finBijInsertList_spec (chain s) (List.ofFn c)).2 (c i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    let c₂ : Fin k → M₂ := fun i => (g'.toEquiv ⟨c i, hg'_dom i⟩).val
    have hstep_eq : chain (s + 1) = stepBij s (chain s) := rfl
    have hg'_le : g'.Le (chain (s + 1)) := by
      rw [hstep_eq]
      dsimp only [stepBij]
      rw [Encodable.encodek]
      dsimp only
      split_ifs
      · exact (finBijInsertPair_spec _ _ _).1
      · exact FinBij.le_refl g'
    have hc₂_eq : c₂ = π ∘ c := by
      ext i
      dsimp [c₂, π]
      rw [hπ_agree (s + 1) (c i) (hg'_le.1 (hg'_dom i))]
      exact (hg'_le.2.2 (c i) (hg'_dom i)).symm
    have hcond : Function.Injective c ∧ u₁ ∉ Set.range c ∧ u₂ ∉ Set.range c₂ := by
      rw [hc₂_eq]
      exact ⟨hc_inj, hu₁, hu₂⟩
    let O₁ := {y : M₁ | ∃ h₁ : M₁ ≃[L₁] M₁, h₁ ∘ c = c ∧ h₁ u₁ = y}
    let O₂ := {z : M₂ | ∃ h₂ : M₂ ≃[L₂] M₂, h₂ ∘ c₂ = c₂ ∧ h₂ u₂ = z}
    have hO₁ : O₁.Infinite := hna₁.infinite_stabilizer_orbit hcat₁ c hcond.2.1
    have hO₂ : O₂.Infinite := hna₂.infinite_stabilizer_orbit hcat₂ c₂ hcond.2.2
    have hex₁ : (O₁ \ (g'.dom : Set M₁)).Nonempty :=
      (hO₁.sdiff g'.dom.finite_toSet).nonempty
    have hex₂ : (O₂ \ (g'.cod : Set M₂)).Nonempty :=
      (hO₂.sdiff g'.cod.finite_toSet).nonempty
    let y := hex₁.some
    let z := hex₂.some
    have hyO₁ : y ∈ O₁ := hex₁.some_mem.1
    have hzO₂ : z ∈ O₂ := hex₂.some_mem.1
    have hπy : π y = z := by
      have hcs1 : chain (s + 1) =
          finBijInsertPair g' hex₁.some_mem.2 hex₂.some_mem.2 := by
        rw [hstep_eq]
        dsimp only [stepBij]
        rw [Encodable.encodek]
        dsimp only
        split_ifs with hc
        · rfl
        · exact absurd hcond hc
      have hy_dom : y ∈ (chain (s + 1)).dom := by
        rw [hcs1]
        exact Finset.mem_insert_self y g'.dom
      change πFun y = z
      rw [hπ_agree (s + 1) y hy_dom]
      revert hy_dom
      rw [hcs1]
      intro _
      exact (finBijInsertPair_spec g' hex₁.some_mem.2 hex₂.some_mem.2).2
    rcases hyO₁ with ⟨h₁, hh₁c, hh₁u⟩
    rcases hzO₂ with ⟨h₂, hh₂c, hh₂u⟩
    rw [hc₂_eq] at hh₂c
    exact ⟨y, h₁, h₂, hh₁c, hh₁u, hh₂c, hh₂u.trans hπy.symm⟩
  let s₂OnM₁ : L₂.Structure M₁ := _root_.Equiv.inducedStructure π.symm
  let S : (L₁.sum L₂).Structure M₁ := @PaperLib.ModelTheory.sumStructure L₁ L₂ M₁ _ s₂OnM₁
  let _ : (L₁.sum L₂).Structure M₁ := S
  have heq_left : leftReduct L₁ L₂ M₁ = ‹L₁.Structure M₁› :=
    @leftReduct_sumStructure L₁ L₂ M₁ _ s₂OnM₁
  let iso₂ : @Language.Equiv L₂ M₁ M₂ (rightReduct L₁ L₂ M₁) _ :=
    let _ : L₂.Structure M₁ := rightReduct L₁ L₂ M₁
    { toEquiv := π
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => by
        change @Structure.RelMap L₂ M₂ _ _ R (π.symm.symm ∘ xs) ↔
          @Structure.RelMap L₂ M₂ _ _ R (π ∘ xs)
        rfl }
  have hiso₂_val : ∀ x : M₁, iso₂ x = π x := fun _ => rfl
  refine ⟨S, ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · rw [heq_left]
    exact Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  · exact (iso₂.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr
      (Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl)
  · intro k
    induction k with
    | zero =>
      intro a b _ _
      exact ⟨Fin.elim0, ⟨@Language.Equiv.refl L₁ M₁ (leftReduct L₁ L₂ M₁), funext fun i => i.elim0⟩,
        ⟨@Language.Equiv.refl L₂ M₁ (rightReduct L₁ L₂ M₁), funext fun i => i.elim0⟩⟩
    | succ k ih =>
      intro a b ha hb
      let _ : L₁.Structure M₁ := leftReduct L₁ L₂ M₁
      let _ : L₂.Structure M₁ := rightReduct L₁ L₂ M₁
      have ha_init : Function.Injective (a ∘ Fin.castSucc) :=
        ha.comp (Fin.castSucc_injective k)
      have hb_init : Function.Injective (b ∘ Fin.castSucc) :=
        hb.comp (Fin.castSucc_injective k)
      obtain ⟨c, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) ha_init hb_init
      have hc_inj : Function.Injective c := by
        rw [← hg₁]
        exact g₁.injective.comp ha_init
      let g₁' : @Language.Equiv L₁ M₁ M₁ ‹L₁.Structure M₁› ‹L₁.Structure M₁› :=
        { toEquiv := g₁.toEquiv
          map_fun' := fun f => isEmptyElim f
          map_rel' := fun R xs => g₁.map_rel R xs }
      let g₂' : M₂ ≃[L₂] M₂ := (iso₂.comp g₂).comp iso₂.symm
      let u₁ : M₁ := g₁' (a (Fin.last k))
      let u₂ : M₂ := g₂' (π (b (Fin.last k)))
      have hu₁ : u₁ ∉ Set.range c := by
        rintro ⟨i, hi⟩
        have hgi : g₁' (a i.castSucc) = c i := congrFun hg₁ i
        have heq := g₁'.injective (hgi.trans hi)
        exact Fin.castSucc_ne_last i (ha heq)
      have hu₂ : u₂ ∉ Set.range (π ∘ c) := by
        rintro ⟨i, hi⟩
        have hgi : g₂ (b i.castSucc) = c i := congrFun hg₂ i
        have h1 : g₂' (π (b i.castSucc)) = π (c i) := by
          change iso₂ (g₂ (iso₂.symm (π (b i.castSucc)))) = π (c i)
          rw [← hiso₂_val, iso₂.symm_apply_apply, hgi, hiso₂_val]
        have heq := π.injective (g₂'.injective (h1.trans hi))
        exact Fin.castSucc_ne_last i (hb heq)
      obtain ⟨y, h₁, h₂, hh₁c, hh₁u, hh₂c, hh₂u⟩ := hπ_ext k c u₁ u₂ hc_inj hu₁ hu₂
      let h₁L : @Language.Equiv L₁ M₁ M₁ (leftReduct L₁ L₂ M₁) (leftReduct L₁ L₂ M₁) :=
        { toEquiv := h₁.toEquiv
          map_fun' := fun f => isEmptyElim f
          map_rel' := fun R xs => h₁.map_rel R xs }
      let h₂R : @Language.Equiv L₂ M₁ M₁ (rightReduct L₁ L₂ M₁) (rightReduct L₁ L₂ M₁) :=
        (iso₂.symm.comp h₂).comp iso₂
      refine ⟨Fin.snoc c y, ⟨h₁L.comp g₁, ?_⟩, ⟨h₂R.comp g₂, ?_⟩⟩
      · ext j
        cases j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, Fin.snoc_last]
          exact hh₁u
        | cast i =>
          have hi := congrFun hg₁ i
          have hci := congrFun hh₁c i
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hi hci ⊢
          change h₁ (g₁ (a i.castSucc)) = c i
          rw [hi]
          exact hci
      · ext j
        cases j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, Fin.snoc_last]
          change iso₂.symm (h₂ (iso₂ (g₂ (b (Fin.last k))))) = y
          have hg2_last : iso₂ (g₂ (b (Fin.last k))) = u₂ := by
            dsimp [u₂, g₂']
            rw [← hiso₂_val, iso₂.symm_apply_apply]
          rw [hg2_last, hh₂u, ← hiso₂_val, iso₂.symm_apply_apply]
        | cast i =>
          have hi := congrFun hg₂ i
          have hci := congrFun hh₂c i
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hi hci ⊢
          change iso₂.symm (h₂ (iso₂ (g₂ (b i.castSucc)))) = c i
          rw [hi, hiso₂_val, hci, ← hiso₂_val, iso₂.symm_apply_apply]
  · intro k₀ a₀ ha₀
    ext x₀
    constructor
    · rintro ⟨hx₁, hx₂⟩
      let _ : L₁.Structure M₁ := leftReduct L₁ L₂ M₁
      let _ : L₂.Structure M₁ := rightReduct L₁ L₂ M₁
      have hx₀_inj : Function.Injective x₀ := by
        rcases hx₁ with ⟨g₁, rfl⟩
        exact g₁.injective.comp ha₀
      let RelBoth {k : ℕ} (u v : Fin k → M₁) : Prop :=
        Function.Injective u ∧ Function.Injective v ∧
          v ∈ @autOrbit L₁ M₁ (leftReduct L₁ L₂ M₁) (Fin k) u ∧
          v ∈ @autOrbit L₂ M₁ (rightReduct L₁ L₂ M₁) (Fin k) u
      have hrelB : ∀ {k : ℕ} {u v : Fin k → M₁}, RelBoth u v →
          ∀ {r : ℕ} (R : (L₁.sum L₂).Relations r) (xs : Fin r → Fin k),
            Structure.RelMap R (v ∘ xs) ↔ Structure.RelMap R (u ∘ xs) := by
        intro k u v hb r R xs
        rcases hb with ⟨_, _, ⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
        rcases R with R₁ | R₂
        · exact g₁.map_rel R₁ (u ∘ xs)
        · have heq : (g₁ ∘ u) ∘ xs = (g₂ ∘ u) ∘ xs := by rw [hg₂]
          rw [heq]
          exact g₂.map_rel R₂ (u ∘ xs)
      let BF : Set ((L₁.sum L₂).FGEquiv M₁ M₁) :=
        {f | ∃ (k : ℕ) (u v : Fin k → M₁) (hb : RelBoth u v),
          f = fgEquivRelationalOfInj u v hb.1 hb.2.1 (hrelB hb)}
      have hforth : ∀ f ∈ BF, ∀ m : M₁, ∃ g ∈ BF, m ∈ g.val.dom ∧ f ≤ g := by
        rintro _ ⟨k, u, v, hb, rfl⟩ m
        by_cases hmem : m ∈ Set.range u
        · rcases hmem with ⟨i, rfl⟩
          exact ⟨_, ⟨k, u, v, hb, rfl⟩, Substructure.subset_closure ⟨i, rfl⟩, le_rfl⟩
        · rcases hb with ⟨hu_inj, hv_inj, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
          let g₁' : @Language.Equiv L₁ M₁ M₁ ‹L₁.Structure M₁› ‹L₁.Structure M₁› :=
            { toEquiv := g₁.toEquiv
              map_fun' := fun f => isEmptyElim f
              map_rel' := fun R xs => g₁.map_rel R xs }
          let g₂' : M₂ ≃[L₂] M₂ := (iso₂.comp g₂).comp iso₂.symm
          let w₁ : M₁ := g₁' m
          let w₂ : M₂ := g₂' (π m)
          have hw₁ : w₁ ∉ Set.range v := by
            rintro ⟨i, hi⟩
            have hgi : g₁' (u i) = v i := congrFun hg₁ i
            exact hmem ⟨i, g₁'.injective (hgi.trans hi)⟩
          have hw₂ : w₂ ∉ Set.range (π ∘ v) := by
            rintro ⟨i, hi⟩
            have hgi : g₂ (u i) = v i := congrFun hg₂ i
            have h1 : g₂' (π (u i)) = π (v i) := by
              change iso₂ (g₂ (iso₂.symm (π (u i)))) = π (v i)
              rw [← hiso₂_val, iso₂.symm_apply_apply, hgi, hiso₂_val]
            exact hmem ⟨i, π.injective (g₂'.injective (h1.trans hi))⟩
          obtain ⟨y, h₁, h₂, hh₁v, hh₁w, hh₂v, hh₂w⟩ := hπ_ext k v w₁ w₂ hv_inj hw₁ hw₂
          have hu'_inj : Function.Injective (Fin.snoc u m) := snoc_injective hu_inj hmem
          let h₁L : @Language.Equiv L₁ M₁ M₁ (leftReduct L₁ L₂ M₁) (leftReduct L₁ L₂ M₁) :=
            { toEquiv := h₁.toEquiv
              map_fun' := fun f => isEmptyElim f
              map_rel' := fun R xs => h₁.map_rel R xs }
          let h₂R : @Language.Equiv L₂ M₁ M₁ (rightReduct L₁ L₂ M₁) (rightReduct L₁ L₂ M₁) :=
            (iso₂.symm.comp h₂).comp iso₂
          have horb₁_new : (h₁L.comp g₁) ∘ Fin.snoc u m = Fin.snoc v y := by
            ext j
            cases j using Fin.lastCases with
            | last =>
              simp only [Function.comp_apply, Fin.snoc_last]
              exact hh₁w
            | cast i =>
              have hi := congrFun hg₁ i
              have hvi := congrFun hh₁v i
              simp only [Function.comp_apply, Fin.snoc_castSucc] at hi hvi ⊢
              change h₁ (g₁ (u i)) = v i
              rw [hi]
              exact hvi
          have horb₂_new : (h₂R.comp g₂) ∘ Fin.snoc u m = Fin.snoc v y := by
            ext j
            cases j using Fin.lastCases with
            | last =>
              simp only [Function.comp_apply, Fin.snoc_last]
              change iso₂.symm (h₂ (iso₂ (g₂ m))) = y
              have hgm : iso₂ (g₂ m) = w₂ := by
                dsimp [w₂, g₂']
                rw [← hiso₂_val, iso₂.symm_apply_apply]
              rw [hgm, hh₂w, ← hiso₂_val, iso₂.symm_apply_apply]
            | cast i =>
              have hi := congrFun hg₂ i
              have hvi := congrFun hh₂v i
              simp only [Function.comp_apply, Fin.snoc_castSucc] at hi hvi ⊢
              change iso₂.symm (h₂ (iso₂ (g₂ (u i)))) = v i
              rw [hi, hiso₂_val, hvi, ← hiso₂_val, iso₂.symm_apply_apply]
          have hv'_inj : Function.Injective (Fin.snoc v y) := by
            rw [← horb₁_new]
            exact (h₁L.comp g₁).injective.comp hu'_inj
          have hb' : RelBoth (Fin.snoc u m) (Fin.snoc v y) :=
            ⟨hu'_inj, hv'_inj, ⟨h₁L.comp g₁, horb₁_new⟩, ⟨h₂R.comp g₂, horb₂_new⟩⟩
          let gFG := fgEquivRelationalOfInj (Fin.snoc u m) (Fin.snoc v y)
            hb'.1 hb'.2.1 (hrelB hb')
          have hlast_u : Fin.snoc (α := fun _ => M₁) u m (Fin.last k) = m := by simp
          refine ⟨gFG, ⟨k + 1, Fin.snoc u m, Fin.snoc v y, hb', rfl⟩,
            Substructure.subset_closure ⟨Fin.last k, hlast_u⟩, ?_⟩
          let fBase := fgEquivRelationalOfInj u v hu_inj hv_inj
            (hrelB ⟨hu_inj, hv_inj, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩)
          have hdom_le : fBase.val.dom ≤ gFG.val.dom := by
            dsimp only [fBase, gFG, fgEquivRelationalOfInj]
            apply Substructure.closure_mono
            rintro _ ⟨i, rfl⟩
            have hcs : Fin.snoc (α := fun _ => M₁) u m i.castSucc = u i := by simp
            exact ⟨i.castSucc, hcs⟩
          refine ⟨hdom_le, ?_⟩
          ext x
          have hx : x.val ∈ Set.range u := (mem_fgEquivRelationalOfInj_dom ..).mp x.property
          rcases hx with ⟨i, hxi⟩
          have hcs_u : Fin.snoc (α := fun _ => M₁) u m i.castSucc = u i := by simp
          have hs1 : (⟨x.val, hdom_le x.property⟩ : gFG.val.dom) =
              ⟨Fin.snoc (α := fun _ => M₁) u m i.castSucc,
                Substructure.subset_closure ⟨i.castSucc, rfl⟩⟩ :=
            Subtype.ext (hxi.symm.trans hcs_u.symm)
          have hs2 : x = ⟨u i, Substructure.subset_closure ⟨i, rfl⟩⟩ := Subtype.ext hxi.symm
          change (gFG.val.toEquiv ⟨x.val, hdom_le x.property⟩).val = (fBase.val.toEquiv x).val
          rw [hs1, hs2, fgEquivRelationalOfInj_apply, fgEquivRelationalOfInj_apply]
          simp
      have hback : ∀ f ∈ BF, ∀ m' : M₁, ∃ g ∈ BF, m' ∈ g.val.cod ∧ f ≤ g := by
        rintro _ ⟨k, u, v, hb, rfl⟩ m'
        have hb_symm : RelBoth v u := by
          rcases hb with ⟨hu_inj, hv_inj, ⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
          refine ⟨hv_inj, hu_inj,
            ⟨g₁.symm, funext fun i => g₁.symm_apply_apply (u i)⟩,
            ⟨g₂.symm, funext fun i => ?_⟩⟩
          have hi := congrFun hg₂ i
          simp only [Function.comp_apply] at hi ⊢
          rw [← hi]
          exact g₂.symm_apply_apply (u i)
        obtain ⟨_, ⟨k', v', u', hb', rfl⟩, hm'_dom, hle⟩ :=
          hforth _ ⟨k, v, u, hb_symm, rfl⟩ m'
        let gRev := fgEquivRelationalOfInj v' u' hb'.1 hb'.2.1 (hrelB hb')
        have hb'_symm : RelBoth u' v' := by
          rcases hb' with ⟨hv'_inj, hu'_inj, ⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
          refine ⟨hu'_inj, hv'_inj,
            ⟨g₁.symm, funext fun i => g₁.symm_apply_apply (v' i)⟩,
            ⟨g₂.symm, funext fun i => ?_⟩⟩
          have hi := congrFun hg₂ i
          simp only [Function.comp_apply] at hi ⊢
          rw [← hi]
          exact g₂.symm_apply_apply (v' i)
        let gFwd := fgEquivRelationalOfInj u' v' hb'_symm.1 hb'_symm.2.1 (hrelB hb'_symm)
        have hsymm_eq : gFwd.val = gRev.val.symm := by
          apply PartialEquiv.ext
          · intro x hx
            have hx' : x ∈ Set.range u' := (mem_fgEquivRelationalOfInj_dom ..).mp hx
            rcases hx' with ⟨i, rfl⟩
            have hs1 : (⟨u' i, hx⟩ : gFwd.val.dom) =
                ⟨u' i, Substructure.subset_closure ⟨i, rfl⟩⟩ := rfl
            change (gFwd.val.toEquiv ⟨u' i, hx⟩).val = (gRev.val.toEquiv.symm ⟨u' i, hx⟩).val
            rw [hs1, fgEquivRelationalOfInj_apply]
            have hrev := fgEquivRelationalOfInj_apply v' u' hb'.1 hb'.2.1 (hrelB hb') i
            have hrev_sub : gRev.val.toEquiv ⟨v' i, Substructure.subset_closure ⟨i, rfl⟩⟩ =
                ⟨u' i, hx⟩ := Subtype.ext hrev
            rw [← hrev_sub, Language.Equiv.symm_apply_apply]
          · dsimp only [gFwd, gRev, fgEquivRelationalOfInj]; rfl
        have hsymm_base : (fgEquivRelationalOfInj u v hb.1 hb.2.1 (hrelB hb)).val =
            (fgEquivRelationalOfInj v u hb_symm.1 hb_symm.2.1 (hrelB hb_symm)).val.symm := by
          apply PartialEquiv.ext
          · intro x hx
            have hx' : x ∈ Set.range u := (mem_fgEquivRelationalOfInj_dom ..).mp hx
            rcases hx' with ⟨i, rfl⟩
            have hs1 : (⟨u i, hx⟩ : (fgEquivRelationalOfInj u v hb.1 hb.2.1 (hrelB hb)).val.dom) =
                ⟨u i, Substructure.subset_closure ⟨i, rfl⟩⟩ := rfl
            change ((fgEquivRelationalOfInj u v hb.1 hb.2.1 (hrelB hb)).val.toEquiv ⟨u i, hx⟩).val =
              ((fgEquivRelationalOfInj v u hb_symm.1 hb_symm.2.1
                (hrelB hb_symm)).val.toEquiv.symm ⟨u i, hx⟩).val
            rw [hs1, fgEquivRelationalOfInj_apply]
            have hrev := fgEquivRelationalOfInj_apply v u hb_symm.1 hb_symm.2.1 (hrelB hb_symm) i
            have hrev_sub : (fgEquivRelationalOfInj v u hb_symm.1 hb_symm.2.1
                (hrelB hb_symm)).val.toEquiv ⟨v i, Substructure.subset_closure ⟨i, rfl⟩⟩ =
                ⟨u i, hx⟩ := Subtype.ext hrev
            rw [← hrev_sub, Language.Equiv.symm_apply_apply]
          · dsimp only [fgEquivRelationalOfInj]; rfl
        refine ⟨gFwd, ⟨k', u', v', hb'_symm, rfl⟩, ?_, ?_⟩
        · rw [hsymm_eq]
          exact hm'_dom
        · change (fgEquivRelationalOfInj u v hb.1 hb.2.1 (hrelB hb)).val ≤ gFwd.val
          rw [hsymm_base, hsymm_eq]
          exact PartialEquiv.symm_le_symm hle
      have hb₀ : RelBoth a₀ x₀ := ⟨ha₀, hx₀_inj, hx₁, hx₂⟩
      obtain ⟨e, he⟩ := TauCeti.exists_le_equiv_of_cg hforth hback
        ⟨k₀, a₀, x₀, hb₀, rfl⟩ Structure.cg_of_countable Structure.cg_of_countable
      refine ⟨e, funext fun i => ?_⟩
      rcases he with ⟨hdom_le, heq⟩
      have happ := congrFun (congrArg DFunLike.coe heq)
        ⟨a₀ i, Substructure.subset_closure ⟨i, rfl⟩⟩
      have hlhs : ((Substructure.subtype _).comp
          (e.toEmbedding.toPartialEquiv.toEquiv.toEmbedding.comp
            (Substructure.inclusion hdom_le)))
          ⟨a₀ i, Substructure.subset_closure ⟨i, rfl⟩⟩ = e (a₀ i) := rfl
      have hrhs : ((Substructure.subtype _).comp
          (fgEquivRelationalOfInj a₀ x₀ hb₀.1 hb₀.2.1 (hrelB hb₀)).val.toEquiv.toEmbedding)
          ⟨a₀ i, Substructure.subset_closure ⟨i, rfl⟩⟩ = x₀ i :=
        fgEquivRelationalOfInj_apply a₀ x₀ hb₀.1 hb₀.2.1 (hrelB hb₀) i
      exact hlhs.symm.trans (happ.trans hrhs)
    · rintro ⟨g, rfl⟩
      exact ⟨⟨equivLeftReduct g, rfl⟩, ⟨equivRightReduct g, rfl⟩⟩

private theorem not_isPreservedByAllPermutations_exists_two_stabilizer_orbits
    {L : Language.{u₁, v₁}} [L.IsRelational] {M : Type w} [L.Structure M] [Infinite M]
    (hnot : ¬IsPreservedByAllPermutations L M) :
    ∃ (k : ℕ) (b : Fin k → M) (y₁ y₂ : M),
      Function.Injective b ∧ y₁ ∉ Set.range b ∧ y₂ ∉ Set.range b ∧
        ¬∃ g : M ≃[L] M, g ∘ b = b ∧ g y₁ = y₂ := by
  classical
  have hex_inj : ∃ (n : ℕ) (u v : Fin n → M),
      Function.Injective u ∧ Function.Injective v ∧ v ∉ autOrbit L u := by
    by_contra! hall
    apply hnot
    intro σ
    refine ⟨{
      toEquiv := σ
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun {r} R x => ?_
    }, fun _ => rfl⟩
    obtain ⟨n, p, u, _, hu_inj, rfl⟩ := factor_tuple_injective x
    obtain ⟨g, hg⟩ := hall n u (σ ∘ u) hu_inj (σ.injective.comp hu_inj)
    have hcomp : (σ : M → M) ∘ (u ∘ p) = g ∘ (u ∘ p) := funext fun i => (congrFun hg (p i)).symm
    change Structure.RelMap R ((σ : M → M) ∘ (u ∘ p)) ↔ Structure.RelMap R (u ∘ p)
    rw [hcomp]
    exact g.map_rel R (u ∘ p)
  obtain ⟨n, u, v, hu_inj, hv_inj, huv⟩ := hex_inj
  have hex_fresh : ∀ m : ℕ, (s : Finset M) →
      ∃ w : Fin m → M, Function.Injective w ∧ ∀ i, w i ∉ s := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro s
      obtain ⟨w₀, hw₀_inj, hw₀_disj⟩ := ih s
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (s ∪ Finset.univ.image w₀)
      have hz_w₀ : z ∉ Set.range w₀ := by
        rintro ⟨i, rfl⟩
        exact hz (Finset.mem_union_right _ (Finset.mem_image_of_mem w₀ (Finset.mem_univ i)))
      refine ⟨Fin.snoc w₀ z, snoc_injective hw₀_inj hz_w₀, ?_⟩
      intro j
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact fun hzs => hz (Finset.mem_union_left _ hzs)
      | cast i => simpa using hw₀_disj i
  obtain ⟨w, hw_inj, hw_disj⟩ :=
    hex_fresh n (Finset.univ.image u ∪ Finset.univ.image v)
  have hdisj_or : (w ∉ autOrbit L u ∧ ∀ i j, u i ≠ w j) ∨
      (w ∉ autOrbit L v ∧ ∀ i j, v i ≠ w j) := by
    by_cases hwu : w ∈ autOrbit L u
    · right
      refine ⟨fun hwv => huv ?_, fun i j h => hw_disj j (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))⟩
      rw [← autOrbit_eq_iff] at hwu hwv ⊢
      exact hwu.trans hwv.symm
    · left
      exact ⟨hwu, fun i j h => hw_disj j (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))⟩
  suffices hstep : ∀ (u' w' : Fin n → M), Function.Injective u' → Function.Injective w' →
      (∀ i j, u' i ≠ w' j) → w' ∉ autOrbit L u' →
      ∃ (k : ℕ) (b : Fin k → M) (y₁ y₂ : M),
        Function.Injective b ∧ y₁ ∉ Set.range b ∧ y₂ ∉ Set.range b ∧
          ¬∃ g : M ≃[L] M, g ∘ b = b ∧ g y₁ = y₂ by
    rcases hdisj_or with ⟨hwu, hne⟩ | ⟨hwv, hne⟩
    · exact hstep u w hu_inj hw_inj hne hwu
    · exact hstep v w hv_inj hw_inj hne hwv
  intro u' w' hu'_inj hw'_inj hne hnot_orb
  cases n with
  | zero =>
    exfalso
    exact hnot_orb ⟨Language.Equiv.refl L M, Subsingleton.elim _ _⟩
  | succ k =>
    let seq : Fin (k + 2) → (Fin (k + 1) → M) :=
      fun s i => if i.val < s.val then w' i else u' i
    have hseq_inj : ∀ s : Fin (k + 2), Function.Injective (seq s) := by
      intro s i j hij
      dsimp [seq] at hij
      split_ifs at hij with hi hj hj
      · exact hw'_inj hij
      · exact False.elim (hne j i hij.symm)
      · exact False.elim (hne i j hij)
      · exact hu'_inj hij
    have hex_idx : ∃ j : Fin (k + 1), seq j.succ ∉ autOrbit L (seq j.castSucc) := by
      by_contra! hall_orb
      have hall_s : ∀ m : ℕ, (hm : m ≤ k + 1) →
          seq ⟨m, Nat.lt_succ_of_le hm⟩ ∈ autOrbit L (seq 0) := by
        intro m hm
        induction m with
        | zero => exact mem_autOrbit_self _
        | succ m ih =>
          have hm' : m ≤ k := Nat.le_of_succ_le_succ hm
          rcases ih (Nat.le_of_lt hm) with ⟨g₁, hg₁⟩
          let mFin : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm'⟩
          rcases hall_orb mFin with ⟨g₂, hg₂⟩
          refine ⟨g₂.comp g₁, funext fun i => ?_⟩
          have h1 : g₁ (seq 0 i) = seq ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ i :=
            congrFun hg₁ i
          have h2 : g₂ (seq mFin.castSucc i) = seq mFin.succ i := congrFun hg₂ i
          change g₂ (g₁ (seq 0 i)) = seq ⟨m + 1, Nat.lt_succ_of_le hm⟩ i
          rw [h1]
          exact h2
      have hlast := hall_s (k + 1) le_rfl
      have h0_eq : seq 0 = u' := funext fun i => by simp [seq]
      have hlast_eq : seq ⟨k + 1, Nat.lt_succ_self _⟩ = w' :=
        funext fun i => by simp [seq, i.isLt]
      rw [h0_eq, hlast_eq] at hlast
      exact hnot_orb hlast
    obtain ⟨j, hj⟩ := hex_idx
    let b : Fin k → M := fun i => seq j.castSucc (j.succAbove i)
    let y₁ : M := u' j
    let y₂ : M := w' j
    have hb_inj : Function.Injective b :=
      (hseq_inj j.castSucc).comp Fin.succAbove_right_injective
    have hy₁_eq : seq j.castSucc j = y₁ := by simp [seq, y₁]
    have hy₂_eq : seq j.succ j = y₂ := by simp [seq, y₂]
    have hrest_eq : ∀ i : Fin k, seq j.succ (j.succAbove i) = b i := by
      intro i
      dsimp [seq, b]
      by_cases hlt : (j.succAbove i).val < j.val
      · have hlt' : (j.succAbove i).val < j.val + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt', hlt, ↓reduceIte]
      · have hne_j : (j.succAbove i).val ≠ j.val := fun h => Fin.succAbove_ne j i (Fin.ext h)
        have hnlt1 : ¬((j.succAbove i).val < j.val + 1) := by omega
        simp only [hnlt1, hlt, ↓reduceIte]
    refine ⟨k, b, y₁, y₂, hb_inj, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      have heq : seq j.castSucc (j.succAbove i) = seq j.castSucc j := hi.trans hy₁_eq.symm
      exact Fin.succAbove_ne j i (hseq_inj j.castSucc heq)
    · rintro ⟨i, hi⟩
      have heq : seq j.succ (j.succAbove i) = seq j.succ j :=
        (hrest_eq i).trans (hi.trans hy₂_eq.symm)
      exact Fin.succAbove_ne j i (hseq_inj j.succ heq)
    · rintro ⟨g, hgb, hgy⟩
      apply hj
      refine ⟨g, funext fun idx => ?_⟩
      by_cases hidx : idx = j
      · subst hidx
        simp only [Function.comp_apply, hy₁_eq, hy₂_eq]
        exact hgy
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hidx
        simp only [Function.comp_apply, hrest_eq i]
        exact congrFun hgb i

private theorem lift_isGenericCombination
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
    {X : Type w} [Countable X] [Infinite X] (SX : (L₁.sum L₂).Structure X)
    (hX : @IsGenericCombination L₁ L₂ M₁ _ M₂ _ X SX) :
    ∃ (M : Type (max w₁ w₂)) (SM : (L₁.sum L₂).Structure M),
      @IsGenericCombination L₁ L₂ M₁ _ M₂ _ M SM := by
  let _ : (L₁.sum L₂).Structure X := SX
  let _ : Encodable X := Encodable.ofCountable X
  let e : X ≃ ULift.{max w₁ w₂} ℕ :=
    (Denumerable.ofEncodableOfInfinite X).eqv.trans _root_.Equiv.ulift.symm
  let SM : (L₁.sum L₂).Structure (ULift.{max w₁ w₂} ℕ) := _root_.Equiv.inducedStructure e
  let _ : (L₁.sum L₂).Structure (ULift.{max w₁ w₂} ℕ) := SM
  let iso : (ULift.{max w₁ w₂} ℕ) ≃[L₁.sum L₂] X :=
    (_root_.Equiv.inducedStructureEquiv e).symm
  let _ : L₁.Structure (ULift.{max w₁ w₂} ℕ) := leftReduct L₁ L₂ _
  let _ : L₂.Structure (ULift.{max w₁ w₂} ℕ) := rightReduct L₁ L₂ _
  let _ : L₁.Structure X := leftReduct L₁ L₂ X
  let _ : L₂.Structure X := rightReduct L₁ L₂ X
  let iso₁ : @Language.Equiv L₁ (ULift.{max w₁ w₂} ℕ) X
      (leftReduct L₁ L₂ _) (leftReduct L₁ L₂ X) :=
    { toEquiv := iso.toEquiv
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => iso.map_rel (.inl R) xs }
  let iso₂ : @Language.Equiv L₂ (ULift.{max w₁ w₂} ℕ) X
      (rightReduct L₁ L₂ _) (rightReduct L₁ L₂ X) :=
    { toEquiv := iso.toEquiv
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => iso.map_rel (.inr R) xs }
  refine ⟨ULift.{max w₁ w₂} ℕ, SM, ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩⟩
  · exact (iso₁.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr hX.models_left
  · exact (iso₂.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr hX.models_right
  · intro k a b ha hb
    obtain ⟨c, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
      hX.orbit_inter_nonempty k (iso₁ ∘ a) (iso₂ ∘ b)
        (iso₁.injective.comp ha) (iso₂.injective.comp hb)
    refine ⟨iso.symm ∘ c,
      ⟨(iso₁.symm.comp g₁).comp iso₁, funext fun i => congrArg iso₁.symm (congrFun hg₁ i)⟩,
      ⟨(iso₂.symm.comp g₂).comp iso₂, funext fun i => congrArg iso₂.symm (congrFun hg₂ i)⟩⟩
  · intro k a ha
    ext x
    constructor
    · rintro ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
      have hmem : (iso₁ ∘ (g₁ ∘ a)) ∈
          @autOrbit L₁ X (leftReduct L₁ L₂ X) (Fin k) (iso₁ ∘ a) ∩
            @autOrbit L₂ X (rightReduct L₁ L₂ X) (Fin k) (iso₂ ∘ a) := by
        refine ⟨⟨(iso₁.comp g₁).comp iso₁.symm, funext fun i => by simp⟩,
          ⟨(iso₂.comp g₂).comp iso₂.symm, funext fun i => ?_⟩⟩
        have hi : g₂ (a i) = g₁ (a i) := congrFun hg₂ i
        change iso₂ (g₂ (iso₂.symm (iso₂ (a i)))) = iso₁ (g₁ (a i))
        rw [iso₂.symm_apply_apply]
        change iso (g₂ (a i)) = iso (g₁ (a i))
        exact congrArg iso hi
      have heq12 : (iso₂ ∘ a : Fin k → X) = iso₁ ∘ a := rfl
      rw [heq12, hX.orbit_inter_eq k (iso₁ ∘ a) (iso₁.injective.comp ha)] at hmem
      rcases hmem with ⟨g, hg⟩
      refine ⟨(iso.symm.comp g).comp iso, funext fun i => ?_⟩
      have hi := congrFun hg i
      change iso.symm (g (iso (a i))) = g₁ (a i)
      have hgi : g (iso (a i)) = iso (g₁ (a i)) := hi
      rw [hgi, iso.symm_apply_apply]
    · rintro ⟨g, rfl⟩
      exact ⟨⟨equivLeftReduct g, rfl⟩, ⟨equivRightReduct g, rfl⟩⟩

private theorem no_genericCombination_of_algebraic_and_not_perm
    {L_A : Language.{u₁, v₁}} {L_B : Language.{u₂, v₂}}
    [L_A.IsRelational] [L_B.IsRelational]
    {M : Type w} [Countable M] [Infinite M]
    (sA : L_A.Structure M) (sB : L_B.Structure M)
    (hnot_naA : ¬@HasNoAlgebraicity L_A M sA)
    (hnot_permB : ¬@IsPreservedByAllPermutations L_B M sB)
    (horb_inter : ∀ (k : ℕ) (a b : Fin k → M), Function.Injective a → Function.Injective b →
      (@autOrbit L_A M sA (Fin k) a ∩ @autOrbit L_B M sB (Fin k) b).Nonempty)
    (horb_eq : ∀ (k : ℕ) (a : Fin k → M), Function.Injective a →
      @autOrbit L_A M sA (Fin k) a ∩ @autOrbit L_B M sB (Fin k) a =
        @autOrbit (L_A.sum L_B) M (@PaperLib.ModelTheory.sumStructure L_A L_B M sA sB) (Fin k) a) :
    False := by
  classical
  let sAB := @PaperLib.ModelTheory.sumStructure L_A L_B M sA sB
  let _ : (L_A.sum L_B).Structure M := sAB
  have hlAB : @leftReduct L_A L_B M sAB = sA := @leftReduct_sumStructure L_A L_B M sA sB
  have hrAB : @rightReduct L_A L_B M sAB = sB := @rightReduct_sumStructure L_A L_B M sA sB
  have hgenAB : @IsGenericCombination L_A L_B M sA M sB M sAB := by
    refine ⟨‹Countable M›, inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [hlAB]
      exact @Theory.model_iff_subset_completeTheory L_A M sA _ |>.mpr Set.Subset.rfl
    · rw [hrAB]
      exact @Theory.model_iff_subset_completeTheory L_B M sB _ |>.mpr Set.Subset.rfl
    · intro k a b ha hb
      rw [hlAB, hrAB]
      exact horb_inter k a b ha hb
    · intro k a ha
      rw [hlAB, hrAB]
      exact horb_eq k a ha
  have hex_fin_orb : ∃ (B : Finset M) (a : M), a ∉ B ∧
      {x : M | ∃ g : @Language.Equiv L_A M M sA sA, (∀ p ∈ B, g p = p) ∧ g a = x}.Finite := by
    by_contra! hall_inf
    exact hnot_naA (@hasNoAlgebraicity_of_infinite_stabilizer_orbit L_A M sA hall_inf)
  obtain ⟨B, a₀, ha₀B, hO₀_fin⟩ := hex_fin_orb
  obtain ⟨kB, b₀, y₁, y₂, hb₀_inj, hy₁b, hy₂b, hny₁₂⟩ :=
    @not_isPreservedByAllPermutations_exists_two_stabilizer_orbits L_B _ M sB _ hnot_permB
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let c₀ : Fin B.card → M := fun i => (eB i).val
  have hc₀_inj : Function.Injective c₀ := fun i j hij => eB.injective (Subtype.ext hij)
  have hext_tuple : ∀ {m : ℕ} (N : ℕ) (hle : m ≤ N) (u : Fin m → M)
      (hu : Function.Injective u) (forbid : Finset M),
      ∃ u' : Fin N → M, Function.Injective u' ∧ u' ∘ Fin.castLE hle = u ∧
        ∀ j : Fin N, m ≤ j.val → u' j ∉ forbid := by
    intro m N hle
    induction N, hle using Nat.le_induction with
    | base =>
      intro u hu _
      exact ⟨u, hu, rfl, fun j hj => absurd j.isLt (not_lt_of_ge hj)⟩
    | succ N hle ih =>
      intro u hu forbid
      obtain ⟨u₁, hu₁_inj, hu₁_eq, hu₁_disj⟩ := ih u hu forbid
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (forbid ∪ Finset.univ.image u₁)
      have hz_u₁ : z ∉ Set.range u₁ := by
        rintro ⟨i, rfl⟩
        exact hz (Finset.mem_union_right _ (Finset.mem_image_of_mem u₁ (Finset.mem_univ i)))
      refine ⟨Fin.snoc u₁ z, snoc_injective hu₁_inj hz_u₁, ?_, ?_⟩
      · rw [← hu₁_eq]
        ext i
        have hcs : Fin.castLE (Nat.le_succ_of_le hle) i = (Fin.castLE hle i).castSucc := rfl
        simp only [Function.comp_apply, hcs, Fin.snoc_castSucc]
      · intro j hj
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact fun hzf => hz (Finset.mem_union_left _ hzf)
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact hu₁_disj i hj
  let N := max B.card kB
  obtain ⟨cPad, hcPad_inj, hcPad_eq, hcPad_avoid⟩ :=
    hext_tuple N (le_max_left _ _) c₀ hc₀_inj (insert a₀ B)
  obtain ⟨bPad, hbPad_inj, hbPad_eq, hbPad_avoid⟩ :=
    hext_tuple N (le_max_right _ _) b₀ hb₀_inj ({y₁, y₂} ∪ Finset.univ.image b₀)
  obtain ⟨p, ⟨gA₀, hgA₀⟩, ⟨gB₀, hgB₀⟩⟩ := horb_inter N cPad bPad hcPad_inj hbPad_inj
  let a : M := gA₀ a₀
  let z₁ : M := gB₀ y₁
  let z₂ : M := gB₀ y₂
  have ha_not_p : a ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have hgj : gA₀ (cPad j) = p j := congrFun hgA₀ j
    have heq : cPad j = a₀ := gA₀.injective (hgj.trans hj)
    by_cases hlt : j.val < B.card
    · have hj' : cPad j = c₀ ⟨j.val, hlt⟩ := congrFun hcPad_eq ⟨j.val, hlt⟩
      rw [hj'] at heq
      exact ha₀B (heq ▸ (eB ⟨j.val, hlt⟩).property)
    · exact hcPad_avoid j (not_lt.mp hlt) (heq ▸ Finset.mem_insert_self a₀ B)
  have hz₁_not_p : z₁ ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have hgj : gB₀ (bPad j) = p j := congrFun hgB₀ j
    have heq : bPad j = y₁ := gB₀.injective (hgj.trans hj)
    by_cases hlt : j.val < kB
    · have hj' : bPad j = b₀ ⟨j.val, hlt⟩ := congrFun hbPad_eq ⟨j.val, hlt⟩
      rw [hj'] at heq
      exact hy₁b ⟨⟨j.val, hlt⟩, heq⟩
    · exact hbPad_avoid j (not_lt.mp hlt) (heq ▸ Finset.mem_union_left _ (by simp))
  have hz₂_not_p : z₂ ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have hgj : gB₀ (bPad j) = p j := congrFun hgB₀ j
    have heq : bPad j = y₂ := gB₀.injective (hgj.trans hj)
    by_cases hlt : j.val < kB
    · have hj' : bPad j = b₀ ⟨j.val, hlt⟩ := congrFun hbPad_eq ⟨j.val, hlt⟩
      rw [hj'] at heq
      exact hy₂b ⟨⟨j.val, hlt⟩, heq⟩
    · exact hbPad_avoid j (not_lt.mp hlt) (heq ▸ Finset.mem_union_left _ (by simp))
  let O₁ : Set M :=
    {x : M | ∃ g : @Language.Equiv L_A M M sA sA, g ∘ p = p ∧ g a = x}
  have hO₁_fin : O₁.Finite := by
    refine (hO₀_fin.image gA₀).subset ?_
    rintro x ⟨g, hgp, rfl⟩
    refine ⟨gA₀.symm (g (gA₀ a₀)), ⟨(gA₀.symm.comp g).comp gA₀, ?_, rfl⟩,
      gA₀.apply_symm_apply _⟩
    intro q hq
    have hci : c₀ (eB.symm ⟨q, hq⟩) = q := by simp [c₀]
    let idx : Fin N := Fin.castLE (le_max_left _ _) (eB.symm ⟨q, hq⟩)
    have hpad : cPad idx = q := (congrFun hcPad_eq _).trans hci
    have hp_idx : gA₀ q = p idx := by rw [← hpad]; exact congrFun hgA₀ idx
    have hgp_idx : g (p idx) = p idx := congrFun hgp idx
    change gA₀.symm (g (gA₀ q)) = q
    rw [hp_idx, hgp_idx, ← hp_idx, gA₀.symm_apply_apply]
  have hnz₁₂ : ¬∃ g : @Language.Equiv L_B M M sB sB, g ∘ p = p ∧ g z₁ = z₂ := by
    rintro ⟨g, hgp, hgz⟩
    apply hny₁₂
    refine ⟨(gB₀.symm.comp g).comp gB₀, funext fun i => ?_, ?_⟩
    · let idx : Fin N := Fin.castLE (le_max_right _ _) i
      have hpad : bPad idx = b₀ i := congrFun hbPad_eq i
      have hp_idx : gB₀ (b₀ i) = p idx := by rw [← hpad]; exact congrFun hgB₀ idx
      have hgp_idx : g (p idx) = p idx := congrFun hgp idx
      change gB₀.symm (g (gB₀ (b₀ i))) = b₀ i
      rw [hp_idx, hgp_idx, ← hp_idx, gB₀.symm_apply_apply]
    · change gB₀.symm (g z₁) = y₂
      rw [hgz]
      exact gB₀.symm_apply_apply y₂
  let orbB (z : M) : Set M :=
    {x : M | ∃ g : @Language.Equiv L_B M M sB sB, g ∘ p = p ∧ g z = x}
  have horbB_disj : Disjoint (orbB z₁) (orbB z₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨g₁, hg₁p, rfl⟩ ⟨g₂, hg₂p, hg₂z⟩
    refine hnz₁₂ ⟨g₂.symm.comp g₁, funext fun j => ?_, ?_⟩
    · have h1 : g₁ (p j) = p j := congrFun hg₁p j
      have h2 : g₂ (p j) = p j := congrFun hg₂p j
      apply g₂.injective
      change g₂ (g₂.symm (g₁ (p j))) = g₂ (p j)
      rw [g₂.apply_symm_apply, h1, h2]
    · change g₂.symm (g₁ z₁) = z₂
      rw [← hg₂z, g₂.symm_apply_apply]
  have hex_z : ∃ z : M, z ∉ Set.range p ∧ ((Set.range p)ᶜ \ orbB z).Infinite := by
    by_cases hinf₁ : (orbB z₁).Infinite
    · refine ⟨z₂, hz₂_not_p, hinf₁.mono fun x hx => ⟨?_, ?_⟩⟩
      · rintro ⟨j, hj⟩
        rcases hx with ⟨g, hgp, hg⟩
        have h1 : g (p j) = p j := congrFun hgp j
        exact hz₁_not_p ⟨j, g.injective ((h1.trans hj).trans hg.symm)⟩
      · exact Set.disjoint_left.mp horbB_disj hx
    · rw [Set.not_infinite] at hinf₁
      exact ⟨z₁, hz₁_not_p, (Set.finite_range p).infinite_compl.sdiff hinf₁⟩
  obtain ⟨z, hz_not_p, hcompl_inf⟩ := hex_z
  let O₁Fin : Finset M := hO₁_fin.toFinset
  let r : ℕ := O₁Fin.card
  let eO₁ : Fin r ≃ O₁Fin := O₁Fin.equivFin.symm
  let u₁ : Fin r → M := fun i => (eO₁ i).val
  have hu₁_inj : Function.Injective u₁ := fun i j hij => eO₁.injective (Subtype.ext hij)
  have hu₁_disj : ∀ i, u₁ i ∉ Set.range p := by
    intro i ⟨j, hj⟩
    have hmem : u₁ i ∈ O₁ := hO₁_fin.mem_toFinset.mp (eO₁ i).property
    rcases hmem with ⟨g, hgp, hga⟩
    have h1 : g (p j) = p j := congrFun hgp j
    exact ha_not_p ⟨j, g.injective (h1.trans (hj.trans hga.symm))⟩
  have : Infinite ((Set.range p)ᶜ \ orbB z : Set M) := hcompl_inf.to_subtype
  let natEmb := Infinite.natEmbedding ((Set.range p)ᶜ \ orbB z : Set M)
  let u₂ : Fin r → M := fun i => (natEmb i.val).val
  have hu₂_inj : Function.Injective u₂ :=
    fun i j hij => Fin.ext (natEmb.injective (Subtype.ext hij))
  have hu₂_disj : ∀ i, u₂ i ∉ Set.range p := fun i => (natEmb i.val).property.1
  obtain ⟨g₁, g₂, hg₁p, hg₂p, hg12⟩ :=
    hgenAB.exists_orbit_inter_over_params p u₁ u₂ hu₁_disj hu₂_disj
      (fun i j => ⟨fun h => hu₂_inj.eq_iff.mpr (hu₁_inj h),
        fun h => hu₁_inj.eq_iff.mpr (hu₂_inj h)⟩)
  obtain ⟨h₁, h₂, hh₁p, hh₂p, hh12⟩ :=
    hgenAB.exists_orbit_inter_over_params p ![a] ![z]
      (fun i => by rw [Subsingleton.elim i 0]; exact ha_not_p)
      (fun i => by rw [Subsingleton.elim i 0]; exact hz_not_p)
      (fun i j => by simp [Subsingleton.elim i 0, Subsingleton.elim j 0])
  let x := h₁ a
  have hx_eq : h₂ z = x := (congrFun hh12 0).symm
  let g₁A : @Language.Equiv L_A M M sA sA :=
    let _ : L_A.Structure M := sA
    { toEquiv := g₁.toEquiv, map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => g₁.map_rel R xs }
  let g₂B : @Language.Equiv L_B M M sB sB :=
    let _ : L_B.Structure M := sB
    { toEquiv := g₂.toEquiv, map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => g₂.map_rel R xs }
  let h₁A : @Language.Equiv L_A M M sA sA :=
    let _ : L_A.Structure M := sA
    { toEquiv := h₁.toEquiv, map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => h₁.map_rel R xs }
  let h₂B : @Language.Equiv L_B M M sB sB :=
    let _ : L_B.Structure M := sB
    { toEquiv := h₂.toEquiv, map_fun' := fun f => isEmptyElim f
      map_rel' := fun R xs => h₂.map_rel R xs }
  have hx_pre_O₁ : g₁A.symm x ∈ O₁ := by
    refine ⟨g₁A.symm.comp h₁A, funext fun j => ?_, rfl⟩
    have hgp_j : g₁A (p j) = p j := congrFun hg₁p j
    have hhp_j : h₁ (p j) = p j := congrFun hh₁p j
    apply g₁A.injective
    change g₁A (g₁A.symm (h₁ (p j))) = g₁A (p j)
    rw [g₁A.apply_symm_apply, hhp_j, hgp_j]
  let i₀ : Fin r := eO₁.symm ⟨g₁A.symm x, hO₁_fin.mem_toFinset.mpr hx_pre_O₁⟩
  have hu₁_i₀ : u₁ i₀ = g₁A.symm x := by simp [u₁, i₀]
  have hx_u₂ : g₂B (u₂ i₀) = x := by
    have hstep : g₂ (u₂ i₀) = g₁ (u₁ i₀) := (congrFun hg12 i₀).symm
    have hleft : g₁ (u₁ i₀) = x := by change g₁A (u₁ i₀) = x; rw [hu₁_i₀, g₁A.apply_symm_apply]
    exact hstep.trans hleft
  have hu₂_in_orbB : u₂ i₀ ∈ orbB z := by
    refine ⟨g₂B.symm.comp h₂B, funext fun j => ?_, ?_⟩
    · have hgp_j : g₂B (p j) = p j := congrFun hg₂p j
      have hhp_j : h₂ (p j) = p j := congrFun hh₂p j
      apply g₂B.injective
      change g₂B (g₂B.symm (h₂ (p j))) = g₂B (p j)
      rw [g₂B.apply_symm_apply, hhp_j, hgp_j]
    · change g₂B.symm (h₂ z) = u₂ i₀
      rw [hx_eq, ← hx_u₂, g₂B.symm_apply_apply]
  exact (natEmb i₀.val).property.2 hu₂_in_orbB

private theorem isPreservedByAllPermutations_of_equiv {L : Language.{u₁, v₁}}
    {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N] (e : N ≃[L] M)
    (hp : IsPreservedByAllPermutations L N) : IsPreservedByAllPermutations L M := fun σ => by
  obtain ⟨g, hg⟩ := hp (e.toEquiv.trans (σ.trans e.toEquiv.symm))
  exact ⟨(e.comp g).comp e.symm, fun x => by
    change e (g (e.symm x)) = σ x; rw [hg]; change e (e.symm (σ (e (e.symm x)))) = σ x; simp⟩

private theorem hasNoAlgebraicity_of_equiv {L : Language.{u₁, v₁}}
    {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]
    (e : N ≃[L] M) (hna : HasNoAlgebraicity L N) : HasNoAlgebraicity L M := by
  classical
  intro B S' hdef
  let B' : Finset N := B.map e.symm.toEquiv.toEmbedding
  let SN : Set N := e ⁻¹' S'
  have hdef' : (B' : Set N).Definable₁ L SN := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hdef ⊢
    obtain ⟨φ, hφ⟩ := hdef
    let mapB : (B : Set M) ⊕ Fin 1 → (B' : Set N) ⊕ Fin 1 :=
      Sum.map (fun b => ⟨e.symm b.val, Finset.mem_map.mpr ⟨b.val, b.property, rfl⟩⟩) id
    refine ⟨φ.relabel mapB, ?_⟩
    ext x
    have hx : (![e (x 0)] : Fin 1 → M) ∈ {y : Fin 1 → M | y 0 ∈ S'} ↔ e (x 0) ∈ S' := Iff.rfl
    change x 0 ∈ SN ↔ _
    simp only [SN, Set.mem_preimage, ← hx, hφ, Set.mem_ofPred_eq, Formula.realize_relabel]
    rw [← StrongHomClass.realize_formula e]
    refine iff_of_eq (congrArg φ.Realize (funext fun v => ?_))
    rcases v with b | i
    · simp [mapB]
    · rw [Subsingleton.elim i 0]; rfl
  rcases hna B' SN hdef' with hsub | hinf
  · left
    intro x hx
    have hmem_SN : e.symm x ∈ SN := by change e (e.symm x) ∈ S'; rwa [e.apply_symm_apply]
    obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp (hsub hmem_SN)
    have hxy : y = x := e.symm.injective heq
    exact hxy ▸ hy
  · right
    refine (hinf.image e.injective.injOn).mono ?_
    rintro y ⟨z, hz, rfl⟩
    exact hz

/-- **Bodirsky–Greiner Existence Theorem ([BG20], Proposition 1.1).** Two countably infinite
$\omega$-categorical structures `M₁` and `M₂` over countable relational signatures have a generic
combination in `Type (max w₁ w₂)` if and only if either both have no algebraicity or one of them
has algebraicity and the other is preserved by all permutations. -/
theorem exists_isGenericCombination_iff
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Countable (Σ l, L₁.Relations l)] [Countable (Σ l, L₂.Relations l)]
    (M₁ : Type w₁) [L₁.Structure M₁] (M₂ : Type w₂) [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂) :
    (∃ (M : Type (max w₁ w₂)) (S : (L₁.sum L₂).Structure M),
        @IsGenericCombination L₁ L₂ M₁ _ M₂ _ M S) ↔
      (HasNoAlgebraicity L₁ M₁ ∧ HasNoAlgebraicity L₂ M₂) ∨
        (¬HasNoAlgebraicity L₁ M₁ ∧ IsPreservedByAllPermutations L₂ M₂) ∨
        (¬HasNoAlgebraicity L₂ M₂ ∧ IsPreservedByAllPermutations L₁ M₁) := by
  classical
  have : Infinite M₁ := hcat₁.2.1
  have : Infinite M₂ := hcat₂.2.1
  have htaut : ((HasNoAlgebraicity L₁ M₁ ∧ HasNoAlgebraicity L₂ M₂) ∨
      (¬HasNoAlgebraicity L₁ M₁ ∧ IsPreservedByAllPermutations L₂ M₂) ∨
      (¬HasNoAlgebraicity L₂ M₂ ∧ IsPreservedByAllPermutations L₁ M₁)) ↔
      (HasNoAlgebraicity L₁ M₁ ∧ HasNoAlgebraicity L₂ M₂) ∨
        IsPreservedByAllPermutations L₁ M₁ ∨ IsPreservedByAllPermutations L₂ M₂ := by
    constructor
    · rintro (h | ⟨_, hp₂⟩ | ⟨_, hp₁⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr hp₂)
      · exact Or.inr (Or.inl hp₁)
    · rintro (h | hp₁ | hp₂)
      · exact Or.inl h
      · by_cases hna₂ : HasNoAlgebraicity L₂ M₂
        · exact Or.inl ⟨hp₁.hasNoAlgebraicity, hna₂⟩
        · exact Or.inr (Or.inr ⟨hna₂, hp₁⟩)
      · by_cases hna₁ : HasNoAlgebraicity L₁ M₁
        · exact Or.inl ⟨hna₁, hp₂.hasNoAlgebraicity⟩
        · exact Or.inr (Or.inl ⟨hna₁, hp₂⟩)
  rw [htaut]
  constructor
  · rintro ⟨M, S, hM⟩
    let _ : (L₁.sum L₂).Structure M := S
    have := hM.countable
    have : @Theory.Model L₁ M (leftReduct L₁ L₂ M) (L₁.completeTheory M₁) := hM.models_left
    have : Infinite M :=
      @infinite_of_models_completeTheory L₁ M₁ _ _ M (leftReduct L₁ L₂ M) hM.models_left
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hM.reduct_equivs hcat₁ hcat₂
    by_contra! hneg
    rcases hneg with ⟨hna_not, hnp₁, hnp₂⟩
    have hperm_trans₁ : @IsPreservedByAllPermutations L₁ M (leftReduct L₁ L₂ M) →
        IsPreservedByAllPermutations L₁ M₁ :=
      @isPreservedByAllPermutations_of_equiv L₁ M₁ _ M (leftReduct L₁ L₂ M) e₁
    have hperm_trans₂ : @IsPreservedByAllPermutations L₂ M (rightReduct L₁ L₂ M) →
        IsPreservedByAllPermutations L₂ M₂ :=
      @isPreservedByAllPermutations_of_equiv L₂ M₂ _ M (rightReduct L₁ L₂ M) e₂
    have hna_trans₁ : @HasNoAlgebraicity L₁ M (leftReduct L₁ L₂ M) → HasNoAlgebraicity L₁ M₁ :=
      @hasNoAlgebraicity_of_equiv L₁ M₁ _ M (leftReduct L₁ L₂ M) e₁
    have hna_trans₂ : @HasNoAlgebraicity L₂ M (rightReduct L₁ L₂ M) → HasNoAlgebraicity L₂ M₂ :=
      @hasNoAlgebraicity_of_equiv L₂ M₂ _ M (rightReduct L₁ L₂ M) e₂
    have hsum_eq : @PaperLib.ModelTheory.sumStructure L₁ L₂ M
        (leftReduct L₁ L₂ M) (rightReduct L₁ L₂ M) = S :=
      sumStructure_leftReduct_rightReduct L₁ L₂ M
    by_cases hna₁ : HasNoAlgebraicity L₁ M₁
    · have hna₂ : ¬HasNoAlgebraicity L₂ M₂ := hna_not hna₁
      exact no_genericCombination_of_algebraic_and_not_perm
        (rightReduct L₁ L₂ M) (leftReduct L₁ L₂ M)
        (mt hna_trans₂ hna₂) (mt hperm_trans₁ hnp₁)
        (fun k a b ha hb => by
          obtain ⟨c, hc₁, hc₂⟩ := hM.orbit_inter_nonempty k b a hb ha
          exact ⟨c, hc₂, hc₁⟩)
        (fun k a ha => by
          rw [Set.inter_comm, hM.orbit_inter_eq k a ha]
          let sBA := @PaperLib.ModelTheory.sumStructure L₂ L₁ M
            (rightReduct L₁ L₂ M) (leftReduct L₁ L₂ M)
          ext x
          constructor
          · rintro ⟨g, rfl⟩
            exact ⟨@Language.Equiv.mk (L₂.sum L₁) M M sBA sBA g.toEquiv
              (fun f => isEmptyElim f)
              (fun R xs => by
                rcases R with r₂ | r₁
                · exact g.map_rel (.inr r₂) xs
                · exact g.map_rel (.inl r₁) xs), rfl⟩
          · rintro ⟨g, rfl⟩
            exact ⟨@Language.Equiv.mk (L₁.sum L₂) M M S S g.toEquiv
              (fun f => isEmptyElim f)
              (fun R xs => by
                rcases R with r₁ | r₂
                · exact g.map_rel (.inr r₁) xs
                · exact g.map_rel (.inl r₂) xs), rfl⟩)
    · exact no_genericCombination_of_algebraic_and_not_perm
        (leftReduct L₁ L₂ M) (rightReduct L₁ L₂ M)
        (mt hna_trans₁ hna₁) (mt hperm_trans₂ hnp₂)
        hM.orbit_inter_nonempty
        (fun k a ha => by rw [hsum_eq]; exact hM.orbit_inter_eq k a ha)
  · rintro (⟨hna₁, hna₂⟩ | hp₁ | hp₂)
    · obtain ⟨S, hS⟩ := exists_isGenericCombination_of_hasNoAlgebraicity hcat₁ hcat₂ hna₁ hna₂
      have := hcat₁.1
      exact lift_isGenericCombination S hS
    · obtain ⟨S, hS⟩ := exists_isGenericCombination_of_isPreservedByAllPermutations_left
        hcat₁ hcat₂ hp₁
      have := hcat₂.1
      exact lift_isGenericCombination S hS
    · obtain ⟨S, hS⟩ := exists_isGenericCombination_of_isPreservedByAllPermutations_right
        hcat₁ hcat₂ hp₂
      have := hcat₁.1
      exact lift_isGenericCombination S hS

example : ∃ (M : Type) (S : (Language.order.sum Language.order).Structure M),
    @IsGenericCombination Language.order Language.order
      ℚ (orderStructure ℚ) ℚ (orderStructure ℚ) M S := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (exists_isGenericCombination_iff ℚ ℚ
    isOmegaCategorical_rat_order isOmegaCategorical_rat_order).mpr
    (Or.inl ⟨hasNoAlgebraicity_rat_order, hasNoAlgebraicity_rat_order⟩)

end Existence

end PaperLib.ModelTheory
