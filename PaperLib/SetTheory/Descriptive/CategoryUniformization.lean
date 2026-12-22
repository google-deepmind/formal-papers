/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.BorelUniformization
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable

import PaperLib.SetTheory.Descriptive.OrdinalNorm
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Montgomery–Novikov Category Measurability and Kechris's Category Uniformization Theorem

This module formalizes Borel category approximation of product-measurable sets, the
Montgomery–Novikov theorem on category measurability of vertical sections (Kechris, *Classical
Descriptive Set Theory*, Section 16.A), and Kechris's Category Uniformization Theorem for Borel
relations with Polish vertical fibers (Kechris, *Classical Descriptive Set Theory*, Section 18.B):

1. **Borel category approximation of product-measurable sets**: for any measurable space `X`,
   second-countable Borel space `Y`, and measurable subset `P ⊆ X × Y`, every vertical section
   `Prod.mk x ⁻¹' P` is approximated up to a countable union of nowhere-dense closed sets by an
   open union of countable-basis elements with measurably varying indicator sets in `X`
   (`MeasurableSet.exists_countableBasis_category_approx`).
2. **Montgomery–Novikov category measurability**: every vertical section of `P` has the property of
   Baire (`MeasurableSet.baireMeasurableSet_preimage_prodMk`), and when `Y` is a Baire space, the
   sets `{x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' P)}`, `{x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' P)}`,
   `{x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}`, `{x : X | IsMeagre (Prod.mk x ⁻¹' P)}`, and
   `{x : X | Prod.mk x ⁻¹' P ∈ residual Y}` are measurable in `X`.
3. **Kechris's Category Uniformization Theorem**: when `Y` is a Polish Borel space and
   `P ⊆ X × Y` is measurable, the non-meager-section locus
   `{x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}` is measurable and admits a measurable selector
   `g : {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} → Y` with `(x.1, g x) ∈ P`
   (`Descriptive.exists_measurable_selector_on_not_isMeagre`), yielding measurable relation
   uniformization (`Descriptive.exists_measurableSet_uniformization_not_isMeagre`), global
   measurable selection under everywhere non-meager or comeager sections
   (`Descriptive.exists_measurable_selector_of_forall_not_isMeagre`,
   `Descriptive.exists_measurable_selector_of_forall_mem_residual`), and comeager measurable
   section extraction for comeager product sets via Kuratowski–Ulam
   (`Descriptive.exists_measurable_section_of_mem_residual`), together with concrete benchmark and
   sharpness witnesses on `ℝ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `MeasurableSet.exists_countableBasis_category_approx`: Borel category approximation of
  product-measurable sets over `TopologicalSpace.countableBasis Y`.
- `MeasurableSet.baireMeasurableSet_preimage_prodMk`,
  `MeasurableSet.measurableSet_not_isMeagre_inter_preimage_prodMk`,
  `MeasurableSet.measurableSet_isMeagre_inter_preimage_prodMk`,
  `MeasurableSet.measurableSet_not_isMeagre_preimage_prodMk`,
  `MeasurableSet.measurableSet_isMeagre_preimage_prodMk`,
  `MeasurableSet.measurableSet_mem_residual_preimage_prodMk`: Montgomery–Novikov category
  measurability of vertical sections.
- `Descriptive.exists_measurable_selector_on_not_isMeagre`,
  `Descriptive.exists_measurableSet_uniformization_not_isMeagre`,
  `Descriptive.exists_measurable_selector_of_forall_not_isMeagre`,
  `Descriptive.exists_measurable_selector_of_forall_mem_residual`,
  `Descriptive.exists_measurable_section_of_mem_residual`: Kechris's Category Uniformization
  Theorem and comeager section corollaries.
- `Descriptive.exists_measurable_selector_ne_real`,
  `Descriptive.setOf_not_isMeagre_preimage_eq_real`: concrete benchmark and sharpness witnesses on
  `ℝ`.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Theorems 16.1 and 18.6, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
* [J. C. Oxtoby, *Measure and Category*][oxtoby1980] (1980), Graduate Texts in Mathematics 2,
  doi:10.1007/978-1-4684-9339-9.
* [S. M. Srivastava, *A Course on Borel Sets*][srivastava1998] (1998), Graduate Texts in
  Mathematics 180, doi:10.1007/b98956.
* Assaf Shani, *Generic dichotomy for homomorphisms for $E_0^\mathbb{N}$*, arXiv:2408.01261
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### Borel category approximation of product-measurable sets -/

section TopologicalHelpers

variable {Y : Type*} [TopologicalSpace Y]

private lemma dense_union_interior_compl (U : Set Y) :
    Dense (U ∪ interior Uᶜ) := by
  refine dense_iff_inter_open.mpr fun W hW hWne ↦ ?_
  by_cases hWU : (W ∩ U).Nonempty
  · rcases hWU with ⟨y, hyW, hyU⟩
    exact ⟨y, hyW, Or.inl hyU⟩
  · rw [not_nonempty_iff_eq_empty] at hWU
    have hWsub : W ⊆ interior Uᶜ := by
      refine interior_maximal (fun y hyW hyU ↦ ?_) hW
      have hy : y ∈ W ∩ U := ⟨hyW, hyU⟩
      rw [hWU] at hy
      exact hy.elim
    rcases hWne with ⟨y, hyW⟩
    exact ⟨y, hyW, Or.inr (hWsub hyW)⟩

private lemma isMeagre_iUnion_compl_dense_isOpen {O : ℕ → Set Y}
    (hO : ∀ n : ℕ, IsOpen (O n) ∧ Dense (O n)) :
    IsMeagre (⋃ n : ℕ, (O n)ᶜ) := by
  rw [IsMeagre, compl_iUnion]
  refine countable_iInter_mem.mpr fun n ↦ ?_
  rw [compl_compl]
  exact residual_of_dense_open (hO n).1 (hO n).2

end TopologicalHelpers

section SecondCountableHelpers

variable {X Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]

private lemma iUnion_countableBasis_eq_univ :
    (⋃ b : countableBasis Y, (b : Set Y)) = univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨t, ht, hyt, -⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open (mem_univ y)
    isOpen_univ
  exact ⟨⟨t, ht⟩, hyt⟩

private lemma isOpen_biUnion_countableBasis (S : countableBasis Y → Prop) :
    IsOpen (⋃ (b : countableBasis Y) (_ : S b), (b : Set Y)) :=
  isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ (isBasis_countableBasis Y).isOpen b.property

private lemma interior_compl_biUnion_countableBasis (A : countableBasis Y → Set X) (x : X) :
    let U : Set Y := ⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)
    let A' : countableBasis Y → Set X := fun b ↦
      ⋂ (c : countableBasis Y) (_ : ((b : Set Y) ∩ (c : Set Y)).Nonempty), (A c)ᶜ
    (⋃ (b : countableBasis Y) (_ : x ∈ A' b), (b : Set Y)) = interior Uᶜ := by
  intro U A'
  apply Subset.antisymm
  · refine iUnion₂_subset fun b hb ↦ interior_maximal ?_
      ((isBasis_countableBasis Y).isOpen b.property)
    intro y hyb hyU
    rcases mem_iUnion₂.mp hyU with ⟨c, hxc, hyc⟩
    exact (mem_iInter₂.mp hb) c ⟨y, hyb, hyc⟩ hxc
  · intro y hy
    obtain ⟨t, ht, hyt, htsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy
      isOpen_interior
    refine mem_iUnion₂.mpr ⟨⟨t, ht⟩, mem_iInter₂.mpr fun c ⟨z, hzt, hzc⟩ hxc ↦ ?_, hyt⟩
    exact interior_subset (htsub hzt) (mem_iUnion₂.mpr ⟨c, hxc, hzc⟩)

end SecondCountableHelpers

section CategoryApproximation

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]

private def HasCategoryApprox (P : Set (X × Y)) : Prop :=
  ∃ (A : countableBasis Y → Set X) (D : ℕ → countableBasis Y → Set X),
    (∀ b : countableBasis Y, MeasurableSet (A b)) ∧
    (∀ (n : ℕ) (b : countableBasis Y), MeasurableSet (D n b)) ∧
    ∀ x : X,
      (∀ n : ℕ, IsOpen (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y)) ∧
        Dense (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))) ∧
      symmDiff (Prod.mk x ⁻¹' P) (⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)) ⊆
        ⋃ n : ℕ, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ

private lemma hasCategoryApprox_empty : HasCategoryApprox (∅ : Set (X × Y)) := by
  refine ⟨fun _ ↦ ∅, fun _ _ ↦ univ, fun _ ↦ MeasurableSet.empty,
    fun _ _ ↦ MeasurableSet.univ, fun x ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · have hEq : (⋃ (b : countableBasis Y) (_ : x ∈ (univ : Set X)), (b : Set Y)) = univ := by
      simpa using iUnion_countableBasis_eq_univ (Y := Y)
    rw [hEq]
    exact ⟨isOpen_univ, dense_univ⟩
  · simp

private lemma hasCategoryApprox_compl {P : Set (X × Y)} (hP : HasCategoryApprox P) :
    HasCategoryApprox Pᶜ := by
  have : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
  rcases hP with ⟨A, D, hA, hD, hPx⟩
  let A' : countableBasis Y → Set X := fun b ↦
    ⋂ (c : countableBasis Y) (_ : ((b : Set Y) ∩ (c : Set Y)).Nonempty), (A c)ᶜ
  let D' : ℕ → countableBasis Y → Set X :=
    Nat.rec (fun b ↦ A b ∪ A' b) (fun n _ b ↦ D n b)
  have hA'_meas : ∀ b : countableBasis Y, MeasurableSet (A' b) := fun b ↦
    MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦ (hA c).compl
  have hD'_meas : ∀ (n : ℕ) (b : countableBasis Y), MeasurableSet (D' n b) := by
    intro n b
    cases n with
    | zero => exact (hA b).union (hA'_meas b)
    | succ n => exact hD n b
  refine ⟨A', D', hA'_meas, hD'_meas, fun x ↦ ?_⟩
  let U : Set Y := ⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)
  have hU_open : IsOpen U := isOpen_biUnion_countableBasis (fun b ↦ x ∈ A b)
  have hA'_eq : (⋃ (b : countableBasis Y) (_ : x ∈ A' b), (b : Set Y)) = interior Uᶜ :=
    interior_compl_biUnion_countableBasis A x
  have hD0_eq : (⋃ (b : countableBasis Y) (_ : x ∈ D' 0 b), (b : Set Y)) = U ∪ interior Uᶜ := by
    rw [← hA'_eq]
    ext y
    simp only [D', U, mem_iUnion, mem_union, exists_prop]
    change (∃ b, (x ∈ A b ∨ x ∈ A' b) ∧ y ∈ (b : Set Y)) ↔
      (∃ b, x ∈ A b ∧ y ∈ (b : Set Y)) ∨ ∃ b, x ∈ A' b ∧ y ∈ (b : Set Y)
    simp only [or_and_right, exists_or]
  refine ⟨fun n ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      rw [hD0_eq]
      exact ⟨hU_open.union isOpen_interior, dense_union_interior_compl U⟩
    | succ n => exact (hPx x).1 n
  · rw [hA'_eq]
    intro y hy
    have hcompl_pre : Prod.mk x ⁻¹' Pᶜ = (Prod.mk x ⁻¹' P)ᶜ := rfl
    rw [hcompl_pre] at hy
    have htri : y ∈ symmDiff (Prod.mk x ⁻¹' P)ᶜ Uᶜ ∪ symmDiff Uᶜ (interior Uᶜ) :=
      symmDiff_triangle (Prod.mk x ⁻¹' P)ᶜ Uᶜ (interior Uᶜ) hy
    rcases htri with hy1 | hy2
    · have hy1' : y ∈ symmDiff (Prod.mk x ⁻¹' P) U := by
        simp only [mem_symmDiff, mem_compl_iff] at hy1 ⊢
        tauto
      have hyD := (hPx x).2 hy1'
      rcases mem_iUnion.mp hyD with ⟨n, hyn⟩
      exact mem_iUnion.mpr ⟨n + 1, hyn⟩
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      rw [hD0_eq]
      rcases hy2 with ⟨hyUc, hyNotInt⟩ | ⟨hyInt, hyNotUc⟩
      · exact fun hmem ↦ hmem.elim (fun hyU ↦ hyUc hyU) (fun hyI ↦ hyNotInt hyI)
      · exact False.elim (hyNotUc (interior_subset hyInt))

private lemma hasCategoryApprox_iUnion {f : ℕ → Set (X × Y)}
    (hf : ∀ m : ℕ, HasCategoryApprox (f m)) :
    HasCategoryApprox (⋃ m : ℕ, f m) := by
  choose A D hA hD hfx using hf
  let A_u : countableBasis Y → Set X := fun b ↦ ⋃ m : ℕ, A m b
  let D_u : ℕ → countableBasis Y → Set X := fun k b ↦ D (Nat.unpair k).1 (Nat.unpair k).2 b
  refine ⟨A_u, D_u, fun b ↦ MeasurableSet.iUnion (fun m ↦ hA m b),
    fun k b ↦ hD (Nat.unpair k).1 (Nat.unpair k).2 b, fun x ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · exact (hfx (Nat.unpair k).1 x).1 (Nat.unpair k).2
  · intro y hy
    have hU_eq : (⋃ (b : countableBasis Y) (_ : x ∈ A_u b), (b : Set Y)) =
        ⋃ m : ℕ, ⋃ (b : countableBasis Y) (_ : x ∈ A m b), (b : Set Y) := by
      ext z
      simp only [A_u, mem_iUnion, exists_prop]
      exact ⟨fun ⟨b, ⟨m, hm⟩, hz⟩ ↦ ⟨m, b, hm, hz⟩, fun ⟨m, b, hm, hz⟩ ↦ ⟨b, ⟨m, hm⟩, hz⟩⟩
    have hP_eq : Prod.mk x ⁻¹' (⋃ m : ℕ, f m) = ⋃ m : ℕ, Prod.mk x ⁻¹' f m := preimage_iUnion
    rw [hU_eq, hP_eq] at hy
    have h_ex : ∃ m : ℕ,
        y ∈ symmDiff (Prod.mk x ⁻¹' f m)
          (⋃ (b : countableBasis Y) (_ : x ∈ A m b), (b : Set Y)) := by
      rcases hy with ⟨hyP, hyNotU⟩ | ⟨hyU, hyNotP⟩
      · rcases mem_iUnion.mp hyP with ⟨m, hym⟩
        exact ⟨m, Or.inl ⟨hym, fun hmU ↦ hyNotU (mem_iUnion.mpr ⟨m, hmU⟩)⟩⟩
      · rcases mem_iUnion.mp hyU with ⟨m, hmU⟩
        exact ⟨m, Or.inr ⟨hmU, fun hym ↦ hyNotP (mem_iUnion.mpr ⟨m, hym⟩)⟩⟩
    rcases h_ex with ⟨m, hym⟩
    rcases mem_iUnion.mp ((hfx m x).2 hym) with ⟨n, hyn⟩
    refine mem_iUnion.mpr ⟨Nat.pair m n, ?_⟩
    simpa [D_u, Nat.unpair_pair] using hyn

private lemma hasCategoryApprox_prod_univ {S : Set X} (hS : MeasurableSet S) :
    HasCategoryApprox (S ×ˢ (univ : Set Y)) := by
  refine ⟨fun _ ↦ S, fun _ _ ↦ univ, fun _ ↦ hS, fun _ _ ↦ MeasurableSet.univ,
    fun x ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · have hEq : (⋃ (b : countableBasis Y) (_ : x ∈ (univ : Set X)), (b : Set Y)) = univ := by
      simpa using iUnion_countableBasis_eq_univ (Y := Y)
    rw [hEq]
    exact ⟨isOpen_univ, dense_univ⟩
  · have hpre : Prod.mk x ⁻¹' (S ×ˢ (univ : Set Y)) =
        ⋃ (b : countableBasis Y) (_ : x ∈ S), (b : Set Y) := by
      by_cases hx : x ∈ S
      · have h1 : Prod.mk x ⁻¹' (S ×ˢ (univ : Set Y)) = univ := by ext y; simp [hx]
        have h2 : (⋃ (b : countableBasis Y) (_ : x ∈ S), (b : Set Y)) = univ := by
          simpa [hx] using iUnion_countableBasis_eq_univ (Y := Y)
        rw [h1, h2]
      · ext y; simp [hx]
    rw [hpre, symmDiff_self]; exact empty_subset _

private lemma hasCategoryApprox_univ_prod_isOpen {V : Set Y} (hV : IsOpen V) :
    HasCategoryApprox ((univ : Set X) ×ˢ V) := by
  classical
  let A : countableBasis Y → Set X := fun b ↦ if (b : Set Y) ⊆ V then univ else ∅
  have hA : ∀ b : countableBasis Y, MeasurableSet (A b) := fun b ↦ by
    dsimp [A]; split_ifs <;> simp
  refine ⟨A, fun _ _ ↦ univ, hA, fun _ _ ↦ MeasurableSet.univ, fun x ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · have hEq : (⋃ (b : countableBasis Y) (_ : x ∈ (univ : Set X)), (b : Set Y)) = univ := by
      simpa using iUnion_countableBasis_eq_univ (Y := Y)
    rw [hEq]; exact ⟨isOpen_univ, dense_univ⟩
  · have hpre : Prod.mk x ⁻¹' ((univ : Set X) ×ˢ V) = V := by ext y; simp
    have hU : (⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)) = V := by
      apply Subset.antisymm
      · refine iUnion₂_subset fun b hb ↦ ?_
        dsimp [A] at hb; split_ifs at hb with hsub
        · exact hsub
        · exact False.elim hb
      · intro y hyV
        obtain ⟨t, ht, hyt, htsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hyV hV
        exact mem_iUnion₂.mpr ⟨⟨t, ht⟩, by simp [A, htsub], hyt⟩
    rw [hpre, hU, symmDiff_self]; exact empty_subset _

@[instance_reducible]
private def categoryApproxMeasurableSpace : MeasurableSpace (X × Y) where
  MeasurableSet' := HasCategoryApprox
  measurableSet_empty := hasCategoryApprox_empty
  measurableSet_compl _ := hasCategoryApprox_compl
  measurableSet_iUnion _ := hasCategoryApprox_iUnion

section BorelY

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Borel category approximation of product-measurable sets**: for any measurable space `X`,
second-countable Borel space `Y`, and measurable set `P ⊆ X × Y`, there exist measurable indicator
families `A : countableBasis Y → Set X` and `D : ℕ → countableBasis Y → Set X` such that for every
`x : X`, each `⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y)` is dense open in `Y` and
`Prod.mk x ⁻¹' P` differs from the open set `⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)`
only inside `⋃ n, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ`. -/
theorem MeasurableSet.exists_countableBasis_category_approx {P : Set (X × Y)}
    (hP : MeasurableSet P) :
    ∃ (A : countableBasis Y → Set X) (D : ℕ → countableBasis Y → Set X),
      (∀ b : countableBasis Y, MeasurableSet (A b)) ∧
      (∀ (n : ℕ) (b : countableBasis Y), MeasurableSet (D n b)) ∧
      ∀ x : X,
        (∀ n : ℕ, IsOpen (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y)) ∧
          Dense (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))) ∧
        symmDiff (Prod.mk x ⁻¹' P) (⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)) ⊆
          ⋃ n : ℕ, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ := by
  suffices hle : (Prod.instMeasurableSpace : MeasurableSpace (X × Y)) ≤
      categoryApproxMeasurableSpace (X := X) (Y := Y) from hle P hP
  refine sup_le ?_ ?_
  · rintro _ ⟨S, hS, rfl⟩
    have hEq : Prod.fst ⁻¹' S = S ×ˢ (univ : Set Y) := by
      ext ⟨x, y⟩
      simp
    rw [hEq]
    exact hasCategoryApprox_prod_univ hS
  · rw [BorelSpace.measurable_eq (α := Y),
      (isBasis_countableBasis Y).borel_eq_generateFrom, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨V, hV, rfl⟩
    have hEq : Prod.snd ⁻¹' V = (univ : Set X) ×ˢ V := by
      ext ⟨x, y⟩
      simp
    rw [hEq]
    exact hasCategoryApprox_univ_prod_isOpen ((isBasis_countableBasis Y).isOpen hV)

/-! ### Montgomery–Novikov category measurability theorem -/

/-- Every vertical section `Prod.mk x ⁻¹' P` of a product-measurable set `P ⊆ X × Y` with
second-countable Borel fiber `Y` has the property of Baire (`BaireMeasurableSet`). -/
theorem MeasurableSet.baireMeasurableSet_preimage_prodMk {P : Set (X × Y)} (hP : MeasurableSet P)
    (x : X) : BaireMeasurableSet (Prod.mk x ⁻¹' P) := by
  obtain ⟨A, D, -, -, hPx⟩ := hP.exists_countableBasis_category_approx
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  refine ⟨⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y),
    isOpen_biUnion_countableBasis (fun b ↦ x ∈ A b), ?_⟩
  rw [Filter.eventuallyEqSet_iff]
  have hM : IsMeagre (⋃ n : ℕ, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ) :=
    isMeagre_iUnion_compl_dense_isOpen (hPx x).1
  filter_upwards [hM] with y hy
  by_contra hiff
  apply hy
  apply (hPx x).2
  simp only [mem_symmDiff]
  tauto

section BaireY

variable [BaireSpace Y]

/-- **Montgomery–Novikov category measurability theorem (localized form)**: for any measurable space
`X`, second-countable Borel Baire space `Y`, measurable set `P ⊆ X × Y`, and open set `U ⊆ Y`, the
set `{x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' P)}` is measurable in `X`. -/
@[measurability]
theorem MeasurableSet.measurableSet_not_isMeagre_inter_preimage_prodMk {P : Set (X × Y)}
    (hP : MeasurableSet P) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' P)} := by
  have : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
  obtain ⟨A, D, hA, -, hPx⟩ := hP.exists_countableBasis_category_approx
  have hEq : {x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' P)} =
      ⋃ (b : countableBasis Y) (_ : (U ∩ (b : Set Y)).Nonempty), A b := by
    ext x
    let Ux : Set Y := ⋃ (b : countableBasis Y) (_ : x ∈ A b), (b : Set Y)
    have hUx_open : IsOpen Ux := isOpen_biUnion_countableBasis (fun b ↦ x ∈ A b)
    have hM : IsMeagre (⋃ n : ℕ, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ) :=
      isMeagre_iUnion_compl_dense_isOpen (hPx x).1
    have hsymm_sub : symmDiff (U ∩ Prod.mk x ⁻¹' P) (U ∩ Ux) ⊆
        ⋃ n : ℕ, (⋃ (b : countableBasis Y) (_ : x ∈ D n b), (b : Set Y))ᶜ := by
      intro y hy
      apply (hPx x).2
      rcases hy with ⟨⟨hyU, hyP⟩, hyNot⟩ | ⟨⟨hyU, hyUx⟩, hyNot⟩
      · exact Or.inl ⟨hyP, fun hyUx ↦ hyNot ⟨hyU, hyUx⟩⟩
      · exact Or.inr ⟨hyUx, fun hyP ↦ hyNot ⟨hyU, hyP⟩⟩
    have h_meagre_iff : IsMeagre (U ∩ Prod.mk x ⁻¹' P) ↔ IsMeagre (U ∩ Ux) := by
      constructor <;> intro hm
      · refine (hm.union (hM.mono hsymm_sub)).mono fun y hy ↦ ?_
        by_cases hyP : y ∈ U ∩ Prod.mk x ⁻¹' P
        · exact Or.inl hyP
        · exact Or.inr (Or.inr ⟨hy, hyP⟩)
      · refine (hm.union (hM.mono hsymm_sub)).mono fun y hy ↦ ?_
        by_cases hyU : y ∈ U ∩ Ux
        · exact Or.inl hyU
        · exact Or.inr (Or.inl ⟨hy, hyU⟩)
    have h_nonmeagre_iff : ¬ IsMeagre (U ∩ Ux) ↔ (U ∩ Ux).Nonempty := by
      constructor
      · intro hnm
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        rw [hne] at hnm
        exact hnm IsMeagre.empty
      · exact not_isMeagre_of_isOpen (hU.inter hUx_open)
    have h_nonempty_iff : (U ∩ Ux).Nonempty ↔
        ∃ b : countableBasis Y, (U ∩ (b : Set Y)).Nonempty ∧ x ∈ A b := by
      constructor
      · rintro ⟨y, hyU, hyUx⟩
        rcases mem_iUnion₂.mp hyUx with ⟨b, hxb, hyb⟩
        exact ⟨b, ⟨y, hyU, hyb⟩, hxb⟩
      · rintro ⟨b, ⟨y, hyU, hyb⟩, hxb⟩
        exact ⟨y, hyU, mem_iUnion₂.mpr ⟨b, hxb, hyb⟩⟩
    simp only [mem_ofPred_eq, h_meagre_iff, h_nonmeagre_iff, h_nonempty_iff, mem_iUnion,
      exists_prop]
  rw [hEq]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ hA b

/-- **Montgomery–Novikov category measurability theorem (localized meager form)**: for any
measurable space `X`, second-countable Borel Baire space `Y`, measurable set `P ⊆ X × Y`, and open
set `U ⊆ Y`, the set `{x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' P)}` is measurable in `X`. -/
@[measurability]
theorem MeasurableSet.measurableSet_isMeagre_inter_preimage_prodMk {P : Set (X × Y)}
    (hP : MeasurableSet P) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' P)} := by
  have hEq : {x : X | IsMeagre (U ∩ Prod.mk x ⁻¹' P)} =
      {x : X | ¬ IsMeagre (U ∩ Prod.mk x ⁻¹' P)}ᶜ := by
    ext x
    simp
  rw [hEq]
  exact (hP.measurableSet_not_isMeagre_inter_preimage_prodMk hU).compl

/-- **Montgomery–Novikov category measurability theorem (non-meager section locus)**: for any
measurable space `X`, second-countable Borel Baire space `Y`, and measurable set `P ⊆ X × Y`, the
set `{x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}` is measurable in `X`. -/
@[measurability]
theorem MeasurableSet.measurableSet_not_isMeagre_preimage_prodMk {P : Set (X × Y)}
    (hP : MeasurableSet P) :
    MeasurableSet {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} := by
  simpa using hP.measurableSet_not_isMeagre_inter_preimage_prodMk isOpen_univ

/-- **Montgomery–Novikov category measurability theorem (meager section locus)**: for any measurable
space `X`, second-countable Borel Baire space `Y`, and measurable set `P ⊆ X × Y`, the set
`{x : X | IsMeagre (Prod.mk x ⁻¹' P)}` is measurable in `X`. -/
@[measurability]
theorem MeasurableSet.measurableSet_isMeagre_preimage_prodMk {P : Set (X × Y)}
    (hP : MeasurableSet P) :
    MeasurableSet {x : X | IsMeagre (Prod.mk x ⁻¹' P)} := by
  simpa using hP.measurableSet_isMeagre_inter_preimage_prodMk isOpen_univ

/-- **Montgomery–Novikov category measurability theorem (comeager section locus)**: for any
measurable space `X`, second-countable Borel Baire space `Y`, and measurable set `P ⊆ X × Y`, the
set `{x : X | Prod.mk x ⁻¹' P ∈ residual Y}` is measurable in `X`. -/
@[measurability]
theorem MeasurableSet.measurableSet_mem_residual_preimage_prodMk {P : Set (X × Y)}
    (hP : MeasurableSet P) :
    MeasurableSet {x : X | Prod.mk x ⁻¹' P ∈ residual Y} := by
  have hEq : {x : X | Prod.mk x ⁻¹' P ∈ residual Y} =
      {x : X | IsMeagre (Prod.mk x ⁻¹' Pᶜ)} := by
    ext x
    simp only [mem_ofPred_eq, IsMeagre, preimage_compl, compl_compl]
  rw [hEq]
  exact hP.compl.measurableSet_isMeagre_preimage_prodMk

end BaireY

end BorelY

end CategoryApproximation

/-! ### Kechris's Category Uniformization Theorem -/

namespace Descriptive

section MetricBasisHelpers

section BasisDiam

variable {Z : Type*} [MetricSpace Z] [SecondCountableTopology Z]

private lemma exists_countableBasis_subset_diam_lt {W : Set Z} (hW_open : IsOpen W)
    (hW_ne : W.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : countableBasis Z, (b : Set Z).Nonempty ∧ closure (b : Set Z) ⊆ W ∧
      Bornology.IsBounded (b : Set Z) ∧ Metric.diam (b : Set Z) < ε := by
  rcases hW_ne with ⟨y, hyW⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hyW)
  let r : ℝ := min r₀ (ε / 4)
  have hr_pos : 0 < r := lt_min hr₀_pos (by linarith)
  obtain ⟨t, ht, hyt, htsub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
    (Metric.mem_ball_self hr_pos) Metric.isOpen_ball
  have hcl_sub_cb : closure t ⊆ Metric.closedBall y r :=
    closure_minimal (htsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hcl_sub_W : closure t ⊆ W :=
    hcl_sub_cb.trans ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hr₀_sub)
  have hbnd : Bornology.IsBounded t := Metric.isBounded_ball.subset htsub
  have hdiam : Metric.diam t < ε := by
    have h1 : Metric.diam t ≤ Metric.diam (Metric.ball y r) :=
      Metric.diam_mono htsub Metric.isBounded_ball
    have h2 : Metric.diam (Metric.ball y r) ≤ 2 * r := Metric.diam_ball hr_pos.le
    have h3 : r ≤ ε / 4 := min_le_right _ _
    linarith
  exact ⟨⟨t, ht⟩, ⟨y, hyt⟩, hcl_sub_W, hbnd, hdiam⟩

end BasisDiam

variable {S Z : Type*} [MeasurableSpace S] [MetricSpace Z] [SecondCountableTopology Z]

private structure BasisApproxStep (m : ℕ) where
  fn : S → countableBasis Z
  measurable : @Measurable S (countableBasis Z) _ ⊤ fn
  nonempty : ∀ x : S, (fn x : Set Z).Nonempty
  bounded : ∀ x : S, Bornology.IsBounded (fn x : Set Z)
  diam_lt : ∀ x : S, Metric.diam (fn x : Set Z) < (1 / 2 : ℝ) ^ m

private noncomputable def basisApproxZero
    (A : countableBasis Z → Set S) (hA : ∀ b : countableBasis Z, MeasurableSet (A b))
    (hUx_ne : ∀ x : S, (⋃ (b : countableBasis Z) (_ : x ∈ A b), (b : Set Z)).Nonempty) :
    {s : BasisApproxStep (S := S) (Z := Z) 0 //
      ∀ x : S, closure (s.fn x : Set Z) ⊆
        ⋃ (b : countableBasis Z) (_ : x ∈ A b), (b : Set Z)} := by
  let B := countableBasis Z
  have : Countable B := (countable_countableBasis Z).to_subtype
  let instB : MeasurableSpace B := ⊤
  let F₀ : S → Set (B × B) := fun x ↦
    {p : B × B | x ∈ A p.1 ∧ (p.2 : Set Z).Nonempty ∧ closure (p.2 : Set Z) ⊆ (p.1 : Set Z) ∧
      Bornology.IsBounded (p.2 : Set Z) ∧ Metric.diam (p.2 : Set Z) < (1 / 2 : ℝ) ^ (0 : ℕ)}
  have hF₀_ne : ∀ x : S, (F₀ x).Nonempty := by
    intro x
    rcases hUx_ne x with ⟨y, hyUx⟩
    rcases mem_iUnion₂.mp hyUx with ⟨c, hxc, hyc⟩
    obtain ⟨b₀, hb₀_ne, hb₀_cl, hb₀_bnd, hb₀_diam⟩ :=
      exists_countableBasis_subset_diam_lt ((isBasis_countableBasis Z).isOpen c.property) ⟨y, hyc⟩
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 : ℕ))
    exact ⟨(c, b₀), hxc, hb₀_ne, hb₀_cl, hb₀_bnd, hb₀_diam⟩
  have hF₀_meas : ∀ p : B × B, MeasurableSet {x : S | p ∈ F₀ x} := by
    rintro ⟨c, _⟩
    exact (hA c).inter (MeasurableSet.const _)
  let sel₀ : S → B × B := canonicalMeasurableSelector F₀ hF₀_ne
  have hsel₀_meas : Measurable sel₀ := measurable_canonicalMeasurableSelector hF₀_ne hF₀_meas
  have hsel₀_mem : ∀ x : S, sel₀ x ∈ F₀ x := canonicalMeasurableSelector_mem F₀ hF₀_ne
  refine ⟨⟨fun x ↦ (sel₀ x).2, measurable_snd.comp hsel₀_meas,
    fun x ↦ (hsel₀_mem x).2.1, fun x ↦ (hsel₀_mem x).2.2.2.1, fun x ↦ (hsel₀_mem x).2.2.2.2⟩,
    fun x ↦ ?_⟩
  have hm := hsel₀_mem x
  exact hm.2.2.1.trans
    (subset_iUnion₂ (s := fun (b : B) (_ : x ∈ A b) ↦ (b : Set Z)) (sel₀ x).1 hm.1)

private noncomputable def basisApproxNext
    (D : countableBasis Z → Set S) (hD : ∀ b : countableBasis Z, MeasurableSet (D b))
    (hDense : ∀ x : S, Dense (⋃ (b : countableBasis Z) (_ : x ∈ D b), (b : Set Z)))
    {m : ℕ} (prev : BasisApproxStep (S := S) (Z := Z) m) :
    {s : BasisApproxStep (S := S) (Z := Z) (m + 1) //
      ∀ x : S, closure (s.fn x : Set Z) ⊆
        (prev.fn x : Set Z) ∩ ⋃ (b : countableBasis Z) (_ : x ∈ D b), (b : Set Z)} := by
  let B := countableBasis Z
  have : Countable B := (countable_countableBasis Z).to_subtype
  let instB : MeasurableSpace B := ⊤
  let hprev_meas : Measurable prev.fn := prev.measurable
  let Fm : S → Set (B × B) := fun x ↦
    {p : B × B | x ∈ D p.1 ∧ (p.2 : Set Z).Nonempty ∧
      closure (p.2 : Set Z) ⊆ (prev.fn x : Set Z) ∩ (p.1 : Set Z) ∧
      Bornology.IsBounded (p.2 : Set Z) ∧
      Metric.diam (p.2 : Set Z) < (1 / 2 : ℝ) ^ (m + 1)}
  have hFm_ne : ∀ x : S, (Fm x).Nonempty := by
    intro x
    have hβx_open : IsOpen (prev.fn x : Set Z) :=
        (isBasis_countableBasis Z).isOpen (prev.fn x).property
    obtain ⟨y, hyβ, hyO⟩ := (hDense x).inter_open_nonempty (prev.fn x : Set Z) hβx_open
      (prev.nonempty x)
    rcases mem_iUnion₂.mp hyO with ⟨d, hxd, hyd⟩
    obtain ⟨b', hb'_ne, hb'_cl, hb'_bnd, hb'_diam⟩ :=
      exists_countableBasis_subset_diam_lt
        (hβx_open.inter ((isBasis_countableBasis Z).isOpen d.property))
        ⟨y, hyβ, hyd⟩ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1))
    exact ⟨(d, b'), hxd, hb'_ne, hb'_cl, hb'_bnd, hb'_diam⟩
  have hFm_meas : ∀ p : B × B, MeasurableSet {x : S | p ∈ Fm x} := by
    rintro ⟨d, b'⟩
    have hcl_meas : MeasurableSet
        {x : S | closure (b' : Set Z) ⊆ (prev.fn x : Set Z) ∩ (d : Set Z)} :=
      @hprev_meas {b : B | closure (b' : Set Z) ⊆ (b : Set Z) ∩ (d : Set Z)} trivial
    have hEq : {x : S | (d, b') ∈ Fm x} =
        D d ∩ ({_x : S | (b' : Set Z).Nonempty} ∩
          ({x : S | closure (b' : Set Z) ⊆ (prev.fn x : Set Z) ∩ (d : Set Z)} ∩
            {_x : S | Bornology.IsBounded (b' : Set Z) ∧
              Metric.diam (b' : Set Z) < (1 / 2 : ℝ) ^ (m + 1)})) := by
      ext x
      simp only [Fm, mem_ofPred_eq, mem_inter_iff]
    rw [hEq]
    exact (hD d).inter ((MeasurableSet.const _).inter (hcl_meas.inter (MeasurableSet.const _)))
  let selm : S → B × B := canonicalMeasurableSelector Fm hFm_ne
  have hselm_meas : Measurable selm := measurable_canonicalMeasurableSelector hFm_ne hFm_meas
  have hselm_mem : ∀ x : S, selm x ∈ Fm x := canonicalMeasurableSelector_mem Fm hFm_ne
  refine ⟨⟨fun x ↦ (selm x).2, measurable_snd.comp hselm_meas,
    fun x ↦ (hselm_mem x).2.1, fun x ↦ (hselm_mem x).2.2.2.1, fun x ↦ (hselm_mem x).2.2.2.2⟩,
    fun x ↦ ?_⟩
  have hm := hselm_mem x
  refine hm.2.2.1.trans (inter_subset_inter_right _ ?_)
  exact subset_iUnion₂ (s := fun (b : B) (_ : x ∈ D b) ↦ (b : Set Z)) (selm x).1 hm.1

end MetricBasisHelpers

section CategoryUniformization

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **Kechris's Category Uniformization Theorem**: for any measurable space `X`, Polish Borel space
`Y`, and measurable set `P ⊆ X × Y`, the non-meager-section locus
`{x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}` is measurable in `X` and admits a measurable selector
`g : {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} → Y` with `(x.1, g x) ∈ P` for all `x`. -/
theorem exists_measurable_selector_on_not_isMeagre {P : Set (X × Y)} (hP : MeasurableSet P) :
    MeasurableSet {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} ∧
      ∃ g : {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} → Y,
        Measurable g ∧ ∀ x, (x.val, g x) ∈ P := by
  let S : Set X := {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}
  have hS_meas : MeasurableSet S := hP.measurableSet_not_isMeagre_preimage_prodMk
  refine ⟨hS_meas, ?_⟩
  rcases isEmpty_or_nonempty S with hEmpty | hS_ne
  · refine ⟨fun x ↦ (IsEmpty.false x).elim, fun _ _ ↦ ?_, fun x ↦ (IsEmpty.false x).elim⟩
    convert MeasurableSet.empty
    exact eq_empty_of_isEmpty _
  obtain ⟨x₀⟩ := hS_ne
  have hY_ne : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have hsub : Prod.mk x₀.val ⁻¹' P = ∅ := eq_empty_of_isEmpty _
    exact x₀.property (hsub ▸ IsMeagre.empty)
  let instCM := upgradeIsCompletelyMetrizable Y
  let B := countableBasis Y
  have : Countable B := (countable_countableBasis Y).to_subtype
  let instB : MeasurableSpace B := ⊤
  obtain ⟨A, D, hA, hD, hPx⟩ := hP.exists_countableBasis_category_approx
  let A_S : B → Set S := fun b ↦ Subtype.val ⁻¹' A b
  let D_S : ℕ → B → Set S := fun n b ↦ Subtype.val ⁻¹' D n b
  have hA_S : ∀ b : B, MeasurableSet (A_S b) := fun b ↦ measurable_subtypeVal (hA b)
  have hD_S : ∀ (n : ℕ) (b : B), MeasurableSet (D_S n b) :=
    fun n b ↦ measurable_subtypeVal (hD n b)
  let Ux : S → Set Y := fun x ↦ ⋃ (b : B) (_ : x ∈ A_S b), (b : Set Y)
  let Ox : ℕ → S → Set Y := fun n x ↦ ⋃ (b : B) (_ : x ∈ D_S n b), (b : Set Y)
  have hOx_dense : ∀ (n : ℕ) (x : S), Dense (Ox n x) := fun n x ↦ ((hPx x.val).1 n).2
  have hUx_ne : ∀ x : S, (Ux x).Nonempty := by
    intro x
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hM : IsMeagre (⋃ n : ℕ, (Ox n x)ᶜ) :=
      isMeagre_iUnion_compl_dense_isOpen (hPx x.val).1
    have hsub : Prod.mk x.val ⁻¹' P ⊆ ⋃ n : ℕ, (Ox n x)ᶜ := by
      intro y hyP
      apply (hPx x.val).2
      change y ∈ symmDiff (Prod.mk x.val ⁻¹' P) (Ux x)
      rw [hne]
      exact Or.inl ⟨hyP, notMem_empty y⟩
    exact x.property (hM.mono hsub)
  let step₀ := basisApproxZero A_S hA_S hUx_ne
  let chain : ∀ m : ℕ, BasisApproxStep (S := S) (Z := Y) m :=
    Nat.rec step₀.val (fun m ih ↦ (basisApproxNext (D_S m) (hD_S m) (hOx_dense m) ih).val)
  have hchain_succ : ∀ (m : ℕ) (x : S),
      closure ((chain (m + 1)).fn x : Set Y) ⊆ ((chain m).fn x : Set Y) ∩ Ox m x :=
    fun m x ↦ (basisApproxNext (D_S m) (hD_S m) (hOx_dense m) (chain m)).property x
  have hchain_mono : ∀ {m k : ℕ}, m ≤ k → ∀ x : S,
      closure ((chain k).fn x : Set Y) ⊆ closure ((chain m).fn x : Set Y) := by
    intro m k hmk x
    induction hmk with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact ((hchain_succ k x).trans inter_subset_left).trans (subset_closure.trans ih)
  classical
  let pt : B → Y := fun b ↦
    if hb : (b : Set Y).Nonempty then hb.some else Classical.arbitrary Y
  have hpt_mem : ∀ {b : B}, (b : Set Y).Nonempty → pt b ∈ (b : Set Y) := by
    intro b hb
    simp only [pt, hb, ↓reduceDIte]
    exact hb.choose_spec
  let f : ℕ → S → Y := fun m x ↦ pt ((chain m).fn x)
  have hf_meas : ∀ m : ℕ, Measurable (f m) := by
    intro m
    have hpt_meas : Measurable pt := measurable_of_countable pt
    exact hpt_meas.comp (chain m).measurable
  have hf_mem_cl : ∀ {m k : ℕ}, m ≤ k → ∀ x : S,
      f k x ∈ closure ((chain m).fn x : Set Y) := by
    intro m k hmk x
    exact hchain_mono hmk x (subset_closure (hpt_mem ((chain k).nonempty x)))
  have hf_cauchy : ∀ x : S, CauchySeq (fun m ↦ f m x) := by
    intro x
    refine cauchySeq_of_le_tendsto_0 (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    intro m k N hm hk
    have hbnd : Bornology.IsBounded (closure ((chain N).fn x : Set Y)) :=
      ((chain N).bounded x).closure
    have hdist : dist (f m x) (f k x) ≤ Metric.diam (closure ((chain N).fn x : Set Y)) :=
      Metric.dist_le_diam_of_mem hbnd (hf_mem_cl hm x) (hf_mem_cl hk x)
    rw [Metric.diam_closure] at hdist
    exact hdist.trans ((chain N).diam_lt x).le
  have hf_conv : ∀ x : S, ∃ y : Y, Tendsto (fun m ↦ f m x) atTop (𝓝 y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hf_cauchy x)
  choose g hg_tendsto using hf_conv
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hg_tendsto)
  refine ⟨g, hg_meas, fun x ↦ ?_⟩
  have hg_in_cl : ∀ m : ℕ, g x ∈ closure ((chain m).fn x : Set Y) := by
    intro m
    refine isClosed_closure.mem_of_tendsto (hg_tendsto x) ?_
    filter_upwards [eventually_ge_atTop m] with k hmk
    exact hf_mem_cl hmk x
  have hg_in_Ux : g x ∈ Ux x := step₀.property x (hg_in_cl 0)
  have hg_in_Ox : ∀ m : ℕ, g x ∈ Ox m x := fun m ↦
    ((hchain_succ m x).trans inter_subset_right) (hg_in_cl (m + 1))
  by_contra hg_notP
  have hg_symm : g x ∈ symmDiff (Prod.mk x.val ⁻¹' P) (Ux x) :=
    Or.inr ⟨hg_in_Ux, hg_notP⟩
  rcases mem_iUnion.mp ((hPx x.val).2 hg_symm) with ⟨m, hgm⟩
  exact hgm (hg_in_Ox m)

/-- **Measurable relation uniformization on the non-meager-section locus**: for any measurable
space `X`, Polish Borel space `Y`, and measurable set `P ⊆ X × Y`, there exists a measurable subset
`P_star ⊆ X × Y` that uniformizes `P ∩ Prod.fst ⁻¹' {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}` and
satisfies `P_star ⊆ P`. -/
theorem exists_measurableSet_uniformization_not_isMeagre {P : Set (X × Y)}
    (hP : MeasurableSet P) :
    ∃ P_star : Set (X × Y), MeasurableSet P_star ∧
      IsUniformization P_star (P ∩ Prod.fst ⁻¹' {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}) ∧
      P_star ⊆ P := by
  obtain ⟨hS_meas, g, hg_meas, hgP⟩ := exists_measurable_selector_on_not_isMeagre hP
  let S : Set X := {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)}
  rcases isEmpty_or_nonempty S with hEmpty | hS_ne
  · refine ⟨∅, MeasurableSet.empty, ?_, empty_subset _⟩
    refine ⟨empty_subset _, ?_, fun _ _ _ h _ ↦ h.elim⟩
    rintro x ⟨y, -, hxS⟩
    exact (IsEmpty.false (⟨x, hxS⟩ : S)).elim
  obtain ⟨x₀⟩ := hS_ne
  let y₀ : Y := g x₀
  classical
  let G : X → Y := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else y₀
  have hG_meas : Measurable G := by
    intro T hT
    have hEq : G ⁻¹' T = Subtype.val '' (g ⁻¹' T) ∪ (Sᶜ ∩ {_x : X | y₀ ∈ T}) := by
      ext x
      by_cases hx : x ∈ S
      · simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, G, hx, ↓reduceDIte,
          not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, G, hx, ↓reduceDIte,
          not_false_eq_true, true_and]
        exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨hxS, _⟩ ↦ (hx hxS).elim) id⟩
    rw [hEq]
    exact ((MeasurableEmbedding.subtypeVal hS_meas).measurableSet_image.mpr (hg_meas hT)).union
      (hS_meas.compl.inter (MeasurableSet.const _))
  let P_star : Set (X × Y) := (S ×ˢ (univ : Set Y)) ∩ {p : X × Y | G p.1 = p.2}
  have hP_star_meas : MeasurableSet P_star :=
    (hS_meas.prod MeasurableSet.univ).inter
      (measurableSet_eq_fun (hG_meas.comp measurable_fst) measurable_snd)
  have hsub_inter : P_star ⊆ P ∩ Prod.fst ⁻¹' S := by
    rintro ⟨x, y⟩ ⟨⟨hxS, -⟩, hGy⟩
    change G x = y at hGy
    simp only [G, hxS, ↓reduceDIte] at hGy
    rw [← hGy]
    exact ⟨hgP ⟨x, hxS⟩, hxS⟩
  refine ⟨P_star, hP_star_meas, ⟨hsub_inter, ?_, ?_⟩, hsub_inter.trans inter_subset_left⟩
  · rintro x ⟨_, -, hxS⟩
    have hxS' : x ∈ S := hxS
    refine ⟨g ⟨x, hxS'⟩, ⟨hxS', trivial⟩, ?_⟩
    change G x = g ⟨x, hxS'⟩
    simp only [G, hxS', ↓reduceDIte]
  · rintro x y₁ y₂ ⟨-, h1⟩ ⟨-, h2⟩
    exact h1.symm.trans h2

/-- **Global measurable selection under everywhere non-meager sections**: if `Y` is a Polish Borel
space, `P ⊆ X × Y` is measurable, and `Prod.mk x ⁻¹' P` is non-meager in `Y` for every `x : X`,
then `P` admits a measurable selector `h : X → Y` with `(x, h x) ∈ P` for all `x`. -/
theorem exists_measurable_selector_of_forall_not_isMeagre {P : Set (X × Y)}
    (hP : MeasurableSet P) (h_nonmeagre : ∀ x : X, ¬ IsMeagre (Prod.mk x ⁻¹' P)) :
    ∃ h : X → Y, Measurable h ∧ ∀ x : X, (x, h x) ∈ P := by
  obtain ⟨-, g, hg_meas, hgP⟩ := exists_measurable_selector_on_not_isMeagre hP
  let emb : X → {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' P)} := fun x ↦ ⟨x, h_nonmeagre x⟩
  have hemb_meas : Measurable emb := Measurable.subtype_mk measurable_id
  exact ⟨g ∘ emb, hg_meas.comp hemb_meas, fun x ↦ hgP (emb x)⟩

/-- **Global measurable selection under everywhere comeager sections**: if `Y` is a nonempty Polish
Borel space, `P ⊆ X × Y` is measurable, and `Prod.mk x ⁻¹' P ∈ residual Y` for every `x : X`, then
`P` admits a measurable selector `h : X → Y` with `(x, h x) ∈ P` for all `x`. -/
theorem exists_measurable_selector_of_forall_mem_residual [Nonempty Y] {P : Set (X × Y)}
    (hP : MeasurableSet P) (h_res : ∀ x : X, Prod.mk x ⁻¹' P ∈ residual Y) :
    ∃ h : X → Y, Measurable h ∧ ∀ x : X, (x, h x) ∈ P :=
  exists_measurable_selector_of_forall_not_isMeagre hP fun x ↦
    not_isMeagre_of_mem_residual (h_res x)

end CategoryUniformization

section ResidualSection

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

/-- **Comeager measurable section extraction for comeager product sets**: if `X` is a topological
measurable space, `Y` is a nonempty Polish Borel space, and `C ⊆ X × Y` is measurable and comeager
in `X × Y`, then `{x : X | Prod.mk x ⁻¹' C ∈ residual Y}` is measurable and comeager in `X` and
admits a measurable section `g : {x : X | Prod.mk x ⁻¹' C ∈ residual Y} → Y` with `(x.1, g x) ∈ C`
for all `x`. -/
theorem exists_measurable_section_of_mem_residual {C : Set (X × Y)} (hC_meas : MeasurableSet C)
    (hC_res : C ∈ residual (X × Y)) :
    MeasurableSet {x : X | Prod.mk x ⁻¹' C ∈ residual Y} ∧
      {x : X | Prod.mk x ⁻¹' C ∈ residual Y} ∈ residual X ∧
      ∃ g : {x : X | Prod.mk x ⁻¹' C ∈ residual Y} → Y,
        Measurable g ∧ ∀ x, (x.val, g x) ∈ C := by
  have hR_meas : MeasurableSet {x : X | Prod.mk x ⁻¹' C ∈ residual Y} :=
    hC_meas.measurableSet_mem_residual_preimage_prodMk
  have hR_res : {x : X | Prod.mk x ⁻¹' C ∈ residual Y} ∈ residual X :=
    TauCeti.eventually_eventually_left_of_mem_residual hC_res
  obtain ⟨-, g, hg_meas, hgC⟩ := exists_measurable_selector_on_not_isMeagre hC_meas
  let incl : {x : X | Prod.mk x ⁻¹' C ∈ residual Y} →
      {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' C)} :=
    fun x ↦ ⟨x.val, not_isMeagre_of_mem_residual x.property⟩
  have hincl_meas : Measurable incl := Measurable.subtype_mk measurable_subtypeVal
  exact ⟨hR_meas, hR_res, g ∘ incl, hg_meas.comp hincl_meas, fun x ↦ hgC (incl x)⟩

end ResidualSection

section RealBenchmarks

/-! ### Concrete benchmark and sharpness witnesses on `ℝ` -/

private lemma dense_compl_singleton_real (x : ℝ) : Dense ({x} : Set ℝ)ᶜ := by
  rw [dense_compl_singleton_iff_not_open]
  intro hopen
  rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds rfl) with ⟨ε, hε, hball⟩
  have hmem : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (by positivity)]
    linarith
  have heq : x + ε / 2 = x := mem_singleton_iff.mp (hball hmem)
  linarith

/-- Concrete benchmark on `ℝ`: the off-diagonal relation `{p : ℝ × ℝ | p.1 ≠ p.2}` has comeager
vertical sections and admits a Borel-measurable selector `h : ℝ → ℝ` with `x ≠ h x` for all `x`,
obtained from `exists_measurable_selector_of_forall_mem_residual`. -/
theorem exists_measurable_selector_ne_real :
    ∃ h : ℝ → ℝ, Measurable h ∧ ∀ x : ℝ, x ≠ h x := by
  have hP_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine exists_measurable_selector_of_forall_mem_residual hP_meas fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2} = ({x} : Set ℝ)ᶜ := by ext y; simp [ne_comm]
  rw [hpre]
  exact residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton_real x)

/-- Concrete sharpness witness on `ℝ`: for the Borel diagonal `{p : ℝ × ℝ | p.1 = p.2}`, although
every vertical section is nonempty (`x ∈ {x}`), every singleton in `ℝ` is nowhere dense and hence
meager, so the non-meager-section locus `{x : ℝ | ¬ IsMeagre (Prod.mk x ⁻¹' {p | p.1 = p.2})}` is
empty. -/
theorem setOf_not_isMeagre_preimage_eq_real :
    {x : ℝ | ¬ IsMeagre (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2})} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
  have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by ext y; simp [eq_comm]
  rw [hpre]
  refine IsNowhereDense.isMeagre ?_
  rw [IsNowhereDense, isClosed_singleton.closure_eq, interior_eq_empty_iff_dense_compl]
  exact dense_compl_singleton_real x

end RealBenchmarks

end Descriptive
