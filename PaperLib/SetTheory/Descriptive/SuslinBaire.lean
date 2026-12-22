module

public import PaperLib.Topology.Baire.BanachCategory
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Baire.KuratowskiUlam
import TauCeti.Topology.Instances.CantorSpace

/-!
# Banach's Category Theorem, Nikodym's Suslin Theorem, and Marczewski's Theorem

This module develops classical category and Baire-property theorems connecting topology, Suslin
schemes, and analytic sets:
1. **Symmetric-difference characterization & Banach's category theorem**: characterization of
   `BaireMeasurableSet A` via open sets up to meager symmetric difference
   (`Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff`), the localized Banach
   category lemma (`Descriptive.isMeagre_inter_sUnion_of_isOpen`), and Banach's category theorem
   for arbitrary set-theoretic and indexed unions of meager open sets
   (`isMeagre_sUnion_of_isOpen`, `isMeagre_iUnion_of_isOpen`, re-exported from
   `PaperLib.Topology.Baire.BanachCategory`).
2. **Nikodym's theorem on preservation of the property of Baire under the Suslin operation**:
   Kuratowski's open Baire envelope and closure of `BaireMeasurableSet` under the Suslin operation
   `{x | ∃ α : ℕ → ℕ, ∀ n, x ∈ P (List.ofFn (fun i : Fin n ↦ α i))}`
   (`Descriptive.suslinKernel`, `Descriptive.baireMeasurableSet_suslinKernel`,
   `Descriptive.baireMeasurableSet_of_suslinScheme`).
3. **Marczewski's theorem on the property of Baire for analytic sets**: every analytic (and
   coanalytic) subset of a Hausdorff space has the property of Baire
   (`MeasureTheory.AnalyticSet.baireMeasurableSet`,
   `MeasureTheory.AnalyticSet.baireMeasurableSet_compl`,
   `MeasureTheory.AnalyticSet.exists_isOpen_isMeagre_symmDiff`), together with non-meager analytic
   section extraction `MeasureTheory.AnalyticSet.exists_not_isMeagre_fiber_of_not_isMeagre` proved
   via `TauCeti.Topology.Baire.KuratowskiUlam`.

## Main declarations

- `Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff`,
  `Descriptive.isMeagre_inter_sUnion_of_isOpen`, `isMeagre_sUnion_of_isOpen` and
  `isMeagre_iUnion_of_isOpen` (re-exported from `PaperLib.Topology.Baire.BanachCategory`):
  symmetric-difference characterization of the Baire property and Banach's category theorem.
- `Descriptive.suslinKernel`, `Descriptive.suslinKernel_def`, `Descriptive.mem_suslinKernel_iff`,
  `Descriptive.baireMeasurableSet_suslinKernel`,
  `Descriptive.baireMeasurableSet_of_suslinScheme`: the Suslin operation and Nikodym's theorem.
- `MeasureTheory.AnalyticSet.baireMeasurableSet`,
  `MeasureTheory.AnalyticSet.baireMeasurableSet_compl`,
  `MeasureTheory.AnalyticSet.exists_isOpen_isMeagre_symmDiff`,
  `MeasureTheory.AnalyticSet.exists_not_isMeagre_fiber_of_not_isMeagre`: Marczewski's theorem for
  analytic and coanalytic sets and non-meager analytic fiber existence.

## References

* N. H. Bingham, A. J. Ostaszewski, *The Gołąb-Schinzel and Goldie functional equations in
  Banach algebras*, arXiv:2105.07794 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

section BanachCategoryTheorem

open Set Filter TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

private lemma residualEq_iff_isMeagre_symmDiff {A B : Set X} :
    (A =ᵇ B) ↔ IsMeagre (symmDiff A B) := by
  have hEq : {x : X | x ∈ A ↔ x ∈ B} = (symmDiff A B)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_symmDiff]
    tauto
  rw [Filter.eventuallyEqSet_iff, IsMeagre, Filter.Eventually, hEq]

/-- A subset `A ⊆ X` has the property of Baire (`BaireMeasurableSet A`) if and only if there exists
an open subset `U ⊆ X` whose symmetric difference `symmDiff A U` is meager. -/
theorem baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff {A : Set X} :
    BaireMeasurableSet A ↔ ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff A U) := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦ residualEq_iff_isMeagre_symmDiff

private lemma isMeagre_closure_sdiff_of_isOpen {W : Set X} (hW : IsOpen W) :
    IsMeagre (closure W \ W) := by
  rw [← hW.frontier_eq]
  refine (isClosed_frontier.isNowhereDense_iff.mpr ?_).isMeagre
  rw [← frontier_compl]
  exact interior_frontier hW.isClosed_compl

/-- **Localized Banach category theorem**: if `A ⊆ X` and `𝒰` is any family of open sets such that
`A ∩ U` is meager for every `U ∈ 𝒰`, then `A ∩ ⋃₀ 𝒰` is meager. -/
theorem isMeagre_inter_sUnion_of_isOpen (A : Set X) {𝒰 : Set (Set X)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hmeagre : ∀ U ∈ 𝒰, IsMeagre (A ∩ U)) :
    IsMeagre (A ∩ ⋃₀ 𝒰) := by
  refine IsLocallyMeagre.isMeagre <| isLocallyMeagre_iff.mpr fun _ ⟨_, U, hU𝒰, hxU⟩ ↦ ?_
  refine ⟨U, (hopen U hU𝒰).mem_nhds hxU, (hmeagre U hU𝒰).mono ?_⟩
  rintro y ⟨hyU, hyA, _⟩
  exact ⟨hyA, hyU⟩

end BanachCategoryTheorem

section NikodymSuslinTheorem

open Set TopologicalSpace

variable {X : Type*}

/-- The Suslin operation (operation `𝒜`) applied to a Suslin scheme `P : List ℕ → Set X`: the set
of points `x : X` admitting a branch `α : ℕ → ℕ` such that `x ∈ P (List.ofFn fun i : Fin n ↦ α i)`
for every `n : ℕ`. -/
def suslinKernel (P : List ℕ → Set X) : Set X :=
  {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i)}

/-- Definitional unfolding of `suslinKernel`. -/
lemma suslinKernel_def (P : List ℕ → Set X) :
    suslinKernel P = {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i)} :=
  rfl

/-- Membership characterization for `suslinKernel`. -/
@[simp, grind =]
lemma mem_suslinKernel_iff {P : List ℕ → Set X} {x : X} :
    x ∈ suslinKernel P ↔ ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i) :=
  Iff.rfl

section Topological

variable [TopologicalSpace X]

private def baireOpenHull (A : Set X) : Set X :=
  interior (⋃₀ {V : Set X | IsOpen V ∧ IsMeagre (A ∩ V)})ᶜ

private lemma isOpen_baireOpenHull (A : Set X) : IsOpen (baireOpenHull A) :=
  isOpen_interior

private lemma isMeagre_sdiff_baireOpenHull (A : Set X) : IsMeagre (A \ baireOpenHull A) := by
  let M : Set X := ⋃₀ {V : Set X | IsOpen V ∧ IsMeagre (A ∩ V)}
  have hM_open : IsOpen M := isOpen_sUnion fun _ hV ↦ hV.1
  have hAM : IsMeagre (A ∩ M) :=
    isMeagre_inter_sUnion_of_isOpen A (fun _ hV ↦ hV.1) (fun _ hV ↦ hV.2)
  have hbd : IsNowhereDense (Mᶜ \ interior Mᶜ) := by
    have hcl : IsClosed (Mᶜ \ interior Mᶜ) := hM_open.isClosed_compl.sdiff isOpen_interior
    rw [IsNowhereDense, hcl.closure_eq, eq_empty_iff_forall_notMem]
    intro x hx
    have hx_int : x ∈ interior Mᶜ :=
      interior_maximal ((interior_subset : interior (Mᶜ \ interior Mᶜ) ⊆ _).trans sdiff_subset)
        isOpen_interior hx
    exact (interior_subset hx).2 hx_int
  have hsub : A \ baireOpenHull A ⊆ (A ∩ M) ∪ (Mᶜ \ interior Mᶜ) := by
    intro x ⟨hxA, hxNot⟩
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨hxA, hxM⟩
    · exact Or.inr ⟨hxM, hxNot⟩
  exact (hAM.union hbd.isMeagre).mono hsub

private lemma baireOpenHull_mono {A B : Set X} (hAB : A ⊆ B) :
    baireOpenHull A ⊆ baireOpenHull B := by
  refine interior_mono (compl_subset_compl.mpr ?_)
  exact sUnion_mono fun V ⟨hVo, hVm⟩ ↦ ⟨hVo, hVm.mono (inter_subset_inter_left V hAB)⟩

private lemma eq_empty_of_isOpen_subset_baireOpenHull {A V : Set X} (hV : IsOpen V)
    (hsub : V ⊆ baireOpenHull A) (hm : IsMeagre (A ∩ V)) : V = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hxV
  have hx_in_hull : x ∈ (⋃₀ {W : Set X | IsOpen W ∧ IsMeagre (A ∩ W)})ᶜ :=
    interior_subset (hsub hxV)
  exact hx_in_hull ⟨V, ⟨hV, hm⟩, hxV⟩

private lemma isMeagre_baireOpenHull_sdiff {A : Set X} (hA : BaireMeasurableSet A) :
    IsMeagre (baireOpenHull A \ A) := by
  obtain ⟨O, hO, hAO⟩ := baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hA
  let V : Set X := baireOpenHull A ∩ (closure O)ᶜ
  have hV_open : IsOpen V := (isOpen_baireOpenHull A).inter isClosed_closure.isOpen_compl
  have hAV_meagre : IsMeagre (A ∩ V) := by
    refine hAO.mono fun x ⟨hxA, _, hxNotCl⟩ ↦ ?_
    exact Or.inl ⟨hxA, fun hxO ↦ hxNotCl (subset_closure hxO)⟩
  have hV_empty : V = ∅ :=
    eq_empty_of_isOpen_subset_baireOpenHull hV_open inter_subset_left hAV_meagre
  have hsub : baireOpenHull A \ A ⊆ (closure O \ O) ∪ symmDiff A O := by
    intro x ⟨hxH, hxNotA⟩
    by_cases hxCl : x ∈ closure O
    · by_cases hxO : x ∈ O
      · exact Or.inr (Or.inr ⟨hxO, hxNotA⟩)
      · exact Or.inl ⟨hxCl, hxO⟩
    · have hxV : x ∈ V := ⟨hxH, hxCl⟩
      rw [hV_empty] at hxV
      exact hxV.elim
  exact ((isMeagre_closure_sdiff_of_isOpen hO).union hAO).mono hsub

private lemma take_ofFn_nat (α : ℕ → ℕ) (k n : ℕ) :
    (List.ofFn fun i : Fin n ↦ α i).take k = List.ofFn fun i : Fin (min k n) ↦ α i := by
  apply List.ext_getElem <;> simp

private lemma ofFn_succ_append (α : ℕ → ℕ) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) ↦ α i) =
      (List.ofFn fun i : Fin n ↦ α i) ++ [α n] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- **Nikodym's theorem on the Suslin operation**: in any topological space `X`, if every set
`P s` of a Suslin scheme `P : List ℕ → Set X` has the property of Baire (`BaireMeasurableSet`),
then `suslinKernel P` also has the property of Baire. -/
theorem baireMeasurableSet_suslinKernel {P : List ℕ → Set X}
    (hP : ∀ s : List ℕ, BaireMeasurableSet (P s)) :
    BaireMeasurableSet (suslinKernel P) := by
  let Q : List ℕ → Set X := fun s ↦ ⋂ k : Fin (s.length + 1), P (s.take k.val)
  have hQ : ∀ s : List ℕ, BaireMeasurableSet (Q s) :=
    fun s ↦ BaireMeasurableSet.iInter fun k ↦ hP (s.take k.val)
  have hKerEq : suslinKernel P =
      {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ Q (List.ofFn fun i : Fin n ↦ α i)} := by
    ext x
    simp only [mem_suslinKernel_iff, mem_ofPred_eq, Q, mem_iInter]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun n k ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, fun n ↦ ?_⟩⟩
    · rw [take_ofFn_nat]
      exact hα (min k.val n)
    · have hk : n < (List.ofFn fun i : Fin n ↦ α i).length + 1 := by simp
      have hmem := hα n ⟨n, hk⟩
      rwa [take_ofFn_nat, Nat.min_self] at hmem
  rw [hKerEq]
  let relKer : List ℕ → Set X := fun s ↦
    {x : X | ∃ α : ℕ → ℕ, (List.ofFn fun i : Fin s.length ↦ α i) = s ∧
      ∀ n : ℕ, x ∈ Q (List.ofFn fun i : Fin n ↦ α i)}
  have hrel_nil : relKer [] =
      {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ Q (List.ofFn fun i : Fin n ↦ α i)} := by
    ext x
    simp [relKer]
  have hrel_sub : ∀ s : List ℕ, relKer s ⊆ Q s := by
    rintro s x ⟨α, hpref, hα⟩
    have hmem := hα s.length
    rwa [hpref] at hmem
  have hrel_union : ∀ s : List ℕ, relKer s = ⋃ m : ℕ, relKer (s ++ [m]) := by
    intro s
    ext x
    simp only [relKer, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨α, hpref, hα⟩
      refine ⟨α s.length, α, ?_, hα⟩
      rw [List.length_append, List.length_singleton, ofFn_succ_append, hpref]
    · rintro ⟨m, α, hpref, hα⟩
      refine ⟨α, ?_, hα⟩
      have htake := congrArg (List.take s.length) hpref
      rw [List.length_append, List.length_singleton, take_ofFn_nat,
        Nat.min_eq_left (Nat.le_succ _), List.take_append_of_le_length le_rfl,
        List.take_length] at htake
      exact htake
  rw [← hrel_nil, baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff]
  refine ⟨baireOpenHull (relKer []), isOpen_baireOpenHull _, ?_⟩
  let E_Q : List ℕ → Set X := fun s ↦ baireOpenHull (relKer s) \ Q s
  let W : List ℕ → Set X := fun s ↦ ⋃ m : ℕ, baireOpenHull (relKer (s ++ [m]))
  let E_step : List ℕ → Set X := fun s ↦ baireOpenHull (relKer s) \ W s
  have hE_Q_meagre : ∀ s : List ℕ, IsMeagre (E_Q s) := fun s ↦
    (isMeagre_baireOpenHull_sdiff (hQ s)).mono
      (sdiff_subset_sdiff_left (baireOpenHull_mono (hrel_sub s)))
  have hE_step_meagre : ∀ s : List ℕ, IsMeagre (E_step s) := by
    intro s
    have hW_open : IsOpen (W s) := isOpen_iUnion fun _ ↦ isOpen_baireOpenHull _
    let V : Set X := baireOpenHull (relKer s) ∩ (closure (W s))ᶜ
    have hV_open : IsOpen V := (isOpen_baireOpenHull _).inter isClosed_closure.isOpen_compl
    have hrel_diff : IsMeagre (relKer s \ W s) := by
      have hsub : relKer s \ W s ⊆
          ⋃ m : ℕ, (relKer (s ++ [m]) \ baireOpenHull (relKer (s ++ [m]))) := by
        intro x ⟨hxR, hxNotW⟩
        rw [hrel_union s] at hxR
        rcases mem_iUnion.mp hxR with ⟨m, hxm⟩
        exact mem_iUnion.mpr ⟨m, hxm, fun hxh ↦ hxNotW (mem_iUnion.mpr ⟨m, hxh⟩)⟩
      exact (isMeagre_iUnion fun _ ↦ isMeagre_sdiff_baireOpenHull _).mono hsub
    have hV_meagre : IsMeagre (relKer s ∩ V) := by
      refine hrel_diff.mono ?_
      rintro _ ⟨hxR, _, hxNotCl⟩
      exact ⟨hxR, fun hxW ↦ hxNotCl (subset_closure hxW)⟩
    have hV_empty : V = ∅ :=
      eq_empty_of_isOpen_subset_baireOpenHull hV_open inter_subset_left hV_meagre
    have hsub : E_step s ⊆ closure (W s) \ W s := by
      intro x ⟨hxH, hxNotW⟩
      refine ⟨?_, hxNotW⟩
      by_contra hxNotCl
      have hxV : x ∈ V := ⟨hxH, hxNotCl⟩
      rw [hV_empty] at hxV
      exact hxV.elim
    exact (isMeagre_closure_sdiff_of_isOpen hW_open).mono hsub
  let E : Set X := ⋃ s : List ℕ, (E_Q s ∪ E_step s)
  have hE_meagre : IsMeagre E :=
    isMeagre_iUnion fun s ↦ (hE_Q_meagre s).union (hE_step_meagre s)
  have hHull_diff_sub : baireOpenHull (relKer []) \ relKer [] ⊆ E := by
    intro x ⟨hx0, hxNotRel⟩
    by_contra hxNotE
    have hstep : ∀ s : List ℕ, x ∈ baireOpenHull (relKer s) →
        x ∈ Q s ∧ ∃ m : ℕ, x ∈ baireOpenHull (relKer (s ++ [m])) := by
      intro s hxs
      have hnot_s : x ∉ E_Q s ∪ E_step s := fun h ↦ hxNotE (mem_iUnion.mpr ⟨s, h⟩)
      have hxQ : x ∈ Q s := by_contra fun hxNotQ ↦ hnot_s (Or.inl ⟨hxs, hxNotQ⟩)
      have hxW : x ∈ W s := by_contra fun hxNotW ↦ hnot_s (Or.inr ⟨hxs, hxNotW⟩)
      exact ⟨hxQ, mem_iUnion.mp hxW⟩
    let nextM : ∀ s : List ℕ, x ∈ baireOpenHull (relKer s) → ℕ :=
      fun s hs ↦ (hstep s hs).2.choose
    have hnextM : ∀ (s : List ℕ) (hs : x ∈ baireOpenHull (relKer s)),
        x ∈ baireOpenHull (relKer (s ++ [nextM s hs])) :=
      fun s hs ↦ (hstep s hs).2.choose_spec
    let state : ℕ → {s : List ℕ // x ∈ baireOpenHull (relKer s)} := fun n ↦
      Nat.rec ⟨[], hx0⟩ (fun _ st ↦ ⟨st.val ++ [nextM st.val st.property], hnextM st.val
          st.property⟩) n
    let α : ℕ → ℕ := fun n ↦ nextM (state n).val (state n).property
    have hstate_eq : ∀ n : ℕ, (state n).val = (List.ofFn fun i : Fin n ↦ α i) := by
      intro n
      induction n with
      | zero => simp [state]
      | succ n ih =>
        change (state n).val ++ [α n] = List.ofFn fun i : Fin (n + 1) ↦ α i
        rw [ofFn_succ_append, ← ih]
    refine hxNotRel ⟨α, by simp, fun n ↦ ?_⟩
    rw [← hstate_eq n]
    exact (hstep (state n).val (state n).property).1
  have hsymm : symmDiff (relKer []) (baireOpenHull (relKer [])) ⊆
      (relKer [] \ baireOpenHull (relKer [])) ∪ E :=
    union_subset_union_right _ hHull_diff_sub
  exact ((isMeagre_sdiff_baireOpenHull _).union hE_meagre).mono hsymm

/-- Explicit set-builder form of **Nikodym's theorem on preservation of the property of Baire under
the Suslin operation**. -/
theorem baireMeasurableSet_of_suslinScheme {P : List ℕ → Set X}
    (hP : ∀ s : List ℕ, BaireMeasurableSet (P s)) :
    BaireMeasurableSet {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i)} :=
  baireMeasurableSet_suslinKernel hP

end Topological

end NikodymSuslinTheorem

end Descriptive

section MarczewskiBaireTheorem

open Set TopologicalSpace MeasureTheory

/-- **Marczewski's theorem** (Luzin–Sierpiński / Nikodym–Marczewski): in any Hausdorff topological
space `X`, every analytic subset `A ⊆ X` (`MeasureTheory.AnalyticSet A`) has the property of Baire
(`BaireMeasurableSet A`). -/
theorem _root_.MeasureTheory.AnalyticSet.baireMeasurableSet {X : Type*} [TopologicalSpace X]
    [T2Space X] {A : Set X} (hA : AnalyticSet A) :
    BaireMeasurableSet A := by
  rcases eq_empty_or_nonempty A with rfl | hne
  · exact isOpen_empty.baireMeasurableSet
  · obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
    rcases hne with ⟨_, ⟨z₀, rfl⟩⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → X := g ∘ e
    have hf_cont : Continuous f := hg.comp he_cont
    have hrange : range g = range f := (he_surj.range_comp g).symm
    rw [hrange]
    let P : List ℕ → Set X := fun s ↦ closure (f '' PiNat.wordCylinder s)
    have hP : ∀ s : List ℕ, BaireMeasurableSet (P s) :=
      fun _ ↦ isClosed_closure.isOpen_compl.baireMeasurableSet.of_compl
    have hEq : range f =
        {x : X | ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i)} := by
      ext x
      simp only [mem_range, mem_ofPred_eq, P]
      constructor
      · rintro ⟨α, rfl⟩
        refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
        rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
        exact PiNat.self_mem_cylinder α n
      · rintro ⟨α, hα⟩
        refine ⟨α, ?_⟩
        by_contra hne_fx
        obtain ⟨U, V, hU, hV, hxU, hfV, hdisj⟩ := t2_separation (Ne.symm hne_fx)
        rcases isOpen_pi_iff.mp (hV.preimage hf_cont) α hfV with ⟨I, u, hu, hIsub⟩
        let n : ℕ := I.sup id + 1
        have hn_sub : PiNat.cylinder α n ⊆ f ⁻¹' V := by
          intro β hβ
          refine hIsub fun i hiI ↦ ?_
          have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
          rw [PiNat.mem_cylinder_iff.mp hβ i hi_lt]
          exact (hu i hiI).2
        have hword_eq : PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) = PiNat.cylinder α n :=
          by rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
        have hsub_compl : f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) ⊆ Uᶜ := by
          rw [hword_eq]
          rintro _ ⟨β, hβ, rfl⟩
          exact Set.disjoint_right.mp hdisj (hn_sub hβ)
        have hcl_sub : closure (f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i)) ⊆ Uᶜ :=
          (isClosed_compl_iff.mpr hU).closure_subset_iff.mpr hsub_compl
        exact hcl_sub (hα n) hxU
    rw [hEq]
    exact Descriptive.baireMeasurableSet_of_suslinScheme hP

/-- Every coanalytic subset (`Aᶜ` analytic) of a Hausdorff topological space has the property of
Baire. -/
theorem _root_.MeasureTheory.AnalyticSet.baireMeasurableSet_compl {X : Type*} [TopologicalSpace X]
    [T2Space X] {A : Set X} (hA : AnalyticSet A) :
    BaireMeasurableSet Aᶜ :=
  hA.baireMeasurableSet.compl

/-- Open-set symmetric-difference form of **Marczewski's theorem** for analytic subsets of Hausdorff
spaces. -/
theorem _root_.MeasureTheory.AnalyticSet.exists_isOpen_isMeagre_symmDiff {X : Type*}
    [TopologicalSpace X] [T2Space X] {A : Set X} (hA : AnalyticSet A) :
    ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff A U) :=
  Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hA.baireMeasurableSet

/-- Non-meager analytic fiber existence via **Marczewski's theorem** and the **Kuratowski–Ulam
theorem** (`BaireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left`): if `X` and `Y` are
Hausdorff, `Y` is second-countable, and `E ⊆ X × Y` is analytic and non-meager, then some section
`{y : Y | (x, y) ∈ E}` has the property of Baire and is non-meager in `Y`. -/
theorem _root_.MeasureTheory.AnalyticSet.exists_not_isMeagre_fiber_of_not_isMeagre
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology Y] {E : Set (X × Y)} (hE : AnalyticSet E) (hnot : ¬ IsMeagre E) :
    ∃ x : X, BaireMeasurableSet {y : Y | (x, y) ∈ E} ∧ ¬ IsMeagre {y : Y | (x, y) ∈ E} := by
  by_contra! hall
  refine hnot (hE.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left fun x ↦ ?_)
  have hfib_an : AnalyticSet {y : Y | (x, y) ∈ E} := by
    have hpt : AnalyticSet ({x} : Set X) := by
      have hr : range (fun _ : Fin 1 ↦ x) = ({x} : Set X) := by
        ext z
        simp [eq_comm]
      rw [← hr]
      exact analyticSet_range_of_polishSpace continuous_const
    have himg := hE.relImage hpt
    have hEq : SetRel.image E ({x} : Set X) = {y : Y | (x, y) ∈ E} := by
      ext y
      simp [SetRel.mem_image]
    rwa [hEq] at himg
  exact hall x hfib_an.baireMeasurableSet

namespace Descriptive

/-- Active witness on `ℝ` for Banach's category theorem and Marczewski's theorem: `ℝ` is analytic,
has the property of Baire, and is non-meager, whereas `∅` is meager and open. -/
theorem exists_nontrivial_analyticSet_baireMeasurable_not_isMeagre :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X) (_ : Nontrivial X) (A : Set X),
      AnalyticSet A ∧ BaireMeasurableSet A ∧ ¬ IsMeagre A := by
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, univ, isClosed_univ.analyticSet,
    isClosed_univ.analyticSet.baireMeasurableSet, not_isMeagre_of_isOpen isOpen_univ univ_nonempty⟩

/-- Active witness on `ℝ × ℝ` for
`MeasureTheory.AnalyticSet.exists_not_isMeagre_fiber_of_not_isMeagre`. -/
theorem exists_nontrivial_not_isMeagre_analytic_relation :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X) (_ : Nontrivial X)
      (E : Set (X × X)),
      AnalyticSet E ∧ ¬ IsMeagre E ∧
        ∃ x : X, BaireMeasurableSet {y : X | (x, y) ∈ E} ∧ ¬ IsMeagre {y : X | (x, y) ∈ E} := by
  have hE : AnalyticSet (univ : Set (ℝ × ℝ)) := isClosed_univ.analyticSet
  have hnot : ¬ IsMeagre (univ : Set (ℝ × ℝ)) :=
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, univ, hE, hnot,
    hE.exists_not_isMeagre_fiber_of_not_isMeagre hnot⟩

end Descriptive

end MarczewskiBaireTheorem
