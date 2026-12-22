module

public import PaperLib.Combinatorics.SimpleGraph.AchromaticNumber
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harary--Hedetniemi--Prins Homomorphism Interpolation Theorem

This module proves the Harary--Hedetniemi--Prins (1967) Homomorphism Interpolation Theorem for
the achromatic number of finite simple graphs, together with exact evaluations on small canonical
graphs ($C_4$, $P_4$, and $K_3$) demonstrating strict separation and sharpness of the
chromatic-achromatic interval.

## Main declarations

- **Stepwise & interval interpolation**:
  `SimpleGraph.completeColorable_pred_of_colorable`,
  `SimpleGraph.completeColorable_of_colorable_of_completeColorable`,
  `SimpleGraph.completeColorable_of_chromaticNumber_le_of_le_achromaticNumber`,
  `SimpleGraph.exists_isComplete_coloring_of_chromaticNumber_le_of_le_achromaticNumber`,
  `SimpleGraph.le_achromaticNumber_iff_completeColorable`.
- **Small-graph evaluations**:
  `SimpleGraph.achromaticNumber_cycleGraph_four`,
  `SimpleGraph.achromaticNumber_pathGraph_four`,
  `SimpleGraph.achromaticNumber_top_fin_three`.

## References

* Mirko Horňák, *The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd*,
  arXiv:2009.06955 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Independent Partitions, Edge-Coverage, and Collision Potential -/

section PartitionHelpers

private def HasEdge {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

private lemma HasEdge.symm {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (h : HasEdge G A B) : HasEdge G B A :=
  let ⟨u, hu, v, hv, hadj⟩ := h; ⟨v, hv, u, hu, hadj.symm⟩

private lemma HasEdge.mono {V : Type*} {G : SimpleGraph V} {A A' B B' : Finset V}
    (hA : A ⊆ A') (hB : B ⊆ B') (h : HasEdge G A B) : HasEdge G A' B' :=
  let ⟨u, hu, v, hv, hadj⟩ := h; ⟨u, hA hu, v, hB hv, hadj⟩

private lemma hasEdge_union_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A₁ A₂ B : Finset V} : HasEdge G (A₁ ∪ A₂) B ↔ HasEdge G A₁ B ∨ HasEdge G A₂ B := by
  refine ⟨fun ⟨u, hu, v, hv, hadj⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ h.mono Finset.subset_union_left Finset.Subset.rfl)
    fun h ↦ h.mono Finset.subset_union_right Finset.Subset.rfl⟩
  rcases Finset.mem_union.mp hu with h₁ | h₂
  · exact Or.inl ⟨u, h₁, v, hv, hadj⟩
  · exact Or.inr ⟨u, h₂, v, hv, hadj⟩

private lemma not_hasEdge_of_isIndepSet {V : Type*} {G : SimpleGraph V} {S A B : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hA : A ⊆ S) (hB : B ⊆ S) : ¬ HasEdge G A B := by
  rintro ⟨u, hu, v, hv, hadj⟩; exact hS (hA hu) (hB hv) (G.ne_of_adj hadj) hadj

private lemma isIndepSet_union_of_not_hasEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hno : ¬ HasEdge G A B) : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
  intro u hu v hv hne hadj
  rw [Finset.coe_union, Set.mem_union] at hu hv
  rcases hu with huA | huB <;> rcases hv with hvA | hvB
  · exact hA huA hvA hne hadj
  · exact hno ⟨u, huA, v, hvB, hadj⟩
  · exact hno ⟨v, hvA, u, huB, hadj.symm⟩
  · exact hB huB hvB hne hadj

private lemma not_hasEdge_of_coloring_const {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {g : G.Coloring (Fin r)} {A B : Finset V} {j : Fin r}
    (hA : ∀ u ∈ A, g u = j) (hB : ∀ v ∈ B, g v = j) : ¬ HasEdge G A B := by
  rintro ⟨u, hu, v, hv, hadj⟩; exact g.valid hadj ((hA u hu).trans (hB v hv).symm)

private lemma notMem_of_nonempty_disjoint {V : Type*} {A : Finset V} {S : Finset (Finset V)}
    (hAne : A.Nonempty) (hdisj : ∀ Q ∈ S, Disjoint A Q) : A ∉ S := fun h ↦ by
  have hd := hdisj A h; rw [Finset.disjoint_self_iff_empty] at hd; exact hAne.ne_empty hd

private lemma ne_of_nonempty_disjoint {V : Type*} {A B : Finset V}
    (hAne : A.Nonempty) (hdisj : Disjoint A B) : A ≠ B := fun h ↦ by
  rw [← h, Finset.disjoint_self_iff_empty] at hdisj; exact hAne.ne_empty hdisj

private lemma filter_disjoint_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma filter_union_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma pairwiseDisjoint_insert_finset {V : Type*} [DecidableEq V]
    {A : Finset V} {S : Finset (Finset V)}
    (hS : (S : Set (Finset V)).PairwiseDisjoint id) (hA : ∀ Q ∈ S, Disjoint A Q) :
    ((insert A S : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  rw [Finset.coe_insert]; exact hS.insert fun Q hQ _ ↦ hA Q hQ

private lemma card_erase₂_add_two {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : ((s.erase a).erase b).card + 2 = s.card := by
  have h2 : 2 ≤ s.card := by
    simpa [Finset.card_pair hne] using
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb⟩), Finset.card_erase_of_mem ha]
  omega

private lemma sum_eq_add₂ {α : Type*} [DecidableEq α] (s : Finset α) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) (f : α → ℕ) :
    ∑ x ∈ s, f x = f a + f b + ∑ x ∈ (s.erase a).erase b, f x := by
  rw [← Finset.add_sum_erase s f ha,
    ← Finset.add_sum_erase (s.erase a) f (Finset.mem_erase.mpr ⟨hne.symm, hb⟩)]
  ring

private structure IndepPartition {V : Type*} (G : SimpleGraph V) where
  parts : Finset (Finset V)
  nonempty : ∀ C ∈ parts, C.Nonempty
  indep : ∀ C ∈ parts, G.IsIndepSet (C : Set V)
  disjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  cover : ∀ v : V, ∃ C ∈ parts, v ∈ C

private def IndepPartition.IsComplete {V : Type*} {G : SimpleGraph V}
    (P : IndepPartition G) : Prop :=
  ∀ C₁ ∈ P.parts, ∀ C₂ ∈ P.parts, C₁ ≠ C₂ → HasEdge G C₁ C₂

private lemma IndepPartition.eq_of_mem {V : Type*} {G : SimpleGraph V}
    (P : IndepPartition G) {v : V} {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂) : C₁ = C₂ := by
  by_contra hne; exact Finset.disjoint_left.mp (P.disjoint h₁ h₂ hne) hv₁ hv₂

private lemma IndepPartition.card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : IndepPartition G) : P.parts.card ≤ Fintype.card V := by
  classical
  have hsub : P.parts.biUnion id ⊆ Finset.univ := Finset.subset_univ _
  have hcard : P.parts.card ≤ ∑ C ∈ P.parts, (id C).card := by
    simpa using Finset.sum_le_sum fun C hC ↦ Nat.succ_le_of_lt (P.nonempty C hC).card_pos
  rw [← Finset.card_biUnion P.disjoint] at hcard
  exact hcard.trans ((Finset.card_le_card hsub).trans_eq Finset.card_univ)

private lemma completeColorable_iff_exists_indepPartition {V : Type*} [Finite V]
    {G : SimpleGraph V} (n : ℕ) :
    G.CompleteColorable n ↔ ∃ P : IndepPartition G, P.IsComplete ∧ P.parts.card = n := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨c, hc⟩
    let f : Fin n → Finset V := fun a ↦ Finset.univ.filter fun v ↦ c v = a
    have hf_ne : ∀ a : Fin n, (f a).Nonempty := fun a ↦ by
      obtain ⟨v, hv⟩ := hc.surjective a; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      obtain ⟨v, hv⟩ := hf_ne a; have hv' : v ∈ f b := hab ▸ hv
      exact (Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv').2
    refine ⟨⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro C hC; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC; exact hf_ne a
    · intro C hC u hu v hv _ hadj; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
      exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    · intro C₁ h₁ C₂ h₂ hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h₂
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ (fun h ↦ hne (congrArg f h)) ?_
      exact (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
    · exact fun v ↦ ⟨f (c v), Finset.mem_image_of_mem f (Finset.mem_univ _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    · intro C₁ h₁ C₂ h₂ hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨u, v, hadj, hu, hv⟩ := hc.forall_adj (fun h ↦ hne (congrArg f h))
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, hadj⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨P, hcomp, hcard⟩
    let e : P.parts ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
    let partOf (v : V) : P.parts := ⟨(P.cover v).choose, (P.cover v).choose_spec.1⟩
    have hmem : ∀ v : V, v ∈ (partOf v).val := fun v ↦ (P.cover v).choose_spec.2
    have hpart_eq : ∀ {v : V} {C : Finset V} (hC : C ∈ P.parts), v ∈ C →
        partOf v = ⟨C, hC⟩ :=
          fun hC hv ↦ Subtype.ext (P.eq_of_mem (partOf _).property hC (hmem _) hv)
    let c : G.Coloring (Fin n) := Coloring.mk (fun v ↦ e (partOf v)) fun {u v} hadj hcol ↦
      P.indep (partOf u).val (partOf u).property (hmem u) (e.injective hcol ▸ hmem v)
        (G.ne_of_adj hadj) hadj
    refine ⟨c, fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨v, hv⟩ := P.nonempty (e.symm a).val (e.symm a).property
      exact ⟨v, by
        change e (partOf v) = a; rw [hpart_eq (e.symm a).property hv]; exact e.apply_symm_apply a⟩
    · have hne : (e.symm a).val ≠ (e.symm b).val :=
        fun h ↦ hab <| by simpa using congrArg e (Subtype.ext h)
      obtain ⟨u, hu, v, hv, hadj⟩ := hcomp _ (e.symm a).property _ (e.symm b).property hne
      exact ⟨u, v, hadj,
        by change e (partOf u) =
          a; rw [hpart_eq (e.symm a).property hu]; exact e.apply_symm_apply a,
        by change e (partOf v) =
          b; rw [hpart_eq (e.symm b).property hv]; exact e.apply_symm_apply b⟩

private lemma IndepPartition.disjoint_erase_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C A : Finset V} (hC : C ∈ P.parts) (hAC : A ⊆ C) :
    ∀ Q ∈ P.parts.erase C, Disjoint A Q := fun _ hQ ↦
  (P.disjoint hC (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ).symm).mono_left hAC

private def IndepPartition.split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C A B : Finset V} (hC : C ∈ P.parts)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) (hAB : A ∪ B = C) :
    IndepPartition G :=
  let hdisjA := P.disjoint_erase_subset hC (hAB ▸ Finset.subset_union_left)
  let hdisjB := P.disjoint_erase_subset hC (hAB ▸ Finset.subset_union_right)
  let hdisjA_ins : ∀ Q ∈ insert B (P.parts.erase C), Disjoint A Q := fun Q hQ ↦ by
    rcases Finset.mem_insert.mp hQ with rfl | hQR <;> [exact hdisj; exact hdisjA Q hQR]
  { parts := insert A (insert B (P.parts.erase C))
    nonempty := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS1
      · exact hAne
      · rcases Finset.mem_insert.mp hS1 with rfl | hSR <;>
          [exact hBne; exact P.nonempty S (Finset.mem_of_mem_erase hSR)]
    indep := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS1
      · exact (P.indep C hC).mono (hAB ▸ Finset.subset_union_left)
      · rcases Finset.mem_insert.mp hS1 with rfl | hSR <;>
          [exact (P.indep C hC).mono (hAB ▸ Finset.subset_union_right);
           exact P.indep S (Finset.mem_of_mem_erase hSR)]
    disjoint := pairwiseDisjoint_insert_finset
      (pairwiseDisjoint_insert_finset (P.disjoint.subset (Finset.erase_subset C P.parts)) hdisjB)
      hdisjA_ins
    cover := fun v ↦ by
      obtain ⟨D, hD, hv⟩ := P.cover v
      by_cases hDC : D = C
      · rcases Finset.mem_union.mp (hAB ▸ hDC ▸ hv : v ∈ A ∪ B) with hvA | hvB <;>
          [exact ⟨A, Finset.mem_insert_self _ _, hvA⟩;
           exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvB⟩]
      · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hDC, hD⟩)), hv⟩ }

private lemma IndepPartition.mem_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C A B : Finset V} (hC : C ∈ P.parts) (hAne : A.Nonempty)
    (hBne : B.Nonempty) (hdisj : Disjoint A B) (hAB : A ∪ B = C) {S : Finset V} :
    S ∈ (P.split hC hAne hBne hdisj hAB).parts ↔ S = A ∨ S = B ∨ (S ∈ P.parts ∧ S ≠ C) := by
  change S ∈ insert A (insert B (P.parts.erase C)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_erase]; tauto

private lemma IndepPartition.split_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C A B : Finset V} (hC : C ∈ P.parts) (hAne : A.Nonempty)
    (hBne : B.Nonempty) (hdisj : Disjoint A B) (hAB : A ∪ B = C) :
    A ∉ insert B (P.parts.erase C) ∧ B ∉ P.parts.erase C := by
  have hdisjA := P.disjoint_erase_subset hC (hAB ▸ Finset.subset_union_left)
  have hdisjB := P.disjoint_erase_subset hC (hAB ▸ Finset.subset_union_right)
  refine ⟨fun h ↦ ?_, notMem_of_nonempty_disjoint hBne hdisjB⟩
  rcases Finset.mem_insert.mp h with heq | hR <;>
    [exact ne_of_nonempty_disjoint hAne hdisj heq; exact notMem_of_nonempty_disjoint hAne hdisjA hR]

private lemma IndepPartition.card_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C A B : Finset V} (hC : C ∈ P.parts) (hAne : A.Nonempty)
    (hBne : B.Nonempty) (hdisj : Disjoint A B) (hAB : A ∪ B = C) :
    (P.split hC hAne hBne hdisj hAB).parts.card = P.parts.card + 1 := by
  obtain ⟨hA_not, hB_not⟩ := P.split_notMem hC hAne hBne hdisj hAB
  change (insert A (insert B (P.parts.erase C))).card = P.parts.card + 1
  rw [Finset.card_insert_of_notMem hA_not, Finset.card_insert_of_notMem hB_not,
    Finset.card_erase_of_mem hC]
  have hpos := Finset.card_pos.mpr ⟨C, hC⟩; omega

private lemma IndepPartition.disjoint_erase₂ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) :
    ∀ Q ∈ (P.parts.erase C₁).erase C₂, Disjoint (C₁ ∪ C₂) Q := fun Q hQ ↦ by
  have hR_sub : (P.parts.erase C₁).erase C₂ ⊆ P.parts :=
    fun _ hX ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)
  have hC₁ : C₁ ∉ (P.parts.erase C₁).erase C₂ :=
    fun h ↦ Finset.notMem_erase C₁ _ (Finset.mem_of_mem_erase h)
  have hC₂ : C₂ ∉ (P.parts.erase C₁).erase C₂ := Finset.notMem_erase C₂ _
  exact Finset.disjoint_union_left.mpr
    ⟨P.disjoint h₁ (hR_sub hQ) fun h ↦ hC₁ (h ▸ hQ),
     P.disjoint h₂ (hR_sub hQ) fun h ↦ hC₂ (h ▸ hQ)⟩

private def IndepPartition.merge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (_hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) : IndepPartition G :=
  let R := (P.parts.erase C₁).erase C₂
  have hR_sub : R ⊆ P.parts := fun _ hQ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ)
  { parts := insert (C₁ ∪ C₂) R
    nonempty := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hSR <;>
        [exact (P.nonempty C₁ h₁).mono Finset.subset_union_left; exact P.nonempty S (hR_sub hSR)]
    indep := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hSR <;>
        [exact isIndepSet_union_of_not_hasEdge (P.indep C₁ h₁) (P.indep C₂ h₂) hnadj;
         exact P.indep S (hR_sub hSR)]
    disjoint := pairwiseDisjoint_insert_finset (P.disjoint.subset hR_sub) (P.disjoint_erase₂ h₁ h₂)
    cover := fun v ↦ by
      obtain ⟨C, hC, hv⟩ := P.cover v
      by_cases hC1 : C = C₁
      · exact ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _, Finset.mem_union_left _ (hC1 ▸ hv)⟩
      · by_cases hC2 : C = C₂
        · exact ⟨C₁ ∪ C₂, Finset.mem_insert_self _ _, Finset.mem_union_right _ (hC2 ▸ hv)⟩
        · exact ⟨C, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hC2, Finset.mem_erase.mpr ⟨hC1, hC⟩⟩), hv⟩ }

private lemma IndepPartition.mem_merge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) {S : Finset V} :
    S ∈ (P.merge h₁ h₂ hne hnadj).parts ↔ S = C₁ ∪ C₂ ∨ (S ∈ P.parts ∧ S ≠ C₁ ∧ S ≠ C₂) := by
  change S ∈ insert (C₁ ∪ C₂) ((P.parts.erase C₁).erase C₂) ↔ _
  simp only [Finset.mem_insert, Finset.mem_erase]; tauto

private lemma IndepPartition.merge_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) :
    C₁ ∪ C₂ ∉ (P.parts.erase C₁).erase C₂ :=
  notMem_of_nonempty_disjoint ((P.nonempty C₁ h₁).mono Finset.subset_union_left)
    (P.disjoint_erase₂ h₁ h₂)

private lemma IndepPartition.card_merge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) :
    (P.merge h₁ h₂ hne hnadj).parts.card = P.parts.card - 1 := by
  have hR_card := card_erase₂_add_two h₁ h₂ hne
  change (insert (C₁ ∪ C₂) ((P.parts.erase C₁).erase C₂)).card = P.parts.card - 1
  rw [Finset.card_insert_of_notMem (P.merge_notMem h₁ h₂)]; omega

private lemma IndepPartition.subset_of_mem_merge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) :
    ∀ T ∈ P.parts, ∃ S ∈ (P.merge h₁ h₂ hne hnadj).parts, T ⊆ S := fun T hT ↦ by
  by_cases hT1 : T = C₁
  · exact ⟨C₁ ∪ C₂, (P.mem_merge h₁ h₂ hne hnadj).mpr (Or.inl rfl), hT1 ▸ Finset.subset_union_left⟩
  · by_cases hT2 : T = C₂
    · exact ⟨C₁ ∪ C₂, (P.mem_merge h₁ h₂ hne hnadj).mpr (Or.inl rfl),
        hT2 ▸ Finset.subset_union_right⟩
    · exact ⟨T, (P.mem_merge h₁ h₂ hne hnadj).mpr (Or.inr ⟨hT, hT1, hT2⟩), Finset.Subset.rfl⟩

private def partPot {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (C : Finset V) : ℕ :=
  ∑ j : Fin r, (C.filter (fun v ↦ g v = j)).card ^ 2

private def pot {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) : ℕ :=
  ∑ C ∈ P.parts, partPot g C

private lemma partPot_union_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) {A B : Finset V} (hdisj : Disjoint A B) :
    partPot g (A ∪ B) = partPot g A + partPot g B +
      2 * ∑ j : Fin r, (A.filter (fun v ↦ g v = j)).card *
        (B.filter (fun v ↦ g v = j)).card := by
  have hterm : ∀ j : Fin r, ((A ∪ B).filter (fun v ↦ g v = j)).card ^ 2 =
      (A.filter (fun v ↦ g v = j)).card ^ 2 + (B.filter (fun v ↦ g v = j)).card ^ 2 +
      2 * ((A.filter (fun v ↦ g v = j)).card * (B.filter (fun v ↦ g v = j)).card) := fun j ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    ring
  simp only [partPot]; simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]

private lemma partPot_split_color {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (C : Finset V) (j : Fin r) :
    partPot g C = partPot g (C.filter (fun v ↦ g v = j)) +
      partPot g (C.filter (fun v ↦ g v ≠ j)) := by
  classical
  let A := C.filter (fun v ↦ g v = j); let B := C.filter (fun v ↦ g v ≠ j)
  have hsum_zero : ∑ l : Fin r,
      (A.filter (fun v ↦ g v = l)).card * (B.filter (fun v ↦ g v = l)).card = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l = j
    · subst hlj
      have h : B.filter (fun v ↦ g v = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ hv he ↦ (Finset.mem_filter.mp hv).2 he
      simp [h]
    · have h : A.filter (fun v ↦ g v = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ hv hvl ↦
          hlj (hvl.symm.trans (Finset.mem_filter.mp hv).2)
      simp [h]
  conv_lhs => rw [← filter_union_not C (fun v ↦ g v = j)]
  rw [partPot_union_disjoint g (filter_disjoint_not C (fun v ↦ g v = j))]
  change _ = partPot g A + partPot g B; rw [hsum_zero, mul_zero, add_zero]

private lemma partPot_union_color_add {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) {A₁ A₂ : Finset V} {j : Fin r}
    (hdisj : Disjoint A₁ A₂) (h₁ : ∀ v ∈ A₁, g v = j) (h₂ : ∀ v ∈ A₂, g v = j) :
    partPot g (A₁ ∪ A₂) = partPot g A₁ + partPot g A₂ + 2 * (A₁.card * A₂.card) := by
  rw [partPot_union_disjoint g hdisj]; congr 1; congr 1
  rw [Finset.sum_eq_single j]
  · rw [Finset.filter_true_of_mem h₁, Finset.filter_true_of_mem h₂]
  · intro l _ hlj
    have h : A₁.filter (fun v ↦ g v = l) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun v hv hvl ↦ hlj (hvl.symm.trans (h₁ v hv))
    simp [h]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma pot_split {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) {C A B : Finset V}
    (hC : C ∈ P.parts) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) (hAB : A ∪ B = C)
    (hpot : partPot g C = partPot g A + partPot g B) :
    pot g (P.split hC hAne hBne hdisj hAB) = pot g P := by
  obtain ⟨hA_not, hB_not⟩ := P.split_notMem hC hAne hBne hdisj hAB
  have h1 : pot g (P.split hC hAne hBne hdisj hAB) =
      partPot g A + partPot g B + ∑ Q ∈ P.parts.erase C, partPot g Q := by
    change ∑ Q ∈ insert A (insert B (P.parts.erase C)), partPot g Q = _
    rw [Finset.sum_insert hA_not, Finset.sum_insert hB_not]; ring
  have h2 : partPot g C + ∑ Q ∈ P.parts.erase C, partPot g Q = pot g P :=
    Finset.add_sum_erase P.parts (partPot g) hC
  omega

private lemma pot_merge_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) :
    pot g (P.merge h₁ h₂ hne hnadj) =
      partPot g (C₁ ∪ C₂) + ∑ Q ∈ (P.parts.erase C₁).erase C₂, partPot g Q := by
  change ∑ Q ∈ insert (C₁ ∪ C₂) ((P.parts.erase C₁).erase C₂), partPot g Q = _
  exact Finset.sum_insert (P.merge_notMem h₁ h₂)

private lemma pot_le_merge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂) :
    pot g P ≤ pot g (P.merge h₁ h₂ hne hnadj) := by
  have hdisj : Disjoint C₁ C₂ := P.disjoint h₁ h₂ hne
  have hpot_P := sum_eq_add₂ P.parts h₁ h₂ hne (partPot g)
  change ∑ Q ∈ P.parts, partPot g Q ≤ _
  rw [hpot_P, pot_merge_eq, partPot_union_disjoint g hdisj]; omega

private lemma pot_lt_merge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts) (hne : C₁ ≠ C₂) (hnadj : ¬ HasEdge G C₁ C₂)
    {j : Fin r} (h₁_col : ∀ v ∈ C₁, g v = j) (h₂_col : ∀ v ∈ C₂, g v = j) :
    pot g P < pot g (P.merge h₁ h₂ hne hnadj) := by
  have hdisj : Disjoint C₁ C₂ := P.disjoint h₁ h₂ hne
  have hpot_P := sum_eq_add₂ P.parts h₁ h₂ hne (partPot g)
  have hU_add := partPot_union_color_add g hdisj h₁_col h₂_col
  have hpos : 0 < 2 * (C₁.card * C₂.card) := by
    have h1 := (P.nonempty C₁ h₁).card_pos; have h2 := (P.nonempty C₂ h₂).card_pos; nlinarith
  change ∑ Q ∈ P.parts, partPot g Q < _; rw [hpot_P, pot_merge_eq, hU_add]; omega

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h0 : 0 ≤ 2 * f a * ∑ i ∈ s, f i := Nat.zero_le _; omega

private lemma pot_le_card_sq {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) : pot g P ≤ Fintype.card V ^ 2 := by
  classical
  have hpart : ∀ C ∈ P.parts, partPot g C ≤ C.card ^ 2 := fun C _ ↦ by
    have hsum : ∑ j : Fin r, (C.filter (fun v ↦ g v = j)).card = C.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)]
      exact fun v _ ↦ Finset.mem_univ (g v)
    exact (sum_sq_le_sq_sum Finset.univ _).trans_eq (by rw [hsum])
  have hsum_parts : ∑ C ∈ P.parts, C.card ≤ Fintype.card V := by
    change ∑ C ∈ P.parts, (id C).card ≤ Fintype.card V
    rw [← Finset.card_biUnion P.disjoint]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  calc
    pot g P = ∑ C ∈ P.parts, partPot g C := rfl
    _ ≤ ∑ C ∈ P.parts, C.card ^ 2 := Finset.sum_le_sum hpart
    _ ≤ (∑ C ∈ P.parts, C.card) ^ 2 := sum_sq_le_sq_sum P.parts Finset.card
    _ ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hsum_parts 2

private lemma exists_complete_coarsening {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (P : IndepPartition G) :
    ∃ P' : IndepPartition G, P'.IsComplete ∧ pot g P ≤ pot g P' ∧
      ∀ T ∈ P.parts, ∃ S ∈ P'.parts, T ⊆ S := by
  classical
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hcomp : P.IsComplete
    · exact ⟨P, hcomp, le_rfl, fun T hT ↦ ⟨T, hT, Finset.Subset.rfl⟩⟩
    · simp only [IndepPartition.IsComplete, not_forall] at hcomp
      obtain ⟨C₁, h₁, C₂, h₂, hne, hnadj⟩ := hcomp
      let P₁ := P.merge h₁ h₂ hne hnadj
      have hlt : P₁.parts.card < n := by
        have hP₁_card := P.card_merge h₁ h₂ hne hnadj
        have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨C₁, h₁⟩
        dsimp only [P₁] at hP₁_card ⊢; omega
      obtain ⟨P', hP'_comp, hP'_pot, hP'_coarse⟩ := ih P₁.parts.card hlt P₁ rfl
      refine ⟨P', hP'_comp, (pot_le_merge g P h₁ h₂ hne hnadj).trans hP'_pot, fun T hT ↦ ?_⟩
      obtain ⟨U, hU, hTU⟩ := P.subset_of_mem_merge h₁ h₂ hne hnadj T hT
      obtain ⟨S, hS, hUS⟩ := hP'_coarse U hU; exact ⟨S, hS, hTU.trans hUS⟩

private def IsOptimalPartition {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (g : G.Coloring (Fin r)) (m : ℕ) (P : IndepPartition G) : Prop :=
  P.IsComplete ∧ m ≤ P.parts.card ∧
    ∀ P' : IndepPartition G, P'.IsComplete → m ≤ P'.parts.card →
      pot g P' ≤ pot g P ∧ (pot g P' = pot g P → P.parts.card ≤ P'.parts.card)

private lemma exists_optimal_complete_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    {r m : ℕ} (g : G.Coloring (Fin r)) (hm : G.CompleteColorable m) :
    ∃ P : IndepPartition G, IsOptimalPartition g m P := by
  classical
  cases nonempty_fintype V
  let M := Fintype.card V ^ 2; let N := Fintype.card V + 1
  let score (P : IndepPartition G) : ℕ := (M - pot g P) * N + P.parts.card
  have hex : ∃ s : ℕ, ∃ P : IndepPartition G, P.IsComplete ∧ m ≤ P.parts.card ∧ score P = s := by
    obtain ⟨P₀, hcomp, hcard⟩ := (completeColorable_iff_exists_indepPartition m).mp hm
    exact ⟨score P₀, P₀, hcomp, hcard.ge, rfl⟩
  let smin := Nat.find hex
  obtain ⟨P, hP_comp, hP_card, hP_score⟩ := Nat.find_spec hex
  refine ⟨P, hP_comp, hP_card, fun P' hP'_comp hP'_card ↦ ?_⟩
  have hle : score P ≤ score P' := by
    have hmin : smin ≤ score P' := Nat.find_min' hex ⟨P', hP'_comp, hP'_card, rfl⟩; omega
  have hpot_P : pot g P ≤ M := pot_le_card_sq g P
  have hpot_P' : pot g P' ≤ M := pot_le_card_sq g P'
  have hcard_P' : P'.parts.card < N := Nat.lt_succ_of_le P'.card_le
  have hpot_le : pot g P' ≤ pot g P := by
    by_contra! hgt
    have h2 : (M - pot g P' + 1) * N ≤ (M - pot g P) * N := Nat.mul_le_mul_right N (by omega)
    have h3 : score P' < (M - pot g P' + 1) * N := by dsimp [score]; nlinarith
    have h4 : (M - pot g P) * N ≤ score P := Nat.le_add_right _ _; omega
  refine ⟨hpot_le, fun heq ↦ ?_⟩
  dsimp [score] at hle; rw [heq] at hle; omega

private lemma finish_with_anchor {V : Type*} [Finite V] {G : SimpleGraph V} {r m : ℕ}
    (g : G.Coloring (Fin r)) (hnot : ¬ G.CompleteColorable (m - 1)) {P : IndepPartition G}
    (hP : IsOptimalPartition g m P) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) (P₀ : IndepPartition G) {W₀ : Finset V} (hW₀_mem : W₀ ∈ P₀.parts)
    (hR_in : ∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → Q ∈ P₀.parts)
    (hW₀_edges : ∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → HasEdge G W₀ Q)
    (hpot_lt : pot g P < pot g P₀) : False := by
  classical
  let R := (P.parts.erase C₁).erase C₂; let T := insert W₀ R
  have hR_sub : R ⊆ P.parts := fun _ hQ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ)
  have hR_ne : ∀ Q ∈ R, Q ≠ C₁ ∧ Q ≠ C₂ := fun Q hQ ↦
    ⟨fun h ↦ Finset.notMem_erase C₁ _ (Finset.mem_of_mem_erase (h ▸ hQ)),
     fun h ↦ Finset.notMem_erase C₂ _ (h ▸ hQ)⟩
  have hW₀_not : W₀ ∉ R := fun h ↦
    not_hasEdge_of_isIndepSet (P₀.indep W₀ hW₀_mem) Finset.Subset.rfl Finset.Subset.rfl
      (hW₀_edges W₀ (hR_sub h) (hR_ne W₀ h).1 (hR_ne W₀ h).2)
  have hT_sub : T ⊆ P₀.parts := fun S hS ↦ by
    rcases Finset.mem_insert.mp hS with rfl | hSR
    · exact hW₀_mem
    · exact hR_in S (hR_sub hSR) (hR_ne S hSR).1 (hR_ne S hSR).2
  have hT_card : P.parts.card - 1 ≤ T.card := by
    have hR_card := card_erase₂_add_two h₁ h₂ hne
    change (insert W₀ R).card ≥ P.parts.card - 1
    rw [Finset.card_insert_of_notMem hW₀_not]; dsimp only [R] at hR_card ⊢; omega
  have hT_edges : ∀ S₁ ∈ T, ∀ S₂ ∈ T, S₁ ≠ S₂ → HasEdge G S₁ S₂ := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
    rcases Finset.mem_insert.mp hS₁ with rfl | h₁R <;>
      rcases Finset.mem_insert.mp hS₂ with rfl | h₂R
    · exact absurd rfl hneS
    · exact hW₀_edges S₂ (hR_sub h₂R) (hR_ne S₂ h₂R).1 (hR_ne S₂ h₂R).2
    · exact (hW₀_edges S₁ (hR_sub h₁R) (hR_ne S₁ h₁R).1 (hR_ne S₁ h₁R).2).symm
    · exact hP.1 S₁ (hR_sub h₁R) S₂ (hR_sub h₂R) hneS
  obtain ⟨P', hP'_comp, hP'_pot, hP'_coarse⟩ := exists_complete_coarsening g P₀
  let φ : T → P'.parts := fun S ↦
    ⟨(hP'_coarse S.val (hT_sub S.property)).choose,
      (hP'_coarse S.val (hT_sub S.property)).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ heq ↦ by
    by_contra hne
    exact not_hasEdge_of_isIndepSet (P'.indep _ (φ S₁).property)
      (hP'_coarse S₁.val (hT_sub S₁.property)).choose_spec.2
      (congrArg Subtype.val heq ▸ (hP'_coarse S₂.val (hT_sub S₂.property)).choose_spec.2)
      (hT_edges S₁.val S₁.property S₂.val S₂.property fun h ↦ hne (Subtype.ext h))
  have hcard_le : T.card ≤ P'.parts.card := by simpa using Fintype.card_le_of_injective φ hφ_inj
  have hm_pred_le : m - 1 ≤ P'.parts.card :=
    (Nat.sub_le_sub_right hP.2.1 1).trans (hT_card.trans hcard_le)
  by_cases heq_m : P'.parts.card = m - 1
  · exact hnot ((completeColorable_iff_exists_indepPartition (m - 1)).mpr ⟨P', hP'_comp, heq_m⟩)
  · have hm_le' : m ≤ P'.parts.card := by omega
    exact absurd (lt_of_lt_of_le hpot_lt hP'_pot) (not_lt.mpr (hP.2.2 P' hP'_comp hm_le').1)

private lemma IndepPartition.filter_ne_part {V : Type*} {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) {p : V → Prop} [DecidablePred p] (hp : (C₁.filter p).Nonempty) :
    C₁.filter p ≠ C₂ :=
  ne_of_nonempty_disjoint hp ((P.disjoint h₁ h₂ hne).mono_left (Finset.filter_subset _ _))

private lemma IndepPartition.filter_ne_filter {V : Type*} {G : SimpleGraph V}
    (P : IndepPartition G) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) {p q : V → Prop} [DecidablePred p] [DecidablePred q]
    (hp : (C₁.filter p).Nonempty) : C₁.filter p ≠ C₂.filter q :=
  ne_of_nonempty_disjoint hp
    (((P.disjoint h₁ h₂ hne).mono_left (Finset.filter_subset _ _)).mono_right
      (Finset.filter_subset _ _))

private lemma case_empty_left {V : Type*} [Finite V] {G : SimpleGraph V} {r m : ℕ}
    (g : G.Coloring (Fin r)) (hnot : ¬ G.CompleteColorable (m - 1)) {P : IndepPartition G}
    (hP : IsOptimalPartition g m P) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) {j : Fin r} (hC₁_col : ∀ v ∈ C₁, g v = j)
    (hA₂_ne : (C₂.filter (fun v ↦ g v = j)).Nonempty)
    (hB₂_ne : (C₂.filter (fun v ↦ g v ≠ j)).Nonempty) : False := by
  classical
  have hdisj₂ := filter_disjoint_not C₂ (fun v ↦ g v = j)
  have hAB₂ := filter_union_not C₂ (fun v ↦ g v = j)
  let P₁ := P.split h₂ hA₂_ne hB₂_ne hdisj₂ hAB₂
  have hC₁_1 := (P.mem_split h₂ hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr (Or.inr (Or.inr ⟨h₁, hne⟩))
  have hA₂_1 := (P.mem_split h₂ hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr (Or.inl rfl)
  have hne_1 := (P.filter_ne_part h₂ h₁ hne.symm hA₂_ne).symm
  have hnadj : ¬ HasEdge G C₁ (C₂.filter fun v ↦ g v = j) :=
    not_hasEdge_of_coloring_const hC₁_col fun _ hv ↦ (Finset.mem_filter.mp hv).2
  let P₀ := P₁.merge hC₁_1 hA₂_1 hne_1 hnadj
  have hpot_lt : pot g P < pot g P₀ :=
    (pot_split g P h₂ hA₂_ne hB₂_ne hdisj₂ hAB₂ (partPot_split_color g C₂ j)) ▸
      pot_lt_merge g P₁ hC₁_1 hA₂_1 hne_1 hnadj hC₁_col fun _ hv ↦ (Finset.mem_filter.mp hv).2
  refine finish_with_anchor g hnot hP h₁ h₂ hne P₀
    ((P₁.mem_merge hC₁_1 hA₂_1 hne_1 hnadj).mpr (Or.inl rfl))
    (fun Q hQ hQ1 hQ2 ↦ (P₁.mem_merge hC₁_1 hA₂_1 hne_1 hnadj).mpr (Or.inr
      ⟨(P.mem_split h₂ hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr (Or.inr (Or.inr ⟨hQ, hQ2⟩)), hQ1,
       (P.filter_ne_part h₂ hQ hQ2.symm hA₂_ne).symm⟩))
    (fun Q hQ hQ1 _ ↦ (hP.1 C₁ h₁ Q hQ hQ1.symm).mono Finset.subset_union_left Finset.Subset.rfl)
    hpot_lt

private lemma case_split_merge {V : Type*} [Finite V] {G : SimpleGraph V} {r m : ℕ}
    (g : G.Coloring (Fin r)) (hnot : ¬ G.CompleteColorable (m - 1)) {P : IndepPartition G}
    (hP : IsOptimalPartition g m P) {C₁ : Finset V} (h₁ : C₁ ∈ P.parts) {j : Fin r}
    (hA₁_ne : (C₁.filter (fun v ↦ g v = j)).Nonempty)
    (hB₁_ne : (C₁.filter (fun v ↦ g v ≠ j)).Nonempty)
    {Q_a Q_b : Finset V} (hQa_mem : Q_a ∈ P.parts) (hQa_ne1 : Q_a ≠ C₁)
    (hnA : ¬ HasEdge G (C₁.filter (fun v ↦ g v = j)) Q_a)
    (hQb_mem : Q_b ∈ P.parts) (hQb_ne1 : Q_b ≠ C₁)
    (hnB : ¬ HasEdge G (C₁.filter (fun v ↦ g v ≠ j)) Q_b) : False := by
  classical
  have hdisj₁ := filter_disjoint_not C₁ (fun v ↦ g v = j)
  have hAB₁ := filter_union_not C₁ (fun v ↦ g v = j)
  have hQa_ne_Qb : Q_a ≠ Q_b := fun heq ↦ by
    have hC₁_Qa := hP.1 C₁ h₁ Q_a hQa_mem hQa_ne1.symm
    rw [← hAB₁, hasEdge_union_left] at hC₁_Qa
    rcases hC₁_Qa with hA | hB <;> [exact hnA hA; exact hnB (heq ▸ hB)]
  let P₁ := P.split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁
  have hA₁_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inl rfl)
  have hB₁_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inl rfl))
  have hQa_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inr ⟨hQa_mem, hQa_ne1⟩))
  have hQb_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inr ⟨hQb_mem, hQb_ne1⟩))
  have hne_A₁Qa := P.filter_ne_part h₁ hQa_mem hQa_ne1.symm hA₁_ne
  let P₂ := P₁.merge hA₁_1 hQa_1 hne_A₁Qa hnA
  have hB₁_2 := (P₁.mem_merge hA₁_1 hQa_1 hne_A₁Qa hnA).mpr (Or.inr ⟨hB₁_1,
    (ne_of_nonempty_disjoint hA₁_ne hdisj₁).symm, P.filter_ne_part h₁ hQa_mem hQa_ne1.symm hB₁_ne⟩)
  have hQb_2 := (P₁.mem_merge hA₁_1 hQa_1 hne_A₁Qa hnA).mpr (Or.inr ⟨hQb_1,
    (P.filter_ne_part h₁ hQb_mem hQb_ne1.symm hA₁_ne).symm, hQa_ne_Qb.symm⟩)
  have hne_B₁Qb := P.filter_ne_part h₁ hQb_mem hQb_ne1.symm hB₁_ne
  let P' := P₂.merge hB₁_2 hQb_2 hne_B₁Qb hnB
  have hP'_comp : P'.IsComplete := by
    have hanchor : ∀ S ∈ P'.parts, ∃ T ∈ P.parts, T ⊆ S ∧
        (∀ S' ∈ P'.parts, S' ≠ S → Disjoint T S') := fun S hS ↦ by
      rcases (P₂.mem_merge hB₁_2 hQb_2 hne_B₁Qb hnB).mp hS with rfl | ⟨hS2, hSB, _⟩
      · exact ⟨Q_b, hQb_mem, Finset.subset_union_right, fun S' hS' hneS ↦
          (P'.disjoint hS hS' hneS.symm).mono_left Finset.subset_union_right⟩
      · rcases (P₁.mem_merge hA₁_1 hQa_1 hne_A₁Qa hnA).mp hS2 with rfl | ⟨hS1, hSA, _⟩
        · exact ⟨Q_a, hQa_mem, Finset.subset_union_right, fun S' hS' hneS ↦
            (P'.disjoint hS hS' hneS.symm).mono_left Finset.subset_union_right⟩
        · rcases (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mp hS1 with rfl | rfl | ⟨hSP, _⟩ <;>
            [exact absurd rfl hSA; exact absurd rfl hSB;
             exact ⟨S, hSP, Finset.Subset.rfl, fun S' hS' hneS ↦ P'.disjoint hS hS' hneS.symm⟩]
    intro S₁ hS₁ S₂ hS₂ hneS
    obtain ⟨T₁, hT₁, hsub₁, hdisj₁'⟩ := hanchor S₁ hS₁; obtain ⟨T₂, hT₂, hsub₂, _⟩ := hanchor S₂ hS₂
    have hneT : T₁ ≠ T₂ := fun h ↦ ne_of_nonempty_disjoint (P.nonempty T₂ hT₂)
      (h ▸ (hdisj₁' S₂ hS₂ hneS.symm).mono_right hsub₂).symm rfl
    exact (hP.1 T₁ hT₁ T₂ hT₂ hneT).mono hsub₁ hsub₂
  have hP'_card : P'.parts.card = P.parts.card - 1 := by
    have h1 := P.card_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁
    have h2 := P₁.card_merge hA₁_1 hQa_1 hne_A₁Qa hnA
    have h3 := P₂.card_merge hB₁_2 hQb_2 hne_B₁Qb hnB; rw [h3, h2, h1]; omega
  have hpot_le : pot g P ≤ pot g P' :=
    (pot_split g P h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁ (partPot_split_color g C₁ j)).symm.le.trans
      ((pot_le_merge g P₁ hA₁_1 hQa_1 hne_A₁Qa hnA).trans
        (pot_le_merge g P₂ hB₁_2 hQb_2 hne_B₁Qb hnB))
  by_cases heq_m : P'.parts.card = m - 1
  · exact hnot ((completeColorable_iff_exists_indepPartition (m - 1)).mpr ⟨P', hP'_comp, heq_m⟩)
  · have hm_le' : m ≤ P'.parts.card := by have := hP.2.1; omega
    obtain ⟨hpot_rev, hcard_rev⟩ := hP.2.2 P' hP'_comp hm_le'
    have hcard_le := hcard_rev (le_antisymm hpot_rev hpot_le); omega

private lemma case_split_coarsen {V : Type*} [Finite V] {G : SimpleGraph V} {r m : ℕ}
    (g : G.Coloring (Fin r)) (hnot : ¬ G.CompleteColorable (m - 1)) {P : IndepPartition G}
    (hP : IsOptimalPartition g m P) {C₁ C₂ : Finset V} (h₁ : C₁ ∈ P.parts) (h₂ : C₂ ∈ P.parts)
    (hne : C₁ ≠ C₂) {j : Fin r}
    (hA₁_ne : (C₁.filter (fun v ↦ g v = j)).Nonempty)
    (hB₁_ne : (C₁.filter (fun v ↦ g v ≠ j)).Nonempty)
    (hA₂_ne : (C₂.filter (fun v ↦ g v = j)).Nonempty)
    (hB₂_ne : (C₂.filter (fun v ↦ g v ≠ j)).Nonempty)
    (h1_all : (∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → HasEdge G (C₁.filter (fun v ↦ g v = j)) Q) ∨
      (∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → HasEdge G (C₁.filter (fun v ↦ g v ≠ j)) Q))
    (h2_all : (∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → HasEdge G (C₂.filter (fun v ↦ g v = j)) Q) ∨
      (∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → HasEdge G (C₂.filter (fun v ↦ g v ≠ j)) Q)) : False := by
  classical
  have hdisj₁ := filter_disjoint_not C₁ (fun v ↦ g v = j)
  have hdisj₂ := filter_disjoint_not C₂ (fun v ↦ g v = j)
  have hAB₁ := filter_union_not C₁ (fun v ↦ g v = j)
  have hAB₂ := filter_union_not C₂ (fun v ↦ g v = j)
  let P₁ := P.split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁
  have hA₁_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inl rfl)
  have hB₁_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inl rfl))
  have hC₂_1 := (P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inr ⟨h₂, hne.symm⟩))
  let P₂ := P₁.split hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂
  have hA₁_2 := (P₁.mem_split hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr
    (Or.inr (Or.inr ⟨hA₁_1, P.filter_ne_part h₁ h₂ hne hA₁_ne⟩))
  have hB₁_2 := (P₁.mem_split hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr
    (Or.inr (Or.inr ⟨hB₁_1, P.filter_ne_part h₁ h₂ hne hB₁_ne⟩))
  have hA₂_2 := (P₁.mem_split hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr (Or.inl rfl)
  have hne_A₁A₂ := P.filter_ne_filter h₁ h₂ hne hA₁_ne (q := fun v ↦ g v = j)
  have hnadj : ¬ HasEdge G (C₁.filter fun v ↦ g v = j) (C₂.filter fun v ↦ g v = j) :=
    not_hasEdge_of_coloring_const (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      fun _ hv ↦ (Finset.mem_filter.mp hv).2
  let P₀ := P₂.merge hA₁_2 hA₂_2 hne_A₁A₂ hnadj
  have hpot1 := pot_split g P h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁ (partPot_split_color g C₁ j)
  have hpot2 := pot_split g P₁ hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂ (partPot_split_color g C₂ j)
  have hpot_lt : pot g P < pot g P₀ := hpot1 ▸ hpot2 ▸ pot_lt_merge g P₂ hA₁_2 hA₂_2 hne_A₁A₂ hnadj
    (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
  have hR_in : ∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → Q ∈ P₀.parts := fun Q hQ hQ1 hQ2 ↦
    (P₂.mem_merge hA₁_2 hA₂_2 hne_A₁A₂ hnadj).mpr (Or.inr
      ⟨(P₁.mem_split hC₂_1 hA₂_ne hB₂_ne hdisj₂ hAB₂).mpr (Or.inr (Or.inr
        ⟨(P.mem_split h₁ hA₁_ne hB₁_ne hdisj₁ hAB₁).mpr (Or.inr (Or.inr ⟨hQ, hQ1⟩)), hQ2⟩)),
       (P.filter_ne_part h₁ hQ hQ1.symm hA₁_ne).symm,
       (P.filter_ne_part h₂ hQ hQ2.symm hA₂_ne).symm⟩)
  have hX_mem := (P₂.mem_merge hA₁_2 hA₂_2 hne_A₁A₂ hnadj).mpr (Or.inl rfl)
  rcases h1_all with hA₁_all | hB₁_all
  · exact finish_with_anchor g hnot hP h₁ h₂ hne P₀ hX_mem hR_in (fun Q hQ hQ1 hQ2 ↦
      (hA₁_all Q hQ hQ1 hQ2).mono Finset.subset_union_left Finset.Subset.rfl) hpot_lt
  · rcases h2_all with hA₂_all | _
    · exact finish_with_anchor g hnot hP h₁ h₂ hne P₀ hX_mem hR_in (fun Q hQ hQ1 hQ2 ↦
        (hA₂_all Q hQ hQ1 hQ2).mono Finset.subset_union_right Finset.Subset.rfl) hpot_lt
    · have hB₁_mem := (P₂.mem_merge hA₁_2 hA₂_2 hne_A₁A₂ hnadj).mpr (Or.inr ⟨hB₁_2,
        (ne_of_nonempty_disjoint hA₁_ne hdisj₁).symm,
        P.filter_ne_filter h₁ h₂ hne hB₁_ne (q := fun v ↦ g v = j)⟩)
      exact finish_with_anchor g hnot hP h₁ h₂ hne P₀ hB₁_mem hR_in hB₁_all hpot_lt

end PartitionHelpers

/-! ### 2. Harary--Hedetniemi--Prins Homomorphism Interpolation -/

section Interpolation

private lemma forall_of_not_exists_erase₂ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : IndepPartition G} {C₁ C₂ : Finset V} {p q : Finset V → Prop}
    (h : ¬ ((∃ Q ∈ (P.parts.erase C₁).erase C₂, p Q) ∧
      ∃ Q ∈ (P.parts.erase C₁).erase C₂, q Q)) :
    (∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → ¬ p Q) ∨
      ∀ Q ∈ P.parts, Q ≠ C₁ → Q ≠ C₂ → ¬ q Q := by
  rcases not_and_or.mp h with h | h <;> [left; right] <;> exact fun Q hQ h1 h2 hp ↦
    h ⟨Q, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hQ⟩⟩, hp⟩

/-- **Stepwise Homomorphism Interpolation (Harary--Hedetniemi--Prins 1967):**
If a finite simple graph `G` is properly `r`-colorable and completely `m`-colorable with `r < m`,
then `G` is completely `(m - 1)`-colorable. -/
theorem completeColorable_pred_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {r m : ℕ} (hr : G.Colorable r) (hrm : r < m) (hm : G.CompleteColorable m) :
    G.CompleteColorable (m - 1) := by
  classical
  cases nonempty_fintype V
  by_cases hr0 : r = 0
  · subst hr0; have hEmpty : IsEmpty V := G.colorable_zero_iff.mp hr
    have hle := hm.card_le; rw [Fintype.card_eq_zero] at hle; omega
  by_contra hnot
  obtain ⟨g⟩ := hr
  obtain ⟨P, hP⟩ := exists_optimal_complete_partition g hm
  let rep : P.parts → Fin r := fun C ↦ g (P.nonempty C.val C.property).choose
  have hcard_lt : Fintype.card (Fin r) < Fintype.card P.parts := by
    simpa using lt_of_lt_of_le hrm hP.2.1
  obtain ⟨C₁p, C₂p, hne_p, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt rep hcard_lt
  let C₁ := C₁p.val; let C₂ := C₂p.val
  have h₁ : C₁ ∈ P.parts := C₁p.property; have h₂ : C₂ ∈ P.parts := C₂p.property
  have hne : C₁ ≠ C₂ := fun h ↦ hne_p (Subtype.ext h)
  let j : Fin r := rep C₁p
  let A₁ := C₁.filter (fun v ↦ g v = j); let B₁ := C₁.filter (fun v ↦ g v ≠ j)
  let A₂ := C₂.filter (fun v ↦ g v = j); let B₂ := C₂.filter (fun v ↦ g v ≠ j)
  have hA₁_ne : A₁.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨(P.nonempty C₁ h₁).choose_spec, rfl⟩⟩
  have hA₂_ne : A₂.Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨(P.nonempty C₂ h₂).choose_spec, hcol_eq.symm⟩⟩
  by_cases hB₁ : B₁.Nonempty
  · by_cases hB₂ : B₂.Nonempty
    · let R := (P.parts.erase C₁).erase C₂
      have hR_sub : R ⊆ P.parts := fun _ hQ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ)
      have hC₁_not : C₁ ∉ R := fun h ↦ Finset.notMem_erase C₁ _ (Finset.mem_of_mem_erase h)
      have hC₂_not : C₂ ∉ R := Finset.notMem_erase C₂ _
      by_cases h3a : (∃ Q_a ∈ R, ¬ HasEdge G A₁ Q_a) ∧ (∃ Q_b ∈ R, ¬ HasEdge G B₁ Q_b)
      · obtain ⟨⟨Q_a, hQa, hnA⟩, ⟨Q_b, hQb, hnB⟩⟩ := h3a
        exact case_split_merge g hnot hP h₁ hA₁_ne hB₁ (hR_sub hQa) (fun h ↦ hC₁_not (h ▸ hQa))
          hnA (hR_sub hQb) (fun h ↦ hC₁_not (h ▸ hQb)) hnB
      · by_cases h3b : (∃ Q_a ∈ R, ¬ HasEdge G A₂ Q_a) ∧ (∃ Q_b ∈ R, ¬ HasEdge G B₂ Q_b)
        · obtain ⟨⟨Q_a, hQa, hnA⟩, ⟨Q_b, hQb, hnB⟩⟩ := h3b
          exact case_split_merge g hnot hP h₂ hA₂_ne hB₂ (hR_sub hQa) (fun h ↦ hC₂_not (h ▸ hQa))
            hnA (hR_sub hQb) (fun h ↦ hC₂_not (h ▸ hQb)) hnB
        · exact case_split_coarsen g hnot hP h₁ h₂ hne hA₁_ne hB₁ hA₂_ne hB₂
            (by simpa only [Classical.not_not] using forall_of_not_exists_erase₂ h3a)
            (by simpa only [Classical.not_not] using forall_of_not_exists_erase₂ h3b)
    · have hC₂_col : ∀ v ∈ C₂, g v = j :=
        fun v hv ↦ by_contra fun hne_c ↦ hB₂ ⟨v, Finset.mem_filter.mpr ⟨hv, hne_c⟩⟩
      exact case_empty_left g hnot hP h₂ h₁ hne.symm hC₂_col hA₁_ne hB₁
  · have hC₁_col : ∀ v ∈ C₁, g v = j :=
      fun v hv ↦ by_contra fun hne_c ↦ hB₁ ⟨v, Finset.mem_filter.mpr ⟨hv, hne_c⟩⟩
    by_cases hB₂ : B₂.Nonempty
    · exact case_empty_left g hnot hP h₁ h₂ hne hC₁_col hA₂_ne hB₂
    · have hC₂_col : ∀ v ∈ C₂, g v = j :=
        fun v hv ↦ by_contra fun hne_c ↦ hB₂ ⟨v, Finset.mem_filter.mpr ⟨hv, hne_c⟩⟩
      exact not_hasEdge_of_coloring_const hC₁_col hC₂_col (hP.1 C₁ h₁ C₂ h₂ hne)

/-- **Harary--Hedetniemi--Prins Homomorphism Interpolation Theorem (finite-step form):**
If `G` is properly `r`-colorable and completely `m`-colorable with `r ≤ k ≤ m`, then `G` is
completely `k`-colorable. -/
theorem completeColorable_of_colorable_of_completeColorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {r k m : ℕ} (hr : G.Colorable r) (hrk : r ≤ k) (hkm : k ≤ m)
    (hm : G.CompleteColorable m) : G.CompleteColorable k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    exact ih (by omega) (by simpa using completeColorable_pred_of_colorable hr (by omega) hm)

/-- **Chromatic-Achromatic Interval Interpolation:**
Every integer `k` satisfying `G.chromaticNumber ≤ k` and `(k : ℕ∞) ≤ G.achromaticNumber`
is realized by a complete proper `k`-coloring of `G`. -/
theorem completeColorable_of_chromaticNumber_le_of_le_achromaticNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hlo : G.chromaticNumber ≤ k)
    (hhi : (k : ℕ∞) ≤ G.achromaticNumber) : G.CompleteColorable k := by
  have hkm : k ≤ G.achromaticNumber.toNat := by
    rw [← G.natCast_toNat_achromaticNumber] at hhi; exact Nat.cast_le.mp hhi
  exact completeColorable_of_colorable_of_completeColorable
    (chromaticNumber_le_iff_colorable.mp hlo) le_rfl hkm G.completeColorable_toNat_achromaticNumber

/-- Explicit coloring witness form of
`SimpleGraph.completeColorable_of_chromaticNumber_le_of_le_achromaticNumber`. -/
theorem exists_isComplete_coloring_of_chromaticNumber_le_of_le_achromaticNumber
    {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hlo : G.chromaticNumber ≤ k)
    (hhi : (k : ℕ∞) ≤ G.achromaticNumber) : ∃ c : G.Coloring (Fin k), c.IsComplete :=
  completeColorable_of_chromaticNumber_le_of_le_achromaticNumber hlo hhi

/-- Above `G.chromaticNumber`, complete `k`-colorability holds iff
`(k : ℕ∞) ≤ G.achromaticNumber`. -/
theorem le_achromaticNumber_iff_completeColorable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hlo : G.chromaticNumber ≤ k) :
    (k : ℕ∞) ≤ G.achromaticNumber ↔ G.CompleteColorable k :=
  ⟨completeColorable_of_chromaticNumber_le_of_le_achromaticNumber hlo,
    CompleteColorable.le_achromaticNumber⟩

end Interpolation

/-! ### 3. Exact Small-Graph Evaluations -/

section SmallGraphs

/-- The 4-cycle `cycleGraph 4` has achromatic number `2`. -/
theorem achromaticNumber_cycleGraph_four : (cycleGraph 4).achromaticNumber = 2 := by
  apply le_antisymm
  · rw [← Nat.cast_two, achromaticNumber_le_iff]
    intro m ⟨c, hc⟩
    by_contra! hm
    have hnot_eq : ¬ (c 0 = c 2 ∧ c 1 = c 3) := by
      rintro ⟨h02, h13⟩
      have himg : (Finset.univ : Finset (Fin m)) ⊆ ({c 0, c 1} : Finset (Fin m)) := by
        intro a _; obtain ⟨v, rfl⟩ := hc.surjective a; fin_cases v <;> simp [h02, h13]
      have hcard := (Finset.card_le_card himg).trans Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at hcard; omega
    rcases not_and_or.mp hnot_eq with hne | hne <;>
    · obtain ⟨u, v, hadj, hu, hv⟩ := hc.forall_adj hne
      fin_cases u <;> fin_cases v <;> simp only [Fin.isValue] at hu hv hadj
      all_goals
        first
        | exact absurd hadj (by decide)
        | exact absurd hu (c.valid (by decide))
        | exact absurd hv (c.valid (by decide))
  · have hchi : (cycleGraph 4).chromaticNumber = 2 :=
      chromaticNumber_cycleGraph_of_even 4 (by decide) (by decide)
    exact hchi ▸ (cycleGraph 4).chromaticNumber_le_achromaticNumber

/-- The 4-vertex path `pathGraph 4` has achromatic number `3`. -/
theorem achromaticNumber_pathGraph_four : (pathGraph 4).achromaticNumber = 3 := by
  apply le_antisymm
  · rw [← Nat.cast_three, achromaticNumber_le_iff]
    intro m hm; by_contra! hm_gt
    have hm_eq : m = 4 := le_antisymm hm.card_le hm_gt; subst hm_eq
    obtain ⟨c, hc⟩ := hm
    have hinj : Function.Injective c := Finite.injective_iff_surjective.mpr hc.surjective
    obtain ⟨u, v, hadj, hu, hv⟩ := hc.forall_adj (hinj.ne (by decide : (0 : Fin 4) ≠ 2))
    exact absurd (hinj hu ▸ hinj hv ▸ hadj) (by decide)
  · rw [← Nat.cast_three]
    let f : Fin 4 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0
    let c : (pathGraph 4).Coloring (Fin 3) := Coloring.mk f fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [f, pathGraph_adj]
    refine CompleteColorable.le_achromaticNumber ⟨c, fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases a <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | exact ⟨0, 1, by simp [pathGraph_adj], rfl, rfl⟩
        | exact ⟨3, 2, by simp [pathGraph_adj], rfl, rfl⟩
        | exact ⟨1, 0, by simp [pathGraph_adj], rfl, rfl⟩
        | exact ⟨1, 2, by simp [pathGraph_adj], rfl, rfl⟩
        | exact ⟨2, 3, by simp [pathGraph_adj], rfl, rfl⟩
        | exact ⟨2, 1, by simp [pathGraph_adj], rfl, rfl⟩

/-- The complete graph `⊤ : SimpleGraph (Fin 3)` has achromatic number `3`. -/
theorem achromaticNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).achromaticNumber = 3 := by
  simp

end SmallGraphs

end SimpleGraph
