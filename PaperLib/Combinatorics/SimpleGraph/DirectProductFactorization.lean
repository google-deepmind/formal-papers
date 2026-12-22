/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SimpleGraph.SymmGraphProduct

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct-Product Prime Factorization of Connected Non-Bipartite Graphs

This module constructs the Hammack–Imrich–Klavžar Cartesian skeleton $S(Q)$ on symmetric graphs,
establishes two-factor direct-product common refinements via box-product common refinement and
twin-multiplicity GCD factorization, and proves Dörfler's (1974) existence and uniqueness of prime
factorizations for finite connected non-bipartite symmetric graphs under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.symmCommonNeighbors`, `PaperLib.SimpleGraph.symmCartesianSkeleton`:
  common open neighborhoods and the Hammack–Imrich–Klavžar Cartesian skeleton $S(Q)$ on symmetric
  graphs.
* `PaperLib.SimpleGraph.IsPrimeSymmGraph`, `PaperLib.SimpleGraph.SymmFactorization`,
  `PaperLib.SimpleGraph.IsPrimeFactorization`: primality and direct-product factorizations in the
  category of symmetric graphs with unit $K_1^*$.

## Main results

* `PaperLib.SimpleGraph.symmCartesianSkeleton_tensorProd`,
  `PaperLib.SimpleGraph.symmCartesianSkeleton_connected`: box-product identity
  $S(Q_1 \times Q_2) = S(Q_1) \mathbin{\square} S(Q_2)$ on twin-free symmetric graphs and
  connectedness of $S(Q)$ for finite connected non-bipartite graphs.
* `PaperLib.SimpleGraph.symmTensorProd_common_refinement`: two-factor direct-product common
  refinement for finite connected non-bipartite symmetric graphs.
* `PaperLib.SimpleGraph.exists_isPrimeFactorization`,
  `PaperLib.SimpleGraph.isPrimeFactorization_unique`: Dörfler (1974) / Hammack–Imrich–Klavžar
  existence and uniqueness (up to factor permutation and isomorphism) of prime factorizations for
  finite connected non-bipartite graphs on at least two vertices.

## References

* W. Dörfler, *Primfaktorzerlegung und Automorphismen des Kardinalproduktes von Graphen*, Glasnik
  Matematički 9(29) (1974), 15–27.
* R. Hammack, W. Imrich, S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  Theorem 8.17, ISBN 978-1-4398-1304-1.
* Robert Ganian, Thekla Hamm, Viktoriia Korchemna, Karolina Okrasa, Kirill Simonov, *The
  Fine-Grained Complexity of Graph Homomorphism Parameterized by Clique-Width*, arXiv:2210.06845
  (2022) (CC BY 4.0).

## Tags

direct product, tensor product, prime factorization, Cartesian skeleton, symmetric graph
-/

public section

open Function Set

namespace PaperLib.SimpleGraph

universe u

section PrimeFactorization

/-- Common open neighborhood `N_Q(x) ∩ N_Q(y)` in a symmetric graph `Q`. -/
def symmCommonNeighbors {X : Type*} (Q : SymmGraph X) (x y : X) : Set X :=
  symmNeighborSet Q x ∩ symmNeighborSet Q y

@[simp]
theorem mem_symmCommonNeighbors {X : Type*} {Q : SymmGraph X} {x y z : X} :
    z ∈ symmCommonNeighbors Q x y ↔ Q.Adj x z ∧ Q.Adj y z := by
  simp [symmCommonNeighbors]

/-- Hammack–Imrich–Klavžar Cartesian skeleton `S(Q)` (a loopless `SimpleGraph X`) of a symmetric
graph `Q`. -/
def symmCartesianSkeleton {X : Type*} (Q : SymmGraph X) : _root_.SimpleGraph X where
  Adj u v :=
    u ≠ v ∧ (symmCommonNeighbors Q u v).Nonempty ∧
      ¬ (∃ w : X, symmCommonNeighbors Q u v ⊂ symmCommonNeighbors Q u w ∧
        symmCommonNeighbors Q u v ⊂ symmCommonNeighbors Q v w) ∧
      ¬ (∃ w : X,
        (symmNeighborSet Q u ⊂ symmNeighborSet Q w ∧ symmNeighborSet Q w ⊂ symmNeighborSet Q v) ∨
        (symmNeighborSet Q v ⊂ symmNeighborSet Q w ∧ symmNeighborSet Q w ⊂ symmNeighborSet Q u))
  symm := ⟨fun u v ⟨hne, hcm, hd1, hd2⟩ ↦ by
    have hsym : ∀ a b, symmCommonNeighbors Q a b = symmCommonNeighbors Q b a :=
      fun _ _ ↦ Set.inter_comm _ _
    refine ⟨hne.symm, hsym u v ▸ hcm, fun ⟨w, h1, h2⟩ ↦ hd1 ⟨w, hsym u v ▸ h2, hsym u v ▸ h1⟩,
      fun ⟨w, h⟩ ↦ hd2 ⟨w, h.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Functoriality of `symmCartesianSkeleton` under symmetric-graph isomorphisms. -/
def symmCartesianSkeletonCongr {X Y : Type*} {Q₁ : SymmGraph X} {Q₂ : SymmGraph Y}
    (e : SymmGraph.Iso Q₁ Q₂) :
    symmCartesianSkeleton Q₁ ≃g symmCartesianSkeleton Q₂ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    have hnbhd : ∀ x : X, e '' symmNeighborSet Q₁ x = symmNeighborSet Q₂ (e x) := by
      intro x; ext y; simp only [Set.mem_image, mem_symmNeighborSet]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ e.map_rel_iff.mpr hz,
        fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
    have hcn : ∀ a b : X, e '' symmCommonNeighbors Q₁ a b = symmCommonNeighbors Q₂ (e a) (e b) := by
      intro a b
      rw [symmCommonNeighbors, symmCommonNeighbors, Set.image_inter e.injective, hnbhd, hnbhd]
    have hssub : ∀ {s t : Set X}, e '' s ⊂ e '' t ↔ s ⊂ t := fun {s t} ↦
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(Set.image_subset_image_iff e.injective).mp h₁,
        fun h ↦ h₂ (Set.image_mono h)⟩,
       fun ⟨h₁, h₂⟩ ↦ ⟨Set.image_mono h₁,
         fun h ↦ h₂ ((Set.image_subset_image_iff e.injective).mp h)⟩⟩
    change (symmCartesianSkeleton Q₂).Adj (e u) (e v) ↔ (symmCartesianSkeleton Q₁).Adj u v
    simp only [symmCartesianSkeleton, e.injective.ne_iff, ← hcn u v, Set.image_nonempty]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
    · rw [not_iff_not]
      refine ⟨fun ⟨w', h₁, h₂⟩ ↦ ?_, fun ⟨w, h₁, h₂⟩ ↦ ⟨e w,
        by rw [← hcn]; exact hssub.mpr h₁, by rw [← hcn]; exact hssub.mpr h₂⟩⟩
      have hcn1 : e '' symmCommonNeighbors Q₁ u (e.symm w') = symmCommonNeighbors Q₂ (e u) w' := by
        rw [hcn, e.apply_symm_apply]
      have hcn2 : e '' symmCommonNeighbors Q₁ v (e.symm w') = symmCommonNeighbors Q₂ (e v) w' := by
        rw [hcn, e.apply_symm_apply]
      exact ⟨e.symm w', hssub.mp (hcn1 ▸ h₁), hssub.mp (hcn2 ▸ h₂)⟩
    · rw [not_iff_not]
      constructor
      · rintro ⟨w', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨e.symm w', Or.inl ⟨by rwa [← hssub, hnbhd, hnbhd, e.apply_symm_apply],
            by rwa [← hssub, hnbhd, hnbhd, e.apply_symm_apply]⟩⟩
        · exact ⟨e.symm w', Or.inr ⟨by rwa [← hssub, hnbhd, hnbhd, e.apply_symm_apply],
            by rwa [← hssub, hnbhd, hnbhd, e.apply_symm_apply]⟩⟩
      · rintro ⟨w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨e w, Or.inl ⟨by rwa [← hnbhd, ← hnbhd, hssub], by rwa [← hnbhd, ← hnbhd, hssub]⟩⟩
        · exact ⟨e w, Or.inr ⟨by rwa [← hnbhd, ← hnbhd, hssub], by rwa [← hnbhd, ← hnbhd, hssub]⟩⟩

private def isoOfEq {X : Type*} {G₁ G₂ : _root_.SimpleGraph X} (h : G₁ = G₂) : G₁ ≃g G₂ where
  toEquiv := Equiv.refl X
  map_rel_iff' := by subst h; rfl

private lemma prod_ssubset_left {α β : Type*} {A₁ A₂ : Set α} {B : Set β}
    (hB : B.Nonempty) (hA : A₁ ⊂ A₂) : A₁ ×ˢ B ⊂ A₂ ×ˢ B := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨a, ha2, ha1⟩ := Set.exists_of_ssubset hA
  exact ⟨Set.prod_mono hA.subset Subset.rfl,
    fun h ↦ ha1 (h (show (a, b) ∈ A₂ ×ˢ B from ⟨ha2, hb⟩)).1⟩

private lemma prod_ssubset_right {α β : Type*} {A : Set α} {B₁ B₂ : Set β}
    (hA : A.Nonempty) (hB : B₁ ⊂ B₂) : A ×ˢ B₁ ⊂ A ×ˢ B₂ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb2, hb1⟩ := Set.exists_of_ssubset hB
  exact ⟨Set.prod_mono Subset.rfl hB.subset,
    fun h ↦ hb1 (h (show (a, b) ∈ A ×ˢ B₂ from ⟨ha, hb2⟩)).2⟩

private lemma prod_ssubset_cancel_left {α β : Type*} {A B : Set α} {C₁ C₂ : Set β}
    (hA : A.Nonempty) (hC₁ : C₁.Nonempty) (h1 : A ×ˢ C₁ ⊂ B ×ˢ C₂) (hBA : B ⊆ A) :
    C₁ ⊂ C₂ := by
  have hAB : A ⊆ B :=
    fun a ha ↦ (h1.subset (show (a, hC₁.some) ∈ A ×ˢ C₁ from ⟨ha, hC₁.some_mem⟩)).1
  have hEq : A = B := Subset.antisymm hAB hBA
  subst hEq
  refine ⟨fun c hc ↦ (h1.subset (show (hA.some, c) ∈ A ×ˢ C₁ from ⟨hA.some_mem, hc⟩)).2,
    fun hC21 ↦ h1.ne ?_⟩
  ext ⟨a, c⟩
  exact ⟨fun hx ↦ h1.subset hx, fun hx ↦ ⟨hx.1, hC21 hx.2⟩⟩

private lemma symmCartesianSkeleton_tensorProd_adj_snd {A B : Type*} {QA : SymmGraph A}
    {QB : SymmGraph B} (hQA : ∀ a : A, (symmNeighborSet QA a).Nonempty) (a : A) (b₁ b₂ : B) :
    (symmCartesianSkeleton (QA.tensorProd QB)).Adj (a, b₁) (a, b₂) ↔
      (symmCartesianSkeleton QB).Adj b₁ b₂ := by
  have hnb : ∀ (x : A) (y : B),
      symmNeighborSet (QA.tensorProd QB) (x, y) = symmNeighborSet QA x ×ˢ symmNeighborSet QB y :=
    fun _ _ ↦ by ext ⟨_, _⟩; simp [mem_symmNeighborSet]
  simp only [symmCartesianSkeleton, ne_eq, Prod.mk.injEq, true_and, symmCommonNeighbors, hnb,
    Set.prod_inter_prod, Set.inter_self, Set.prod_nonempty_iff, and_iff_right (hQA a)]
  refine and_congr_right fun _ ↦ and_congr_right fun hcm ↦ ?_
  have hb₁ : (symmNeighborSet QB b₁).Nonempty := hcm.mono Set.inter_subset_left
  have hb₂ : (symmNeighborSet QB b₂).Nonempty := hcm.mono Set.inter_subset_right
  refine and_congr (not_congr ?_) (not_congr ?_)
  · exact ⟨fun ⟨⟨a', b'⟩, h₁, h₂⟩ ↦ ⟨b',
        prod_ssubset_cancel_left (hQA a) hcm (by simpa only [hnb, Set.prod_inter_prod] using h₁)
          Set.inter_subset_left,
        prod_ssubset_cancel_left (hQA a) hcm (by simpa only [hnb, Set.prod_inter_prod] using h₂)
          Set.inter_subset_left⟩,
      fun ⟨b', h₁, h₂⟩ ↦ ⟨(a, b'),
        by simpa only [hnb, Set.prod_inter_prod, Set.inter_self] using
          prod_ssubset_right (hQA a) h₁,
        by simpa only [hnb, Set.prod_inter_prod, Set.inter_self] using
          prod_ssubset_right (hQA a) h₂⟩⟩
  · constructor
    · rintro ⟨⟨a', b'⟩, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · have ha₁ : symmNeighborSet QA a ⊆ symmNeighborSet QA a' :=
          fun x hx ↦ (h₁.subset (show (x, hb₁.some) ∈ _ ×ˢ _ from ⟨hx, hb₁.some_mem⟩)).1
        have ha₂ : symmNeighborSet QA a' ⊆ symmNeighborSet QA a :=
          fun x hx ↦ (h₂.subset (show (x, hb₁.some) ∈ _ ×ˢ _ from
            ⟨hx, (h₁.subset (show ((hQA a).some, hb₁.some) ∈ _ ×ˢ _ from
              ⟨(hQA a).some_mem, hb₁.some_mem⟩)).2⟩)).1
        have haEq : symmNeighborSet QA a' = symmNeighborSet QA a := Subset.antisymm ha₂ ha₁
        exact ⟨b', Or.inl ⟨prod_ssubset_cancel_left (hQA a) hb₁ h₁ haEq.subset,
          prod_ssubset_cancel_left (hQA a)
            (hb₁.mono fun b hb ↦ (h₁.subset (show ((hQA a).some, b) ∈ _ ×ˢ _ from
              ⟨(hQA a).some_mem, hb⟩)).2)
            (haEq ▸ h₂) Subset.rfl⟩⟩
      · have ha₁ : symmNeighborSet QA a ⊆ symmNeighborSet QA a' :=
          fun x hx ↦ (h₁.subset (show (x, hb₂.some) ∈ _ ×ˢ _ from ⟨hx, hb₂.some_mem⟩)).1
        have ha₂ : symmNeighborSet QA a' ⊆ symmNeighborSet QA a :=
          fun x hx ↦ (h₂.subset (show (x, hb₂.some) ∈ _ ×ˢ _ from
            ⟨hx, (h₁.subset (show ((hQA a).some, hb₂.some) ∈ _ ×ˢ _ from
              ⟨(hQA a).some_mem, hb₂.some_mem⟩)).2⟩)).1
        have haEq : symmNeighborSet QA a' = symmNeighborSet QA a := Subset.antisymm ha₂ ha₁
        exact ⟨b', Or.inr ⟨prod_ssubset_cancel_left (hQA a) hb₂ h₁ haEq.subset,
          prod_ssubset_cancel_left (hQA a)
            (hb₂.mono fun b hb ↦ (h₁.subset (show ((hQA a).some, b) ∈ _ ×ˢ _ from
              ⟨(hQA a).some_mem, hb⟩)).2)
            (haEq ▸ h₂) Subset.rfl⟩⟩
    · rintro ⟨b', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact ⟨(a, b'), Or.inl ⟨by simpa only [hnb] using prod_ssubset_right (hQA a) h₁,
          by simpa only [hnb] using prod_ssubset_right (hQA a) h₂⟩⟩
      · exact ⟨(a, b'), Or.inr ⟨by simpa only [hnb] using prod_ssubset_right (hQA a) h₁,
          by simpa only [hnb] using prod_ssubset_right (hQA a) h₂⟩⟩

/-- **Box-product factorization of the Cartesian skeleton on twin-free symmetric graphs**:
`S(Q₁ × Q₂) = S(Q₁) □ S(Q₂)`. -/
theorem symmCartesianSkeleton_tensorProd {X Y : Type*} {Q₁ : SymmGraph X} {Q₂ : SymmGraph Y}
    (hTF₁ : IsSymmTwinFree Q₁) (hTF₂ : IsSymmTwinFree Q₂)
    (hne₁ : ∀ x : X, (symmNeighborSet Q₁ x).Nonempty)
    (hne₂ : ∀ y : Y, (symmNeighborSet Q₂ y).Nonempty) :
    symmCartesianSkeleton (Q₁.tensorProd Q₂) =
      symmCartesianSkeleton Q₁ □ symmCartesianSkeleton Q₂ := by
  have hnbhd (x : X) (y : Y) :
      symmNeighborSet (Q₁.tensorProd Q₂) (x, y) = symmNeighborSet Q₁ x ×ˢ symmNeighborSet Q₂ y := by
    ext ⟨_, _⟩; simp [mem_symmNeighborSet]
  have hcn (x₁ x₂ : X) (y₁ y₂ : Y) : symmCommonNeighbors (Q₁.tensorProd Q₂) (x₁, y₁) (x₂, y₂) =
      symmCommonNeighbors Q₁ x₁ x₂ ×ˢ symmCommonNeighbors Q₂ y₁ y₂ := by
    rw [symmCommonNeighbors, symmCommonNeighbors, symmCommonNeighbors, hnbhd, hnbhd,
      Set.prod_inter_prod]
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  rw [SimpleGraph.boxProd_adj]
  by_cases hu : u₁ = u₂
  · subst hu
    simp only [(symmCartesianSkeleton Q₁).loopless.irrefl u₁, false_and, false_or, and_true]
    exact symmCartesianSkeleton_tensorProd_adj_snd hne₁ u₁ w₁ w₂
  · by_cases hw : w₁ = w₂
    · subst hw
      simp only [(symmCartesianSkeleton Q₂).loopless.irrefl w₁, false_and, or_false, and_true]
      let eswap0 : SymmGraph.Iso (Q₁.tensorProd Q₂) (Q₂.tensorProd Q₁) :=
        RelIso.mk (Equiv.prodComm X Y) (by simp [and_comm])
      let eswap := symmCartesianSkeletonCongr eswap0
      rw [← eswap.map_rel_iff]
      exact symmCartesianSkeleton_tensorProd_adj_snd hne₂ w₁ u₁ u₂
    · simp only [hu, hw, and_false, or_false, iff_false]
      rintro ⟨_, hcm, hd1, hd2⟩
      rw [hcn] at hcm
      have hcm₁ : (symmCommonNeighbors Q₁ u₁ u₂).Nonempty := (Set.prod_nonempty_iff.mp hcm).1
      have hcm₂ : (symmCommonNeighbors Q₂ w₁ w₂).Nonempty := (Set.prod_nonempty_iff.mp hcm).2
      have hne_nb₁ : symmNeighborSet Q₁ u₁ ≠ symmNeighborSet Q₁ u₂ := fun h ↦ hu (hTF₁.eq h)
      have hne_nb₂ : symmNeighborSet Q₂ w₁ ≠ symmNeighborSet Q₂ w₂ := fun h ↦ hw (hTF₂.eq h)
      have hd1_w : ∀ z₁ z₂,
          symmCommonNeighbors Q₁ u₁ u₂ ×ˢ symmCommonNeighbors Q₂ w₁ w₂ ⊂
            symmCommonNeighbors Q₁ u₁ z₁ ×ˢ symmCommonNeighbors Q₂ w₁ z₂ →
          symmCommonNeighbors Q₁ u₁ u₂ ×ˢ symmCommonNeighbors Q₂ w₁ w₂ ⊂
            symmCommonNeighbors Q₁ u₂ z₁ ×ˢ symmCommonNeighbors Q₂ w₂ z₂ → False :=
        fun z₁ z₂ h₁ h₂ ↦ hd1 ⟨(z₁, z₂), by simpa only [hcn] using h₁, by simpa only [hcn] using h₂⟩
      have hc₁ : symmNeighborSet Q₁ u₁ ⊂ symmNeighborSet Q₁ u₂ ∨
          symmNeighborSet Q₁ u₂ ⊂ symmNeighborSet Q₁ u₁ ∨
          (symmCommonNeighbors Q₁ u₁ u₂ ⊂ symmNeighborSet Q₁ u₁ ∧
            symmCommonNeighbors Q₁ u₁ u₂ ⊂ symmNeighborSet Q₁ u₂) := by
        by_cases h12 : symmNeighborSet Q₁ u₁ ⊆ symmNeighborSet Q₁ u₂
        · exact Or.inl ⟨h12, fun h21 ↦ hne_nb₁ (Subset.antisymm h12 h21)⟩
        · by_cases h21 : symmNeighborSet Q₁ u₂ ⊆ symmNeighborSet Q₁ u₁
          · exact Or.inr (Or.inl ⟨h21, fun h ↦ hne_nb₁ (Subset.antisymm h h21)⟩)
          · exact Or.inr (Or.inr ⟨⟨Set.inter_subset_left,
                fun h ↦ h12 (h.trans Set.inter_subset_right)⟩,
              ⟨Set.inter_subset_right, fun h ↦ h21 (h.trans Set.inter_subset_left)⟩⟩)
      have hc₂ : symmNeighborSet Q₂ w₁ ⊂ symmNeighborSet Q₂ w₂ ∨
          symmNeighborSet Q₂ w₂ ⊂ symmNeighborSet Q₂ w₁ ∨
          (symmCommonNeighbors Q₂ w₁ w₂ ⊂ symmNeighborSet Q₂ w₁ ∧
            symmCommonNeighbors Q₂ w₁ w₂ ⊂ symmNeighborSet Q₂ w₂) := by
        by_cases h12 : symmNeighborSet Q₂ w₁ ⊆ symmNeighborSet Q₂ w₂
        · exact Or.inl ⟨h12, fun h21 ↦ hne_nb₂ (Subset.antisymm h12 h21)⟩
        · by_cases h21 : symmNeighborSet Q₂ w₂ ⊆ symmNeighborSet Q₂ w₁
          · exact Or.inr (Or.inl ⟨h21, fun h ↦ hne_nb₂ (Subset.antisymm h h21)⟩)
          · exact Or.inr (Or.inr ⟨⟨Set.inter_subset_left,
                fun h ↦ h12 (h.trans Set.inter_subset_right)⟩,
              ⟨Set.inter_subset_right, fun h ↦ h21 (h.trans Set.inter_subset_left)⟩⟩)
      have hself₁ (a) : symmCommonNeighbors Q₁ a a = symmNeighborSet Q₁ a := Set.inter_self _
      have hself₂ (b) : symmCommonNeighbors Q₂ b b = symmNeighborSet Q₂ b := Set.inter_self _
      have hcn_comm₁ (a b) : symmCommonNeighbors Q₁ a b = symmCommonNeighbors Q₁ b a :=
        Set.inter_comm _ _
      have hcn_comm₂ (a b) : symmCommonNeighbors Q₂ a b = symmCommonNeighbors Q₂ b a :=
        Set.inter_comm _ _
      have hcn_l₁ : ∀ {a b}, symmNeighborSet Q₁ a ⊆ symmNeighborSet Q₁ b →
          symmCommonNeighbors Q₁ a b = symmNeighborSet Q₁ a := Set.inter_eq_left.mpr
      have hcn_r₁ : ∀ {a b}, symmNeighborSet Q₁ b ⊆ symmNeighborSet Q₁ a →
          symmCommonNeighbors Q₁ a b = symmNeighborSet Q₁ b := Set.inter_eq_right.mpr
      have hcn_l₂ : ∀ {a b}, symmNeighborSet Q₂ a ⊆ symmNeighborSet Q₂ b →
          symmCommonNeighbors Q₂ a b = symmNeighborSet Q₂ a := Set.inter_eq_left.mpr
      have hcn_r₂ : ∀ {a b}, symmNeighborSet Q₂ b ⊆ symmNeighborSet Q₂ a →
          symmCommonNeighbors Q₂ a b = symmNeighborSet Q₂ b := Set.inter_eq_right.mpr
      rcases hc₁ with hGu12 | hGu21 | ⟨hGu1, hGu2⟩ <;>
        rcases hc₂ with hHw12 | hHw21 | ⟨hHw1, hHw2⟩
      · exact hd2 ⟨(u₁, w₂), Or.inl ⟨by simpa only [hnbhd] using prod_ssubset_right (hne₁ u₁) hHw12,
          by simpa only [hnbhd] using prod_ssubset_left (hne₂ w₂) hGu12⟩⟩
      · refine hd1_w u₂ w₁ ?_ ?_
        · rw [hcn_l₁ hGu12.subset, hcn_r₂ hHw21.subset, hself₂]
          exact prod_ssubset_right (hne₁ u₁) hHw21
        · rw [hcn_l₁ hGu12.subset, hself₁, hcn_comm₂ w₂ w₁, hcn_r₂ hHw21.subset]
          exact prod_ssubset_left (hne₂ w₂) hGu12
      · refine hd1_w u₂ w₁ ?_ ?_
        · rw [hself₂]; exact prod_ssubset_right hcm₁ hHw1
        · rw [hself₁, hcn_comm₂ w₂ w₁]
          exact prod_ssubset_left hcm₂ (hcn_l₁ hGu12.subset ▸ hGu12)
      · refine hd1_w u₁ w₂ ?_ ?_
        · rw [hself₁, hcn_r₁ hGu21.subset, hcn_l₂ hHw12.subset]
          exact prod_ssubset_left (hne₂ w₁) hGu21
        · rw [hcn_comm₁ u₂ u₁, hcn_r₁ hGu21.subset, hcn_l₂ hHw12.subset, hself₂]
          exact prod_ssubset_right (hne₁ u₂) hHw12
      · exact hd2 ⟨(u₂, w₁), Or.inr ⟨by simpa only [hnbhd] using prod_ssubset_right (hne₁ u₂) hHw21,
          by simpa only [hnbhd] using prod_ssubset_left (hne₂ w₁) hGu21⟩⟩
      · refine hd1_w u₁ w₂ ?_ ?_
        · rw [hself₁, hcn_r₁ hGu21.subset]
          exact prod_ssubset_left hcm₂ hGu21
        · rw [hcn_comm₁ u₂ u₁, hcn_r₁ hGu21.subset, hself₂]
          exact prod_ssubset_right (hne₁ u₂) hHw2
      · refine hd1_w u₁ w₂ ?_ ?_
        · rw [hself₁]; exact prod_ssubset_left hcm₂ hGu1
        · rw [hcn_comm₁ u₂ u₁, hself₂]
          exact prod_ssubset_right hcm₁ (hcn_l₂ hHw12.subset ▸ hHw12)
      · refine hd1_w u₂ w₁ ?_ ?_
        · rw [hcn_r₂ hHw21.subset, hself₂]
          exact prod_ssubset_right hcm₁ hHw21
        · rw [hself₁, hcn_comm₂ w₂ w₁, hcn_r₂ hHw21.subset]
          exact prod_ssubset_left (hne₂ w₂) hGu2
      · refine hd1_w u₁ w₂ ?_ ?_
        · rw [hself₁]; exact prod_ssubset_left hcm₂ hGu1
        · rw [hcn_comm₁ u₂ u₁, hself₂]
          exact prod_ssubset_right hcm₁ hHw2

/-- Potential-descent connectivity of `symmCartesianSkeleton Q` on any finite connected
non-bipartite symmetric graph `Q`. -/
theorem symmCartesianSkeleton_connected {X : Type*} [Finite X] {Q : SymmGraph X}
    (hconn : IsSymmConnected Q) (hnb : ¬ IsSymmBipartite Q) :
    (symmCartesianSkeleton Q).Connected := by
  let pot : X → X → ℕ := fun u v ↦
    (Nat.card X + 1) * (Nat.card X - (symmCommonNeighbors Q u v).ncard) +
      ((symmNeighborSet Q u \ symmNeighborSet Q v) ∪
        (symmNeighborSet Q v \ symmNeighborSet Q u)).ncard
  have hncard_le : ∀ s : Set X, s.ncard ≤ Nat.card X := fun s ↦ by
    rw [← Set.ncard_univ X]
    exact Set.ncard_le_ncard (Set.subset_univ s) (Set.toFinite _)
  have hsdiff_chain : ∀ {A B C : Set X}, A ⊂ B → B ⊂ C →
      ((A \ B) ∪ (B \ A) ⊂ (A \ C) ∪ (C \ A)) ∧ ((B \ C) ∪ (C \ B) ⊂ (A \ C) ∪ (C \ A)) := by
    intro A B C hAB hBC
    have hAC := hAB.trans hBC
    rw [Set.sdiff_eq_empty.mpr hAB.subset, Set.empty_union,
      Set.sdiff_eq_empty.mpr hBC.subset, Set.empty_union,
      Set.sdiff_eq_empty.mpr hAC.subset, Set.empty_union]
    refine ⟨⟨Set.sdiff_subset_sdiff hBC.subset Subset.rfl, fun hsub ↦ ?_⟩,
      ⟨Set.sdiff_subset_sdiff Subset.rfl hAB.subset, fun hsub ↦ ?_⟩⟩
    · obtain ⟨c, hcC, hcB⟩ := Set.exists_of_ssubset hBC
      exact hcB (hsub ⟨hcC, fun hm ↦ hcB (hAB.subset hm)⟩).1
    · obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
      exact (hsub ⟨hBC.subset hbB, hbA⟩).2 hbB
  have hreach_cm : ∀ u v : X, (symmCommonNeighbors Q u v).Nonempty →
      (symmCartesianSkeleton Q).Reachable u v := by
    suffices h : ∀ k : ℕ, ∀ u v : X, (symmCommonNeighbors Q u v).Nonempty →
        pot u v ≤ k → (symmCartesianSkeleton Q).Reachable u v from
      fun u v hcm ↦ h (pot u v) u v hcm le_rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u v hcm hk
      by_cases huv : u = v
      · exact huv ▸ .refl u
      · by_cases hadj : (symmCartesianSkeleton Q).Adj u v
        · exact hadj.reachable
        · simp only [symmCartesianSkeleton, huv, ne_eq, not_false_eq_true, hcm, true_and,
            not_and, not_not] at hadj
          by_cases hd1 : ∃ w : X, symmCommonNeighbors Q u v ⊂ symmCommonNeighbors Q u w ∧
              symmCommonNeighbors Q u v ⊂ symmCommonNeighbors Q v w
          · obtain ⟨w, h₁, h₂⟩ := hd1
            have h₂' : symmCommonNeighbors Q u v ⊂ symmCommonNeighbors Q w v := by
              rwa [show symmCommonNeighbors Q w v = symmCommonNeighbors Q v w from
                Set.inter_comm _ _]
            have hlt1 : pot u w < pot u v := by
              have hc := Set.ncard_lt_ncard h₁ (Set.toFinite _)
              have hle_uw := hncard_le (symmCommonNeighbors Q u w)
              have hm : (Nat.card X + 1) * (Nat.card X - (symmCommonNeighbors Q u w).ncard) +
                  (Nat.card X + 1) ≤
                  (Nat.card X + 1) * (Nat.card X - (symmCommonNeighbors Q u v).ncard) := by
                rw [← Nat.mul_succ]
                exact Nat.mul_le_mul_left _ (by omega)
              have hd := hncard_le ((symmNeighborSet Q u \ symmNeighborSet Q w) ∪
                (symmNeighborSet Q w \ symmNeighborSet Q u))
              dsimp [pot]; omega
            have hlt2 : pot w v < pot u v := by
              have hc := Set.ncard_lt_ncard h₂' (Set.toFinite _)
              have hle_wv := hncard_le (symmCommonNeighbors Q w v)
              have hm : (Nat.card X + 1) * (Nat.card X - (symmCommonNeighbors Q w v).ncard) +
                  (Nat.card X + 1) ≤
                  (Nat.card X + 1) * (Nat.card X - (symmCommonNeighbors Q u v).ncard) := by
                rw [← Nat.mul_succ]
                exact Nat.mul_le_mul_left _ (by omega)
              have hd := hncard_le ((symmNeighborSet Q w \ symmNeighborSet Q v) ∪
                (symmNeighborSet Q v \ symmNeighborSet Q w))
              dsimp [pot]; omega
            exact (ih _ (lt_of_lt_of_le hlt1 hk) u w (hcm.mono h₁.subset) le_rfl).trans
              (ih _ (lt_of_lt_of_le hlt2 hk) w v (hcm.mono h₂'.subset) le_rfl)
          · obtain ⟨w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hadj hd1
            · have huv_eq : symmCommonNeighbors Q u v = symmNeighborSet Q u :=
                Set.inter_eq_left.mpr (h₁.subset.trans h₂.subset)
              have huw_eq : symmCommonNeighbors Q u w = symmNeighborSet Q u :=
                Set.inter_eq_left.mpr h₁.subset
              have hwv_eq : symmCommonNeighbors Q w v = symmNeighborSet Q w :=
                Set.inter_eq_left.mpr h₂.subset
              obtain ⟨hs₁, hs₂⟩ := hsdiff_chain h₁ h₂
              have hlt1 : pot u w < pot u v := by
                dsimp [pot]; rw [huw_eq, huv_eq]
                exact Nat.add_lt_add_left (Set.ncard_lt_ncard hs₁ (Set.toFinite _)) _
              have hlt2 : pot w v < pot u v := by
                dsimp [pot]; rw [hwv_eq, huv_eq]
                have hle_cn := Set.ncard_le_ncard h₁.subset (Set.toFinite _)
                exact Nat.add_lt_add_of_le_of_lt
                  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle_cn _))
                  (Set.ncard_lt_ncard hs₂ (Set.toFinite _))
              have hune : (symmNeighborSet Q u).Nonempty := huv_eq ▸ hcm
              exact (ih _ (lt_of_lt_of_le hlt1 hk) u w (huw_eq ▸ hune) le_rfl).trans
                (ih _ (lt_of_lt_of_le hlt2 hk) w v (hwv_eq ▸ hune.mono h₁.subset) le_rfl)
            · have huv_eq : symmCommonNeighbors Q u v = symmNeighborSet Q v :=
                Set.inter_eq_right.mpr (h₁.subset.trans h₂.subset)
              have hvw_eq : symmCommonNeighbors Q w v = symmNeighborSet Q v :=
                Set.inter_eq_right.mpr h₁.subset
              have huw_eq : symmCommonNeighbors Q u w = symmNeighborSet Q w :=
                Set.inter_eq_right.mpr h₂.subset
              obtain ⟨hs₁, hs₂⟩ := hsdiff_chain h₁ h₂
              have hcomm : ∀ a b : X,
                  ((symmNeighborSet Q a \ symmNeighborSet Q b) ∪
                    (symmNeighborSet Q b \ symmNeighborSet Q a)) =
                  ((symmNeighborSet Q b \ symmNeighborSet Q a) ∪
                    (symmNeighborSet Q a \ symmNeighborSet Q b)) := fun _ _ ↦ Set.union_comm _ _
              have hlt1 : pot u w < pot u v := by
                dsimp [pot]; rw [huw_eq, huv_eq, hcomm u w, hcomm u v]
                have hle_cn := Set.ncard_le_ncard h₁.subset (Set.toFinite _)
                exact Nat.add_lt_add_of_le_of_lt
                  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle_cn _))
                  (Set.ncard_lt_ncard hs₂ (Set.toFinite _))
              have hlt2 : pot w v < pot u v := by
                dsimp [pot]; rw [hvw_eq, huv_eq, hcomm w v, hcomm u v]
                exact Nat.add_lt_add_left (Set.ncard_lt_ncard hs₁ (Set.toFinite _)) _
              have hvne : (symmNeighborSet Q v).Nonempty := huv_eq ▸ hcm
              exact (ih _ (lt_of_lt_of_le hlt1 hk) u w (huw_eq ▸ hvne.mono h₁.subset) le_rfl).trans
                (ih _ (lt_of_lt_of_le hlt2 hk) w v (hvw_eq ▸ hvne) le_rfl)
  have heven_walk : ∀ {u v : X} (p : SymmWalk Q u v), Even p.length →
      (symmCartesianSkeleton Q).Reachable u v := by
    suffices haux : ∀ n : ℕ, ∀ {x y : X} (q : SymmWalk Q x y), q.length = n →
        Even n → (symmCartesianSkeleton Q).Reachable x y from
      fun {u v} p hev ↦ haux _ p rfl hev
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro x y q hlen hn
      cases q with
      | nil => exact .refl _
      | cons ha q1 =>
          cases q1 with
          | nil => subst hlen; simp at hn
          | cons hb q2 =>
              have hlen2 : q2.length + 2 = n := by simpa using hlen
              exact (hreach_cm _ _
                  ⟨_, mem_symmCommonNeighbors.mpr ⟨ha, Q.symm hb⟩⟩).trans
                (ihn q2.length (by omega) q2 rfl (by simpa [← hlen2, Nat.even_add] using hn))
  have : Nonempty X := hconn.nonempty
  refine @SimpleGraph.Connected.mk X (symmCartesianSkeleton Q) (fun u v ↦ ?_) hconn.nonempty
  obtain ⟨p⟩ := hconn.walk u v
  rcases Nat.even_or_odd p.length with hp | hp
  · exact heven_walk p hp
  · obtain ⟨c, hc⟩ := hconn.exists_odd_closed_walk hnb u
    exact heven_walk (c.append p) (by rw [SymmWalk.length_append]; exact hc.add_odd hp)

private def listGcd : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

private lemma listGcd_dvd : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → listGcd l ∣ x
  | _, _ :: _, h => (List.mem_cons.mp h).elim (fun hx ↦ hx ▸ Nat.gcd_dvd_left _ _)
      fun hm ↦ (Nat.gcd_dvd_right _ _).trans (listGcd_dvd hm)

private lemma listGcd_mul_right : ∀ (l : List ℕ) (k : ℕ),
    listGcd (l.map (· * k)) = listGcd l * k
  | [], _ => by simp [listGcd]
  | x :: xs, k => by simp [listGcd, listGcd_mul_right xs k, Nat.gcd_mul_right]

private noncomputable def finGcd {X : Type*} [Fintype X] (f : X → ℕ) : ℕ :=
  listGcd ((Finset.univ : Finset X).toList.map f)

private lemma finGcd_dvd {X : Type*} [Fintype X] (f : X → ℕ) (x : X) : finGcd f ∣ f x :=
  listGcd_dvd (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩)

private lemma finGcd_pos {X : Type*} [Fintype X] [Nonempty X] {f : X → ℕ}
    (hf : ∀ x, 0 < f x) : 0 < finGcd f :=
  let ⟨x₀⟩ := ‹Nonempty X›; Nat.pos_of_dvd_of_pos (finGcd_dvd f x₀) (hf x₀)

private lemma finGcd_mul_right {X : Type*} [Fintype X] (f : X → ℕ) (k : ℕ) :
    finGcd (fun x ↦ f x * k) = finGcd f * k := by
  unfold finGcd; rw [← listGcd_mul_right, List.map_map]; rfl

/-- Positive integer $2 \times 2$ block-rank-$1$ identity
`m₁ a b * n₁ c d = m₂ a c * n₂ b d` factors simultaneously as
`m₁ a b = α a * β b`, `n₁ c d = γ c * δ d`, `m₂ a c = α a * γ c`, `n₂ b d = β b * δ d`. -/
private theorem factor_positive_multiplicity_grid {A B C D : Type*}
    [Finite A] [Finite B] [Finite C] [Finite D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    {m₁ : A → B → ℕ} {n₁ : C → D → ℕ} {m₂ : A → C → ℕ} {n₂ : B → D → ℕ}
    (hm₁ : ∀ a b, 0 < m₁ a b) (hn₁ : ∀ c d, 0 < n₁ c d)
    (hm₂ : ∀ a c, 0 < m₂ a c) (hn₂ : ∀ b d, 0 < n₂ b d)
    (heq : ∀ a b c d, m₁ a b * n₁ c d = m₂ a c * n₂ b d) :
    ∃ (α : A → ℕ) (β : B → ℕ) (γ : C → ℕ) (δ : D → ℕ),
      (∀ a b, m₁ a b = α a * β b) ∧ (∀ c d, n₁ c d = γ c * δ d) ∧
      (∀ a c, m₂ a c = α a * γ c) ∧ (∀ b d, n₂ b d = β b * δ d) := by
  cases nonempty_fintype A; cases nonempty_fintype B
  cases nonempty_fintype C; cases nonempty_fintype D
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨c₀⟩ := ‹Nonempty C›; obtain ⟨d₀⟩ := ‹Nonempty D›
  let g := finGcd fun a ↦ m₁ a b₀
  have hg_pos : 0 < g := finGcd_pos fun a ↦ hm₁ a b₀
  let α₀ : A → ℕ := fun a ↦ m₁ a b₀ / g
  have hα₀_mul : ∀ a, α₀ a * g = m₁ a b₀ := fun a ↦ Nat.div_mul_cancel (finGcd_dvd _ a)
  have hα₀_pos : ∀ a, 0 < α₀ a := fun a ↦ by
    by_contra h0; have h0' : α₀ a = 0 := by omega
    have hm := hα₀_mul a; rw [h0', zero_mul] at hm; exact (hm₁ a b₀).ne hm
  have hα₀_gcd : finGcd α₀ = 1 := by
    have := finGcd_mul_right α₀ g
    simp only [hα₀_mul] at this
    exact Nat.eq_of_mul_eq_mul_right hg_pos (by linarith)
  let β₁ : B → ℕ := fun b ↦ finGcd fun a ↦ m₁ a b
  have hβ₁_pos : ∀ b, 0 < β₁ b := fun b ↦ finGcd_pos fun a ↦ hm₁ a b
  have hm₁_fac : ∀ a b, m₁ a b = α₀ a * β₁ b := by
    intro a b
    have hcross : ∀ a', m₁ a' b * m₁ a₀ b₀ = α₀ a' * (g * m₁ a₀ b) := fun a' ↦ by
      have h1 := heq a' b c₀ d₀
      have h2 := heq a₀ b c₀ d₀
      have h3 := heq a' b₀ c₀ d₀
      have h4 := heq a₀ b₀ c₀ d₀
      have h_m1 : m₁ a' b * m₁ a₀ b₀ * (n₁ c₀ d₀ * n₁ c₀ d₀) =
          m₁ a' b₀ * m₁ a₀ b * (n₁ c₀ d₀ * n₁ c₀ d₀) := by
        calc m₁ a' b * m₁ a₀ b₀ * (n₁ c₀ d₀ * n₁ c₀ d₀)
            = (m₁ a' b * n₁ c₀ d₀) * (m₁ a₀ b₀ * n₁ c₀ d₀) := by ring
          _ = (m₂ a' c₀ * n₂ b d₀) * (m₂ a₀ c₀ * n₂ b₀ d₀) := by rw [h1, h4]
          _ = (m₂ a' c₀ * n₂ b₀ d₀) * (m₂ a₀ c₀ * n₂ b d₀) := by ring
          _ = (m₁ a' b₀ * n₁ c₀ d₀) * (m₁ a₀ b * n₁ c₀ d₀) := by rw [← h3, ← h2]
          _ = m₁ a' b₀ * m₁ a₀ b * (n₁ c₀ d₀ * n₁ c₀ d₀) := by ring
      have hcanc := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hn₁ c₀ d₀) (hn₁ c₀ d₀)) h_m1
      rw [hcanc, ← hα₀_mul a']
      ring
    have hgcd_eq : β₁ b * m₁ a₀ b₀ = g * m₁ a₀ b := by
      have lhs := (finGcd_mul_right (fun a' ↦ m₁ a' b) (m₁ a₀ b₀)).symm
      have rhs := finGcd_mul_right α₀ (g * m₁ a₀ b)
      simp only [hcross, hα₀_gcd, one_mul] at lhs rhs
      exact lhs.trans rhs
    have : m₁ a b * m₁ a₀ b₀ = (α₀ a * β₁ b) * m₁ a₀ b₀ := by
      rw [hcross a, ← hgcd_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right (hm₁ a₀ b₀) this
  let γ₂ : C → ℕ := fun c ↦ finGcd fun a ↦ m₂ a c
  have hγ₂_pos : ∀ c, 0 < γ₂ c := fun c ↦ finGcd_pos fun a ↦ hm₂ a c
  have hm₂_fac : ∀ a c, m₂ a c = α₀ a * γ₂ c := by
    intro a c
    have hcross : ∀ a', m₂ a' c * n₂ b₀ d₀ = α₀ a' * (g * n₁ c d₀) := fun a' ↦ by
      rw [← heq a' b₀ c d₀, ← hα₀_mul a']; ring
    have hgcd_eq : γ₂ c * n₂ b₀ d₀ = g * n₁ c d₀ := by
      have lhs := (finGcd_mul_right (fun a' ↦ m₂ a' c) (n₂ b₀ d₀)).symm
      have rhs := finGcd_mul_right α₀ (g * n₁ c d₀)
      simp only [hcross, hα₀_gcd, one_mul] at lhs rhs
      exact lhs.trans rhs
    have : m₂ a c * n₂ b₀ d₀ = (α₀ a * γ₂ c) * n₂ b₀ d₀ := by
      rw [hcross a, ← hgcd_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right (hn₂ b₀ d₀) this
  have hsub1 : ∀ b c d, β₁ b * n₁ c d = γ₂ c * n₂ b d := fun b c d ↦ by
    have h := heq a₀ b c d
    rw [hm₁_fac, hm₂_fac] at h
    exact Nat.eq_of_mul_eq_mul_left (hα₀_pos a₀) (by linarith)
  let h := finGcd β₁
  have hh_pos : 0 < h := finGcd_pos hβ₁_pos
  let β₀ : B → ℕ := fun b ↦ β₁ b / h
  have hβ₀_mul : ∀ b, β₀ b * h = β₁ b := fun b ↦ Nat.div_mul_cancel (finGcd_dvd _ b)
  have hβ₀_pos : ∀ b, 0 < β₀ b := fun b ↦ by
    by_contra h0; have h0' : β₀ b = 0 := by omega
    have hm := hβ₀_mul b; rw [h0', zero_mul] at hm; exact (hβ₁_pos b).ne hm
  have hβ₀_gcd : finGcd β₀ = 1 := by
    have := finGcd_mul_right β₀ h; simp only [hβ₀_mul] at this
    exact Nat.eq_of_mul_eq_mul_right hh_pos (by linarith)
  let δ₁ : D → ℕ := fun d ↦ finGcd fun b ↦ n₂ b d
  have hn₂_fac : ∀ b d, n₂ b d = β₀ b * δ₁ d := by
    intro b d
    have hcross : ∀ b', n₂ b' d * γ₂ c₀ = β₀ b' * (h * n₁ c₀ d) := fun b' ↦ by
      have := (hsub1 b' c₀ d).symm; rw [← hβ₀_mul b'] at this; linarith
    have hgcd_eq : δ₁ d * γ₂ c₀ = h * n₁ c₀ d := by
      have lhs := (finGcd_mul_right (fun b' ↦ n₂ b' d) (γ₂ c₀)).symm
      have rhs := finGcd_mul_right β₀ (h * n₁ c₀ d)
      simp only [hcross, hβ₀_gcd, one_mul] at lhs rhs; exact lhs.trans rhs
    have : n₂ b d * γ₂ c₀ = (β₀ b * δ₁ d) * γ₂ c₀ := by rw [hcross b, ← hgcd_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right (hγ₂_pos c₀) this
  have hsub2 : ∀ c d, h * n₁ c d = γ₂ c * δ₁ d := fun c d ↦ by
    have hs := hsub1 b₀ c d; rw [← hβ₀_mul b₀, hn₂_fac] at hs
    exact Nat.eq_of_mul_eq_mul_left (hβ₀_pos b₀) (by linarith)
  let q := Nat.gcd h (finGcd γ₂)
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hh_pos
  let h' := h / q
  have hh'_mul : h' * q = h := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hh'_pos : 0 < h' :=
    Nat.pos_of_ne_zero fun h0 ↦ hh_pos.ne' (by rw [← hh'_mul, h0, zero_mul])
  let γ : C → ℕ := fun c ↦ γ₂ c / q
  have hγ_mul : ∀ c, γ c * q = γ₂ c := fun c ↦
    Nat.div_mul_cancel ((Nat.gcd_dvd_right h _).trans (finGcd_dvd γ₂ c))
  have hcop : Nat.Coprime h' (finGcd γ) := by
    rw [Nat.Coprime]
    have h1 : finGcd γ * q = finGcd γ₂ := by
      have := finGcd_mul_right γ q; simp only [hγ_mul] at this; exact this.symm
    have h2 : Nat.gcd (h' * q) (finGcd γ * q) = Nat.gcd h' (finGcd γ) * q :=
      Nat.gcd_mul_right h' q (finGcd γ)
    rw [hh'_mul, h1] at h2
    exact Nat.eq_of_mul_eq_mul_right hq_pos (by linarith)
  have hdvd_δ₁ : ∀ d, h' ∣ δ₁ d := fun d ↦ by
    have hcross : ∀ c, n₁ c d * h' = γ c * δ₁ d := fun c ↦ by
      have hs := hsub2 c d; rw [← hh'_mul, ← hγ_mul c] at hs
      exact Nat.eq_of_mul_eq_mul_right hq_pos (by linarith)
    have hgcd_eq : (finGcd fun c ↦ n₁ c d) * h' = finGcd γ * δ₁ d := by
      have lhs := (finGcd_mul_right (fun c ↦ n₁ c d) h').symm
      have rhs := finGcd_mul_right γ (δ₁ d)
      simp only [hcross] at lhs; exact lhs.trans rhs
    exact hcop.dvd_of_dvd_mul_left ⟨finGcd fun c ↦ n₁ c d, by linarith⟩
  let δ : D → ℕ := fun d ↦ δ₁ d / h'
  have hδ_mul : ∀ d, δ d * h' = δ₁ d := fun d ↦ Nat.div_mul_cancel (hdvd_δ₁ d)
  have hn₁_fac : ∀ c d, n₁ c d = γ c * δ d := fun c d ↦ by
    have hs := hsub2 c d; rw [← hh'_mul, ← hγ_mul c, ← hδ_mul d] at hs
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hh'_pos hq_pos) (by linarith)
  refine ⟨fun a ↦ q * α₀ a, fun b ↦ h' * β₀ b, γ, δ,
    fun a b ↦ ?_, hn₁_fac, fun a c ↦ ?_, fun b d ↦ ?_⟩
  · rw [hm₁_fac, ← hβ₀_mul b, ← hh'_mul]; ring
  · rw [hm₂_fac, ← hγ_mul c]; ring
  · rw [hn₂_fac, ← hδ_mul d]; ring

private lemma symmTwinQuot_tensorProd_iso {X : Type*} {Y : Type*}
    (GX : SymmGraph X) (GY : SymmGraph Y)
    (hx : ∀ x, (symmNeighborSet GX x).Nonempty) (hy : ∀ y, (symmNeighborSet GY y).Nonempty) :
    ∃ e : SymmGraph.Iso (symmTwinQuot (GX.tensorProd GY))
        ((symmTwinQuot GX).tensorProd (symmTwinQuot GY)),
      ∀ (x : X) (y : Y),
        e (Quotient.mk _ (x, y)) = (Quotient.mk _ x, Quotient.mk _ y) ∧
        symmTwinMult (GX.tensorProd GY) (Quotient.mk _ (x, y)) =
          symmTwinMult GX (Quotient.mk _ x) * symmTwinMult GY (Quotient.mk _ y) := by
  have hrel : ∀ (p₁ p₂ : X × Y),
      (symmTwinSetoid (GX.tensorProd GY)).r p₁ p₂ ↔
        (symmTwinSetoid GX).r p₁.1 p₂.1 ∧ (symmTwinSetoid GY).r p₁.2 p₂.2 := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hnb : ∀ a b, symmNeighborSet (GX.tensorProd GY) (a, b) =
        symmNeighborSet GX a ×ˢ symmNeighborSet GY b :=
      fun _ _ ↦ by ext ⟨_, _⟩; simp [mem_symmNeighborSet]
    simp only [symmTwinSetoid_rel, hnb]
    refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
    · obtain ⟨b, hb⟩ := hy y₁
      have hb' : b ∈ symmNeighborSet GY y₂ :=
        (Set.ext_iff.mp heq ((hx x₁).some, b)).mp ⟨(hx x₁).some_mem, hb⟩ |>.2
      ext a; exact ⟨fun ha ↦ ((Set.ext_iff.mp heq (a, b)).mp ⟨ha, hb⟩).1,
        fun ha ↦ ((Set.ext_iff.mp heq (a, b)).mpr ⟨ha, hb'⟩).1⟩
    · obtain ⟨a, ha⟩ := hx x₁
      have ha' : a ∈ symmNeighborSet GX x₂ :=
        (Set.ext_iff.mp heq (a, (hy y₁).some)).mp ⟨ha, (hy y₁).some_mem⟩ |>.1
      ext b; exact ⟨fun hb ↦ ((Set.ext_iff.mp heq (a, b)).mp ⟨ha, hb⟩).2,
        fun hb ↦ ((Set.ext_iff.mp heq (a, b)).mpr ⟨ha', hb⟩).2⟩
  let toP : Quotient (symmTwinSetoid (GX.tensorProd GY)) →
      Quotient (symmTwinSetoid GX) × Quotient (symmTwinSetoid GY) :=
    Quotient.lift (fun p ↦ (Quotient.mk _ p.1, Quotient.mk _ p.2)) fun p₁ p₂ hp ↦
      Prod.ext (Quotient.sound ((hrel p₁ p₂).mp hp).1) (Quotient.sound ((hrel p₁ p₂).mp hp).2)
  let fromP : Quotient (symmTwinSetoid GX) × Quotient (symmTwinSetoid GY) →
      Quotient (symmTwinSetoid (GX.tensorProd GY)) :=
    fun qp ↦ Quotient.liftOn₂ qp.1 qp.2 (fun x y ↦ Quotient.mk _ (x, y))
      fun x₁ y₁ x₂ y₂ hx₁ hy₁ ↦ Quotient.sound ((hrel (x₁, y₁) (x₂, y₂)).mpr ⟨hx₁, hy₁⟩)
  refine ⟨RelIso.mk
    { toFun := toP, invFun := fromP, left_inv := Quotient.ind fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨qx, qy⟩ ↦ Quotient.inductionOn₂ qx qy fun _ _ ↦ rfl }
    (fun {a b} ↦ Quotient.inductionOn₂ a b fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp [toP]),
    fun x y ↦ ⟨rfl, ?_⟩⟩
  simp only [symmTwinMult_eq]; rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun ⟨⟨x', y'⟩, hxy⟩ ↦
        (⟨x', Quotient.sound ((hrel (x', y') (x, y)).mp (Quotient.exact hxy)).1⟩,
         ⟨y', Quotient.sound ((hrel (x', y') (x, y)).mp (Quotient.exact hxy)).2⟩)
      invFun := fun ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ ↦
        ⟨(x', y'), Quotient.sound
          ((hrel (x', y') (x, y)).mpr ⟨Quotient.exact hx', Quotient.exact hy'⟩)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

private def symmBlowup_tensorProd_iso {X : Type*} {Y : Type*} (SX : SymmGraph X)
    (SY : SymmGraph Y) (mx : X → ℕ) (my : Y → ℕ) :
    SymmGraph.Iso (symmBlowup (SX.tensorProd SY) fun p ↦ mx p.1 * my p.2)
      ((symmBlowup SX mx).tensorProd (symmBlowup SY my)) :=
  RelIso.mk
    { toFun := fun ⟨⟨x, y⟩, k⟩ ↦
        (⟨x, (finProdFinEquiv.symm k).1⟩, ⟨y, (finProdFinEquiv.symm k).2⟩)
      invFun := fun ⟨⟨x, i⟩, ⟨y, j⟩⟩ ↦ ⟨(x, y), finProdFinEquiv (i, j)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp }
    (fun {_ _} ↦ by simp)

private lemma isSymmConnected_symmTwinQuot {X : Type*} {SX : SymmGraph X}
    (h : IsSymmConnected SX) : IsSymmConnected (symmTwinQuot SX) :=
  h.of_surjective ⟨Quotient.mk _, fun _ _ hadj ↦ (symmTwinQuot_adj SX _ _).mpr hadj⟩
    (by simpa using Quotient.mk_surjective)

private lemma not_isSymmBipartite_symmTwinQuot {X : Type*} {SX : SymmGraph X}
    (h : ¬ IsSymmBipartite SX) : ¬ IsSymmBipartite (symmTwinQuot SX) :=
  fun hb ↦ h (hb.pullback ⟨Quotient.mk _, fun _ _ hadj ↦ (symmTwinQuot_adj SX _ _).mpr hadj⟩)

/-- **Two-factor common refinement for connected non-bipartite symmetric graphs**: any isomorphism
`G₁.tensorProd H₁ ≃ G₂.tensorProd H₂` between finite connected non-bipartite symmetric graphs
refines to four finite connected non-bipartite factors `FA, FB, FC, FD` such that
`G₁ ≃ FA × FB`, `H₁ ≃ FC × FD`, `G₂ ≃ FA × FC`, `H₂ ≃ FB × FD`. -/
theorem symmTensorProd_common_refinement.{u₁, u₂}
    {V₁ : Type u₁} {W₁ : Type u₂} {V₂ : Type*} {W₂ : Type*}
    [Finite V₁] [Finite W₁] [Finite V₂] [Finite W₂]
    {G₁ : SymmGraph V₁} {H₁ : SymmGraph W₁} {G₂ : SymmGraph V₂} {H₂ : SymmGraph W₂}
    (hG₁ : IsSymmConnected G₁) (hnbG₁ : ¬ IsSymmBipartite G₁)
    (hH₁ : IsSymmConnected H₁) (hnbH₁ : ¬ IsSymmBipartite H₁)
    (ψ : SymmGraph.Iso (G₁.tensorProd H₁) (G₂.tensorProd H₂)) :
    ∃ (TA TB : Type u₁) (TC TD : Type u₂)
      (_ : Finite TA) (_ : Finite TB) (_ : Finite TC) (_ : Finite TD)
      (FA : SymmGraph TA) (FB : SymmGraph TB) (FC : SymmGraph TC) (FD : SymmGraph TD),
      Nonempty (SymmGraph.Iso G₁ (FA.tensorProd FB)) ∧
      Nonempty (SymmGraph.Iso H₁ (FC.tensorProd FD)) ∧
      Nonempty (SymmGraph.Iso G₂ (FA.tensorProd FC)) ∧
      Nonempty (SymmGraph.Iso H₂ (FB.tensorProd FD)) := by
  classical
  cases nonempty_fintype V₁; cases nonempty_fintype W₁
  cases nonempty_fintype V₂; cases nonempty_fintype W₂
  have hprod₁ := symmTensorProd_connected_not_bipartite_iff.mpr ⟨⟨hG₁, hnbG₁⟩, ⟨hH₁, hnbH₁⟩⟩
  have hprod₂ : IsSymmConnected (G₂.tensorProd H₂) ∧ ¬ IsSymmBipartite (G₂.tensorProd H₂) :=
    ⟨hprod₁.1.of_iso ψ, fun hb ↦ hprod₁.2 (hb.pullback (SymmHom.ofIso ψ))⟩
  obtain ⟨⟨hG₂, hnbG₂⟩, ⟨hH₂, hnbH₂⟩⟩ := symmTensorProd_connected_not_bipartite_iff.mp hprod₂
  let Q₁ := symmTwinQuot G₁; let R₁ := symmTwinQuot H₁
  let Q₂ := symmTwinQuot G₂; let R₂ := symmTwinQuot H₂
  have hneG₁ := hG₁.symmNeighborSet_nonempty_of_not_bipartite hnbG₁
  have hneH₁ := hH₁.symmNeighborSet_nonempty_of_not_bipartite hnbH₁
  have hneG₂ := hG₂.symmNeighborSet_nonempty_of_not_bipartite hnbG₂
  have hneH₂ := hH₂.symmNeighborSet_nonempty_of_not_bipartite hnbH₂
  obtain ⟨eQP₁, heQP₁⟩ := symmTwinQuot_tensorProd_iso G₁ H₁ hneG₁ hneH₁
  obtain ⟨eQP₂, heQP₂⟩ := symmTwinQuot_tensorProd_iso G₂ H₂ hneG₂ hneH₂
  let ψQuot : SymmGraph.Iso (symmTwinQuot (G₁.tensorProd H₁))
      (symmTwinQuot (G₂.tensorProd H₂)) :=
    RelIso.mk
      { toFun := Quotient.lift (fun p ↦ Quotient.mk _ (ψ p)) fun p₁ p₂ hp ↦ by
          apply Quotient.sound
          change (symmTwinSetoid _).r _ _ at hp ⊢; simp only [symmTwinSetoid_rel] at hp ⊢
          ext z; have hz := Set.ext_iff.mp hp (ψ.symm z)
          simp only [mem_symmNeighborSet] at hz ⊢
          rw [← ψ.map_rel_iff, ← ψ.map_rel_iff] at hz; simpa [ψ.apply_symm_apply] using hz
        invFun := Quotient.lift (fun q ↦ Quotient.mk _ (ψ.symm q)) fun q₁ q₂ hq ↦ by
          apply Quotient.sound
          change (symmTwinSetoid _).r _ _ at hq ⊢; simp only [symmTwinSetoid_rel] at hq ⊢
          ext z; have hz := Set.ext_iff.mp hq (ψ z)
          simp only [mem_symmNeighborSet] at hz ⊢
          rw [← ψ.symm.map_rel_iff, ← ψ.symm.map_rel_iff] at hz; simpa [ψ.symm_apply_apply] using hz
        left_inv := Quotient.ind fun _ ↦ by simp
        right_inv := Quotient.ind fun _ ↦ by simp }
      (fun {a b} ↦ Quotient.inductionOn₂ a b fun x y ↦ by
        change (symmTwinQuot _).Adj (Quotient.mk _ (ψ x)) (Quotient.mk _ (ψ y)) ↔
          (symmTwinQuot _).Adj (Quotient.mk _ x) (Quotient.mk _ y)
        simp only [symmTwinQuot_adj]; exact ψ.map_rel_iff)
  have hψQuot_mult : ∀ q, symmTwinMult (G₁.tensorProd H₁) q =
      symmTwinMult (G₂.tensorProd H₂) (ψQuot q) := Quotient.ind fun p ↦ by
    simp only [symmTwinMult_eq]
    exact Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨ψ x, by
          change Quotient.mk _ (ψ x) = ψQuot (Quotient.mk _ p); rw [← hx]; rfl⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨ψ.symm y, by simpa [ψQuot] using congrArg ψQuot.symm hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply y) }
  let φ : SymmGraph.Iso (Q₁.tensorProd R₁) (Q₂.tensorProd R₂) := eQP₁.symm.trans (ψQuot.trans eQP₂)
  have hQ₁_conn : IsSymmConnected Q₁ := isSymmConnected_symmTwinQuot hG₁
  have hR₁_conn : IsSymmConnected R₁ := isSymmConnected_symmTwinQuot hH₁
  have hQ₁_nb : ¬ IsSymmBipartite Q₁ := not_isSymmBipartite_symmTwinQuot hnbG₁
  have hR₁_nb : ¬ IsSymmBipartite R₁ := not_isSymmBipartite_symmTwinQuot hnbH₁
  have hQ₂_conn : IsSymmConnected Q₂ := isSymmConnected_symmTwinQuot hG₂
  have hR₂_conn : IsSymmConnected R₂ := isSymmConnected_symmTwinQuot hH₂
  have hQ₂_nb : ¬ IsSymmBipartite Q₂ := not_isSymmBipartite_symmTwinQuot hnbG₂
  have hR₂_nb : ¬ IsSymmBipartite R₂ := not_isSymmBipartite_symmTwinQuot hnbH₂
  have hskel₁ := symmCartesianSkeleton_tensorProd (isSymmTwinFree_symmTwinQuot G₁)
    (isSymmTwinFree_symmTwinQuot H₁)
    (hQ₁_conn.symmNeighborSet_nonempty_of_not_bipartite hQ₁_nb)
    (hR₁_conn.symmNeighborSet_nonempty_of_not_bipartite hR₁_nb)
  have hskel₂ := symmCartesianSkeleton_tensorProd (isSymmTwinFree_symmTwinQuot G₂)
    (isSymmTwinFree_symmTwinQuot H₂)
    (hQ₂_conn.symmNeighborSet_nonempty_of_not_bipartite hQ₂_nb)
    (hR₂_conn.symmNeighborSet_nonempty_of_not_bipartite hR₂_nb)
  let φSkel : symmCartesianSkeleton Q₁ □ symmCartesianSkeleton R₁ ≃g
      symmCartesianSkeleton Q₂ □ symmCartesianSkeleton R₂ :=
    (isoOfEq hskel₁.symm).trans ((symmCartesianSkeletonCongr φ).trans (isoOfEq hskel₂))
  obtain ⟨A, B, C, D, GA, GB, GC, GD, eQ₁, eR₁, eQ₂, eR₂, hGA, hGB, hGC, hGD, hswap⟩ :=
    _root_.SimpleGraph.boxProduct_common_refinement
      (symmCartesianSkeleton_connected hQ₁_conn hQ₁_nb)
      (symmCartesianSkeleton_connected hR₁_conn hR₁_nb) φSkel
  have : Nonempty A := hGA.nonempty; have : Nonempty B := hGB.nonempty
  have : Nonempty C := hGC.nonempty; have : Nonempty D := hGD.nonempty
  have hφ_swap : ∀ (a : A) (b : B) (c : C) (d : D),
      φ (eQ₁.symm (a, b), eR₁.symm (c, d)) = (eQ₂.symm (a, c), eR₂.symm (b, d)) := hswap
  -- Equation (⋆): direct-product adjacency relation on A × B × C × D
  have hstar : ∀ (a a' : A) (b b' : B) (c c' : C) (d d' : D),
      (Q₁.Adj (eQ₁.symm (a, b)) (eQ₁.symm (a', b')) ∧
        R₁.Adj (eR₁.symm (c, d)) (eR₁.symm (c', d'))) ↔
      (Q₂.Adj (eQ₂.symm (a, c)) (eQ₂.symm (a', c')) ∧
        R₂.Adj (eR₂.symm (b, d)) (eR₂.symm (b', d'))) := by
    intro a a' b b' c c' d d'
    have hiff := φ.map_rel_iff (a := (eQ₁.symm (a, b), eR₁.symm (c, d)))
      (b := (eQ₁.symm (a', b'), eR₁.symm (c', d')))
    rw [hφ_swap, hφ_swap] at hiff
    simp only [SymmGraph.tensorProd_adj] at hiff
    exact hiff.symm
  -- Pick reference edges in Q₁ and R₁
  obtain ⟨u₀⟩ := hQ₁_conn.nonempty
  obtain ⟨u₀', hu₀⟩ := hQ₁_conn.symmNeighborSet_nonempty_of_not_bipartite hQ₁_nb u₀
  obtain ⟨w₀⟩ := hR₁_conn.nonempty
  obtain ⟨w₀', hw₀⟩ := hR₁_conn.symmNeighborSet_nonempty_of_not_bipartite hR₁_nb w₀
  let a₁ := (eQ₁ u₀).1; let b₁ := (eQ₁ u₀).2
  let a₁' := (eQ₁ u₀').1; let b₁' := (eQ₁ u₀').2
  let c₁ := (eR₁ w₀).1; let d₁ := (eR₁ w₀).2
  let c₁' := (eR₁ w₀').1; let d₁' := (eR₁ w₀').2
  have hedgeQ₁ : Q₁.Adj (eQ₁.symm (a₁, b₁)) (eQ₁.symm (a₁', b₁')) := by
    simpa [a₁, b₁, a₁', b₁'] using mem_symmNeighborSet.mp hu₀
  have hedgeR₁ : R₁.Adj (eR₁.symm (c₁, d₁)) (eR₁.symm (c₁', d₁')) := by
    simpa [c₁, d₁, c₁', d₁'] using mem_symmNeighborSet.mp hw₀
  obtain ⟨hQA_edge, hRB_edge⟩ := (hstar a₁ a₁' b₁ b₁' c₁ c₁' d₁ d₁').mp ⟨hedgeQ₁, hedgeR₁⟩
  have hQ₁_split : ∀ (a a' : A) (b b' : B),
      Q₁.Adj (eQ₁.symm (a, b)) (eQ₁.symm (a', b')) ↔
        Q₂.Adj (eQ₂.symm (a, c₁)) (eQ₂.symm (a', c₁')) ∧
        R₂.Adj (eR₂.symm (b, d₁)) (eR₂.symm (b', d₁')) := fun a a' b b' ↦
    (and_iff_left hedgeR₁).symm.trans (hstar a a' b b' c₁ c₁' d₁ d₁')
  have hR₁_split : ∀ (c c' : C) (d d' : D),
      R₁.Adj (eR₁.symm (c, d)) (eR₁.symm (c', d')) ↔
        Q₂.Adj (eQ₂.symm (a₁, c)) (eQ₂.symm (a₁', c')) ∧
        R₂.Adj (eR₂.symm (b₁, d)) (eR₂.symm (b₁', d')) := fun c c' d d' ↦
    (and_iff_right hedgeQ₁).symm.trans (hstar a₁ a₁' b₁ b₁' c c' d d')
  have hQA_symm : ∀ a a' : A,
      Q₂.Adj (eQ₂.symm (a, c₁)) (eQ₂.symm (a', c₁')) →
      Q₂.Adj (eQ₂.symm (a', c₁)) (eQ₂.symm (a, c₁')) := by
    intro a a' ha
    have hRB_rev : R₂.Adj (eR₂.symm (b₁', d₁)) (eR₂.symm (b₁, d₁')) :=
      ((hQ₁_split a₁' a₁ b₁' b₁).mp (Q₁.symm hedgeQ₁)).2
    have h1 : Q₁.Adj (eQ₁.symm (a, b₁')) (eQ₁.symm (a', b₁)) :=
      (hQ₁_split a a' b₁' b₁).mpr ⟨ha, hRB_rev⟩
    exact ((hQ₁_split a' a b₁ b₁').mp (Q₁.symm h1)).1
  have hQB_symm : ∀ b b' : B,
      R₂.Adj (eR₂.symm (b, d₁)) (eR₂.symm (b', d₁')) →
      R₂.Adj (eR₂.symm (b', d₁)) (eR₂.symm (b, d₁')) := by
    intro b b' hb
    have hQA_rev : Q₂.Adj (eQ₂.symm (a₁', c₁)) (eQ₂.symm (a₁, c₁')) :=
      ((hQ₁_split a₁' a₁ b₁' b₁).mp (Q₁.symm hedgeQ₁)).1
    have h1 : Q₁.Adj (eQ₁.symm (a₁', b)) (eQ₁.symm (a₁, b')) :=
      (hQ₁_split a₁' a₁ b b').mpr ⟨hQA_rev, hb⟩
    exact ((hQ₁_split a₁ a₁' b' b).mp (Q₁.symm h1)).2
  have hQC_symm : ∀ c c' : C,
      Q₂.Adj (eQ₂.symm (a₁, c)) (eQ₂.symm (a₁', c')) →
      Q₂.Adj (eQ₂.symm (a₁, c')) (eQ₂.symm (a₁', c)) := by
    intro c c' hc
    have hRD_rev : R₂.Adj (eR₂.symm (b₁, d₁')) (eR₂.symm (b₁', d₁)) :=
      ((hR₁_split c₁' c₁ d₁' d₁).mp (R₁.symm hedgeR₁)).2
    have h1 : R₁.Adj (eR₁.symm (c, d₁')) (eR₁.symm (c', d₁)) :=
      (hR₁_split c c' d₁' d₁).mpr ⟨hc, hRD_rev⟩
    exact ((hR₁_split c' c d₁ d₁').mp (R₁.symm h1)).1
  have hQD_symm : ∀ d d' : D,
      R₂.Adj (eR₂.symm (b₁, d)) (eR₂.symm (b₁', d')) →
      R₂.Adj (eR₂.symm (b₁, d')) (eR₂.symm (b₁', d)) := by
    intro d d' hd
    have hQC_rev : Q₂.Adj (eQ₂.symm (a₁, c₁')) (eQ₂.symm (a₁', c₁)) :=
      ((hR₁_split c₁' c₁ d₁' d₁).mp (R₁.symm hedgeR₁)).1
    have h1 : R₁.Adj (eR₁.symm (c₁', d)) (eR₁.symm (c₁, d')) :=
      (hR₁_split c₁' c₁ d d').mpr ⟨hQC_rev, hd⟩
    exact ((hR₁_split c₁ c₁' d' d).mp (R₁.symm h1)).2
  let SA : SymmGraph A :=
    SymmGraph.mkOfAdj (fun a a' ↦ Q₂.Adj (eQ₂.symm (a, c₁)) (eQ₂.symm (a', c₁'))) hQA_symm
  let SB : SymmGraph B :=
    SymmGraph.mkOfAdj (fun b b' ↦ R₂.Adj (eR₂.symm (b, d₁)) (eR₂.symm (b', d₁'))) hQB_symm
  let SC : SymmGraph C :=
    SymmGraph.mkOfAdj (fun c c' ↦ Q₂.Adj (eQ₂.symm (a₁, c)) (eQ₂.symm (a₁', c'))) hQC_symm
  let SD : SymmGraph D :=
    SymmGraph.mkOfAdj (fun d d' ↦ R₂.Adj (eR₂.symm (b₁, d)) (eR₂.symm (b₁', d'))) hQD_symm
  let isoQ₁ : SymmGraph.Iso Q₁ (SA.tensorProd SB) :=
    { toEquiv := eQ₁.toEquiv
      map_rel_iff' := fun {u u'} ↦ by
        have h := hQ₁_split (eQ₁ u).1 (eQ₁ u').1 (eQ₁ u).2 (eQ₁ u').2
        simp only [Prod.mk.eta, RelIso.symm_apply_apply] at h
        simp only [SymmGraph.tensorProd_adj, SA, SB, SymmGraph.mkOfAdj_adj]; exact h.symm }
  let isoR₁ : SymmGraph.Iso R₁ (SC.tensorProd SD) :=
    { toEquiv := eR₁.toEquiv
      map_rel_iff' := fun {w w'} ↦ by
        have h := hR₁_split (eR₁ w).1 (eR₁ w').1 (eR₁ w).2 (eR₁ w').2
        simp only [Prod.mk.eta, RelIso.symm_apply_apply] at h
        simp only [SymmGraph.tensorProd_adj, SC, SD, SymmGraph.mkOfAdj_adj]; exact h.symm }
  let isoQ₂ : SymmGraph.Iso Q₂ (SA.tensorProd SC) :=
    { toEquiv := eQ₂.toEquiv
      map_rel_iff' := fun {x x'} ↦ by
        let a := (eQ₂ x).1; let c := (eQ₂ x).2; let a' := (eQ₂ x').1; let c' := (eQ₂ x').2
        have hx : eQ₂.symm (a, c) = x := by simp [a, c]
        have hx' : eQ₂.symm (a', c') = x' := by simp [a', c']
        simp only [SymmGraph.tensorProd_adj, SA, SC, SymmGraph.mkOfAdj_adj]
        change (Q₂.Adj (eQ₂.symm (a, c₁)) (eQ₂.symm (a', c₁')) ∧
          Q₂.Adj (eQ₂.symm (a₁, c)) (eQ₂.symm (a₁', c'))) ↔ Q₂.Adj x x'
        rw [← hx, ← hx']
        have hst := hstar a a' b₁ b₁' c c' d₁ d₁'
        rw [hQ₁_split, hR₁_split] at hst
        exact ⟨fun ⟨ha, hc⟩ ↦ (hst.mp ⟨⟨ha, hRB_edge⟩, ⟨hc, hRB_edge⟩⟩).1,
          fun hq2 ↦ ⟨(hst.mpr ⟨hq2, hRB_edge⟩).1.1, (hst.mpr ⟨hq2, hRB_edge⟩).2.1⟩⟩ }
  let isoR₂ : SymmGraph.Iso R₂ (SB.tensorProd SD) :=
    { toEquiv := eR₂.toEquiv
      map_rel_iff' := fun {y y'} ↦ by
        let b := (eR₂ y).1; let d := (eR₂ y).2; let b' := (eR₂ y').1; let d' := (eR₂ y').2
        have hy : eR₂.symm (b, d) = y := by simp [b, d]
        have hy' : eR₂.symm (b', d') = y' := by simp [b', d']
        simp only [SymmGraph.tensorProd_adj, SB, SD, SymmGraph.mkOfAdj_adj]
        change (R₂.Adj (eR₂.symm (b, d₁)) (eR₂.symm (b', d₁')) ∧
          R₂.Adj (eR₂.symm (b₁, d)) (eR₂.symm (b₁', d'))) ↔ R₂.Adj y y'
        rw [← hy, ← hy']
        have hst := hstar a₁ a₁' b b' c₁ c₁' d d'
        rw [hQ₁_split, hR₁_split] at hst
        exact ⟨fun ⟨hb, hd⟩ ↦ (hst.mp ⟨⟨hQA_edge, hb⟩, ⟨hQA_edge, hd⟩⟩).2,
          fun hr2 ↦ ⟨(hst.mpr ⟨hQA_edge, hr2⟩).1.2, (hst.mpr ⟨hQA_edge, hr2⟩).2.2⟩⟩ }
  -- Factor twin multiplicities across A × B × C × D
  let m₁ : A → B → ℕ := fun a b ↦ symmTwinMult G₁ (eQ₁.symm (a, b))
  let n₁ : C → D → ℕ := fun c d ↦ symmTwinMult H₁ (eR₁.symm (c, d))
  let m₂ : A → C → ℕ := fun a c ↦ symmTwinMult G₂ (eQ₂.symm (a, c))
  let n₂ : B → D → ℕ := fun b d ↦ symmTwinMult H₂ (eR₂.symm (b, d))
  have hgrid : ∀ a b c d, m₁ a b * n₁ c d = m₂ a c * n₂ b d := fun a b c d ↦ by
    obtain ⟨u, hu⟩ := Quotient.exists_rep (eQ₁.symm (a, b))
    obtain ⟨w, hw⟩ := Quotient.exists_rep (eR₁.symm (c, d))
    have hp1 := heQP₁ u w; have hp2 := heQP₂ (ψ (u, w)).1 (ψ (u, w)).2
    have hψq : ψQuot (Quotient.mk _ (u, w)) = Quotient.mk _ ((ψ (u, w)).1, (ψ (u, w)).2) := by
      simp [ψQuot]
    have hφ_eval : φ (Quotient.mk _ u, Quotient.mk _ w) =
        (Quotient.mk _ (ψ (u, w)).1, Quotient.mk _ (ψ (u, w)).2) := by
      simp only [φ, RelIso.trans_apply]; rw [eQP₁.symm_apply_eq.mpr hp1.1.symm, hψq]; exact hp2.1
    obtain ⟨hq2_eq, hr2_eq⟩ := Prod.mk.inj (hφ_eval.symm.trans (by rw [hu, hw, hφ_swap]))
    dsimp [m₁, n₁, m₂, n₂]
    rw [← hu, ← hw, ← hp1.2, hψQuot_mult, hψq, hp2.2, hq2_eq, hr2_eq]
  obtain ⟨α, β, γ, δ, hαβ, hγδ, hαγ, hβδ⟩ := factor_positive_multiplicity_grid
    (fun a b ↦ symmTwinMult_pos G₁ _) (fun c d ↦ symmTwinMult_pos H₁ _)
    (fun a c ↦ symmTwinMult_pos G₂ _) (fun b d ↦ symmTwinMult_pos H₂ _) hgrid
  let FA := symmBlowup SA α; let FB := symmBlowup SB β
  let FC := symmBlowup SC γ; let FD := symmBlowup SD δ
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    FA, FB, FC, FD, ?_, ?_, ?_, ?_⟩
  · exact ⟨(symmIsoTwinBlowup G₁).trans ((symmBlowupIsoOfIso isoQ₁ fun q ↦ by
        simpa [isoQ₁, m₁] using hαβ (eQ₁ q).1 (eQ₁ q).2).trans
      (symmBlowup_tensorProd_iso SA SB α β))⟩
  · exact ⟨(symmIsoTwinBlowup H₁).trans ((symmBlowupIsoOfIso isoR₁ fun q ↦ by
        simpa [isoR₁, n₁] using hγδ (eR₁ q).1 (eR₁ q).2).trans
      (symmBlowup_tensorProd_iso SC SD γ δ))⟩
  · exact ⟨(symmIsoTwinBlowup G₂).trans ((symmBlowupIsoOfIso isoQ₂ fun q ↦ by
        simpa [isoQ₂, m₂] using hαγ (eQ₂ q).1 (eQ₂ q).2).trans
      (symmBlowup_tensorProd_iso SA SC α γ))⟩
  · exact ⟨(symmIsoTwinBlowup H₂).trans ((symmBlowupIsoOfIso isoR₂ fun q ↦ by
        simpa [isoR₂, n₂] using hβδ (eR₂ q).1 (eR₂ q).2).trans
      (symmBlowup_tensorProd_iso SB SD β δ))⟩

/-- A symmetric graph `G` on `V : Type u` is **prime** (`IsPrimeSymmGraph G`) if `|V| ≥ 2` and
every decomposition `G ≃ G₁ × G₂` has `G₁ ≃ unitLoop` or `G₂ ≃ unitLoop`. -/
def IsPrimeSymmGraph {V : Type u} (G : SymmGraph V) : Prop :=
  Nontrivial V ∧ ∀ ⦃V₁ V₂ : Type u⦄ (G₁ : SymmGraph V₁) (G₂ : SymmGraph V₂),
    Nonempty (SymmGraph.Iso G (G₁.tensorProd G₂)) →
      Nonempty (SymmGraph.Iso G₁ SymmGraph.unitLoop) ∨
        Nonempty (SymmGraph.Iso G₂ SymmGraph.unitLoop)

/-- Constructor for `IsPrimeSymmGraph`. -/
theorem IsPrimeSymmGraph.mk {V : Type u} {G : SymmGraph V} (hnt : Nontrivial V)
    (hfac : ∀ ⦃V₁ V₂ : Type u⦄ (G₁ : SymmGraph V₁) (G₂ : SymmGraph V₂),
      Nonempty (SymmGraph.Iso G (G₁.tensorProd G₂)) →
        Nonempty (SymmGraph.Iso G₁ SymmGraph.unitLoop) ∨
          Nonempty (SymmGraph.Iso G₂ SymmGraph.unitLoop)) :
    IsPrimeSymmGraph G :=
  ⟨hnt, hfac⟩

/-- Every prime symmetric graph has at least two vertices. -/
theorem IsPrimeSymmGraph.nontrivial {V : Type u} {G : SymmGraph V} (hG : IsPrimeSymmGraph G) :
    Nontrivial V :=
  hG.1

/-- Isomorphisms preserve `IsPrimeSymmGraph`. -/
theorem IsPrimeSymmGraph.of_iso {V W : Type u} {G : SymmGraph V} {H : SymmGraph W}
    (e : SymmGraph.Iso G H) (hG : IsPrimeSymmGraph G) : IsPrimeSymmGraph H := by
  have : Nontrivial V := hG.1
  exact ⟨e.toEquiv.symm.nontrivial, fun V₁ V₂ G₁ G₂ ⟨eH⟩ ↦ hG.2 G₁ G₂ ⟨e.trans eH⟩⟩

/-- Direct-product factorization $H \simeq \prod_{i : \mathrm{Fin}\ m} H_i$ of a symmetric graph
`H`. -/
structure SymmFactorization {V : Type u} (H : SymmGraph V) where
  /-- Number of factors. -/
  m : ℕ
  /-- Vertex carrier of each factor. -/
  Carrier : Fin m → Type u
  /-- Symmetric graph structure on each factor. -/
  factor : ∀ i : Fin m, SymmGraph (Carrier i)
  /-- Isomorphism $H \simeq \prod_{i} H_i$. -/
  iso : SymmGraph.Iso H (symmPiTensorProd factor)

/-- A factorization `F : SymmFactorization H` is a **prime factorization** if every factor
`F.factor i` is prime (`IsPrimeSymmGraph`). -/
@[expose]
def IsPrimeFactorization {V : Type u} {H : SymmGraph V} (F : SymmFactorization H) : Prop :=
  ∀ i : Fin F.m, IsPrimeSymmGraph (F.factor i)

private lemma one_lt_natCard {α : Type*} [Finite α] [Nontrivial α] : 1 < Nat.card α := by
  cases nonempty_fintype α; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private def prependPair {m : ℕ} (TX : Type u) (FX : SymmGraph TX)
    (Carrier : Fin m → Type u) (fac : ∀ j : Fin m, SymmGraph (Carrier j)) :
    Fin (m + 1) → Σ T : Type u, SymmGraph T
  | ⟨0, _⟩ => ⟨TX, FX⟩
  | ⟨k + 1, hk⟩ => ⟨Carrier ⟨k, Nat.lt_of_succ_lt_succ hk⟩, fac ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩

private def prependFactorization {TR : Type u} {R : SymmGraph TR} (TX : Type u) (FX : SymmGraph TX)
    (D : SymmFactorization R) {TS : Type u} {S : SymmGraph TS}
    (eS : SymmGraph.Iso S (FX.tensorProd R)) : SymmFactorization S :=
  let P := prependPair TX FX D.Carrier D.factor
  { m := D.m + 1
    Carrier := fun k ↦ (P k).1
    factor := fun k ↦ (P k).2
    iso := eS.trans ((SymmGraph.tensorProdCongr (RelIso.refl FX.Adj) D.iso).trans
      (RelIso.mk
        { toFun := fun p k ↦ match k with
            | ⟨0, _⟩ => p.1
            | ⟨k' + 1, hk⟩ => p.2 ⟨k', Nat.lt_of_succ_lt_succ hk⟩
          invFun := fun f ↦ (f ⟨0, Nat.succ_pos D.m⟩, fun j ↦ f j.succ)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun f ↦ funext fun | ⟨0, _⟩ => rfl | ⟨_ + 1, _⟩ => rfl }
        (fun {_ _} ↦ by
          simp only [symmPiTensorProd_adj, SymmGraph.tensorProd_adj]
          exact ⟨fun h ↦ ⟨h ⟨0, Nat.succ_pos D.m⟩, fun j ↦ h j.succ⟩,
            fun ⟨h1, h2⟩ k ↦ match k with
              | ⟨0, _⟩ => h1
              | ⟨k' + 1, hk⟩ => h2 ⟨k', Nat.lt_of_succ_lt_succ hk⟩⟩))) }

private lemma restIsoUnitLoop_of_eq_one {V : Type u} {G : SymmGraph V}
    (A : SymmFactorization G) (h1 : A.m = 1) (i₀ : Fin A.m) (hi₀ : i₀.val = 0) :
    Nonempty (SymmGraph.Iso
      (symmPiTensorProd fun j : {j : Fin A.m // j ≠ i₀} ↦ A.factor j.val)
      SymmGraph.unitLoop) :=
  ⟨RelIso.mk
    { toFun := fun _ ↦ (), invFun := fun _ ⟨j, hj⟩ ↦ absurd (Fin.ext (by omega)) hj
      left_inv := fun _ ↦ funext fun ⟨j, hj⟩ ↦ absurd (Fin.ext (by omega)) hj
      right_inv := fun _ ↦ rfl }
    (fun {_ _} ↦ by
      simp only [SymmGraph.unitLoop_adj, symmPiTensorProd_adj]
      exact ⟨fun _ ⟨j, hj⟩ ↦ absurd (Fin.ext (by omega)) hj, fun _ ↦ trivial⟩)⟩

/-- **Existence of prime factorizations**: every finite connected non-bipartite symmetric graph `H`
on at least two vertices admits a prime factorization `F : SymmFactorization H` with finite factor
carriers. -/
theorem exists_isPrimeFactorization {V : Type u} [Finite V] [Nontrivial V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hnb : ¬ IsSymmBipartite H) :
    ∃ F : SymmFactorization H, (∀ i, Finite (F.Carrier i)) ∧ IsPrimeFactorization F := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Finite W] [Nontrivial W] (G : SymmGraph W),
      Nat.card W = n → IsSymmConnected G → ¬ IsSymmBipartite G →
      ∃ F : SymmFactorization G, (∀ i, Finite (F.Carrier i)) ∧ IsPrimeFactorization F from
    h (Nat.card V) H rfl hconn hnb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ G hcard hg_conn hg_nb
    by_cases hprime : IsPrimeSymmGraph G
    · refine ⟨⟨1, fun _ ↦ W, fun _ ↦ G, RelIso.mk
        { toFun := fun w _ ↦ w, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim 0 i) }
        (fun {_ _} ↦ by simp only [symmPiTensorProd_adj]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩)⟩,
        fun _ ↦ inferInstance, fun _ ↦ hprime⟩
    · unfold IsPrimeSymmGraph at hprime
      simp only [‹Nontrivial W›, true_and, not_forall, not_or] at hprime
      obtain ⟨V₁, V₂, G₁, G₂, ⟨eprod⟩, hnu₁, hnu₂⟩ := hprime
      obtain ⟨⟨hc₁, hnb₁⟩, ⟨hc₂, hnb₂⟩⟩ :=
        (symmTensorProd_connected_not_bipartite_iff (G₁ := G₁) (G₂ := G₂)).mp
          ⟨hg_conn.of_iso eprod, fun hb ↦ hg_nb (hb.pullback (SymmHom.ofIso eprod))⟩
      have : Nonempty V₁ := hc₁.nonempty
      have : Nonempty V₂ := hc₂.nonempty
      have : Finite (V₁ × V₂) := Finite.of_equiv W eprod.toEquiv
      have : Finite V₁ :=
        Finite.of_surjective Prod.fst fun v₁ ↦ ⟨(v₁, Classical.arbitrary V₂), rfl⟩
      have : Finite V₂ :=
        Finite.of_surjective Prod.snd fun v₂ ↦ ⟨(Classical.arbitrary V₁, v₂), rfl⟩
      have : Nontrivial V₁ := by
        by_contra hns₁; rw [not_nontrivial_iff_subsingleton] at hns₁
        exact hnu₁ (subsingleton_connected_not_bipartite_iso_unitLoop hc₁ hnb₁)
      have : Nontrivial V₂ := by
        by_contra hns₂; rw [not_nontrivial_iff_subsingleton] at hns₂
        exact hnu₂ (subsingleton_connected_not_bipartite_iso_unitLoop hc₂ hnb₂)
      have hcard_prod : Nat.card V₁ * Nat.card V₂ = n := by
        rw [← Nat.card_prod, ← hcard]; exact (Nat.card_congr eprod.toEquiv).symm
      have hgt₂ : 1 < Nat.card V₂ := one_lt_natCard
      obtain ⟨F₁, hfin₁, hp₁⟩ := ih (Nat.card V₁)
        (by have := Nat.mul_lt_mul_of_pos_left hgt₂ (Nat.card_pos (α := V₁)); omega)
        (W := V₁) G₁ rfl hc₁ hnb₁
      have hm₁_pos : 0 < F₁.m := by
        by_contra h0; have hm0 : F₁.m = 0 := Nat.eq_zero_of_not_pos h0
        have : Subsingleton (∀ i : Fin F₁.m, F₁.Carrier i) :=
          ⟨fun f g ↦ funext fun i ↦ Fin.elim0 (hm0 ▸ i)⟩
        exact not_subsingleton V₁ F₁.iso.toEquiv.subsingleton
      let i₀ : Fin F₁.m := ⟨0, hm₁_pos⟩
      let R₁' := symmPiTensorProd fun j : {j : Fin F₁.m // j ≠ i₀} ↦ F₁.factor j.val
      let eSplit : SymmGraph.Iso G ((F₁.factor i₀).tensorProd (R₁'.tensorProd G₂)) :=
        eprod.trans ((SymmGraph.tensorProdCongr
            (F₁.iso.trans (symmPiSplitIso F₁.factor i₀)) (RelIso.refl G₂.Adj)).trans
          (SymmGraph.tensorProdAssoc _ _ _))
      have hsplit_cnb := (symmTensorProd_connected_not_bipartite_iff
        (G₁ := F₁.factor i₀) (G₂ := R₁'.tensorProd G₂)).mp
        ⟨hg_conn.of_iso eSplit, fun hb ↦ hg_nb (hb.pullback (SymmHom.ofIso eSplit))⟩
      have : Finite (F₁.Carrier i₀) := hfin₁ i₀
      have : ∀ j : {j : Fin F₁.m // j ≠ i₀}, Finite (F₁.Carrier j.val) := fun j ↦ hfin₁ j.val
      have : Finite ((∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) × V₂) := inferInstance
      have : Nontrivial (F₁.Carrier i₀) := (hp₁ i₀).1
      have : Nonempty (∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) :=
        ⟨fun j ↦ (F₁.iso (Classical.arbitrary V₁)) j.val⟩
      have : Nontrivial ((∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) × V₂) := inferInstance
      have hgt_i₀ : 1 < Nat.card (F₁.Carrier i₀) := one_lt_natCard
      have hlt_rest : Nat.card ((∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) × V₂) < n := by
        have hcp : Nat.card (F₁.Carrier i₀) *
            Nat.card ((∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) × V₂) = n := by
          rw [← Nat.card_prod, ← hcard]; exact (Nat.card_congr eSplit.toEquiv).symm
        have hpos : 0 < Nat.card ((∀ j : {j : Fin F₁.m // j ≠ i₀}, F₁.Carrier j.val) × V₂) :=
          Nat.card_pos
        have := Nat.mul_lt_mul_of_pos_right hgt_i₀ hpos; omega
      obtain ⟨F_rest, hfin_r, hp_r⟩ := ih _ hlt_rest (R₁'.tensorProd G₂) rfl
        hsplit_cnb.2.1 hsplit_cnb.2.2
      refine ⟨prependFactorization (F₁.Carrier i₀) (F₁.factor i₀) F_rest eSplit, ?_, ?_⟩
      · rintro ⟨k, hk⟩; cases k with
        | zero => exact hfin₁ i₀
        | succ k' => exact hfin_r ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      · rintro ⟨k, hk⟩; cases k with
        | zero => exact hp₁ i₀
        | succ k' => exact hp_r ⟨k', Nat.lt_of_succ_lt_succ hk⟩

private def succFinEquiv {m : ℕ} (i₀ : Fin m) (hi₀ : i₀.val = 0) (hm : 2 ≤ m) :
    Fin (m - 1) ≃ {j : Fin m // j ≠ i₀} where
  toFun k := ⟨⟨k.val + 1, by omega⟩, fun h ↦ by have h1 := congrArg Fin.val h; dsimp at h1; omega⟩
  invFun j := ⟨j.val.val - 1, by
    have : j.val.val ≠ 0 := fun h0 ↦ j.property (Fin.ext (h0.trans hi₀.symm)); omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv j := by
    have : j.val.val ≠ 0 := fun h0 ↦ j.property (Fin.ext (h0.trans hi₀.symm))
    exact Subtype.ext (Fin.ext (by dsimp; omega))

private def splitFinZero {m : ℕ} (i₀ : Fin m) (hi₀ : i₀.val = 0) (hm : 2 ≤ m) :
    Fin m ≃ Unit ⊕ Fin (m - 1) where
  toFun j := if hj : j = i₀ then .inl () else .inr ((succFinEquiv i₀ hi₀ hm).symm ⟨j, hj⟩)
  invFun := Sum.elim (fun _ ↦ i₀) (fun k ↦ (succFinEquiv i₀ hi₀ hm k).val)
  left_inv j := by by_cases hj : j = i₀ <;> simp [hj]
  right_inv s := by rcases s with ⟨⟩ | k <;> simp [(succFinEquiv i₀ hi₀ hm _).property]

private lemma splitFinZero_i₀ {m : ℕ} (i₀ : Fin m) (hi₀ : i₀.val = 0) (hm : 2 ≤ m) :
    splitFinZero i₀ hi₀ hm i₀ = .inl () := by simp [splitFinZero]

private lemma splitFinZero_ne {m : ℕ} (i₀ : Fin m) (hi₀ : i₀.val = 0) (hm : 2 ≤ m)
    {j : Fin m} (hj : j ≠ i₀) :
    splitFinZero i₀ hi₀ hm j = .inr ((succFinEquiv i₀ hi₀ hm).symm ⟨j, hj⟩) := by
  simp [splitFinZero, hj]

private def tailFactorization {W : Type u} {G : SymmGraph W} (A : SymmFactorization G)
    (i₀ : Fin A.m) (hi₀ : i₀.val = 0) (hm : 2 ≤ A.m) :
    SymmFactorization (symmPiTensorProd fun j : {j : Fin A.m // j ≠ i₀} ↦ A.factor j.val) :=
  let eFin := succFinEquiv i₀ hi₀ hm
  { m := A.m - 1
    Carrier := fun k ↦ A.Carrier (eFin k).val
    factor := fun k ↦ A.factor (eFin k).val
    iso := RelIso.mk
      (Equiv.piCongrLeft' (fun j : {j : Fin A.m // j ≠ i₀} ↦ A.Carrier j.val) eFin.symm)
      (fun {_ _} ↦ by
        simp only [symmPiTensorProd_adj, Equiv.piCongrLeft'_apply]
        exact ⟨fun h j ↦ by obtain ⟨k, rfl⟩ := eFin.surjective j; simpa using h k,
          fun h k ↦ by simpa using h (eFin k)⟩) }

private def oneFactorizationOfIso {TR TX : Type u} {R : SymmGraph TR} {FX : SymmGraph TX}
    (e : SymmGraph.Iso R FX) : SymmFactorization R where
  m := 1
  Carrier _ := TX
  factor _ := FX
  iso := e.trans (RelIso.mk
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun k ↦ congrArg f (Subsingleton.elim 0 k) }
    (fun {_ _} ↦ by simp only [symmPiTensorProd_adj]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩))

/-- **Dörfler / Hammack–Imrich–Klavžar Unique Prime Factorization**: for any finite connected
non-bipartite symmetric graph `H` on at least two vertices, any two prime factorizations
`F₁, F₂ : SymmFactorization H` have the same number of factors up to a bijection
`σ : Fin F₁.m ≃ Fin F₂.m` with factorwise isomorphisms `F₁.factor i ≃ F₂.factor (σ i)`. -/
theorem isPrimeFactorization_unique {V : Type u} [Finite V] [Nontrivial V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hnb : ¬ IsSymmBipartite H)
    (F₁ F₂ : SymmFactorization H)
    (hP₁ : IsPrimeFactorization F₁) (hP₂ : IsPrimeFactorization F₂) :
    ∃ σ : Fin F₁.m ≃ Fin F₂.m,
      ∀ i : Fin F₁.m, Nonempty (SymmGraph.Iso (F₁.factor i) (F₂.factor (σ i))) := by
  suffices hind : ∀ N : ℕ, ∀ {W : Type u} [Finite W] [Nontrivial W] (G : SymmGraph W),
      Nat.card W = N → IsSymmConnected G → ¬ IsSymmBipartite G →
      ∀ (A₁ A₂ : SymmFactorization G), IsPrimeFactorization A₁ → IsPrimeFactorization A₂ →
      ∃ σ : Fin A₁.m ≃ Fin A₂.m,
        ∀ i : Fin A₁.m, Nonempty (SymmGraph.Iso (A₁.factor i) (A₂.factor (σ i))) from
    hind (Nat.card V) H rfl hconn hnb F₁ F₂ hP₁ hP₂
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W _ _ G hcard hg_conn hg_nb A₁ A₂ hA₁ hA₂
    have hm_pos : ∀ (A : SymmFactorization G), IsPrimeFactorization A → 0 < A.m := by
      intro A _; by_contra h0; have hm0 : A.m = 0 := Nat.eq_zero_of_not_pos h0
      have : Subsingleton (∀ i : Fin A.m, A.Carrier i) :=
        ⟨fun f g ↦ funext fun i ↦ Fin.elim0 (hm0 ▸ i)⟩
      exact not_subsingleton W A.iso.toEquiv.subsingleton
    have hfac_fin : ∀ (A : SymmFactorization G), IsPrimeFactorization A →
        ∀ i : Fin A.m, Finite (A.Carrier i) := by
      intro A hA i; classical
      have hall_ne : ∀ j, Nonempty (A.Carrier j) := fun j ↦ (hA j).1.to_nonempty
      have : Finite (∀ j, A.Carrier j) := Finite.of_equiv W A.iso.toEquiv
      exact Finite.of_surjective (fun f : (∀ j, A.Carrier j) ↦ f i) fun x ↦
        ⟨fun j ↦ if h : j = i then h ▸ x else Classical.choice (hall_ne j), by simp⟩
    have hm₁_pos := hm_pos A₁ hA₁
    have hm₂_pos := hm_pos A₂ hA₂
    let i₁ : Fin A₁.m := ⟨0, hm₁_pos⟩
    let i₂ : Fin A₂.m := ⟨0, hm₂_pos⟩
    let R₁ := symmPiTensorProd fun j : {j : Fin A₁.m // j ≠ i₁} ↦ A₁.factor j.val
    let R₂ := symmPiTensorProd fun j : {j : Fin A₂.m // j ≠ i₂} ↦ A₂.factor j.val
    let iso₁ : SymmGraph.Iso G ((A₁.factor i₁).tensorProd R₁) :=
      A₁.iso.trans (symmPiSplitIso A₁.factor i₁)
    let iso₂ : SymmGraph.Iso G ((A₂.factor i₂).tensorProd R₂) :=
      A₂.iso.trans (symmPiSplitIso A₂.factor i₂)
    by_cases h1 : A₁.m = 1
    · obtain ⟨eR₁U⟩ := restIsoUnitLoop_of_eq_one A₁ h1 i₁ rfl
      let eG₁ : SymmGraph.Iso G (A₁.factor i₁) :=
        iso₁.trans ((SymmGraph.tensorProdCongr (RelIso.refl (A₁.factor i₁).Adj) eR₁U).trans
          (SymmGraph.tensorProdUnitLoopIso _))
      have hGprime : IsPrimeSymmGraph G := (hA₁ i₁).of_iso eG₁.symm
      have hm₂_eq1 : A₂.m = 1 := by
        by_contra hne2
        let j₂ : Fin A₂.m := ⟨1, by omega⟩
        have hj₂_ne : j₂ ≠ i₂ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₂, i₂])
        have : Nontrivial (∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val) := by
          classical
          obtain ⟨x, y, hxy⟩ := (hA₂ j₂).1
          have hall_ne : ∀ j, Nonempty (A₂.Carrier j) := fun j ↦ (hA₂ j).1.to_nonempty
          refine ⟨fun j ↦ if h : j.val = j₂ then h ▸ x else Classical.choice (hall_ne j.val),
            fun j ↦ if h : j.val = j₂ then h ▸ y else Classical.choice (hall_ne j.val),
            fun heq ↦ hxy (by simpa using congrFun heq ⟨j₂, hj₂_ne⟩)⟩
        cases hGprime.2 (A₂.factor i₂) R₂ ⟨iso₂⟩ with
        | inl h =>
            obtain ⟨eu⟩ := h; have := (hA₂ i₂).1
            exact not_subsingleton (A₂.Carrier i₂) eu.toEquiv.subsingleton
        | inr h => obtain ⟨eu⟩ := h; exact not_subsingleton _ eu.toEquiv.subsingleton
      obtain ⟨eR₂U⟩ := restIsoUnitLoop_of_eq_one A₂ hm₂_eq1 i₂ rfl
      let eG₂ : SymmGraph.Iso G (A₂.factor i₂) :=
        iso₂.trans ((SymmGraph.tensorProdCongr (RelIso.refl (A₂.factor i₂).Adj) eR₂U).trans
          (SymmGraph.tensorProdUnitLoopIso _))
      refine ⟨(finCongr h1).trans (finCongr hm₂_eq1).symm, fun i ↦ ?_⟩
      have hi : i = i₁ := Fin.ext (by omega)
      have hσi : ((finCongr h1).trans (finCongr hm₂_eq1).symm) i = i₂ := Fin.ext (by omega)
      subst hi; rw [hσi]
      exact ⟨eG₁.symm.trans eG₂⟩
    · by_cases h2 : A₂.m = 1
      · obtain ⟨eR₂U⟩ := restIsoUnitLoop_of_eq_one A₂ h2 i₂ rfl
        let eG₂ : SymmGraph.Iso G (A₂.factor i₂) :=
          iso₂.trans ((SymmGraph.tensorProdCongr (RelIso.refl (A₂.factor i₂).Adj) eR₂U).trans
            (SymmGraph.tensorProdUnitLoopIso _))
        have hGprime : IsPrimeSymmGraph G := (hA₂ i₂).of_iso eG₂.symm
        let j₁ : Fin A₁.m := ⟨1, by omega⟩
        have hj₁_ne : j₁ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₁, i₁])
        have : Nontrivial (∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val) := by
          classical
          obtain ⟨x, y, hxy⟩ := (hA₁ j₁).1
          have hall_ne : ∀ j, Nonempty (A₁.Carrier j) := fun j ↦ (hA₁ j).1.to_nonempty
          refine ⟨fun j ↦ if h : j.val = j₁ then h ▸ x else Classical.choice (hall_ne j.val),
            fun j ↦ if h : j.val = j₁ then h ▸ y else Classical.choice (hall_ne j.val),
            fun heq ↦ hxy (by simpa using congrFun heq ⟨j₁, hj₁_ne⟩)⟩
        cases hGprime.2 (A₁.factor i₁) R₁ ⟨iso₁⟩ with
        | inl h =>
            obtain ⟨eu⟩ := h; have := (hA₁ i₁).1
            exact absurd eu.toEquiv.subsingleton (not_subsingleton _)
        | inr h => obtain ⟨eu⟩ := h; exact absurd eu.toEquiv.subsingleton (not_subsingleton _)
      · have hm₁_ge2 : 2 ≤ A₁.m := by omega
        have hm₂_ge2 : 2 ≤ A₂.m := by omega
        have : ∀ i, Finite (A₁.Carrier i) := hfac_fin A₁ hA₁
        have : ∀ i, Finite (A₂.Carrier i) := hfac_fin A₂ hA₂
        have : Finite (∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val) := Pi.finite
        have : Finite (∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val) := Pi.finite
        have hprod₁ := (symmTensorProd_connected_not_bipartite_iff
          (G₁ := A₁.factor i₁) (G₂ := R₁)).mp
          ⟨hg_conn.of_iso iso₁, fun hb ↦ hg_nb (hb.pullback (SymmHom.ofIso iso₁))⟩
        have hprod₂ := (symmTensorProd_connected_not_bipartite_iff
          (G₁ := A₂.factor i₂) (G₂ := R₂)).mp
          ⟨hg_conn.of_iso iso₂, fun hb ↦ hg_nb (hb.pullback (SymmHom.ofIso iso₂))⟩
        obtain ⟨TA, TB, TC, TD, _, _, _, _, FA, FB, FC, FD, ⟨eP₁⟩, ⟨eR₁⟩, ⟨eP₂⟩, ⟨eR₂⟩⟩ :=
          symmTensorProd_common_refinement hprod₁.1.1 hprod₁.1.2 hprod₁.2.1 hprod₁.2.2
            (iso₁.symm.trans iso₂)
        let eFin₁ := succFinEquiv i₁ rfl hm₁_ge2
        let eFin₂ := succFinEquiv i₂ rfl hm₂_ge2
        let splitFin₁ := splitFinZero i₁ rfl hm₁_ge2
        let splitFin₂ := splitFinZero i₂ rfl hm₂_ge2
        let tail₁ : SymmFactorization R₁ := tailFactorization A₁ i₁ rfl hm₁_ge2
        let tail₂ : SymmFactorization R₂ := tailFactorization A₂ i₂ rfl hm₂_ge2
        have htail₁P : IsPrimeFactorization tail₁ := fun k ↦ hA₁ (eFin₁ k).val
        have htail₂P : IsPrimeFactorization tail₂ := fun k ↦ hA₂ (eFin₂ k).val
        let t0₁ : Fin tail₁.m := ⟨0, by dsimp [tail₁, tailFactorization]; omega⟩
        let t0₂ : Fin tail₂.m := ⟨0, by dsimp [tail₂, tailFactorization]; omega⟩
        have : Nontrivial (∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val) := by
          obtain ⟨x, y, hxy⟩ := (hA₁ (eFin₁ t0₁).val).1
          have hall_ne : ∀ j, Nonempty (A₁.Carrier j) := fun j ↦ (hA₁ j).1.to_nonempty
          classical
          refine ⟨fun j ↦ if h : j = eFin₁ t0₁ then h ▸ x else Classical.choice (hall_ne j.val),
            fun j ↦ if h : j = eFin₁ t0₁ then h ▸ y else Classical.choice (hall_ne j.val),
            fun heq ↦ hxy (by simpa using congrFun heq (eFin₁ t0₁))⟩
        have : Nontrivial (∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val) := by
          obtain ⟨x, y, hxy⟩ := (hA₂ (eFin₂ t0₂).val).1
          have hall_ne : ∀ j, Nonempty (A₂.Carrier j) := fun j ↦ (hA₂ j).1.to_nonempty
          classical
          refine ⟨fun j ↦ if h : j = eFin₂ t0₂ then h ▸ x else Classical.choice (hall_ne j.val),
            fun j ↦ if h : j = eFin₂ t0₂ then h ▸ y else Classical.choice (hall_ne j.val),
            fun heq ↦ hxy (by simpa using congrFun heq (eFin₂ t0₂))⟩
        have hcardR₁_lt : Nat.card (∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val) < N := by
          have hcprod : Nat.card (A₁.Carrier i₁) *
              Nat.card (∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val) = N := by
            rw [← Nat.card_prod, ← hcard]; exact (Nat.card_congr iso₁.toEquiv).symm
          have := (hA₁ i₁).1
          have := Nat.mul_lt_mul_of_pos_right (one_lt_natCard (α := A₁.Carrier i₁))
            (Nat.card_pos (α := ∀ j : {j : Fin A₁.m // j ≠ i₁}, A₁.Carrier j.val))
          omega
        have hcardR₂_lt : Nat.card (∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val) < N := by
          have hcprod : Nat.card (A₂.Carrier i₂) *
              Nat.card (∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val) = N := by
            rw [← Nat.card_prod, ← hcard]; exact (Nat.card_congr iso₂.toEquiv).symm
          have := (hA₂ i₂).1
          have := Nat.mul_lt_mul_of_pos_right (one_lt_natCard (α := A₂.Carrier i₂))
            (Nat.card_pos (α := ∀ j : {j : Fin A₂.m // j ≠ i₂}, A₂.Carrier j.val))
          omega
        cases (hA₁ i₁).2 FA FB ⟨eP₁⟩ with
        | inl hFA =>
          obtain ⟨euFA⟩ := hFA
          let isoP₁_FB : SymmGraph.Iso (A₁.factor i₁) FB :=
            eP₁.trans ((SymmGraph.tensorProdCongr euFA (RelIso.refl FB.Adj)).trans
              (SymmGraph.unitLoopTensorProdIso FB))
          let isoP₂_FC : SymmGraph.Iso (A₂.factor i₂) FC :=
            eP₂.trans ((SymmGraph.tensorProdCongr euFA (RelIso.refl FC.Adj)).trans
              (SymmGraph.unitLoopTensorProdIso FC))
          have hFB_prime : IsPrimeSymmGraph FB := (hA₁ i₁).of_iso isoP₁_FB
          have hFC_prime : IsPrimeSymmGraph FC := (hA₂ i₂).of_iso isoP₂_FC
          have hR₁_split := (symmTensorProd_connected_not_bipartite_iff (G₁ := FC) (G₂ := FD)).mp
            ⟨hprod₁.2.1.of_iso eR₁, fun hb ↦ hprod₁.2.2 (hb.pullback (SymmHom.ofIso eR₁))⟩
          by_cases hntFD : Nontrivial TD
          · obtain ⟨FD_fac, _, hFD_prime⟩ :=
              exists_isPrimeFactorization hR₁_split.2.1 hR₁_split.2.2
            let alt₁ : SymmFactorization R₁ := prependFactorization TC FC FD_fac eR₁
            let alt₂ : SymmFactorization R₂ := prependFactorization TB FB FD_fac eR₂
            obtain ⟨σ₁, hσ₁⟩ := ih _ hcardR₁_lt R₁ rfl hprod₁.2.1 hprod₁.2.2 tail₁ alt₁ htail₁P
              (fun ⟨k, hk⟩ ↦ match k with
                | 0 => hFC_prime
                | k' + 1 => hFD_prime ⟨k', Nat.lt_of_succ_lt_succ hk⟩)
            obtain ⟨σ₂, hσ₂⟩ := ih _ hcardR₂_lt R₂ rfl hprod₂.2.1 hprod₂.2.2 alt₂ tail₂
              (fun ⟨k, hk⟩ ↦ match k with
                | 0 => hFB_prime
                | k' + 1 => hFD_prime ⟨k', Nat.lt_of_succ_lt_succ hk⟩) htail₂P
            let zAlt : Fin (FD_fac.m + 1) := ⟨0, Nat.succ_pos FD_fac.m⟩
            let swapUnitAlt : Unit ⊕ Fin (FD_fac.m + 1) ≃ Unit ⊕ Fin (FD_fac.m + 1) :=
              { toFun := fun
                  | .inl () => .inr zAlt
                  | .inr ⟨0, _⟩ => .inl ()
                  | .inr ⟨k' + 1, hk⟩ => .inr ⟨k' + 1, hk⟩
                invFun := fun
                  | .inl () => .inr zAlt
                  | .inr ⟨0, _⟩ => .inl ()
                  | .inr ⟨k' + 1, hk⟩ => .inr ⟨k' + 1, hk⟩
                left_inv := fun
                  | .inl () => rfl | .inr ⟨0, _⟩ => rfl | .inr ⟨_ + 1, _⟩ => rfl
                right_inv := fun
                  | .inl () => rfl | .inr ⟨0, _⟩ => rfl | .inr ⟨_ + 1, _⟩ => rfl }
            let σ : Fin A₁.m ≃ Fin A₂.m :=
              splitFin₁.trans (((Equiv.refl Unit).sumCongr σ₁).trans
                (swapUnitAlt.trans (((Equiv.refl Unit).sumCongr σ₂).trans splitFin₂.symm)))
            refine ⟨σ, fun j ↦ ?_⟩
            by_cases hj : j = i₁
            · subst hj
              have hval : σ i₁ = (eFin₂ (σ₂ zAlt)).val := by
                change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ₂)
                  (swapUnitAlt (((Equiv.refl Unit).sumCongr σ₁) (splitFin₁ i₁)))) = _
                rw [splitFinZero_i₀]; rfl
              rw [hval]
              obtain ⟨e₂⟩ := hσ₂ zAlt
              exact ⟨isoP₁_FB.trans e₂⟩
            · let k₁ := eFin₁.symm ⟨j, hj⟩
              have hk₁ : (eFin₁ k₁).val = j := congrArg Subtype.val (eFin₁.apply_symm_apply ⟨j, hj⟩)
              obtain ⟨e₁⟩ := hσ₁ k₁
              rcases hσ₁_eq : (σ₁ k₁ : Fin (FD_fac.m + 1)) with ⟨z_val, hz_lt⟩
              cases z_val with
              | zero =>
                have hval : σ j = i₂ := by
                  change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ₂)
                    (swapUnitAlt (((Equiv.refl Unit).sumCongr σ₁) (splitFin₁ j)))) = _
                  rw [splitFinZero_ne _ _ _ hj]
                  change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ₂)
                    (swapUnitAlt (.inr (σ₁ k₁)))) = _
                  rw [hσ₁_eq]; rfl
                rw [hval, ← hk₁]
                rw [hσ₁_eq] at e₁
                exact ⟨e₁.trans isoP₂_FC.symm⟩
              | succ z' =>
                let z_fd : Fin FD_fac.m := ⟨z', Nat.lt_of_succ_lt_succ hz_lt⟩
                have hval : σ j = (eFin₂ (σ₂ z_fd.succ)).val := by
                  change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ₂)
                    (swapUnitAlt (((Equiv.refl Unit).sumCongr σ₁) (splitFin₁ j)))) = _
                  rw [splitFinZero_ne _ _ _ hj]
                  change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ₂)
                    (swapUnitAlt (.inr (σ₁ k₁)))) = _
                  rw [hσ₁_eq]; rfl
                rw [hval, ← hk₁]
                rw [hσ₁_eq] at e₁
                obtain ⟨e₂⟩ := hσ₂ z_fd.succ
                exact ⟨e₁.trans e₂⟩
          · rw [not_nontrivial_iff_subsingleton] at hntFD
            obtain ⟨euFD⟩ := subsingleton_connected_not_bipartite_iso_unitLoop
              hR₁_split.2.1 hR₁_split.2.2
            let eR₁_FC : SymmGraph.Iso R₁ FC :=
              eR₁.trans ((SymmGraph.tensorProdCongr (RelIso.refl FC.Adj) euFD).trans
                (SymmGraph.tensorProdUnitLoopIso FC))
            let eR₂_FB : SymmGraph.Iso R₂ FB :=
              eR₂.trans ((SymmGraph.tensorProdCongr (RelIso.refl FB.Adj) euFD).trans
                (SymmGraph.tensorProdUnitLoopIso FB))
            let one₁ : SymmFactorization R₁ := oneFactorizationOfIso eR₁_FC
            let one₂ : SymmFactorization R₂ := oneFactorizationOfIso eR₂_FB
            obtain ⟨σ₁, hσ₁⟩ := ih _ hcardR₁_lt R₁ rfl hprod₁.2.1 hprod₁.2.2 tail₁ one₁
              htail₁P (fun _ ↦ hFC_prime)
            obtain ⟨σ₂, hσ₂⟩ := ih _ hcardR₂_lt R₂ rfl hprod₂.2.1 hprod₂.2.2 one₂ tail₂
              (fun _ ↦ hFB_prime) htail₂P
            have hm₁_2 : A₁.m = 2 := by
              have := Fintype.card_congr σ₁
              simp [tail₁, tailFactorization, one₁, oneFactorizationOfIso] at this; omega
            have hm₂_2 : A₂.m = 2 := by
              have := Fintype.card_congr σ₂
              simp [tail₂, tailFactorization, one₂, oneFactorizationOfIso] at this; omega
            let swap₂ : Fin A₁.m ≃ Fin A₂.m :=
              (finCongr hm₁_2).trans ((Equiv.swap (0 : Fin 2) 1).trans (finCongr hm₂_2).symm)
            let zOne₂ : Fin one₂.m := ⟨0, by simp [one₂, oneFactorizationOfIso]⟩
            refine ⟨swap₂, fun j ↦ ?_⟩
            rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
            · have hj_eq : j = i₁ := Fin.ext hj0
              have hjc : Fin.cast hm₁_2 j = 0 := Fin.ext hj0
              have hsw_eq : swap₂ j = (eFin₂ (σ₂ zOne₂)).val := by
                have hσ₂0 : (σ₂ zOne₂).val = 0 := by
                  have := (σ₂ zOne₂).isLt; dsimp [tail₂, tailFactorization] at this; omega
                ext; simp [swap₂, finCongr, hjc, eFin₂, succFinEquiv, hσ₂0]
              rw [hsw_eq, hj_eq]; obtain ⟨e₂⟩ := hσ₂ zOne₂; exact ⟨isoP₁_FB.trans e₂⟩
            · have hk0 : (eFin₁ t0₁).val = j := Fin.ext (by simp [eFin₁, succFinEquiv, t0₁, hj1])
              have hjc : Fin.cast hm₁_2 j = 1 := Fin.ext hj1
              have hsw_eq : swap₂ j = i₂ := by ext; simp [swap₂, finCongr, hjc, i₂]
              rw [hsw_eq, ← hk0]; obtain ⟨e₁⟩ := hσ₁ t0₁; exact ⟨e₁.trans isoP₂_FC.symm⟩
        | inr hFB =>
          obtain ⟨euFB⟩ := hFB
          let isoP₁_FA : SymmGraph.Iso (A₁.factor i₁) FA :=
            eP₁.trans ((SymmGraph.tensorProdCongr (RelIso.refl FA.Adj) euFB).trans
              (SymmGraph.tensorProdUnitLoopIso FA))
          have : Nontrivial TA := by
            have := (hA₁ i₁).1; exact isoP₁_FA.toEquiv.symm.nontrivial
          have huFC : Nonempty (SymmGraph.Iso FC SymmGraph.unitLoop) := by
            cases (hA₂ i₂).2 FA FC ⟨eP₂⟩ with
            | inl hFA =>
                obtain ⟨euFA⟩ := hFA; exact absurd euFA.toEquiv.subsingleton (not_subsingleton TA)
            | inr hFC => exact hFC
          obtain ⟨euFC⟩ := huFC
          let isoP₂_FA : SymmGraph.Iso (A₂.factor i₂) FA :=
            eP₂.trans ((SymmGraph.tensorProdCongr (RelIso.refl FA.Adj) euFC).trans
              (SymmGraph.tensorProdUnitLoopIso FA))
          let eR₁_FD : SymmGraph.Iso R₁ FD :=
            eR₁.trans ((SymmGraph.tensorProdCongr euFC (RelIso.refl FD.Adj)).trans
              (SymmGraph.unitLoopTensorProdIso FD))
          let eR₂_FD : SymmGraph.Iso R₂ FD :=
            eR₂.trans ((SymmGraph.tensorProdCongr euFB (RelIso.refl FD.Adj)).trans
              (SymmGraph.unitLoopTensorProdIso FD))
          let tail₂_on_R₁ : SymmFactorization R₁ :=
            ⟨tail₂.m, tail₂.Carrier, tail₂.factor, (eR₁_FD.trans eR₂_FD.symm).trans tail₂.iso⟩
          obtain ⟨σ_tail, hσ_tail⟩ := ih _ hcardR₁_lt R₁ rfl hprod₁.2.1 hprod₁.2.2
            tail₁ tail₂_on_R₁ htail₁P htail₂P
          let σ : Fin A₁.m ≃ Fin A₂.m :=
            splitFin₁.trans (((Equiv.refl Unit).sumCongr σ_tail).trans splitFin₂.symm)
          refine ⟨σ, fun j ↦ ?_⟩
          by_cases hj : j = i₁
          · subst hj
            have hval : σ i₁ = i₂ := by
              change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ_tail) (splitFin₁ i₁)) = i₂
              rw [splitFinZero_i₀]; rfl
            exact hval ▸ ⟨isoP₁_FA.trans isoP₂_FA.symm⟩
          · let k₁ := eFin₁.symm ⟨j, hj⟩
            have hk₁ : (eFin₁ k₁).val = j := congrArg Subtype.val (eFin₁.apply_symm_apply ⟨j, hj⟩)
            have hval : σ j = (eFin₂ (σ_tail k₁)).val := by
              change splitFin₂.symm (((Equiv.refl Unit).sumCongr σ_tail) (splitFin₁ j)) = _
              rw [splitFinZero_ne _ _ _ hj]; rfl
            rw [hval, ← hk₁]; exact hσ_tail k₁

end PrimeFactorization

end PaperLib.SimpleGraph
