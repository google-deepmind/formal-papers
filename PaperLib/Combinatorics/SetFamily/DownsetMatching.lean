/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.CriticalCover
public import PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-!
# Downset Disjoint Matchings and Chvátal Size-Two Elimination

This module establishes reusable extremal set-family results on downsets (lower sets) over an
arbitrary finite ground set `D : Finset α` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), via the Harris–Kleitman correlation inequality and Hall's
Marriage Theorem, together with Chvátal's unconditional star bound whenever a member of size at most
`2` is present and the corresponding counterexample-elimination reductions.

Specifically:
1. For downsets `𝒜, ℬ ⊆ D.powerset` satisfying `#ℬ ≤ #𝒜`, every subfamily `𝒮 ⊆ ℬ` satisfies Hall's
   disjoint-neighborhood condition `#𝒮 ≤ #{A ∈ 𝒜 | ∃ B ∈ 𝒮, Disjoint A B}`, proved directly from
   `IsLowerSet.le_card_inter_finset'` and complementation on `D.powerset`.
2. By Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`), every
   `𝒮 ⊆ ℬ` admits a disjointness-preserving injection into `𝒜`, formulated both as a subtype
   injection and as a global `Set.InjOn` map.
3. Cross-intersecting subfamilies `ℱ ⊆ 𝒜` and `𝒢 ⊆ ℬ` inside downsets satisfy the sharp additive
   bounds `#ℱ + #𝒢 ≤ #𝒜` when `#ℬ ≤ #𝒜` and `#ℱ + #𝒢 ≤ max #𝒜 #ℬ` in general, yielding both the
   single-downset bound and the ground-set-free downward-closure bound.
4. Any intersecting subfamily `𝒜 ⊆ 𝒟` of a downset `𝒟 ⊆ D.powerset` containing a set of cardinality
   at most `2` satisfies Chvátal's star bound `#𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}`.
   Contrapositively, any putative counterexample satisfies `2 ≤ #𝒜` and `∀ S ∈ 𝒜, 3 ≤ #S`, and
   remains a strict counterexample after adjoining all singletons of `D` and `∅`.
5. Concrete `[Nontrivial]` witnesses on `Fin 3` verify attainment of the cross-intersecting sum
   bound by principal stars and necessity of both `IsLowerSet` and `Set.CrossIntersecting`.

## Main results

- `PaperLib.Finset.card_le_card_filter_exists_disjoint_of_isLowerSet`: Harris–Kleitman
  disjoint-neighborhood Hall inequality between two downsets `𝒜, ℬ ⊆ D.powerset` with `#ℬ ≤ #𝒜`.
- `PaperLib.Finset.exists_disjoint_injective_of_isLowerSet`,
  `PaperLib.Finset.exists_disjoint_injOn_of_isLowerSet`,
  `PaperLib.Finset.exists_disjoint_injOn_self_of_isLowerSet`: subtype and `Set.InjOn`
  disjointness matchings from subfamilies of `ℬ` into `𝒜` via Hall's Marriage Theorem.
- `PaperLib.Finset.card_add_card_le_of_crossIntersecting_isLowerSet`,
  `PaperLib.Finset.card_add_card_le_max_of_crossIntersecting_isLowerSet`,
  `PaperLib.Finset.card_add_card_le_of_crossIntersecting_subset_isLowerSet`,
  `PaperLib.Finset.card_add_card_le_max_downwardClosure_of_crossIntersecting`: sharp additive
  cardinality bounds for cross-intersecting subfamilies in downsets and downward closures.
- `PaperLib.Finset.card_le_sup_star_of_exists_card_le_two`,
  `PaperLib.Finset.two_le_card_of_sup_star_lt`,
  `PaperLib.Finset.three_le_card_of_mem_of_sup_star_lt`,
  `PaperLib.Finset.sup_star_union_singletons_lt_of_sup_star_lt`: Chvátal's size-`≤ 2` star bound
  and minimum-size / singleton-padding counterexample reductions.
- `PaperLib.Finset.exists_crossIntersecting_isLowerSet_card_add_eq_max_fin_three`,
  `PaperLib.Finset.exists_not_isLowerSet_crossIntersecting_gt_max_fin_three`,
  `PaperLib.Finset.exists_not_crossIntersecting_isLowerSet_gt_max_fin_three`: concrete
  `[Nontrivial]` attainment and hypothesis-necessity witnesses on `Fin 3`.

## References

- P. Erdős, C. Ko, and R. Rado, *Intersection theorems for systems of finite sets*,
  Quart. J. Math. Oxford Ser. (2) **12** (1961), 313–320, doi:10.1093/qmath/12.1.313.
- D. J. Kleitman, *Families of non-disjoint subsets*,
  J. Combinatorial Theory **1** (1966), 153–155, doi:10.1016/s0021-9800(66)80012-1.
- C. Berge, *Graphs and Hypergraphs*, North-Holland Mathematical Library **6** (1973),
  North-Holland, Amsterdam, doi:10.1016/s0924-6509(09)x7013-3.
- V. Chvátal, *Intersecting families of edges in hypergraphs having the hereditary property*,
  in *Hypergraph Seminar* (1974), Lecture Notes in Math. **411**, Springer, 61–66.
- K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications **65** (1997),
  Cambridge University Press, doi:10.1017/cbo9780511574719.
* Jesse Looney, Jonah McDonald, Allison Klingler, Gloria Wu, Jonad Pulaj, et al., *Solution
  Space Partitioning for Extremal Set Theory*, arXiv:2608.06432 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### 1. Disjoint-neighborhood Hall inequality and disjoint matchings between downsets -/

section DisjointMatching

variable {α : Type*} [DecidableEq α]

private lemma disjoint_sdiff_self_iff_subset {D X B : Finset α} (hBD : B ⊆ D) :
    Disjoint (D \ X) B ↔ B ⊆ X := by
  refine ⟨fun hdisj x hxB ↦ ?_, fun hBX ↦ disjoint_left.mpr fun x hxDX hxB ↦
    (mem_sdiff.mp hxDX).2 (hBX hxB)⟩
  by_contra hxX
  exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨hBD hxB, hxX⟩) hxB

/-- **Disjoint-neighborhood Hall inequality between two downsets**: if `𝒜, ℬ ⊆ D.powerset` are
downward-closed set families satisfying `#ℬ ≤ #𝒜`, then for every subfamily `𝒮 ⊆ ℬ`, at least `#𝒮`
members of `𝒜` are disjoint from some member of `𝒮`. -/
theorem card_le_card_filter_exists_disjoint_of_isLowerSet {D : Finset α}
    {𝒜 ℬ 𝒮 : Finset (Finset α)} (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hcard : #ℬ ≤ #𝒜) (h𝒮 : 𝒮 ⊆ ℬ) :
    #𝒮 ≤ #{A ∈ 𝒜 | ∃ B ∈ 𝒮, Disjoint A B} := by
  -- Step 1: Extend the disjoint neighborhood to `P(D)` and pair it with its complement `𝒞`.
  let 𝒩 : Finset (Finset α) := {A ∈ 𝒜 | ∃ B ∈ 𝒮, Disjoint A B}
  let ℰ : Finset (Finset α) := {Y ∈ D.powerset | ∃ B ∈ 𝒮, Disjoint Y B}
  let 𝒞 : Finset (Finset α) := {X ∈ D.powerset | ∀ B ∈ 𝒮, ¬ B ⊆ X}
  have hℰlow : IsLowerSet (ℰ : Set (Finset α)) := fun Y Y' hY'Y hY ↦ by
    rw [mem_coe, mem_filter, mem_powerset] at hY ⊢
    obtain ⟨hYD, B, hB𝒮, hdisj⟩ := hY
    exact ⟨hY'Y.trans hYD, B, hB𝒮, disjoint_of_subset_left hY'Y hdisj⟩
  have h𝒞low : IsLowerSet (𝒞 : Set (Finset α)) := fun X X' hX'X hX ↦ by
    rw [mem_coe, mem_filter, mem_powerset] at hX ⊢
    exact ⟨hX'X.trans hX.1, fun B hB𝒮 hBX' ↦ hX.2 B hB𝒮 (hBX'.trans hX'X)⟩
  have h𝒜ℰ : 𝒜 ∩ ℰ = 𝒩 := by
    ext A; simp only [𝒩, ℰ, mem_inter, mem_filter]
    exact ⟨fun ⟨hA, _, hex⟩ ↦ ⟨hA, hex⟩, fun ⟨hA, hex⟩ ↦ ⟨hA, h𝒜D hA, hex⟩⟩
  have h𝒞_bij : #𝒞 = #(D.powerset \ ℰ) := by
    refine card_bij (fun X _ ↦ D \ X) (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ hEq ↦ ?_) (fun Y hY ↦ ?_)
    · obtain ⟨_, hXnot⟩ := mem_filter.mp hX
      rw [mem_sdiff, mem_filter]
      refine ⟨mem_powerset.mpr sdiff_subset, fun ⟨_, B, hB𝒮, hdisj⟩ ↦ hXnot B hB𝒮 ?_⟩
      exact (disjoint_sdiff_self_iff_subset (mem_powerset.mp (hℬD (h𝒮 hB𝒮)))).mp hdisj
    · have hX₁D : X₁ ⊆ D := mem_powerset.mp (mem_filter.mp hX₁).1
      have hX₂D : X₂ ⊆ D := mem_powerset.mp (mem_filter.mp hX₂).1
      rw [← _root_.Finset.sdiff_sdiff_eq_self hX₁D, hEq, _root_.Finset.sdiff_sdiff_eq_self hX₂D]
    · obtain ⟨hYD, hYnot⟩ := mem_sdiff.mp hY
      have hYsub : Y ⊆ D := mem_powerset.mp hYD
      refine ⟨D \ Y, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, fun B hB𝒮 hBsub ↦ hYnot ?_⟩,
        _root_.Finset.sdiff_sdiff_eq_self hYsub⟩
      have hBD : B ⊆ D := mem_powerset.mp (hℬD (h𝒮 hB𝒮))
      refine mem_filter.mpr ⟨hYD, B, hB𝒮, ?_⟩
      rw [← _root_.Finset.sdiff_sdiff_eq_self hYsub]
      exact (disjoint_sdiff_self_iff_subset hBD).mpr hBsub
  have hℰ_add_𝒞 : #ℰ + #𝒞 = 2 ^ #D := by
    rw [h𝒞_bij, add_comm, card_sdiff_add_card_eq_card (filter_subset _ D.powerset), card_powerset]
  have hℬ𝒞_sub : ℬ ∩ 𝒞 ⊆ ℬ \ 𝒮 := fun B hB ↦ by
    obtain ⟨hBℬ, hB𝒞⟩ := mem_inter.mp hB
    exact mem_sdiff.mpr ⟨hBℬ, fun hB𝒮 ↦ (mem_filter.mp hB𝒞).2 B hB𝒮 Subset.rfl⟩
  have hℬ𝒞_card : #(ℬ ∩ 𝒞) ≤ #ℬ - #𝒮 := by
    rw [← card_sdiff_of_subset h𝒮]
    exact card_le_card hℬ𝒞_sub
  -- Step 2: Apply the Harris–Kleitman correlation inequality to `(𝒜, ℰ)` and `(ℬ, 𝒞)`.
  have hHK₁ : #𝒜 * #ℰ ≤ 2 ^ #D * #𝒩 := by
    rw [← h𝒜ℰ]
    exact h𝒜low.le_card_inter_finset' hℰlow (fun t ht ↦ mem_powerset.mp (h𝒜D ht))
      (fun t ht ↦ mem_powerset.mp (mem_filter.mp ht).1)
  have hHK₂ : #ℬ * #𝒞 ≤ 2 ^ #D * (#ℬ - #𝒮) :=
    (hℬlow.le_card_inter_finset' h𝒞low (fun t ht ↦ mem_powerset.mp (hℬD ht))
      (fun t ht ↦ mem_powerset.mp (mem_filter.mp ht).1)).trans
        (Nat.mul_le_mul_left (2 ^ #D) hℬ𝒞_card)
  -- Step 3: Combine the bounds via `#ℰ + #𝒞 = 2 ^ #D` and cancel `2 ^ #D` and `#𝒜`.
  rcases Nat.eq_zero_or_pos #𝒮 with h𝒮0 | h𝒮pos
  · omega
  · have h𝒮leℬ : #𝒮 ≤ #ℬ := card_le_card h𝒮
    have h𝒜pos : 0 < #𝒜 := lt_of_lt_of_le h𝒮pos (h𝒮leℬ.trans hcard)
    have hcomb : 2 ^ #D * (#𝒜 * #ℬ) ≤ 2 ^ #D * (#ℬ * #𝒩 + #𝒜 * (#ℬ - #𝒮)) := by
      calc 2 ^ #D * (#𝒜 * #ℬ)
          = #𝒜 * #ℬ * (#ℰ + #𝒞) := by rw [hℰ_add_𝒞, mul_comm]
        _ = #ℬ * (#𝒜 * #ℰ) + #𝒜 * (#ℬ * #𝒞) := by
            rw [mul_add, mul_right_comm #𝒜 #ℬ #ℰ, mul_comm (#𝒜 * #ℰ) #ℬ, mul_assoc #𝒜 #ℬ #𝒞]
        _ ≤ #ℬ * (2 ^ #D * #𝒩) + #𝒜 * (2 ^ #D * (#ℬ - #𝒮)) :=
            add_le_add (Nat.mul_le_mul_left #ℬ hHK₁) (Nat.mul_le_mul_left #𝒜 hHK₂)
        _ = 2 ^ #D * (#ℬ * #𝒩 + #𝒜 * (#ℬ - #𝒮)) := by
            rw [mul_add, mul_left_comm #ℬ (2 ^ #D) #𝒩, mul_left_comm #𝒜 (2 ^ #D) (#ℬ - #𝒮)]
    have hcancel2 : #𝒜 * #ℬ ≤ #ℬ * #𝒩 + #𝒜 * (#ℬ - #𝒮) :=
      Nat.le_of_mul_le_mul_left hcomb (Nat.two_pow_pos #D)
    have hsplit : #𝒜 * #ℬ = #𝒜 * (#ℬ - #𝒮) + #𝒜 * #𝒮 := by
      rw [← mul_add, Nat.sub_add_cancel h𝒮leℬ]
    have h𝒜𝒮 : #𝒜 * #𝒮 ≤ #𝒜 * #𝒩 := by
      have hstep : #𝒜 * #𝒮 ≤ #ℬ * #𝒩 := by omega
      exact hstep.trans (Nat.mul_le_mul_right #𝒩 hcard)
    exact Nat.le_of_mul_le_mul_left h𝒜𝒮 h𝒜pos

end DisjointMatching

section DisjointMatchingNoDecidable

variable {α : Type*}

/-- **Disjoint-matching existence between downsets (subtype form)**: if `𝒜, ℬ ⊆ D.powerset` are
downsets with `#ℬ ≤ #𝒜`, then every subfamily `𝒮 ⊆ ℬ` admits an injection `g : 𝒮 → 𝒜` such that
`Disjoint B.1 (g B).1` for every `B : 𝒮`. -/
theorem exists_disjoint_injective_of_isLowerSet {D : Finset α} {𝒜 ℬ 𝒮 : Finset (Finset α)}
    (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hcard : #ℬ ≤ #𝒜) (h𝒮 : 𝒮 ⊆ ℬ) :
    ∃ g : 𝒮 → 𝒜, Function.Injective g ∧ ∀ B : 𝒮, Disjoint B.val (g B).val := by
  classical
  let t : 𝒮 → Finset 𝒜 := fun B ↦ {A ∈ 𝒜.attach | Disjoint A.val B.val}
  have hHall : ∀ I : Finset 𝒮, #I ≤ #(I.biUnion t) := fun I ↦ by
    let I' : Finset (Finset α) := I.image Subtype.val
    have hI'sub : I' ⊆ ℬ := fun B hB ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      exact h𝒮 x.property
    have hcard_I : #I' = #I := card_image_of_injective I Subtype.coe_injective
    have hcard_union :
        #{A ∈ 𝒜 | ∃ B ∈ I', Disjoint A B} = #(I.biUnion t) := by
      refine card_bij (fun A hA ↦ ⟨A, (mem_filter.mp hA).1⟩)
        (fun A hA ↦ ?_) (fun _ _ _ _ hEq ↦ congrArg Subtype.val hEq) (fun A hA ↦ ?_)
      · obtain ⟨hA𝒜, B, hBI', hdisj⟩ := mem_filter.mp hA
        obtain ⟨x, hxI, rfl⟩ := mem_image.mp hBI'
        exact mem_biUnion.mpr ⟨x, hxI, mem_filter.mpr ⟨mem_attach 𝒜 ⟨A, hA𝒜⟩, hdisj⟩⟩
      · obtain ⟨x, hxI, hxmem⟩ := mem_biUnion.mp hA
        have hdisj : Disjoint A.val x.val := (mem_filter.mp hxmem).2
        exact ⟨A.val, mem_filter.mpr ⟨A.property, x.val, mem_image_of_mem Subtype.val hxI, hdisj⟩,
          Subtype.ext rfl⟩
    rw [← hcard_I, ← hcard_union]
    exact card_le_card_filter_exists_disjoint_of_isLowerSet h𝒜D hℬD h𝒜low hℬlow hcard hI'sub
  obtain ⟨g, hginj, hgmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  exact ⟨g, hginj, fun B ↦ ((mem_filter.mp (hgmem B)).2).symm⟩

/-- **Disjoint-matching existence between downsets (`Set.InjOn` form)**: if `𝒜, ℬ ⊆ D.powerset`
are downsets with `#ℬ ≤ #𝒜`, then for every subfamily `𝒮 ⊆ ℬ` there exists a map
`f : Finset α → Finset α` injective on `𝒮` such that `f B ∈ 𝒜` and `Disjoint B (f B)` for every
`B ∈ 𝒮`. -/
theorem exists_disjoint_injOn_of_isLowerSet {D : Finset α} {𝒜 ℬ 𝒮 : Finset (Finset α)}
    (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hcard : #ℬ ≤ #𝒜) (h𝒮 : 𝒮 ⊆ ℬ) :
    ∃ f : Finset α → Finset α,
      Set.InjOn f 𝒮 ∧ ∀ B ∈ 𝒮, f B ∈ 𝒜 ∧ Disjoint B (f B) := by
  classical
  obtain ⟨g, hginj, hgdisj⟩ :=
    exists_disjoint_injective_of_isLowerSet h𝒜D hℬD h𝒜low hℬlow hcard h𝒮
  let f : Finset α → Finset α := fun B ↦ if hB : B ∈ 𝒮 then (g ⟨B, hB⟩).val else ∅
  refine ⟨f, fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [mem_coe] at hB₁ hB₂
    simp only [f, dite_eq_left hB₁, dite_eq_left hB₂] at hEq
    exact congrArg Subtype.val (hginj (Subtype.ext hEq))
  · simp only [f, dite_eq_left hB]
    exact ⟨(g ⟨B, hB⟩).property, hgdisj ⟨B, hB⟩⟩

/-- Full-downset specialization of `PaperLib.Finset.exists_disjoint_injOn_of_isLowerSet`: if
`𝒜, ℬ ⊆ D.powerset` are downsets with `#ℬ ≤ #𝒜`, there exists a map `f : Finset α → Finset α`
injective on `ℬ` sending every `B ∈ ℬ` to a disjoint member `f B ∈ 𝒜`. -/
theorem exists_disjoint_injOn_self_of_isLowerSet {D : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hcard : #ℬ ≤ #𝒜) :
    ∃ f : Finset α → Finset α,
      Set.InjOn f ℬ ∧ ∀ B ∈ ℬ, f B ∈ 𝒜 ∧ Disjoint B (f B) :=
  exists_disjoint_injOn_of_isLowerSet h𝒜D hℬD h𝒜low hℬlow hcard Subset.rfl

end DisjointMatchingNoDecidable

/-! ### 2. Cross-intersecting sum bounds in downsets and downward closures -/

section CrossIntersectingDownset

variable {α : Type*} [DecidableEq α]

/-- **Ordered cross-intersecting sum bound in downsets**: if `𝒜, ℬ ⊆ D.powerset` are downsets with
`#ℬ ≤ #𝒜`, and `ℱ ⊆ 𝒜`, `𝒢 ⊆ ℬ` are cross-intersecting, then `#ℱ + #𝒢 ≤ #𝒜`. -/
theorem card_add_card_le_of_crossIntersecting_isLowerSet {D : Finset α}
    {𝒜 ℬ ℱ 𝒢 : Finset (Finset α)} (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hcard : #ℬ ≤ #𝒜) (hℱ : ℱ ⊆ 𝒜) (h𝒢 : 𝒢 ⊆ ℬ)
    (hcross : (ℱ : Set (Finset α)).CrossIntersecting (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ #𝒜 := by
  obtain ⟨f, hfinj, hfspec⟩ :=
    exists_disjoint_injOn_of_isLowerSet h𝒜D hℬD h𝒜low hℬlow hcard h𝒢
  have hdisj : Disjoint ℱ (𝒢.image f) :=
    disjoint_right.mpr fun _ hmem hmemℱ ↦ by
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hmem
      exact hcross hmemℱ hG (hfspec G hG).2.symm
  have hsub : ℱ ∪ 𝒢.image f ⊆ 𝒜 :=
    union_subset hℱ fun _ hmem ↦ by
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hmem
      exact (hfspec G hG).1
  calc #ℱ + #𝒢
      = #ℱ + #(𝒢.image f) := by rw [card_image_of_injOn hfinj]
    _ = #(ℱ ∪ 𝒢.image f) := (card_union_of_disjoint hdisj).symm
    _ ≤ #𝒜 := card_le_card hsub

/-- **Symmetric cross-intersecting sum bound in downsets**: if `𝒜, ℬ ⊆ D.powerset` are downsets and
`ℱ ⊆ 𝒜`, `𝒢 ⊆ ℬ` are cross-intersecting, then `#ℱ + #𝒢 ≤ max #𝒜 #ℬ`. -/
theorem card_add_card_le_max_of_crossIntersecting_isLowerSet {D : Finset α}
    {𝒜 ℬ ℱ 𝒢 : Finset (Finset α)} (h𝒜D : 𝒜 ⊆ D.powerset) (hℬD : ℬ ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℬlow : IsLowerSet (ℬ : Set (Finset α)))
    (hℱ : ℱ ⊆ 𝒜) (h𝒢 : 𝒢 ⊆ ℬ)
    (hcross : (ℱ : Set (Finset α)).CrossIntersecting (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ max #𝒜 #ℬ := by
  rcases le_total #ℬ #𝒜 with hBA | hAB
  · exact (card_add_card_le_of_crossIntersecting_isLowerSet h𝒜D hℬD h𝒜low hℬlow hBA hℱ h𝒢
      hcross).trans (le_max_left #𝒜 #ℬ)
  · rw [add_comm]
    exact (card_add_card_le_of_crossIntersecting_isLowerSet hℬD h𝒜D hℬlow h𝒜low hAB h𝒢 hℱ
      hcross.symm).trans (le_max_right #𝒜 #ℬ)

/-- **Single-downset cross-intersecting sum bound**: if `𝒜 ⊆ D.powerset` is a downset and
`ℱ, 𝒢 ⊆ 𝒜` are cross-intersecting, then `#ℱ + #𝒢 ≤ #𝒜`. -/
theorem card_add_card_le_of_crossIntersecting_subset_isLowerSet {D : Finset α}
    {𝒜 ℱ 𝒢 : Finset (Finset α)} (h𝒜D : 𝒜 ⊆ D.powerset)
    (h𝒜low : IsLowerSet (𝒜 : Set (Finset α))) (hℱ : ℱ ⊆ 𝒜) (h𝒢 : 𝒢 ⊆ 𝒜)
    (hcross : (ℱ : Set (Finset α)).CrossIntersecting (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ #𝒜 :=
  card_add_card_le_of_crossIntersecting_isLowerSet h𝒜D h𝒜D h𝒜low h𝒜low le_rfl hℱ h𝒢 hcross

/-- **Downward-closure cross-intersecting sum bound**: for any finite cross-intersecting families
`ℱ, 𝒢 : Finset (Finset α)`, `#ℱ + #𝒢 ≤ max #(ℱ.downwardClosure) #(𝒢.downwardClosure)`. -/
theorem card_add_card_le_max_downwardClosure_of_crossIntersecting {ℱ 𝒢 : Finset (Finset α)}
    (hcross : (ℱ : Set (Finset α)).CrossIntersecting (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ max #(ℱ.downwardClosure) #(𝒢.downwardClosure) := by
  let D : Finset α := (ℱ ∪ 𝒢).biUnion id
  have hℱD : ℱ.downwardClosure ⊆ D.powerset := fun Q hQ ↦ by
    obtain ⟨A, hA, hQA⟩ := mem_downwardClosure.mp hQ
    exact mem_powerset.mpr fun x hx ↦ mem_biUnion.mpr ⟨A, mem_union_left 𝒢 hA, hQA hx⟩
  have h𝒢D : 𝒢.downwardClosure ⊆ D.powerset := fun Q hQ ↦ by
    obtain ⟨B, hB, hQB⟩ := mem_downwardClosure.mp hQ
    exact mem_powerset.mpr fun x hx ↦ mem_biUnion.mpr ⟨B, mem_union_right ℱ hB, hQB hx⟩
  exact card_add_card_le_max_of_crossIntersecting_isLowerSet hℱD h𝒢D
    (isLowerSet_downwardClosure ℱ) (isLowerSet_downwardClosure 𝒢)
    (subset_downwardClosure ℱ) (subset_downwardClosure 𝒢) hcross

end CrossIntersectingDownset

/-! ### 3. Chvátal's size-`≤ 2` star bound and counterexample reductions -/

section ChvatalSizeTwo

variable {α : Type*} [DecidableEq α]

private lemma isLowerSet_filter_insert {D' : Finset α} {𝒟 : Finset (Finset α)} {u : α}
    (hlow : IsLowerSet (𝒟 : Set (Finset α))) :
    IsLowerSet (({T ∈ D'.powerset | insert u T ∈ 𝒟} : Finset (Finset α)) : Set (Finset α)) :=
  fun T T' hT'T hT ↦ by
    rw [mem_coe, mem_filter, mem_powerset] at hT ⊢
    exact ⟨hT'T.trans hT.1, hlow (insert_subset_insert u hT'T) hT.2⟩

private lemma card_filter_mem_notMem_eq_trace {D : Finset α} {ℱ : Finset (Finset α)}
    (hℱD : ℱ ⊆ D.powerset) {u v : α} (huv : u ≠ v) :
    #{A ∈ ℱ | u ∈ A ∧ v ∉ A} =
      #{T ∈ ((D.erase u).erase v).powerset | insert u T ∈ ℱ} := by
  refine card_bij (fun A _ ↦ A.erase u) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_)
    (fun T hT ↦ ?_)
  · obtain ⟨hAℱ, huA, hvA⟩ := mem_filter.mp hA
    have hAD : A ⊆ D := mem_powerset.mp (hℱD hAℱ)
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨hxu, hxA⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun hxv ↦ hvA (hxv ▸ hxA), mem_erase.mpr ⟨hxu, hAD hxA⟩⟩
    · rwa [insert_erase huA]
  · have hu₁ : u ∈ A₁ := (mem_filter.mp hA₁).2.1
    have hu₂ : u ∈ A₂ := (mem_filter.mp hA₂).2.1
    rw [← insert_erase hu₁, hEq, insert_erase hu₂]
  · obtain ⟨hTD', hins⟩ := mem_filter.mp hT
    have hTsub : T ⊆ (D.erase u).erase v := mem_powerset.mp hTD'
    have huT : u ∉ T := fun hu ↦ (mem_erase.mp (mem_of_mem_erase (hTsub hu))).1 rfl
    have hvT : v ∉ T := fun hv ↦ (mem_erase.mp (hTsub hv)).1 rfl
    refine ⟨insert u T, mem_filter.mpr ⟨hins, mem_insert_self u T, fun hv_ins ↦ ?_⟩,
      erase_insert huT⟩
    rcases mem_insert.mp hv_ins with hvu | hv_in
    · exact huv hvu.symm
    · exact hvT hv_in

private lemma card_filter_mem_mem_eq_trace {D : Finset α} {ℱ : Finset (Finset α)}
    (hℱD : ℱ ⊆ D.powerset) {u v : α} (huv : u ≠ v) :
    #{A ∈ ℱ | u ∈ A ∧ v ∈ A} =
      #{T ∈ ((D.erase u).erase v).powerset | insert u (insert v T) ∈ ℱ} := by
  refine card_bij (fun A _ ↦ (A.erase u).erase v) (fun A hA ↦ ?_)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hAℱ, huA, hvA⟩ := mem_filter.mp hA
    have hAD : A ⊆ D := mem_powerset.mp (hℱD hAℱ)
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨hxv, hxAu⟩ := mem_erase.mp hx
      obtain ⟨hxu, hxA⟩ := mem_erase.mp hxAu
      exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hAD hxA⟩⟩
    · have hv_er : v ∈ A.erase u := mem_erase.mpr ⟨huv.symm, hvA⟩
      rwa [insert_erase hv_er, insert_erase huA]
  · obtain ⟨_, hu₁, hv₁⟩ := mem_filter.mp hA₁
    obtain ⟨_, hu₂, hv₂⟩ := mem_filter.mp hA₂
    have hv₁_er : v ∈ A₁.erase u := mem_erase.mpr ⟨huv.symm, hv₁⟩
    have hv₂_er : v ∈ A₂.erase u := mem_erase.mpr ⟨huv.symm, hv₂⟩
    rw [← insert_erase hu₁, ← insert_erase hv₁_er, hEq, insert_erase hv₂_er, insert_erase hu₂]
  · obtain ⟨hTD', hins⟩ := mem_filter.mp hT
    have hTsub : T ⊆ (D.erase u).erase v := mem_powerset.mp hTD'
    have huT : u ∉ T := fun hu ↦ (mem_erase.mp (mem_of_mem_erase (hTsub hu))).1 rfl
    have hvT : v ∉ T := fun hv ↦ (mem_erase.mp (hTsub hv)).1 rfl
    have hu_ins : u ∉ insert v T := fun hu_in ↦ by
      rcases mem_insert.mp hu_in with hvu | hu_mem
      · exact huv hvu
      · exact huT hu_mem
    refine ⟨insert u (insert v T),
      mem_filter.mpr ⟨hins, mem_insert_self u _, mem_insert_of_mem (mem_insert_self v T)⟩, ?_⟩
    rw [erase_insert hu_ins, erase_insert hvT]

private lemma card_filter_mem_eq_trace_add {D : Finset α} {ℱ : Finset (Finset α)}
    (hℱD : ℱ ⊆ D.powerset) {a b : α} (hab : a ≠ b) :
    #{A ∈ ℱ | a ∈ A} =
      #{T ∈ ((D.erase a).erase b).powerset | insert a T ∈ ℱ} +
      #{T ∈ ((D.erase a).erase b).powerset | insert a (insert b T) ∈ ℱ} := by
  have hunion : {A ∈ ℱ | a ∈ A} = {A ∈ ℱ | a ∈ A ∧ b ∉ A} ∪ {A ∈ ℱ | a ∈ A ∧ b ∈ A} := by
    ext A; simp only [mem_filter, mem_union]; by_cases hb : b ∈ A <;> simp [hb]
  have hdisj : Disjoint {A ∈ ℱ | a ∈ A ∧ b ∉ A} {A ∈ ℱ | a ∈ A ∧ b ∈ A} :=
    disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2 h₂.2
  rw [hunion, card_union_of_disjoint hdisj,
    card_filter_mem_notMem_eq_trace hℱD hab, card_filter_mem_mem_eq_trace hℱD hab]

/-- **Chvátal star bound when a set of size at most `2` is present**: if `𝒟 ⊆ D.powerset` is a
downset, `𝒜 ⊆ 𝒟` is intersecting, and `𝒜` contains a member `S` with `#S ≤ 2`, then
`#𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}`. -/
theorem card_le_sup_star_of_exists_card_le_two {D : Finset α} {𝒟 𝒜 : Finset (Finset α)}
    (h𝒟D : 𝒟 ⊆ D.powerset) (hlow : IsLowerSet (𝒟 : Set (Finset α))) (h𝒜 : 𝒜 ⊆ 𝒟)
    (hinter : (𝒜 : Set (Finset α)).Intersecting) (hsmall : ∃ S ∈ 𝒜, #S ≤ 2) :
    #𝒜 ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} := by
  obtain ⟨S, hS𝒜, hScard⟩ := hsmall
  have hSD : S ⊆ D := mem_powerset.mp (h𝒟D (h𝒜 hS𝒜))
  rcases (by omega : #S = 0 ∨ #S = 1 ∨ #S = 2) with hS0 | hS1 | hS2
  · rw [card_eq_zero] at hS0
    exact False.elim (hinter hS𝒜 hS𝒜 (hS0 ▸ disjoint_empty_left ∅))
  · obtain ⟨u, rfl⟩ := card_eq_one.mp hS1
    have huD : u ∈ D := hSD (mem_singleton_self u)
    have hsub : 𝒜 ⊆ {A ∈ 𝒟 | u ∈ A} := fun A hA ↦
      mem_filter.mpr ⟨h𝒜 hA, by
        by_contra huA
        exact hinter hS𝒜 hA (disjoint_singleton_left.mpr huA)⟩
    exact (card_le_card hsub).trans (le_sup (f := fun x ↦ #{A ∈ 𝒟 | x ∈ A}) huD)
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hS2
    have huD : u ∈ D := hSD (mem_insert_self u {v})
    have hvD : v ∈ D := hSD (mem_insert_of_mem (mem_singleton_self v))
    let D' : Finset α := (D.erase u).erase v
    let 𝒜₁₀ : Finset (Finset α) := {T ∈ D'.powerset | insert u T ∈ 𝒜}
    let 𝒜₀₁ : Finset (Finset α) := {T ∈ D'.powerset | insert v T ∈ 𝒜}
    let 𝒜₁₁ : Finset (Finset α) := {T ∈ D'.powerset | insert u (insert v T) ∈ 𝒜}
    let 𝒟₁₀ : Finset (Finset α) := {T ∈ D'.powerset | insert u T ∈ 𝒟}
    let 𝒟₀₁ : Finset (Finset α) := {T ∈ D'.powerset | insert v T ∈ 𝒟}
    let 𝒟₁₁ : Finset (Finset α) := {T ∈ D'.powerset | insert u (insert v T) ∈ 𝒟}
    have h𝒜D : 𝒜 ⊆ D.powerset := h𝒜.trans h𝒟D
    have hD'_symm : ((D.erase v).erase u) = D' := by
      ext x; simp only [D', mem_erase, and_left_comm]
    -- Step 1: Bound `#𝒜₁₀ + #𝒜₀₁ ≤ max #𝒟₁₀ #𝒟₀₁` via cross-intersection on `D'`.
    have hcross : (𝒜₁₀ : Set (Finset α)).CrossIntersecting (𝒜₀₁ : Set (Finset α)) :=
      fun T₁ hT₁ T₂ hT₂ hdisj ↦ by
        rw [mem_coe, mem_filter, mem_powerset] at hT₁ hT₂
        have hvT₁ : v ∉ T₁ := fun hv ↦ (mem_erase.mp (hT₁.1 hv)).1 rfl
        have huT₂ : u ∉ T₂ := fun hu ↦ (mem_erase.mp (mem_of_mem_erase (hT₂.1 hu))).1 rfl
        have hdisj_ins : Disjoint (insert u T₁) (insert v T₂) := by
          rw [disjoint_insert_left, disjoint_insert_right]
          exact ⟨fun hu_in ↦ (mem_insert.mp hu_in).elim huv huT₂, hvT₁, hdisj⟩
        exact hinter hT₁.2 hT₂.2 hdisj_ins
    have hcross_sum : #𝒜₁₀ + #𝒜₀₁ ≤ max #𝒟₁₀ #𝒟₀₁ :=
      card_add_card_le_max_of_crossIntersecting_isLowerSet
        (filter_subset _ D'.powerset) (filter_subset _ D'.powerset)
        (isLowerSet_filter_insert hlow) (isLowerSet_filter_insert hlow)
        (fun T hT ↦ mem_filter.mpr ⟨(mem_filter.mp hT).1, h𝒜 (mem_filter.mp hT).2⟩)
        (fun T hT ↦ mem_filter.mpr ⟨(mem_filter.mp hT).1, h𝒜 (mem_filter.mp hT).2⟩)
        hcross
    have h𝒜₁₁_le : #𝒜₁₁ ≤ #𝒟₁₁ :=
      card_le_card fun T hT ↦ mem_filter.mpr ⟨(mem_filter.mp hT).1, h𝒜 (mem_filter.mp hT).2⟩
    -- Step 2: Decompose `#𝒜`, `#{A ∈ 𝒟 | u ∈ A}`, and `#{A ∈ 𝒟 | v ∈ A}` by trace.
    have h𝒜_part : #𝒜 = #𝒜₁₀ + #𝒜₀₁ + #𝒜₁₁ := by
      have hunion_all : 𝒜 = {A ∈ 𝒜 | u ∈ A} ∪ {A ∈ 𝒜 | v ∈ A ∧ u ∉ A} := by
        ext A; simp only [mem_union, mem_filter]
        refine ⟨fun hA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases hu : u ∈ A
        · exact Or.inl ⟨hA, hu⟩
        · refine Or.inr ⟨hA, ?_, hu⟩
          by_contra hv
          have hdisj_S : Disjoint ({u, v} : Finset α) A := by
            rw [disjoint_insert_left, disjoint_singleton_left]
            exact ⟨hu, hv⟩
          exact hinter hS𝒜 hA hdisj_S
      have hdisj_all : Disjoint {A ∈ 𝒜 | u ∈ A} {A ∈ 𝒜 | v ∈ A ∧ u ∉ A} :=
        disjoint_filter.mpr fun _ _ hu hv ↦ hv.2 hu
      have hu_eq : #{A ∈ 𝒜 | u ∈ A} = #𝒜₁₀ + #𝒜₁₁ :=
        card_filter_mem_eq_trace_add h𝒜D huv
      have hv_eq : #{A ∈ 𝒜 | v ∈ A ∧ u ∉ A} = #𝒜₀₁ := by
        rw [card_filter_mem_notMem_eq_trace h𝒜D huv.symm, hD'_symm]
      rw [hunion_all, card_union_of_disjoint hdisj_all, hu_eq, hv_eq]
      omega
    have h𝒟u_eq : #{A ∈ 𝒟 | u ∈ A} = #𝒟₁₀ + #𝒟₁₁ :=
      card_filter_mem_eq_trace_add h𝒟D huv
    have h𝒟v_eq : #{A ∈ 𝒟 | v ∈ A} = #𝒟₀₁ + #𝒟₁₁ := by
      rw [card_filter_mem_eq_trace_add h𝒟D huv.symm, hD'_symm]
      simp only [𝒟₀₁, 𝒟₁₁, insert_comm v u]
    -- Step 3: Conclude by combining the trace bounds with the principal stars at `u` and `v`.
    have hmax_le :
        max (#𝒟₁₀ + #𝒟₁₁) (#𝒟₀₁ + #𝒟₁₁) ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} := by
      rw [← h𝒟u_eq, ← h𝒟v_eq]
      exact max_le (le_sup (f := fun x ↦ #{A ∈ 𝒟 | x ∈ A}) huD)
        (le_sup (f := fun x ↦ #{A ∈ 𝒟 | x ∈ A}) hvD)
    calc #𝒜
        = #𝒜₁₀ + #𝒜₀₁ + #𝒜₁₁ := h𝒜_part
      _ ≤ max #𝒟₁₀ #𝒟₀₁ + #𝒟₁₁ := add_le_add hcross_sum h𝒜₁₁_le
      _ = max (#𝒟₁₀ + #𝒟₁₁) (#𝒟₀₁ + #𝒟₁₁) := by omega
      _ ≤ D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A} := hmax_le

/-- Any intersecting subfamily `𝒜 ⊆ 𝒟` of a family `𝒟 ⊆ D.powerset` that strictly exceeds every
principal star of `𝒟` has cardinality at least `2`. -/
theorem two_le_card_of_sup_star_lt {D : Finset α} {𝒟 𝒜 : Finset (Finset α)}
    (h𝒟D : 𝒟 ⊆ D.powerset) (h𝒜 : 𝒜 ⊆ 𝒟) (hinter : (𝒜 : Set (Finset α)).Intersecting)
    (hlt : (D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}) < #𝒜) :
    2 ≤ #𝒜 := by
  obtain ⟨S, hS𝒜⟩ := card_pos.mp (Nat.zero_lt_of_lt hlt)
  have hSne : S.Nonempty :=
    ne_empty_iff_nonempty.mp fun h0 ↦ hinter hS𝒜 hS𝒜 (h0 ▸ disjoint_empty_left ∅)
  obtain ⟨x, hxS⟩ := hSne
  have hxD : x ∈ D := mem_powerset.mp (h𝒟D (h𝒜 hS𝒜)) hxS
  have h1le : 1 ≤ #{A ∈ 𝒟 | x ∈ A} :=
    card_pos.mpr ⟨S, mem_filter.mpr ⟨h𝒜 hS𝒜, hxS⟩⟩
  have hstar_le : #{A ∈ 𝒟 | x ∈ A} ≤ D.sup fun y ↦ #{A ∈ 𝒟 | y ∈ A} :=
    le_sup (f := fun y ↦ #{A ∈ 𝒟 | y ∈ A}) hxD
  omega

/-- **Contrapositive minimum-size reduction**: if `𝒟 ⊆ D.powerset` is a downset, `𝒜 ⊆ 𝒟` is
intersecting, and `#𝒜` strictly exceeds every principal star of `𝒟`, then `2 ≤ #𝒜` and every
member `S ∈ 𝒜` satisfies `3 ≤ #S`. -/
theorem three_le_card_of_mem_of_sup_star_lt {D : Finset α} {𝒟 𝒜 : Finset (Finset α)}
    (h𝒟D : 𝒟 ⊆ D.powerset) (hlow : IsLowerSet (𝒟 : Set (Finset α))) (h𝒜 : 𝒜 ⊆ 𝒟)
    (hinter : (𝒜 : Set (Finset α)).Intersecting)
    (hlt : (D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}) < #𝒜) :
    2 ≤ #𝒜 ∧ ∀ S ∈ 𝒜, 3 ≤ #S := by
  refine ⟨two_le_card_of_sup_star_lt h𝒟D h𝒜 hinter hlt, fun S hS𝒜 ↦ ?_⟩
  by_contra hle2
  push Not at hle2
  have hle := card_le_sup_star_of_exists_card_le_two h𝒟D hlow h𝒜 hinter ⟨S, hS𝒜, by omega⟩
  omega

/-- **Singleton-padding downset reduction**: if `𝒟 ⊆ D.powerset` is a downset and `𝒜 ⊆ 𝒟` is an
intersecting subfamily strictly exceeding every principal star of `𝒟`, then the padded family
`𝒟' = 𝒟 ∪ D.image singleton ∪ {∅}` is a downset in `D.powerset` containing `𝒜` and all singletons
of `D`, and `#𝒜` still strictly exceeds every principal star of `𝒟'`. -/
theorem sup_star_union_singletons_lt_of_sup_star_lt {D : Finset α} {𝒟 𝒜 : Finset (Finset α)}
    (h𝒟D : 𝒟 ⊆ D.powerset) (hlow : IsLowerSet (𝒟 : Set (Finset α))) (h𝒜 : 𝒜 ⊆ 𝒟)
    (hinter : (𝒜 : Set (Finset α)).Intersecting)
    (hlt : (D.sup fun x ↦ #{A ∈ 𝒟 | x ∈ A}) < #𝒜) :
    let 𝒟' : Finset (Finset α) := 𝒟 ∪ D.image singleton ∪ {∅}
    𝒟' ⊆ D.powerset ∧
      IsLowerSet (𝒟' : Set (Finset α)) ∧
      𝒜 ⊆ 𝒟' ∧
      (∀ x ∈ D, ({x} : Finset α) ∈ 𝒟') ∧
      (D.sup fun x ↦ #{A ∈ 𝒟' | x ∈ A}) < #𝒜 := by
  dsimp only
  let 𝒟' : Finset (Finset α) := 𝒟 ∪ D.image singleton ∪ {∅}
  have h2le : 2 ≤ #𝒜 := two_le_card_of_sup_star_lt h𝒟D h𝒜 hinter hlt
  have h𝒟'D : 𝒟' ⊆ D.powerset := by
    refine union_subset (union_subset h𝒟D fun A hA ↦ ?_)
      (singleton_subset_iff.mpr (empty_mem_powerset D))
    obtain ⟨x, hxD, rfl⟩ := mem_image.mp hA
    exact mem_powerset.mpr (singleton_subset_iff.mpr hxD)
  have h𝒟'low : IsLowerSet (𝒟' : Set (Finset α)) := fun A B hBA hA ↦ by
    rw [mem_coe] at hA ⊢
    rcases mem_union.mp hA with hA₁ | hA₀
    · rcases mem_union.mp hA₁ with hA𝒟 | hAsing
      · exact mem_union_left {∅} (mem_union_left _ (hlow hBA hA𝒟))
      · obtain ⟨x, hxD, rfl⟩ := mem_image.mp hAsing
        rcases subset_singleton_iff.mp hBA with rfl | rfl
        · exact mem_union_right _ (mem_singleton_self ∅)
        · exact mem_union_left {∅} (mem_union_right 𝒟 (mem_image_of_mem singleton hxD))
    · rw [mem_singleton.mp hA₀] at hBA
      rw [subset_empty.mp hBA]
      exact mem_union_right _ (mem_singleton_self ∅)
  have h𝒜𝒟' : 𝒜 ⊆ 𝒟' := fun A hA ↦ mem_union_left {∅} (mem_union_left _ (h𝒜 hA))
  have hsing : ∀ x ∈ D, ({x} : Finset α) ∈ 𝒟' := fun x hxD ↦
    mem_union_left {∅} (mem_union_right 𝒟 (mem_image_of_mem singleton hxD))
  have hsup_lt : (D.sup fun x ↦ #{A ∈ 𝒟' | x ∈ A}) < #𝒜 := by
    refine (Finset.sup_lt_iff (Nat.zero_lt_of_lt hlt)).mpr fun x hxD ↦ ?_
    by_cases hx𝒟 : ({x} : Finset α) ∈ 𝒟
    · have hstar_eq : {A ∈ 𝒟' | x ∈ A} = {A ∈ 𝒟 | x ∈ A} := by
        ext A; simp only [𝒟', mem_filter, mem_union, mem_image, mem_singleton]
        refine ⟨fun ⟨hA, hxA⟩ ↦ ⟨?_, hxA⟩, fun ⟨hA𝒟, hxA⟩ ↦ ⟨Or.inl (Or.inl hA𝒟), hxA⟩⟩
        rcases hA with (hA𝒟 | ⟨y, _, rfl⟩) | rfl
        · exact hA𝒟
        · rw [mem_singleton.mp hxA] at hx𝒟; exact hx𝒟
        · exact False.elim (notMem_empty x hxA)
      rw [hstar_eq]
      exact (le_sup (f := fun y ↦ #{A ∈ 𝒟 | y ∈ A}) hxD).trans_lt hlt
    · have hstar_sing : {A ∈ 𝒟' | x ∈ A} = {{x}} := by
        ext A; simp only [𝒟', mem_filter, mem_union, mem_image, mem_singleton]
        refine ⟨fun ⟨hA, hxA⟩ ↦ ?_, fun hEq ↦ ?_⟩
        · rcases hA with (hA𝒟 | ⟨y, _, rfl⟩) | rfl
          · exact False.elim (hx𝒟 (hlow (singleton_subset_iff.mpr hxA) hA𝒟))
          · rw [mem_singleton.mp hxA]
          · exact False.elim (notMem_empty x hxA)
        · subst hEq
          exact ⟨Or.inl (Or.inr ⟨x, hxD, rfl⟩), mem_singleton_self x⟩
      rw [hstar_sing, card_singleton]
      exact lt_of_lt_of_le (by omega : 1 < 2) h2le
  exact ⟨h𝒟'D, h𝒟'low, h𝒜𝒟', hsing, hsup_lt⟩

end ChvatalSizeTwo

/-! ### 4. Concrete attainment and hypothesis-necessity witnesses on `Fin 3` -/

section Witnesses

/-- **Attainment witness on `Fin 3`**: on the full Boolean cube `𝒜 = ℬ = univ.powerset` of size
`8`, the principal star `ℱ = 𝒢 = {A ∈ univ.powerset | 0 ∈ A}` of size `4` is cross-intersecting
with itself and attains equality `#ℱ + #𝒢 = 8 = max #𝒜 #ℬ` in
`PaperLib.Finset.card_add_card_le_max_of_crossIntersecting_isLowerSet`. -/
theorem exists_crossIntersecting_isLowerSet_card_add_eq_max_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ 𝒜 ℬ ℱ 𝒢 : Finset (Finset (Fin 3)),
        𝒜 ⊆ (univ : Finset (Fin 3)).powerset ∧
        ℬ ⊆ (univ : Finset (Fin 3)).powerset ∧
        IsLowerSet (𝒜 : Set (Finset (Fin 3))) ∧
        IsLowerSet (ℬ : Set (Finset (Fin 3))) ∧
        ℱ ⊆ 𝒜 ∧ 𝒢 ⊆ ℬ ∧
        (ℱ : Set (Finset (Fin 3))).CrossIntersecting (𝒢 : Set (Finset (Fin 3))) ∧
        #ℱ = 4 ∧ #𝒢 = 4 ∧ max #𝒜 #ℬ = 8 ∧
        #ℱ + #𝒢 = max #𝒜 #ℬ := by
  let 𝒜 : Finset (Finset (Fin 3)) := (univ : Finset (Fin 3)).powerset
  let ℱ : Finset (Finset (Fin 3)) := {A ∈ 𝒜 | (0 : Fin 3) ∈ A}
  have hlow : IsLowerSet (𝒜 : Set (Finset (Fin 3))) := fun _ _ _ _ ↦ by
    simp [𝒜]
  have hcross : (ℱ : Set (Finset (Fin 3))).CrossIntersecting (ℱ : Set (Finset (Fin 3))) :=
    fun A hA B hB hdisj ↦ disjoint_left.mp hdisj (mem_filter.mp hA).2 (mem_filter.mp hB).2
  exact ⟨inferInstance, 𝒜, 𝒜, ℱ, ℱ, Subset.rfl, Subset.rfl, hlow, hlow, filter_subset _ _,
    filter_subset _ _, hcross, by decide, by decide, by decide, by decide⟩

/-- **Necessity of `IsLowerSet` on `Fin 3`**: the majority family
`ℳ = {A ∈ univ.powerset | 2 ≤ #A}` of cardinality `4` contains `{0, 1}`, is not a lower set, is
cross-intersecting with itself, violates `#ℳ + #ℳ ≤ max #ℳ #ℳ` (`8 > 4`), and fails the
disjoint-neighborhood Hall condition (`{A ∈ ℳ | ∃ B ∈ {{0, 1}}, Disjoint A B} = ∅`). -/
theorem exists_not_isLowerSet_crossIntersecting_gt_max_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℳ : Finset (Finset (Fin 3)),
        ℳ ⊆ (univ : Finset (Fin 3)).powerset ∧
        #ℳ = 4 ∧
        ({0, 1} : Finset (Fin 3)) ∈ ℳ ∧
        ¬ IsLowerSet (ℳ : Set (Finset (Fin 3))) ∧
        (ℳ : Set (Finset (Fin 3))).CrossIntersecting (ℳ : Set (Finset (Fin 3))) ∧
        max #ℳ #ℳ < #ℳ + #ℳ ∧
        #{A ∈ ℳ | ∃ B ∈ ({{0, 1}} : Finset (Finset (Fin 3))), Disjoint A B} <
          #({{0, 1}} : Finset (Finset (Fin 3))) := by
  let ℳ : Finset (Finset (Fin 3)) := {A ∈ (univ : Finset (Fin 3)).powerset | 2 ≤ #A}
  have hnotlow : ¬ IsLowerSet (ℳ : Set (Finset (Fin 3))) := fun hlow ↦
    absurd (hlow (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) (by decide)) (by decide)
  have hcross : (ℳ : Set (Finset (Fin 3))).CrossIntersecting (ℳ : Set (Finset (Fin 3))) :=
    fun A hA B hB hdisj ↦ by
      have hA2 : 2 ≤ #A := (mem_filter.mp hA).2
      have hB2 : 2 ≤ #B := (mem_filter.mp hB).2
      have hle : #(A ∪ B) ≤ 3 := by simpa using card_le_card (subset_univ (A ∪ B))
      rw [card_union_of_disjoint hdisj] at hle
      omega
  exact ⟨inferInstance, ℳ, filter_subset _ _, by decide, by decide, hnotlow, hcross, by decide,
    by decide⟩

/-- **Necessity of `Set.CrossIntersecting` on `Fin 3`**: on the downsets `𝒜 = ℬ = univ.powerset`
of cardinality `8`, taking `ℱ = 𝒢 = univ.powerset` drops cross-intersection and gives
`#ℱ + #𝒢 = 16 > 8 = max #𝒜 #ℬ`. -/
theorem exists_not_crossIntersecting_isLowerSet_gt_max_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ 𝒜 ℬ ℱ 𝒢 : Finset (Finset (Fin 3)),
        𝒜 ⊆ (univ : Finset (Fin 3)).powerset ∧
        ℬ ⊆ (univ : Finset (Fin 3)).powerset ∧
        IsLowerSet (𝒜 : Set (Finset (Fin 3))) ∧
        IsLowerSet (ℬ : Set (Finset (Fin 3))) ∧
        ℱ ⊆ 𝒜 ∧ 𝒢 ⊆ ℬ ∧
        ¬ (ℱ : Set (Finset (Fin 3))).CrossIntersecting (𝒢 : Set (Finset (Fin 3))) ∧
        #𝒜 = 8 ∧ #ℬ = 8 ∧ #ℱ = 8 ∧ #𝒢 = 8 ∧
        max #𝒜 #ℬ < #ℱ + #𝒢 := by
  let 𝒜 : Finset (Finset (Fin 3)) := (univ : Finset (Fin 3)).powerset
  have hlow : IsLowerSet (𝒜 : Set (Finset (Fin 3))) := fun _ _ _ _ ↦ by
    simp [𝒜]
  have hnotcross : ¬ (𝒜 : Set (Finset (Fin 3))).CrossIntersecting (𝒜 : Set (Finset (Fin 3))) :=
    fun hcr ↦ hcr (empty_mem_powerset univ) (empty_mem_powerset univ) (disjoint_empty_left ∅)
  exact ⟨inferInstance, 𝒜, 𝒜, 𝒜, 𝒜, Subset.rfl, Subset.rfl, hlow, hlow, Subset.rfl, Subset.rfl,
    hnotcross, by decide, by decide, by decide, by decide, by decide⟩

end Witnesses

end PaperLib.Finset
