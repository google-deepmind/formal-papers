module

public import PaperLib.Combinatorics.Hypergraph.MutualDuality

import Mathlib.Tactic.Ring

/-!
# Quasi-Polynomial Hypergraph Dualization (Fredman--Khachiyan Algorithm B)

This module formalizes the Fredman--Khachiyan (1996) quasi-polynomial dualization algorithm
(Algorithm B) for finite hypergraphs `F G : Finset (Finset V)` on a finite ground set `V` under
standard Lean axioms, building on the mutual-duality, conditional-expectation, and recurrence API
in `PaperLib.Combinatorics.Hypergraph.MutualDuality`.

Given two mutually intersecting finite families `F G : Finset (Finset V)`, a *duality witness* is
a subset `X : Finset V` that is simultaneously a transversal of `F` and an independent set of `G`.
When `G ⊆ F.transversalDual`, a duality witness exists if and only if `G ≠ F.transversalDual`;
moreover, deterministically shrinking any witness produces a new minimal transversal
`T ∈ F.transversalDual \ G`.

Algorithm B (`Finset.fkFindWitness`) decides the existence of a duality witness (and returns one
whenever it exists) in at most `fkBound (F.card * G.card)` recursive calls, where
`fkBound v = if v < 4 then 1 else v ^ (2 * Nat.clog 2 v + 2)`. Iterating witness discovery and
shrinking (`Finset.fkDualize`) computes `H.transversalDual` (and, via complementation in
`Finset.fkMaxIndep`, `H.maxIndepFamily`) in quasi-polynomial total recursive calls in the input
and output sizes.

## Main declarations

- `Finset.fkFindWitness`, `Finset.fkFindWitness_sound`, `Finset.fkFindWitness_isSome_iff`,
  `Finset.fkFindWitness_calls_le`: Fredman--Khachiyan Algorithm B with soundness, completeness,
  and quasi-polynomial call-count bound.
- `Finset.fkDualize`, `Finset.fkDualize_fst`, `Finset.fkDualize_calls_le`,
  `Finset.fkMaxIndep`, `Finset.fkMaxIndep_def`, `Finset.fkMaxIndep_fst`, `Finset.fkMaxIndep_snd`,
  `Finset.fkMaxIndep_calls_le`: full quasi-polynomial enumeration of `H.transversalDual` and
  `H.maxIndepFamily`.
- `Finset.fkDualize_sperner_pair_fin_three`, `Finset.fkFindWitness_sperner_pair_fin_three_none`,
  `Finset.fkFindWitness_non_dual_pair_fin_three_isSome`: concrete `[Nontrivial]` witnesses on
  `Fin 3`.

## References

* Lhouari Nourine, Simon Vilmin, *Hierarchical decompositions of implicational bases for the
  enumeration of meet-irreducible elements*, arXiv:2202.05536 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Finset

namespace Finset

section LoopList

variable {V : Type*}

private noncomputable def fkLoopList {α : Type*} (step : α → Option (Finset V) × ℕ) :
    List α → Option (Finset V) × ℕ
  | [] => (none, 0)
  | a :: rest =>
    let res := step a
    match res.1 with
    | some Y => (some Y, res.2)
    | none =>
      let tail := fkLoopList step rest
      (tail.1, res.2 + tail.2)

private lemma fkLoopList_snd_le {α : Type*} (step : α → Option (Finset V) × ℕ) (M : ℕ) :
    ∀ L : List α, (∀ a ∈ L, (step a).2 ≤ M) → (fkLoopList step L).2 ≤ L.length * M
  | [], _ => by simp [fkLoopList]
  | a :: rest, hstep => by
    dsimp only [fkLoopList, List.length_cons]
    have ha := hstep a List.mem_cons_self
    have ih := fkLoopList_snd_le step M rest (fun b hb ↦ hstep b (List.mem_cons_of_mem a hb))
    cases h : (step a).1 with
    | some Y =>
      exact ha.trans (Nat.le_mul_of_pos_left M (by omega))
    | none =>
      dsimp only
      have hadd := Nat.add_le_add ha ih
      have hmul : M + rest.length * M = (rest.length + 1) * M := by ring
      omega

private lemma fkLoopList_sound {α : Type*} (step : α → Option (Finset V) × ℕ)
    (P : α → Finset V → Prop) (hsound : ∀ a Y, (step a).1 = some Y → P a Y) :
    ∀ L : List α, ∀ Y, (fkLoopList step L).1 = some Y → ∃ a ∈ L, P a Y
  | [], Y, h => by simp [fkLoopList] at h
  | a :: rest, Y, h => by
    dsimp only [fkLoopList] at h
    cases ha : (step a).1 with
    | some Z =>
      rw [ha] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self, hsound a Z ha⟩
    | none =>
      rw [ha] at h
      obtain ⟨b, hb, hP⟩ := fkLoopList_sound step P hsound rest Y h
      exact ⟨b, List.mem_cons_of_mem a hb, hP⟩

private lemma fkLoopList_complete {α : Type*} (step : α → Option (Finset V) × ℕ)
    (P : α → Prop) (hcomp : ∀ a, P a → (step a).1.isSome) :
    ∀ L : List α, (∃ a ∈ L, P a) → (fkLoopList step L).1.isSome
  | [], ⟨a, ha, _⟩ => False.elim (List.not_mem_nil ha)
  | a :: rest, ⟨b, hb, hPb⟩ => by
    dsimp only [fkLoopList]
    cases ha : (step a).1 with
    | some Y => simp
    | none =>
      rcases List.mem_cons.mp hb with rfl | hb_rest
      · have hsome := hcomp b hPb
        rw [ha] at hsome
        simp at hsome
      · exact fkLoopList_complete step P hcomp rest ⟨b, hb_rest, hPb⟩

end LoopList

section AlgorithmNoFintype

variable {V : Type*} [DecidableEq V]

private lemma areMutuallyIntersecting_branch_in {F G : Finset (Finset V)} {x : V}
    (hinter : AreMutuallyIntersecting F G) :
    AreMutuallyIntersecting (F.filter (x ∉ ·))
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)) := by
  intro A hA B hB
  have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
  have hxA : x ∉ A := (Finset.mem_filter.mp hA).2
  rcases Finset.mem_union.mp hB with hB0 | hB1
  · exact hinter A hAF B (Finset.mem_filter.mp hB0).1
  · obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨y, hy⟩ := hinter A hAF B' (Finset.mem_filter.mp hB').1
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨?_, hy.2⟩⟩⟩
    exact fun hyx ↦ hxA (hyx ▸ hy.1)

private lemma areMutuallyIntersecting_branch_out {F G : Finset (Finset V)} {x : V}
    (hinter : AreMutuallyIntersecting F G) :
    AreMutuallyIntersecting (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x))
      (G.filter (x ∉ ·)) :=
  (areMutuallyIntersecting_branch_in hinter.symm).symm

private lemma isDualityWitness_insert_of_branch_in {F G : Finset (Finset V)} {x : V}
    {X₁ : Finset V}
    (hX₁ : IsDualityWitness (F.filter (x ∉ ·))
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)) X₁) :
    IsDualityWitness F G (insert x X₁) := by
  refine ⟨fun A hA ↦ ?_, fun B hB hBsub ↦ ?_⟩
  · by_cases hxA : x ∈ A
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x X₁, hxA⟩⟩
    · exact (hX₁.1 A (Finset.mem_filter.mpr ⟨hA, hxA⟩)).mono
        (Finset.inter_subset_inter (Finset.subset_insert x X₁) Subset.rfl)
  · by_cases hxB : x ∈ B
    · have hmem : B.erase x ∈ (G.filter (x ∈ ·)).image (·.erase x) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB, hxB⟩)
      apply hX₁.2 (B.erase x) (Finset.mem_union_right _ hmem)
      intro y hy
      obtain ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
      rcases Finset.mem_insert.mp (hBsub hyB) with rfl | hyX₁
      · exact False.elim (hyx rfl)
      · exact hyX₁
    · apply hX₁.2 B (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hxB⟩))
      intro y hyB
      rcases Finset.mem_insert.mp (hBsub hyB) with rfl | hyX₁
      · exact False.elim (hxB hyB)
      · exact hyX₁

private lemma isDualityWitness_branch_in_of_mem {F G : Finset (Finset V)} {x : V} {X : Finset V}
    (hx : x ∈ X) (hX : IsDualityWitness F G X) :
    IsDualityWitness (F.filter (x ∉ ·))
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)) X := by
  refine ⟨fun A hA ↦ hX.1 A (Finset.mem_filter.mp hA).1, fun B hB hBX ↦ ?_⟩
  rcases Finset.mem_union.mp hB with hB0 | hB1
  · exact hX.2 B (Finset.mem_filter.mp hB0).1 hBX
  · obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB1
    apply hX.2 B' (Finset.mem_filter.mp hB').1
    intro y hyB'
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · exact hBX (Finset.mem_erase.mpr ⟨hyx, hyB'⟩)

private lemma isDualityWitness_erase_of_branch_out {F G : Finset (Finset V)} {x : V}
    {X₀ : Finset V}
    (hX₀ : IsDualityWitness (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x))
      (G.filter (x ∉ ·)) X₀) :
    IsDualityWitness F G (X₀.erase x) := by
  refine ⟨fun A hA ↦ ?_, fun B hB hBsub ↦ ?_⟩
  · by_cases hxA : x ∈ A
    · have hmem : A.erase x ∈ (F.filter (x ∈ ·)).image (·.erase x) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hA, hxA⟩)
      obtain ⟨y, hy⟩ := hX₀.1 (A.erase x) (Finset.mem_union_right _ hmem)
      rw [Finset.mem_inter, Finset.mem_erase] at hy
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩, hy.2.2⟩⟩
    · obtain ⟨y, hy⟩ := hX₀.1 A (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hxA⟩))
      rw [Finset.mem_inter] at hy
      refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hy.1⟩, hy.2⟩⟩
      exact fun hyx ↦ hxA (hyx ▸ hy.2)
  · by_cases hxB : x ∈ B
    · exact (Finset.mem_erase.mp (hBsub hxB)).1 rfl
    · exact hX₀.2 B (Finset.mem_filter.mpr ⟨hB, hxB⟩) (hBsub.trans (Finset.erase_subset x X₀))

private lemma isDualityWitness_branch_out_of_notMem {F G : Finset (Finset V)} {x : V}
    {X : Finset V} (hx : x ∉ X) (hX : IsDualityWitness F G X) :
    IsDualityWitness (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x))
      (G.filter (x ∉ ·)) X := by
  refine ⟨fun A hA ↦ ?_, fun B hB hBX ↦ hX.2 B (Finset.mem_filter.mp hB).1 hBX⟩
  rcases Finset.mem_union.mp hA with hA0 | hA1
  · exact hX.1 A (Finset.mem_filter.mp hA0).1
  · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨y, hy⟩ := hX.1 A' (Finset.mem_filter.mp hA').1
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨?_, hy.2⟩⟩⟩
    exact fun hyx ↦ hx (hyx ▸ hy.1)

private lemma areMutuallyIntersecting_sub_case3 {F G : Finset (Finset V)} {x : V}
    (hinter : AreMutuallyIntersecting F G) {B₁ : Finset V} :
    AreMutuallyIntersecting
      (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁))
      ((G.filter (x ∉ ·)).image (· \ B₁)) := by
  intro A₁ hA₁ C hC
  obtain ⟨hA₁_mem, hdisj⟩ := Finset.mem_filter.mp hA₁
  obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA₁_mem
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨y, hy⟩ := hinter A (Finset.mem_filter.mp hAF).1 B₀ (Finset.mem_filter.mp hB₀).1
  rw [Finset.mem_inter] at hy
  have hyx : y ≠ x := fun h ↦ (Finset.mem_filter.mp hB₀).2 (h ▸ hy.2)
  have hyA₁ : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hy.1⟩
  have hyB₁ : y ∉ B₁ := Finset.disjoint_left.mp hdisj hyA₁
  exact ⟨y, Finset.mem_inter.mpr ⟨hyA₁, Finset.mem_sdiff.mpr ⟨hy.2, hyB₁⟩⟩⟩

private lemma isDualityWitness_lift_case3 {F G : Finset (Finset V)} {x : V}
    (hinter : AreMutuallyIntersecting F G) {B₁ : Finset V}
    (hB₁ : B₁ ∈ (G.filter (x ∈ ·)).image (·.erase x)) {Y : Finset V}
    (hY : IsDualityWitness
      (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁))
      ((G.filter (x ∉ ·)).image (· \ B₁)) Y) :
    IsDualityWitness F G (B₁ ∪ (Y \ insert x B₁)) := by
  obtain ⟨B_orig, hB_orig, rfl⟩ := Finset.mem_image.mp hB₁
  have hB_orig_G : B_orig ∈ G := (Finset.mem_filter.mp hB_orig).1
  have hx_not_in : x ∉ B_orig.erase x ∪ (Y \ insert x (B_orig.erase x)) := by
    simp only [Finset.mem_union, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      Finset.mem_sdiff, Finset.mem_insert, true_or, and_false, or_self, not_false_eq_true]
  refine ⟨fun A hA ↦ ?_, fun B hB hBsub ↦ ?_⟩
  · by_cases hxA : x ∈ A
    · by_cases hdisj : Disjoint (A.erase x) (B_orig.erase x)
      · have hmem : A.erase x ∈
            (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · (B_orig.erase x))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hA, hxA⟩),
            hdisj⟩
        obtain ⟨y, hy⟩ := hY.1 (A.erase x) hmem
        rw [Finset.mem_inter] at hy
        have hyx : y ≠ x := (Finset.mem_erase.mp hy.2).1
        have hyB : y ∉ B_orig.erase x := Finset.disjoint_left.mp hdisj hy.2
        refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ?_,
          (Finset.mem_erase.mp hy.2).2⟩⟩
        exact Finset.mem_sdiff.mpr ⟨hy.1, fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hyx rfl
          · exact hyB h'⟩
      · obtain ⟨y, hy⟩ := Finset.not_disjoint_iff.mp hdisj
        exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hy.2,
          (Finset.mem_erase.mp hy.1).2⟩⟩
    · obtain ⟨y, hy⟩ := hinter A hA B_orig hB_orig_G
      rw [Finset.mem_inter] at hy
      have hyx : y ≠ x := fun h ↦ hxA (h ▸ hy.1)
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, hy.2⟩), hy.1⟩⟩
  · by_cases hxB : x ∈ B
    · exact hx_not_in (hBsub hxB)
    · have hmem : B \ B_orig.erase x ∈ (G.filter (x ∉ ·)).image (· \ B_orig.erase x) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB, hxB⟩)
      apply hY.2 (B \ B_orig.erase x) hmem
      intro y hy
      obtain ⟨hyB, hyB₁⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_union.mp (hBsub hyB) with h1 | h2
      · exact False.elim (hyB₁ h1)
      · exact (Finset.mem_sdiff.mp h2).1

private lemma exists_case3_of_not_branch_in {F G : Finset (Finset V)} {x : V} {X : Finset V}
    (hX : IsDualityWitness F G X)
    (hno_in : ¬ IsDualityWitness (F.filter (x ∉ ·))
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)) X) :
    ∃ B₁ ∈ (G.filter (x ∈ ·)).image (·.erase x),
      IsDualityWitness
        (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁))
        ((G.filter (x ∉ ·)).image (· \ B₁)) X := by
  have hx : x ∉ X := fun hxX ↦ hno_in (isDualityWitness_branch_in_of_mem hxX hX)
  have htr0 : (F.filter (x ∉ ·)).IsTransversal X :=
    fun A hA ↦ hX.1 A (Finset.mem_filter.mp hA).1
  have hnot_ind : ¬ (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).IsIndepFamily X :=
    fun hind ↦ hno_in ⟨htr0, hind⟩
  rw [isIndepFamily_iff] at hnot_ind
  push Not at hnot_ind
  obtain ⟨B₁, hB₁_union, hB₁X⟩ := hnot_ind
  rcases Finset.mem_union.mp hB₁_union with hB0 | hB1
  · exact False.elim (hX.2 B₁ (Finset.mem_filter.mp hB0).1 hB₁X)
  · refine ⟨B₁, hB1, fun A₁ hA₁ ↦ ?_, fun C hC hCX ↦ ?_⟩
    · obtain ⟨hA₁_mem, _⟩ := Finset.mem_filter.mp hA₁
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA₁_mem
      obtain ⟨y, hy⟩ := hX.1 A (Finset.mem_filter.mp hAF).1
      rw [Finset.mem_inter] at hy
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy.1)
      exact ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨hyx, hy.2⟩⟩⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hC
      apply hX.2 B₀ (Finset.mem_filter.mp hB₀).1
      intro y hyB₀
      by_cases hyB₁ : y ∈ B₁
      · exact hB₁X hyB₁
      · exact hCX (Finset.mem_sdiff.mpr ⟨hyB₀, hyB₁⟩)

private lemma card_union_split_le (H : Finset (Finset V)) (x : V) :
    (H.filter (x ∉ ·) ∪ (H.filter (x ∈ ·)).image (·.erase x)).card ≤ H.card := by
  calc
    (H.filter (x ∉ ·) ∪ (H.filter (x ∈ ·)).image (·.erase x)).card
        ≤ (H.filter (x ∉ ·)).card + ((H.filter (x ∈ ·)).image (·.erase x)).card :=
      Finset.card_union_le _ _
    _ ≤ (H.filter (x ∉ ·)).card + (H.filter (x ∈ ·)).card :=
      Nat.add_le_add_left Finset.card_image_le _
    _ = H.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (x ∈ ·)

private lemma card_branch_in_lt {F G : Finset (Finset V)} {x : V}
    (hxF : 1 ≤ (F.filter (x ∈ ·)).card) (hGpos : 0 < G.card) :
    (F.filter (x ∉ ·)).card *
        (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card <
      F.card * G.card := by
  have hsum : (F.filter (x ∈ ·)).card + (F.filter (x ∉ ·)).card = F.card :=
    Finset.card_filter_add_card_filter_not (x ∈ ·)
  exact (Nat.mul_le_mul_left _ (card_union_split_le G x)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) hGpos)

private lemma card_branch_out_lt {F G : Finset (Finset V)} (hFpos : 0 < F.card) {x : V}
    (hxG : 1 ≤ (G.filter (x ∈ ·)).card) :
    (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x)).card *
        (G.filter (x ∉ ·)).card <
      F.card * G.card := by
  have hsum : (G.filter (x ∈ ·)).card + (G.filter (x ∉ ·)).card = G.card :=
    Finset.card_filter_add_card_filter_not (x ∈ ·)
  exact (Nat.mul_le_mul_right _ (card_union_split_le F x)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by omega) hFpos)

private lemma card_sub_case3_le_half {F G : Finset (Finset V)} {x : V}
    (hfreqF : 2 * (F.filter (x ∈ ·)).card < F.card) (B₁ : Finset V) :
    (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card *
        ((G.filter (x ∉ ·)).image (· \ B₁)).card ≤
      (F.card * G.card) / 2 := by
  have hF1 : (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card ≤
      (F.filter (x ∈ ·)).card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hG0 : ((G.filter (x ∉ ·)).image (· \ B₁)).card ≤ G.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hmul : 2 * ((((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card *
      ((G.filter (x ∉ ·)).image (· \ B₁)).card) ≤ F.card * G.card := by
    calc
      2 * ((((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card *
          ((G.filter (x ∉ ·)).image (· \ B₁)).card)
          ≤ 2 * ((F.filter (x ∈ ·)).card * G.card) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul hF1 hG0)
      _ = (2 * (F.filter (x ∈ ·)).card) * G.card := by ring
      _ ≤ F.card * G.card := Nat.mul_le_mul_right G.card (by omega)
  omega

private lemma card_sub_case3_lt {F G : Finset (Finset V)} (hF2 : 2 ≤ F.card)
    (hG2 : 2 ≤ G.card) {x : V} (hfreqF : 2 * (F.filter (x ∈ ·)).card < F.card)
    (B₁ : Finset V) :
    (((F.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card *
        ((G.filter (x ∉ ·)).image (· \ B₁)).card <
      F.card * G.card := by
  have h := card_sub_case3_le_half (G := G) hfreqF B₁
  have h4 : 4 ≤ F.card * G.card := Nat.mul_le_mul hF2 hG2
  omega

private lemma card_branch_in_le_half {F G : Finset (Finset V)} {x : V}
    (hfreq : 2 * (F.filter (x ∈ ·)).card ≥ F.card) :
    (F.filter (x ∉ ·)).card *
        (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card ≤
      (F.card * G.card) / 2 := by
  have hsum : (F.filter (x ∈ ·)).card + (F.filter (x ∉ ·)).card = F.card :=
    Finset.card_filter_add_card_filter_not (x ∈ ·)
  have hG_le := card_union_split_le G x
  have hmul : 2 * ((F.filter (x ∉ ·)).card *
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card) ≤ F.card * G.card := by
    calc
      2 * ((F.filter (x ∉ ·)).card *
          (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card)
          ≤ 2 * ((F.filter (x ∉ ·)).card * G.card) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hG_le)
      _ = (2 * (F.filter (x ∉ ·)).card) * G.card := by ring
      _ ≤ F.card * G.card := Nat.mul_le_mul_right G.card (by omega)
  omega

private lemma card_branch_out_le_half {F G : Finset (Finset V)} {x : V}
    (hfreq : 2 * (G.filter (x ∈ ·)).card ≥ G.card) :
    (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x)).card *
        (G.filter (x ∉ ·)).card ≤
      (F.card * G.card) / 2 := by
  rw [mul_comm F.card G.card, mul_comm]
  exact card_branch_in_le_half hfreq

private lemma card_branch_in_le_freq {F G : Finset (Finset V)} (hF2 : 2 ≤ F.card)
    (hG2 : 2 ≤ G.card) {x : V}
    (hfreq : Nat.clog 2 (F.card * G.card) * (F.filter (x ∈ ·)).card ≥ F.card) :
    (F.filter (x ∉ ·)).card *
        (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card ≤
      F.card * G.card -
        (F.card * G.card + Nat.clog 2 (F.card * G.card) - 1) /
          Nat.clog 2 (F.card * G.card) := by
  set v := F.card * G.card
  set k := Nat.clog 2 v
  set d := (F.filter (x ∈ ·)).card
  have hv4 : 4 ≤ v := Nat.mul_le_mul hF2 hG2
  have hk_pos : 0 < k := Nat.clog_pos (by omega) (by omega)
  have hsum : d + (F.filter (x ∉ ·)).card = F.card :=
    Finset.card_filter_add_card_filter_not (x ∈ ·)
  have hlhs : (F.filter (x ∉ ·)).card *
      (G.filter (x ∉ ·) ∪ (G.filter (x ∈ ·)).image (·.erase x)).card ≤ v - d * G.card := by
    have h1 : (F.filter (x ∉ ·)).card * G.card + d * G.card = v := by
      rw [← Nat.add_mul, add_comm, hsum]
    have h2 := Nat.mul_le_mul_left (F.filter (x ∉ ·)).card (card_union_split_le G x)
    omega
  have hq_le : (v + k - 1) / k ≤ d * G.card := by
    have hkd : v ≤ k * (d * G.card) := by
      calc
        v = F.card * G.card := rfl
        _ ≤ (k * d) * G.card := Nat.mul_le_mul_right G.card hfreq
        _ = k * (d * G.card) := by ring
    have hdiv := Nat.div_add_mod (v + k - 1) k
    have hlt : k * ((v + k - 1) / k) < k * (d * G.card + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  omega

private lemma card_branch_out_le_freq {F G : Finset (Finset V)} (hF2 : 2 ≤ F.card)
    (hG2 : 2 ≤ G.card) {x : V}
    (hfreq : Nat.clog 2 (F.card * G.card) * (G.filter (x ∈ ·)).card ≥ G.card) :
    (F.filter (x ∉ ·) ∪ (F.filter (x ∈ ·)).image (·.erase x)).card *
        (G.filter (x ∉ ·)).card ≤
      F.card * G.card -
        (F.card * G.card + Nat.clog 2 (F.card * G.card) - 1) /
          Nat.clog 2 (F.card * G.card) := by
  rw [mul_comm F.card G.card, mul_comm]
  exact card_branch_in_le_freq hG2 hF2 (by simpa [mul_comm F.card G.card] using hfreq)

private lemma mem_biUnion_id_iff_filter_pos {H : Finset (Finset V)} {x : V} :
    x ∈ H.biUnion id ↔ 1 ≤ (H.filter (x ∈ ·)).card := by
  rw [Finset.mem_biUnion, Finset.one_le_card, Finset.filter_nonempty_iff]
  simp [id]

private lemma card_branch_in_lt_of_minSets {F G : Finset (Finset V)} {x : V}
    (hFmin : F.minSets.card ≤ F.card) (hGmin : G.minSets.card ≤ G.card)
    (hG2 : 2 ≤ G.minSets.card) (hxF : 1 ≤ (F.minSets.filter (x ∈ ·)).card) :
    (F.minSets.filter (x ∉ ·)).card *
        (G.minSets.filter (x ∉ ·) ∪ (G.minSets.filter (x ∈ ·)).image (·.erase x)).card <
      F.card * G.card :=
  (card_branch_in_lt hxF (by omega)).trans_le (Nat.mul_le_mul hFmin hGmin)

private lemma card_branch_out_lt_of_minSets {F G : Finset (Finset V)} {x : V}
    (hFmin : F.minSets.card ≤ F.card) (hGmin : G.minSets.card ≤ G.card)
    (hF2 : 2 ≤ F.minSets.card) (hxG : 1 ≤ (G.minSets.filter (x ∈ ·)).card) :
    (F.minSets.filter (x ∉ ·) ∪ (F.minSets.filter (x ∈ ·)).image (·.erase x)).card *
        (G.minSets.filter (x ∉ ·)).card <
      F.card * G.card :=
  (card_branch_out_lt (by omega) hxG).trans_le (Nat.mul_le_mul hFmin hGmin)

private lemma card_sub_case3_F_lt_of_minSets {F G : Finset (Finset V)} {x : V}
    (hFmin : F.minSets.card ≤ F.card) (hGmin : G.minSets.card ≤ G.card)
    (hF2 : 2 ≤ F.minSets.card) (hG2 : 2 ≤ G.minSets.card)
    (hfreqF : 2 * (F.minSets.filter (x ∈ ·)).card < F.minSets.card) (B₁ : Finset V) :
    (((F.minSets.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · B₁)).card *
        ((G.minSets.filter (x ∉ ·)).image (· \ B₁)).card <
      F.card * G.card :=
  (card_sub_case3_lt hF2 hG2 hfreqF B₁).trans_le (Nat.mul_le_mul hFmin hGmin)

private lemma card_sub_case3_G_lt_of_minSets {F G : Finset (Finset V)} {x : V}
    (hFmin : F.minSets.card ≤ F.card) (hGmin : G.minSets.card ≤ G.card)
    (hF2 : 2 ≤ F.minSets.card) (hG2 : 2 ≤ G.minSets.card)
    (hfreqG : 2 * (G.minSets.filter (x ∈ ·)).card < G.minSets.card) (A₁ : Finset V) :
    (((G.minSets.filter (x ∈ ·)).image (·.erase x)).filter (Disjoint · A₁)).card *
        ((F.minSets.filter (x ∉ ·)).image (· \ A₁)).card <
      F.card * G.card := by
  have h2 : G.minSets.card * F.minSets.card ≤ F.card * G.card := by
    rw [mul_comm G.minSets.card F.minSets.card]
    exact Nat.mul_le_mul hFmin hGmin
  exact (card_sub_case3_lt hG2 hF2 hfreqG A₁).trans_le h2

private lemma fkFindWitness_base_empty_F {G : Finset (Finset V)}
    (hGne : ∅ ∉ G) : IsDualityWitness ∅ G ∅ :=
  ⟨fun _ hA ↦ False.elim (Finset.notMem_empty _ hA),
    fun _ hB hBsub ↦ hGne (Finset.subset_empty.mp hBsub ▸ hB)⟩

private lemma fkFindWitness_base_singleton_F {A₀ : Finset V} {G : Finset (Finset V)}
    (hGne : ∅ ∉ G) :
    (∃ u ∈ A₀, ({u} : Finset V) ∉ G) ↔ ∃ X : Finset V, IsDualityWitness {A₀} G X := by
  constructor
  · rintro ⟨u, huA₀, huG⟩
    refine ⟨{u}, fun A hA ↦ ?_, fun B hB hBu ↦ ?_⟩
    · rw [Finset.mem_singleton] at hA
      subst hA
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, huA₀⟩⟩
    · rcases Finset.subset_singleton_iff.mp hBu with rfl | rfl
      · exact hGne hB
      · exact huG hB
  · rintro ⟨X, htr, hind⟩
    obtain ⟨u, hu⟩ := htr A₀ (Finset.mem_singleton_self A₀)
    rw [Finset.mem_inter] at hu
    exact ⟨u, hu.2, fun hmem ↦ hind {u} hmem (Finset.singleton_subset_iff.mpr hu.1)⟩

private lemma fkFindWitness_base_singleton_G {B₀ : Finset V} {F : Finset (Finset V)}
    (hFne : ∅ ∉ F) :
    (∃ u ∈ B₀, ({u} : Finset V) ∉ F) ↔ ∃ X : Finset V, IsDualityWitness F {B₀} X := by
  constructor
  · rintro ⟨u, huB₀, huF⟩
    refine ⟨(F.biUnion id).erase u, fun A hA ↦ ?_, fun B hB hBsub ↦ ?_⟩
    · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hFne (h ▸ hA)
      have hnsub : ¬ A ⊆ {u} := by
        intro hsub
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
        · exact hFne hA
        · exact huF hA
      obtain ⟨y, hyA, hyu⟩ := Finset.not_subset.mp hnsub
      rw [Finset.mem_singleton] at hyu
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨hyu, Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩⟩, hyA⟩⟩
    · rw [Finset.mem_singleton] at hB
      subst hB
      exact (Finset.mem_erase.mp (hBsub huB₀)).1 rfl
  · rintro ⟨X, htr, hind⟩
    obtain ⟨u, huB₀, huX⟩ := Finset.not_subset.mp (hind B₀ (Finset.mem_singleton_self B₀))
    refine ⟨u, huB₀, fun huF ↦ ?_⟩
    obtain ⟨y, hy⟩ := htr {u} huF
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    exact huX (hy.2 ▸ hy.1)

private lemma fkFindWitness_base_union_diff_right {F G : Finset (Finset V)}
    (hG : IsAntichain (· ⊆ ·) (G : Set (Finset V)))
    (hinter : AreMutuallyIntersecting F G)
    {u : V} {B₀ : Finset V} (hB₀ : B₀ ∈ G) (huB₀ : u ∈ B₀) (huF : u ∉ F.biUnion id) :
    IsDualityWitness F G (B₀.erase u) := by
  refine ⟨fun A hA ↦ ?_, fun B hB hBsub ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hinter A hA B₀ hB₀
    rw [Finset.mem_inter] at hy
    have hyu : y ≠ u := fun h ↦ huF (Finset.mem_biUnion.mpr ⟨A, hA, h ▸ hy.1⟩)
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyu, hy.2⟩, hy.1⟩⟩
  · have hsub : B ⊆ B₀ := hBsub.trans (Finset.erase_subset u B₀)
    have hEq : B = B₀ := hG.eq hB hB₀ hsub
    exact (Finset.mem_erase.mp (hBsub (hEq ▸ huB₀))).1 rfl

end AlgorithmNoFintype

section AlgorithmMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def fkResolveBase (F' G' : Finset (Finset V)) : Option (Finset V) :=
  if ∅ ∈ F' ∨ ∅ ∈ G' then none
  else if F' = ∅ then some ∅
  else if G' = ∅ then some Finset.univ
  else if hF1 : F'.card = 1 then
    let A₀ := (Finset.card_eq_one.mp hF1).choose
    match A₀.toList.find? (fun u ↦ ({u} : Finset V) ∉ G') with
    | some u => some {u}
    | none => none
  else if hG1 : G'.card = 1 then
    let B₀ := (Finset.card_eq_one.mp hG1).choose
    match B₀.toList.find? (fun u ↦ ({u} : Finset V) ∉ F') with
    | some u => some ({u} : Finset V)ᶜ
    | none => none
  else
    match (G'.biUnion id \ F'.biUnion id).toList with
    | u :: _ =>
      match G'.toList.find? (fun B₀ ↦ u ∈ B₀) with
      | some B₀ => some (B₀.erase u)
      | none => none
    | [] =>
      match (F'.biUnion id \ G'.biUnion id).toList with
      | u :: _ =>
        match F'.toList.find? (fun A₀ ↦ u ∈ A₀) with
        | some A₀ => some (A₀.erase u)ᶜ
        | none => none
      | [] => none

private lemma fkResolveBase_sound {F' G' : Finset (Finset V)}
    (hF' : IsAntichain (· ⊆ ·) (F' : Set (Finset V)))
    (hG' : IsAntichain (· ⊆ ·) (G' : Set (Finset V)))
    (hinter : AreMutuallyIntersecting F' G') {X : Finset V}
    (hres : fkResolveBase F' G' = some X) :
    IsDualityWitness F' G' X := by
  rw [fkResolveBase] at hres
  by_cases h0 : ∅ ∈ F' ∨ ∅ ∈ G'
  · simp [h0] at hres
  simp only [h0, ↓reduceIte] at hres
  by_cases hFe : F' = ∅
  · simp only [hFe, ↓reduceIte, Option.some.injEq] at hres
    subst hFe
    rw [← hres]
    exact fkFindWitness_base_empty_F (fun h ↦ h0 (Or.inr h))
  simp only [hFe, ↓reduceIte] at hres
  by_cases hGe : G' = ∅
  · simp only [hGe, ↓reduceIte, Option.some.injEq] at hres
    subst hGe
    rw [← hres, isDualityWitness_iff_compl, compl_univ]
    exact fkFindWitness_base_empty_F (fun h ↦ h0 (Or.inl h))
  simp only [hGe, ↓reduceIte] at hres
  by_cases hF1 : F'.card = 1
  · simp only [hF1, ↓reduceDIte] at hres
    set A₀ := (Finset.card_eq_one.mp hF1).choose
    have hF'eq : F' = {A₀} := (Finset.card_eq_one.mp hF1).choose_spec
    cases hfind : A₀.toList.find? (fun u ↦ ({u} : Finset V) ∉ G') with
    | none =>
      rw [hfind] at hres
      simp at hres
    | some u =>
      rw [hfind] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      have hspec := List.find?_some hfind
      rw [decide_eq_true_iff] at hspec
      have hmem := Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
      rw [hF'eq]
      refine ⟨fun A hA ↦ ?_, fun B hB hBu ↦ ?_⟩
      · rw [Finset.mem_singleton] at hA
        subst hA
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hmem⟩⟩
      · rcases Finset.subset_singleton_iff.mp hBu with rfl | rfl
        · exact h0 (Or.inr hB)
        · exact hspec hB
  simp only [hF1, ↓reduceDIte] at hres
  by_cases hG1 : G'.card = 1
  · simp only [hG1, ↓reduceDIte] at hres
    set B₀ := (Finset.card_eq_one.mp hG1).choose
    have hG'eq : G' = {B₀} := (Finset.card_eq_one.mp hG1).choose_spec
    cases hfind : B₀.toList.find? (fun u ↦ ({u} : Finset V) ∉ F') with
    | none =>
      rw [hfind] at hres
      simp at hres
    | some u =>
      rw [hfind] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      have hspec := List.find?_some hfind
      rw [decide_eq_true_iff] at hspec
      have hmem := Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
      rw [hG'eq, isDualityWitness_iff_compl, compl_compl]
      refine ⟨fun B hB ↦ ?_, fun A hA hAu ↦ ?_⟩
      · rw [Finset.mem_singleton] at hB
        subst hB
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hmem⟩⟩
      · rcases Finset.subset_singleton_iff.mp hAu with rfl | rfl
        · exact h0 (Or.inl hA)
        · exact hspec hA
  simp only [hG1, ↓reduceDIte] at hres
  cases hlist1 : (G'.biUnion id \ F'.biUnion id).toList with
  | cons u rest =>
    rw [hlist1] at hres
    dsimp only at hres
    cases hfind : G'.toList.find? (fun B₀ ↦ u ∈ B₀) with
    | none =>
      rw [hfind] at hres
      simp at hres
    | some B₀ =>
      rw [hfind] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      have hu_mem : u ∈ G'.biUnion id \ F'.biUnion id :=
        Finset.mem_toList.mp (hlist1 ▸ List.mem_cons_self)
      rw [Finset.mem_sdiff] at hu_mem
      have hB₀G : B₀ ∈ G' := Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
      have huB₀ := List.find?_some hfind
      rw [decide_eq_true_iff] at huB₀
      exact fkFindWitness_base_union_diff_right hG' hinter hB₀G huB₀ hu_mem.2
  | nil =>
    rw [hlist1] at hres
    dsimp only at hres
    cases hlist2 : (F'.biUnion id \ G'.biUnion id).toList with
    | nil =>
      rw [hlist2] at hres
      simp at hres
    | cons u rest =>
      rw [hlist2] at hres
      dsimp only at hres
      cases hfind : F'.toList.find? (fun A₀ ↦ u ∈ A₀) with
      | none =>
        rw [hfind] at hres
        simp at hres
      | some A₀ =>
        rw [hfind] at hres
        simp only [Option.some.injEq] at hres
        subst hres
        have hu_mem : u ∈ F'.biUnion id \ G'.biUnion id :=
          Finset.mem_toList.mp (hlist2 ▸ List.mem_cons_self)
        rw [Finset.mem_sdiff] at hu_mem
        have hA₀F : A₀ ∈ F' := Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
        have huA₀ := List.find?_some hfind
        rw [decide_eq_true_iff] at huA₀
        rw [isDualityWitness_iff_compl, compl_compl]
        exact fkFindWitness_base_union_diff_right hF' hinter.symm hA₀F huA₀ hu_mem.2

private lemma fkResolveBase_complete {F' G' : Finset (Finset V)}
    (hbase : ∅ ∈ F' ∨ ∅ ∈ G' ∨ F' = ∅ ∨ G' = ∅ ∨ F'.card = 1 ∨ G'.card = 1 ∨
      F'.biUnion id ≠ G'.biUnion id)
    (hex : ∃ X : Finset V, IsDualityWitness F' G' X) :
    (fkResolveBase F' G').isSome := by
  rw [fkResolveBase]
  by_cases h0 : ∅ ∈ F' ∨ ∅ ∈ G'
  · obtain ⟨X, htr, hind⟩ := hex
    exfalso
    rcases h0 with h0F | h0G
    · obtain ⟨y, hy⟩ := htr ∅ h0F
      simp at hy
    · exact hind ∅ h0G (Finset.empty_subset X)
  simp only [h0, ↓reduceIte]
  have hFne : ∅ ∉ F' := fun h ↦ h0 (Or.inl h)
  have hGne : ∅ ∉ G' := fun h ↦ h0 (Or.inr h)
  by_cases hFe : F' = ∅
  · simp [hFe]
  simp only [hFe, ↓reduceIte]
  by_cases hGe : G' = ∅
  · simp [hGe]
  simp only [hGe, ↓reduceIte]
  by_cases hF1 : F'.card = 1
  · simp only [hF1, ↓reduceDIte]
    set A₀ := (Finset.card_eq_one.mp hF1).choose
    have hF'eq : F' = {A₀} := (Finset.card_eq_one.mp hF1).choose_spec
    rw [hF'eq] at hex
    obtain ⟨u, huA₀, huG⟩ := (fkFindWitness_base_singleton_F hGne).mpr hex
    have hne : A₀.toList.find? (fun v ↦ ({v} : Finset V) ∉ G') ≠ none := by
      intro hnone
      have hforall := List.find?_eq_none.mp hnone u (Finset.mem_toList.mpr huA₀)
      simp [huG] at hforall
    cases hfind : A₀.toList.find? (fun v ↦ ({v} : Finset V) ∉ G') with
    | none => exact False.elim (hne hfind)
    | some _ => simp
  simp only [hF1, ↓reduceDIte]
  by_cases hG1 : G'.card = 1
  · simp only [hG1, ↓reduceDIte]
    set B₀ := (Finset.card_eq_one.mp hG1).choose
    have hG'eq : G' = {B₀} := (Finset.card_eq_one.mp hG1).choose_spec
    rw [hG'eq] at hex
    obtain ⟨u, huB₀, huF⟩ := (fkFindWitness_base_singleton_G hFne).mpr hex
    have hne : B₀.toList.find? (fun v ↦ ({v} : Finset V) ∉ F') ≠ none := by
      intro hnone
      have hforall := List.find?_eq_none.mp hnone u (Finset.mem_toList.mpr huB₀)
      simp [huF] at hforall
    cases hfind : B₀.toList.find? (fun v ↦ ({v} : Finset V) ∉ F') with
    | none => exact False.elim (hne hfind)
    | some _ => simp
  simp only [hG1, ↓reduceDIte]
  have hne_bi : F'.biUnion id ≠ G'.biUnion id := by
    rcases hbase with h | h | h | h | h | h | h <;> tauto
  cases hlist1 : (G'.biUnion id \ F'.biUnion id).toList with
  | cons u rest =>
    dsimp only
    have hu_mem : u ∈ G'.biUnion id \ F'.biUnion id :=
      Finset.mem_toList.mp (hlist1 ▸ List.mem_cons_self)
    have huG : u ∈ G'.biUnion id := (Finset.mem_sdiff.mp hu_mem).1
    rw [Finset.mem_biUnion] at huG
    obtain ⟨B₀, hB₀G, huB₀⟩ := huG
    dsimp [id] at huB₀
    have hne : G'.toList.find? (fun B₀ ↦ u ∈ B₀) ≠ none := by
      intro hnone
      have hforall := List.find?_eq_none.mp hnone B₀ (Finset.mem_toList.mpr hB₀G)
      simp [huB₀] at hforall
    cases hfind : G'.toList.find? (fun B₀ ↦ u ∈ B₀) with
    | none => exact False.elim (hne hfind)
    | some _ => simp
  | nil =>
    dsimp only
    have hsub1 : G'.biUnion id ⊆ F'.biUnion id := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.toList_eq_nil]
      exact hlist1
    have hdiff_ne : (F'.biUnion id \ G'.biUnion id).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub2
      exact hne_bi (Finset.Subset.antisymm hsub2 hsub1)
    have hne_list : (F'.biUnion id \ G'.biUnion id).toList ≠ [] := by
      intro hnil
      rw [Finset.toList_eq_nil] at hnil
      simp [hnil] at hdiff_ne
    cases hlist2 : (F'.biUnion id \ G'.biUnion id).toList with
    | nil => exact False.elim (hne_list hlist2)
    | cons u rest =>
      dsimp only
      have hu_mem : u ∈ F'.biUnion id \ G'.biUnion id :=
        Finset.mem_toList.mp (hlist2 ▸ List.mem_cons_self)
      have huF : u ∈ F'.biUnion id := (Finset.mem_sdiff.mp hu_mem).1
      rw [Finset.mem_biUnion] at huF
      obtain ⟨A₀, hA₀F, huA₀⟩ := huF
      dsimp [id] at huA₀
      have hne : F'.toList.find? (fun A₀ ↦ u ∈ A₀) ≠ none := by
        intro hnone
        have hforall := List.find?_eq_none.mp hnone A₀ (Finset.mem_toList.mpr hA₀F)
        simp [huA₀] at hforall
      cases hfind : F'.toList.find? (fun A₀ ↦ u ∈ A₀) with
      | none => exact False.elim (hne hfind)
      | some _ => simp

/-- **Fredman--Khachiyan Algorithm B.** Given finite hypergraphs `F G : Finset (Finset V)`,
returns `(some X, calls)` with a duality witness `X` if one exists (assuming `F` and `G` are
mutually intersecting), or `(none, calls)` otherwise, using at most `fkBound (F.card * G.card)`
recursive calls. -/
noncomputable def fkFindWitness (F G : Finset (Finset V)) : Option (Finset V) × ℕ :=
  let F' := F.minSets
  let G' := G.minSets
  if _hbase : ∅ ∈ F' ∨ ∅ ∈ G' ∨ F' = ∅ ∨ G' = ∅ ∨ F'.card = 1 ∨ G'.card = 1 ∨
      F'.biUnion id ≠ G'.biUnion id then
    (fkResolveBase F' G', 1)
  else
    let k := Nat.clog 2 (F'.card * G'.card)
    match _hfind : (F'.biUnion id).toList.find?
        (fun x ↦ k * (F'.filter (x ∈ ·)).card ≥ F'.card ∨
          k * (G'.filter (x ∈ ·)).card ≥ G'.card) with
    | none => (some (findWitnessByExpectation F' G'), 1)
    | some x =>
      let F₀ := F'.filter (x ∉ ·)
      let F₁ := (F'.filter (x ∈ ·)).image (·.erase x)
      let G₀ := G'.filter (x ∉ ·)
      let G₁ := (G'.filter (x ∈ ·)).image (·.erase x)
      if _h2F : 2 * (F'.filter (x ∈ ·)).card ≥ F'.card then
        let r1 := fkFindWitness F₀ (G₀ ∪ G₁)
        match r1.1 with
        | some X₁ => (some (insert x X₁), 1 + r1.2)
        | none =>
          let r0 := fkFindWitness (F₀ ∪ F₁) G₀
          (r0.1.map (·.erase x), 1 + r1.2 + r0.2)
      else if _h2G : 2 * (G'.filter (x ∈ ·)).card ≥ G'.card then
        let r0 := fkFindWitness (F₀ ∪ F₁) G₀
        match r0.1 with
        | some X₀ => (some (X₀.erase x), 1 + r0.2)
        | none =>
          let r1 := fkFindWitness F₀ (G₀ ∪ G₁)
          (r1.1.map (insert x), 1 + r0.2 + r1.2)
      else if _hkF : k * (F'.filter (x ∈ ·)).card ≥ F'.card then
        let r1 := fkFindWitness F₀ (G₀ ∪ G₁)
        match r1.1 with
        | some X₁ => (some (insert x X₁), 1 + r1.2)
        | none =>
          let loop := fkLoopList
            (fun B₁ ↦
              let r := fkFindWitness (F₁.filter (Disjoint · B₁)) (G₀.image (· \ B₁))
              (r.1.map (fun Y ↦ B₁ ∪ (Y \ insert x B₁)), r.2))
            G₁.toList
          (loop.1, 1 + r1.2 + loop.2)
      else
        let r0 := fkFindWitness (F₀ ∪ F₁) G₀
        match r0.1 with
        | some X₀ => (some (X₀.erase x), 1 + r0.2)
        | none =>
          let loop := fkLoopList
            (fun A₁ ↦
              let r := fkFindWitness (G₁.filter (Disjoint · A₁)) (F₀.image (· \ A₁))
              (r.1.map (fun Y ↦ (A₁ ∪ (Y \ insert x A₁))ᶜ), r.2))
            F₁.toList
          (loop.1, 1 + r0.2 + loop.2)
termination_by F.card * G.card
decreasing_by
  all_goals
    push Not at _hbase
    have hFpos : 0 < F'.card := Finset.card_pos.mpr _hbase.2.2.1
    have hGpos : 0 < G'.card := Finset.card_pos.mpr _hbase.2.2.2.1
    have hFne1 : F'.card ≠ 1 := _hbase.2.2.2.2.1
    have hGne1 : G'.card ≠ 1 := _hbase.2.2.2.2.2.1
    have hF2 : 2 ≤ F.minSets.card := by change 2 ≤ F'.card; omega
    have hG2 : 2 ≤ G.minSets.card := by change 2 ≤ G'.card; omega
    have hFmin : F.minSets.card ≤ F.card := card_minSets_le F
    have hGmin : G.minSets.card ≤ G.card := card_minSets_le G
    have hx_mem : x ∈ F'.biUnion id := Finset.mem_toList.mp (List.mem_of_find?_eq_some _hfind)
    have hxF : 1 ≤ (F.minSets.filter (x ∈ ·)).card := mem_biUnion_id_iff_filter_pos.mp hx_mem
    have hxG : 1 ≤ (G.minSets.filter (x ∈ ·)).card :=
      mem_biUnion_id_iff_filter_pos.mp (_hbase.2.2.2.2.2.2 ▸ hx_mem)
  · exact card_branch_in_lt_of_minSets hFmin hGmin hG2 hxF
  · exact card_branch_out_lt_of_minSets hFmin hGmin hF2 hxG
  · exact card_branch_out_lt_of_minSets hFmin hGmin hF2 hxG
  · exact card_branch_in_lt_of_minSets hFmin hGmin hG2 hxF
  · exact card_branch_in_lt_of_minSets hFmin hGmin hG2 hxF
  · exact card_sub_case3_F_lt_of_minSets hFmin hGmin hF2 hG2
      (by change ¬ 2 * (F.minSets.filter (x ∈ ·)).card ≥ F.minSets.card at _h2F; omega) _
  · exact card_branch_out_lt_of_minSets hFmin hGmin hF2 hxG
  · exact card_sub_case3_G_lt_of_minSets hFmin hGmin hF2 hG2
      (by change ¬ 2 * (G.minSets.filter (x ∈ ·)).card ≥ G.minSets.card at _h2G; omega) _

private lemma fkFindWitness_spec_aux :
    ∀ v : ℕ, ∀ F G : Finset (Finset V), F.card * G.card ≤ v → AreMutuallyIntersecting F G →
      (∀ X, (fkFindWitness F G).1 = some X → IsDualityWitness F G X) ∧
      ((∃ X, IsDualityWitness F G X) → (fkFindWitness F G).1.isSome) ∧
      (fkFindWitness F G).2 ≤ fkBound (F.card * G.card) := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro F G hv hinter
    rw [fkFindWitness]
    dsimp only
    set F' := F.minSets
    set G' := G.minSets
    have hF'anti : IsAntichain (· ⊆ ·) (F' : Set (Finset V)) := isAntichain_minSets F
    have hG'anti : IsAntichain (· ⊆ ·) (G' : Set (Finset V)) := isAntichain_minSets G
    have hinter' : AreMutuallyIntersecting F' G' := areMutuallyIntersecting_minSets hinter
    have hFmin : F'.card ≤ F.card := card_minSets_le F
    have hGmin : G'.card ≤ G.card := card_minSets_le G
    have hv' : F'.card * G'.card ≤ F.card * G.card := Nat.mul_le_mul hFmin hGmin
    by_cases hbase : ∅ ∈ F' ∨ ∅ ∈ G' ∨ F' = ∅ ∨ G' = ∅ ∨ F'.card = 1 ∨ G'.card = 1 ∨
        F'.biUnion id ≠ G'.biUnion id
    · simp only [hbase, ↓reduceDIte]
      refine ⟨fun X hX ↦ ?_, fun ⟨X, hX⟩ ↦ ?_, one_le_fkBound (F.card * G.card)⟩
      · exact isDualityWitness_minSets_iff.mp (fkResolveBase_sound hF'anti hG'anti hinter' hX)
      · exact fkResolveBase_complete hbase ⟨X, isDualityWitness_minSets_iff.mpr hX⟩
    · simp only [hbase, ↓reduceDIte]
      push Not at hbase
      rcases hbase with ⟨hFne, hGne, hFe, hGe, hFne1, hGne1, hbiEq⟩
      have hFpos : 0 < F'.card := Finset.card_pos.mpr hFe
      have hGpos : 0 < G'.card := Finset.card_pos.mpr hGe
      have hF2 : 2 ≤ F'.card := by omega
      have hG2 : 2 ≤ G'.card := by omega
      have hv4 : 4 ≤ F'.card * G'.card := Nat.mul_le_mul hF2 hG2
      let k := Nat.clog 2 (F'.card * G'.card)
      cases hfind : (F'.biUnion id).toList.find?
          (fun x ↦ k * (F'.filter (x ∈ ·)).card ≥ F'.card ∨
            k * (G'.filter (x ∈ ·)).card ≥ G'.card) with
      | none =>
        dsimp only
        have hnofreq : ∀ x : V,
            k * (F'.filter (x ∈ ·)).card < F'.card ∧
            k * (G'.filter (x ∈ ·)).card < G'.card := by
          intro x
          by_cases hxF : x ∈ F'.biUnion id
          · have hno := List.find?_eq_none.mp hfind x (Finset.mem_toList.mpr hxF)
            simp only [decide_eq_true_eq, not_or, not_le] at hno
            exact hno
          · have hfx0 : (F'.filter (x ∈ ·)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun A hA hxA ↦ hxF (Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩)
            have hxG : x ∉ G'.biUnion id := hbiEq ▸ hxF
            have hgx0 : (G'.filter (x ∈ ·)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun B hB hxB ↦ hxG (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩)
            simp only [hfx0, hgx0, mul_zero]
            exact ⟨hFpos, hGpos⟩
        have hW : IsDualityWitness F' G' (findWitnessByExpectation F' G') :=
          findWitnessByExpectation_spec
            (badWeight_empty_univ_lt_of_no_frequent hinter' hF2 hG2 hFne hGne hnofreq)
        refine ⟨fun X hX ↦ ?_, fun _ ↦ by simp, one_le_fkBound _⟩
        simp only [Option.some.injEq] at hX
        subst hX
        exact isDualityWitness_minSets_iff.mp hW
      | some x =>
        dsimp only
        have hx_mem : x ∈ F'.biUnion id :=
          Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
        have hfreq_some := List.find?_some hfind
        rw [decide_eq_true_iff] at hfreq_some
        have hxF_pos : 1 ≤ (F'.filter (x ∈ ·)).card := mem_biUnion_id_iff_filter_pos.mp hx_mem
        have hxG_pos : 1 ≤ (G'.filter (x ∈ ·)).card :=
          mem_biUnion_id_iff_filter_pos.mp (hbiEq ▸ hx_mem)
        set F₀ := F'.filter (x ∉ ·)
        set F₁ := (F'.filter (x ∈ ·)).image (·.erase x)
        set G₀ := G'.filter (x ∉ ·)
        set G₁ := (G'.filter (x ∈ ·)).image (·.erase x)
        have hinter_in : AreMutuallyIntersecting F₀ (G₀ ∪ G₁) :=
          areMutuallyIntersecting_branch_in hinter'
        have hinter_out : AreMutuallyIntersecting (F₀ ∪ F₁) G₀ :=
          areMutuallyIntersecting_branch_out hinter'
        have hvol_in_lt : F₀.card * (G₀ ∪ G₁).card < F'.card * G'.card :=
          card_branch_in_lt hxF_pos hGpos
        have hvol_out_lt : (F₀ ∪ F₁).card * G₀.card < F'.card * G'.card :=
          card_branch_out_lt hFpos hxG_pos
        have ih_in := ih (F₀.card * (G₀ ∪ G₁).card) (by omega) F₀ (G₀ ∪ G₁) le_rfl hinter_in
        have ih_out := ih ((F₀ ∪ F₁).card * G₀.card) (by omega) (F₀ ∪ F₁) G₀ le_rfl hinter_out
        by_cases h2F : 2 * (F'.filter (x ∈ ·)).card ≥ F'.card
        · simp only [h2F, ↓reduceDIte]
          have hvol_in_half : F₀.card * (G₀ ∪ G₁).card ≤ (F'.card * G'.card) / 2 :=
            card_branch_in_le_half h2F
          have hvol_out_pred : (F₀ ∪ F₁).card * G₀.card ≤ F'.card * G'.card - 1 := by omega
          cases hr1 : (fkFindWitness F₀ (G₀ ∪ G₁)).1 with
          | some X₁ =>
            dsimp only
            refine ⟨fun X hX ↦ ?_, fun _ ↦ by simp, ?_⟩
            · simp only [Option.some.injEq] at hX
              subst hX
              exact isDualityWitness_minSets_iff.mp
                (isDualityWitness_insert_of_branch_in (ih_in.1 X₁ hr1))
            · have hb_in := ih_in.2.2.trans (fkBound_mono hvol_in_half)
              have hrec := fkBound_rec_case_half hv4
              have h1 := one_le_fkBound (F'.card * G'.card - 1)
              exact (by omega : 1 + (fkFindWitness F₀ (G₀ ∪ G₁)).2 ≤
                fkBound (F'.card * G'.card)).trans (fkBound_mono hv')
          | none =>
            dsimp only
            refine ⟨fun X hX ↦ ?_, fun ⟨X, hX⟩ ↦ ?_, ?_⟩
            · rw [Option.map_eq_some_iff] at hX
              obtain ⟨X₀, hX₀, rfl⟩ := hX
              exact isDualityWitness_minSets_iff.mp
                (isDualityWitness_erase_of_branch_out (ih_out.1 X₀ hX₀))
            · have hX' := isDualityWitness_minSets_iff.mpr hX
              have hnot_x : x ∉ X := by
                intro hxX
                have hsome := ih_in.2.1 ⟨X, isDualityWitness_branch_in_of_mem hxX hX'⟩
                rw [hr1] at hsome
                simp at hsome
              simpa using ih_out.2.1 ⟨X, isDualityWitness_branch_out_of_notMem hnot_x hX'⟩
            · have hb_in := ih_in.2.2.trans (fkBound_mono hvol_in_half)
              have hb_out := ih_out.2.2.trans (fkBound_mono hvol_out_pred)
              have hrec := fkBound_rec_case_half hv4
              exact (by omega : 1 + (fkFindWitness F₀ (G₀ ∪ G₁)).2 +
                (fkFindWitness (F₀ ∪ F₁) G₀).2 ≤ fkBound (F'.card * G'.card)).trans
                (fkBound_mono hv')
        · simp only [h2F, ↓reduceDIte]
          by_cases h2G : 2 * (G'.filter (x ∈ ·)).card ≥ G'.card
          · simp only [h2G, ↓reduceDIte]
            have hvol_out_half : (F₀ ∪ F₁).card * G₀.card ≤ (F'.card * G'.card) / 2 :=
              card_branch_out_le_half h2G
            have hvol_in_pred : F₀.card * (G₀ ∪ G₁).card ≤ F'.card * G'.card - 1 := by omega
            cases hr0 : (fkFindWitness (F₀ ∪ F₁) G₀).1 with
            | some X₀ =>
              dsimp only
              refine ⟨fun X hX ↦ ?_, fun _ ↦ by simp, ?_⟩
              · simp only [Option.some.injEq] at hX
                subst hX
                exact isDualityWitness_minSets_iff.mp
                  (isDualityWitness_erase_of_branch_out (ih_out.1 X₀ hr0))
              · have hb_out := ih_out.2.2.trans (fkBound_mono hvol_out_half)
                have hrec := fkBound_rec_case_half hv4
                have h1 := one_le_fkBound (F'.card * G'.card - 1)
                exact (by omega : 1 + (fkFindWitness (F₀ ∪ F₁) G₀).2 ≤
                  fkBound (F'.card * G'.card)).trans (fkBound_mono hv')
            | none =>
              dsimp only
              refine ⟨fun X hX ↦ ?_, fun ⟨X, hX⟩ ↦ ?_, ?_⟩
              · rw [Option.map_eq_some_iff] at hX
                obtain ⟨X₁, hX₁, rfl⟩ := hX
                exact isDualityWitness_minSets_iff.mp
                  (isDualityWitness_insert_of_branch_in (ih_in.1 X₁ hX₁))
              · have hX' := isDualityWitness_minSets_iff.mpr hX
                have hxX : x ∈ X := by
                  by_contra hnot_x
                  have hsome := ih_out.2.1 ⟨X, isDualityWitness_branch_out_of_notMem hnot_x hX'⟩
                  rw [hr0] at hsome
                  simp at hsome
                simpa using ih_in.2.1 ⟨X, isDualityWitness_branch_in_of_mem hxX hX'⟩
              · have hb_out := ih_out.2.2.trans (fkBound_mono hvol_out_half)
                have hb_in := ih_in.2.2.trans (fkBound_mono hvol_in_pred)
                have hrec := fkBound_rec_case_half hv4
                exact (by omega : 1 + (fkFindWitness (F₀ ∪ F₁) G₀).2 +
                  (fkFindWitness F₀ (G₀ ∪ G₁)).2 ≤ fkBound (F'.card * G'.card)).trans
                  (fkBound_mono hv')
          · simp only [h2G, ↓reduceDIte]
            by_cases hkF :
                Nat.clog 2 (F'.card * G'.card) * (F'.filter (x ∈ ·)).card ≥ F'.card
            · simp only [hkF, ↓reduceDIte]
              have hvol_in_freq : F₀.card * (G₀ ∪ G₁).card ≤
                  F'.card * G'.card - (F'.card * G'.card + k - 1) / k :=
                card_branch_in_le_freq hF2 hG2 hkF
              have hrec : 1 + fkBound (F'.card * G'.card - (F'.card * G'.card + k - 1) / k) +
                  F'.card * G'.card * fkBound (F'.card * G'.card / 2) ≤
                  fkBound (F'.card * G'.card) :=
                fkBound_rec_case_freq hv4
              cases hr1 : (fkFindWitness F₀ (G₀ ∪ G₁)).1 with
              | some X₁ =>
                dsimp only
                refine ⟨fun X hX ↦ ?_, fun _ ↦ by simp, ?_⟩
                · simp only [Option.some.injEq] at hX
                  subst hX
                  exact isDualityWitness_minSets_iff.mp
                    (isDualityWitness_insert_of_branch_in (ih_in.1 X₁ hr1))
                · have hb_in := ih_in.2.2.trans (fkBound_mono hvol_in_freq)
                  exact (by omega : 1 + (fkFindWitness F₀ (G₀ ∪ G₁)).2 ≤
                    fkBound (F'.card * G'.card)).trans (fkBound_mono hv')
              | none =>
                dsimp only
                let step := fun B₁ : Finset V ↦
                  let r := fkFindWitness (F₁.filter (Disjoint · B₁)) (G₀.image (· \ B₁))
                  (r.1.map (fun Y ↦ B₁ ∪ (Y \ insert x B₁)), r.2)
                have h2F_lt : 2 * (F'.filter (x ∈ ·)).card < F'.card := by omega
                have hstep_sound : ∀ B₁ : Finset V, ∀ Y, (step B₁).1 = some Y →
                    B₁ ∈ G₁ → IsDualityWitness F' G' Y := by
                  intro B₁ Y hY hB₁
                  dsimp only [step] at hY
                  rw [Option.map_eq_some_iff] at hY
                  obtain ⟨Z, hZ, rfl⟩ := hY
                  have hsub_lt : (F₁.filter (Disjoint · B₁)).card *
                      (G₀.image (· \ B₁)).card < F'.card * G'.card :=
                    card_sub_case3_lt (x := x) hF2 hG2 h2F_lt B₁
                  have ih_sub := ih _ (by omega) (F₁.filter (Disjoint · B₁))
                    (G₀.image (· \ B₁)) le_rfl
                    (areMutuallyIntersecting_sub_case3 hinter' (B₁ := B₁))
                  exact isDualityWitness_lift_case3 hinter' hB₁ (ih_sub.1 Z hZ)
                have hG1_len : G₁.toList.length ≤ F'.card * G'.card := by
                  rw [Finset.length_toList]
                  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
                    (Nat.le_mul_of_pos_left _ hFpos)
                refine ⟨fun X hX ↦ ?_, fun ⟨X, hX⟩ ↦ ?_, ?_⟩
                · obtain ⟨B₁, hB₁_list, hPB₁⟩ := fkLoopList_sound step
                    (fun B₁ Y ↦ B₁ ∈ G₁ → IsDualityWitness F' G' Y)
                    hstep_sound G₁.toList X hX
                  exact isDualityWitness_minSets_iff.mp
                    (hPB₁ (Finset.mem_toList.mp hB₁_list))
                · have hX' := isDualityWitness_minSets_iff.mpr hX
                  have hno_in : ¬ IsDualityWitness F₀ (G₀ ∪ G₁) X := by
                    intro hXin
                    have hsome := ih_in.2.1 ⟨X, hXin⟩
                    rw [hr1] at hsome
                    simp at hsome
                  obtain ⟨B₁, hB₁, hXB₁⟩ := exists_case3_of_not_branch_in hX' hno_in
                  refine fkLoopList_complete step
                    (fun B ↦ ∃ Z, IsDualityWitness (F₁.filter (Disjoint · B))
                      (G₀.image (· \ B)) Z)
                    (fun B ⟨Z, hZ⟩ ↦ ?_) G₁.toList ⟨B₁, Finset.mem_toList.mpr hB₁, X, hXB₁⟩
                  have hsub_lt : (F₁.filter (Disjoint · B)).card *
                      (G₀.image (· \ B)).card < F'.card * G'.card :=
                    card_sub_case3_lt (x := x) hF2 hG2 h2F_lt B
                  have ih_sub := ih _ (by omega) (F₁.filter (Disjoint · B))
                    (G₀.image (· \ B)) le_rfl
                    (areMutuallyIntersecting_sub_case3 hinter' (B₁ := B))
                  dsimp only [step]
                  simpa using ih_sub.2.1 ⟨Z, hZ⟩
                · have hb_in := ih_in.2.2.trans (fkBound_mono hvol_in_freq)
                  have hb_step : ∀ B₁ ∈ G₁.toList,
                      (step B₁).2 ≤ fkBound (F'.card * G'.card / 2) := by
                    intro B₁ _
                    have hsub_le : (F₁.filter (Disjoint · B₁)).card *
                        (G₀.image (· \ B₁)).card ≤ F'.card * G'.card / 2 :=
                      card_sub_case3_le_half (G := G') (x := x) h2F_lt B₁
                    have hsub_lt : (F₁.filter (Disjoint · B₁)).card *
                        (G₀.image (· \ B₁)).card < F'.card * G'.card :=
                      card_sub_case3_lt (x := x) hF2 hG2 h2F_lt B₁
                    have ih_sub := ih _ (by omega) (F₁.filter (Disjoint · B₁))
                      (G₀.image (· \ B₁)) le_rfl
                      (areMutuallyIntersecting_sub_case3 hinter' (B₁ := B₁))
                    exact ih_sub.2.2.trans (fkBound_mono hsub_le)
                  have hb_loop_v :=
                    (fkLoopList_snd_le step (fkBound (F'.card * G'.card / 2))
                      G₁.toList hb_step).trans (Nat.mul_le_mul_right _ hG1_len)
                  exact (by omega : 1 + (fkFindWitness F₀ (G₀ ∪ G₁)).2 +
                    (fkLoopList step G₁.toList).2 ≤ fkBound (F'.card * G'.card)).trans
                    (fkBound_mono hv')
            · simp only [hkF, ↓reduceDIte]
              have hkG : k * (G'.filter (x ∈ ·)).card ≥ G'.card := by
                rcases hfreq_some with h | h
                · exact False.elim (hkF h)
                · exact h
              have hvol_out_freq : (F₀ ∪ F₁).card * G₀.card ≤
                  F'.card * G'.card - (F'.card * G'.card + k - 1) / k :=
                card_branch_out_le_freq hF2 hG2 hkG
              have hrec : 1 + fkBound (F'.card * G'.card - (F'.card * G'.card + k - 1) / k) +
                  F'.card * G'.card * fkBound (F'.card * G'.card / 2) ≤
                  fkBound (F'.card * G'.card) :=
                fkBound_rec_case_freq hv4
              cases hr0 : (fkFindWitness (F₀ ∪ F₁) G₀).1 with
              | some X₀ =>
                dsimp only
                refine ⟨fun X hX ↦ ?_, fun _ ↦ by simp, ?_⟩
                · simp only [Option.some.injEq] at hX
                  subst hX
                  exact isDualityWitness_minSets_iff.mp
                    (isDualityWitness_erase_of_branch_out (ih_out.1 X₀ hr0))
                · have hb_out := ih_out.2.2.trans (fkBound_mono hvol_out_freq)
                  exact (by omega : 1 + (fkFindWitness (F₀ ∪ F₁) G₀).2 ≤
                    fkBound (F'.card * G'.card)).trans (fkBound_mono hv')
              | none =>
                dsimp only
                let step := fun A₁ : Finset V ↦
                  let r := fkFindWitness (G₁.filter (Disjoint · A₁)) (F₀.image (· \ A₁))
                  (r.1.map (fun Y ↦ (A₁ ∪ (Y \ insert x A₁))ᶜ), r.2)
                have h2G_lt : 2 * (G'.filter (x ∈ ·)).card < G'.card := by omega
                have hF1_len : F₁.toList.length ≤ F'.card * G'.card := by
                  rw [Finset.length_toList]
                  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
                    (Nat.le_mul_of_pos_right _ hGpos)
                refine ⟨fun X hX ↦ ?_, fun ⟨X, hX⟩ ↦ ?_, ?_⟩
                · obtain ⟨A₁, hA₁_list, hPA₁⟩ := fkLoopList_sound step
                    (fun A₁ Y ↦ A₁ ∈ F₁ → IsDualityWitness F' G' Y)
                    (fun A₁ Y hY hA₁ ↦ by
                      dsimp only [step] at hY
                      rw [Option.map_eq_some_iff] at hY
                      obtain ⟨Z, hZ, rfl⟩ := hY
                      have hsub_lt : (G₁.filter (Disjoint · A₁)).card *
                          (F₀.image (· \ A₁)).card < F'.card * G'.card := by
                        have h := card_sub_case3_lt (F := G') (G := F') (x := x)
                          hG2 hF2 h2G_lt A₁
                        rwa [mul_comm G'.card F'.card] at h
                      have ih_sub := ih _ (by omega) (G₁.filter (Disjoint · A₁))
                        (F₀.image (· \ A₁)) le_rfl
                        (areMutuallyIntersecting_sub_case3 hinter'.symm (B₁ := A₁))
                      have hW := isDualityWitness_lift_case3 hinter'.symm hA₁ (ih_sub.1 Z hZ)
                      exact isDualityWitness_iff_compl.mpr
                        (by simpa only [compl_compl] using hW))
                    F₁.toList X hX
                  exact isDualityWitness_minSets_iff.mp
                    (hPA₁ (Finset.mem_toList.mp hA₁_list))
                · have hX' := isDualityWitness_minSets_iff.mpr hX
                  have hno_out : ¬ IsDualityWitness (F₀ ∪ F₁) G₀ X := by
                    intro hXout
                    have hsome := ih_out.2.1 ⟨X, hXout⟩
                    rw [hr0] at hsome
                    simp at hsome
                  have hXc : IsDualityWitness G' F' Xᶜ := isDualityWitness_iff_compl.mp hX'
                  have hno_in : ¬ IsDualityWitness G₀ (F₀ ∪ F₁) Xᶜ := by
                    intro hXcin
                    exact hno_out (isDualityWitness_iff_compl.mpr
                      (by simpa only [compl_compl] using hXcin))
                  obtain ⟨A₁, hA₁, hXcA₁⟩ := exists_case3_of_not_branch_in hXc hno_in
                  refine fkLoopList_complete step
                    (fun A ↦ ∃ Z, IsDualityWitness (G₁.filter (Disjoint · A))
                      (F₀.image (· \ A)) Z)
                    (fun A ⟨Z, hZ⟩ ↦ ?_) F₁.toList ⟨A₁, Finset.mem_toList.mpr hA₁, Xᶜ, hXcA₁⟩
                  have hsub_lt : (G₁.filter (Disjoint · A)).card *
                      (F₀.image (· \ A)).card < F'.card * G'.card := by
                    have h := card_sub_case3_lt (F := G') (G := F') (x := x) hG2 hF2 h2G_lt A
                    rwa [mul_comm G'.card F'.card] at h
                  have ih_sub := ih _ (by omega) (G₁.filter (Disjoint · A))
                    (F₀.image (· \ A)) le_rfl
                    (areMutuallyIntersecting_sub_case3 hinter'.symm (B₁ := A))
                  dsimp only [step]
                  simpa using ih_sub.2.1 ⟨Z, hZ⟩
                · have hb_out := ih_out.2.2.trans (fkBound_mono hvol_out_freq)
                  have hb_step : ∀ A₁ ∈ F₁.toList,
                      (step A₁).2 ≤ fkBound (F'.card * G'.card / 2) := by
                    intro A₁ _
                    have hsub_le : (G₁.filter (Disjoint · A₁)).card *
                        (F₀.image (· \ A₁)).card ≤ F'.card * G'.card / 2 := by
                      have h := card_sub_case3_le_half (F := G') (G := F') (x := x) h2G_lt A₁
                      rwa [mul_comm G'.card F'.card] at h
                    have hsub_lt : (G₁.filter (Disjoint · A₁)).card *
                        (F₀.image (· \ A₁)).card < F'.card * G'.card := by
                      have h := card_sub_case3_lt (F := G') (G := F') (x := x) hG2 hF2 h2G_lt A₁
                      rwa [mul_comm G'.card F'.card] at h
                    have ih_sub := ih _ (by omega) (G₁.filter (Disjoint · A₁))
                      (F₀.image (· \ A₁)) le_rfl
                      (areMutuallyIntersecting_sub_case3 hinter'.symm (B₁ := A₁))
                    exact ih_sub.2.2.trans (fkBound_mono hsub_le)
                  have hb_loop_v :=
                    (fkLoopList_snd_le step (fkBound (F'.card * G'.card / 2))
                      F₁.toList hb_step).trans (Nat.mul_le_mul_right _ hF1_len)
                  exact (by omega : 1 + (fkFindWitness (F₀ ∪ F₁) G₀).2 +
                    (fkLoopList step F₁.toList).2 ≤ fkBound (F'.card * G'.card)).trans
                    (fkBound_mono hv')

/-- Soundness of Fredman--Khachiyan Algorithm B: for mutually intersecting `F` and `G`, any
returned `some X` is a valid duality witness for `(F, G)`. -/
theorem fkFindWitness_sound {F G : Finset (Finset V)} (hinter : AreMutuallyIntersecting F G)
    {X : Finset V} (hX : (fkFindWitness F G).1 = some X) :
    IsDualityWitness F G X :=
  (fkFindWitness_spec_aux (F.card * G.card) F G le_rfl hinter).1 X hX

/-- Soundness and completeness of Fredman--Khachiyan Algorithm B: for mutually intersecting `F`
and `G`, `fkFindWitness F G` returns `some` witness if and only if a duality witness exists. -/
theorem fkFindWitness_isSome_iff {F G : Finset (Finset V)}
    (hinter : AreMutuallyIntersecting F G) :
    (fkFindWitness F G).1.isSome ↔ ∃ X : Finset V, IsDualityWitness F G X := by
  constructor
  · intro hsome
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨X, fkFindWitness_sound hinter hX⟩
  · exact (fkFindWitness_spec_aux (F.card * G.card) F G le_rfl hinter).2.1

/-- Quasi-polynomial call-count bound for Fredman--Khachiyan Algorithm B: whenever `F` and `G`
are mutually intersecting, `fkFindWitness F G` makes at most `fkBound (F.card * G.card)` recursive
calls. -/
theorem fkFindWitness_calls_le {F G : Finset (Finset V)} (hinter : AreMutuallyIntersecting F G) :
    (fkFindWitness F G).2 ≤ fkBound (F.card * G.card) :=
  (fkFindWitness_spec_aux (F.card * G.card) F G le_rfl hinter).2.2

private noncomputable def fkDualizeAux (H G : Finset (Finset V)) (fuel : ℕ) :
    Finset (Finset V) × ℕ :=
  match fuel with
  | 0 => (G, 0)
  | n + 1 =>
    let res := fkFindWitness H G
    match res.1 with
    | none => (G, res.2)
    | some X =>
      let T := shrinkTransversal H X
      let tail := fkDualizeAux H (insert T G) n
      (tail.1, res.2 + tail.2)

private lemma fkDualizeAux_spec (H : Finset (Finset V)) :
    ∀ (fuel : ℕ) (G : Finset (Finset V)),
      G ⊆ H.transversalDual → H.transversalDual.card ≤ G.card + fuel →
      (fkDualizeAux H G fuel).1 = H.transversalDual ∧
      (fkDualizeAux H G fuel).2 ≤
        (H.transversalDual.card - G.card + 1) * fkBound (H.card * H.transversalDual.card)
  | 0, G, hG, hfuel => by
    have hEq : G = H.transversalDual := Finset.eq_of_subset_of_card_le hG (by omega)
    simp [fkDualizeAux, hEq]
  | n + 1, G, hG, hfuel => by
    dsimp only [fkDualizeAux]
    have hinter : AreMutuallyIntersecting H G :=
      areMutuallyIntersecting_of_subset_transversalDual hG
    have hcalls : (fkFindWitness H G).2 ≤ fkBound (H.card * H.transversalDual.card) :=
      (fkFindWitness_calls_le hinter).trans
        (fkBound_mono (Nat.mul_le_mul_left H.card (Finset.card_le_card hG)))
    cases hres : (fkFindWitness H G).1 with
    | none =>
      dsimp only
      have hno : ¬ ∃ X : Finset V, IsDualityWitness H G X := by
        intro hex
        have hsome := (fkFindWitness_isSome_iff hinter).mpr hex
        rw [hres] at hsome
        simp at hsome
      refine ⟨(eq_transversalDual_iff_not_exists_isDualityWitness hG).mpr hno, ?_⟩
      exact hcalls.trans (Nat.le_mul_of_pos_left _ (by omega))
    | some X =>
      dsimp only
      set T := shrinkTransversal H X
      have hW : IsDualityWitness H G X := fkFindWitness_sound hinter hres
      have hG' : insert T G ⊆ H.transversalDual :=
        Finset.insert_subset (shrinkTransversal_mem_transversalDual hW.1) hG
      have hcard' : (insert T G).card = G.card + 1 :=
        Finset.card_insert_of_notMem (shrinkTransversal_notMem_of_isIndep hW)
      have hlt_card : G.card < H.transversalDual.card := by
        have hle := Finset.card_le_card hG'
        omega
      have ih := fkDualizeAux_spec H n (insert T G) hG' (by omega)
      refine ⟨ih.1, ?_⟩
      have hsub_eq : H.transversalDual.card - (insert T G).card + 1 =
          H.transversalDual.card - G.card := by omega
      calc
        (fkFindWitness H G).2 + (fkDualizeAux H (insert T G) n).2
            ≤ fkBound (H.card * H.transversalDual.card) +
                (H.transversalDual.card - G.card) *
                  fkBound (H.card * H.transversalDual.card) := by
              rw [← hsub_eq]
              exact Nat.add_le_add hcalls ih.2
        _ = (H.transversalDual.card - G.card + 1) *
              fkBound (H.card * H.transversalDual.card) := by ring

/-- Full Fredman--Khachiyan hypergraph dualization procedure: starting from `∅`, iteratively
discovers duality witnesses via `fkFindWitness` and shrinks them to minimal transversals via
`shrinkTransversal`, returning `(H.transversalDual, totalCalls)`. -/
noncomputable def fkDualize (H : Finset (Finset V)) : Finset (Finset V) × ℕ :=
  fkDualizeAux H ∅ (2 ^ Fintype.card V)

private lemma fkDualize_def (H : Finset (Finset V)) :
    fkDualize H = fkDualizeAux H ∅ (2 ^ Fintype.card V) := by rfl

/-- Correctness of `fkDualize`: the computed family equals `H.transversalDual`. -/
@[simp]
theorem fkDualize_fst (H : Finset (Finset V)) :
    (fkDualize H).1 = H.transversalDual := by
  rw [fkDualize_def]
  refine (fkDualizeAux_spec H (2 ^ Fintype.card V) ∅ (Finset.empty_subset _) ?_).1
  simpa using Finset.card_le_univ H.transversalDual

/-- Total call-count bound for `fkDualize`: computing `H.transversalDual` takes at most
`(H.transversalDual.card + 1) * fkBound (H.card * H.transversalDual.card)` calls to
`fkFindWitness`. -/
theorem fkDualize_calls_le (H : Finset (Finset V)) :
    (fkDualize H).2 ≤
      (H.transversalDual.card + 1) * fkBound (H.card * H.transversalDual.card) := by
  rw [fkDualize_def]
  have h := (fkDualizeAux_spec H (2 ^ Fintype.card V) ∅ (Finset.empty_subset _)
    (by simpa using Finset.card_le_univ H.transversalDual)).2
  simpa using h

/-- Quasi-polynomial enumeration of inclusion-maximal independent sets `H.maxIndepFamily` via
dualization of `H` and complementation (`Hᵈᶜ = MaxInd(H)`). -/
noncomputable def fkMaxIndep (H : Finset (Finset V)) : Finset (Finset V) × ℕ :=
  let res := fkDualize H
  (res.1.complFamily, res.2)

/-- Definitional unfolding of `Finset.fkMaxIndep`. -/
lemma fkMaxIndep_def (H : Finset (Finset V)) :
    fkMaxIndep H = ((fkDualize H).1.complFamily, (fkDualize H).2) := by rfl

/-- Correctness of `fkMaxIndep`: the computed family equals `H.maxIndepFamily`. -/
@[simp]
theorem fkMaxIndep_fst (H : Finset (Finset V)) :
    (fkMaxIndep H).1 = H.maxIndepFamily := by
  rw [fkMaxIndep_def, fkDualize_fst, transversalDual_complFamily_eq_maxIndepFamily]

/-- Call-count projection of `fkMaxIndep`. -/
@[simp]
theorem fkMaxIndep_snd (H : Finset (Finset V)) :
    (fkMaxIndep H).2 = (fkDualize H).2 := by
  rw [fkMaxIndep_def]

/-- Total call-count bound for `fkMaxIndep`: computing `H.maxIndepFamily` takes at most
`(H.maxIndepFamily.card + 1) * fkBound (H.card * H.maxIndepFamily.card)` calls to
`fkFindWitness`. -/
theorem fkMaxIndep_calls_le (H : Finset (Finset V)) :
    (fkMaxIndep H).2 ≤
      (H.maxIndepFamily.card + 1) * fkBound (H.card * H.maxIndepFamily.card) := by
  rw [fkMaxIndep_snd, ← transversalDual_complFamily_eq_maxIndepFamily, card_complFamily]
  exact fkDualize_calls_le H

end AlgorithmMain

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` dualization witness on `Fin 3`: `fkDualize` on `{{0, 1}, {1, 2}}`
computes `{{1}, {0, 2}}`. -/
theorem fkDualize_sperner_pair_fin_three :
    (fkDualize ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3)))).1 = {{1}, {0, 2}} := by
  rw [fkDualize_fst, transversalDual_sperner_pair_fin_three]

/-- Concrete negative `[Nontrivial]` witness on `Fin 3`: `fkFindWitness` returns `none` on the
complete dual pair `({{0, 1}, {1, 2}}, {{1}, {0, 2}})`. -/
theorem fkFindWitness_sperner_pair_fin_three_none :
    (fkFindWitness ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) {{1}, {0, 2}}).1 = none := by
  let F : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  let G : Finset (Finset (Fin 3)) := {{1}, {0, 2}}
  have hG : G ⊆ F.transversalDual := by
    rw [transversalDual_sperner_pair_fin_three]
  have hinter : AreMutuallyIntersecting F G :=
    areMutuallyIntersecting_of_subset_transversalDual hG
  have hno : ¬ ∃ X : Finset (Fin 3), IsDualityWitness F G X := by
    rw [← eq_transversalDual_iff_not_exists_isDualityWitness hG,
      transversalDual_sperner_pair_fin_three]
  have hnot_some : ¬ (fkFindWitness F G).1.isSome := by
    rw [fkFindWitness_isSome_iff hinter]
    exact hno
  cases h : (fkFindWitness F G).1 with
  | none => rfl
  | some X =>
    exfalso
    apply hnot_some
    simp [h]

/-- Concrete positive `[Nontrivial]` witness on `Fin 3`: `fkFindWitness` returns `some` witness on
the incomplete pair `({{0, 1}, {1, 2}}, {{1}})`, and shrinking it produces `{0, 2}`. -/
theorem fkFindWitness_non_dual_pair_fin_three_isSome :
    (fkFindWitness ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) {{1}}).1.isSome := by
  let F : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  let G : Finset (Finset (Fin 3)) := {{1}}
  have hG : G ⊆ F.transversalDual := by
    rw [transversalDual_sperner_pair_fin_three]
    dsimp [G]
    simp
  have hinter : AreMutuallyIntersecting F G :=
    areMutuallyIntersecting_of_subset_transversalDual hG
  rw [fkFindWitness_isSome_iff hinter]
  refine ⟨{0, 2}, ?_, ?_⟩
  · have hmem : ({0, 2} : Finset (Fin 3)) ∈ F.transversalDual := by
      rw [transversalDual_sperner_pair_fin_three]
      simp
    exact (mem_transversalDual_iff.mp hmem).1
  · intro B hB hBsub
    dsimp [G] at hB
    rw [Finset.mem_singleton] at hB
    subst hB
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hBsub (by simp)
    simp at h1

end ConcreteWitnesses

end Finset
