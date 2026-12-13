/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.GoodSubset
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Cover.BoundFour
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic

/-!
# Vertex Data for the Covering Family of a Good Subset

This file builds the vertex data required by `algCh_four_of_data` for a good subset `J`.

* A vertex `ie e` of the triangle through an edge `e` inside `J` is non-cyclic, with `{x, y}` the
  ends of `e`.
* An isolated edge of `G - J` with an end that has one neighbour in `J` is covered at that end.
  Otherwise it is covered at the end of the first kind, if there is one.
* The remaining isolated edges `i₁ i₂` of `G - J` have both ends with at least two neighbours in
  `J`. Each end `p` gets a neighbour `u p ∈ J` (the covering edge goes on `p (u p)`), chosen by
  Hall's theorem so that every vertex of `J` with a private neighbour, all of whose other
  neighbours are such ends, sees an end `p` with `u p ≠ j`. Then either both ends are non-cyclic
  and carry an extra path, or only `i₁` is.

Besides `E` having no loops and `J` being good, one more hypothesis is needed: no `j ∈ J` with
a private neighbour has `bigOut E J j = {p}` for an end `p` of an isolated edge of `G - J`.

## Main results

* `algCh_four_of_isGood`: if `E` has no loops, `J` is good, `edgesJ1 E J` is algebraically
  `(1,5)`-choosable and the hypothesis above holds, then `E` is algebraically `(1,5)`-choosable.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 5
  (Lemma 9).
-/

public section

open Finset

namespace PaperLib.ZhuOneFive

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {J : Finset V}

/-- A vertex of `J` with a private neighbour has a neighbour outside `J` with at least two
neighbours in `J`. -/
private theorem one_le_card_bigOut (hJ : IsGood E J) {j : V} (hj : j ∈ J)
    (hp : (privN E J j).Nonempty) : 1 ≤ (bigOut E J j).card := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨hiJ, hji, hiN⟩ := mem_privN.mp hi
  have h2 : 2 ≤ (nOut E J j).card := by
    rcases hJ.no_iso j hj i hiJ (by rw [Sym2.eq_swap]; exact hji) with h | h
    · rw [hiN, card_singleton] at h; omega
    · exact h
  have hsub : (nOut E J j).filter (fun o ↦ ¬ 2 ≤ (nJ E J o).card) ⊆ privN E J j := by
    intro o ho
    obtain ⟨ho, ho2⟩ := mem_filter.mp ho
    obtain ⟨hoJ, hjo⟩ := mem_nOut.mp ho
    have hjN : j ∈ nJ E J o := mem_nJ.mpr ⟨hj, by rw [Sym2.eq_swap]; exact hjo⟩
    exact mem_privN.mpr ⟨hoJ, hjo, eq_singleton_iff_unique_mem.mpr
      ⟨hjN, fun z hz ↦ card_le_one.mp (by omega) z hz j hjN⟩⟩
  have := card_filter_add_card_filter_not (s := nOut E J j) (fun o ↦ 2 ≤ (nJ E J o).card)
  have := card_le_card hsub
  have := hJ.priv j hj
  rw [bigOut_def]
  omega

/-- Hall's theorem for the needy vertices of `J`: one of two chosen neighbours `u p` in `J`
of every `p` with two of them, such that each needy `j ∈ J` has some `p` with `u p ≠ j`. -/
private theorem exists_hall_choice (o1 o2 : V → V) (Pset : Finset V)
    (ho : ∀ p, 2 ≤ (nJ E J p).card → o1 p ∈ nJ E J p ∧ o2 p ∈ nJ E J p ∧ o1 p ≠ o2 p)
    (hN2' : ∀ j ∈ J, (privN E J j).Nonempty → bigOut E J j ⊆ Pset → 2 ≤ (bigOut E J j).card)
    (hPs2 : ∀ p ∈ Pset, 2 ≤ (nJ E J p).card) :
    ∃ u : V → V, (∀ p ∈ Pset, u p ∈ nJ E J p) ∧ ∀ j ∈ J, (privN E J j).Nonempty →
      bigOut E J j ⊆ Pset → ∃ p ∈ bigOut E J j, u p ≠ j := by
  set N : Finset V := J.filter fun j ↦ (privN E J j).Nonempty ∧ bigOut E J j ⊆ Pset ∧
      ∀ p ∈ bigOut E J j, j = o1 p ∨ j = o2 p
  have hNm : ∀ j, j ∈ N ↔ j ∈ J ∧ (privN E J j).Nonempty ∧
      bigOut E J j ⊆ Pset ∧ ∀ p ∈ bigOut E J j, j = o1 p ∨ j = o2 p := fun _ ↦ mem_filter
  have hN2 : ∀ j ∈ N, 2 ≤ (bigOut E J j).card := fun j hj ↦ by
    obtain ⟨hjJ, hpr, hsub, -⟩ := (hNm j).mp hj
    exact hN2' j hjJ hpr hsub
  have hall : ∀ s : Finset N, s.card ≤ (s.biUnion fun j ↦ bigOut E J j.val).card := by
    intro s
    have key := card_mul_le_card_mul (fun (j : N) (p : V) ↦ p ∈ bigOut E J j.val)
      (s := s) (t := s.biUnion fun j ↦ bigOut E J j.val) (m := 2) (n := 2) ?_ ?_
    · omega
    · intro j hj
      refine (hN2 j.val j.property).trans (card_le_card fun p hp ↦ ?_)
      simp only [mem_bipartiteAbove, mem_biUnion]
      exact ⟨⟨j, hj, hp⟩, hp⟩
    · intro p _
      calc (s.bipartiteBelow (fun (j : N) (p : V) ↦ p ∈ bigOut E J j.val) p).card
          ≤ ({o1 p, o2 p} : Finset V).card := by
            refine card_le_card_of_injOn (fun j : N ↦ j.val) (fun j hj ↦ ?_)
              (fun a _ b _ h ↦ Subtype.ext h)
            have hj' := mem_coe.mp hj
            simp only [mem_bipartiteBelow] at hj'
            rw [mem_coe, mem_insert, mem_singleton]
            exact ((hNm _).mp j.property).right.right.right p hj'.right
        _ ≤ 2 := card_le_two
  obtain ⟨w, hwinj, hw⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective fun j : N ↦ bigOut E J j.val).mp hall
  have hu : ∀ p, ∃ v : V, (v = o1 p ∨ v = o2 p) ∧ ∀ j : N, w j = p → v ≠ j.val := by
    intro p
    by_cases h : ∃ j : N, w j = p
    · obtain ⟨j, rfl⟩ := h
      have h2 := (mem_bigOut.mp (hw j)).right
      obtain ⟨-, -, hne⟩ := ho (w j) h2
      by_cases h1 : j.val = o1 (w j)
      · refine ⟨o2 (w j), Or.inr rfl, fun j' hj' ↦ ?_⟩
        rw [hwinj hj', h1]; exact hne.symm
      · refine ⟨o1 (w j), Or.inl rfl, fun j' hj' ↦ ?_⟩
        rw [hwinj hj']; exact Ne.symm h1
    · push Not at h
      exact ⟨o1 p, Or.inl rfl, fun j hj ↦ absurd hj (h j)⟩
  choose u hu using hu
  refine ⟨u, fun p hp ↦ ?_, fun j hj hpr hsub ↦ ?_⟩
  · have := ho p (hPs2 p hp)
    rcases (hu p).left with h | h <;> rw [h]
    · exact this.left
    · exact this.right.left
  · by_cases hjN : j ∈ N
    · exact ⟨w ⟨j, hjN⟩, hw ⟨j, hjN⟩, (hu _).right ⟨j, hjN⟩ rfl⟩
    · have h : ¬ ∀ p ∈ bigOut E J j, j = o1 p ∨ j = o2 p := fun h ↦
        hjN ((hNm j).mpr ⟨hj, hpr, hsub, h⟩)
      push Not at h
      obtain ⟨p, hp, h1, h2⟩ := h
      refine ⟨p, hp, ?_⟩
      rcases (hu p).left with h | h <;> rw [h]
      · exact Ne.symm h1
      · exact Ne.symm h2

/-- The ends of a covered isolated edge `e` of `G - J` lie in `Pset` and `eOf` sends them to `e`;
a vertex of `Pset` has two neighbours in `J`. -/
private theorem cover_Pset_spec {T Pset : Finset V} {kC : Sym2 V → Prop} {ga gb : Sym2 V → V}
    {eOf : V → Sym2 V}
    (hmem : ∀ {e : Sym2 V} {v : V}, v ∈ e → v = ga e ∨ v = gb e)
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (hPm : ∀ i, i ∈ Pset ↔ ∃ e ∈ edgesJ2 E J, i ∈ e ∧ kC e)
    (heOf : ∀ i ∈ Pset, eOf i ∈ edgesJ2 E J ∧ i ∈ eOf i ∧ kC (eOf i)) :
    (∀ e ∈ edgesJ2 E J, kC e → ∀ v ∈ e, v ∈ Pset ∧ eOf v = e) ∧
      ∀ i ∈ Pset, 2 ≤ (nJ E J i).card := by
  refine ⟨fun e he hk v hv ↦ ?_, fun i hi ↦ ?_⟩
  · have hvP : v ∈ Pset := (hPm v).mpr ⟨e, he, hv, hk⟩
    exact ⟨hvP, edgesJ2_eq_of_mem (heOf v hvP).left he (heOf v hvP).right.left hv⟩
  · obtain ⟨-, hie, hk⟩ := heOf i hi
    obtain ⟨hka, hkb, -, -⟩ := (hkC _).mp hk
    rcases hmem hie with h | h
    · rw [h]; exact hka
    · rw [h]; exact hkb

/-- A vertex of `J` with a private neighbour whose big outer neighbours all lie in `Pset` has
at least two of them. -/
private theorem cover_two_le_bigOut {Pset : Finset V} {kC : Sym2 V → Prop} {eOf : V → Sym2 V}
    (hJ : IsGood E J)
    (hspec : ∀ j ∈ J, (privN E J j).Nonempty → ∀ p, bigOut E J j = {p} →
      ∀ e ∈ edgesJ2 E J, p ∉ e)
    (heOf : ∀ i ∈ Pset, eOf i ∈ edgesJ2 E J ∧ i ∈ eOf i ∧ kC (eOf i)) :
    ∀ j ∈ J, (privN E J j).Nonempty → bigOut E J j ⊆ Pset → 2 ≤ (bigOut E J j).card := by
  intro j hjJ hpr hsub
  have h1 := one_le_card_bigOut hJ hjJ hpr
  by_contra hlt
  obtain ⟨p, hp⟩ := card_eq_one.mp (by omega : (bigOut E J j).card = 1)
  obtain ⟨he, hpe, -⟩ := heOf p (hsub (hp ▸ mem_singleton_self p))
  exact hspec j hjJ hpr p hp _ he hpe

/-- The `J`-neighbours `y₁ e` and `y₂ e` used at the ends of a covered isolated edge `e`. -/
private theorem cover_exists_y12 {T : Finset V} {kC cfg : Sym2 V → Prop} {ga gb : Sym2 V → V}
    {u : V → V}
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (hcfg : ∀ e, cfg e ↔ ∃ a ∈ nJ E J (ga e),
      a ≠ u (ga e) ∧ ∃ b ∈ nJ E J (gb e), b ≠ u (gb e) ∧ a ≠ b) :
    ∀ e, ∃ a b : V, e ∈ edgesJ2 E J → kC e →
      a ∈ nJ E J (ga e) ∧ a ≠ u (ga e) ∧
      (cfg e → b ∈ nJ E J (gb e) ∧ b ≠ u (gb e) ∧ a ≠ b) ∧
      (¬ cfg e → a ∈ nJ E J (gb e)) := by
  intro e
  by_cases hek : e ∈ edgesJ2 E J ∧ kC e
  swap
  · exact ⟨ga e, ga e, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hek⟩
  obtain ⟨hka, hkb, -, -⟩ := (hkC e).mp hek.right
  by_cases hc : cfg e
  · obtain ⟨a, ha, hau, b, hb, hbu, hab⟩ := (hcfg e).mp hc
    exact ⟨a, b, fun _ _ ↦ ⟨ha, hau, fun _ ↦ ⟨hb, hbu, hab⟩, fun h ↦ absurd hc h⟩⟩
  · obtain ⟨a, ha, hau⟩ := exists_mem_ne (by omega : 1 < (nJ E J (ga e)).card) (u (ga e))
    obtain ⟨b, hb, hbu⟩ := exists_mem_ne (by omega : 1 < (nJ E J (gb e)).card) (u (gb e))
    have hba : b = a := by
      by_contra h
      exact hc ((hcfg e).mpr ⟨a, ha, hau, b, hb, hbu, Ne.symm h⟩)
    exact ⟨a, a, fun _ _ ↦ ⟨ha, hau, fun h ↦ absurd h hc, fun _ ↦ hba ▸ hb⟩⟩

omit [DecidableEq V] in
/-- The cover pair `(x i, y i)`: the triangle data on `T`, else `u i` and `y₁` or `y₂` of the
isolated edge of `i`. -/
private theorem cover_exists_xy (T : Finset V) (ga gb : Sym2 V → V) (gOf eOf : V → Sym2 V)
    (u : V → V) (y1 y2 : Sym2 V → V) :
    ∀ i, ∃ a b : V, (i ∈ T → a = gb (gOf i) ∧ b = ga (gOf i)) ∧
      (i ∉ T → a = u i ∧ (i = ga (eOf i) → b = y1 (eOf i)) ∧
        (i ≠ ga (eOf i) → b = y2 (eOf i))) := by
  classical
  intro i
  by_cases hT : i ∈ T
  · exact ⟨_, _, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd hT h⟩
  · by_cases h1 : i = ga (eOf i)
    · exact ⟨u i, y1 (eOf i), fun h ↦ absurd h hT,
        fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun h ↦ absurd h1 h⟩⟩
    · exact ⟨u i, y2 (eOf i), fun h ↦ absurd h hT,
        fun _ ↦ ⟨rfl, fun h ↦ absurd h h1, fun _ ↦ rfl⟩⟩

/-- The cover data at the two ends of a covered isolated edge `e`. -/
private theorem cover_ends_spec {T Pset NC : Finset V} {kC cfg : Sym2 V → Prop}
    {ga gb : Sym2 V → V} {gOf eOf : V → Sym2 V} {u x y : V → V} {y1 y2 : Sym2 V → V}
    (hga_mem : ∀ e, ga e ∈ e) (hgb_mem : ∀ e, gb e ∈ e)
    (habne : ∀ e ∈ E, ga e ≠ gb e) (h2E : ∀ e ∈ edgesJ2 E J, e ∈ E)
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (heOf_eq : ∀ e ∈ edgesJ2 E J, kC e → ∀ v ∈ e, v ∈ Pset ∧ eOf v = e)
    (hNCm : ∀ i, i ∈ NC ↔ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))))
    (hxy : ∀ i, (i ∈ T → x i = gb (gOf i) ∧ y i = ga (gOf i)) ∧
      (i ∉ T → x i = u i ∧ (i = ga (eOf i) → y i = y1 (eOf i)) ∧
        (i ≠ ga (eOf i) → y i = y2 (eOf i)))) :
    ∀ e ∈ edgesJ2 E J, kC e →
        (ga e ∈ Pset ∧ ga e ∈ NC ∧ x (ga e) = u (ga e) ∧ y (ga e) = y1 e) ∧
        (gb e ∈ Pset ∧ (gb e ∈ NC ↔ cfg e) ∧ x (gb e) = u (gb e) ∧ y (gb e) = y2 e) := by
  intro e he hk
  obtain ⟨hPa, hEa⟩ := heOf_eq e he hk (ga e) (hga_mem e)
  obtain ⟨hPb, hEb⟩ := heOf_eq e he hk (gb e) (hgb_mem e)
  obtain ⟨-, -, hTa, hTb⟩ := (hkC e).mp hk
  have hne := habne e (h2E e he)
  obtain ⟨hxa, hya, -⟩ := (hxy (ga e)).right hTa
  obtain ⟨hxb, -, hyb⟩ := (hxy (gb e)).right hTb
  rw [hEa] at hya
  rw [hEb] at hyb
  refine ⟨⟨hPa, (hNCm _).mpr (Or.inr ⟨hPa, Or.inl (by rw [hEa])⟩), hxa, hya rfl⟩,
    ⟨hPb, ⟨fun h ↦ ?_, fun h ↦ (hNCm _).mpr (Or.inr ⟨hPb, Or.inr (by rw [hEb]; exact h)⟩)⟩,
      hxb, hyb (Ne.symm hne)⟩⟩
  rcases (hNCm _).mp h with h | ⟨-, h⟩
  · exact absurd h hTb
  · rw [hEb] at h
    rcases h with h | h
    · exact absurd h.symm hne
    · exact h

/-- Every vertex of `NC` lies outside `J`, and its cover pair is two distinct `J`-neighbours. -/
private theorem cover_NC_spec {T Pset NC : Finset V} {kC cfg : Sym2 V → Prop}
    {ga gb ie : Sym2 V → V} {eOf : V → Sym2 V} {u x y : V → V} {y1 y2 : Sym2 V → V}
    (hmem : ∀ {e : Sym2 V} {v : V}, v ∈ e → v = ga e ∨ v = gb e)
    (hga_mem : ∀ e, ga e ∈ e) (hgb_mem : ∀ e, gb e ∈ e)
    (habne : ∀ e ∈ E, ga e ≠ gb e) (h2E : ∀ e ∈ edgesJ2 E J, e ∈ E)
    (h2J : ∀ e ∈ edgesJ2 E J, ∀ v ∈ e, v ∉ J)
    (hie : ∀ e ∈ edgesJ4 E J, ie e ∉ J ∧ ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E J w = ∅)
    (hTm : ∀ i, i ∈ T ↔ ∃ g ∈ edgesJ4 E J, ie g = i)
    (heOf : ∀ i ∈ Pset, eOf i ∈ edgesJ2 E J ∧ i ∈ eOf i ∧ kC (eOf i))
    (hu_nJ : ∀ p ∈ Pset, u p ∈ nJ E J p)
    (hy12 : ∀ e, e ∈ edgesJ2 E J → kC e → y1 e ∈ nJ E J (ga e) ∧ y1 e ≠ u (ga e) ∧
      (cfg e → y2 e ∈ nJ E J (gb e) ∧ y2 e ≠ u (gb e) ∧ y1 e ≠ y2 e) ∧
      (¬ cfg e → y1 e ∈ nJ E J (gb e)))
    (hNCm : ∀ i, i ∈ NC ↔ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))))
    (hxT : ∀ g ∈ edgesJ4 E J, x (ie g) = gb g ∧ y (ie g) = ga g)
    (hE2f : ∀ e ∈ edgesJ2 E J, kC e →
        (ga e ∈ Pset ∧ ga e ∈ NC ∧ x (ga e) = u (ga e) ∧ y (ga e) = y1 e) ∧
        (gb e ∈ Pset ∧ (gb e ∈ NC ↔ cfg e) ∧ x (gb e) = u (gb e) ∧ y (gb e) = y2 e)) :
    ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i := by
  intro i hi
  rcases (hNCm i).mp hi with hT | ⟨hP, hcond⟩
  · obtain ⟨g, hg, rfl⟩ := (hTm i).mp hT
    obtain ⟨hx, hy⟩ := hxT g hg
    rw [hx, hy]
    have hg4 := mem_edgesJ4.mp hg
    exact ⟨(hie g hg).left, mem_nJ.mpr
        ⟨hg4.right _ (hgb_mem g), ((hie g hg).right _ (hgb_mem g)).left⟩,
      mem_nJ.mpr ⟨hg4.right _ (hga_mem g), ((hie g hg).right _ (hga_mem g)).left⟩,
      (habne g hg4.left).symm⟩
  · obtain ⟨he, hie', hk⟩ := heOf i hP
    generalize eOf i = e at he hie' hk hcond
    obtain ⟨⟨hPa, -, hxa, hya⟩, ⟨hPb, -, hxb, hyb⟩⟩ := hE2f e he hk
    obtain ⟨h1a, h1u, h1b, -⟩ := hy12 e he hk
    rcases hmem hie' with rfl | rfl
    · rw [hxa, hya]
      exact ⟨h2J e he _ (hga_mem e), hu_nJ _ hPa, h1a, Ne.symm h1u⟩
    · have hc : cfg e := hcond.resolve_left fun h ↦ habne e (h2E e he) h.symm
      obtain ⟨h2b, h2u, -⟩ := h1b hc
      rw [hxb, hyb]
      exact ⟨h2J e he _ (hgb_mem e), hu_nJ _ hPb, h2b, Ne.symm h2u⟩

/-- An end `i` and a `J`-neighbour `j` of every isolated edge of `G - J`, with `i ∈ NC` and
`j = x i` when `i` has two `J`-neighbours. -/
private theorem cover_exists_ij {T Pset NC : Finset V} {kC cfg : Sym2 V → Prop}
    {ga gb : Sym2 V → V} {eOf : V → Sym2 V} {u x y : V → V} {y1 y2 : Sym2 V → V}
    (hJ : IsGood E J)
    (hga_mem : ∀ e, ga e ∈ e) (hgb_mem : ∀ e, gb e ∈ e)
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (hNCm : ∀ i, i ∈ NC ↔ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))))
    (hE2f : ∀ e ∈ edgesJ2 E J, kC e →
        (ga e ∈ Pset ∧ ga e ∈ NC ∧ x (ga e) = u (ga e) ∧ y (ga e) = y1 e) ∧
        (gb e ∈ Pset ∧ (gb e ∈ NC ↔ cfg e) ∧ x (gb e) = u (gb e) ∧ y (gb e) = y2 e))
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i) :
    ∀ e, ∃ i j : V, e ∈ edgesJ2 E J →
      i ∈ e ∧ j ∈ nJ E J i ∧ (2 ≤ (nJ E J i).card → i ∈ NC ∧ j = x i) := by
  have hpick : ∀ e ∈ edgesJ2 E J, ∃ i ∈ e, 2 ≤ (nJ E J i).card → i ∈ NC := by
    intro e he
    by_cases ha : 2 ≤ (nJ E J (ga e)).card
    swap
    · exact ⟨ga e, hga_mem e, fun h ↦ absurd h ha⟩
    by_cases hb : 2 ≤ (nJ E J (gb e)).card
    swap
    · exact ⟨gb e, hgb_mem e, fun h ↦ absurd h hb⟩
    by_cases hTa : ga e ∈ T
    · exact ⟨ga e, hga_mem e, fun _ ↦ (hNCm _).mpr (Or.inl hTa)⟩
    by_cases hTb : gb e ∈ T
    · exact ⟨gb e, hgb_mem e, fun _ ↦ (hNCm _).mpr (Or.inl hTb)⟩
    exact ⟨ga e, hga_mem e, fun _ ↦ (hE2f e he ((hkC e).mpr ⟨ha, hb, hTa, hTb⟩)).left.right.left⟩
  intro e
  by_cases he : e ∈ edgesJ2 E J
  swap
  · exact ⟨ga e, ga e, fun h ↦ absurd h he⟩
  obtain ⟨i, hi, hiNC⟩ := hpick e he
  by_cases h2 : 2 ≤ (nJ E J i).card
  · exact ⟨i, x i, fun _ ↦ ⟨hi, (hNC i (hiNC h2)).right.left, fun _ ↦ ⟨hiNC h2, rfl⟩⟩⟩
  · obtain ⟨j, hj⟩ := hJ.cover₂ e he i hi
    exact ⟨i, j, fun _ ↦ ⟨hi, hj, fun h ↦ absurd h h2⟩⟩

/-- The extra paths: the covered isolated edges in the first configuration. -/
private theorem cover_P₂_spec {T Pset NC : Finset V} {kC cfg : Sym2 V → Prop}
    {ga gb ie : Sym2 V → V} {u x y : V → V} {y1 y2 : Sym2 V → V}
    {P₂ : Finset (Sym2 V)} (hab : ∀ e, s(ga e, gb e) = e)
    (hTm : ∀ i, i ∈ T ↔ ∃ g ∈ edgesJ4 E J, ie g = i)
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (hP₂m : ∀ e, e ∈ P₂ ↔ e ∈ edgesJ2 E J ∧ kC e ∧ cfg e)
    (hy12 : ∀ e, e ∈ edgesJ2 E J → kC e → y1 e ∈ nJ E J (ga e) ∧ y1 e ≠ u (ga e) ∧
      (cfg e → y2 e ∈ nJ E J (gb e) ∧ y2 e ≠ u (gb e) ∧ y1 e ≠ y2 e) ∧
      (¬ cfg e → y1 e ∈ nJ E J (gb e)))
    (hE2f : ∀ e ∈ edgesJ2 E J, kC e →
        (ga e ∈ Pset ∧ ga e ∈ NC ∧ x (ga e) = u (ga e) ∧ y (ga e) = y1 e) ∧
        (gb e ∈ Pset ∧ (gb e ∈ NC ↔ cfg e) ∧ x (gb e) = u (gb e) ∧ y (gb e) = y2 e)) :
    ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(ga e, gb e) = e ∧ ga e ∈ NC ∧ gb e ∈ NC ∧
      y (ga e) ≠ y (gb e) ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ ga e ∧ ie g ≠ gb e := by
  intro e hep
  obtain ⟨he, hk, hc⟩ := (hP₂m e).mp hep
  obtain ⟨⟨-, hNa, -, hya⟩, ⟨-, hNb, -, hyb⟩⟩ := hE2f e he hk
  obtain ⟨-, -, hTa, hTb⟩ := (hkC e).mp hk
  obtain ⟨-, -, h12, -⟩ := hy12 e he hk
  refine ⟨he, hab e, hNa, hNb.mpr hc, by rw [hya, hyb]; exact (h12 hc).right.right,
    fun g hg ↦ ⟨fun h ↦ hTa ((hTm _).mpr ⟨g, hg, h⟩), fun h ↦ hTb ((hTm _).mpr ⟨g, hg, h⟩)⟩⟩

/-- The witnesses: every vertex of `J` with a private neighbour has an outer neighbour that is
not in `NC` or whose cover pair avoids it, or is the `y`-end of an extra path. -/
private theorem cover_witness {T Pset NC : Finset V} {kC cfg : Sym2 V → Prop}
    {ga gb ie : Sym2 V → V} {eOf : V → Sym2 V} {u x y : V → V} {y1 y2 : Sym2 V → V}
    {P₂ : Finset (Sym2 V)}
    (hmem : ∀ {e : Sym2 V} {v : V}, v ∈ e → v = ga e ∨ v = gb e)
    (hga_mem : ∀ e, ga e ∈ e) (hgb_mem : ∀ e, gb e ∈ e)
    (h2J : ∀ e ∈ edgesJ2 E J, ∀ v ∈ e, v ∉ J)
    (hie : ∀ e ∈ edgesJ4 E J, ie e ∉ J ∧ ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E J w = ∅)
    (hTm : ∀ i, i ∈ T ↔ ∃ g ∈ edgesJ4 E J, ie g = i)
    (hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T)
    (heOf : ∀ i ∈ Pset, eOf i ∈ edgesJ2 E J ∧ i ∈ eOf i ∧ kC (eOf i))
    (hu_ne : ∀ j ∈ J, (privN E J j).Nonempty → bigOut E J j ⊆ Pset →
      ∃ p ∈ bigOut E J j, u p ≠ j)
    (hy12 : ∀ e, e ∈ edgesJ2 E J → kC e → y1 e ∈ nJ E J (ga e) ∧ y1 e ≠ u (ga e) ∧
      (cfg e → y2 e ∈ nJ E J (gb e) ∧ y2 e ≠ u (gb e) ∧ y1 e ≠ y2 e) ∧
      (¬ cfg e → y1 e ∈ nJ E J (gb e)))
    (hNCm : ∀ i, i ∈ NC ↔ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))))
    (hxT : ∀ g ∈ edgesJ4 E J, x (ie g) = gb g ∧ y (ie g) = ga g)
    (hE2f : ∀ e ∈ edgesJ2 E J, kC e →
        (ga e ∈ Pset ∧ ga e ∈ NC ∧ x (ga e) = u (ga e) ∧ y (ga e) = y1 e) ∧
        (gb e ∈ Pset ∧ (gb e ∈ NC ↔ cfg e) ∧ x (gb e) = u (gb e) ∧ y (gb e) = y2 e))
    (hP₂m : ∀ e, e ∈ P₂ ↔ e ∈ edgesJ2 E J ∧ kC e ∧ cfg e) :
    ∀ j ∈ J, (privN E J j).Nonempty →
      (∃ o ∈ nOut E J j, 2 ≤ (nJ E J o).card ∧ (o ∉ NC ∨ (j ≠ x o ∧ j ≠ y o))) ∨
      ∃ e ∈ P₂, y (ga e) = j ∨ y (gb e) = j := by
  have hTwit : ∀ j, (privN E J j).Nonempty → ∀ g ∈ edgesJ4 E J,
      j ≠ x (ie g) ∧ j ≠ y (ie g) := by
    intro j hpr g hg
    rw [(hxT g hg).left, (hxT g hg).right]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ((hie g hg).right _ (hgb_mem g)).right
      rw [← h] at this
      exact hpr.ne_empty this
    · have := ((hie g hg).right _ (hga_mem g)).right
      rw [← h] at this
      exact hpr.ne_empty this
  intro j hj hpr
  by_cases hsub : bigOut E J j ⊆ Pset
  · obtain ⟨p, hp, hup⟩ := hu_ne j hj hpr hsub
    have hpP := hsub hp
    obtain ⟨hpo, hp2⟩ := mem_bigOut.mp hp
    obtain ⟨he, hpe, hk⟩ := heOf p hpP
    generalize eOf p = e at he hpe hk
    obtain ⟨⟨-, hNa, hxa, hya⟩, ⟨-, hNb, hxb, hyb⟩⟩ := hE2f e he hk
    obtain ⟨-, hkb, -, -⟩ := (hkC e).mp hk
    obtain ⟨-, -, -, h1b⟩ := hy12 e he hk
    rcases hmem hpe with rfl | rfl
    · by_cases hyj : y (ga e) = j
      · by_cases hc : cfg e
        · exact Or.inr ⟨e, (hP₂m e).mpr ⟨he, hk, hc⟩, Or.inl hyj⟩
        · refine Or.inl ⟨gb e, mem_nOut.mpr ⟨h2J e he _ (hgb_mem e), ?_⟩, hkb,
            Or.inl fun h ↦ hc (hNb.mp h)⟩
          have := mem_nJ.mp (h1b hc)
          rw [← hya, hyj] at this
          rw [Sym2.eq_swap]; exact this.right
      · exact Or.inl ⟨ga e, hpo, hp2, Or.inr ⟨by rw [hxa]; exact Ne.symm hup, Ne.symm hyj⟩⟩
    · by_cases hc : cfg e
      · by_cases hyj : y (gb e) = j
        · exact Or.inr ⟨e, (hP₂m e).mpr ⟨he, hk, hc⟩, Or.inr hyj⟩
        · exact Or.inl ⟨gb e, hpo, hp2, Or.inr ⟨by rw [hxb]; exact Ne.symm hup, Ne.symm hyj⟩⟩
      · exact Or.inl ⟨gb e, hpo, hp2, Or.inl fun h ↦ hc (hNb.mp h)⟩
  · obtain ⟨o, ho, hoP⟩ := not_subset.mp hsub
    obtain ⟨hon, ho2⟩ := mem_bigOut.mp ho
    refine Or.inl ⟨o, hon, ho2, ?_⟩
    by_cases hoT : o ∈ T
    · obtain ⟨g, hg, rfl⟩ := (hTm o).mp hoT
      exact Or.inr (hTwit j hpr g hg)
    · refine Or.inl fun h ↦ ?_
      rcases (hNCm o).mp h with h | ⟨h, -⟩
      · exact hoT h
      · exact hoP h

/-- [Zhu2022, Lemma 9]: if `E` has no loops, `J` is good, `E_{J,1}` is algebraically
`(1,5)`-choosable and no `j ∈ J` with a private neighbour has `bigOut E J j = {p}` for an end `p`
of an isolated edge of `G - J`, then `E` is algebraically `(1,5)`-choosable. -/
theorem algCh_four_of_isGood (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : IsGood E J)
    (h₁ : AlgCh (edgesJ1 E J) 4)
    (hspec : ∀ j ∈ J, (privN E J j).Nonempty → ∀ p, bigOut E J j = {p} →
      ∀ e ∈ edgesJ2 E J, p ∉ e) :
    AlgCh E 4 := by
  classical
  obtain ⟨ie, hinj, hie⟩ := hJ.tri
  set ga : Sym2 V → V := fun e ↦ (Quot.out e).fst with hga
  set gb : Sym2 V → V := fun e ↦ (Quot.out e).snd with hgb
  have hab : ∀ e, s(ga e, gb e) = e := Sym2.mk_fst_out_snd_out
  have hmem : ∀ {e : Sym2 V} {v : V}, v ∈ e → v = ga e ∨ v = gb e := by
    intro e v hv; rw [← hab e] at hv; exact Sym2.mem_iff.mp hv
  have hga_mem : ∀ e, ga e ∈ e := fun e ↦ Sym2.out_fst_mem e
  have hgb_mem : ∀ e, gb e ∈ e := fun e ↦ Sym2.out_snd_mem e
  have habne : ∀ e ∈ E, ga e ≠ gb e := fun e he h ↦
    ne_of_forall_not_isDiag hE (by rw [hab e]; exact he) h
  have h2E : ∀ e ∈ edgesJ2 E J, e ∈ E := fun e he ↦ (mem_outEdges.mp (mem_edgesJ2.mp he).left).left
  have h2J : ∀ e ∈ edgesJ2 E J, ∀ v ∈ e, v ∉ J := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp he).left).right
  -- the triangle vertices
  set T : Finset V := (edgesJ4 E J).image ie
  have hTm : ∀ i, i ∈ T ↔ ∃ g ∈ edgesJ4 E J, ie g = i := fun _ ↦ mem_image
  have hgOf : ∀ i, ∃ g, i ∈ T → g ∈ edgesJ4 E J ∧ ie g = i := fun i ↦ by
    by_cases h : i ∈ T
    · obtain ⟨g, hg, hgi⟩ := (hTm i).mp h
      exact ⟨g, fun _ ↦ ⟨hg, hgi⟩⟩
    · exact ⟨hJ.touch.choose, fun h' ↦ absurd h' h⟩
  choose gOf hgOf using hgOf
  have hgOf_eq : ∀ g ∈ edgesJ4 E J, gOf (ie g) = g := fun g hg ↦ by
    have h := hgOf (ie g) ((hTm _).mpr ⟨g, hg, rfl⟩)
    exact hinj h.left hg h.right
  -- the isolated edges of `G - J` whose ends need the assignment
  set kC : Sym2 V → Prop := fun e ↦ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T
  have hkC : ∀ e, kC e ↔ 2 ≤ (nJ E J (ga e)).card ∧
      2 ≤ (nJ E J (gb e)).card ∧ ga e ∉ T ∧ gb e ∉ T := fun _ ↦ Iff.rfl
  set Pset : Finset V :=
    (E.biUnion Sym2.toFinset).filter fun i ↦ ∃ e ∈ edgesJ2 E J, i ∈ e ∧ kC e with hPset_def
  have hPm : ∀ i, i ∈ Pset ↔ ∃ e ∈ edgesJ2 E J, i ∈ e ∧ kC e := fun i ↦ by
    rw [hPset_def]
    simp only [mem_filter, and_iff_right_iff_imp]
    rintro ⟨e, he, hie, -⟩
    exact mem_biUnion.mpr ⟨e, (mem_outEdges.mp (mem_edgesJ2.mp he).left).left,
      Sym2.mem_toFinset.mpr hie⟩
  have heOf : ∀ i, ∃ e, i ∈ Pset → e ∈ edgesJ2 E J ∧ i ∈ e ∧ kC e := fun i ↦ by
    by_cases h : i ∈ Pset
    · obtain ⟨e, he, hie, hk⟩ := (hPm i).mp h
      exact ⟨e, fun _ ↦ ⟨he, hie, hk⟩⟩
    · exact ⟨hJ.touch.choose, fun h' ↦ absurd h' h⟩
  choose eOf heOf using heOf
  obtain ⟨heOf_eq, hPs⟩ := cover_Pset_spec hmem hkC hPm heOf
  -- two neighbours in `J` of every vertex with at least two
  have ho : ∀ p, ∃ a b : V, 2 ≤ (nJ E J p).card → a ∈ nJ E J p ∧ b ∈ nJ E J p ∧ a ≠ b := by
    intro p
    by_cases h : 2 ≤ (nJ E J p).card
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
      exact ⟨a, b, fun _ ↦ ⟨ha, hb, hab⟩⟩
    · exact ⟨p, p, fun h' ↦ absurd h' h⟩
  choose o1 o2 ho using ho
  obtain ⟨u, hu_nJ, hu_ne⟩ := exists_hall_choice o1 o2 Pset ho
    (cover_two_le_bigOut hJ hspec heOf) hPs
  -- the two configurations of an isolated edge
  set cfg : Sym2 V → Prop := fun e ↦ ∃ a ∈ nJ E J (ga e),
      a ≠ u (ga e) ∧ ∃ b ∈ nJ E J (gb e), b ≠ u (gb e) ∧ a ≠ b
  have hcfg : ∀ e, cfg e ↔ ∃ a ∈ nJ E J (ga e),
      a ≠ u (ga e) ∧ ∃ b ∈ nJ E J (gb e), b ≠ u (gb e) ∧ a ≠ b := fun _ ↦ Iff.rfl
  choose y1 y2 hy12 using cover_exists_y12 hkC hcfg
  -- the non-cyclic vertices and their neighbours
  set NC : Finset V :=
    (T ∪ Pset).filter fun i ↦ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))) with hNC_def
  have hNCm : ∀ i, i ∈ NC ↔ i ∈ T ∨ (i ∈ Pset ∧ (i = ga (eOf i) ∨ cfg (eOf i))) := fun i ↦ by
    rw [hNC_def]
    simp only [mem_filter, mem_union, and_iff_right_iff_imp]
    rintro (h | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr h]
  choose x y hxy using cover_exists_xy T ga gb gOf eOf u y1 y2
  have hxT : ∀ g ∈ edgesJ4 E J, x (ie g) = gb g ∧ y (ie g) = ga g := fun g hg ↦ by
    have h := (hxy (ie g)).left ((hTm _).mpr ⟨g, hg, rfl⟩)
    rwa [hgOf_eq g hg] at h
  have hE2f := cover_ends_spec hga_mem hgb_mem habne h2E hkC heOf_eq hNCm hxy
  have hNC := cover_NC_spec hmem hga_mem hgb_mem habne h2E h2J hie hTm heOf hu_nJ hy12 hNCm
    hxT hE2f
  -- covering the isolated edges of `G - J`
  choose iE jE hij using cover_exists_ij hJ hga_mem hgb_mem hkC hNCm hE2f hNC
  -- the extra paths
  set P₂ : Finset (Sym2 V) := (edgesJ2 E J).filter fun e ↦ kC e ∧ cfg e
  have hP₂m : ∀ e, e ∈ P₂ ↔ e ∈ edgesJ2 E J ∧ kC e ∧ cfg e := fun _ ↦ mem_filter
  have hP₂ := cover_P₂_spec hab hTm hkC hP₂m hy12 hE2f
  -- the witnesses
  have hwit := cover_witness hmem hga_mem hgb_mem h2J hie hTm hkC heOf hu_ne hy12 hNCm hxT hE2f
    hP₂m
  exact algCh_four_of_data hE hJ h₁ ie hinj hie NC x y hNC
    (fun g hg ↦
        ⟨(hNCm _).mpr (Or.inl ((hTm _).mpr ⟨g, hg, rfl⟩)), (hxT g hg).left, (hxT g hg).right⟩)
    iE jE (fun e he ↦ (hij e he).left) (fun e he ↦ (hij e he).right.left)
        (fun e he ↦ (hij e he).right.right)
    P₂ ga gb hP₂ hwit

end PaperLib.ZhuOneFive
