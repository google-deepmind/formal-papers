/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A minimal connected set is a path

Take a connected set outside the strip with a left star and an attachment in `B ∪ C`. Choose a
smallest such set, in either orientation of the strip. Then it is the vertex set of a path whose
first vertex is its only left star and whose last vertex is its only vertex with a neighbour in the
far side.

## Main definitions

* `LeftStarCandidate`: a connected set with a left star and an attachment in `B ∪ C`

## Main results

* `exists_minimal_leftStarCandidate_path`: a minimal set is a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Index bookkeeping for the sub-paths `f₁-…-f_i` and `f_i-…-f_k`

The two uniqueness statements are proved by exhibiting a **shorter** set with the same property,
namely the vertex set of an initial or a final stretch of the path.  `PathBasics` already has
`isPathList_slice`, `length_slice` and `getElem_slice'` for the stretch
`(p.drop i).take (j - i + 1)`; what is missing is the translation between membership in a
stretch and the range of indices it covers. -/

/-- Indexing a list at equal indices yields the same element. -/
private theorem getElem_eq_of_idx {W : Type*} (p : List W) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (h : i = j) : (p[i]'hi) = (p[j]'hj) := by
  subst h; rfl

/-- An element at an index in `[i, j]` belongs to the slice `(p.drop i).take (j - i + 1)`. -/
private theorem mem_slice {W : Type*} (p : List W) {i j m : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (hj : j < p.length) (hm : m < p.length) :
    (p[m]'hm) ∈ (p.drop i).take (j - i + 1) := by
  have hlen := length_slice p (le_trans him hmj) hj
  have hk : m - i < ((p.drop i).take (j - i + 1)).length := by omega
  have h1 := List.getElem_mem hk
  rwa [getElem_slice' p hk hm (by omega)] at h1

/-- Every element of `(p.drop i).take (j - i + 1)` occurs at some index in `[i, j]`. -/
private theorem index_of_mem_slice {W : Type*} (p : List W) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.length) {x : W} (hx : x ∈ (p.drop i).take (j - i + 1)) :
    ∃ m, i ≤ m ∧ m ≤ j ∧ ∃ hm : m < p.length, (p[m]'hm) = x := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
  have hlen := length_slice p hij hj
  refine ⟨i + k, by omega, by omega, by omega, ?_⟩
  rw [getElem_slice' p hk (by omega) rfl] at hkx
  exact hkx

/-- Every element of a slice belongs to the original list. -/
private theorem slice_subset {W : Type*} (p : List W) {i j : ℕ} {x : W}
    (hx : x ∈ (p.drop i).take (j - i + 1)) : x ∈ p :=
  (List.drop_sublist i p).subset ((List.take_sublist _ _).subset hx)

/-- A set `F` outside `A ∪ B ∪ C` that is connected, contains a left star and has an attachment in
`B ∪ C`. -/
@[expose] def LeftStarCandidate {V : Type*} (G : SimpleGraph V) (A C B F : Set V) : Prop :=
  F ⊆ (A ∪ B ∪ C)ᶜ ∧ ConnectedSet G F ∧
    (∃ u ∈ F, IsLeftStar G A C B u) ∧ (attachments G F (B ∪ C)).Nonempty

/-- On a minimal left-star candidate path from `u` to `w`, no vertex other than `u` is a left star.
-/
private theorem eq_start_of_isLeftStar {V : Type*} {G : SimpleGraph V} {A C B F' : Set V}
    {p : List V} {u w y : V} (hFc1 : F' ⊆ (A ∪ B ∪ C)ᶜ)
    (hmin : ∀ F'' ⊆ F', LeftStarCandidate G A C B F'' → F'' = F')
    (hp : IsPathFrom G p u w) (hpF : ∀ z ∈ p, z ∈ F') (huF : u ∈ F')
    (hyBC : y ∈ B ∪ C) (hyw : G.Adj y w) :
    ∀ z ∈ p, IsLeftStar G A C B z → z = u := by
  intro z hz hzstar
  by_contra hzu
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have hp0 : p[0]'hpos = u := getElem_zero_of_head? hp.head?_eq hpos
  have hplast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.getLast?_eq hpos
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hz
  have hzw : z ≠ w := fun h => hzstar.anticomplete y hyBC (h ▸ hyw.symm)
  have hi0 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact absurd (hpi.symm.trans ((getElem_eq_of_idx p hi hpos h).trans hp0)) hzu
    · exact h
  have hij : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · exact absurd (hpi.symm.trans ((getElem_eq_of_idx p hi (by omega) (by omega)).trans hplast))
        hzw
  have hslice := isPathList_slice hp.isPathList hij (by omega)
  have hssub : {t : V | t ∈ (p.drop i).take (p.length - 1 - i + 1)} ⊆ F' :=
    fun t ht => hpF t (slice_subset p ht)
  have hzs : z ∈ (p.drop i).take (p.length - 1 - i + 1) :=
    hpi ▸ mem_slice p (le_refl i) (by omega) (by omega) hi
  have hws : w ∈ (p.drop i).take (p.length - 1 - i + 1) :=
    hplast ▸ mem_slice p (by omega) (le_refl (p.length - 1)) (by omega) (by omega)
  have hus : u ∉ (p.drop i).take (p.length - 1 - i + 1) := fun hus => by
    obtain ⟨m, hm1, -, hm3, hm4⟩ := index_of_mem_slice p (by omega) (by omega) hus
    have : (0 : ℕ) = m := (List.Nodup.getElem_inj_iff (path_nodup hp.isPathList)).mp
      (hp0.trans hm4.symm)
    omega
  have heq := hmin _ hssub ⟨hssub.trans hFc1, connectedSet_setOf_mem_of_isPathList hslice,
    ⟨z, hzs, hzstar⟩, ⟨y, hyBC, w, hws, hyw⟩⟩
  exact hus (heq.symm.subset huF)

/-- On a minimal left-star candidate path from `u` to `w`, no vertex other than `w` has a neighbour
in `B ∪ C`. -/
private theorem eq_end_of_adj_far_side {V : Type*} {G : SimpleGraph V} {A C B F' : Set V}
    {p : List V} {u w : V} (hFc1 : F' ⊆ (A ∪ B ∪ C)ᶜ)
    (hmin : ∀ F'' ⊆ F', LeftStarCandidate G A C B F'' → F'' = F')
    (hp : IsPathFrom G p u w) (hpF : ∀ z ∈ p, z ∈ F') (hwF : w ∈ F')
    (hu : IsLeftStar G A C B u) :
    ∀ z ∈ p, (∃ x ∈ B ∪ C, G.Adj z x) → z = w := by
  rintro z hz ⟨x, hxBC, hzx⟩
  by_contra hzw
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have hp0 : p[0]'hpos = u := getElem_zero_of_head? hp.head?_eq hpos
  have hplast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.getLast?_eq hpos
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hz
  have hzu : z ≠ u := fun h => hu.anticomplete x hxBC (h ▸ hzx)
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact absurd (hpi.symm.trans ((getElem_eq_of_idx p hi hpos h).trans hp0)) hzu
    · exact h
  have hij : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · exact absurd (hpi.symm.trans ((getElem_eq_of_idx p hi (by omega) (by omega)).trans hplast))
        hzw
  have hslice := isPathList_slice hp.isPathList hi0 hi
  have hssub : {t : V | t ∈ (p.drop 0).take (i - 0 + 1)} ⊆ F' :=
    fun t ht => hpF t (slice_subset p ht)
  have hus : u ∈ (p.drop 0).take (i - 0 + 1) :=
    hp0 ▸ mem_slice p (le_refl 0) (Nat.zero_le i) hi hpos
  have hzs : z ∈ (p.drop 0).take (i - 0 + 1) :=
    hpi ▸ mem_slice p (Nat.zero_le i) (le_refl i) hi hi
  have hws : w ∉ (p.drop 0).take (i - 0 + 1) := fun hws => by
    obtain ⟨m, -, hm2, hm3, hm4⟩ := index_of_mem_slice p (Nat.zero_le i) hi hws
    have : p.length - 1 = m := (List.Nodup.getElem_inj_iff (path_nodup hp.isPathList)).mp
      (hplast.trans hm4.symm)
    omega
  have heq := hmin _ hssub ⟨hssub.trans hFc1, connectedSet_setOf_mem_of_isPathList hslice,
    ⟨u, hus, hu⟩, ⟨x, hxBC, z, hzs, hzx.symm⟩⟩
  exact hws (heq.symm.subset hwF)

/-- A minimal `LeftStarCandidate` is the vertex set of an induced path whose first vertex is its
only left star and whose last vertex is its only vertex with a neighbour in `B ∪ C`. -/
private theorem minimalPathPackage {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (F' : Set V) (hCand' : LeftStarCandidate G A C B F')
    (hmin : ∀ F'' ⊆ F', LeftStarCandidate G A C B F'' → F'' = F') :
    ∃ (f : List V) (f₁ fk : V),
      F' = {w : V | w ∈ f} ∧
      IsPathFrom G f f₁ fk ∧ 2 ≤ f.length ∧
      IsLeftStar G A C B f₁ ∧
      (∀ w ∈ f, IsLeftStar G A C B w → w = f₁) ∧
      (∃ y ∈ B ∪ C, G.Adj fk y) ∧
      (∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hFc1, hFc2, ⟨u, huF, hu⟩, ⟨y, hyBC, w, hwF, hyw⟩⟩ := hCand'
  obtain ⟨p, hp, hpF⟩ := exists_isPathFrom_of_connected hFc2 huF hwF
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have hPeq : {z : V | z ∈ p} = F' := hmin _ hpF
    ⟨fun z hz => hFc1 (hpF z hz), connectedSet_setOf_mem_of_isPathList hp.isPathList,
      ⟨u, mem_of_head?_eq_some hp.head?_eq, hu⟩,
      ⟨y, hyBC, w, mem_of_getLast?_eq_some hp.getLast?_eq, hyw⟩⟩
  have huw : u ≠ w := fun h => hu.anticomplete y hyBC (h ▸ hyw.symm)
  have h2len : 2 ≤ p.length := by
    by_contra hc
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
    have h1' : some u = some a := hp.head?_eq.symm.trans (by rw [ha]; rfl)
    have h2' : some w = some a := hp.getLast?_eq.symm.trans (by rw [ha]; rfl)
    exact huw ((Option.some_injective _ h1').trans (Option.some_injective _ h2').symm)
  exact ⟨p, u, w, hPeq.symm, hp, h2len, hu,
    eq_start_of_isLeftStar hFc1 hmin hp hpF huF hyBC hyw,
    ⟨y, hyBC, hyw.symm⟩,
    eq_end_of_adj_far_side hFc1 hmin hp hpF hwF hu⟩

/-- If `F` is a `LeftStarCandidate`, then there is a subset `F'` of `F` that is minimal among sets
that are candidates in either orientation of the strip. Moreover `F'` is the vertex set of a path
`f₁-⋯-f_k`, and in one of the two orientations `f₁` is the only left star in it and `f_k` is the
only vertex with a neighbour in the far side. -/
theorem exists_minimal_leftStarCandidate_path {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (F : Set V) (hF : LeftStarCandidate G A C B F) :
    ∃ (F' : Set V) (f : List V) (f₁ fk : V),
      F' ⊆ F ∧
      (∀ F'' ⊆ F', (LeftStarCandidate G A C B F'' ∨ LeftStarCandidate G B C A F'') → F'' = F') ∧
      F' = {w : V | w ∈ f} ∧
      IsPathFrom G f f₁ fk ∧ 2 ≤ f.length ∧
      ((LeftStarCandidate G A C B F' ∧
          IsLeftStar G A C B f₁ ∧
          (∀ w ∈ f, IsLeftStar G A C B w → w = f₁) ∧
          (∃ y ∈ B ∪ C, G.Adj fk y) ∧
          (∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk)) ∨
        (LeftStarCandidate G B C A F' ∧
          IsLeftStar G B C A f₁ ∧
          (∀ w ∈ f, IsLeftStar G B C A w → w = f₁) ∧
          (∃ y ∈ A ∪ C, G.Adj fk y) ∧
          (∀ w ∈ f, (∃ y ∈ A ∪ C, G.Adj w y) → w = fk))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨F', ⟨hsub, horient⟩, hF'min⟩ :=
    Set.exists_min_image
      {X : Set V | X ⊆ F ∧ (LeftStarCandidate G A C B X ∨ LeftStarCandidate G B C A X)}
      Set.ncard (Set.toFinite _) ⟨F, Set.Subset.rfl, Or.inl hF⟩
  have hmin : ∀ F'' ⊆ F', (LeftStarCandidate G A C B F'' ∨ LeftStarCandidate G B C A F'') → F''
      = F' :=
    fun F'' h2 h3 =>
      Set.eq_of_subset_of_ncard_le h2 (hF'min F'' ⟨h2.trans hsub, h3⟩) (Set.toFinite _)
  rcases horient with hCand' | hCand'
  · obtain ⟨f, f₁, fk, hFf, hpath, hlen, hstar, hstaruniq, hatt, hattuniq⟩ :=
      minimalPathPackage G A C B F' hCand' (fun F'' h2 h3 => hmin F'' h2 (Or.inl h3))
    exact ⟨F', f, f₁, fk, hsub, hmin, hFf, hpath, hlen,
      Or.inl ⟨hCand', hstar, hstaruniq, hatt, hattuniq⟩⟩
  · obtain ⟨f, f₁, fk, hFf, hpath, hlen, hstar, hstaruniq, hatt, hattuniq⟩ :=
      minimalPathPackage G B C A F' hCand' (fun F'' h2 h3 => hmin F'' h2 (Or.inr h3))
    exact ⟨F', f, f₁, fk, hsub, hmin, hFf, hpath, hlen,
      Or.inr ⟨hCand', hstar, hstaruniq, hatt, hattuniq⟩⟩

end PaperLib.PerfectGraph
