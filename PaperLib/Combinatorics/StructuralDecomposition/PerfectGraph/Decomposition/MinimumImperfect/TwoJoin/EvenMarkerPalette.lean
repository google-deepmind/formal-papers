/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.ChainBlowup
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.OddMarkerPalette
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.TypeStar

/-!
# Colouring a side with an even marker path

Let `K` be a graph containing a set `X` and a path `P` from `p_A` to `p_B` off `X`, where `p_A` sees
exactly the vertices of `A ⊆ X`, `p_B` sees exactly those of `B ⊆ X`, and the interior of `P` has no
neighbour in `X`. Suppose `K` restricted to `X` and `P` is perfect. This is how one side of a 2-join
looks after the other side is replaced by a path. Let `T ⊆ X` and let `n` be at least the clique
number of `K` on `T` and `P`. This file shows that when `P` has even length, `K` on `T` has a
colouring with `n` colours that uses exactly `a = ω(A ∩ T)` colours on `A`, exactly `b = ω(B ∩ T)`
colours on `B`, and has exactly `min a b` colours in common between them.

## Main results

* `exists_colouring_even_marker`: the colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The alternating multiplicity schedule for an even marker path satisfies the chain-blowup
bounds. -/
private lemma even_schedule_bounds {M n a b : ℕ} (hM3 : 3 ≤ M) (heven : Even (M - 1))
    (han : a ≤ n) (hbn : b ≤ n) (hab : a ≤ b) :
    ∃ f : ℕ → ℕ, f 0 = n - a ∧ f (M - 1) = n - b ∧
      (∀ i, i < M → f i ≤ n) ∧
      (∀ i, i + 1 ≤ M - 2 → f i + f (i + 1) = n) ∧
      (∀ i, i + 1 < M → f i + f (i + 1) ≤ n) := by
  let f : ℕ → ℕ := fun i => if i = M - 1 then n - b else if i % 2 = 0 then n - a else a
  refine ⟨f, ?_⟩
  have hMeven : ¬ Even (M - 2) := by
    obtain ⟨r, hr⟩ := heven; rintro ⟨s, hs⟩; omega
  have hf0 : f 0 = n - a := by simp only [f, ite_eq_right (by omega : (0 : ℕ) ≠ M - 1)]; norm_num
  have hflast : f (M - 1) = n - b := by simp only [f, ite_true]
  have hfle : ∀ i, i < M → f i ≤ n := fun i _ => by
    dsimp only [f]; split <;> [omega; (split <;> omega)]
  have hfpairEq : ∀ i, i + 1 ≤ M - 2 → f i + f (i + 1) = n := fun i hi => by
    dsimp only [f]
    rw [ite_eq_right (by omega : i ≠ M - 1), ite_eq_right (by omega : i + 1 ≠ M - 1)]
    by_cases he : i % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega : (i + 1) % 2 ≠ 0)]; omega
    · rw [ite_eq_right he, ite_eq_left (by omega : (i + 1) % 2 = 0)]; omega
  refine ⟨hf0, hflast, hfle, hfpairEq, fun i hi => ?_⟩
  by_cases hlc : i + 1 = M - 1
  · have h2 : i % 2 ≠ 0 := fun hc => hMeven (by
      have hiM : i = M - 2 := by omega
      rw [← hiM]; exact Nat.even_iff.mpr hc)
    have hfi : f i = a := by
      dsimp only [f]
      rw [ite_eq_right (by omega : i ≠ M - 1), ite_eq_right h2]
    rw [hfi, hlc, hflast]; omega
  · have := hfpairEq i (by omega); omega

/-- Palette counting for an even marker path forces the `A`-colours to lie inside the
`B`-colours. -/
private lemma even_palette_ncards {W : Type*} [Finite W]
    (K : SimpleGraph W) (A B T : Set W) {M n : ℕ} (hM3 : 3 ≤ M) (heven : Even (M - 1))
    (han : (K.induce (A ∩ T)).cliqueNum ≤ n) (hbn : (K.induce (B ∩ T)).cliqueNum ≤ n)
    (hab : (K.induce (A ∩ T)).cliqueNum ≤ (K.induce (B ∩ T)).cliqueNum)
    (colT : (K.induce T).Coloring (Fin n)) (Pal : ℕ → Set (Fin n))
    (hPal0 : (Pal 0).ncard = n - (K.induce (A ∩ T)).cliqueNum)
    (hPalL : (Pal (M - 1)).ncard = n - (K.induce (B ∩ T)).cliqueNum)
    (hdisjP : ∀ j, j + 1 < M → Disjoint (Pal j) (Pal (j + 1)))
    (hsumP : ∀ j, j + 1 ≤ M - 2 → (Pal j).ncard + (Pal (j + 1)).ncard = n)
    (hdA : Disjoint (colT '' {v : T | (v : W) ∈ A}) (Pal 0))
    (hdB : Disjoint (colT '' {v : T | (v : W) ∈ B}) (Pal (M - 1))) :
    (colT '' {v : T | (v : W) ∈ A}).ncard = (K.induce (A ∩ T)).cliqueNum ∧
    (colT '' {v : T | (v : W) ∈ B}).ncard = (K.induce (B ∩ T)).cliqueNum ∧
    ((colT '' {v : T | (v : W) ∈ A}) ∩ (colT '' {v : T | (v : W) ∈ B})).ncard =
      min ((K.induce (A ∩ T)).cliqueNum) ((K.induce (B ∩ T)).cliqueNum) := by
  have := Fintype.ofFinite W
  classical
  set a : ℕ := (K.induce (A ∩ T)).cliqueNum
  set b : ℕ := (K.induce (B ∩ T)).cliqueNum
  have hAge : a ≤ (colT '' {v : T | (v : W) ∈ A}).ncard :=
    cliqueNum_induce_le_ncard_image K T A colT
  have hBge : b ≤ (colT '' {v : T | (v : W) ∈ B}).ncard :=
    cliqueNum_induce_le_ncard_image K T B colT
  have hAcard : (colT '' {v : T | (v : W) ∈ A}).ncard = a := by
    have := ncard_add_ncard_le_of_disjoint hdA; omega
  have hBcard : (colT '' {v : T | (v : W) ∈ B}).ncard = b := by
    have := ncard_add_ncard_le_of_disjoint hdB; omega
  have hAeq : colT '' {v : T | (v : W) ∈ A} = (Pal 0)ᶜ :=
    eq_compl_of_disjoint_of_ncard_add hdA (by rw [hAcard, hPal0]; omega)
  have hBeq : colT '' {v : T | (v : W) ∈ B} = (Pal (M - 1))ᶜ :=
    eq_compl_of_disjoint_of_ncard_add hdB (by rw [hBcard, hPalL]; omega)
  have hMm2 : (M - 2) % 2 ≠ 0 := by
    obtain ⟨r, hr⟩ := heven; omega
  have hPalM2 : Pal (M - 2) = (Pal 0)ᶜ :=
    (palette_alternate Pal (fun j hj => hdisjP j (by omega)) hsumP (M - 2) le_rfl).2 hMm2
  have hdd : Disjoint (Pal (M - 2)) (Pal (M - 1)) := by
    have h := hdisjP (M - 2) (by omega)
    rwa [show M - 2 + 1 = M - 1 from by omega] at h
  have hsubAB : colT '' {v : T | (v : W) ∈ A} ⊆ colT '' {v : T | (v : W) ∈ B} := by
    rw [hAeq, hBeq, ← hPalM2]
    exact fun y hy => Set.disjoint_left.mp hdd hy
  refine ⟨hAcard, hBcard, ?_⟩
  rw [Set.inter_eq_self_of_subset_left hsubAB, hAcard]
  exact (min_eq_left hab).symm

/-- The case `ω(A ∩ T) ≤ ω(B ∩ T)` of `exists_colouring_even_marker`. -/
private theorem evenAux
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (X A B : Set W)
    (hAB : Disjoint A B)
    (P : List W) (pA pB : W)
    (hP : IsPathFrom K P pA pB)
    (hPpos : 1 ≤ pathLength P)
    (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A)
    (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hinternal : ∀ v ∈ interior P, ∀ x ∈ X, ¬ K.Adj v x)
    (hperfect : (K.induce (X ∪ {v : W | v ∈ P})).IsPerfect)
    (T : Set W) (hT : T ⊆ X) (n : ℕ)
    (hn : (K.induce (T ∪ {v : W | v ∈ P})).cliqueNum ≤ n)
    (heven : Even (pathLength P))
    (hab : (K.induce (A ∩ T)).cliqueNum ≤ (K.induce (B ∩ T)).cliqueNum) :
    ∃ col : (K.induce T).Coloring (Fin n),
      (col '' {v : T | (v : W) ∈ A}).ncard = (K.induce (A ∩ T)).cliqueNum ∧
      (col '' {v : T | (v : W) ∈ B}).ncard = (K.induce (B ∩ T)).cliqueNum ∧
      ((col '' {v : T | (v : W) ∈ A}) ∩ (col '' {v : T | (v : W) ∈ B})).ncard
        = min ((K.induce (A ∩ T)).cliqueNum) ((K.induce (B ∩ T)).cliqueNum) := by
  have := Fintype.ofFinite W
  classical
  set Y : Set W := T ∪ {v : W | v ∈ P} with hY
  have : Fintype ↥Y := Fintype.ofFinite _
  have : DecidableEq ↥Y := Classical.decEq _
  have hYsub : Y ⊆ X ∪ {v : W | v ∈ P} := fun _ h => h.elim (fun h => Or.inl (hT h)) Or.inr
  have hLperf : (K.induce Y).IsPerfect := isPerfect_induce_of_subset K hYsub hperfect
  obtain ⟨x, hxc⟩ := exists_markerChain K X A B P pA pB hP hPX hpA hpB hinternal T hT hPpos
  set M : ℕ := P.length
  have hlen : pathLength P = M - 1 := rfl
  have hM3 : 3 ≤ M := by obtain ⟨r, hr⟩ := heven; omega
  set T' : Set ↥Y := {v : ↥Y | (v : W) ∈ T}
  set AA : Set ↥Y := {v : ↥Y | (v : W) ∈ A ∩ T}
  set BB : Set ↥Y := {v : ↥Y | (v : W) ∈ B ∩ T}
  set a : ℕ := (K.induce (A ∩ T)).cliqueNum
  set b : ℕ := (K.induce (B ∩ T)).cliqueNum
  have hTsubY : T ⊆ Y := by rw [hY]; exact Set.subset_union_left
  have hAsubY : A ∩ T ⊆ Y := Set.inter_subset_right.trans hTsubY
  have hBsubY : B ∩ T ⊆ Y := Set.inter_subset_right.trans hTsubY
  have hcnT : ((K.induce Y).induce T').cliqueNum = (K.induce T).cliqueNum :=
    cliqueNum_induce_induce K hTsubY
  have hcnA : ((K.induce Y).induce AA).cliqueNum = a := cliqueNum_induce_induce K hAsubY
  have hcnB : ((K.induce Y).induce BB).cliqueNum = b := cliqueNum_induce_induce K hBsubY
  have hTn' : (K.induce T).cliqueNum ≤ n := le_trans (cliqueNum_induce_mono K hTsubY) hn
  have han : a ≤ n := le_trans (cliqueNum_induce_mono K hAsubY) hn
  have hbn : b ≤ n := le_trans (cliqueNum_induce_mono K hBsubY) hn
  obtain ⟨f, hf0, hflast, hfle, hfpairEq, hfpair⟩ := even_schedule_bounds hM3 heven han hbn hab
  obtain ⟨col, Pal, hsize, hdisjP, hdisjA, hdisjB⟩ :=
    exists_colouring_chain_blowup (K.induce Y) hLperf T' AA BB
      (Set.disjoint_left.mpr fun _ hv hv2 =>
        (Set.disjoint_left.mp hAB (hv : ((_ : ↥Y) : W) ∈ A ∩ T).1)
          (hv2 : ((_ : ↥Y) : W) ∈ B ∩ T).1)
      M (by omega) x {M - 1} (fun h => by rw [Set.mem_singleton_iff] at h; omega)
      (fun i hi => by rw [Set.mem_singleton_iff] at hi; omega) hxc.not_mem hxc.inj hxc.adj_iff
      (fun i hi t ht => by rw [hxc.adj_iff_mem i hi t ht, Set.mem_singleton_iff]) hxc.cover n f
      (by rw [hcnT]; exact hTn') hfle hfpair (by rw [hf0, hcnA]; omega)
      (fun i hi => by rw [Set.mem_singleton_iff] at hi; rw [hi, hflast, hcnB]; omega)
      (fun i hi hi' => by rw [Set.mem_singleton_iff] at hi hi'; omega)
  obtain ⟨colT, hcolT⟩ := exists_coloring_induce_of_subset K hTsubY col
  refine ⟨colT, even_palette_ncards K A B T hM3 heven han hbn hab colT Pal
    (by rw [hsize 0 (by omega), hf0]) (by rw [hsize (M - 1) (by omega), hflast]) hdisjP
    (fun j hj => by rw [hsize j (by omega), hsize (j + 1) (by omega)]; exact hfpairEq j hj)
    (by rw [hcolT]; exact hdisjA) (by rw [hcolT]; exact hdisjB (M - 1) rfl)⟩

/-- Let `K` restricted to `X` and the path `P` be perfect, where `P` has even positive length and
its ends see exactly `A` and `B` in `X`. Let `T ⊆ X` and let `n` be at least the clique number of
`K` on `T ∪ V(P)`. Then `K` on `T` has a colouring with `n` colours using exactly `ω(A ∩ T)` colours
on `A ∩ T` and `ω(B ∩ T)` colours on `B ∩ T`, with exactly `min (ω(A ∩ T)) (ω(B ∩ T))` colours used
on both. -/
theorem exists_colouring_even_marker
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (X A B : Set W)
    (hAB : Disjoint A B)
    (P : List W) (pA pB : W)
    (hP : IsPathFrom K P pA pB)
    (hPpos : 1 ≤ pathLength P)
    (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A)
    (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hinternal : ∀ v ∈ interior P, ∀ x ∈ X, ¬ K.Adj v x)
    (hperfect : (K.induce (X ∪ {v : W | v ∈ P})).IsPerfect)
    (T : Set W) (hT : T ⊆ X) (n : ℕ)
    (hn : (K.induce (T ∪ {v : W | v ∈ P})).cliqueNum ≤ n)
    (heven : Even (pathLength P)) :
    ∃ col : (K.induce T).Coloring (Fin n),
      (col '' {v : T | (v : W) ∈ A}).ncard = (K.induce (A ∩ T)).cliqueNum ∧
      (col '' {v : T | (v : W) ∈ B}).ncard = (K.induce (B ∩ T)).cliqueNum ∧
      ((col '' {v : T | (v : W) ∈ A}) ∩ (col '' {v : T | (v : W) ∈ B})).ncard
        = min ((K.induce (A ∩ T)).cliqueNum) ((K.induce (B ∩ T)).cliqueNum) := by
  have := Fintype.ofFinite W
  classical
  rcases le_total ((K.induce (A ∩ T)).cliqueNum) ((K.induce (B ∩ T)).cliqueNum) with hab | hab
  · exact evenAux K X A B hAB P pA pB hP hPpos hPX hpA hpB hinternal hperfect T hT n hn heven
      hab
  · have hrev : {v : W | v ∈ P.reverse} = {v : W | v ∈ P} := by ext w; simp
    have hlenrev : pathLength P.reverse = pathLength P := pathLength_reverse P
    obtain ⟨col, h1, h2, h3⟩ :=
      evenAux K X B A hAB.symm P.reverse pB pA
        (isPathFrom_reverse hP)
        (by rw [hlenrev]; exact hPpos)
        (by rw [hrev]; exact hPX)
        hpB hpA
        (by
          intro v hv y hy
          exact hinternal v
            (mem_interior_reverse.mp hv) y hy)
        (by rw [hrev]; exact hperfect)
        T hT n (by rw [hrev]; exact hn) (by rw [hlenrev]; exact heven) hab
    refine ⟨col, h2, h1, ?_⟩
    rw [Set.inter_comm, h3]
    exact min_comm _ _

end PaperLib.PerfectGraph
