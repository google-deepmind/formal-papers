/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.NoStripNeighboursKnot
import Mathlib.Tactic.TypeStar

/-!
# A set with no neighbours on the strips

Let `F` be a connected set off a striation, such that every connected subset of `F` with nonlocal
attachments is all of `F`. Suppose no vertex of `F` has a neighbour on a strip, and every vertex of
some antirung has a neighbour in `F`. This file shows that `F` is the vertex set of an odd path from
`r` to `s` whose interior has no neighbours on the antistrips. Moreover, for every vertex `z` of
every antistrip, there is a strip, parallel or co-parallel to that antistrip, with ends `a` and `b`
such that `r` and `s` have the same adjacency to `z` as `a` and `b`. This comes from applying the
attachment theorem for knots once for each antistrip.

## Main results

* `oddPath_copying_ends_of_no_strip_neighbours`: the path and its neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Given a path `R` on `F` whose distinct ends `r, s` are separated on an antirung `Qb` of `T jb`,
propagate the end-copying and interior anticompleteness properties to any other antirung `Qk`. -/
private theorem propagate_copy_to_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet Gx F)
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    (hno : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (i₀ : Fin m) {R : List V} {r s : V} (hR : IsPathFrom Gx R r s) (hRset : {v : V | v ∈ R} = F)
    (hrs : r ≠ s) (hrF : r ∈ F) (hsF : s ∈ F)
    {jb k : Fin n} (hbk : jb ≠ k) {Qb Qk : List V}
    (hQb : IsSRung Gxᶜ (T jb) Qb) (hQk : IsSRung Gxᶜ (T k) Qk)
    (hQball : ∀ v ∈ Qb, ∃ f ∈ F, Gx.Adj v f)
    (hsepA : ∃ zA ∈ Qb, Gx.Adj r zA ∧ ¬ Gx.Adj s zA)
    (hsepB : ∃ zB ∈ Qb, Gx.Adj s zB ∧ ¬ Gx.Adj r zB) :
    (∀ z ∈ Qk, ∃ (Sx : Set V × Set V × Set V) (a b : V),
      (ParallelStripAntistrip Gx Sx (T k) ∨ CoParallel Gx Sx (T k)) ∧
      a ∈ Sx.1 ∧ b ∈ Sx.2.2 ∧
      (Gx.Adj r z ↔ Gx.Adj a z) ∧ (Gx.Adj s z ↔ Gx.Adj b z)) ∧
    (∀ v ∈ interior R, ∀ z ∈ Qk, ¬ Gx.Adj v z) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨zA, hzAQ, hrzA, -⟩ := hsepA
  obtain ⟨zB, hzBQ, hszB, -⟩ := hsepB
  obtain ⟨Sx, c, d, R', r', s', hc, hd, hpar, hR', -, hRset', hco₁, hco₂, hint'⟩ :=
    oddPath_copying_ends_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hno
      i₀ hbk hQb hQk hQball
  have hmemF' : ∀ v : V, v ∈ F → v = r' ∨ v = s' ∨ v ∈ interior R' := by
    intro v hv
    by_cases h1 : v = r'
    · exact Or.inl h1
    · by_cases h2 : v = s'
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr
          ((mem_interior_iff_of_pathFrom hR').mpr ⟨hRset'.symm.subset hv, h1, h2⟩))
  have hrcase : r = r' ∨ r = s' := by
    rcases hmemF' r hrF with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hrzA (hint' h (Or.inl hzAQ))
  have hscase : s = r' ∨ s = s' := by
    rcases hmemF' s hsF with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hszB (hint' h (Or.inl hzBQ))
  have hIsub : ∀ v ∈ interior R, v ∈ interior R' := by
    intro v hv
    have hvF : v ∈ F := hRset ▸ interior_subset hv
    have hvne := (mem_interior_iff_of_pathFrom hR).mp hv
    rcases hmemF' v hvF with h | h | h
    · rcases hrcase with hr | hr
      · exact absurd (h.trans hr.symm) hvne.2.1
      · rcases hscase with hs | hs
        · exact absurd (h.trans hs.symm) hvne.2.2
        · exact absurd (hr.trans hs.symm) hrs
    · rcases hscase with hs | hs
      · rcases hrcase with hr | hr
        · exact absurd (hr.trans hs.symm) hrs
        · exact absurd (h.trans hr.symm) hvne.2.1
      · exact absurd (h.trans hs.symm) hvne.2.2
    · exact h
  refine ⟨fun z hz => ?_, fun v hv z hz => hint' (hIsub v hv) (Or.inr hz)⟩
  rcases hrcase with hr | hr
  · have hs : s = s' := hscase.elim (fun h => absurd (hr.trans h.symm) hrs) id
    exact ⟨Sx, c, d, hpar k, hc, hd, by rw [hr]; exact hco₁ z (Or.inr hz),
      by rw [hs]; exact hco₂ z (Or.inr hz)⟩
  · have hs : s = r' := hscase.elim id (fun h => absurd (hr.trans h.symm) hrs)
    refine ⟨reverseStrip Sx, d, c, ?_, ?_, ?_,
      by rw [hr]; exact hco₂ z (Or.inr hz), by rw [hs]; exact hco₁ z (Or.inr hz)⟩
    · rcases hpar k with h | h
      · exact Or.inr ((coParallel_reverseStrip_left _ _).mpr h)
      · exact Or.inl ((parallel_reverseStrip_left _ _).mpr h)
    · obtain ⟨A, C, B⟩ := Sx; exact hd
    · obtain ⟨A, C, B⟩ := Sx; exact hc

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` with nonlocal attachments equals `F`.
Suppose `F` has no neighbours on the strips, and every vertex of an antirung `Q` has a neighbour in
`F`. Then `F` is the vertex set of an odd path from `r` to `s ≠ r` whose interior has no neighbours
on the antistrips. Also, for every vertex `z` of an antistrip `Tₖ` there are a triple `(A, C, B)`,
parallel or co-parallel to `Tₖ`, and vertices `a ∈ A` and `b ∈ B`, such that `r` is adjacent to `z`
exactly when `a` is, and `s` is adjacent to `z` exactly when `b` is. -/
theorem oddPath_copying_ends_of_no_strip_neighbours [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet Gx F)
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    (hno : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    {j : Fin n} {Q : List V} (hQ : IsSRung Gxᶜ (T j) Q)
    (hQall : ∀ v ∈ Q, ∃ f ∈ F, Gx.Adj v f) :
    ∃ (R : List V) (r s : V), IsPathFrom Gx R r s ∧ Odd (pathLength R) ∧
      {v : V | v ∈ R} = F ∧ r ≠ s ∧
      (∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) →
        ∃ (Sx : Set V × Set V × Set V) (a b : V),
          (ParallelStripAntistrip Gx Sx (T k) ∨ CoParallel Gx Sx (T k)) ∧
          a ∈ Sx.1 ∧ b ∈ Sx.2.2 ∧
          (Gx.Adj r z ↔ Gx.Adj a z) ∧ (Gx.Adj s z ↔ Gx.Adj b z)) ∧
      (∀ k : Fin n,
        Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, hantis, -, -, -, -, -, hm2, hn2, -⟩ := id hL
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨j', hjj'⟩ : ∃ j' : Fin n, j ≠ j' := by
    by_cases hj : (j : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have : (j : ℕ) = 1 := congrArg Fin.val h
      omega
    · exact ⟨⟨0, by omega⟩, fun h => hj (congrArg Fin.val h)⟩
  obtain ⟨Q', hQ'⟩ := IsStrip.exists_sRung (hantis j' : IsStrip Gxᶜ (T j'))
  obtain ⟨Sx₀, c₀, d₀, R, r, s, hc₀, hd₀, hpar₀, hR, hodd, hRset, hcopy₁, hcopy₂, hint⟩ :=
    oddPath_copying_ends_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hno
      i₀ hjj' hQ hQ' hQall
  have hrs : r ≠ s := isPathFrom_ends_ne hR (by obtain ⟨t, ht⟩ := hodd; omega)
  have hrF : r ∈ F := by rw [← hRset]; exact mem_of_head?_eq_some hR.head?_eq
  have hsF : s ∈ F := by rw [← hRset]; exact mem_of_getLast?_eq_some hR.getLast?_eq
  have hQ'all : ∀ v ∈ Q', ∃ f ∈ F, Gx.Adj v f := by
    intro v hv
    rcases adj_or_adj_of_parallel_or_coParallel (hpar₀ j') hc₀ hd₀ v
        (mem_stripVertices_of_isSRung hQ' hv) with h | h
    · exact ⟨r, hrF, ((hcopy₁ v (Or.inr hv)).mpr h).symm⟩
    · exact ⟨s, hsF, ((hcopy₂ v (Or.inr hv)).mpr h).symm⟩
  have hsep : ∀ (jb : Fin n) (Qb : List V), IsSRung Gxᶜ (T jb) Qb →
      (∀ z ∈ Qb, (Gx.Adj r z ↔ Gx.Adj c₀ z)) → (∀ z ∈ Qb, (Gx.Adj s z ↔ Gx.Adj d₀ z)) →
      (∃ zA ∈ Qb, Gx.Adj r zA ∧ ¬ Gx.Adj s zA) ∧ (∃ zB ∈ Qb, Gx.Adj s zB ∧ ¬ Gx.Adj r zB) := by
    intro jb Qb hQb h1 h2
    obtain ⟨zA, hzA, zB, hzB, hazA, hbzA, hbzB, hazB⟩ :=
      exists_separating_pair_on_antirung (hpar₀ jb) hc₀ hd₀ hQb
    exact ⟨⟨zA, hzA, (h1 zA hzA).mpr hazA, fun h => hbzA ((h2 zA hzA).mp h)⟩,
      ⟨zB, hzB, (h2 zB hzB).mpr hbzB, fun h => hazB ((h1 zB hzB).mp h)⟩⟩
  have hbQ : (∀ z ∈ Q, (Gx.Adj r z ↔ Gx.Adj c₀ z)) ∧ (∀ z ∈ Q, (Gx.Adj s z ↔ Gx.Adj d₀ z)) :=
    ⟨fun z hz => hcopy₁ z (Or.inl hz), fun z hz => hcopy₂ z (Or.inl hz)⟩
  have hbQ' : (∀ z ∈ Q', (Gx.Adj r z ↔ Gx.Adj c₀ z)) ∧ (∀ z ∈ Q', (Gx.Adj s z ↔ Gx.Adj d₀ z)) :=
    ⟨fun z hz => hcopy₁ z (Or.inr hz), fun z hz => hcopy₂ z (Or.inr hz)⟩
  have hall : ∀ (k : Fin n) (Qk : List V), IsSRung Gxᶜ (T k) Qk →
      (∀ z ∈ Qk, ∃ (Sx : Set V × Set V × Set V) (a b : V),
        (ParallelStripAntistrip Gx Sx (T k) ∨ CoParallel Gx Sx (T k)) ∧
        a ∈ Sx.1 ∧ b ∈ Sx.2.2 ∧
        (Gx.Adj r z ↔ Gx.Adj a z) ∧ (Gx.Adj s z ↔ Gx.Adj b z)) ∧
      (∀ v ∈ interior R, ∀ z ∈ Qk, ¬ Gx.Adj v z) := by
    intro k Qk hQk
    by_cases hkj : k = j
    · subst k
      exact propagate_copy_to_antirung hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hno
        i₀ hR hRset hrs hrF hsF hjj'.symm hQ' hQk hQ'all
        (hsep j' Q' hQ' hbQ'.1 hbQ'.2).1 (hsep j' Q' hQ' hbQ'.1 hbQ'.2).2
    · exact propagate_copy_to_antirung hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hno
        i₀ hR hRset hrs hrF hsF (Ne.symm hkj) hQ hQk hQall
        (hsep j Q hQ hbQ.1 hbQ.2).1 (hsep j Q hQ hbQ.1 hbQ.2).2
  refine ⟨R, r, s, hR, hodd, hRset, hrs, ?_, ?_⟩
  · intro k z hz
    obtain ⟨Qk, hQk, hzQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hz
    exact (hall k Qk hQk).1 z hzQ
  · intro k v hv z hz
    obtain ⟨Qk, hQk, hzQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hz
    exact (hall k Qk hQk).2 v hv z hzQ

end PaperLib.PerfectGraph
