/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.AntipathAcrossPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEndsPath.EvenLength
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Arcs
import Mathlib.Tactic.TypeStar

/-!
# An even antipath between consecutive vertices of a hole

Let `G` be in `F₆`, let `C` be a hole `p₁-⋯-pₘ` with `m ≥ 6`, and let `Q` be an antipath
`p₁-q₁-⋯-qₙ-p₂` of even length at least four. This file shows that at most one of `p₃, …, pₘ` is
complete to `{q₁, …, q_{n-1}}` or to `{q₂, …, qₙ}`, and that such a vertex is `p₃` or `pₘ`. The
proof uses the results on antipaths across an edge of a path and on paths of a hole between complete
vertices. It rules out the other cases by closing parts of `Q` into odd antiholes.

## Main results

* `subsingleton_hole_vertices_complete_to_antipath`: at most one such vertex, at an end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Odd-antihole closures -/

/-- Adjacency in the complement graph implies non-adjacency in the original graph. -/
private theorem not_adj_of_compl_adj {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) :
    ¬ G.Adj u v := by
  rw [SimpleGraph.compl_adj] at h; exact h.2

/-- An odd antipath whose ends are nonadjacent to `w` and whose interior is adjacent to `w`
closes with `w` into an odd antihole, contradicting Berge. -/
private theorem odd_antihole_absurd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {R : List V} {u v w : V} (hR : IsAntipathFrom G R u v) (hlen : 2 ≤ pathLength R)
    (hwune : w ≠ u) (hwu : ¬ G.Adj w u) (hwvne : w ≠ v) (hwv : ¬ G.Adj w v)
    (hwR : w ∉ R) (hwint : ∀ y ∈ interior R, G.Adj w y)
    (hodd : Odd (pathLength R)) : False := by
  classical
  have := Fintype.ofFinite V
  have hhole : IsHoleList Gᶜ (w :: R) :=
    isHoleList_of_path_add_vertex (G := Gᶜ) hR hlen
      (by rw [SimpleGraph.compl_adj]; exact ⟨hwune, hwu⟩)
      (by rw [SimpleGraph.compl_adj]; exact ⟨hwvne, hwv⟩) hwR
      (fun y hy hc => not_adj_of_compl_adj hc (hwint y hy))
  have hev := hBerge.even_of_isHoleList_compl hhole
  rw [holeLength_cons _ (path_ne_nil hR.1)] at hev
  obtain ⟨k, hk⟩ := hev
  obtain ⟨j, hj⟩ := hodd
  omega

/-- An even antipath with two nonadjacent vertices attached to its opposite ends closes into an
odd antihole, contradicting Berge. -/
private theorem odd_antihole_absurd_two [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {R : List V} {u v s t : V} (hR : IsAntipathFrom G R u v) (hlen : 1 ≤ pathLength R)
    (hsune : s ≠ u) (hsu : ¬ G.Adj s u) (htvne : t ≠ v) (htv : ¬ G.Adj t v)
    (hstne : s ≠ t) (hst : ¬ G.Adj s t)
    (hsR : s ∉ R) (htR : t ∉ R) (hsv : G.Adj s v) (htu : G.Adj t u)
    (hsint : ∀ y ∈ interior R, G.Adj s y) (htint : ∀ y ∈ interior R, G.Adj t y)
    (hpar : Even (pathLength R)) : False := by
  classical
  have := Fintype.ofFinite V
  have hhole : IsHoleList Gᶜ (t :: s :: R) :=
    isHoleList_of_path_add_two_vertices (G := Gᶜ) hR hlen
      (by rw [SimpleGraph.compl_adj]; exact ⟨hsune, hsu⟩)
      (by rw [SimpleGraph.compl_adj]; exact ⟨htvne, htv⟩)
      (by rw [SimpleGraph.compl_adj]; exact ⟨hstne, hst⟩) hsR htR
      (fun hc => not_adj_of_compl_adj hc hsv)
      (fun hc => not_adj_of_compl_adj hc htu)
      (fun y hy hc => not_adj_of_compl_adj hc (hsint y hy))
      (fun y hy hc => not_adj_of_compl_adj hc (htint y hy))
  have hev := hBerge.even_of_isHoleList_compl hhole
  rw [holeLength_cons_cons _ _ (path_ne_nil hR.1)] at hev
  obtain ⟨k, hk⟩ := hev
  obtain ⟨j, hj⟩ := hpar
  omega

/-! ### Setup for an even antipath across a hole edge -/

/-- The set of all interior vertices of `Q` except the last. -/
private abbrev dropLastSet (Q : List V) : Set V :=
  {x : V | x ∈ (interior Q).dropLast}

/-- The set of all interior vertices of `Q` except the first. -/
private abbrev tailSet (Q : List V) : Set V :=
  {x : V | x ∈ (interior Q).tail}

/-- A vertex is complete to either the prefix or the suffix of `interior Q`. -/
private abbrev CompleteEither (G : SimpleGraph V) (Q : List V) (w : V) : Prop :=
  VertexComplete G w (dropLastSet Q) ∨ VertexComplete G w (tailSet Q)

/-- Standing hypotheses for a hole `C` with rim `D` and an even antipath `Q` between `D 0`
and `D 1`. -/
private structure HoleAntipathCtx (G : SimpleGraph V) (C : List V) (m : ℕ) (D : ℕ → V)
    (Q : List V) (n : ℕ) : Prop where
  hG : InF6 G
  hC : IsHoleList G C
  hCm : C.length = m
  hm : 6 ≤ m
  hD : ∀ t : ℕ, C[(0 + t) % C.length]? = some (D t)
  hQp : IsPathFrom Gᶜ Q (D 0) (D 1)
  hQn : Q.length = n + 2
  hn3 : 3 ≤ n
  hQeven : Even (pathLength Q)

section HoleAntipathHelpers

variable {G : SimpleGraph V} {C : List V} {m : ℕ} {D : ℕ → V} {Q : List V} {n : ℕ}

/-- Every graph in `F₆` is Berge. -/
private theorem HoleAntipathCtx.isBerge (ctx : HoleAntipathCtx G C m D Q n) : IsBerge G := by
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := ctx.hG
  exact hBerge

/-- The hole `C` has positive length. -/
private theorem HoleAntipathCtx.cLen_pos (ctx : HoleAntipathCtx G C m D Q n) :
    0 < C.length := by
  have := ctx.hCm; have := ctx.hm; omega

/-- The hole length `m` is even. -/
private theorem HoleAntipathCtx.even_m [Finite V] (ctx : HoleAntipathCtx G C m D Q n) :
    Even m := by
  have := Fintype.ofFinite V
  have h := ctx.isBerge.even_of_isHoleList ctx.hC
  simpa [holeLength, ctx.hCm] using h

/-- The number `n` of interior vertices of `Q` is odd. -/
private theorem HoleAntipathCtx.odd_n (ctx : HoleAntipathCtx G C m D Q n) : Odd n := by
  have hpl : pathLength Q = n + 1 := by
    have := pathLength.eq_1 Q; have := ctx.hQn; omega
  have hev := ctx.hQeven
  rw [hpl] at hev
  obtain ⟨k, hk⟩ := hev
  exact ⟨k - 1, by omega⟩

/-- Adjacency characterization along the rim `D`. -/
private theorem HoleAntipathCtx.rim_adj (ctx : HoleAntipathCtx G C m D Q n)
    {a b : ℕ} (ha : a < m) (hb : b < m) :
    G.Adj (D a) (D b) ↔
      (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = m - 1) ∨ (b = 0 ∧ a = m - 1)) :=
  PerfectGraph.rim_adj ctx.hC ctx.cLen_pos ctx.hD ctx.hCm ha hb

/-- Distinct indices below `m` give distinct rim vertices. -/
private theorem HoleAntipathCtx.rim_ne (ctx : HoleAntipathCtx G C m D Q n)
    {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) : D a ≠ D b :=
  PerfectGraph.rim_ne ctx.hC ctx.cLen_pos ctx.hD ctx.hCm ha hb hab

/-- Every rim value lies on `C`. -/
private theorem HoleAntipathCtx.rim_mem (ctx : HoleAntipathCtx G C m D Q n) (t : ℕ) :
    D t ∈ C :=
  PerfectGraph.rim_mem ctx.cLen_pos ctx.hD t

/-- Every vertex of `C` is `D t` for some `t < m`. -/
private theorem HoleAntipathCtx.rim_surj (ctx : HoleAntipathCtx G C m D Q n)
    {z : V} (hz : z ∈ C) : ∃ t, t < m ∧ z = D t :=
  PerfectGraph.rim_surj ctx.hC ctx.cLen_pos ctx.hD ctx.hCm hz

/-- The rim `D` is periodic with period `m`. -/
private theorem HoleAntipathCtx.rim_add_m (ctx : HoleAntipathCtx G C m D Q n) (k : ℕ) :
    D (m + k) = D k :=
  rim_congr ctx.hD (by rw [ctx.hCm]; exact Nat.add_mod_left m k)

/-- The rim wraps around at `m` to `D 0`. -/
private theorem HoleAntipathCtx.rim_m (ctx : HoleAntipathCtx G C m D Q n) : D m = D 0 :=
  rim_congr ctx.hD (by rw [ctx.hCm, Nat.mod_self, Nat.zero_mod])

/-- The first vertex of `Q` is `D 0`. -/
private theorem HoleAntipathCtx.getElem_zero_Q (ctx : HoleAntipathCtx G C m D Q n) :
    Q[0]'(by have := ctx.hQn; omega) = D 0 :=
  getElem_zero_of_head? ctx.hQp.2.1 (by have := ctx.hQn; omega)

/-- The last vertex of `Q` is `D 1`. -/
private theorem HoleAntipathCtx.getElem_last_Q (ctx : HoleAntipathCtx G C m D Q n) :
    Q[n + 1]'(by have := ctx.hQn; omega) = D 1 := by
  have hpos : 0 < Q.length := path_length_pos ctx.hQp.1
  have h := getElem_last_of_getLast? ctx.hQp.2.2 hpos
  rw [getElem_congr_idx Q (show n + 1 < Q.length by have := ctx.hQn; omega)
    (show Q.length - 1 < Q.length by omega) (by have := ctx.hQn; omega)]
  exact h

/-- Distinct indices in `Q` give distinct vertices. -/
private theorem HoleAntipathCtx.ne_Q (ctx : HoleAntipathCtx G C m D Q n)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length) (hij : i ≠ j) :
    Q[i]'hi ≠ Q[j]'hj :=
  path_ne_of_ne_index ctx.hQp.1 hi hj hij

/-- Non-consecutive positions on the antipath `Q` are adjacent in `G`. -/
private theorem HoleAntipathCtx.adj_Q (ctx : HoleAntipathCtx G C m D Q n)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length)
    (hij : i ≠ j) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) : G.Adj (Q[i]'hi) (Q[j]'hj) := by
  have ⟨⟨_, _, hQadj⟩, _, _⟩ := ctx.hQp
  by_contra hc
  exact absurd ((hQadj i j hi hj).mp
    (by rw [SimpleGraph.compl_adj]; exact ⟨ctx.ne_Q i j hi hj hij, hc⟩)) (by omega)

/-- Consecutive positions on the antipath `Q` are nonadjacent in `G`. -/
private theorem HoleAntipathCtx.not_adj_Q (ctx : HoleAntipathCtx G C m D Q n)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length)
    (hc : i + 1 = j ∨ j + 1 = i) : ¬ G.Adj (Q[i]'hi) (Q[j]'hj) := by
  have ⟨⟨_, _, hQadj⟩, _, _⟩ := ctx.hQp
  exact not_adj_of_compl_adj ((hQadj i j hi hj).mpr hc)

/-- Indexing into `interior Q` shifts indices by one. -/
private theorem HoleAntipathCtx.getElem_interior_Q (ctx : HoleAntipathCtx G C m D Q n)
    (j : ℕ) (hj : j < n) :
    (interior Q)[j]'(by have := length_interior Q; have := ctx.hQn; omega) =
      Q[j + 1]'(by have := ctx.hQn; omega) := by
  simp only [interior, List.getElem_dropLast, List.getElem_tail]

/-- Membership in `dropLastSet Q` corresponds to indices `1 ≤ i ≤ n - 1` of `Q`. -/
private theorem HoleAntipathCtx.mem_dropLastSet_iff (ctx : HoleAntipathCtx G C m D Q n) (x : V) :
    x ∈ dropLastSet Q ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ i + 1 ≤ n ∧ Q[i]'hi = x := by
  have hlen : (interior Q).length = n := by
    have := length_interior Q; have := ctx.hQn; omega
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    rw [List.length_dropLast] at hj
    refine ⟨j + 1, by have := ctx.hQn; omega, by omega, by omega, ?_⟩
    rw [← hje, List.getElem_dropLast, ctx.getElem_interior_Q j (by omega)]
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 1 < ((interior Q).dropLast).length := by
      rw [List.length_dropLast]; omega
    have he : ((interior Q).dropLast)[i - 1]'hj = Q[i]'hi := by
      rw [List.getElem_dropLast, ctx.getElem_interior_Q (i - 1) (by omega)]
      exact getElem_congr_idx Q (by have := ctx.hQn; omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Membership in `tailSet Q` corresponds to indices `2 ≤ i ≤ n` of `Q`. -/
private theorem HoleAntipathCtx.mem_tailSet_iff (ctx : HoleAntipathCtx G C m D Q n) (x : V) :
    x ∈ tailSet Q ↔
      ∃ (i : ℕ) (hi : i < Q.length), 2 ≤ i ∧ i ≤ n ∧ Q[i]'hi = x := by
  have hlen : (interior Q).length = n := by
    have := length_interior Q; have := ctx.hQn; omega
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    rw [List.length_tail] at hj
    refine ⟨j + 2, by have := ctx.hQn; omega, by omega, by omega, ?_⟩
    rw [← hje, List.getElem_tail, ctx.getElem_interior_Q (j + 1) (by omega)]
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 2 < ((interior Q).tail).length := by
      rw [List.length_tail]; omega
    have he : ((interior Q).tail)[i - 2]'hj = Q[i]'hi := by
      rw [List.getElem_tail, ctx.getElem_interior_Q (i - 2 + 1) (by omega)]
      exact getElem_congr_idx Q (by have := ctx.hQn; omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Membership in `interior Q` corresponds to indices `1 ≤ i ≤ n` of `Q`. -/
private theorem HoleAntipathCtx.mem_interior_Q_iff (ctx : HoleAntipathCtx G C m D Q n) (x : V) :
    x ∈ interior Q ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ i ≤ n ∧ Q[i]'hi = x := by
  have hlen : (interior Q).length = n := by
    have := length_interior Q; have := ctx.hQn; omega
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    exact ⟨j + 1, by have := ctx.hQn; omega, by omega, by omega,
      by rw [← hje, ctx.getElem_interior_Q j (by omega)]⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 1 < (interior Q).length := by omega
    have he : (interior Q)[i - 1]'hj = Q[i]'hi := by
      rw [ctx.getElem_interior_Q (i - 1) (by omega)]
      exact getElem_congr_idx Q (by have := ctx.hQn; omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Completeness to `dropLastSet Q` in terms of indices of `Q`. -/
private theorem HoleAntipathCtx.vc_dropLast_iff (ctx : HoleAntipathCtx G C m D Q n) (w : V) :
    VertexComplete G w (dropLastSet Q) ↔
      ∀ (i : ℕ) (hi : i < Q.length), 1 ≤ i → i + 1 ≤ n → G.Adj w (Q[i]'hi) := by
  constructor
  · intro h i hi h1 h2
    exact h _ ((ctx.mem_dropLastSet_iff _).mpr ⟨i, hi, h1, h2, rfl⟩)
  · intro h y hy
    obtain ⟨i, hi, h1, h2, rfl⟩ := (ctx.mem_dropLastSet_iff y).mp hy
    exact h i hi h1 h2

/-- Completeness to `tailSet Q` in terms of indices of `Q`. -/
private theorem HoleAntipathCtx.vc_tail_iff (ctx : HoleAntipathCtx G C m D Q n) (w : V) :
    VertexComplete G w (tailSet Q) ↔
      ∀ (i : ℕ) (hi : i < Q.length), 2 ≤ i → i ≤ n → G.Adj w (Q[i]'hi) := by
  constructor
  · intro h i hi h1 h2
    exact h _ ((ctx.mem_tailSet_iff _).mpr ⟨i, hi, h1, h2, rfl⟩)
  · intro h y hy
    obtain ⟨i, hi, h1, h2, rfl⟩ := (ctx.mem_tailSet_iff y).mp hy
    exact h i hi h1 h2

/-- The set `dropLastSet Q` is anticonnected. -/
private theorem HoleAntipathCtx.anticonnected_dropLast (ctx : HoleAntipathCtx G C m D Q n) :
    AnticonnectedSet G (dropLastSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  have hset : dropLastSet Q = {x : V | x ∈ (Q.drop 1).take (n - 1 - 1 + 1)} := by
    ext y
    rw [ctx.mem_dropLastSet_iff y, Set.mem_ofPred_eq, mem_slice_iff Q (show 1 ≤ n - 1 by omega)
      (show n - 1 < Q.length by omega)]
    constructor
    · rintro ⟨i, hi, h1, h2, rfl⟩; exact ⟨i, hi, h1, by omega, rfl⟩
    · rintro ⟨i, hi, h1, h2, rfl⟩; exact ⟨i, hi, h1, by omega, rfl⟩
  rw [hset]
  exact anticonnectedSet_setOf_mem_of_isAntipathList
    (isPathList_slice ctx.hQp.1 (show 1 < n - 1 by omega) (show n - 1 < Q.length by omega))

/-- The set `tailSet Q` is anticonnected. -/
private theorem HoleAntipathCtx.anticonnected_tail (ctx : HoleAntipathCtx G C m D Q n) :
    AnticonnectedSet G (tailSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  have hset : tailSet Q = {x : V | x ∈ (Q.drop 2).take (n - 2 + 1)} := by
    ext y
    rw [ctx.mem_tailSet_iff y, Set.mem_ofPred_eq, mem_slice_iff Q (show 2 ≤ n by omega)
      (show n < Q.length by omega)]
  rw [hset]
  exact anticonnectedSet_setOf_mem_of_isAntipathList
    (isPathList_slice ctx.hQp.1 (show 2 < n by omega) (show n < Q.length by omega))

/-- `D 1` is complete to `dropLastSet Q`. -/
private theorem HoleAntipathCtx.vc_dropLast_one (ctx : HoleAntipathCtx G C m D Q n) :
    VertexComplete G (D 1) (dropLastSet Q) := by
  have hQn := ctx.hQn
  refine (ctx.vc_dropLast_iff (D 1)).mpr (fun k hk _ h2 => ?_)
  rw [← ctx.getElem_last_Q]
  exact ctx.adj_Q (n + 1) k (by omega) hk (by omega) (by omega) (by omega)

/-- `D 0` is complete to `tailSet Q`. -/
private theorem HoleAntipathCtx.vc_tail_zero (ctx : HoleAntipathCtx G C m D Q n) :
    VertexComplete G (D 0) (tailSet Q) := by
  have hQn := ctx.hQn
  refine (ctx.vc_tail_iff (D 0)).mpr (fun k hk h1 _ => ?_)
  rw [← ctx.getElem_zero_Q]
  exact ctx.adj_Q 0 k (by omega) hk (by omega) (by omega) (by omega)

/-- `D 0` is not complete to `dropLastSet Q`. -/
private theorem HoleAntipathCtx.not_vc_dropLast_zero (ctx : HoleAntipathCtx G C m D Q n) :
    ¬ VertexComplete G (D 0) (dropLastSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  intro h
  have hadj := (ctx.vc_dropLast_iff (D 0)).mp h 1 (by omega) (by omega) (by omega)
  rw [← ctx.getElem_zero_Q] at hadj
  exact ctx.not_adj_Q 0 1 (by omega) (by omega) (Or.inl rfl) hadj

/-- `D 1` is not complete to `tailSet Q`. -/
private theorem HoleAntipathCtx.not_vc_tail_one (ctx : HoleAntipathCtx G C m D Q n) :
    ¬ VertexComplete G (D 1) (tailSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  intro h
  have hadj := (ctx.vc_tail_iff (D 1)).mp h n (by omega) (by omega) (by omega)
  rw [← ctx.getElem_last_Q] at hadj
  exact ctx.not_adj_Q (n + 1) n (by omega) (by omega) (Or.inr rfl) hadj

/-- `Q[n]` is not complete to `dropLastSet Q`. -/
private theorem HoleAntipathCtx.not_vc_dropLast_qn (ctx : HoleAntipathCtx G C m D Q n) :
    ¬ VertexComplete G (Q[n]'(by have := ctx.hQn; omega)) (dropLastSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  intro h
  exact ctx.not_adj_Q n (n - 1) (by omega) (by omega) (Or.inr (by omega))
    ((ctx.vc_dropLast_iff _).mp h (n - 1) (by omega) (by omega) (by omega))

/-- `Q[1]` is not complete to `tailSet Q`. -/
private theorem HoleAntipathCtx.not_vc_tail_q1 (ctx : HoleAntipathCtx G C m D Q n) :
    ¬ VertexComplete G (Q[1]'(by have := ctx.hQn; omega)) (tailSet Q) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  intro h
  exact ctx.not_adj_Q 1 2 (by omega) (by omega) (Or.inl rfl)
    ((ctx.vc_tail_iff _).mp h 2 (by omega) (by omega) (by omega))

/-- Any interior vertex of `Q` that lies on the hole `C` must sit at `D 2` or `D (m - 1)`. -/
private theorem HoleAntipathCtx.pos_of_mem_hole (ctx : HoleAntipathCtx G C m D Q n)
    (k : ℕ) (hk : k < Q.length) (hk1 : 1 ≤ k) (hkn : k ≤ n) (s : ℕ) (hs : s < m)
    (hks : Q[k]'hk = D s) : (2 ≤ k → s = m - 1) ∧ (k + 1 ≤ n → s = 2) := by
  have hQn := ctx.hQn; have hm := ctx.hm
  have hs0 : s ≠ 0 := by
    intro h; subst h
    exact ctx.ne_Q k 0 hk (by omega) (by omega) (by rw [hks, ctx.getElem_zero_Q])
  have hs1 : s ≠ 1 := by
    intro h; subst h
    exact ctx.ne_Q k (n + 1) hk (by omega) (by omega) (by rw [hks, ctx.getElem_last_Q])
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have hadj : G.Adj (D s) (D 0) := by
      rw [← hks, ← ctx.getElem_zero_Q]
      exact ctx.adj_Q k 0 hk (by omega) (by omega) (by omega) (by omega)
    have := (ctx.rim_adj hs (show 0 < m by omega)).mp hadj
    omega
  · have hadj : G.Adj (D s) (D 1) := by
      rw [← hks, ← ctx.getElem_last_Q]
      exact ctx.adj_Q k (n + 1) hk (by omega) (by omega) (by omega) (by omega)
    have := (ctx.rim_adj hs (show 1 < m by omega)).mp hadj
    omega

/-- A rim arc of length at least two whose ends are complete to an anticonnected set off `C`
and whose interior has no complete vertex has even length. -/
private theorem HoleAntipathCtx.even_sub_of_complete_rimArc [Finite V]
    (ctx : HoleAntipathCtx G C m D Q n)
    (Z : Set V) (hZC : ∀ y ∈ Z, y ∉ C) (hZanti : AnticonnectedSet G Z)
    (a b : ℕ) (hab : a < b) (hlen : b - a + 2 ≤ m) (hlen2 : 1 < b - a)
    (hA : VertexComplete G (D a) Z) (hB : VertexComplete G (D b) Z)
    (hint : ∀ s, a < s → s < b → ¬ VertexComplete G (D s) Z) : Even (b - a) := by
  have hP : IsPathFrom G (rimArc C 0 a b) (D a) (D b) :=
    rimArc_isPathFrom_of_le ctx.hC ctx.cLen_pos ctx.hD ctx.hCm (le_of_lt hab) hlen
  have hplen : pathLength (rimArc C 0 a b) = b - a := by
    rw [pathLength.eq_1, rimArc_length C 0 a b (by have := ctx.hCm; omega)]
    omega
  have h := even_pathLength_of_complete_ends_on_hole G ctx.hG C ctx.hC Z hZC hZanti
    (rimArc C 0 a b) (D a) (D b) hP
    ⟨0 + a, Or.inl (List.take_prefix _ _)⟩ (by rw [hplen]; omega) hA hB ?_
  · rw [hplen] at h; exact h
  · intro w hw hwc
    obtain ⟨hwd1, hwd2, hwd3⟩ := (mem_interior_iff_of_pathFrom hP).mp hw
    obtain ⟨s, hs1, hs2, rfl⟩ :=
      (mem_rimArc_iff ctx.cLen_pos ctx.hD ctx.hCm (le_of_lt hab) (by omega)).mp hwd1
    have hsa : s ≠ a := fun h => hwd2 (by rw [h])
    have hsb : s ≠ b := fun h => hwd3 (by rw [h])
    exact hint s (by omega) (by omega) hwc

/-- The prefix slice `Q[0..n]` is an antipath of odd length `n`. -/
private theorem HoleAntipathCtx.prefix_slice_antipath (ctx : HoleAntipathCtx G C m D Q n) :
    IsAntipathFrom G ((Q.drop 0).take (n - 0 + 1))
      (Q[0]'(by have := ctx.hQn; omega)) (Q[n]'(by have := ctx.hQn; omega)) ∧
      pathLength ((Q.drop 0).take (n - 0 + 1)) = n := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  refine ⟨isPathFrom_slice ctx.hQp.1 (show 0 < n by omega) (show n < Q.length by omega), ?_⟩
  rw [pathLength.eq_1, length_slice Q (show (0 : ℕ) ≤ n by omega) (show n < Q.length by omega)]
  omega

/-- The suffix slice `Q[1..n+1]` is an antipath of odd length `n`. -/
private theorem HoleAntipathCtx.suffix_slice_antipath (ctx : HoleAntipathCtx G C m D Q n) :
    IsAntipathFrom G ((Q.drop 1).take (n + 1 - 1 + 1))
      (Q[1]'(by have := ctx.hQn; omega)) (Q[n + 1]'(by have := ctx.hQn; omega)) ∧
      pathLength ((Q.drop 1).take (n + 1 - 1 + 1)) = n := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3
  refine ⟨isPathFrom_slice ctx.hQp.1 (show 1 < n + 1 by omega)
      (show n + 1 < Q.length by omega), ?_⟩
  rw [pathLength.eq_1,
    length_slice Q (show (1 : ℕ) ≤ n + 1 by omega) (show n + 1 < Q.length by omega)]
  omega

/-! ### Case where an interior vertex of `Q` lies on `C` -/

section FiniteHelpers

variable [Finite V]

/-- When `Q[1] = D 2` and all later interior vertices of `Q` avoid `C`, `D 3` is not complete
to either `dropLastSet Q` or `tailSet Q`. -/
private theorem HoleAntipathCtx.not_complete_three_of_q1_eq_p3
    (ctx : HoleAntipathCtx G C m D Q n)
    (hi : 1 < Q.length) (hteq : Q[1]'hi = D 2)
    (hother : ∀ (k : ℕ) (hk : k < Q.length), 2 ≤ k → k ≤ n → Q[k]'hk ∉ C) :
    ¬ CompleteEither G Q (D 3) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  intro hP
  have hZ2C : ∀ y : V, y ∈ tailSet Q → y ∉ C := by
    intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ := (ctx.mem_tailSet_iff y).mp hy
    exact hother k hk hk1 hkn
  have hPrev : IsPathFrom G (rimArc C 0 0 3).reverse (D 3) (D 0) :=
    rimArc_reverse_isPathFrom ctx.hC ctx.cLen_pos ctx.hD ctx.hCm (by omega) (by omega)
  have hplen : pathLength (rimArc C 0 0 3).reverse = 3 := by
    rw [pathLength_reverse, pathLength.eq_1, rimArc_length C 0 0 3 (by have := ctx.hCm; omega)]
  have hnVC2 : ¬ VertexComplete G (D 3) (tailSet Q) := by
    intro hc
    have h155 := even_pathLength_of_complete_ends_on_hole G ctx.hG C ctx.hC
      (tailSet Q) hZ2C ctx.anticonnected_tail
      (rimArc C 0 0 3).reverse (D 3) (D 0) hPrev
      ⟨0 + 0, Or.inr (by rw [List.reverse_reverse]; exact List.take_prefix _ _)⟩
      (by rw [hplen]; omega) hc ctx.vc_tail_zero ?_
    · rw [hplen] at h155; obtain ⟨k, hk⟩ := h155; omega
    · intro w hw hwc
      rw [mem_interior_reverse] at hw
      obtain ⟨s, hs1, hs2, rfl⟩ :=
        (mem_rimArc_iff ctx.cLen_pos ctx.hD ctx.hCm (show (0 : ℕ) ≤ 3 by omega)
          (by omega)).mp (interior_subset hw)
      obtain ⟨_, hne0, hne3⟩ := (mem_interior_iff_of_pathFrom
        (rimArc_isPathFrom_of_le ctx.hC ctx.cLen_pos ctx.hD ctx.hCm
          (show (0 : ℕ) ≤ 3 by omega) (by omega))).mp hw
      have hs12 : s = 1 ∨ s = 2 := by
        rcases Nat.lt_or_ge s 1 with h | h
        · exact absurd (by rw [show s = 0 by omega]) hne0
        rcases Nat.lt_or_ge s 3 with h' | h'
        · omega
        · exact absurd (by rw [show s = 3 by omega]) hne3
      rcases hs12 with rfl | rfl
      · exact ctx.not_vc_tail_one hwc
      · exact ctx.not_vc_tail_q1 (by rw [hteq]; exact hwc)
  have hVC1 : VertexComplete G (D 3) (dropLastSet Q) := hP.resolve_right hnVC2
  have hnadjqn : ¬ G.Adj (D 3) (Q[n]'(by omega)) := by
    intro hadj
    refine hnVC2 ((ctx.vc_tail_iff _).mpr fun k hk h2 h3 => ?_)
    rcases Nat.lt_or_ge k n with h | h
    · exact hVC1 _ ((ctx.mem_dropLastSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)
    · rw [getElem_congr_idx Q hk (show n < Q.length by omega) (by omega)]; exact hadj
  obtain ⟨hslice, hsl⟩ := ctx.prefix_slice_antipath
  refine odd_antihole_absurd (w := D 3) ctx.isBerge hslice (by omega) ?_ ?_ ?_ hnadjqn ?_ ?_
    (by rw [hsl]; exact ctx.odd_n)
  · rw [ctx.getElem_zero_Q]; exact ctx.rim_ne (by omega) (by omega) (by omega)
  · rw [ctx.getElem_zero_Q]
    intro hadj
    have := (ctx.rim_adj (show 3 < m by omega) (show 0 < m by omega)).mp hadj
    omega
  · exact fun h => hother n (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem 3)
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (0 : ℕ) ≤ n by omega) (show n < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge k 1 with h | h
    · have he : Q[0]'(by omega) = D 3 := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_zero_Q] at he
      exact ctx.rim_ne (by omega) (by omega) (by omega) he
    rcases Nat.lt_or_ge k 2 with h' | h'
    · have he : Q[1]'hi = D 3 := by
        rw [← hke]; exact getElem_congr_idx Q hi hk (by omega)
      rw [hteq] at he
      exact ctx.rim_ne (show (2 : ℕ) < m by omega) (show (3 : ℕ) < m by omega) (by omega) he
    · exact hother k hk h' hkn (hke ▸ ctx.rim_mem 3)
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 0 < n by omega)
        (show n < Q.length by omega)).mp hy
    exact hVC1 _ ((ctx.mem_dropLastSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)

/-- When `Q[1] = D 2` and all later interior vertices of `Q` avoid `C`, no `D t'` with
`4 ≤ t' < m` is complete to `dropLastSet Q` or `tailSet Q`. -/
private theorem HoleAntipathCtx.not_complete_ge_four_of_q1_eq_p3
    (ctx : HoleAntipathCtx G C m D Q n)
    (hi : 1 < Q.length) (hteq : Q[1]'hi = D 2)
    (hother : ∀ (k : ℕ) (hk : k < Q.length), 2 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (t' : ℕ) (h4 : 4 ≤ t') (htm' : t' < m) : ¬ CompleteEither G Q (D t') := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  intro hP
  have hnadjq1 : ¬ G.Adj (D t') (Q[1]'hi) := by
    rw [hteq]
    intro hadj
    have := (ctx.rim_adj htm' (show 2 < m by omega)).mp hadj
    omega
  have hVC2' : VertexComplete G (D t') (tailSet Q) := by
    rcases hP with h | h
    · exact absurd ((ctx.vc_dropLast_iff _).mp h 1 hi (by omega) (by omega)) hnadjq1
    · exact h
  obtain ⟨hslice, hsl⟩ := ctx.suffix_slice_antipath
  refine odd_antihole_absurd (w := D t') ctx.isBerge hslice (by omega) ?_ hnadjq1 ?_ ?_ ?_ ?_
    (by rw [hsl]; exact ctx.odd_n)
  · rw [hteq]; exact ctx.rim_ne htm' (by omega) (by omega)
  · rw [ctx.getElem_last_Q]; exact ctx.rim_ne htm' (by omega) (by omega)
  · rw [ctx.getElem_last_Q]
    intro hadj
    have := (ctx.rim_adj htm' (show 1 < m by omega)).mp hadj
    omega
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (1 : ℕ) ≤ n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge k 2 with h | h
    · have he : Q[1]'hi = D t' := by
        rw [← hke]; exact getElem_congr_idx Q hi hk (by omega)
      rw [hteq] at he
      exact ctx.rim_ne (show (2 : ℕ) < m by omega) htm' (by omega) he
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · exact hother k hk h (by omega) (hke ▸ ctx.rim_mem t')
    · have he : Q[n + 1]'(by omega) = D t' := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_last_Q] at he
      exact ctx.rim_ne (show (1 : ℕ) < m by omega) htm' (by omega) he
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 1 < n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hy
    exact hVC2' _ ((ctx.mem_tailSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)

/-- When `Q[n] = D (m - 1)` and all earlier interior vertices of `Q` avoid `C`, no `D t'` with
`2 ≤ t' ≤ m - 3` is complete to `dropLastSet Q` or `tailSet Q`. -/
private theorem HoleAntipathCtx.not_complete_le_sub_three_of_qn_eq_pm
    (ctx : HoleAntipathCtx G C m D Q n)
    (hi : n < Q.length) (hteq : Q[n]'hi = D (m - 1))
    (hother : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k + 1 ≤ n → Q[k]'hk ∉ C)
    (t' : ℕ) (h2 : 2 ≤ t') (hlt : t' + 2 < m) : ¬ CompleteEither G Q (D t') := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  intro hP
  have hnadjqn : ¬ G.Adj (D t') (Q[n]'hi) := by
    rw [hteq]
    intro hadj
    have := (ctx.rim_adj (show t' < m by omega) (show m - 1 < m by omega)).mp hadj
    omega
  have hVCa : VertexComplete G (D t') (dropLastSet Q) := by
    rcases hP with h | h
    · exact h
    · exact absurd ((ctx.vc_tail_iff _).mp h n hi (by omega) (by omega)) hnadjqn
  obtain ⟨hslice, hsl⟩ := ctx.prefix_slice_antipath
  refine odd_antihole_absurd (w := D t') ctx.isBerge hslice (by omega) ?_ ?_ ?_ hnadjqn ?_ ?_
    (by rw [hsl]; exact ctx.odd_n)
  · rw [ctx.getElem_zero_Q]; exact ctx.rim_ne (by omega) (by omega) (by omega)
  · rw [ctx.getElem_zero_Q]
    intro hadj
    have := (ctx.rim_adj (show t' < m by omega) (show 0 < m by omega)).mp hadj
    omega
  · rw [hteq]; exact ctx.rim_ne (by omega) (by omega) (by omega)
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (0 : ℕ) ≤ n by omega) (show n < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge k 1 with h | h
    · have he : Q[0]'(by omega) = D t' := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_zero_Q] at he
      exact ctx.rim_ne (by omega) (show t' < m by omega) (by omega) he
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h' | h'
    · exact hother k hk h (by omega) (hke ▸ ctx.rim_mem t')
    · have he : Q[n]'hi = D t' := by
        rw [← hke]; exact getElem_congr_idx Q hi hk (by omega)
      rw [hteq] at he
      exact ctx.rim_ne (show m - 1 < m by omega) (show t' < m by omega) (by omega) he
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 0 < n by omega)
        (show n < Q.length by omega)).mp hy
    exact hVCa _ ((ctx.mem_dropLastSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)

/-- When `Q[n] = D (m - 1)` and all earlier interior vertices of `Q` avoid `C`, `D (m - 2)` is
not complete to `dropLastSet Q` or `tailSet Q`. -/
private theorem HoleAntipathCtx.not_complete_sub_two_of_qn_eq_pm
    (ctx : HoleAntipathCtx G C m D Q n)
    (hi : n < Q.length) (hteq : Q[n]'hi = D (m - 1))
    (hother : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k + 1 ≤ n → Q[k]'hk ∉ C) :
    ¬ CompleteEither G Q (D (m - 2)) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  intro hP
  have hZ1C : ∀ y : V, y ∈ dropLastSet Q → y ∉ C := by
    intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ := (ctx.mem_dropLastSet_iff y).mp hy
    exact hother k hk hk1 hkn
  have hP4 : IsPathFrom G (rimArc C 0 (m - 2) (m + 1)) (D (m - 2)) (D (m + 1)) :=
    rimArc_isPathFrom_of_le ctx.hC ctx.cLen_pos ctx.hD ctx.hCm (by omega) (by omega)
  have hplen : pathLength (rimArc C 0 (m - 2) (m + 1)) = 3 := by
    rw [pathLength.eq_1, rimArc_length C 0 (m - 2) (m + 1) (by have := ctx.hCm; omega)]
    omega
  have hnVC1 : ¬ VertexComplete G (D (m - 2)) (dropLastSet Q) := by
    intro hc
    have h155 := even_pathLength_of_complete_ends_on_hole G ctx.hG C ctx.hC
      (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      (rimArc C 0 (m - 2) (m + 1)) (D (m - 2)) (D (m + 1)) hP4
      ⟨0 + (m - 2), Or.inl (List.take_prefix _ _)⟩
      (by rw [hplen]; omega) hc (by rw [ctx.rim_add_m 1]; exact ctx.vc_dropLast_one) ?_
    · rw [hplen] at h155; obtain ⟨k, hk⟩ := h155; omega
    · intro w hw hwc
      obtain ⟨hwd1, hne1, hne2⟩ := (mem_interior_iff_of_pathFrom hP4).mp hw
      obtain ⟨s, hs1, hs2, rfl⟩ :=
        (mem_rimArc_iff ctx.cLen_pos ctx.hD ctx.hCm
          (show m - 2 ≤ m + 1 by omega) (by omega)).mp hwd1
      have hs12 : s = m - 1 ∨ s = m := by
        rcases Nat.lt_or_ge s (m - 1) with h | h
        · exact absurd (by rw [show s = m - 2 by omega]) hne1
        rcases Nat.lt_or_ge s (m + 1) with h' | h'
        · omega
        · exact absurd (by rw [show s = m + 1 by omega]) hne2
      rcases hs12 with rfl | rfl
      · exact ctx.not_vc_dropLast_qn (by rw [hteq]; exact hwc)
      · exact ctx.not_vc_dropLast_zero (by rw [← ctx.rim_m]; exact hwc)
  have hVCb : VertexComplete G (D (m - 2)) (tailSet Q) := hP.resolve_left hnVC1
  have hnadjq1 : ¬ G.Adj (D (m - 2)) (Q[1]'(by omega)) := by
    intro hadj
    refine hnVC1 ((ctx.vc_dropLast_iff _).mpr fun k hk h1 h2 => ?_)
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [getElem_congr_idx Q hk (show 1 < Q.length by omega) (by omega)]; exact hadj
    · exact hVCb _ ((ctx.mem_tailSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)
  obtain ⟨hslice, hsl⟩ := ctx.suffix_slice_antipath
  refine odd_antihole_absurd (w := D (m - 2)) ctx.isBerge hslice (by omega)
    ?_ hnadjq1 ?_ ?_ ?_ ?_ (by rw [hsl]; exact ctx.odd_n)
  · exact fun h => hother 1 (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem (m - 2))
  · rw [ctx.getElem_last_Q]; exact ctx.rim_ne (by omega) (by omega) (by omega)
  · rw [ctx.getElem_last_Q]
    intro hadj
    have := (ctx.rim_adj (show m - 2 < m by omega) (show 1 < m by omega)).mp hadj
    omega
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (1 : ℕ) ≤ n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact hother k hk hk0 (by omega) (hke ▸ ctx.rim_mem (m - 2))
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have he : Q[n]'hi = D (m - 2) := by
        rw [← hke]; exact getElem_congr_idx Q hi hk (by omega)
      rw [hteq] at he
      exact ctx.rim_ne (show m - 1 < m by omega) (show m - 2 < m by omega) (by omega) he
    · have he : Q[n + 1]'(by omega) = D (m - 2) := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_last_Q] at he
      exact ctx.rim_ne (show (1 : ℕ) < m by omega) (show m - 2 < m by omega) (by omega) he
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 1 < n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hy
    exact hVCb _ ((ctx.mem_tailSet_iff _).mpr ⟨k, hk, by omega, by omega, rfl⟩)

/-- If some interior vertex of `Q` lies on `C`, at most one vertex among `D 2, …, D (m - 1)` is
complete to `dropLastSet Q` or `tailSet Q`, and it must be `D 2` or `D (m - 1)`. -/
private theorem HoleAntipathCtx.case_interior_meets_hole (ctx : HoleAntipathCtx G C m D Q n)
    (hcase : ∃ x : V, x ∈ interior Q ∧ x ∈ C) :
    (∀ t, 2 ≤ t → t < m → CompleteEither G Q (D t) → (t = 2 ∨ t = m - 1)) ∧
      ¬ (CompleteEither G Q (D 2) ∧ CompleteEither G Q (D (m - 1))) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  obtain ⟨x, hxQ, hxC⟩ := hcase
  obtain ⟨i, hi, hi1, hin, rfl⟩ := (ctx.mem_interior_Q_iff x).mp hxQ
  obtain ⟨t, htm, hteq⟩ := ctx.rim_surj hxC
  obtain ⟨hA1, hA2⟩ := ctx.pos_of_mem_hole i hi hi1 hin t htm hteq
  have hor : i = 1 ∨ i = n := by
    by_contra hcon
    push Not at hcon
    have := hA1 (by omega); have := hA2 (by omega); omega
  rcases hor with rfl | hin'
  · have ht2 : t = 2 := hA2 (by omega)
    subst ht2
    have hother : ∀ (k : ℕ) (hk : k < Q.length), 2 ≤ k → k ≤ n → Q[k]'hk ∉ C := by
      intro k hk hk1 hkn hkC
      obtain ⟨s, hs, hseq⟩ := ctx.rim_surj hkC
      obtain ⟨hB1, hB2⟩ := ctx.pos_of_mem_hole k hk (by omega) hkn s hs hseq
      have hsm : s = m - 1 := hB1 hk1
      have hkn' : k = n := by
        by_contra hne; have := hB2 (by omega); omega
      have hadj := ctx.adj_Q 1 k hi hk (by omega) (by omega) (by omega)
      rw [hteq, hseq, hsm] at hadj
      have := (ctx.rim_adj (show 2 < m by omega) (show m - 1 < m by omega)).mp hadj
      omega
    have hnone : ∀ t', 3 ≤ t' → t' < m → ¬ CompleteEither G Q (D t') := by
      intro t' h3 htm'
      rcases Nat.lt_or_ge t' 4 with hlt | hge
      · rw [show t' = 3 by omega]
        exact ctx.not_complete_three_of_q1_eq_p3 hi hteq hother
      · exact ctx.not_complete_ge_four_of_q1_eq_p3 hi hteq hother t' hge htm'
    exact ⟨fun s hs2 hsm hPs => Or.inl (by by_contra hne; exact hnone s (by omega) hsm hPs),
      fun h => hnone (m - 1) (by omega) (by omega) h.2⟩
  · subst i
    have htm1 : t = m - 1 := hA1 (by omega)
    subst htm1
    have hother : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k + 1 ≤ n → Q[k]'hk ∉ C := by
      intro k hk hk1 hkn hkC
      obtain ⟨s, hs, hseq⟩ := ctx.rim_surj hkC
      obtain ⟨hB1, hB2⟩ := ctx.pos_of_mem_hole k hk hk1 (by omega) s hs hseq
      have hs2 : s = 2 := hB2 hkn
      have hk1' : k = 1 := by
        by_contra hne; have := hB1 (by omega); omega
      have hadj := ctx.adj_Q k n hk hi (by omega) (by omega) (by omega)
      rw [hseq, hteq, hs2] at hadj
      have := (ctx.rim_adj (show 2 < m by omega) (show m - 1 < m by omega)).mp hadj
      omega
    have hnone : ∀ t', 2 ≤ t' → t' + 2 ≤ m → ¬ CompleteEither G Q (D t') := by
      intro t' h2 hle
      rcases Nat.lt_or_ge (t' + 2) m with hlt | hge
      · exact ctx.not_complete_le_sub_three_of_qn_eq_pm hi hteq hother t' h2 hlt
      · rw [show t' = m - 2 by omega]
        exact ctx.not_complete_sub_two_of_qn_eq_pm hi hteq hother
    exact ⟨fun s hs2 hsm hPs => Or.inr
        (by by_contra hne; exact hnone s (by omega) (by omega) hPs),
      fun h => hnone 2 (by omega) (by omega) h.1⟩

/-! ### Case where the interior of `Q` is disjoint from `C` -/

/-- When the interior of `Q` avoids `C`, any `D t` (`2 ≤ t < m`) complete to `dropLastSet Q` is
either complete to `tailSet Q` or equal to `D (m - 1)`. -/
private theorem HoleAntipathCtx.vc_tail_or_last_of_vc_dropLast
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (t : ℕ) (h2 : 2 ≤ t) (htm : t < m)
    (h1 : VertexComplete G (D t) (dropLastSet Q)) :
    VertexComplete G (D t) (tailSet Q) ∨ t = m - 1 := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot2, htne⟩ := hcon
  have hqn : ¬ G.Adj (D t) (Q[n]'(by omega)) := by
    intro hadj
    refine hnot2 ((ctx.vc_tail_iff _).mpr fun k hk hk2 hkn => ?_)
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp h1 k hk (by omega) (by omega)
    · rw [getElem_congr_idx Q hk (show n < Q.length by omega) (by omega)]; exact hadj
  obtain ⟨hsliceA, hslA⟩ := ctx.prefix_slice_antipath
  refine odd_antihole_absurd (w := D t) ctx.isBerge hsliceA (by omega) ?_ ?_ ?_ hqn ?_ ?_
    (by rw [hslA]; exact ctx.odd_n)
  · rw [ctx.getElem_zero_Q]; exact ctx.rim_ne htm (by omega) (by omega)
  · rw [ctx.getElem_zero_Q]
    intro hadj
    have := (ctx.rim_adj htm (show 0 < m by omega)).mp hadj
    omega
  · exact fun h => hQC n (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem t)
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (0 : ℕ) ≤ n by omega) (show n < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge k 1 with h | h
    · have he : Q[0]'(by omega) = D t := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_zero_Q] at he
      exact ctx.rim_ne (by omega) htm (by omega) he
    · exact hQC k hk h hkn (hke ▸ ctx.rim_mem t)
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 0 < n by omega)
        (show n < Q.length by omega)).mp hy
    exact (ctx.vc_dropLast_iff _).mp h1 k hk (by omega) (by omega)

/-- When the interior of `Q` avoids `C`, any `D t` (`2 ≤ t < m`) complete to `tailSet Q` is
either complete to `dropLastSet Q` or equal to `D 2`. -/
private theorem HoleAntipathCtx.vc_dropLast_or_two_of_vc_tail
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (t : ℕ) (h2 : 2 ≤ t) (htm : t < m)
    (h1 : VertexComplete G (D t) (tailSet Q)) :
    VertexComplete G (D t) (dropLastSet Q) ∨ t = 2 := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot1, htne⟩ := hcon
  have hq1 : ¬ G.Adj (D t) (Q[1]'(by omega)) := by
    intro hadj
    refine hnot1 ((ctx.vc_dropLast_iff _).mpr fun k hk hk1 hkn => ?_)
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [getElem_congr_idx Q hk (show 1 < Q.length by omega) (by omega)]; exact hadj
    · exact (ctx.vc_tail_iff _).mp h1 k hk (by omega) (by omega)
  obtain ⟨hsliceB, hslB⟩ := ctx.suffix_slice_antipath
  refine odd_antihole_absurd (w := D t) ctx.isBerge hsliceB (by omega) ?_ hq1 ?_ ?_ ?_ ?_
    (by rw [hslB]; exact ctx.odd_n)
  · exact fun h => hQC 1 (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem t)
  · rw [ctx.getElem_last_Q]; exact ctx.rim_ne htm (by omega) (by omega)
  · rw [ctx.getElem_last_Q]
    intro hadj
    have := (ctx.rim_adj htm (show 1 < m by omega)).mp hadj
    omega
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (show (1 : ℕ) ≤ n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hmem
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact hQC k hk hk0 (by omega) (hke ▸ ctx.rim_mem t)
    · have he : Q[n + 1]'(by omega) = D t := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_last_Q] at he
      exact ctx.rim_ne (by omega) htm (by omega) he
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 1 < n + 1 by omega)
        (show n + 1 < Q.length by omega)).mp hy
    exact (ctx.vc_tail_iff _).mp h1 k hk (by omega) (by omega)

/-- It is impossible for `D 2` to be complete only to `tailSet Q` while `D (m - 1)` is complete
only to `dropLastSet Q`, as they close `Q[1..n]` into an odd antihole. -/
private theorem HoleAntipathCtx.not_opposite_only_complete
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (h2VC2 : VertexComplete G (D 2) (tailSet Q))
    (h2nVC1 : ¬ VertexComplete G (D 2) (dropLastSet Q))
    (hmVC1 : VertexComplete G (D (m - 1)) (dropLastSet Q))
    (hmnVC2 : ¬ VertexComplete G (D (m - 1)) (tailSet Q)) : False := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  have hnq1 : ¬ G.Adj (D 2) (Q[1]'(by omega)) := by
    intro hadj
    refine h2nVC1 ((ctx.vc_dropLast_iff _).mpr fun k hk hk1 hkn => ?_)
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [getElem_congr_idx Q hk (show 1 < Q.length by omega) (by omega)]; exact hadj
    · exact (ctx.vc_tail_iff _).mp h2VC2 k hk (by omega) (by omega)
  have hnqn : ¬ G.Adj (D (m - 1)) (Q[n]'(by omega)) := by
    intro hadj
    refine hmnVC2 ((ctx.vc_tail_iff _).mpr fun k hk hk2 hkn => ?_)
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp hmVC1 k hk (by omega) (by omega)
    · rw [getElem_congr_idx Q hk (show n < Q.length by omega) (by omega)]; exact hadj
  have hsliceC : IsAntipathFrom G ((Q.drop 1).take (n - 1 + 1))
      (Q[1]'(by omega)) (Q[n]'(by omega)) :=
    isPathFrom_slice ctx.hQp.1 (show 1 < n by omega) (show n < Q.length by omega)
  have hslC : pathLength ((Q.drop 1).take (n - 1 + 1)) = n - 1 := by
    rw [pathLength.eq_1, length_slice Q (show (1 : ℕ) ≤ n by omega) (show n < Q.length by omega)]
    omega
  have hmemC : ∀ y : V, y ∈ (Q.drop 1).take (n - 1 + 1) →
      ∃ (k : ℕ) (hk : k < Q.length), 1 ≤ k ∧ k ≤ n ∧ Q[k]'hk = y :=
    fun y hy => (mem_slice_iff Q (show (1 : ℕ) ≤ n by omega) (show n < Q.length by omega)).mp hy
  refine odd_antihole_absurd_two (s := D 2) (t := D (m - 1)) ctx.isBerge hsliceC (by omega)
    ?_ hnq1 ?_ hnqn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [hslC]; obtain ⟨k, hk⟩ := ctx.odd_n; exact ⟨k, by omega⟩)
  · exact fun h => hQC 1 (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem 2)
  · exact fun h => hQC n (by omega) (by omega) (by omega) (h ▸ ctx.rim_mem (m - 1))
  · exact ctx.rim_ne (by omega) (by omega) (by omega)
  · intro hadj
    have := (ctx.rim_adj (show 2 < m by omega) (show m - 1 < m by omega)).mp hadj
    omega
  · intro hmem
    obtain ⟨k, hk, hk1, hkn, hke⟩ := hmemC _ hmem
    exact hQC k hk hk1 hkn (hke ▸ ctx.rim_mem 2)
  · intro hmem
    obtain ⟨k, hk, hk1, hkn, hke⟩ := hmemC _ hmem
    exact hQC k hk hk1 hkn (hke ▸ ctx.rim_mem (m - 1))
  · exact (ctx.vc_tail_iff _).mp h2VC2 n (by omega) (by omega) (by omega)
  · exact (ctx.vc_dropLast_iff _).mp hmVC1 1 (by omega) (by omega) (by omega)
  · intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 1 < n by omega)
        (show n < Q.length by omega)).mp hy
    exact (ctx.vc_tail_iff _).mp h2VC2 k hk (by omega) (by omega)
  · intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.1 (show 1 < n by omega)
        (show n < Q.length by omega)).mp hy
    exact (ctx.vc_dropLast_iff _).mp hmVC1 k hk (by omega) (by omega)

/-- It is impossible for both `D 2` and `D (m - 1)` to be complete to all of `interior Q`. -/
private theorem HoleAntipathCtx.not_both_ends_complete_both
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C) :
    ¬ ((VertexComplete G (D 2) (dropLastSet Q) ∧ VertexComplete G (D 2) (tailSet Q)) ∧
        (VertexComplete G (D (m - 1)) (dropLastSet Q) ∧
          VertexComplete G (D (m - 1)) (tailSet Q))) := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  rintro ⟨⟨h21, h22⟩, hm1, hm2⟩
  have hnotQ : ∀ w : ℕ, 2 ≤ w → w < m → D w ∉ Q := by
    intro w hw2 hwm hmem
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
    rcases Nat.lt_or_ge k 1 with h | h
    · have he : Q[0]'(by omega) = D w := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_zero_Q] at he
      exact ctx.rim_ne (by omega) hwm (by omega) he
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · exact hQC k hk h (by omega) (hke ▸ ctx.rim_mem w)
    · have he : Q[n + 1]'(by omega) = D w := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.getElem_last_Q] at he
      exact ctx.rim_ne (by omega) hwm (by omega) he
  have hQlen1 : 1 ≤ pathLength Q := by have := pathLength.eq_1 Q; omega
  refine odd_antihole_absurd_two (s := D 2) (t := D (m - 1)) ctx.isBerge ctx.hQp hQlen1
    ?_ ?_ ?_ ?_ ?_ ?_ (hnotQ 2 (by omega) (by omega)) (hnotQ (m - 1) (by omega) (by omega))
    ?_ ?_ ?_ ?_ ctx.hQeven
  · exact ctx.rim_ne (by omega) (by omega) (by omega)
  · intro hadj
    have := (ctx.rim_adj (show 2 < m by omega) (show 0 < m by omega)).mp hadj; omega
  · exact ctx.rim_ne (by omega) (by omega) (by omega)
  · intro hadj
    have := (ctx.rim_adj (show m - 1 < m by omega) (show 1 < m by omega)).mp hadj; omega
  · exact ctx.rim_ne (by omega) (by omega) (by omega)
  · intro hadj
    have := (ctx.rim_adj (show 2 < m by omega) (show m - 1 < m by omega)).mp hadj; omega
  · exact (ctx.rim_adj (show 2 < m by omega) (show 1 < m by omega)).mpr (Or.inr (Or.inl rfl))
  · exact (ctx.rim_adj (show m - 1 < m by omega) (show 0 < m by omega)).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ := (ctx.mem_interior_Q_iff y).mp hy
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp h21 k hk hk1 (by omega)
    · exact (ctx.vc_tail_iff _).mp h22 k hk (by omega) hkn
  · intro y hy
    obtain ⟨k, hk, hk1, hkn, rfl⟩ := (ctx.mem_interior_Q_iff y).mp hy
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp hm1 k hk hk1 (by omega)
    · exact (ctx.vc_tail_iff _).mp hm2 k hk (by omega) hkn

/-- A rim arc `D a, …, D (m + b)` whose endpoints are complete to `interior Q` contradicts odd `n`
when `a` and `b` leave `D 0, D 1` in the interior of the arc. -/
private theorem HoleAntipathCtx.not_both_complete_across_edge
    (ctx : HoleAntipathCtx G C m D Q n)
    (a b : ℕ) (ham : a < m) (hb2 : 2 ≤ b) (hbm : b + 1 < a)
    (ha1 : VertexComplete G (D a) (dropLastSet Q)) (ha2' : VertexComplete G (D a) (tailSet Q))
    (hb1 : VertexComplete G (D b) (dropLastSet Q)) (hb2' : VertexComplete G (D b) (tailSet Q)) :
    False := by
  have hQn := ctx.hQn; have hn3 := ctx.hn3; have hm := ctx.hm
  have hlenP : (rimArc C 0 a (m + b)).length = m - a + b + 1 := by
    rw [rimArc_length C 0 a (m + b) (by have := ctx.hCm; omega)]; omega
  have hPlist : IsPathList G (rimArc C 0 a (m + b)) :=
    rimArc_isPathList ctx.hC (by have := ctx.hCm; omega)
  have hget : ∀ (k : ℕ) (hk : k < (rimArc C 0 a (m + b)).length),
      (rimArc C 0 a (m + b))[k]'hk = D (a + k) :=
    fun k hk => rimArc_getElem_eq ctx.cLen_pos ctx.hD a (m + b) k hk
  have e0 : (rimArc C 0 a (m + b))[m - a + 1 - 1]'(by omega) = D 0 := by
    rw [hget _ (by omega), show a + (m - a + 1 - 1) = m by omega]; exact ctx.rim_m
  have e1 : (rimArc C 0 a (m + b))[m - a + 1]'(by omega) = D 1 := by
    rw [hget _ (by omega), show a + (m - a + 1) = m + 1 by omega]; exact ctx.rim_add_m 1
  have e2 : (rimArc C 0 a (m + b))[0]'(by omega) = D a := by
    rw [hget _ (by omega), Nat.add_zero]
  have e3 : (rimArc C 0 a (m + b))[m - a + b + 1 - 1]'(by omega) = D b := by
    rw [hget _ (by omega), show a + (m - a + b + 1 - 1) = m + b by omega]; exact ctx.rim_add_m b
  have h154 := even_and_eq_four_of_antipath_across_path G ctx.hG
    (rimArc C 0 a (m + b)) (m - a + b + 1) hPlist hlenP
    (m - a + 1) (by omega) (by omega) Q n hQn (by omega)
    (by rw [e0, e1]; exact ctx.hQp) ?_
  · obtain ⟨hev, -⟩ := h154
    obtain ⟨k, hk⟩ := ctx.odd_n
    obtain ⟨k', hk'⟩ := hev
    omega
  · intro q hq
    obtain ⟨k, hk, hk1, hkn, rfl⟩ := (ctx.mem_interior_Q_iff q).mp hq
    constructor
    · rw [e2]
      rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
      · exact (ctx.vc_dropLast_iff _).mp ha1 k hk hk1 (by omega)
      · exact (ctx.vc_tail_iff _).mp ha2' k hk (by omega) hkn
    · rw [e3]
      rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
      · exact (ctx.vc_dropLast_iff _).mp hb1 k hk hk1 (by omega)
      · exact (ctx.vc_tail_iff _).mp hb2' k hk (by omega) hkn

/-- When the interior of `Q` avoids `C`, if some `D t` (`2 ≤ t ≤ m - 2`) is complete to
`dropLastSet Q`, then `D 2` is complete to both `dropLastSet Q` and `tailSet Q`. -/
private theorem HoleAntipathCtx.complete_two_of_exists_dropLast
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (hZ1C : ∀ y ∈ dropLastSet Q, y ∉ C) (hZ2C : ∀ y ∈ tailSet Q, y ∉ C)
    (hex : ∃ t, 2 ≤ t ∧ t + 2 ≤ m ∧ VertexComplete G (D t) (dropLastSet Q)) :
    VertexComplete G (D 2) (dropLastSet Q) ∧ VertexComplete G (D 2) (tailSet Q) := by
  classical
  have hm := ctx.hm
  obtain ⟨tt, ⟨htt2, httm, httVC1⟩, httmin⟩ :
      ∃ tt, (2 ≤ tt ∧ tt + 2 ≤ m ∧ VertexComplete G (D tt) (dropLastSet Q)) ∧
        ∀ s, s < tt → ¬ (2 ≤ s ∧ s + 2 ≤ m ∧ VertexComplete G (D s) (dropLastSet Q)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have httVC2 : VertexComplete G (D tt) (tailSet Q) := by
    rcases ctx.vc_tail_or_last_of_vc_dropLast hQC tt htt2 (by omega) httVC1 with h | h
    · exact h
    · omega
  by_cases htt : tt = 2
  · rw [htt] at httVC1 httVC2; exact ⟨httVC1, httVC2⟩
  exfalso
  have httodd : Odd tt := by
    have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      1 tt (by omega) (by omega) (by omega) ctx.vc_dropLast_one httVC1
      (fun s h1 h2 hs => httmin s h2 ⟨by omega, by omega, hs⟩)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  obtain ⟨s0, hs01, hs02, hs0VC2⟩ : ∃ s, 0 < s ∧ s < tt ∧ VertexComplete G (D s) (tailSet Q) := by
    by_contra hcon
    push Not at hcon
    have h := ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail
      0 tt (by omega) (by omega) (by omega) ctx.vc_tail_zero httVC2 hcon
    obtain ⟨k, hk⟩ := h; obtain ⟨j, hj⟩ := httodd; omega
  have hs0ne1 : s0 ≠ 1 := fun h => ctx.not_vc_tail_one (h ▸ hs0VC2)
  have hs0eq : s0 = 2 := by
    rcases ctx.vc_dropLast_or_two_of_vc_tail hQC s0 (by omega) (by omega) hs0VC2 with h | h
    · exact (httmin s0 hs02 ⟨by omega, by omega, h⟩).elim
    · exact h
  have h2VC2 : VertexComplete G (D 2) (tailSet Q) := hs0eq ▸ hs0VC2
  have h2nVC1 : ¬ VertexComplete G (D 2) (dropLastSet Q) :=
    fun hc => httmin 2 (by omega) ⟨by omega, by omega, hc⟩
  have htteq : tt = 3 := by
    by_contra hne
    have h := ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail
      2 tt (by omega) (by omega) (by omega) h2VC2 httVC2 ?_
    · obtain ⟨k, hk⟩ := h; obtain ⟨j, hj⟩ := httodd; omega
    · intro s h1 h2 hs
      rcases ctx.vc_dropLast_or_two_of_vc_tail hQC s (by omega) (by omega) hs with h' | h'
      · exact httmin s h2 ⟨by omega, by omega, h'⟩
      · omega
  subst htteq
  obtain ⟨jj, ⟨hjj3, hjjm, hjjVC2⟩, hjjmax⟩ :
      ∃ jj, (3 ≤ jj ∧ jj + 1 ≤ m ∧ VertexComplete G (D jj) (tailSet Q)) ∧
        ∀ s, jj < s → s + 1 ≤ m → ¬ VertexComplete G (D s) (tailSet Q) := by
    set S : Finset ℕ := (Finset.range m).filter
      (fun j => 3 ≤ j ∧ j + 1 ≤ m ∧ VertexComplete G (D j) (tailSet Q))
    have hmemS : ∀ j : ℕ, j ∈ S ↔ (j < m ∧ 3 ≤ j ∧ j + 1 ≤ m ∧
        VertexComplete G (D j) (tailSet Q)) := by
      intro j; simp only [S, Finset.mem_filter, Finset.mem_range]
    have h3S : (3 : ℕ) ∈ S := (hmemS 3).mpr ⟨by omega, by omega, by omega, httVC2⟩
    have hSne : S.Nonempty := ⟨3, h3S⟩
    have h3le : (3 : ℕ) ≤ S.max' hSne := Finset.le_max' _ 3 h3S
    refine ⟨S.max' hSne, ?_, ?_⟩
    · obtain ⟨_, h3, hle, hVC⟩ := (hmemS _).mp (Finset.max'_mem _ hSne)
      exact ⟨h3, hle, hVC⟩
    · intro s hs hsm hsVC
      have hle : s ≤ S.max' hSne :=
        Finset.le_max' _ s ((hmemS s).mpr ⟨by omega, by omega, hsm, hsVC⟩)
      omega
  have hjjVC1 : VertexComplete G (D jj) (dropLastSet Q) := by
    rcases ctx.vc_dropLast_or_two_of_vc_tail hQC jj (by omega) (by omega) hjjVC2 with h | h
    · exact h
    · omega
  have hjj4 : jj ≤ 4 := by
    by_contra hcon
    exact ctx.not_both_complete_across_edge jj 3 (by omega) (by omega) (by omega)
      hjjVC1 hjjVC2 httVC1 httVC2
  have hjjeven : Even (m - jj) :=
    ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail jj m
      (by omega) (by omega) (by omega) hjjVC2 (by rw [ctx.rim_m]; exact ctx.vc_tail_zero)
      (fun s h1 h2 hs => hjjmax s h1 (by omega) hs)
  have hjjeq : jj = 4 := by
    obtain ⟨k, hk⟩ := hjjeven; obtain ⟨k', hk'⟩ := ctx.even_m; omega
  subst hjjeq
  obtain ⟨s1, hs11, hs12, hs1VC1⟩ :
      ∃ s, 4 < s ∧ s < m + 1 ∧ VertexComplete G (D s) (dropLastSet Q) := by
    by_contra hcon
    push Not at hcon
    have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      4 (m + 1) (by omega) (by omega) (by omega) hjjVC1
      (by rw [ctx.rim_add_m 1]; exact ctx.vc_dropLast_one) hcon
    obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := ctx.even_m; omega
  have hs1ne : s1 ≠ m := fun h => ctx.not_vc_dropLast_zero (by rw [← ctx.rim_m, ← h]; exact hs1VC1)
  have hs1eq : s1 = m - 1 := by
    rcases ctx.vc_tail_or_last_of_vc_dropLast hQC s1 (by omega) (by omega) hs1VC1 with h | h
    · exact absurd h (hjjmax s1 (by omega) (by omega))
    · exact h
  exact ctx.not_opposite_only_complete hQC h2VC2 h2nVC1 (hs1eq ▸ hs1VC1)
    (hjjmax (m - 1) (by omega) (by omega))

/-- When the interior of `Q` avoids `C`, if some `D t` (`3 ≤ t < m`) is complete to `tailSet Q`,
then `D (m - 1)` is complete to both `dropLastSet Q` and `tailSet Q`. -/
private theorem HoleAntipathCtx.complete_last_of_exists_tail
    (ctx : HoleAntipathCtx G C m D Q n)
    (hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C)
    (hZ1C : ∀ y ∈ dropLastSet Q, y ∉ C) (hZ2C : ∀ y ∈ tailSet Q, y ∉ C)
    (hex : ∃ t, 3 ≤ t ∧ t < m ∧ VertexComplete G (D t) (tailSet Q)) :
    VertexComplete G (D (m - 1)) (dropLastSet Q) ∧ VertexComplete G (D (m - 1)) (tailSet Q) := by
  classical
  have hm := ctx.hm
  obtain ⟨tt, ⟨htt3, httm, httVC2⟩, httmax⟩ :
      ∃ tt, (3 ≤ tt ∧ tt < m ∧ VertexComplete G (D tt) (tailSet Q)) ∧
        ∀ s, tt < s → s < m → ¬ VertexComplete G (D s) (tailSet Q) := by
    obtain ⟨t0, ht01, ht02, ht03⟩ := hex
    set S : Finset ℕ := (Finset.range m).filter
      (fun j => 3 ≤ j ∧ j < m ∧ VertexComplete G (D j) (tailSet Q))
    have hmemS : ∀ j : ℕ, j ∈ S ↔ (j < m ∧ 3 ≤ j ∧ j < m ∧
        VertexComplete G (D j) (tailSet Q)) := by
      intro j; simp only [S, Finset.mem_filter, Finset.mem_range]
    have h0S : t0 ∈ S := (hmemS t0).mpr ⟨by omega, ht01, ht02, ht03⟩
    have hSne : S.Nonempty := ⟨t0, h0S⟩
    have h0le : t0 ≤ S.max' hSne := Finset.le_max' _ t0 h0S
    refine ⟨S.max' hSne, ?_, ?_⟩
    · obtain ⟨_, h3, hlt, hVC⟩ := (hmemS _).mp (Finset.max'_mem _ hSne)
      exact ⟨h3, hlt, hVC⟩
    · intro s hs hsm hsVC
      have hle : s ≤ S.max' hSne :=
        Finset.le_max' _ s ((hmemS s).mpr ⟨by omega, by omega, hsm, hsVC⟩)
      omega
  have httVC1 : VertexComplete G (D tt) (dropLastSet Q) := by
    rcases ctx.vc_dropLast_or_two_of_vc_tail hQC tt (by omega) httm httVC2 with h | h
    · exact h
    · omega
  by_cases htt : tt = m - 1
  · rw [htt] at httVC1 httVC2; exact ⟨httVC1, httVC2⟩
  exfalso
  have htteven : Even (m - tt) :=
    ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail tt m
      (by omega) (by omega) (by omega) httVC2 (by rw [ctx.rim_m]; exact ctx.vc_tail_zero) httmax
  have httev : Even tt := by
    obtain ⟨k, hk⟩ := htteven; obtain ⟨k', hk'⟩ := ctx.even_m; exact ⟨k' - k, by omega⟩
  obtain ⟨s1, hs11, hs12, hs1VC1⟩ :
      ∃ s, tt < s ∧ s < m + 1 ∧ VertexComplete G (D s) (dropLastSet Q) := by
    by_contra hcon
    push Not at hcon
    have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      tt (m + 1) (by omega) (by omega) (by omega) httVC1
      (by rw [ctx.rim_add_m 1]; exact ctx.vc_dropLast_one) hcon
    obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := httev; obtain ⟨k'', hk''⟩ := ctx.even_m; omega
  have hs1ne : s1 ≠ m := fun h => ctx.not_vc_dropLast_zero (by rw [← ctx.rim_m, ← h]; exact hs1VC1)
  have hs1eq : s1 = m - 1 := by
    rcases ctx.vc_tail_or_last_of_vc_dropLast hQC s1 (by omega) (by omega) hs1VC1 with h | h
    · exact absurd h (httmax s1 hs11 (by omega))
    · exact h
  have hmVC1 : VertexComplete G (D (m - 1)) (dropLastSet Q) := hs1eq ▸ hs1VC1
  have hmnVC2 : ¬ VertexComplete G (D (m - 1)) (tailSet Q) := httmax (m - 1) (by omega) (by omega)
  have htteq : tt = m - 2 := by
    by_contra hne
    have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      tt (m - 1) (by omega) (by omega) (by omega) httVC1 hmVC1 ?_
    · obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := httev; obtain ⟨k'', hk''⟩ := ctx.even_m; omega
    · intro s h1 h2 hs
      rcases ctx.vc_tail_or_last_of_vc_dropLast hQC s (by omega) (by omega) hs with h' | h'
      · exact httmax s h1 (by omega) h'
      · omega
  have hexj : ∃ t, 2 ≤ t ∧ t + 2 ≤ m ∧ VertexComplete G (D t) (dropLastSet Q) :=
    ⟨tt, by omega, by omega, httVC1⟩
  obtain ⟨jj, ⟨hjj2, hjjm, hjjVC1⟩, hjjmin⟩ :
      ∃ jj, (2 ≤ jj ∧ jj + 2 ≤ m ∧ VertexComplete G (D jj) (dropLastSet Q)) ∧
        ∀ s, s < jj → ¬ (2 ≤ s ∧ s + 2 ≤ m ∧ VertexComplete G (D s) (dropLastSet Q)) :=
    ⟨Nat.find hexj, Nat.find_spec hexj, fun s hs => Nat.find_min hexj hs⟩
  have hjjVC2 : VertexComplete G (D jj) (tailSet Q) := by
    rcases ctx.vc_tail_or_last_of_vc_dropLast hQC jj (by omega) (by omega) hjjVC1 with h | h
    · exact h
    · omega
  have hjjge : m - 3 ≤ jj := by
    by_contra hcon
    exact ctx.not_both_complete_across_edge (m - 2) jj (by omega) (by omega) (by omega)
      (htteq ▸ httVC1) (htteq ▸ httVC2) hjjVC1 hjjVC2
  have hjjodd : Odd jj := by
    have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
      1 jj (by omega) (by omega) (by omega) ctx.vc_dropLast_one hjjVC1
      (fun s h1 h2 hs => hjjmin s h2 ⟨by omega, by omega, hs⟩)
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  have hjjeq : jj = m - 3 := by
    obtain ⟨k, hk⟩ := hjjodd; obtain ⟨k', hk'⟩ := ctx.even_m; omega
  obtain ⟨s2, hs21, hs22, hs2VC2⟩ :
      ∃ s, 0 < s ∧ s < m - 3 ∧ VertexComplete G (D s) (tailSet Q) := by
    by_contra hcon
    push Not at hcon
    have h := ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail
      0 (m - 3) (by omega) (by omega) (by omega) ctx.vc_tail_zero (hjjeq ▸ hjjVC2) hcon
    obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := ctx.even_m; omega
  have hs2ne1 : s2 ≠ 1 := fun h => ctx.not_vc_tail_one (h ▸ hs2VC2)
  have hs2eq : s2 = 2 := by
    rcases ctx.vc_dropLast_or_two_of_vc_tail hQC s2 (by omega) (by omega) hs2VC2 with h | h
    · exact (hjjmin s2 (by omega) ⟨by omega, by omega, h⟩).elim
    · exact h
  exact ctx.not_opposite_only_complete hQC (hs2eq ▸ hs2VC2)
    (fun hc => hjjmin 2 (by omega) ⟨by omega, by omega, hc⟩) hmVC1 hmnVC2

/-- If the interior of `Q` is disjoint from `C`, at most one vertex among `D 2, …, D (m - 1)` is
complete to `dropLastSet Q` or `tailSet Q`, and it must be `D 2` or `D (m - 1)`. -/
private theorem HoleAntipathCtx.case_interior_disjoint_hole (ctx : HoleAntipathCtx G C m D Q n)
    (hcase : ¬ ∃ x : V, x ∈ interior Q ∧ x ∈ C) :
    (∀ t, 2 ≤ t → t < m → CompleteEither G Q (D t) → (t = 2 ∨ t = m - 1)) ∧
      ¬ (CompleteEither G Q (D 2) ∧ CompleteEither G Q (D (m - 1))) := by
  have hm := ctx.hm
  have hQC : ∀ (k : ℕ) (hk : k < Q.length), 1 ≤ k → k ≤ n → Q[k]'hk ∉ C :=
    fun k hk h1 h2 hkC => hcase ⟨Q[k]'hk, (ctx.mem_interior_Q_iff _).mpr ⟨k, hk, h1, h2, rfl⟩, hkC⟩
  have hZ1C : ∀ y ∈ dropLastSet Q, y ∉ C := by
    intro y hy
    obtain ⟨k, hk, h1, h2, rfl⟩ := (ctx.mem_dropLastSet_iff y).mp hy
    exact hQC k hk h1 (by omega)
  have hZ2C : ∀ y ∈ tailSet Q, y ∉ C := by
    intro y hy
    obtain ⟨k, hk, h1, h2, rfl⟩ := (ctx.mem_tailSet_iff y).mp hy
    exact hQC k hk (by omega) h2
  by_cases hA : VertexComplete G (D 2) (dropLastSet Q) ∧ VertexComplete G (D 2) (tailSet Q)
  · have hB : ¬ (VertexComplete G (D (m - 1)) (dropLastSet Q) ∧
        VertexComplete G (D (m - 1)) (tailSet Q)) :=
      fun h => ctx.not_both_ends_complete_both hQC ⟨hA, h⟩
    have hno2 : ∀ t, 3 ≤ t → t < m → ¬ VertexComplete G (D t) (tailSet Q) :=
      fun t h1 h2 hc => hB (ctx.complete_last_of_exists_tail hQC hZ1C hZ2C ⟨t, h1, h2, hc⟩)
    constructor
    · intro t ht2 htm hPt
      rcases hPt with h | h
      · rcases ctx.vc_tail_or_last_of_vc_dropLast hQC t ht2 htm h with h' | h'
        · exact Or.inl (by by_contra hne; exact hno2 t (by omega) htm h')
        · exact Or.inr h'
      · exact Or.inl (by by_contra hne; exact hno2 t (by omega) htm h)
    · rintro ⟨_, hPm⟩
      have hmVC1 : VertexComplete G (D (m - 1)) (dropLastSet Q) :=
        hPm.resolve_right (hno2 (m - 1) (by omega) (by omega))
      have h := ctx.even_sub_of_complete_rimArc (dropLastSet Q) hZ1C ctx.anticonnected_dropLast
        2 (m - 1) (by omega) (by omega) (by omega) hA.1 hmVC1 ?_
      · obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := ctx.even_m; omega
      · intro s h1 h2 hs
        rcases ctx.vc_tail_or_last_of_vc_dropLast hQC s (by omega) (by omega) hs with h' | h'
        · exact hno2 s (by omega) (by omega) h'
        · omega
  · have hno1 : ∀ t, 2 ≤ t → t + 2 ≤ m → ¬ VertexComplete G (D t) (dropLastSet Q) :=
      fun t h1 h2 hc => hA (ctx.complete_two_of_exists_dropLast hQC hZ1C hZ2C ⟨t, h1, h2, hc⟩)
    constructor
    · intro t ht2 htm hPt
      rcases hPt with h | h
      · exact Or.inr (by by_contra hne; exact hno1 t ht2 (by omega) h)
      · rcases ctx.vc_dropLast_or_two_of_vc_tail hQC t ht2 htm h with h' | h'
        · exact Or.inr (by by_contra hne; exact hno1 t ht2 (by omega) h')
        · exact Or.inl h'
    · rintro ⟨hP2, hPm⟩
      have h2VC2 : VertexComplete G (D 2) (tailSet Q) :=
        hP2.resolve_left (hno1 2 (by omega) (by omega))
      have h2nVC1 : ¬ VertexComplete G (D 2) (dropLastSet Q) := hno1 2 (by omega) (by omega)
      have hmVC1 : VertexComplete G (D (m - 1)) (dropLastSet Q) := by
        rcases hPm with h | h
        · exact h
        · rcases ctx.vc_dropLast_or_two_of_vc_tail hQC (m - 1) (by omega) (by omega) h with h' | h'
          · exact h'
          · omega
      have hmnVC2 : ¬ VertexComplete G (D (m - 1)) (tailSet Q) := by
        intro hc
        have h := ctx.even_sub_of_complete_rimArc (tailSet Q) hZ2C ctx.anticonnected_tail
          2 (m - 1) (by omega) (by omega) (by omega) h2VC2 hc ?_
        · obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := ctx.even_m; omega
        · intro s h1 h2 hs
          rcases ctx.vc_dropLast_or_two_of_vc_tail hQC s (by omega) (by omega) hs with h' | h'
          · exact hno1 s (by omega) (by omega) h'
          · omega
      exact ctx.not_opposite_only_complete hQC h2VC2 h2nVC1 hmVC1 hmnVC2

end FiniteHelpers

end HoleAntipathHelpers

/-- Let `G` be in `F₆`, let `C` be a hole `p₁-⋯-pₘ` with `m ≥ 6`, and let `Q` be an antipath
`p₁-q₁-⋯-qₙ-p₂` of even length at least four. Then at most one of `p₃, …, pₘ` is complete to `{q₁,
…, q_{n-1}}` or to `{q₂, …, qₙ}`, and any such vertex is `p₃` or `pₘ`. This is statement 15.6 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem subsingleton_hole_vertices_complete_to_antipath [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (m : ℕ) (hC : IsHoleList G C) (hCm : C.length = m) (hm : 6 ≤ m)
    (Q : List V) (hQ : IsAntipathFrom G Q C[0] C[1])
    (hQlen : 4 ≤ pathLength Q) (hQeven : Even (pathLength Q)) :
    {w : V | w ∈ C.drop 2 ∧
        (VertexComplete G w {x : V | x ∈ (interior Q).dropLast} ∨
          VertexComplete G w {x : V | x ∈ (interior Q).tail})}.Subsingleton ∧
    (∀ w ∈ C.drop 2,
      (VertexComplete G w {x : V | x ∈ (interior Q).dropLast} ∨
        VertexComplete G w {x : V | x ∈ (interior Q).tail}) →
      w = C[2] ∨ w = C[m - 1]) := by
  have := Fintype.ofFinite V
  classical
  have hn : 0 < C.length := by omega
  obtain ⟨D, hD⟩ := rim_exists (C := C) hn 0
  have hDeq : ∀ (t : ℕ) (ht : t < C.length), C[t]'ht = D t := by
    intro t ht
    rw [← rim_eq_getElem hn hD t]
    exact getElem_congr_idx C ht (Nat.mod_lt _ hn)
      (by rw [Nat.zero_add, Nat.mod_eq_of_lt ht])
  have hD0 : D 0 = C[0]'(by omega) := (hDeq 0 (by omega)).symm
  have hD1 : D 1 = C[1]'(by omega) := (hDeq 1 (by omega)).symm
  have hD2 : D 2 = C[2]'(by omega) := (hDeq 2 (by omega)).symm
  have hDm : D (m - 1) = C[m - 1]'(by omega) := (hDeq (m - 1) (by omega)).symm
  have hdrop : ∀ w : V, w ∈ C.drop 2 ↔ ∃ t, 2 ≤ t ∧ t < m ∧ w = D t := by
    intro w
    constructor
    · intro hw
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hw
      rw [List.length_drop] at hj
      refine ⟨2 + j, by omega, by omega, ?_⟩
      rw [← hje, List.getElem_drop]
      exact (hDeq (2 + j) (by omega)).symm ▸ rfl
    · rintro ⟨t, ht2, htm, rfl⟩
      have hjm : t - 2 < (C.drop 2).length := by rw [List.length_drop]; omega
      have : (C.drop 2)[t - 2]'hjm = D t := by
        rw [List.getElem_drop]
        rw [getElem_congr_idx C (by omega) (show t < C.length by omega)
          (show 2 + (t - 2) = t by omega)]
        exact hDeq t (by omega)
      rw [← this]
      exact List.getElem_mem hjm
  have hQp : IsPathFrom Gᶜ Q (D 0) (D 1) := by rw [hD0, hD1]; exact hQ
  have hQlen5 : 5 ≤ Q.length := by have := pathLength.eq_1 Q; omega
  set n : ℕ := (interior Q).length
  have hQn : Q.length = n + 2 := by have := length_interior Q; omega
  have ctx : HoleAntipathCtx G C m D Q n :=
    ⟨hG, hC, hCm, hm, hD, hQp, hQn, by omega, hQeven⟩
  have final : (∀ t, 2 ≤ t → t < m → CompleteEither G Q (D t) → (t = 2 ∨ t = m - 1)) ∧
      ¬ (CompleteEither G Q (D 2) ∧ CompleteEither G Q (D (m - 1))) := by
    by_cases hcase : ∃ x : V, x ∈ interior Q ∧ x ∈ C
    · exact ctx.case_interior_meets_hole hcase
    · exact ctx.case_interior_disjoint_hole hcase
  obtain ⟨hmain, hmain2⟩ := final
  constructor
  · rintro w ⟨hwC, hwP⟩ w' ⟨hw'C, hw'P⟩
    obtain ⟨t, ht2, htm, rfl⟩ := (hdrop w).mp hwC
    obtain ⟨t', ht'2, ht'm, rfl⟩ := (hdrop w').mp hw'C
    rcases hmain t ht2 htm hwP with rfl | rfl <;> rcases hmain t' ht'2 ht'm hw'P with h' | h'
    · rw [h']
    · rw [h']; exact absurd ⟨hwP, h' ▸ hw'P⟩ hmain2
    · rw [h']; exact absurd ⟨h' ▸ hw'P, hwP⟩ hmain2
    · rw [h']
  · intro w hwC hwP
    obtain ⟨t, ht2, htm, rfl⟩ := (hdrop w).mp hwC
    rcases hmain t ht2 htm hwP with rfl | rfl
    · exact Or.inl hD2
    · exact Or.inr hDm

end PaperLib.PerfectGraph
