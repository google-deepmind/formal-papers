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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Arcs
import Mathlib.Tactic.TypeStar

/-!
# An antipath on two vertices of a hole

Let `C` be a hole of length at least six in a Berge graph, and let `Q` be an even antipath of length
at least four between two consecutive vertices `p₁, p₂` of `C`. Given a vertex complete to `Q` with
no neighbours on the rest of the hole, at most one other vertex of the hole is complete to `Q` minus
one end, and such a vertex is next to `p₁` or `p₂`.

## Main results

* `unique_complete_vertex_of_antipath_on_hole`: at most one vertex of the hole is complete to the
  antipath minus an end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 3.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-! ### Two routine facts -/

/-- If the ends of a path of length at least two are `X`-complete and no interior
vertex is `X`-complete, then no edge of the path is `X`-complete. -/
private theorem no_complete_edge_of_no_complete_interior {G : SimpleGraph V} {X : Set V}
    {P : List V} {u v : V} (hP : IsPathFrom G P u v) (hlen : 2 ≤ pathLength P)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X) :
    ¬ ∃ a ∈ P, ∃ b ∈ P, EdgeComplete G X a b := by
  rintro ⟨a, ha, b, hb, hab, haX, hbX⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hlenP : 3 ≤ P.length := by
    rw [pathLength] at hlen
    omega
  rcases (path_adj_iff hP.isPathList hi hj).mp hab with hij | hji
  · by_cases hi0 : i = 0
    · apply hint (P[j]'hj)
        (getElem_mem_interior hP.isPathList hj (by omega) (by omega)) hbX
    · apply hint (P[i]'hi)
        (getElem_mem_interior hP.isPathList hi (by omega) (by omega)) haX
  · by_cases hj0 : j = 0
    · apply hint (P[i]'hi)
        (getElem_mem_interior hP.isPathList hi (by omega) (by omega)) haX
    · apply hint (P[j]'hj)
        (getElem_mem_interior hP.isPathList hj (by omega) (by omega)) hbX

/-- An induced path whose ends are complete to an anticonnected set, with no interior vertex
complete to the set or adjacent to an outside complete vertex, has even length. -/
private theorem even_path_of_complete_ends [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V}
    (hX : AnticonnectedSet G X) {P : List V} {u v z : V}
    (hP : IsPathFrom G P u v) (hPX : ∀ w ∈ P, w ∉ X)
    (hlen : 2 ≤ pathLength P) (huX : VertexComplete G u X)
    (hvX : VertexComplete G v X)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X)
    (hzX : VertexComplete G z X)
    (hzint : ∀ w ∈ interior P, ¬ G.Adj z w) :
    Even (pathLength P) := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.even_or_odd (pathLength P) with heven | hodd
  · exact heven
  · obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_vertexComplete
      G hG X hX P u v hP hPX hodd huX hvX
        (no_complete_edge_of_no_complete_interior hP hlen hint) z hzX
    exact (hzint w hw hzw).elim

/-- Two vertices adjacent in the complement graph are nonadjacent in `G`. -/
private theorem not_adj_of_compl_adj {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) :
    ¬ G.Adj u v := by
  rw [SimpleGraph.compl_adj] at h
  exact h.2

/-- An odd antipath with a vertex attached in the complement at both ends closes
to an odd antihole. -/
private theorem odd_antihole_absurd [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {R : List V} {u v w : V} (hR : IsAntipathFrom G R u v)
    (hlen : 2 ≤ pathLength R) (hwune : w ≠ u) (hwu : ¬ G.Adj w u)
    (hwvne : w ≠ v) (hwv : ¬ G.Adj w v) (hwR : w ∉ R)
    (hwint : ∀ y ∈ interior R, G.Adj w y)
    (hodd : Odd (pathLength R)) : False := by
  classical
  have := Fintype.ofFinite V
  have hhole : IsHoleList Gᶜ (w :: R) :=
    isHoleList_of_path_add_vertex (G := Gᶜ) hR hlen
      (by rw [SimpleGraph.compl_adj]; exact ⟨hwune, hwu⟩)
      (by rw [SimpleGraph.compl_adj]; exact ⟨hwvne, hwv⟩) hwR
      (fun y hy hc => not_adj_of_compl_adj hc (hwint y hy))
  have heven := hG.even_of_isHoleList_compl hhole
  rw [holeLength_cons _ hR.ne_nil] at heven
  obtain ⟨k, hk⟩ := heven
  obtain ⟨j, hj⟩ := hodd
  omega

/-- An even antipath with one additional complement-edge at either end closes
to an odd antihole. -/
private theorem odd_antihole_absurd_two [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {R : List V} {u v s t : V} (hR : IsAntipathFrom G R u v)
    (hlen : 1 ≤ pathLength R)
    (hsune : s ≠ u) (hsu : ¬ G.Adj s u)
    (htvne : t ≠ v) (htv : ¬ G.Adj t v)
    (hstne : s ≠ t) (hst : ¬ G.Adj s t)
    (hsR : s ∉ R) (htR : t ∉ R)
    (hsv : G.Adj s v) (htu : G.Adj t u)
    (hsint : ∀ y ∈ interior R, G.Adj s y)
    (htint : ∀ y ∈ interior R, G.Adj t y)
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
  have heven := hG.even_of_isHoleList_compl hhole
  rw [holeLength_cons_cons _ _ hR.ne_nil] at heven
  obtain ⟨k, hk⟩ := heven
  obtain ⟨j, hj⟩ := hpar
  omega

/-- Standing hypotheses for a hole `C` with rim `D`, an even antipath `Q` between `D 0` and
`D 1`, and a vertex `z` complete to `Q` and anticomplete to `C.drop 2`. -/
private structure AntipathOnHoleCtx (G : SimpleGraph V) (C q Q : List V) (m n : ℕ) (D : ℕ → V)
    (z : V) : Prop where
  hG : IsBerge G
  hC : IsHoleList G C
  hCm : C.length = m
  hm6 : 6 ≤ m
  hD : ∀ t : ℕ, C[(0 + t) % C.length]? = some (D t)
  hQdef : Q = D 0 :: (q ++ [D 1])
  hqn : q.length = n
  hQn : Q.length = n + 2
  hn3 : 3 ≤ n
  hQp : IsPathFrom Gᶜ Q (D 0) (D 1)
  hQeven : Even (pathLength Q)
  hzQ : VertexComplete G z {v : V | v ∈ Q}
  hzC : VertexAnticomplete G z {v : V | v ∈ C.drop 2}

section AntipathOnHoleHelpers

variable {G : SimpleGraph V} {C q Q : List V} {m n : ℕ} {D : ℕ → V} {z : V}

/-- The hole `C` has positive length. -/
private theorem AntipathOnHoleCtx.hmpos (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    0 < C.length := by
  have := ctx.hCm; have := ctx.hm6; omega

/-- The interior length `n` of `Q` is odd. -/
private theorem AntipathOnHoleCtx.hnodd (ctx : AntipathOnHoleCtx G C q Q m n D z) : Odd n := by
  have hpl : pathLength Q = n + 1 := by rw [pathLength, ctx.hQn]; omega
  have hQev := ctx.hQeven
  rw [hpl] at hQev
  obtain ⟨k, hk⟩ := hQev
  exact ⟨k - 1, by omega⟩

/-- The hole length `m` is even. -/
private theorem AntipathOnHoleCtx.hmeven [Finite V] (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    Even m := by
  have := Fintype.ofFinite V
  have h := ctx.hG.even_of_isHoleList ctx.hC
  simpa only [holeLength, ctx.hCm] using h

/-- Indexing `C` agrees with the rim function `D`. -/
private theorem AntipathOnHoleCtx.getElem_eq (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (t : ℕ) (ht : t < C.length) : C[t]'ht = D t := by
  rw [← rim_eq_getElem ctx.hmpos ctx.hD t]
  exact getElem_congr_idx C ht (Nat.mod_lt _ ctx.hmpos)
    (by rw [Nat.zero_add, Nat.mod_eq_of_lt ht])

/-- Adjacency on the rim `D`. -/
private theorem AntipathOnHoleCtx.radj (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (a b : ℕ) (ha : a < m) (hb : b < m) :
    G.Adj (D a) (D b) ↔
      b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = m - 1) ∨ (b = 0 ∧ a = m - 1) :=
  rim_adj ctx.hC ctx.hmpos ctx.hD ctx.hCm ha hb

/-- Distinct indices below `m` give distinct rim vertices. -/
private theorem AntipathOnHoleCtx.rne (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b) : D a ≠ D b :=
  rim_ne ctx.hC ctx.hmpos ctx.hD ctx.hCm ha hb hab

/-- Every rim vertex lies on `C`. -/
private theorem AntipathOnHoleCtx.rmem (ctx : AntipathOnHoleCtx G C q Q m n D z) (t : ℕ) :
    D t ∈ C :=
  rim_mem ctx.hmpos ctx.hD t

/-- Every vertex of `C` is `D t` for some `t < m`. -/
private theorem AntipathOnHoleCtx.rsurj (ctx : AntipathOnHoleCtx G C q Q m n D z)
    {w : V} (hw : w ∈ C) : ∃ t, t < m ∧ w = D t :=
  rim_surj ctx.hC ctx.hmpos ctx.hD ctx.hCm hw

/-- The rim wraps around at `m`. -/
private theorem AntipathOnHoleCtx.D_m (ctx : AntipathOnHoleCtx G C q Q m n D z) : D m = D 0 :=
  rim_congr ctx.hD (by rw [ctx.hCm, Nat.mod_self, Nat.zero_mod])

/-- Membership in `C.drop 2` in terms of rim indices. -/
private theorem AntipathOnHoleCtx.mem_drop_two_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (w : V) : w ∈ C.drop 2 ↔ ∃ t, 2 ≤ t ∧ t < m ∧ w = D t := by
  have := ctx.hCm; have := ctx.hm6
  constructor
  · intro hw
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hw
    rw [List.length_drop] at hj
    refine ⟨2 + j, by omega, by omega, ?_⟩
    rw [← hje, List.getElem_drop, ctx.getElem_eq (2 + j) (by omega)]
  · rintro ⟨t, ht2, htm, rfl⟩
    have hjm : t - 2 < (C.drop 2).length := by rw [List.length_drop]; omega
    have he : (C.drop 2)[t - 2]'hjm = D t := by
      rw [List.getElem_drop,
        getElem_congr_idx C (by omega) (by omega) (by omega : 2 + (t - 2) = t)]
      exact ctx.getElem_eq t (by omega)
    rw [← he]
    exact List.getElem_mem hjm

/-- The first vertex of `Q` is `D 0`. -/
private theorem AntipathOnHoleCtx.Q_zero (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    Q[0]'(by have := ctx.hQn; omega) = D 0 :=
  getElem_zero_of_head? ctx.hQp.head?_eq (path_length_pos ctx.hQp.isPathList)

/-- The last vertex of `Q` is `D 1`. -/
private theorem AntipathOnHoleCtx.Q_last (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    Q[n + 1]'(by have := ctx.hQn; omega) = D 1 := by
  have h := getElem_last_of_getLast? ctx.hQp.getLast?_eq (path_length_pos ctx.hQp.isPathList)
  have hQn := ctx.hQn
  rw [getElem_congr_idx Q (by omega) (by omega) (by omega : n + 1 = Q.length - 1)]
  exact h

/-- Distinct indices of `Q` give distinct vertices. -/
private theorem AntipathOnHoleCtx.Q_ne (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length) (hij : i ≠ j) :
    Q[i]'hi ≠ Q[j]'hj :=
  path_ne_of_ne_index ctx.hQp.isPathList hi hj hij

/-- Non-consecutive vertices of `Q` are adjacent in `G`. -/
private theorem AntipathOnHoleCtx.Q_adj (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length)
    (hij : i ≠ j) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) : G.Adj (Q[i]'hi) (Q[j]'hj) := by
  by_contra hc
  exact absurd ((ctx.hQp.adj_iff i j hi hj).mp
    (by rw [SimpleGraph.compl_adj]; exact ⟨ctx.Q_ne i j hi hj hij, hc⟩)) (by omega)

/-- Consecutive vertices of `Q` are nonadjacent in `G`. -/
private theorem AntipathOnHoleCtx.Q_not_adj (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length) (hc : i + 1 = j ∨ j + 1 = i) :
    ¬ G.Adj (Q[i]'hi) (Q[j]'hj) :=
  not_adj_of_compl_adj ((ctx.hQp.adj_iff i j hi hj).mpr hc)

/-- The interior of `Q` is `q`. -/
private theorem AntipathOnHoleCtx.interior_Q (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    interior Q = q := by
  simp only [interior, ctx.hQdef, List.tail_cons, List.dropLast_concat]

/-- Indexing `q` shifts by one in `Q`. -/
private theorem AntipathOnHoleCtx.q_getElem (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (j : ℕ) (hj : j < n) :
    q[j]'(by rw [ctx.hqn]; exact hj) = Q[j + 1]'(by have := ctx.hQn; omega) := by
  have hj' : j < q.length := by rw [ctx.hqn]; exact hj
  simpa only [ctx.hQdef, List.getElem_cons_succ] using (List.getElem_append_left' hj' [D 1])

/-- Membership in `q.dropLast` in terms of indices of `Q`. -/
private theorem AntipathOnHoleCtx.mem_dropLast_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (x : V) : x ∈ q.dropLast ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ i + 1 ≤ n ∧ Q[i]'hi = x := by
  have := ctx.hqn; have := ctx.hQn
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    rw [List.length_dropLast] at hj
    refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
    rw [← hje, List.getElem_dropLast, ctx.q_getElem j (by omega)]
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 1 < q.dropLast.length := by rw [List.length_dropLast]; omega
    have he : q.dropLast[i - 1]'hj = Q[i]'hi := by
      rw [List.getElem_dropLast, ctx.q_getElem (i - 1) (by omega)]
      exact getElem_congr_idx Q (by omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Membership in `q.tail` in terms of indices of `Q`. -/
private theorem AntipathOnHoleCtx.mem_tail_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (x : V) : x ∈ q.tail ↔
      ∃ (i : ℕ) (hi : i < Q.length), 2 ≤ i ∧ i ≤ n ∧ Q[i]'hi = x := by
  have := ctx.hqn; have := ctx.hQn
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    rw [List.length_tail] at hj
    refine ⟨j + 2, by omega, by omega, by omega, ?_⟩
    rw [← hje, List.getElem_tail, ctx.q_getElem (j + 1) (by omega)]
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 2 < q.tail.length := by rw [List.length_tail]; omega
    have he : q.tail[i - 2]'hj = Q[i]'hi := by
      rw [List.getElem_tail, ctx.q_getElem (i - 2 + 1) (by omega)]
      exact getElem_congr_idx Q (by omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Membership in `q` in terms of indices of `Q`. -/
private theorem AntipathOnHoleCtx.mem_q_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (x : V) : x ∈ q ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ i ≤ n ∧ Q[i]'hi = x := by
  have := ctx.hqn; have := ctx.hQn
  constructor
  · intro hx
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
    exact ⟨j + 1, by omega, by omega, by omega, by rw [← hje, ctx.q_getElem j (by omega)]⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩
    have hj : i - 1 < q.length := by omega
    have he : q[i - 1]'hj = Q[i]'hi := by
      rw [ctx.q_getElem (i - 1) (by omega)]
      exact getElem_congr_idx Q (by omega) hi (by omega)
    rw [← he]
    exact List.getElem_mem hj

/-- Every interior vertex of `Q` lies outside `C`. -/
private theorem AntipathOnHoleCtx.Q_notMem_C (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (k : ℕ) (hk : k < Q.length) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Q[k]'hk ∉ C := by
  have := ctx.hQn
  intro hkC
  obtain ⟨t, htm, hteq⟩ := ctx.rsurj hkC
  have ht0 : t ≠ 0 := by
    intro ht
    subst ht
    exact ctx.Q_ne k 0 hk (by omega) (by omega) (by rw [hteq, ctx.Q_zero])
  have ht1 : t ≠ 1 := by
    intro ht
    subst ht
    exact ctx.Q_ne k (n + 1) hk (by omega) (by omega) (by rw [hteq, ctx.Q_last])
  exact ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨t, by omega, htm, hteq⟩)
    (ctx.hzQ _ (List.getElem_mem hk))

/-- Every vertex of `q.dropLast` lies outside `C`. -/
private theorem AntipathOnHoleCtx.dropLast_notMem_C (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ∀ y ∈ {x : V | x ∈ q.dropLast}, y ∉ C := by
  intro y hy
  obtain ⟨k, hk, h1, h2, rfl⟩ := (ctx.mem_dropLast_iff y).mp hy
  exact ctx.Q_notMem_C k hk h1 (by omega)

/-- Every vertex of `q.tail` lies outside `C`. -/
private theorem AntipathOnHoleCtx.tail_notMem_C (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ∀ y ∈ {x : V | x ∈ q.tail}, y ∉ C := by
  intro y hy
  obtain ⟨k, hk, h1, h2, rfl⟩ := (ctx.mem_tail_iff y).mp hy
  exact ctx.Q_notMem_C k hk (by omega) h2

/-- Every vertex of `q` lies outside `C`. -/
private theorem AntipathOnHoleCtx.q_notMem_C (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ∀ y ∈ {x : V | x ∈ q}, y ∉ C := by
  intro y hy
  obtain ⟨k, hk, h1, h2, rfl⟩ := (ctx.mem_q_iff y).mp hy
  exact ctx.Q_notMem_C k hk h1 h2

/-- The set `q.dropLast` is anticonnected. -/
private theorem AntipathOnHoleCtx.anticonnected_dropLast
    (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    AnticonnectedSet G {x : V | x ∈ q.dropLast} := by
  have := ctx.hn3; have := ctx.hQn
  have hset : {x : V | x ∈ q.dropLast} = {x : V | x ∈ (Q.drop 1).take (n - 1 - 1 + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [ctx.mem_dropLast_iff y, mem_slice_iff Q (by omega : 1 ≤ n - 1) (by omega)]
    exact ⟨fun ⟨i, hi, h1, h2, h⟩ => ⟨i, hi, h1, by omega, h⟩,
      fun ⟨i, hi, h1, h2, h⟩ => ⟨i, hi, h1, by omega, h⟩⟩
  rw [hset]
  exact anticonnectedSet_setOf_mem_of_isAntipathList
    (isPathList_slice ctx.hQp.isPathList (by omega : 1 < n - 1) (by omega))

/-- The set `q.tail` is anticonnected. -/
private theorem AntipathOnHoleCtx.anticonnected_tail
    (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    AnticonnectedSet G {x : V | x ∈ q.tail} := by
  have := ctx.hn3; have := ctx.hQn
  have hset : {x : V | x ∈ q.tail} = {x : V | x ∈ (Q.drop 2).take (n - 2 + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [ctx.mem_tail_iff y, mem_slice_iff Q (by omega : 2 ≤ n) (by omega)]
  rw [hset]
  exact anticonnectedSet_setOf_mem_of_isAntipathList
    (isPathList_slice ctx.hQp.isPathList (by omega : 2 < n) (by omega))

/-- The set `q` is anticonnected. -/
private theorem AntipathOnHoleCtx.anticonnected_q (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    AnticonnectedSet G {x : V | x ∈ q} := by
  have := ctx.hn3; have := ctx.hQn
  have hset : {x : V | x ∈ q} = {x : V | x ∈ (Q.drop 1).take (n - 1 + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [ctx.mem_q_iff y, mem_slice_iff Q (by omega : 1 ≤ n) (by omega)]
  rw [hset]
  exact anticonnectedSet_setOf_mem_of_isAntipathList
    (isPathList_slice ctx.hQp.isPathList (by omega : 1 < n) (by omega))

/-- Characterizes completeness to `q.dropLast` by indices of `Q`. -/
private theorem AntipathOnHoleCtx.vc_dropLast_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (w : V) : VertexComplete G w {x : V | x ∈ q.dropLast} ↔
      ∀ (i : ℕ) (hi : i < Q.length), 1 ≤ i → i + 1 ≤ n → G.Adj w (Q[i]'hi) := by
  constructor
  · intro h i hi h1 h2
    exact h _ ((ctx.mem_dropLast_iff _).mpr ⟨i, hi, h1, h2, rfl⟩)
  · intro h y hy
    obtain ⟨i, hi, h1, h2, rfl⟩ := (ctx.mem_dropLast_iff y).mp hy
    exact h i hi h1 h2

/-- Characterizes completeness to `q.tail` by indices of `Q`. -/
private theorem AntipathOnHoleCtx.vc_tail_iff (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (w : V) : VertexComplete G w {x : V | x ∈ q.tail} ↔
      ∀ (i : ℕ) (hi : i < Q.length), 2 ≤ i → i ≤ n → G.Adj w (Q[i]'hi) := by
  constructor
  · intro h i hi h1 h2
    exact h _ ((ctx.mem_tail_iff _).mpr ⟨i, hi, h1, h2, rfl⟩)
  · intro h y hy
    obtain ⟨i, hi, h1, h2, rfl⟩ := (ctx.mem_tail_iff y).mp hy
    exact h i hi h1 h2

/-- A vertex complete to both `q.dropLast` and `q.tail` is complete to `q`. -/
private theorem AntipathOnHoleCtx.vc_q_of_both (ctx : AntipathOnHoleCtx G C q Q m n D z)
    {w : V} (hw1 : VertexComplete G w {x : V | x ∈ q.dropLast})
    (hw2 : VertexComplete G w {x : V | x ∈ q.tail}) :
    VertexComplete G w {x : V | x ∈ q} := by
  have := ctx.hn3
  intro y hy
  obtain ⟨i, hi, h1, h2, rfl⟩ := (ctx.mem_q_iff y).mp hy
  rcases Nat.lt_or_ge (i + 1) (n + 1) with h | h
  · exact (ctx.vc_dropLast_iff _).mp hw1 i hi h1 (by omega)
  · exact (ctx.vc_tail_iff _).mp hw2 i hi (by omega) h2

/-- `D 1` is complete to `q.dropLast`. -/
private theorem AntipathOnHoleCtx.D1_vc_dropLast (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    VertexComplete G (D 1) {x : V | x ∈ q.dropLast} := by
  have := ctx.hQn
  refine (ctx.vc_dropLast_iff (D 1)).mpr (fun k hk _ h2 => ?_)
  rw [← ctx.Q_last]
  exact ctx.Q_adj (n + 1) k (by omega) hk (by omega) (by omega) (by omega)

/-- `D 0` is complete to `q.tail`. -/
private theorem AntipathOnHoleCtx.D0_vc_tail (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    VertexComplete G (D 0) {x : V | x ∈ q.tail} := by
  have := ctx.hQn
  refine (ctx.vc_tail_iff (D 0)).mpr (fun k hk h1 _ => ?_)
  rw [← ctx.Q_zero]
  exact ctx.Q_adj 0 k (by omega) hk (by omega) (by omega) (by omega)

/-- `z` is complete to `q.dropLast`. -/
private theorem AntipathOnHoleCtx.z_vc_dropLast (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    VertexComplete G z {x : V | x ∈ q.dropLast} := by
  intro y hy
  obtain ⟨i, hi, -, -, rfl⟩ := (ctx.mem_dropLast_iff y).mp hy
  exact ctx.hzQ _ (List.getElem_mem hi)

/-- `z` is complete to `q.tail`. -/
private theorem AntipathOnHoleCtx.z_vc_tail (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    VertexComplete G z {x : V | x ∈ q.tail} := by
  intro y hy
  obtain ⟨i, hi, -, -, rfl⟩ := (ctx.mem_tail_iff y).mp hy
  exact ctx.hzQ _ (List.getElem_mem hi)

/-- `z` is complete to `q`. -/
private theorem AntipathOnHoleCtx.z_vc_q (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    VertexComplete G z {x : V | x ∈ q} := by
  intro y hy
  obtain ⟨i, hi, -, -, rfl⟩ := (ctx.mem_q_iff y).mp hy
  exact ctx.hzQ _ (List.getElem_mem hi)

/-- `D 1` is not complete to `q`. -/
private theorem AntipathOnHoleCtx.D1_not_vc_q (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ¬ VertexComplete G (D 1) {x : V | x ∈ q} := by
  have := ctx.hn3; have := ctx.hQn
  intro hc
  exact ctx.Q_not_adj (n + 1) n (by omega) (by omega) (Or.inr rfl)
    (by rw [ctx.Q_last]; exact hc _ ((ctx.mem_q_iff _).mpr ⟨n, by omega, by omega, by omega, rfl⟩))

/-- `D 0` is not complete to `q`. -/
private theorem AntipathOnHoleCtx.D0_not_vc_q (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ¬ VertexComplete G (D 0) {x : V | x ∈ q} := by
  have := ctx.hn3; have := ctx.hQn
  intro hc
  exact ctx.Q_not_adj 0 1 (by omega) (by omega) (Or.inl rfl)
    (by rw [ctx.Q_zero]; exact hc _ ((ctx.mem_q_iff _).mpr ⟨1, by omega, by omega, by omega, rfl⟩))

/-- `z` does not lie on the hole `C`. -/
private theorem AntipathOnHoleCtx.z_notMem_C (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    z ∉ C := by
  have := ctx.hm6; have := ctx.hQn
  intro hzmem
  obtain ⟨t, htm, rfl⟩ := ctx.rsurj hzmem
  have hz0 : G.Adj (D t) (D 0) :=
    ctx.hzQ _ (by rw [← ctx.Q_zero]; exact List.getElem_mem (by omega))
  have hz1 : G.Adj (D t) (D 1) :=
    ctx.hzQ _ (by rw [← ctx.Q_last]; exact List.getElem_mem (by omega))
  have h0 := (ctx.radj t 0 htm (by omega)).mp hz0
  have h1 := (ctx.radj t 1 htm (by omega)).mp hz1
  omega

/-- Rim vertices `D w` with `2 ≤ w < m` do not lie on `Q`. -/
private theorem AntipathOnHoleCtx.D_notMem_Q (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (w : ℕ) (hw2 : 2 ≤ w) (hwm : w < m) : D w ∉ Q := by
  have := ctx.hQn
  intro hmem
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
  rcases Nat.lt_or_ge k 1 with h | h
  · have he : Q[0]'(by omega) = D w := by
      rw [← hke]
      exact getElem_congr_idx Q (by omega) hk (by omega)
    rw [ctx.Q_zero] at he
    exact ctx.rne 0 w (by omega) hwm (by omega) he
  rcases Nat.lt_or_ge k (n + 1) with h' | h'
  · exact ctx.Q_notMem_C k hk h (by omega) (hke ▸ ctx.rmem w)
  · have he : Q[n + 1]'(by omega) = D w := by
      rw [← hke]
      exact getElem_congr_idx Q (by omega) hk (by omega)
    rw [ctx.Q_last] at he
    exact ctx.rne 1 w (by omega) hwm (by omega) he

/-- A rim arc between two `Z`-complete vertices with no interior `Z`-complete vertex or
neighbour of `z` has even length. -/
private theorem AntipathOnHoleCtx.even_rimArc [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (Z : Set V) (hZC : ∀ y ∈ Z, y ∉ C) (hZanti : AnticonnectedSet G Z)
    (hzZ : VertexComplete G z Z) (a b : ℕ) (hab : a < b) (hlen : b - a + 2 ≤ m)
    (hlen2 : 2 ≤ b - a) (haZ : VertexComplete G (D a) Z) (hbZ : VertexComplete G (D b) Z)
    (hint : ∀ s, a < s → s < b → ¬ VertexComplete G (D s) Z)
    (hzint : ∀ s, a < s → s < b → ¬ G.Adj z (D s)) : Even (b - a) := by
  have := ctx.hCm
  have hP : IsPathFrom G (rimArc C 0 a b) (D a) (D b) :=
    rimArc_isPathFrom ctx.hC ctx.hmpos ctx.hD ctx.hCm hab hlen
  have hplen : pathLength (rimArc C 0 a b) = b - a := by
    rw [pathLength, rimArc_length C 0 a b (by omega)]
    omega
  have hPout : ∀ w ∈ rimArc C 0 a b, w ∉ Z := fun w hw hwZ =>
    hZC w hwZ (List.mem_rotate.mp (List.mem_of_mem_take hw))
  have hmem_int : ∀ w ∈ interior (rimArc C 0 a b), ∃ s, a < s ∧ s < b ∧ w = D s := by
    intro w hw
    have hwi := (mem_interior_iff_of_pathFrom hP).mp hw
    obtain ⟨s, hsa, hsb, rfl⟩ :=
      (mem_rimArc_iff ctx.hmpos ctx.hD ctx.hCm (le_of_lt hab) (by omega)).mp hwi.1
    refine ⟨s, ?_, ?_, rfl⟩
    · by_contra hc; exact hwi.2.1 (by congr 1; omega)
    · by_contra hc; exact hwi.2.2 (by congr 1; omega)
  rw [← hplen]
  refine even_path_of_complete_ends ctx.hG hZanti hP hPout (by omega) haZ hbZ ?_ hzZ ?_
  · intro w hw; obtain ⟨s, hsa, hsb, rfl⟩ := hmem_int w hw; exact hint s hsa hsb
  · intro w hw; obtain ⟨s, hsa, hsb, rfl⟩ := hmem_int w hw; exact hzint s hsa hsb

/-- Any rim vertex complete to `q.dropLast` is also complete to `q.tail`,
unless it is `D (m - 1)`. -/
private theorem AntipathOnHoleCtx.complete_tail_or_last [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (t : ℕ) (ht2 : 2 ≤ t) (htm : t < m)
    (ht1 : VertexComplete G (D t) {x : V | x ∈ q.dropLast}) :
    VertexComplete G (D t) {x : V | x ∈ q.tail} ∨ t = m - 1 := by
  have := ctx.hn3; have := ctx.hQn; have := ctx.hm6
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot2, htne⟩ := hcon
  have hqn : ¬ G.Adj (D t) (Q[n]'(by omega)) := by
    intro hadj
    refine hnot2 ((ctx.vc_tail_iff _).mpr ?_)
    intro k hk hk2 hkn
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp ht1 k hk (by omega) (by omega)
    · rw [getElem_congr_idx Q hk (by omega) (by omega : k = n)]
      exact hadj
  have hslice : IsAntipathFrom G ((Q.drop 0).take (n - 0 + 1))
      (Q[0]'(by omega)) (Q[n]'(by omega)) :=
    isPathFrom_slice ctx.hQp.isPathList (by omega : 0 < n) (by omega)
  have hsl : pathLength ((Q.drop 0).take (n - 0 + 1)) = n := by
    rw [pathLength, length_slice Q (by omega : (0 : ℕ) ≤ n) (by omega)]
    omega
  refine odd_antihole_absurd ctx.hG hslice (by omega) ?_ ?_ ?_ hqn ?_ ?_
    (by rw [hsl]; exact ctx.hnodd)
  · rw [ctx.Q_zero]; exact ctx.rne t 0 htm (by omega) (by omega)
  · rw [ctx.Q_zero]; intro hadj; have := (ctx.radj t 0 htm (by omega)).mp hadj; omega
  · exact fun he => ctx.Q_notMem_C n (by omega) (by omega) (by omega) (he ▸ ctx.rmem t)
  · intro hmem
    obtain ⟨k, hk, _, hkn, hke⟩ :=
      (mem_slice_iff Q (by omega : (0 : ℕ) ≤ n) (by omega)).mp hmem
    rcases Nat.lt_or_ge k 1 with h | h
    · have he : Q[0]'(by omega) = D t := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.Q_zero] at he
      exact ctx.rne 0 t (by omega) htm (by omega) he
    · exact ctx.Q_notMem_C k hk h hkn (hke ▸ ctx.rmem t)
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.isPathList (by omega : 0 < n) (by omega)).mp hy
    exact (ctx.vc_dropLast_iff _).mp ht1 k hk (by omega) (by omega)

/-- Any rim vertex complete to `q.tail` is also complete to `q.dropLast`, unless it is `D 2`. -/
private theorem AntipathOnHoleCtx.complete_dropLast_or_two [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (t : ℕ) (ht2 : 2 ≤ t) (htm : t < m)
    (ht2c : VertexComplete G (D t) {x : V | x ∈ q.tail}) :
    VertexComplete G (D t) {x : V | x ∈ q.dropLast} ∨ t = 2 := by
  have := ctx.hn3; have := ctx.hQn; have := ctx.hm6
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot1, htne⟩ := hcon
  have hq1 : ¬ G.Adj (D t) (Q[1]'(by omega)) := by
    intro hadj
    refine hnot1 ((ctx.vc_dropLast_iff _).mpr ?_)
    intro k hk hk1 hkn
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [getElem_congr_idx Q hk (by omega) (by omega : k = 1)]
      exact hadj
    · exact (ctx.vc_tail_iff _).mp ht2c k hk (by omega) (by omega)
  have hslice : IsAntipathFrom G ((Q.drop 1).take (n + 1 - 1 + 1))
      (Q[1]'(by omega)) (Q[n + 1]'(by omega)) :=
    isPathFrom_slice ctx.hQp.isPathList (by omega : 1 < n + 1) (by omega)
  have hsl : pathLength ((Q.drop 1).take (n + 1 - 1 + 1)) = n := by
    rw [pathLength, length_slice Q (by omega : (1 : ℕ) ≤ n + 1) (by omega)]
    omega
  refine odd_antihole_absurd ctx.hG hslice (by omega) ?_ hq1 ?_ ?_ ?_ ?_
    (by rw [hsl]; exact ctx.hnodd)
  · exact fun he => ctx.Q_notMem_C 1 (by omega) (by omega) (by omega) (he ▸ ctx.rmem t)
  · rw [ctx.Q_last]; exact ctx.rne t 1 htm (by omega) (by omega)
  · rw [ctx.Q_last]; intro hadj; have := (ctx.radj t 1 htm (by omega)).mp hadj; omega
  · intro hmem
    obtain ⟨k, hk, hk0, hkn, hke⟩ :=
      (mem_slice_iff Q (by omega : (1 : ℕ) ≤ n + 1) (by omega)).mp hmem
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact ctx.Q_notMem_C k hk hk0 (by omega) (hke ▸ ctx.rmem t)
    · have he : Q[n + 1]'(by omega) = D t := by
        rw [← hke]; exact getElem_congr_idx Q (by omega) hk (by omega)
      rw [ctx.Q_last] at he
      exact ctx.rne 1 t (by omega) htm (by omega) he
  · intro y hy
    obtain ⟨k, hk, hk0, hkn, rfl⟩ :=
      (mem_interior_slice_iff ctx.hQp.isPathList (by omega : 1 < n + 1) (by omega)).mp hy
    exact (ctx.vc_tail_iff _).mp ht2c k hk (by omega) (by omega)

/-- `D 2` and `D (m - 1)` cannot both be complete to `q.dropLast` and `q.tail`. -/
private theorem AntipathOnHoleCtx.not_both_ends_full [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    ¬ ((VertexComplete G (D 2) {x : V | x ∈ q.dropLast} ∧
          VertexComplete G (D 2) {x : V | x ∈ q.tail}) ∧
        (VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast} ∧
          VertexComplete G (D (m - 1)) {x : V | x ∈ q.tail})) := by
  have := ctx.hm6; have := ctx.hn3; have := ctx.hQn
  rintro ⟨⟨h21, h22⟩, hm1, hm2⟩
  have h2q := ctx.vc_q_of_both h21 h22
  have hmq := ctx.vc_q_of_both hm1 hm2
  have hQlen1 : 1 ≤ pathLength Q := by rw [pathLength, ctx.hQn]; omega
  refine odd_antihole_absurd_two ctx.hG ctx.hQp hQlen1 ?_ ?_ ?_ ?_ ?_ ?_
    (ctx.D_notMem_Q 2 (by omega) (by omega)) (ctx.D_notMem_Q (m - 1) (by omega) (by omega))
    ?_ ?_ ?_ ?_ ctx.hQeven
  · exact ctx.rne 2 0 (by omega) (by omega) (by omega)
  · intro hadj; have := (ctx.radj 2 0 (by omega) (by omega)).mp hadj; omega
  · exact ctx.rne (m - 1) 1 (by omega) (by omega) (by omega)
  · intro hadj; have := (ctx.radj (m - 1) 1 (by omega) (by omega)).mp hadj; omega
  · exact ctx.rne 2 (m - 1) (by omega) (by omega) (by omega)
  · intro hadj; have := (ctx.radj 2 (m - 1) (by omega) (by omega)).mp hadj; omega
  · exact (ctx.radj 2 1 (by omega) (by omega)).mpr (Or.inr (Or.inl rfl))
  · exact (ctx.radj (m - 1) 0 (by omega) (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · intro y hy; rw [ctx.interior_Q] at hy; exact h2q y hy
  · intro y hy; rw [ctx.interior_Q] at hy; exact hmq y hy

/-- `D 2` cannot be complete only to `q.tail` while `D (m - 1)` is complete only to `q.dropLast`. -/
private theorem AntipathOnHoleCtx.false_of_opposite_ends [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (h2VC2 : VertexComplete G (D 2) {x : V | x ∈ q.tail})
    (h2nVC1 : ¬ VertexComplete G (D 2) {x : V | x ∈ q.dropLast})
    (hmVC1 : VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast})
    (hmnVC2 : ¬ VertexComplete G (D (m - 1)) {x : V | x ∈ q.tail}) : False := by
  have := ctx.hm6; have := ctx.hn3; have := ctx.hQn
  have hnq1 : ¬ G.Adj (D 2) (Q[1]'(by omega)) := by
    intro hadj
    refine h2nVC1 ((ctx.vc_dropLast_iff _).mpr fun k hk _ _ => ?_)
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [getElem_congr_idx Q hk (by omega) (by omega : k = 1)]; exact hadj
    · exact (ctx.vc_tail_iff _).mp h2VC2 k hk (by omega) (by omega)
  have hnqn : ¬ G.Adj (D (m - 1)) (Q[n]'(by omega)) := by
    intro hadj
    refine hmnVC2 ((ctx.vc_tail_iff _).mpr fun k hk _ _ => ?_)
    rcases Nat.lt_or_ge (k + 1) (n + 1) with h | h
    · exact (ctx.vc_dropLast_iff _).mp hmVC1 k hk (by omega) (by omega)
    · rw [getElem_congr_idx Q hk (by omega) (by omega : k = n)]; exact hadj
  have hslice : IsAntipathFrom G ((Q.drop 1).take (n - 1 + 1))
      (Q[1]'(by omega)) (Q[n]'(by omega)) :=
    isPathFrom_slice ctx.hQp.isPathList (by omega : 1 < n) (by omega)
  have hsl : pathLength ((Q.drop 1).take (n - 1 + 1)) = n - 1 := by
    rw [pathLength, length_slice Q (by omega : (1 : ℕ) ≤ n) (by omega)]
    omega
  have hmem : ∀ y, y ∈ (Q.drop 1).take (n - 1 + 1) →
      ∃ (k : ℕ) (hk : k < Q.length), 1 ≤ k ∧ k ≤ n ∧ Q[k]'hk = y :=
    fun y hy => (mem_slice_iff Q (by omega : (1 : ℕ) ≤ n) (by omega)).mp hy
  have hint : ∀ y, y ∈ interior ((Q.drop 1).take (n - 1 + 1)) →
      ∃ (k : ℕ) (hk : k < Q.length), 1 < k ∧ k < n ∧ Q[k]'hk = y :=
    fun y hy => (mem_interior_slice_iff ctx.hQp.isPathList (by omega : 1 < n) (by omega)).mp hy
  refine odd_antihole_absurd_two ctx.hG hslice (by omega) ?_ hnq1 ?_ hnqn ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · exact fun he => ctx.Q_notMem_C 1 (by omega) (by omega) (by omega) (he ▸ ctx.rmem 2)
  · exact fun he => ctx.Q_notMem_C n (by omega) (by omega) (by omega) (he ▸ ctx.rmem (m - 1))
  · exact ctx.rne 2 (m - 1) (by omega) (by omega) (by omega)
  · intro hadj; have := (ctx.radj 2 (m - 1) (by omega) (by omega)).mp hadj; omega
  · intro hmQ; obtain ⟨k, hk, hk1, hkn, hke⟩ := hmem _ hmQ
    exact ctx.Q_notMem_C k hk hk1 hkn (hke ▸ ctx.rmem 2)
  · intro hmQ; obtain ⟨k, hk, hk1, hkn, hke⟩ := hmem _ hmQ
    exact ctx.Q_notMem_C k hk hk1 hkn (hke ▸ ctx.rmem (m - 1))
  · exact (ctx.vc_tail_iff _).mp h2VC2 n (by omega) (by omega) (by omega)
  · exact (ctx.vc_dropLast_iff _).mp hmVC1 1 (by omega) (by omega) (by omega)
  · intro y hy; obtain ⟨k, hk, hk1, hkn, rfl⟩ := hint _ hy
    exact (ctx.vc_tail_iff _).mp h2VC2 k hk (by omega) (by omega)
  · intro y hy; obtain ⟨k, hk, hk1, hkn, rfl⟩ := hint _ hy
    exact (ctx.vc_dropLast_iff _).mp hmVC1 k hk (by omega) (by omega)
  · rw [hsl]; obtain ⟨k, hk⟩ := ctx.hnodd; exact ⟨k, by omega⟩

/-- Prepending `z` to `rimArc C 0 1 tt` forces `tt` to be even when `D tt` and `D s0` are
complete to `q` with no earlier interior complete vertex. -/
private theorem AntipathOnHoleCtx.even_of_prefix_z_arc [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z) (tt s0 : ℕ)
    (htt3 : 3 ≤ tt) (httm : tt + 2 ≤ m) (hs0t : tt < s0) (hs0m : s0 < m)
    (httVC0 : VertexComplete G (D tt) {x : V | x ∈ q})
    (hs0VC0 : VertexComplete G (D s0) {x : V | x ∈ q})
    (httmin : ∀ s, 2 ≤ s → s < tt → ¬ VertexComplete G (D s) {x : V | x ∈ q.dropLast}) :
    Even tt := by
  have := ctx.hQn; have := ctx.hm6; have := ctx.hCm
  set A : List V := rimArc C 0 1 tt
  have hA : IsPathFrom G A (D 1) (D tt) :=
    rimArc_isPathFrom ctx.hC ctx.hmpos ctx.hD ctx.hCm (by omega) (by omega)
  have hAlen : A.length = tt := by rw [rimArc_length C 0 1 tt (by omega)]; omega
  have hzD1 : G.Adj z (D 1) :=
    ctx.hzQ _ (by rw [← ctx.Q_last]; exact List.getElem_mem (by omega))
  have hzA : z ∉ A := fun hzmem =>
    ctx.z_notMem_C (List.mem_rotate.mp (List.mem_of_mem_take hzmem))
  have hzother : ∀ x ∈ A, x ≠ D 1 → ¬ G.Adj z x := by
    intro x hx hx1
    obtain ⟨s, hs1, hst, rfl⟩ :=
      (mem_rimArc_iff ctx.hmpos ctx.hD ctx.hCm (by omega : 1 ≤ tt) (by omega)).mp hx
    have hsne : s ≠ 1 := fun hs => hx1 (by rw [hs])
    exact ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩)
  have hP : IsPathFrom G (z :: A) z (D tt) := isPathFrom_cons hA hzD1 hzA hzother
  have hPlen : pathLength (z :: A) = tt := by
    rw [pathLength]; simp only [List.length_cons, hAlen]; omega
  have hPout : ∀ w ∈ z :: A, w ∉ {x : V | x ∈ q} := by
    intro w hw hwq
    rcases List.mem_cons.mp hw with rfl | hwA
    · exact G.irrefl (ctx.z_vc_q _ hwq)
    · exact ctx.q_notMem_C w hwq (List.mem_rotate.mp (List.mem_of_mem_take hwA))
  have hmem_int : ∀ w ∈ interior (z :: A), ∃ s, 1 ≤ s ∧ s < tt ∧ w = D s := by
    intro w hw
    have hwi := (mem_interior_iff_of_pathFrom hP).mp hw
    have hwA : w ∈ A := (List.mem_cons.mp hwi.1).resolve_left hwi.2.1
    obtain ⟨s, hs1, hst, rfl⟩ :=
      (mem_rimArc_iff ctx.hmpos ctx.hD ctx.hCm (by omega : 1 ≤ tt) (by omega)).mp hwA
    exact ⟨s, hs1, by by_contra hc; exact hwi.2.2 (by congr 1; omega), rfl⟩
  have heven := even_path_of_complete_ends (z := D s0) ctx.hG ctx.anticonnected_q hP hPout
    (by rw [hPlen]; omega) ctx.z_vc_q httVC0 ?_ hs0VC0 ?_
  · rwa [hPlen] at heven
  · intro w hw hw0
    obtain ⟨s, hs1, hslt, rfl⟩ := hmem_int w hw
    by_cases hse : s = 1
    · rw [hse] at hw0; exact ctx.D1_not_vc_q hw0
    · exact httmin s (by omega) hslt (fun y hy => hw0 y (List.mem_of_mem_dropLast hy))
  · intro w hw hadj
    obtain ⟨s, hs1, hslt, rfl⟩ := hmem_int w hw
    have := (ctx.radj s0 s hs0m (by omega)).mp hadj
    omega

/-- If some rim vertex `D t` with `2 ≤ t ≤ m - 2` is complete to `q.dropLast`, then `D 2` is
complete to both `q.dropLast` and `q.tail`. -/
private theorem AntipathOnHoleCtx.complete_two_of_exists_dropLast [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (hex : ∃ t, 2 ≤ t ∧ t + 2 ≤ m ∧ VertexComplete G (D t) {x : V | x ∈ q.dropLast}) :
    VertexComplete G (D 2) {x : V | x ∈ q.dropLast} ∧
      VertexComplete G (D 2) {x : V | x ∈ q.tail} := by
  classical
  have := ctx.hm6
  obtain ⟨tt, ⟨htt2, httm, httVC1⟩, httmin⟩ :
      ∃ tt, (2 ≤ tt ∧ tt + 2 ≤ m ∧
          VertexComplete G (D tt) {x : V | x ∈ q.dropLast}) ∧
        ∀ s, s < tt → ¬ (2 ≤ s ∧ s + 2 ≤ m ∧
          VertexComplete G (D s) {x : V | x ∈ q.dropLast}) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have httVC2 : VertexComplete G (D tt) {x : V | x ∈ q.tail} :=
    (ctx.complete_tail_or_last tt htt2 (by omega) httVC1).resolve_right (by omega)
  by_cases htteq : tt = 2
  · rw [htteq] at httVC1 httVC2; exact ⟨httVC1, httVC2⟩
  exfalso
  have httodd : Odd tt := by
    have heven := ctx.even_rimArc {x : V | x ∈ q.dropLast} ctx.dropLast_notMem_C
      ctx.anticonnected_dropLast ctx.z_vc_dropLast 1 tt (by omega) (by omega) (by omega)
      ctx.D1_vc_dropLast httVC1
      (fun s hs1 hst hs => httmin s hst ⟨by omega, by omega, hs⟩)
      (fun s hs1 hst => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩))
    obtain ⟨k, hk⟩ := heven; exact ⟨k, by omega⟩
  obtain ⟨s0, hs0t, hs0m, hs0VC2⟩ : ∃ s, tt < s ∧ s < m ∧
      VertexComplete G (D s) {x : V | x ∈ q.tail} := by
    by_contra hcon; push Not at hcon
    have heven := ctx.even_rimArc {x : V | x ∈ q.tail} ctx.tail_notMem_C
      ctx.anticonnected_tail ctx.z_vc_tail tt m (by omega) (by omega) (by omega) httVC2
      (by rw [ctx.D_m]; exact ctx.D0_vc_tail) hcon
      (fun s hs1 hs2 => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, hs2, rfl⟩))
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := ctx.hmeven; obtain ⟨c, hc⟩ := httodd; omega
  have hs0VC1 : VertexComplete G (D s0) {x : V | x ∈ q.dropLast} :=
    (ctx.complete_dropLast_or_two s0 (by omega) hs0m hs0VC2).resolve_right (by omega)
  have heven := ctx.even_of_prefix_z_arc tt s0 (by omega) httm hs0t hs0m
    (ctx.vc_q_of_both httVC1 httVC2) (ctx.vc_q_of_both hs0VC1 hs0VC2)
    (fun s hs2 hst hs => httmin s hst ⟨hs2, by omega, hs⟩)
  exact Nat.not_even_iff_odd.mpr httodd heven

/-- Prepending `z` to `(rimArc C 0 tt m).reverse` forces `m - tt + 1` to be even when `D tt` and
`D s0` are complete to `q` with no later interior complete vertex. -/
private theorem AntipathOnHoleCtx.even_of_suffix_z_arc [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z) (tt s0 : ℕ)
    (htt3 : 3 ≤ tt) (httlt : tt < m - 1) (hs01 : 1 < s0) (hs0t : s0 < tt)
    (httVC0 : VertexComplete G (D tt) {x : V | x ∈ q})
    (hs0VC0 : VertexComplete G (D s0) {x : V | x ∈ q})
    (httmax : ∀ s, tt < s → s < m → ¬ VertexComplete G (D s) {x : V | x ∈ q.tail}) :
    Even (m - tt + 1) := by
  have := ctx.hQn; have := ctx.hm6; have := ctx.hCm
  set A : List V := (rimArc C 0 tt m).reverse
  have hA : IsPathFrom G A (D 0) (D tt) := by
    have h := rimArc_reverse_isPathFrom ctx.hC ctx.hmpos ctx.hD ctx.hCm
      (by omega : tt ≤ m) (by omega)
    rwa [ctx.D_m] at h
  have hAlen : A.length = m - tt + 1 := by
    rw [List.length_reverse, rimArc_length C 0 tt m (by omega)]
  have hzD0 : G.Adj z (D 0) :=
    ctx.hzQ _ (by rw [← ctx.Q_zero]; exact List.getElem_mem (by omega))
  have hzA : z ∉ A := fun hzmem =>
    ctx.z_notMem_C (List.mem_rotate.mp (List.mem_of_mem_take (List.mem_reverse.mp hzmem)))
  have hzother : ∀ x ∈ A, x ≠ D 0 → ¬ G.Adj z x := by
    intro x hx hx0
    obtain ⟨s, hts, hsm, rfl⟩ :=
      (mem_rimArc_iff ctx.hmpos ctx.hD ctx.hCm (by omega : tt ≤ m) (by omega)).mp
        (List.mem_reverse.mp hx)
    have hsne : s ≠ m := fun hs => hx0 (by rw [hs, ctx.D_m])
    exact ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩)
  have hP : IsPathFrom G (z :: A) z (D tt) := isPathFrom_cons hA hzD0 hzA hzother
  have hPlen : pathLength (z :: A) = m - tt + 1 := by
    rw [pathLength]; simp only [List.length_cons, hAlen]; omega
  have hPout : ∀ w ∈ z :: A, w ∉ {x : V | x ∈ q} := by
    intro w hw hwq
    rcases List.mem_cons.mp hw with rfl | hwA
    · exact G.irrefl (ctx.z_vc_q _ hwq)
    · exact ctx.q_notMem_C w hwq
        (List.mem_rotate.mp (List.mem_of_mem_take (List.mem_reverse.mp hwA)))
  have hmem_int : ∀ w ∈ interior (z :: A), ∃ s, tt < s ∧ s ≤ m ∧ w = D s := by
    intro w hw
    have hwi := (mem_interior_iff_of_pathFrom hP).mp hw
    have hwA : w ∈ A := (List.mem_cons.mp hwi.1).resolve_left hwi.2.1
    obtain ⟨s, hts, hsm, rfl⟩ :=
      (mem_rimArc_iff ctx.hmpos ctx.hD ctx.hCm (by omega : tt ≤ m) (by omega)).mp
        (List.mem_reverse.mp hwA)
    exact ⟨s, by by_contra hc; exact hwi.2.2 (by congr 1; omega), hsm, rfl⟩
  have heven := even_path_of_complete_ends (z := D s0) ctx.hG ctx.anticonnected_q hP hPout
    (by rw [hPlen]; omega) ctx.z_vc_q httVC0 ?_ hs0VC0 ?_
  · rwa [hPlen] at heven
  · intro w hw hw0
    obtain ⟨s, hts, hsm, rfl⟩ := hmem_int w hw
    by_cases hse : s = m
    · rw [hse, ctx.D_m] at hw0; exact ctx.D0_not_vc_q hw0
    · exact httmax s hts (by omega) (fun y hy => hw0 y (List.mem_of_mem_tail hy))
  · intro w hw hadj
    obtain ⟨s, hts, hsm, rfl⟩ := hmem_int w hw
    by_cases hse : s = m
    · rw [hse, ctx.D_m] at hadj; have := (ctx.radj s0 0 (by omega) (by omega)).mp hadj; omega
    · have := (ctx.radj s0 s (by omega) (by omega)).mp hadj; omega

/-- If some rim vertex `D t` with `3 ≤ t < m` is complete to `q.tail`, then `D (m - 1)` is
complete to both `q.dropLast` and `q.tail`. -/
private theorem AntipathOnHoleCtx.complete_last_of_exists_tail [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z)
    (hex : ∃ t, 3 ≤ t ∧ t < m ∧ VertexComplete G (D t) {x : V | x ∈ q.tail}) :
    VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast} ∧
      VertexComplete G (D (m - 1)) {x : V | x ∈ q.tail} := by
  classical
  have := ctx.hm6
  obtain ⟨t0, ht03, ht0m, ht0VC2⟩ := hex
  let S : Finset ℕ := (Finset.range m).filter (fun j =>
    3 ≤ j ∧ j < m ∧ VertexComplete G (D j) {x : V | x ∈ q.tail})
  have hmemS : ∀ j : ℕ, j ∈ S ↔
      j < m ∧ 3 ≤ j ∧ j < m ∧ VertexComplete G (D j) {x : V | x ∈ q.tail} := by
    intro j; simp only [S, Finset.mem_filter, Finset.mem_range]
  have hSne : S.Nonempty := ⟨t0, (hmemS t0).mpr ⟨ht0m, ht03, ht0m, ht0VC2⟩⟩
  let tt : ℕ := S.max' hSne
  obtain ⟨_, htt3, httm, httVC2⟩ := (hmemS tt).mp (Finset.max'_mem S hSne)
  have httmax : ∀ s, tt < s → s < m → ¬ VertexComplete G (D s) {x : V | x ∈ q.tail} := by
    intro s hts hsm hsVC
    exact (not_lt_of_ge (Finset.le_max' S s ((hmemS s).mpr ⟨hsm, by omega, hsm, hsVC⟩))) hts
  have httVC1 : VertexComplete G (D tt) {x : V | x ∈ q.dropLast} :=
    (ctx.complete_dropLast_or_two tt (by omega) httm httVC2).resolve_right (by omega)
  by_cases htteq : tt = m - 1
  · rw [htteq] at httVC1 httVC2; exact ⟨httVC1, httVC2⟩
  exfalso
  have htteven : Even tt := by
    have htailEven := ctx.even_rimArc {x : V | x ∈ q.tail} ctx.tail_notMem_C
      ctx.anticonnected_tail ctx.z_vc_tail tt m (by omega) (by omega) (by omega) httVC2
      (by rw [ctx.D_m]; exact ctx.D0_vc_tail) httmax
      (fun s hs1 hs2 => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, hs2, rfl⟩))
    obtain ⟨a, ha⟩ := htailEven; obtain ⟨b, hb⟩ := ctx.hmeven; exact ⟨b - a, by omega⟩
  obtain ⟨s0, hs01, hs0t, hs0VC1⟩ : ∃ s, 1 < s ∧ s < tt ∧
      VertexComplete G (D s) {x : V | x ∈ q.dropLast} := by
    by_contra hcon; push Not at hcon
    have heven := ctx.even_rimArc {x : V | x ∈ q.dropLast} ctx.dropLast_notMem_C
      ctx.anticonnected_dropLast ctx.z_vc_dropLast 1 tt (by omega) (by omega) (by omega)
      ctx.D1_vc_dropLast httVC1 hcon
      (fun s hs1 hs2 => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩))
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := htteven; omega
  have hs0VC2 : VertexComplete G (D s0) {x : V | x ∈ q.tail} :=
    (ctx.complete_tail_or_last s0 (by omega) (by omega) hs0VC1).resolve_right (by omega)
  have heven := ctx.even_of_suffix_z_arc tt s0 htt3 (by omega) hs01 hs0t
    (ctx.vc_q_of_both httVC1 httVC2) (ctx.vc_q_of_both hs0VC1 hs0VC2) httmax
  obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := ctx.hmeven; obtain ⟨c, hc⟩ := htteven; omega

/-- At most one of `D 2` and `D (m - 1)` is complete to `q.dropLast` or `q.tail`, and no other
vertex in `C.drop 2` is. -/
private theorem AntipathOnHoleCtx.complete_at_most_one_end [Finite V]
    (ctx : AntipathOnHoleCtx G C q Q m n D z) :
    (∀ t, 2 ≤ t → t < m →
      (VertexComplete G (D t) {x : V | x ∈ q.dropLast} ∨
        VertexComplete G (D t) {x : V | x ∈ q.tail}) → t = 2 ∨ t = m - 1) ∧
    ¬ ((VertexComplete G (D 2) {x : V | x ∈ q.dropLast} ∨
          VertexComplete G (D 2) {x : V | x ∈ q.tail}) ∧
        (VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast} ∨
          VertexComplete G (D (m - 1)) {x : V | x ∈ q.tail})) := by
  have := ctx.hm6
  by_cases hA : VertexComplete G (D 2) {x : V | x ∈ q.dropLast} ∧
      VertexComplete G (D 2) {x : V | x ∈ q.tail}
  · have hno2 : ∀ t, 3 ≤ t → t < m → ¬ VertexComplete G (D t) {x : V | x ∈ q.tail} :=
      fun t ht3 htm ht =>
        ctx.not_both_ends_full ⟨hA, ctx.complete_last_of_exists_tail ⟨t, ht3, htm, ht⟩⟩
    refine ⟨fun t ht2 htm ht => ?_, ?_⟩
    · rcases ht with ht1 | ht2c
      · rcases ctx.complete_tail_or_last t ht2 htm ht1 with ht2' | hlast
        · exact Or.inl (by by_contra hne; exact hno2 t (by omega) htm ht2')
        · exact Or.inr hlast
      · exact Or.inl (by by_contra hne; exact hno2 t (by omega) htm ht2c)
    · rintro ⟨_, hPm⟩
      have hmVC1 : VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast} :=
        hPm.resolve_right (hno2 (m - 1) (by omega) (by omega))
      have heven := ctx.even_rimArc {x : V | x ∈ q.dropLast} ctx.dropLast_notMem_C
        ctx.anticonnected_dropLast ctx.z_vc_dropLast 2 (m - 1) (by omega) (by omega) (by omega)
        hA.1 hmVC1
        (fun s hs1 hs2 hs => hno2 s (by omega) (by omega)
          ((ctx.complete_tail_or_last s (by omega) (by omega) hs).resolve_right (by omega)))
        (fun s hs1 hs2 => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩))
      obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := ctx.hmeven; omega
  · have hno1 : ∀ t, 2 ≤ t → t + 2 ≤ m → ¬ VertexComplete G (D t) {x : V | x ∈ q.dropLast} :=
      fun t ht2 htm ht => hA (ctx.complete_two_of_exists_dropLast ⟨t, ht2, htm, ht⟩)
    refine ⟨fun t ht2 htm ht => ?_, ?_⟩
    · rcases ht with ht1 | ht2c
      · exact Or.inr (by by_contra hne; exact hno1 t ht2 (by omega) ht1)
      · rcases ctx.complete_dropLast_or_two t ht2 htm ht2c with ht1 | htfirst
        · exact Or.inr (by by_contra hne; exact hno1 t ht2 (by omega) ht1)
        · exact Or.inl htfirst
    · rintro ⟨hP2, hPm⟩
      have h2VC2 : VertexComplete G (D 2) {x : V | x ∈ q.tail} :=
        hP2.resolve_left (hno1 2 (by omega) (by omega))
      have hmVC1 : VertexComplete G (D (m - 1)) {x : V | x ∈ q.dropLast} := by
        rcases hPm with h | h
        · exact h
        · exact (ctx.complete_dropLast_or_two (m - 1) (by omega) (by omega) h).resolve_right
            (by omega)
      have hmnVC2 : ¬ VertexComplete G (D (m - 1)) {x : V | x ∈ q.tail} := by
        intro hmVC2
        have heven := ctx.even_rimArc {x : V | x ∈ q.tail} ctx.tail_notMem_C
          ctx.anticonnected_tail ctx.z_vc_tail 2 (m - 1) (by omega) (by omega) (by omega)
          h2VC2 hmVC2
          (fun s hs1 hs2 hs => hno1 s (by omega) (by omega)
            ((ctx.complete_dropLast_or_two s (by omega) (by omega) hs).resolve_right (by omega)))
          (fun s hs1 hs2 => ctx.hzC _ ((ctx.mem_drop_two_iff _).mpr ⟨s, by omega, by omega, rfl⟩))
        obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := ctx.hmeven; omega
      exact ctx.false_of_opposite_ends h2VC2 (hno1 2 (by omega) (by omega)) hmVC1 hmnVC2

end AntipathOnHoleHelpers

/-- Let `G` be Berge, let `C` be a hole of length at least six with vertices `p₁, …, p_m` in order,
and let `Q` be an antipath `p₁-q₁-⋯-q_n-p₂` of even length at least four. Let `z` be complete to
`V(Q)` with no neighbours among `p₃, …, p_m`. Then at most one vertex in `{p₃, …, p_m}` is complete
to `{q₁, …, q_{n-1}}` or to `{q₂, …, q_n}`, and such a vertex is `p₃` or `p_m`. This is statement
3.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem unique_complete_vertex_of_antipath_on_hole [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (C : List V) (p₁ p₂ p₃ pm : V) (rest : List V)
    (hC : IsHoleList G C) (hC6 : 6 ≤ holeLength C)
    (hCdef : C = p₁ :: p₂ :: p₃ :: rest) (hpm : C.getLast? = some pm)
    (q Q : List V) (hQdef : Q = p₁ :: (q ++ [p₂]))
    (hQanti : IsAntipathFrom G Q p₁ p₂)
    (hQlen : 4 ≤ pathLength Q) (hQeven : Even (pathLength Q))
    (z : V) (hzQ : VertexComplete G z {v : V | v ∈ Q})
    (hzC : VertexAnticomplete G z {v : V | v ∈ C.drop 2}) :
    (∀ x ∈ C.drop 2, ∀ y ∈ C.drop 2,
        (VertexComplete G x {v : V | v ∈ q.dropLast} ∨
          VertexComplete G x {v : V | v ∈ q.tail}) →
        (VertexComplete G y {v : V | v ∈ q.dropLast} ∨
          VertexComplete G y {v : V | v ∈ q.tail}) → x = y) ∧
    (∀ x ∈ C.drop 2,
        (VertexComplete G x {v : V | v ∈ q.dropLast} ∨
          VertexComplete G x {v : V | v ∈ q.tail}) → x = p₃ ∨ x = pm) := by
  set m : ℕ := C.length
  set n : ℕ := q.length
  have hCm : C.length = m := rfl
  have hQn : Q.length = n + 2 := by
    simp only [hQdef, List.length_cons, List.length_append, List.length_nil, n]
  have hm6 : 6 ≤ m := by simpa only [holeLength, hCm] using hC6
  have hn3 : 3 ≤ n := by rw [pathLength, hQn] at hQlen; omega
  have hmpos : 0 < C.length := by omega
  obtain ⟨D, hD⟩ := rim_exists (C := C) hmpos 0
  have hDeq : ∀ (t : ℕ) (ht : t < C.length), C[t]'ht = D t := by
    intro t ht
    rw [← rim_eq_getElem hmpos hD t]
    exact getElem_congr_idx C ht (Nat.mod_lt _ hmpos) (by rw [Nat.zero_add, Nat.mod_eq_of_lt ht])
  have hD0 : D 0 = p₁ :=
    (hDeq 0 (by omega)).symm.trans (by simp only [hCdef, List.getElem_cons_zero])
  have hD1 : D 1 = p₂ :=
    (hDeq 1 (by omega)).symm.trans
      (by simp only [hCdef, List.getElem_cons_succ, List.getElem_cons_zero])
  have hD2 : D 2 = p₃ :=
    (hDeq 2 (by omega)).symm.trans
      (by simp only [hCdef, List.getElem_cons_succ, List.getElem_cons_zero])
  have hDm : D (m - 1) = pm := by
    rw [← hDeq (m - 1) (by omega)]
    exact getElem_last_of_getLast? hpm (by omega)
  have ctx : AntipathOnHoleCtx G C q Q m n D z :=
    { hG := hG
      hC := hC
      hCm := hCm
      hm6 := hm6
      hD := hD
      hQdef := by rw [hD0, hD1]; exact hQdef
      hqn := rfl
      hQn := hQn
      hn3 := hn3
      hQp := by rw [hD0, hD1]; exact hQanti
      hQeven := hQeven
      hzQ := hzQ
      hzC := hzC }
  obtain ⟨hmain, hmain2⟩ := ctx.complete_at_most_one_end
  constructor
  · intro x hxC y hyC hx hy
    obtain ⟨t, ht2, htm, rfl⟩ := (ctx.mem_drop_two_iff x).mp hxC
    obtain ⟨s, hs2, hsm, rfl⟩ := (ctx.mem_drop_two_iff y).mp hyC
    rcases hmain t ht2 htm hx with ht | ht <;> rcases hmain s hs2 hsm hy with hs | hs
    · rw [ht, hs]
    · exact (hmain2 ⟨ht ▸ hx, hs ▸ hy⟩).elim
    · exact (hmain2 ⟨hs ▸ hy, ht ▸ hx⟩).elim
    · rw [ht, hs]
  · intro x hxC hx
    obtain ⟨t, ht2, htm, rfl⟩ := (ctx.mem_drop_two_iff x).mp hxC
    rcases hmain t ht2 htm hx with ht | ht
    · rw [ht]; exact Or.inl hD2
    · rw [ht]; exact Or.inr hDm

end PaperLib.PerfectGraph
