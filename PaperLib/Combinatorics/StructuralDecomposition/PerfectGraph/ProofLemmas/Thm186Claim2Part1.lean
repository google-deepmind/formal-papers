/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186FSizeTwo
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubpathIsSlice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PseudowheelBuilder
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleYEdgeParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm183EdgeCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelAttachmentClaim2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_4

/-!
# 18.6, claim (2)

PAPER (published page 114):

> *"(2) There do not exist `a, b` with `1 < a < b ≤ n` such that `p_a` is an attachment of `F`
> and `p_b` is `Y`-complete.*
>
> *For suppose that such `a, b` exist.  From (1), there is an `X`-complete vertex in `F`; and
> from the minimality of `F`, there is a path `p_a-f₁-⋯-f_k` such that `F = {f₁, …, f_k}` and
> `f_k` is the unique `X`-complete vertex in `F`.  Let `W₁` be the set of attachments of
> `F \ {f_k}` in `P`, and `W₂` the set of attachments of `F \ {f₁}` in `P`.  From the minimality
> of `F`, for `i = 1, 2` there is a subpath `p_{a_i}-⋯-p_{b_i}` of `P` (`= P_i` say), such that
> no internal vertex of `P_i` is `Y`-complete, and `W_i ⊆ V(P_i)`, and either `b₂ = n` or
> `a₂ = b₂ = 1`.*
>
> *First assume that `b₂ = n`.  Choose `P₁, P₂` minimal; then `p_{a₁}` is a neighbour of `f₁`,
> and `p₁-⋯-p_{a₁}-f₁-⋯-f_k` is a path `P'` say.  Suppose that there is a `Y`-complete vertex in
> `P'` different from `p₁`.  Then `P'` has length `≥ 4`, and `(X,Y,P')` is a pseudowheel,
> contrary to the optimality of `(X,Y,P)`.  So there are no `Y`-complete vertices in `P'`.  But
> also there are none in `{p_{a₁+1}, …, p_{b₁-1}}` and none in `{p_{a₂+1}, …, p_{b₂-1}}`, so all
> the `Y`-complete vertices of `P` belong to `{p_{b₁}, …, p_{a₂}}`, except for `p₁`.  By 18.4
> there are an odd number, at least `3`, of `Y`-complete edges in this path.  From the minimality
> of `F`, `f₁-⋯-f_k-p_{a₂}-p_{a₂-1}-⋯-p_{b₁}-f₁` is a hole, which therefore also contains an odd
> number `≥ 3` of `Y`-complete edges.  But this contradicts 2.3.*
>
> *So we may assume that `a₂ = b₂ = 1`, and that `p₁ ∈ W₂`, and therefore `b₁ > 1`.  From the
> minimality of `F` there are no edges between `F \ {f₁}` and `V(P \ p₁)`.  Choose `P₁` minimal.
> So `p_{b₁}` is adjacent to `f₁`, and either `a₁ = 1` or `p_{a₁}` is adjacent to `f₁`.  Suppose
> first that an odd number of edges of the path `p₁-⋯-p_{a₁}` are `Y`-complete.  Hence `p₁` has
> no neighbours in `F \ {f_k}`, and so `f₁-⋯-f_k-p₁-⋯-p_{a₁}-f₁` is a hole.  It contains an odd
> number of `Y`-complete edges, and at least three `Y`-complete vertices, because `p₁` is
> `Y`-complete and `p₂` is not, a contradiction to 2.3.  So there are an even number of
> `Y`-complete edges in the path `p₁-⋯-p_{a₁}`, and therefore an odd number in `p_{b₁}-⋯-p_n`,
> since there are an odd number in `P`, and none in `P₁`.  Therefore there are an odd number in
> the path `f_k-⋯-f₁-p_{b₁}-⋯-p_n` (`= R` say).  But an edge of `p_{b₁}-⋯-p_n` is `Y`-complete
> and `p_n` is not, so `b₂ ≤ n − 2`; and since `k ≥ 2`, it follows that `R` has length `≥ 4`.
> Also, at least two vertices of `R` are `Y`-complete, and its ends are not `Y`-complete, and its
> ends are its only `X`-complete vertices.  This contradicts 18.3.  So there is no such `F`.
> This proves (2)."*

Cited results: claim (1), 18.3, 18.4, 2.3, and the optimality clause of `OptimalPseudowheel`.

Index convention: the paper's `p_a` is `P[a-1]` (0-indexed), so *"`1 < a < b ≤ n`"* becomes
`0 < a < b < P.length` below.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm186Claim2

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm186Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Greatest index below `n` satisfying `Q`. -/
theorem exists_greatest {Q : ℕ → Prop} : ∀ n : ℕ, (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  classical
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

omit [Fintype V] [DecidableEq V] in
/-- Every stretch of a list is an infix. -/
private theorem slice_infix (p : List V) (i m : ℕ) : (p.drop i).take m <:+: p := by
  refine ⟨p.take i, (p.drop i).drop m, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- A one-vertex stretch is an infix. -/
private theorem singleton_infix {W : Type*} {l : List W} {x : W} (h : x ∈ l) : [x] <:+: l := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem h
  exact ⟨s, t, by rw [hst]; simp⟩

/-- Rewriting a dependent list index. -/
theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h
  rfl

omit [Fintype V] [DecidableEq V] in
/-- Positional `Y`-edge counts commute with taking an initial segment. -/
theorem yEdgeIdx_take_ncard (G : SimpleGraph V) (Y : Set V) (p : List V)
    {a : ℕ} (ha : a < p.length) :
    (PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (p.take (a + 1))).ncard =
      {k : ℕ | k ∈ PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y p ∧ k <
          a}.ncard := by
  classical
  let A := PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (p.take (a + 1))
  let B := {k : ℕ | k ∈ PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y p ∧ k < a}
  refine Set.ncard_congr (s := A) (t := B) (fun k _ => k) ?_ ?_ ?_
  · intro k hk
    change k ∈ A at hk
    rcases hk with ⟨hk, hkY, hk1Y⟩
    have htake : (p.take (a + 1)).length = a + 1 := by simp; omega
    have hkP : k + 1 < p.length := by rw [htake] at hk; omega
    refine ⟨⟨hkP, ?_, ?_⟩, by rw [htake] at hk; omega⟩
    · simpa only [List.getElem_take] using hkY
    · simpa only [List.getElem_take] using hk1Y
  · intro k l hk hl he
    change k = l at he
    exact he
  · intro k hk
    change k ∈ B at hk
    rcases hk with ⟨⟨hk, hkY, hk1Y⟩, hka⟩
    have htake : (p.take (a + 1)).length = a + 1 := by simp; omega
    have hkTake : k + 1 < (p.take (a + 1)).length := by rw [htake]; omega
    refine ⟨k, ⟨hkTake, ?_, ?_⟩, rfl⟩
    · simpa only [List.getElem_take] using hkY
    · simpa only [List.getElem_take] using hk1Y

omit [Fintype V] [DecidableEq V] in
/-- Positional `Y`-edge counts commute with dropping an initial segment, up to translating
the index. -/
theorem yEdgeIdx_drop_ncard (G : SimpleGraph V) (Y : Set V) (p : List V)
    {b : ℕ} (hb : b < p.length) :
    (PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (p.drop b)).ncard =
      {k : ℕ | k ∈ PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y p ∧ b ≤
          k}.ncard := by
  classical
  let A := PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (p.drop b)
  let B := {k : ℕ | k ∈ PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y p ∧ b ≤ k}
  refine Set.ncard_congr (s := A) (t := B) (fun k _ => b + k) ?_ ?_ ?_
  · intro k hk
    change k ∈ A at hk
    rcases hk with ⟨hk, hkY, hk1Y⟩
    have hkP : b + k + 1 < p.length := by simp only [List.length_drop] at hk; omega
    refine ⟨⟨hkP, ?_, ?_⟩, by omega⟩
    · simpa only [List.getElem_drop] using hkY
    · simpa only [List.getElem_drop, Nat.add_assoc] using hk1Y
  · intro k l hk hl he
    change b + k = b + l at he
    omega
  · intro j hj
    change j ∈ B at hj
    rcases hj with ⟨⟨hj, hjY, hj1Y⟩, hbj⟩
    let k := j - b
    have hkeq : b + k = j := by dsimp [k]; omega
    have hkDrop : k + 1 < (p.drop b).length := by simp only [List.length_drop]; omega
    refine ⟨k, ⟨hkDrop, ?_, ?_⟩, hkeq⟩
    · simpa only [List.getElem_drop, hkeq] using hjY
    · have heq1 : b + (k + 1) = j + 1 := by omega
      simpa only [List.getElem_drop, heq1] using hj1Y

/-- The second entry of a list, read off its tail. -/
theorem tail_head?_getElem {W : Type*} {l : List W} (h : 1 < l.length) :
    l.tail.head? = some (l[1]'h) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < l.tail.length by simp; omega)]
  simp

omit [Fintype V] [DecidableEq V] in
/-- A slice with possibly equal endpoints, packaged with its named ends. -/
theorem isPathFrom_slice_le {G : SimpleGraph V} {p : List V} (h : IsPathList G p)
    {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) := by
  refine ⟨?_, PathBasics.head?_slice p hij hj, PathBasics.getLast?_slice p hij hj⟩
  rcases eq_or_lt_of_le hij with he | hlt
  · have hlen : ((p.drop i).take (j - i + 1)).length = 1 := by
      rw [PathBasics.length_slice p hij hj]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx]
    exact PathBasics.isPathList_singleton G x
  · exact PathBasics.isPathList_slice h hlt hj

omit [Fintype V] [DecidableEq V] in
/-- Removing the first and last vertices from a hole leaves the long arc between their
neighbours. -/
private theorem isPathList_hole_interior {G : SimpleGraph V} {q : List V}
    (hq : IsHoleList G q) :
    IsPathList G ((q.drop 1).take (q.length - 2)) := by
  have hn : 4 ≤ q.length := hq.1
  have hMlen : ((q.drop 1).take (q.length - 2)).length = q.length - 2 := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rw [hnil] at hMlen
    simp at hMlen
    omega
  · exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hq.2.1
  · intro s t hs ht
    have hs2 : s < q.length - 2 := by omega
    have ht2 : t < q.length - 2 := by omega
    have es : ((q.drop 1).take (q.length - 2))[s]'hs = q[1 + s]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    have et : ((q.drop 1).take (q.length - 2))[t]'ht = q[1 + t]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    rw [es, et, hq.2.2 (1 + s) (1 + t) (by omega) (by omega),
      Nat.mod_eq_of_lt (show 1 + s + 1 < q.length by omega),
      Nat.mod_eq_of_lt (show 1 + t + 1 < q.length by omega)]
    omega

omit [DecidableEq V] [Fintype V] in
/-- A leap at an edge of an even hole cannot have a common neighbour which is anticomplete
to the hole: the long arc between the two leap vertices, closed through that common
neighbour, is an odd hole. -/
theorem leap_common_neighbor_contra [Finite V] {G : SimpleGraph V} (hBerge : Berge G)
    {c : List V} (hc : IsHoleList G c) {u v a b x : V}
    (hleap : IsLeapForHole G c u v a b) (hxC : x ∉ c)
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hxanti : ∀ z ∈ c, ¬ G.Adj x z) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, i, hhead, hlast, hlp⟩ := hleap
  let p : List V := c.rotate i
  have hp : IsHoleList G p := by
    simpa [p] using HoleBasics.isHoleList_rotate hc i
  have hpEven : Even p.length := by
    rw [show p.length = c.length by simp [p]]
    exact hBerge.1 c hc
  have hpc : ∀ z : V, z ∈ p ↔ z ∈ c := fun z => by simp [p]
  have hxP : x ∉ p := fun h => hxC ((hpc x).mp h)
  have hpos : 0 < p.length := by have := hp.1; omega
  have huP : u ∈ p := by
    have hp' : p.getLast? = some u := by simpa [p] using hlast
    exact PathBasics.getLast_mem hp'
  have hvP : v ∈ p := by
    have hp' : p.head? = some v := by simpa [p] using hhead
    exact PathBasics.head_mem hp'
  obtain ⟨hdelPath0, -, hab_ne, hab_nadj', hAd, hBd⟩ := hlp
  have hdelPath : IsPathList (G.deleteEdges {s(u, v)}) p := by
    simpa [p] using hdelPath0
  have hn4p : 4 ≤ p.length := hp.1
  have hAdp : ∀ (k : ℕ) (hk : k < p.length),
      ((G.deleteEdges {s(u, v)}).Adj a (p[k]'hk) ↔
        (k = 0 ∨ k = 1 ∨ k = p.length - 1)) := by
    simpa [p] using hAd
  have hBdp : ∀ (k : ℕ) (hk : k < p.length),
      ((G.deleteEdges {s(u, v)}).Adj b (p[k]'hk) ↔
        (k = 0 ∨ k = p.length - 2 ∨ k = p.length - 1)) := by
    simpa [p] using hBd
  have hanot : a ∉ p := by
    intro haP
    have ha0 : (G.deleteEdges {s(u, v)}).Adj a (p[0]'hpos) :=
      (hAdp 0 hpos).mpr (Or.inl rfl)
    obtain ⟨k, hk, hka⟩ := List.getElem_of_mem haP
    have h0 : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk) (p[0]'hpos) := by
      rw [hka]
      exact ha0
    have hk1 : k = 1 := by
      rcases (PathBasics.path_adj_iff hdelPath hk hpos).mp h0 with h | h <;> omega
    have haa : (G.deleteEdges {s(u, v)}).Adj a a := by
      have ha1 := (hAdp k hk).mpr (Or.inr (Or.inl hk1))
      simp [hka] at ha1
    exact (G.deleteEdges {s(u, v)}).irrefl haa
  have hbnot : b ∉ p := by
    intro hbP
    have hb0 : (G.deleteEdges {s(u, v)}).Adj b (p[0]'hpos) :=
      (hBdp 0 hpos).mpr (Or.inl rfl)
    have hbLast : (G.deleteEdges {s(u, v)}).Adj b (p[p.length - 1]'(by omega)) :=
      (hBdp (p.length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hbP
    have h0 : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk) (p[0]'hpos) := by
      rw [hkb]
      exact hb0
    have hk1 : k = 1 := by
      rcases (PathBasics.path_adj_iff hdelPath hk hpos).mp h0 with h | h <;> omega
    have hlastAdj : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk)
        (p[p.length - 1]'(by omega)) := by
      rw [hkb]
      exact hbLast
    rcases (PathBasics.path_adj_iff hdelPath hk (by omega)).mp hlastAdj with h | h <;> omega
  have htrans : ∀ z ∈ p, ∀ w : V, w ∉ p →
      ((G.deleteEdges {s(u, v)}).Adj w z ↔ G.Adj w z) := by
    intro z hz w hw
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hw (h1 ▸ huP)
    · exact hw (h1 ▸ hvP)
  have hab_nadj : ¬ G.Adj a b := by
    intro hab
    apply hab_nadj'
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hanot (h1 ▸ huP)
    · exact hanot (h1 ▸ hvP)
  have hAg : ∀ (k : ℕ) (hk : k < p.length),
      (G.Adj a (p[k]'hk) ↔ (k = 0 ∨ k = 1 ∨ k = p.length - 1)) := by
    intro k hk
    rw [← htrans (p[k]'hk) (List.getElem_mem hk) a hanot]
    exact hAdp k hk
  have hBg : ∀ (k : ℕ) (hk : k < p.length),
      (G.Adj b (p[k]'hk) ↔ (k = 0 ∨ k = p.length - 2 ∨ k = p.length - 1)) := by
    intro k hk
    rw [← htrans (p[k]'hk) (List.getElem_mem hk) b hbnot]
    exact hBdp k hk
  let M : List V := (p.drop 1).take (p.length - 2)
  have hMlen : M.length = p.length - 2 := by simp [M]; omega
  have hn4 : 4 ≤ p.length := hp.1
  have hidx : p.length - 2 - 1 + 1 = p.length - 2 := by omega
  have hMpath : IsPathList G M := by simpa [M] using isPathList_hole_interior hp
  have hMfrom : IsPathFrom G M (p[1]'(by omega)) (p[p.length - 2]'(by omega)) := by
    refine ⟨hMpath, ?_, ?_⟩
    · have h := PathBasics.head?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
      rw [hidx] at h
      simpa [M] using h
    · have h := PathBasics.getLast?_slice p (i := 1) (j := p.length - 2)
          (by omega) (by omega)
      rw [hidx] at h
      simpa [M] using h
  have hMmem : ∀ z : V, z ∈ M ↔
      ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k ≤ p.length - 2 ∧ p[k]'hk = z := by
    intro z
    have h := PathBasics.mem_slice_iff p (i := 1) (j := p.length - 2) (x := z)
      (by omega) (by omega)
    rw [hidx] at h
    simpa [M] using h
  have hMC : ∀ z ∈ M, z ∈ c := by
    intro z hz
    obtain ⟨k, hk, -, -, rfl⟩ := (hMmem z).mp hz
    exact (hpc _).mp (List.getElem_mem hk)
  have hadja : G.Adj a (p[1]'(by omega)) := (hAg 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have hadjb : G.Adj b (p[p.length - 2]'(by omega)) :=
    (hBg (p.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
  have haM : a ∉ M := fun h => hanot ((hpc a).mpr (hMC a h))
  have hbM : b ∉ M := fun h => hbnot ((hpc b).mpr (hMC b h))
  have hsother : ∀ z ∈ M, z ≠ p[1]'(by omega) → ¬ G.Adj a z := by
    intro z hz hz1 haz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem z).mp hz
    have hcases := (hAg k hk).mp haz
    have hkEq : k = 1 := by omega
    exact hz1 (hp.2.1.getElem_inj_iff.mpr hkEq)
  have htother : ∀ z ∈ M, z ≠ p[p.length - 2]'(by omega) → ¬ G.Adj b z := by
    intro z hz hz1 hbz
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem z).mp hz
    have hcases := (hBg k hk).mp hbz
    have hkEq : k = p.length - 2 := by omega
    exact hz1 (hp.2.1.getElem_inj_iff.mpr hkEq)
  let L : List V := a :: (M ++ [b])
  have hL : IsPathFrom G L a b := by
    simpa [L] using PathAttach.isPathFrom_cons_concat hMfrom hadja hadjb hab_nadj hab_ne
      haM hbM hsother htother
  have hLlen : L.length = p.length := by
    have hplen : pathLength L = p.length - 1 := by
      simp only [L, PathAttach.pathLength_cons_append_singleton, hMlen]
      omega
    have := PathBasics.length_eq_pathLength_add_one hL.1
    omega
  have hxL : x ∉ L := by
    intro hx
    change x ∈ a :: (M ++ [b]) at hx
    rcases PathAttach.mem_cons_append_singleton.mp hx with h | h | h
    · exact hxa.ne h
    · exact hxC (hMC x h)
    · exact hxb.ne h
  have hxPath : IsPathFrom G [x] x x :=
    ⟨PathBasics.isPathList_singleton G x, rfl, rfl⟩
  have hHole : IsHoleList G (L ++ [x]) := by
    refine PathGlue.glue_hole hL hxPath ?_ ?_ (by simp [hLlen]; omega)
    · intro z hz hzx
      simp only [List.mem_singleton] at hzx
      subst z
      exact hxL hz
    · intro z hz y hy
      simp only [List.mem_singleton] at hy
      subst y
      constructor
      · intro hzx
        change z ∈ a :: (M ++ [b]) at hz
        rcases PathAttach.mem_cons_append_singleton.mp hz with h | h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact absurd hzx (fun hadj => hxanti z (hMC z h) hadj.symm)
        · exact Or.inl ⟨h, rfl⟩
      · rintro (⟨hz, -⟩ | ⟨hz, -⟩)
        · subst z; exact hxb.symm
        · subst z; exact hxa.symm
  have hEvenNew : Even (holeLength (L ++ [x])) := hBerge.1 _ hHole
  obtain ⟨r, hr⟩ := hpEven
  obtain ⟨s, hs⟩ := hEvenNew
  simp only [holeLength, List.length_append, List.length_singleton, hLlen] at hs
  omega

omit [Fintype V] [DecidableEq V] in
/-- Two disjoint capped edges of a long hole, joined outside the hole by an induced path,
form a long prism. -/
theorem two_caps_contra {G : SimpleGraph V} (hG : InF7 G)
    {C : List V} (hC : IsHoleList G C) (hC6 : 6 ≤ C.length)
    {u v c d g₁ g₂ : V} {S : List V}
    (huC : u ∈ C) (hvC : v ∈ C) (huv : G.Adj u v)
    (hcC : c ∈ C) (hdC : d ∈ C) (hcd : G.Adj c d)
    (huc : u ≠ c) (hud : u ≠ d) (hvc : v ≠ c) (hvd : v ≠ d)
    (hS : IsPathFrom G S g₁ g₂) (hg : g₁ ≠ g₂)
    (hSC : ∀ z ∈ S, z ∉ C)
    (hcross : ∀ z ∈ S, ∀ w ∈ C, G.Adj z w ↔
      ((z = g₁ ∧ (w = u ∨ w = v)) ∨ (z = g₂ ∧ (w = c ∨ w = d)))) : False := by
  classical
  open PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs in
    obtain ⟨D, hD, hDlen, hDmem, hpos, hone, hD0, hD1⟩ :=
      exists_reorient hC huC hvC huv
  have hposD : 0 < D.length := hpos
  have hcyc0 :
      PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD 0 = u := by
    rw [PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc_eq hposD hpos]
    exact hD0
  have hcyc1 :
      PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD 1 = v := by
    rw [PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc_eq hposD hone]
    exact hD1
  have hD6 : 6 ≤ D.length := by omega
  obtain ⟨sc, hsc, hscc⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc_surj hposD ((hDmem c).mpr hcC)
  obtain ⟨sd, hsd, hsdd⟩ :=
    PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc_surj hposD ((hDmem d).mpr hdC)
  have hsc0 : sc ≠ 0 := fun he => huc (by rw [← hscc, he, hcyc0])
  have hsc1 : sc ≠ 1 := fun he => hvc (by rw [← hscc, he, hcyc1])
  have hsd0 : sd ≠ 0 := fun he => hud (by rw [← hsdd, he, hcyc0])
  have hsd1 : sd ≠ 1 := fun he => hvd (by rw [← hsdd, he, hcyc1])
  have hidx := PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc_adj_index hD hposD hsc
      hsd
    (by rw [hscc, hsdd]; exact hcd)
  have hkey : ∀ (c' d' : V) (s t : ℕ), s < D.length → t < D.length →
      PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD s = c' →
      PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD t = d' →
      t = s + 1 → 2 ≤ s → s + 2 ≤ D.length →
      (c' = c ∨ c' = d) → (d' = c ∨ d' = d) → c' ≠ d' → False := by
    intro c' d' s t hs ht hc' hd' hst hs2 hslen hc'cd hd'cd hc'd'
    have hprism := PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentClaim2.long_prism
      hD hposD hD6 hs2 hslen hS hg
      (by intro z hz hzD; exact hSC z hz ((hDmem z).mp hzD))
      (by
        intro z hz w hw
        have hwC : w ∈ C := (hDmem w).mp hw
        rw [hcyc0, hcyc1, show
          PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD s = c' from hc',
          show PaperLib.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs.cyc D hposD (s + 1) =
              d' from
            (hst ▸ hd')]
        constructor
        · intro hzw
          rcases (hcross z hz w hwC).mp hzw with h | h
          · exact Or.inl h
          · refine Or.inr ⟨h.1, ?_⟩
            rcases h.2 with hwc | hwd <;> aesop
        · rintro (h | h)
          · exact (hcross z hz w hwC).mpr (Or.inl h)
          · refine (hcross z hz w hwC).mpr (Or.inr ⟨h.1, ?_⟩)
            rcases h.2 with hwc' | hwd' <;> aesop)
    obtain ⟨A, B, P₁, P₂, P₃, hprism'⟩ := hprism
    exact hG.1.1.2.1 ⟨A, B, P₁, P₂, P₃, hprism'⟩
  have hcdne : c ≠ d := hcd.ne
  rcases hidx with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hkey c d sc sd hsc hsd hscc hsdd e (by omega) (by omega)
      (Or.inl rfl) (Or.inr rfl) hcdne
  · exact hkey d c sd sc hsd hsc hsdd hscc e (by omega) (by omega)
      (Or.inr rfl) (Or.inl rfl) hcdne.symm
  · exact hsc0 e1
  · exact hsd0 e1

/-- The structural data produced by the first half of the printed claim-(2) argument.  Keeping
this package in an opaque declaration prevents the dependent list-index proof from being
reduced again in each of the two parity cases. -/
structure Frame (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V)
    (a b : ℕ) (halen : a < P.length) where
  /-- The path `p_a-f₁-⋯-f_k` from `P[a]` through `F` ending at the unique `X`-complete vertex
  in `F`. -/
  Q : List V
  hQl : IsPathList G Q
  hQlen3 : 3 ≤ Q.length
  hQfrom : IsPathFrom G Q (P[a]'halen) (Q[Q.length - 1]'(by omega))
  htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F
  hFmem : ∀ z : V, z ∈ F ↔
    ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z
  hfkX : VertexComplete G (Q[Q.length - 1]'(by omega)) X
  huniqueX : ∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega)
  /-- The first index (0-indexed, printed `a₁`) on `P` of the subpath `P₁` covering the
  attachments of `F \ {f_k}`. -/
  α : ℕ
  /-- The last index (0-indexed, printed `b₁`) on `P` of the subpath `P₁` covering the
  attachments of `F \ {f_k}`. -/
  β : ℕ
  /-- The first index (0-indexed) on `P` of the subpath `P₂` covering the attachments of
  `F \ {f₁}`. -/
  a₂ : ℕ
  /-- The last index (0-indexed) on `P` of the subpath `P₂` covering the attachments of
  `F \ {f₁}`. -/
  b₂ : ℕ
  hαlt : α < P.length
  hβlt : β < P.length
  ha₂lt : a₂ < P.length
  hb₂lt : b₂ < P.length
  hαa : α ≤ a
  haβ : a ≤ β
  hβb : β ≤ b
  hαatt : P[α]'hαlt ∈
    attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P}
  hβatt : P[β]'hβlt ∈
    attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P}
  hW₁range : ∀ (j : ℕ) (hj : j < P.length),
    P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
      α ≤ j ∧ j ≤ β
  hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
    ¬ VertexComplete G (P[j]'hj) Y
  hP₂noY : ∀ (j : ℕ) (hj : j < P.length), a₂ < j → j < b₂ →
    ¬ VertexComplete G (P[j]'hj) Y
  hP₂ends : (a₂ = 0 ∧ b₂ = 0) ∨ b₂ = P.length - 1
  hW₂range : ∀ (j : ℕ) (hj : j < P.length),
    P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} →
      a₂ ≤ j ∧ j ≤ b₂

end PaperLib.PerfectGraph.ProofLemmas.Thm186Claim2
end
