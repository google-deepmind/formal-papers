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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# The glued subdivision is bipartite

Let `Hs` be a subdivision of `J` with tracks `T u v`, where each track is one edge longer than the
rung `R u v` of a choice of rungs. Suppose that for every cycle of `J`, the sum of the lengths of
the rungs along it has the same parity as its number of vertices. This file shows that `Hs` is
bipartite. A cycle of `Hs` runs through whole tracks, so it follows a cycle of `J`, and the parity
condition makes its length even. The proof builds the two-colouring directly. Weight each edge `uv`
of `J` by the length of `T u v`. Every closed walk in `J` has even total weight, so there is a
parity function on the vertices of `J` that changes along an edge exactly when its weight is odd.
This function extends along the tracks to a two-colouring of `Hs`.

## Main results

* `glued_isBipartite`: the glued subdivision is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

section WalkTools

variable {U : Type*} {J : SimpleGraph U}

/-- The `L`-weighted length of a walk of `J`. -/
private def walkSum (L : U → U → ℕ) {a b : U} (w : J.Walk a b) : ℕ :=
  (w.darts.map (fun d => L d.toProd.1 d.toProd.2)).sum

private theorem walkSum_nil (L : U → U → ℕ) (a : U) :
    walkSum L (SimpleGraph.Walk.nil : J.Walk a a) = 0 := by
  simp [walkSum]

private theorem walkSum_cons (L : U → U → ℕ) {a b c : U} (h : J.Adj a b) (p : J.Walk b c) :
    walkSum L (SimpleGraph.Walk.cons h p) = L a b + walkSum L p := by
  simp [walkSum, SimpleGraph.Walk.darts_cons]

private theorem walkSum_append (L : U → U → ℕ) {a b c : U} (p : J.Walk a b) (q : J.Walk b c) :
    walkSum L (p.append q) = walkSum L p + walkSum L q := by
  simp [walkSum, SimpleGraph.Walk.darts_append]

private theorem walkSum_of_length_zero (L : U → U → ℕ) {a b : U} (p : J.Walk a b)
    (h : p.length = 0) :
    walkSum L p = 0 := by
  have hd : p.darts = [] := by
    have := SimpleGraph.Walk.length_darts p
    rw [h] at this
    exact List.eq_nil_of_length_eq_zero this
  simp [walkSum, hd]

private theorem exists_cons_of_pos_length {b a : U} (p : J.Walk b a) (h : 1 ≤ p.length) :
    ∃ (c : U) (h2 : J.Adj b c) (q : J.Walk c a), p = SimpleGraph.Walk.cons h2 q := by
  cases p with
  | nil => simp at h
  | @cons _ c _ h2 q => exact ⟨c, h2, q, rfl⟩

private theorem walkSum_of_length_one (L : U → U → ℕ) {a b : U} (p : J.Walk a b)
    (h : p.length = 1) :
    walkSum L p = L a b := by
  obtain ⟨c, h2, q, rfl⟩ := exists_cons_of_pos_length p (by omega)
  have hq : q.length = 0 := by simpa using h
  have hcb : c = b := SimpleGraph.Walk.eq_of_length_eq_zero hq
  subst hcb
  rw [walkSum_cons, walkSum_of_length_zero L q hq]
  omega

private theorem walkSum_reverse (L : U → U → ℕ) (hsym : ∀ u v : U, J.Adj u v → L u v = L v u)
    {a b : U} (p : J.Walk a b) : walkSum L p.reverse = walkSum L p := by
  unfold walkSum
  rw [SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro d _
  have hd := hsym d.toProd.1 d.toProd.2 d.adj
  simp only [Function.comp_apply]
  simpa using hd.symm

private theorem walkSum_copy (L : U → U → ℕ) {a b a' b' : U} (p : J.Walk a b) (ha : a = a')
    (hb : b = b') : walkSum L (p.copy ha hb) = walkSum L p := by
  subst ha; subst hb; rfl

/-- A closed walk whose vertices — apart from the repeated basepoint — are pairwise distinct is
literally a cycle of `J` in the list encoding used by the cycle-parity equation. -/
private theorem cycle_case (L : U → U → ℕ)
    (hcyc : ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ pr ∈ c.zip (c.rotate 1), J.Adj pr.1 pr.2) →
      Even (((c.zip (c.rotate 1)).map (fun pr => L pr.1 pr.2)).sum))
    {a : U} (w : J.Walk a a) (hlen : 3 ≤ w.length) (hnd : w.support.tail.Nodup) :
    Even (walkSum L w) := by
  have hsplit : w.support.dropLast ++ [a] = w.support := by
    have h := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w)
    rwa [SimpleGraph.Walk.getLast_support] at h
  have hclen : w.support.dropLast.length = w.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]
    omega
  obtain ⟨x, t, hct⟩ : ∃ x t, w.support.dropLast = x :: t := by
    rcases hcc : w.support.dropLast with _ | ⟨x, t⟩
    · rw [hcc] at hclen; simp only [List.length_nil] at hclen; omega
    · exact ⟨x, t, rfl⟩
  have h1 : x :: (t ++ [a]) = a :: w.support.tail := by
    rw [SimpleGraph.Walk.cons_tail_support w, ← hsplit, hct]
    rfl
  rw [List.cons.injEq] at h1
  obtain ⟨hxa, hta⟩ := h1
  have hrot : (w.support.dropLast).rotate 1 = w.support.tail := by
    rw [hct, List.rotate_cons_succ, List.rotate_zero, hxa, hta]
  have hzip : (w.support.dropLast).zip ((w.support.dropLast).rotate 1)
      = w.darts.map (fun d => d.toProd) := by
    rw [hrot, ← SimpleGraph.Walk.map_fst_darts, ← SimpleGraph.Walk.map_snd_darts, List.zip_map']
  have hnodup : (w.support.dropLast).Nodup := by
    have hp := List.rotate_perm (w.support.dropLast) 1
    refine (List.Perm.nodup_iff hp).mp ?_
    rw [hrot]; exact hnd
  have hsum : walkSum L w
      = (((w.support.dropLast).zip ((w.support.dropLast).rotate 1)).map
          (fun pr => L pr.1 pr.2)).sum := by
    rw [hzip, List.map_map]
    rfl
  rw [hsum]
  refine hcyc _ (by omega) hnodup ?_
  intro pr hpr
  rw [hzip] at hpr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hpr
  exact d.adj

/-- A walk with a repeated vertex splits off a nontrivial closed sub-walk. -/
private theorem split_of_not_nodup (L : U → U → ℕ) {b a : U} (p : J.Walk b a)
    (hnd : ¬ p.support.Nodup) :
    ∃ (x : U) (p' : J.Walk b a) (C : J.Walk x x),
      p'.length + C.length = p.length ∧ 1 ≤ C.length ∧
      walkSum L p' + walkSum L C = walkSum L p := by
  classical
  rw [List.nodup_iff_count_le_one] at hnd
  push Not at hnd
  obtain ⟨x, hx2⟩ := hnd
  have hxmem : x ∈ p.support := List.count_pos_iff.mp (by omega)
  obtain ⟨p1, p2, hspec, hcount1⟩ :
      ∃ (p1 : J.Walk b x) (p2 : J.Walk x a), p1.append p2 = p ∧
        List.count x p1.support = 1 :=
    ⟨p.takeUntil x hxmem, p.dropUntil x hxmem, SimpleGraph.Walk.take_spec p hxmem,
      SimpleGraph.Walk.count_support_takeUntil_eq_one p hxmem⟩
  have hcnt : List.count x p.support = 1 + List.count x p2.support.tail := by
    rw [← hspec, SimpleGraph.Walk.support_append, List.count_append, hcount1]
  have hx3 : x ∈ p2.support.tail := List.count_pos_iff.mp (by omega)
  have hp2len : 1 ≤ p2.length := by
    have h2 : p2.support.length = p2.length + 1 := SimpleGraph.Walk.length_support p2
    have h4 : 0 < p2.support.tail.length := by
      cases hh : p2.support.tail with
      | nil => rw [hh] at hx3; simp at hx3
      | cons _ _ => simp
    have h3 : p2.support.tail.length = p2.support.length - 1 := by simp
    omega
  obtain ⟨c, h2, q, hq⟩ := exists_cons_of_pos_length p2 hp2len
  have hxq : x ∈ q.support := by
    rw [hq] at hx3; simpa using hx3
  obtain ⟨r1, r2, hrspec⟩ :
      ∃ (r1 : J.Walk c x) (r2 : J.Walk x a), r1.append r2 = q :=
    ⟨q.takeUntil x hxq, q.dropUntil x hxq, SimpleGraph.Walk.take_spec q hxq⟩
  have hlp : p1.length + p2.length = p.length := by
    rw [← hspec, SimpleGraph.Walk.length_append]
  have hlq : r1.length + r2.length = q.length := by
    rw [← hrspec, SimpleGraph.Walk.length_append]
  have hlp2 : p2.length = q.length + 1 := by
    rw [hq, SimpleGraph.Walk.length_cons]
  have hsp : walkSum L p1 + walkSum L p2 = walkSum L p := by
    rw [← hspec, walkSum_append]
  have hsq : walkSum L r1 + walkSum L r2 = walkSum L q := by
    rw [← hrspec, walkSum_append]
  have hsp2 : walkSum L p2 = L x c + walkSum L q := by
    rw [hq, walkSum_cons]
  refine ⟨x, p1.append r2, SimpleGraph.Walk.cons h2 r1, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega
  · rw [SimpleGraph.Walk.length_cons]; omega
  · rw [walkSum_append, walkSum_cons]; omega

/-- **Every closed walk of `J` has even weighted length**, given that every cycle does. -/
private theorem closed_even (L : U → U → ℕ)
    (hsym : ∀ u v : U, J.Adj u v → L u v = L v u)
    (hcyc : ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ pr ∈ c.zip (c.rotate 1), J.Adj pr.1 pr.2) →
      Even (((c.zip (c.rotate 1)).map (fun pr => L pr.1 pr.2)).sum)) :
    ∀ (n : ℕ) (a : U) (w : J.Walk a a), w.length ≤ n → Even (walkSum L w) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a w hw
    rw [walkSum_of_length_zero L w (by omega)]
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro a w hw
    by_cases hle : w.length ≤ n
    · exact ih a w hle
    push Not at hle
    have hwn : w.length = n + 1 := by omega
    cases w with
    | nil => rw [walkSum_nil]; exact ⟨0, rfl⟩
    | @cons _ b _ h p =>
      have hplen : p.length = n := by simpa using hwn
      by_cases hnd : p.support.Nodup
      · rcases Nat.lt_or_ge p.length 2 with hs | hs
        · rcases Nat.lt_or_ge p.length 1 with hs0 | hs1
          · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega)) h.ne'
          · have hp1 : p.length = 1 := by omega
            rw [walkSum_cons, walkSum_of_length_one L p hp1, hsym a b h]
            exact ⟨L b a, rfl⟩
        · refine cycle_case L hcyc _ ?_ ?_
          · rw [SimpleGraph.Walk.length_cons]; omega
          · simpa using hnd
      · obtain ⟨x, p', C, hlen', hClen, hsum'⟩ := split_of_not_nodup L p hnd
        have e1 : Even (walkSum L (SimpleGraph.Walk.cons h p')) := by
          refine ih a _ ?_
          rw [SimpleGraph.Walk.length_cons]
          omega
        have e2 : Even (walkSum L C) := by
          refine ih x C ?_
          omega
        rw [walkSum_cons] at e1
        rw [walkSum_cons, ← hsum', ← Nat.add_assoc]
        exact e1.add e2

/-- **A parity potential.**  If every cycle of `J` has even `L`-weight then there is
`f : U → ZMod 2` with `f v = f u + L u v` across every edge. -/
private theorem exists_potential (L : U → U → ℕ)
    (hsym : ∀ u v : U, J.Adj u v → L u v = L v u)
    (hcyc : ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ pr ∈ c.zip (c.rotate 1), J.Adj pr.1 pr.2) →
      Even (((c.zip (c.rotate 1)).map (fun pr => L pr.1 pr.2)).sum)) :
    ∃ f : U → ZMod 2, ∀ u v : U, J.Adj u v → f v = f u + ((L u v : ℕ) : ZMod 2) := by
  classical
  have hclosed : ∀ (a : U) (w : J.Walk a a), Even (walkSum L w) :=
    fun a w => closed_even L hsym hcyc w.length a w le_rfl
  have key : ∀ (u v : U), J.Adj u v → ∀ (z : U) (wu : J.Walk z u) (wv : J.Walk z v),
      ((walkSum L wv : ℕ) : ZMod 2)
        = ((walkSum L wu : ℕ) : ZMod 2) + ((L u v : ℕ) : ZMod 2) := by
    intro u v h z wu wv
    have hW := hclosed z (wu.append (SimpleGraph.Walk.cons h wv.reverse))
    rw [walkSum_append, walkSum_cons, walkSum_reverse L hsym] at hW
    have h0 : ((walkSum L wu + (L u v + walkSum L wv) : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even).mpr hW
    push_cast at h0
    have h2 : ∀ x y z : ZMod 2, x + (y + z) = 0 → z = x + y := by decide
    exact h2 _ _ _ h0
  have hreach : ∀ u : U, J.Reachable ((J.connectedComponentMk u).out) u := by
    intro u
    exact SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq (J.connectedComponentMk u))
  refine ⟨fun u => ((walkSum L (hreach u).some : ℕ) : ZMod 2), ?_⟩
  intro u v h
  have hr' : (J.connectedComponentMk u).out = (J.connectedComponentMk v).out :=
    congrArg _ (SimpleGraph.ConnectedComponent.sound h.reachable)
  have hh := key u v h ((J.connectedComponentMk u).out) ((hreach u).some)
      (((hreach v).some).copy hr'.symm rfl)
  rw [walkSum_copy] at hh
  exact hh

private theorem sum_map_add_one {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map (fun x => g x + 1)).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

end WalkTools

section Colour

variable {U Wt : Type*}

/-- An entry of a list at a position which is neither the first nor the last is an interior
vertex of the corresponding track. -/
private theorem mem_trackInterior_getElem' (q : List Wt) (k : ℕ) (hk : k + 2 < q.length) :
    q[k + 1]'(by omega) ∈ trackInterior q := by
  have hlen : k < q.tail.dropLast.length := by
    simp only [List.length_dropLast, List.length_tail]
    omega
  have hmem := List.getElem_mem hlen
  simp only [List.getElem_dropLast, List.getElem_tail] at hmem
  exact hmem

private theorem getElem_congr_index (q : List Wt) (m m' : ℕ) (hm : m < q.length)
    (hm' : m' < q.length)
    (h : m = m') : q[m]'hm = q[m']'hm' := by
  subst h; rfl

open scoped Classical in
/-- The colouring of the subdivided graph: a vertex sitting at position `i` of the track
`T u v` gets the colour `f u + i`. -/
private noncomputable def gcol (J : SimpleGraph U) (T : U → U → List Wt) (f : U → ZMod 2)
    (w : Wt) : ZMod 2 :=
  if h : ∃ p : U × U, J.Adj p.1 p.2 ∧ ∃ i : ℕ, (T p.1 p.2)[i]? = some w then
    f h.choose.1 + ((h.choose_spec.2.choose : ℕ) : ZMod 2)
  else 0

private theorem gcol_spec (J : SimpleGraph U) (T : U → U → List Wt) (f : U → ZMod 2)
    (w : Wt) (a b : U) (hab : J.Adj a b) (j : ℕ) (hj : (T a b)[j]? = some w)
    (huniq : ∀ (a' b' : U), J.Adj a' b' → ∀ j' : ℕ, (T a' b')[j']? = some w →
      f a' + ((j' : ℕ) : ZMod 2) = f a + ((j : ℕ) : ZMod 2)) :
    gcol J T f w = f a + ((j : ℕ) : ZMod 2) := by
  have hex : ∃ p : U × U, J.Adj p.1 p.2 ∧ ∃ i : ℕ, (T p.1 p.2)[i]? = some w :=
    ⟨(a, b), hab, j, hj⟩
  unfold gcol
  rw [dite_eq_left hex]
  exact huniq _ _ hex.choose_spec.1 _ hex.choose_spec.2.choose_spec

end Colour

/-- Two positions for the same vertex on the same undirected edge track receive the same colour. -/
private theorem gcol_eq_on_same_edge {U Wt : Type*} {J : SimpleGraph U} {Hs : SimpleGraph Wt}
    {ι : U → Wt} {T : U → U → List Wt} {f : U → ZMod 2}
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom Hs (T u v) (ι u) (ι v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hf : ∀ x y : U, J.Adj x y → f y = f x + ((((T x y).length - 1 : ℕ)) : ZMod 2))
    {w : Wt} {a b u v : U} (hab : J.Adj a b) (huv : J.Adj u v)
    (hsame : s(u, v) = s(a, b)) {j i : ℕ} (hj : (T a b)[j]? = some w) (hi : (T u v)[i]? = some w) :
    f a + ((j : ℕ) : ZMod 2) = f u + ((i : ℕ) : ZMod 2) := by
  obtain ⟨hjlt, hjw⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hilt, hiw⟩ := List.getElem?_eq_some_iff.mp hi
  rw [Sym2.eq_iff] at hsame
  rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hij : i = j :=
      ((htrack u v huv).nodup.getElem_inj_iff (i := i) (hi := hilt) (j := j) (hj := hjlt)).mp
        (by rw [hiw, hjw])
    rw [hij]
  · have hrv : T v u = (T u v).reverse := hrev u v huv
    have hjlt' : j < (T u v).reverse.length := hrv ▸ hjlt
    have e1 : (T v u)[j]'hjlt = (T u v).reverse[j]'hjlt' := List.getElem_of_eq hrv hjlt
    have hjn : j < (T u v).length := List.length_reverse ▸ hjlt'
    have e2 : (T u v).reverse[j]'hjlt' = (T u v)[(T u v).length - 1 - j]'(by omega) := by
      rw [List.getElem_reverse]
    have hidx : i = (T u v).length - 1 - j :=
      ((htrack u v huv).nodup.getElem_inj_iff (i := i) (hi := hilt)
        (j := (T u v).length - 1 - j) (hj := by omega)).mp (by rw [hiw, ← e2, ← e1, hjw])
    have hcast : (((T u v).length - 1 : ℕ) : ZMod 2) =
        (((T u v).length - 1 - j : ℕ) : ZMod 2) + ((j : ℕ) : ZMod 2) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hidx, hf u v huv, hcast]
    have halg : ∀ x y z : ZMod 2, x + (y + z) + z = x + y := by decide
    exact halg _ _ _

/-- A vertex shared by tracks of two distinct edges of `J` must be an endpoint of both, so both
tracks assign it the same colour. -/
private theorem gcol_eq_on_diff_edge {U Wt : Type*} {J : SimpleGraph U} {Hs : SimpleGraph Wt}
    {ι : U → Wt} {T : U → U → List Wt} {f : U → ZMod 2}
    (hιinj : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom Hs (T u v) (ι u) (ι v))
    (hdisjint : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hf : ∀ x y : U, J.Adj x y → f y = f x + ((((T x y).length - 1 : ℕ)) : ZMod 2))
    {w : Wt} {a b u v : U} (hab : J.Adj a b) (huv : J.Adj u v)
    (hdiff : s(u, v) ≠ s(a, b)) {j i : ℕ} (hj : (T a b)[j]? = some w) (hi : (T u v)[i]? = some w) :
    f a + ((j : ℕ) : ZMod 2) = f u + ((i : ℕ) : ZMod 2) := by
  obtain ⟨hjlt, hjw⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hilt, hiw⟩ := List.getElem?_eq_some_iff.mp hi
  have hhead : ∀ x y : U, J.Adj x y → (T x y)[0]? = some (ι x) := fun x y hxy => by
    have h := (htrack x y hxy).head?_eq; rwa [List.head?_eq_getElem?] at h
  have hlast : ∀ x y : U, J.Adj x y → (T x y)[(T x y).length - 1]? = some (ι y) := fun x y hxy => by
    have h := (htrack x y hxy).getLast?_eq; rwa [List.getLast?_eq_getElem?] at h
  have hend : ∀ (x y : U) (hxy : J.Adj x y) (k : ℕ) (hk : k < (T x y).length),
      (T x y)[k]'hk = w → w ∉ trackInterior (T x y) → k = 0 ∨ k = (T x y).length - 1 := by
    intro x y _ k hk hkw hnot
    by_contra hc; push Not at hc; obtain ⟨hc0, hc1⟩ := hc
    have hmem := mem_trackInterior_getElem' (T x y) (k - 1) (by omega)
    rw [getElem_congr_index (T x y) (k - 1 + 1) k (by omega) hk (by omega), hkw] at hmem
    exact hnot hmem
  have hicase := hend u v huv i hilt hiw
    (fun hc => hdisjint u v a b huv hab hdiff w hc (hjw ▸ List.getElem_mem hjlt))
  have hjcase := hend a b hab j hjlt hjw
    (fun hc => hdisjint a b u v hab huv hdiff.symm w hc (hiw ▸ List.getElem_mem hilt))
  have hval : ∀ (x y : U) (hxy : J.Adj x y) (k : ℕ), (T x y)[k]? = some w →
      k = 0 ∨ k = (T x y).length - 1 → ∃ z : U, ι z = w ∧ f x + ((k : ℕ) : ZMod 2) = f z := by
    rintro x y hxy k hk (rfl | rfl)
    · exact ⟨x, Option.some_injective _ ((hhead x y hxy).symm.trans hk), by simp⟩
    · exact ⟨y, Option.some_injective _ ((hlast x y hxy).symm.trans hk), (hf x y hxy).symm⟩
  obtain ⟨z₁, hz₁, heq₁⟩ := hval a b hab j hj hjcase
  obtain ⟨z₂, hz₂, heq₂⟩ := hval u v huv i hi hicase
  rw [heq₁, heq₂, hιinj (hz₁.trans hz₂.symm)]

omit [Fintype V] [DecidableEq V] in
/-- Let `Hs` be a subdivision of `J`, given by an injective map `ι` and tracks `T u v` from `ι u` to
`ι v` that satisfy the conditions of a subdivision. Suppose each track `T u v` has length one more
than the rung `R u v`. Suppose also that for every cycle `c` of `J` with at least three vertices,
the sum of the lengths of the rungs along `c` has the same parity as the number of vertices of `c`.
Then `Hs` is bipartite. -/
theorem glued_isBipartite {U : Type*} [Finite U] {Wt : Type*}
    (J : SimpleGraph U)
    (R : U → U → List V)
    (Hs : SimpleGraph Wt) (ι : U → Wt) (T : U → U → List Wt)
    (hιinj : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom Hs (T u v) (ι u) (ι v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hedges : Hs.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    (hTlen : ∀ u v : U, J.Adj u v → trackLength (T u v) = pathLength (R u v) + 1)
    (hcycle : ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) →
      ((c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum ≡ c.length [MOD 2]) :
    Hs.IsBipartite := by
  have := Fintype.ofFinite U
  classical
  have hsym : ∀ x y : U, J.Adj x y → trackLength (T x y) = trackLength (T y x) := fun x y hxy => by
    rw [hrev x y hxy]; simp [trackLength]
  have hcyc : ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ pr ∈ c.zip (c.rotate 1), J.Adj pr.1 pr.2) →
      Even (((c.zip (c.rotate 1)).map (fun pr => trackLength (T pr.1 pr.2))).sum) := by
    intro c h3 hnd hadj
    have h1 := hcycle c h3 hnd hadj
    have hmap : ((c.zip (c.rotate 1)).map (fun pr => trackLength (T pr.1 pr.2))) =
        (c.zip (c.rotate 1)).map (fun pr => pathLength (R pr.1 pr.2) + 1) :=
      List.map_congr_left (fun pr hpr => hTlen pr.1 pr.2 (hadj pr hpr))
    have hlenzip : (c.zip (c.rotate 1)).length = c.length := by simp [List.length_zip]
    rw [hmap, sum_map_add_one, hlenzip, Nat.even_iff]
    unfold Nat.ModEq at h1
    omega
  obtain ⟨f, hf⟩ := exists_potential (J := J) (fun x y => trackLength (T x y)) hsym hcyc
  have huniq : ∀ (w : Wt) (a b : U), J.Adj a b → ∀ j : ℕ, (T a b)[j]? = some w →
      ∀ (u v : U), J.Adj u v → ∀ i : ℕ, (T u v)[i]? = some w →
      f a + ((j : ℕ) : ZMod 2) = f u + ((i : ℕ) : ZMod 2) := by
    intro w a b hab j hj u v huv i hi
    by_cases hsame : s(u, v) = s(a, b)
    · exact gcol_eq_on_same_edge htrack hrev hf hab huv hsame hj hi
    · exact gcol_eq_on_diff_edge hιinj htrack hdisjint hf hab huv hsame hj hi
  have hg : ∀ (u v : U), J.Adj u v → ∀ (m : ℕ) (hm : m < (T u v).length),
      gcol J T f ((T u v)[m]'hm) = f u + ((m : ℕ) : ZMod 2) := fun u v huv m hm =>
    gcol_spec J T f _ u v huv m (by rw [List.getElem?_eq_getElem hm])
      (fun a' b' hab' j' hj' => huniq _ a' b' hab' j' hj' u v huv m
        (by rw [List.getElem?_eq_getElem hm]))
  have hvalid : ∀ x y : Wt, Hs.Adj x y → gcol J T f x ≠ gcol J T f y := by
    intro x y hxy
    have hmem : s(x, y) ∈ Hs.edgeSet := hxy
    rw [hedges] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨u, v, huv, k, hk, hek⟩ := hmem
    have halg : ∀ x y : ZMod 2, x + y ≠ x + (y + 1) := by decide
    rcases (Sym2.eq_iff.mp hek) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, hg u v huv k (by omega), hg u v huv (k + 1) hk]
      push_cast; exact halg _ _
    · rw [hx, hy, hg u v huv (k + 1) hk, hg u v huv k (by omega)]
      push_cast; exact fun hcon => halg _ _ hcon.symm
  refine ⟨SimpleGraph.Coloring.mk (fun w => if gcol J T f w = 0 then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  have h := hvalid x y hxy
  have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases hx0 : gcol J T f x = 0
  · have hy0 : gcol J T f y ≠ 0 := fun hy0 => h (hx0.trans hy0.symm)
    simp [hx0, hy0]
  · have hy0 : gcol J T f y = 0 := by by_contra hy0; exact h ((hone _ hx0).trans (hone _ hy0).symm)
    simp [hx0, hy0]

end PaperLib.PerfectGraph
