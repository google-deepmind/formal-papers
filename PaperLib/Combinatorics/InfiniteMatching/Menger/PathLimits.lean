/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Switching
import Mathlib.Tactic.Choose

/-!
# Limits and finite pieces of alternating paths

Part of the proof of the undirected infinite Menger theorem of Aharoni and Berger
(*Inventiones Mathematicae* 176 (2009), 1–62). For the statement see
`PaperLib.SimpleGraph.infiniteMenger` in `InfiniteMatching.InfiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web.CardinalInduction

namespace AlternatingPath
open Set
variable {Z Y : Warp G}

/-- The first specified links agree in direction and in their lists of vertices. -/
@[expose] def agreesOnPrefix (R Q : AlternatingPath Z Y) (m : ℕ) :=
  ∀ j < m,
    R.backward j = Q.backward j ∧
      (SimpleGraph.Walk.support (R.link j)) = SimpleGraph.Walk.support (Q.link j)

open scoped Classical in
private lemma nonempty_safeIntervals_of_arbitrarily_long_prefixes (Q : AlternatingPath Z Y)
    (w : Q.size = none)
    (g :
      ∀ n,
        ∃ (R : AlternatingPath Z Y) (m : ℕ),
          n < m ∧ R.size = some m ∧ R.agreesOnPrefix Q m ∧ Nonempty R.SafeIntervals) :
    Nonempty Q.SafeIntervals := by
  have p {R : AlternatingPath Z Y} {m} (c : R.agreesOnPrefix Q m) {j} (lt : j < m) :
    (SimpleGraph.Walk.support (R.link j).reverse) =
      SimpleGraph.Walk.support (Q.link j).reverse :=
    by simpa only [SimpleGraph.Walk.support_reverse] using congrArg List.reverse (c j lt).2
  have q (R : AlternatingPath Z Y) {m j} (size : R.size = some m) (lt : j < m) :
    ∀ k, R.size = some k → j < k := by
    intro k h
    exact Option.some.inj (size.symm.trans h) ▸ lt
  have d {R : AlternatingPath Z Y} {m} (size : R.size = some m) (c : R.agreesOnPrefix Q m)
    {i k} (h : R.reversedAt i k) : Q.reversedAt i k := by
    have ⟨x, y, a, b, j, D, A, e⟩ := h
    have lt := D m size
    exact ⟨x, y, a, b, j, by simp [liveAt, w], (c j lt).1 ▸ A, p c lt ▸ e⟩
  have v {i k} (h : Q.reversedAt i k) :
    ∃ j,
      ∀ (R : AlternatingPath Z Y) m,
        j < m → R.size = some m → R.agreesOnPrefix Q m → R.reversedAt i k := by
    have ⟨x, y, a, b, j, _, A, e⟩ := h
    exact
      ⟨j, fun R m lt z c =>
        ⟨x, y, a, b, j, q R z lt, (c j lt).1.trans A, (p c lt).symm ▸ e⟩⟩
  have u (i a b k) (ha : Q.reversedAt i a) (hb : Q.reversedAt i b) (H : a ≤ k) (C : k ≤ b) :
    Q.reversedAt i k := by
    have ⟨r, G⟩ := v ha
    have ⟨s, F⟩ := v hb
    obtain ⟨R, m, lt, z, c, ⟨o⟩⟩ := g (max r s)
    exact
      d z c
        ((o.interval i k).mpr
          ⟨((o.interval i a).mp (G R m (lt_of_le_of_lt (le_max_left ..) lt) z c)).1.trans H,
            C.trans_lt
              (((o.interval i b).mp (F R m (lt_of_le_of_lt (le_max_right ..) lt) z c)).2)⟩)
  let E (i) :=
    (Finset.range (SimpleGraph.Walk.support (Y.walk i)).length).filter (Q.reversedAt i)
  have mem (i k) : k ∈ E i ↔ Q.reversedAt i k := by
    simp only [E, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    rintro ⟨x, _, h, _⟩
    exact (List.getElem?_eq_some_iff.mp h).1
  let lo (i) := if h : _ then (E i).min' h else 0
  let hi (i) := if h : _ then (E i).max' h + 1 else 0
  have t (i) (h : (E i).Nonempty) : lo i ≤ (E i).max' h := by
    rw [show lo i = (E i).min' h from dite_eq_left h]
    exact Finset.min'_le _ _ (Finset.max'_mem ..)
  refine ⟨lo, hi, fun i => ?_, fun i k => ?_, ?_, ?_⟩
  · by_cases h : (E i).Nonempty
    · grind
    · simp [lo, hi, h]
  · by_cases h : (E i).Nonempty
    · simp only [lo, hi, dite_eq_left h, Nat.lt_succ_iff]
      constructor
      · intro B
        exact ⟨Finset.min'_le _ _ ((mem ..).mpr B), Finset.le_max' _ _ ((mem ..).mpr B)⟩
      · exact fun ⟨a, b⟩ =>
          u i _ _ k ((mem ..).mp (Finset.min'_mem ..)) ((mem ..).mp (Finset.max'_mem ..)) a
            b
    · simp [lo, hi, ← mem, Finset.not_nonempty_iff_eq_empty.mp h]
  · rintro i k x y ⟨j, _, fw, e⟩ hy
    obtain ⟨R, m, lt, z, c, ⟨o⟩⟩ := g j
    have ⟨b, eq, h⟩ :=
      o.target_reversed ⟨j, q R z lt, (c j lt).1.trans fw, (c j lt).2.symm ▸ e⟩ hy
    exact ⟨b, eq, d z c h⟩
  · rintro i k x y ⟨j, _, fw, e⟩ hx
    obtain ⟨R, m, lt, z, c, ⟨o⟩⟩ := g j
    exact
      d z c (o.source_reversed ⟨j, q R z lt, (c j lt).1.trans fw, (c j lt).2.symm ▸ e⟩ hx)

/-- The sublists of the vertex list of any path through the given vertex. -/
def pathSublists (W : Warp G) (x : V) : Set (List V) :=
  {l |
    ∃ i,
      x ∈ SimpleGraph.Walk.support (W.walk i) ∧
        l.Sublist (SimpleGraph.Walk.support (W.walk i))}

private lemma finite_pathSublists (W : Warp G) (x : V) : (pathSublists W x).Finite := by
  by_cases h : x ∈ W.vertices
  · have ⟨i, a⟩ := h
    apply (SimpleGraph.Walk.support (W.walk i)).sublists.finite_toSet.subset
    rintro l ⟨j, hj, sub⟩
    exact
      List.mem_sublists.2
        ((Classical.byContradiction fun ne => Set.disjoint_left.mp (W.disjoint ne) hj a) ▸
          sub)
  · apply Set.finite_empty.subset
    exact fun _ ⟨i, a, _⟩ => (h ⟨i, a⟩).elim

/-- Forward or reversed sublists from the respective paths through a vertex. -/
def linkCandidates (Z Y : Warp G) (x : V) :=
  pathSublists Z x ∪ List.reverse '' pathSublists Y x

private lemma finite_linkCandidates (x : V) : (linkCandidates Z Y x).Finite :=
  (finite_pathSublists Z x).union ((finite_pathSublists Y x).image _)

private lemma support_link_mem_linkCandidates (Q : AlternatingPath Z Y) {j} (a : Q.liveAt j) :
    (SimpleGraph.Walk.support (Q.link j)) ∈ linkCandidates Z Y (Q.junction j) := by
  cases b : Q.backward j with
  | false =>
    have ⟨i, h⟩ := Q.forward_infix j a b
    exact .inl ⟨i, h.subset (Q.link j).start_mem_support, h.sublist⟩
  | true =>
    have ⟨i, h⟩ := Q.reverse_infix j a b
    exact
      .inr
        ⟨_, ⟨i, h.subset (Q.link j).reverse.end_mem_support, h.sublist⟩, by
          simp [SimpleGraph.Walk.support_reverse]⟩

/-- Vertices reached in at most the given number of steps through candidate lists. -/
def ball (Z Y : Warp G) (u : V) : ℕ → Set V
  | 0 => { u }
  | j + 1 => ball Z Y u j ∪ ⋃ x ∈ ball Z Y u j, ⋃ l ∈ linkCandidates Z Y x, {v | v ∈ l}

private lemma finite_ball (u : V) (n) : (ball Z Y u n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    exact
      ih.union
        (ih.biUnion
          (fun x _ => (finite_linkCandidates x).biUnion (fun l _ => l.finite_toSet)))

private lemma junction_mem_ball (Q : AlternatingPath Z Y) {n} (a : Q.size = some n) {j}
    (le : j ≤ n) : Q.junction j ∈ ball Z Y (Q.junction 0) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Or.inr
    exact
      Set.mem_biUnion (ih (by omega))
        (Set.mem_biUnion
          (support_link_mem_linkCandidates Q
            (fun k h => Option.some.inj (a.symm.trans h) ▸ le))
          (Q.link j).end_mem_support)

/-- Safe prefixes occur within one or two links after each earlier position. -/
@[expose] def frequentSafePrefixes (Q : AlternatingPath Z Y) (m : ℕ) :=
  ∀ j < m,
    ∃ (R : AlternatingPath Z Y) (k : ℕ),
      j < k ∧
        k ≤ j + 2 ∧
          k ≤ m ∧ R.size = some k ∧ R.agreesOnPrefix Q k ∧ Nonempty R.SafeIntervals

private lemma exists_infinite_itinerary_of_unbounded_lengths {u : V} (P : ℕ → AlternatingPath Z Y)
    (r : ℕ → ℕ) (sz : ∀ i, (P i).size = some (r i)) (L : ∀ i, i < r i)
    (y : ∀ i, (P i).junction 0 = u) (M : ∀ i, (P i).frequentSafePrefixes (r i)) :
    ∃ Q : AlternatingPath Z Y,
      Nonempty Q.SafeIntervals ∧ Q.size = none ∧ Q.junction 0 = u := by
  let U := Filter.hyperfilter ℕ
  have o (j : ℕ) : ∀ᶠ i in U, j < r i := by
    have h : ∀ᶠ i in U, j ≤ i := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop j)
    exact h.mono fun i hi => hi.trans_lt (L i)
  have c {A : Type z} (f : ℕ → A) {s : Set A} (small : s.Finite) (h : ∀ᶠ i in U, f i ∈ s) :
    ∃ a, ∀ᶠ i in U, f i = a := by
    have ⟨a, _, ha⟩ :=
      (U.eventually_exists_mem_iff (P := fun a i => f i = a) small).mp
        (h.mono (fun i hi => ⟨f i, hi, rfl⟩))
    exact ⟨a, ha⟩
  choose v hv using fun j =>
    c _ (finite_ball (Z := Z) (Y := Y) u j)
      ((o j).mono fun i hi => y i ▸ junction_mem_ball _ (sz i) hi.le)
  have back (j : ℕ) : ∃ a, ∀ᶠ i in U, (P i).backward j = a := by
    obtain ⟨a, _, ha⟩ :=
      (U.eventually_exists_mem_iff (P := fun a i => (P i).backward j = a)
            (Set.finite_univ (α := Bool))).mp
        (.of_forall fun i => ⟨(P i).backward j, trivial, rfl⟩)
    exact ⟨a, ha⟩
  choose b hb using back
  have n (i j) (lt : j < r i) (k) (h : (P i).size = some k) :=
    Option.some.inj ((sz i).symm.trans h) ▸ lt
  choose l hl using fun j =>
    c (fun i => (SimpleGraph.Walk.support ((P i).link j)))
      (finite_linkCandidates (Z := Z) (Y := Y) (v j))
      (((hv j).and (o j)).mono fun i ⟨eq, lt⟩ =>
        eq ▸ support_link_mem_linkCandidates (P i) (n i j lt))
  have z (j) :
    ∃ w : SimpleGraph.Walk G (v j) (v (j + 1)), SimpleGraph.Walk.support w = l j := by
    have ⟨i, eq, O, el⟩ := ((hv j).and ((hv (j + 1)).and (hl j))).exists
    grind (splits := 3)
  choose w hw using z
  have m (j) :=
    (o j).and
      ((hv j).and
        ((hv (j + 1)).and
          ((hb j).and
            ((hl j).mono fun i =>
              (fun i j (limit : (SimpleGraph.Walk.support ((P i).link j)) = l j) =>
                  limit.trans (hw j).symm)
                i j))))
  let Q : AlternatingPath Z Y :=
    { size := none, junction := v, backward := b, link := w
      ne_next := by
        intro j _ eq
        have ⟨i, h, e, f, _⟩ := (m j).exists
        exact (P i).ne_next j (n i j h) (e.trans (eq.trans f.symm))
      alternates := by
        intro j _ eq
        obtain ⟨i, ⟨_, _, _, a, _⟩, h, _, _, a', _⟩ := ((m j).and (m _)).exists
        exact (P i).alternates j (n i _ h) (a.trans (eq.trans a'.symm))
      forward_infix := by
        intro j _ W
        have ⟨i, h, _, _, e, f⟩ := (m j).exists
        exact f ▸ (P i).forward_infix j (n i j h) (e.trans W)
      reverse_infix := by
        intro j _ X
        have ⟨i, h, _, _, e, f⟩ := (m j).exists
        have ⟨k, N⟩ := (P i).reverse_infix j (n i j h) (e.trans X)
        exact ⟨k, by simpa only [SimpleGraph.Walk.support_reverse, f] using N⟩
      first := by
        intro _ W
        have ⟨i, h, e, _, X, _⟩ := (m 0).exists
        exact e ▸ (P i).first (n i 0 h) (X.trans W)
      last := by simp
      overlap := by
        intro j k _ _ ne eq x a d
        obtain ⟨i, ⟨t, A, B, C, D⟩, s, E, F, H, I⟩ := ((m j).and (m k)).exists
        simpa only [A, B, E, F] using
          (P i).overlap j k (n i j t) (n i k s) ne (C.trans (eq.trans H.symm)) x
            (D.symm ▸ a) (I.symm ▸ d)
      cross := by
        intro j k _ _ f g x a d
        obtain ⟨i, ⟨t, A, B, C, D⟩, s, E, F, H, I⟩ := ((m j).and (m k)).exists
        simpa only [A, B, E, F] using
          (P i).cross j k (n i j t) (n i k s) (C.trans f) (H.trans g) x (D.symm ▸ a)
            (I.symm ▸ d) }
  have ⟨i, e⟩ := (hv 0).exists
  refine
    ⟨Q, nonempty_safeIntervals_of_arbitrarily_long_prefixes Q rfl ?_, rfl,
      e.symm.trans (y i)⟩
  intro j
  have ⟨t, lt, q⟩ :=
    ((o j).and
        ((Filter.eventually_all_finset (Finset.range (j + 2))).2 (fun k _ => m k))).exists
  have ⟨R, k, jk, S, _, s, p, hR⟩ := M t j lt
  refine ⟨R, k, jk, s, fun a ha => ?_, hR⟩
  have K := q a (Finset.mem_range.mpr (ha.trans_le S))
  exact ⟨(p a ha).1.trans K.2.2.2.1, (p a ha).2.trans K.2.2.2.2⟩

private lemma bounded_length_of_no_infinite_itinerary (u : V)
    (b :
      ¬∃ Q : AlternatingPath Z Y,
          Nonempty Q.SafeIntervals ∧ Q.size = none ∧ Q.junction 0 = u) :
    ∃ k : ℕ,
      ∀ (Q : AlternatingPath Z Y) n,
        Q.size = some n → Q.junction 0 = u → Q.frequentSafePrefixes n → n ≤ k := by
  by_contra! a
  choose P len sz sx normal long using a
  exact b (exists_infinite_itinerary_of_unbounded_lengths P len sz long sx normal)

/-- Free ends of safe finite itineraries with frequent safe prefixes. -/
@[expose] def normalTerminals (Z Y : Warp G) (u : V) : Set V :=
  {v |
    v ∈ Set.range Z.finish \ Y.vertices ∧
      ∃ (Q : AlternatingPath Z Y) (n : ℕ),
        Q.size = some n ∧
          Q.junction 0 = u ∧
            Q.junction n = v ∧ Q.frequentSafePrefixes n ∧ Nonempty Q.SafeIntervals}

lemma finite_normalTerminals (u : V)
    (a :
      ¬∃ Q : AlternatingPath Z Y,
          Nonempty Q.SafeIntervals ∧ Q.size = none ∧ Q.junction 0 = u) :
    (normalTerminals Z Y u).Finite := by
  have ⟨k, bound⟩ := bounded_length_of_no_infinite_itinerary u a
  apply
    ((Finset.range (k + 1)).finite_toSet.biUnion
        (fun n _ => finite_ball (Z := Z) (Y := Y) u n)).subset
  rintro v ⟨_, Q, n, sz, root, Aa, normal, _⟩
  exact
    Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (bound Q n sz root normal)))
      (Aa ▸ root ▸ junction_mem_ball Q sz le_rfl)
open scoped Classical in
private lemma hasDistinctEnds_of_hall_normalTerminals (S : Set V)
    (a :
      ∀ F : Finset { x // x ∈ S ∧ ¬hasInfiniteItinerary Z Y x },
        F.card ≤
          (F.biUnion (fun u => (finite_normalTerminals u.1 u.property.2).toFinset)).card) :
    hasDistinctEnds Z Y S := by
  apply hasDistinctEnds_of_finset_hall S _ _ _ a
  rintro u v ⟨Aa, Q, n, sz, root, last, _, safe⟩
  exact ⟨Aa, Q, n, safe, sz, root, last⟩
end AlternatingPath

section
open Set
variable {Z Y : Warp G}

/-- The path family restricted to a given set of indices. -/
@[expose] def Warp.subfamily (Y : Warp G) (I : Set Y.Index) : Warp G
    where
  Index := I
  start i := Y.start i.1
  finish i := Y.finish i.1
  walk i := Y.walk i.1
  isPath i := Y.isPath i.1
  disjoint := fun _ _ ne => Y.disjoint (fun eq => ne (Subtype.ext eq))

namespace AlternatingPath
variable {I : Set Y.Index}

/-- Every path of the second family touched by an active link has a retained index. -/
def avoidsOmittedPaths (Q : AlternatingPath Z (Y.subfamily I)) :=
  ∀ j,
    Q.liveAt j →
      ∀ x ∈ SimpleGraph.Walk.support (Q.link j),
        ∀ i, x ∈ SimpleGraph.Walk.support (Y.walk i) → i ∈ I

/-- Regard an itinerary avoiding omitted paths as one in the full family. -/
def extendFamily (Q : AlternatingPath Z (Y.subfamily I)) (c : Q.avoidsOmittedPaths) :
    AlternatingPath Z Y :=
  {
    Q with
    reverse_infix := by
      intro j d b
      have ⟨i, h⟩ := Q.reverse_infix j d b
      exact ⟨i.1, h⟩
    first := by
      rintro a fw ⟨i, hi⟩
      exact Q.first a fw ⟨⟨i, c 0 a _ (Q.link 0).start_mem_support i hi⟩, hi⟩
    last := by
      rintro j sz fw ⟨i, hi⟩
      exact
        Q.last j sz fw
          ⟨⟨i,
              c j
                (fun k (e : Q.size = some k) =>
                  Option.some.inj (sz.symm.trans e) ▸ Nat.lt_succ_self j)
                _ (Q.link j).end_mem_support i hi⟩,
            hi⟩ }

open scoped Classical in
/-- Extend the safe intervals by empty intervals on the omitted paths. -/
def SafeIntervals.extendFamily {Q : AlternatingPath Z (Y.subfamily I)}
    (a : Q.avoidsOmittedPaths) (s : Q.SafeIntervals) : (Q.extendFamily a).SafeIntervals := by
  have c (i) (l : i ∉ I) (k) : ¬(Q.extendFamily a).reversedAt i k := by
    rintro ⟨x, y, hx, _, j, g, _, e⟩
    exact
      l
        (a j g x
          (by
            have b := e.subset (show x ∈ [x, y] by simp)
            change x ∈ SimpleGraph.Walk.support (Q.link j).reverse at b
            simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using b)
          i (List.mem_of_getElem? hx))
  refine
    ⟨fun i => if h : _ then s.lo ⟨i, h⟩ else 0, fun i => if h : _ then s.hi ⟨i, h⟩ else 0,
      ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ I
    · simpa only [dite_eq_left h] using s.ordered ⟨i, h⟩
    · simp [h]
  · intro i k
    by_cases h : i ∈ I
    · simp only [dite_eq_left h]
      exact s.interval ⟨i, h⟩ k
    · simp [h, c i h k]
  · intro i k x y f p
    have ⟨j, g, _, e⟩ := f
    exact
      s.target_reversed (i :=
        ⟨i, (a j g y (e.subset (by simp)) i (List.mem_of_getElem? p))⟩) f p
  · intro i k x y f p
    have ⟨j, g, _, e⟩ := f
    exact
      s.source_reversed (i :=
        ⟨i, (a j g x (e.subset (by simp)) i (List.mem_of_getElem? p))⟩) f p
end AlternatingPath
end

namespace AlternatingPath
open Set
variable {Z Y : Warp G}

private lemma frequentSafePrefixes.of_safe_prefix {P Q : AlternatingPath Z Y} {l m : ℕ}
    (c : Q.frequentSafePrefixes l) (e : P.size = some m) (f : Nonempty P.SafeIntervals)
    (le : m ≤ l) (b : P.agreesOnPrefix Q m) : P.frequentSafePrefixes m := by
  intro j g
  have ⟨R, k, n, d, _, i, p, o⟩ := c j (g.trans_le le)
  by_cases h : k ≤ m
  · exact
      ⟨R, k, n, d, h, i, fun a ha =>
        ⟨(p a ha).1.trans (b a (ha.trans_le h)).1.symm,
          (p a ha).2.trans (b a (ha.trans_le h)).2.symm⟩,
        o⟩
  · exact ⟨P, m, g, by omega, le_rfl, e, fun _ _ => ⟨rfl, rfl⟩, f⟩

private lemma frequentSafePrefixes.extendFamily {I : Set Y.Index}
    {Q : AlternatingPath Z (Y.subfamily I)} {m} (d : Q.frequentSafePrefixes m)
    (f : Q.size = some m) (a : Q.avoidsOmittedPaths) :
    (Q.extendFamily a).frequentSafePrefixes m := by
  intro j q
  have ⟨R, k, g, b, le, e, p, r⟩ := d j q
  exact
    ⟨_, k, g, b, le, e, p,
      ⟨r.some.extendFamily
          (by
            intro n o x l i hi
            have lt := o k e
            exact
              a n (fun t h => Option.some.inj (f.symm.trans h) ▸ lt.trans_le le) x
                ((p n lt).2 ▸ l) i hi)⟩⟩

private lemma mem_ball_of_mem_subfamily_link {I : Set Y.Index}
    (P : AlternatingPath Z (Y.subfamily I)) {m} (d : P.size = some m) {u}
    (c : P.junction 0 = u) :
    ∀ n < m, ∀ x ∈ SimpleGraph.Walk.support (P.link n), x ∈ ball Z Y u (n + 1) := by
  have b (n) (lt : n < m) :
    (SimpleGraph.Walk.support (P.link n)) ∈ linkCandidates Z Y (P.junction n) := by
    rcases
      support_link_mem_linkCandidates P
        (fun t h => Option.some.inj (d.symm.trans h) ▸ lt) with
      f | ⟨l, ⟨i, hi, sub⟩, eq⟩
    · exact .inl f
    · exact .inr ⟨l, ⟨i.1, hi, sub⟩, eq⟩
  have a (n) (le : n ≤ m) : P.junction n ∈ ball Z Y u n := by
    induction n with
    | zero => exact c
    | succ n ih =>
      exact
        .inr
          (Set.mem_biUnion (ih (by omega))
            (Set.mem_biUnion (b n le) (P.link n).end_mem_support))
  exact fun n lt _ hx => .inr (Set.mem_biUnion (a n lt.le) (Set.mem_biUnion (b n lt) hx))

private lemma exists_finset_covering_balls (D : Finset V) (K : ℕ) :
    ∃ I : Finset Y.Index,
      ∀ u ∈ D,
        ∀ n ≤ K, ∀ x ∈ ball Z Y u n, ∀ i, x ∈ SimpleGraph.Walk.support (Y.walk i) → i ∈ I := by
  let R := ⋃ u ∈ (D : Set V), ⋃ n ∈ (Finset.range (K + 1) : Set ℕ), ball Z Y u n
  have b : R.Finite :=
    D.finite_toSet.biUnion fun u _ =>
      (Finset.range _).finite_toSet.biUnion fun n _ => finite_ball u n
  have c (x) : ({i | x ∈ SimpleGraph.Walk.support (Y.walk i)}).Finite :=
    Set.Subsingleton.finite
      (fun i hi j hj =>
        Classical.byContradiction fun ne => Set.disjoint_left.mp (Y.disjoint ne) hi hj)
  have finite := b.biUnion (fun x _ => c x)
  refine ⟨finite.toFinset, ?_⟩
  intro u e n f x d i hi
  exact
    finite.mem_toFinset.2
      (Set.mem_biUnion
        (Set.mem_biUnion e (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le f)) d))
        hi)
private lemma exists_normalTerminals_of_finite_subfamilies (D : Finset V)
    (z : ∀ u ∈ D, ¬hasInfiniteItinerary Z Y u)
    (d :
      ∀ I : Finset Y.Index,
        ∃ T : Finset V,
          D.card ≤ T.card ∧ ∀ v ∈ T, ∃ u ∈ D, v ∈ normalTerminals Z (Y.subfamily I) u) :
    ∃ T : Finset V, D.card ≤ T.card ∧ ∀ v ∈ T, ∃ u ∈ D, v ∈ normalTerminals Z Y u := by
  choose b bounded using fun u : D =>
    bounded_length_of_no_infinite_itinerary u.1 (z u.1 u.2)
  let K := D.attach.sup b
  have J (u : D) := Finset.le_sup (f := b) (D.mem_attach u)
  have ⟨I, e⟩ := exists_finset_covering_balls (Y := Y) (Z := Z) D (K + 3)
  have ⟨T, C, L⟩ := d I
  refine ⟨T, C, ?_⟩
  intro v U
  have ⟨u, M, E, Q, m, N, a, j, h, F⟩ := L v U
  have o (R : AlternatingPath Z (Y.subfamily I)) {l} (s : R.size = some l)
    (r : R.junction 0 = u) (le : l ≤ K + 2) : R.avoidsOmittedPaths := by
    intro n W x S i hi
    have lt := W l s
    exact e u M _ (by omega) x (mem_ball_of_mem_subfamily_link R s r n lt x S) i hi
  have P : m ≤ K := by
    by_contra! lt
    have ⟨R, k, X, H, le, O, p, hR⟩ := h K lt
    have B {x y} (w : SimpleGraph.Walk G x y) :
      (SimpleGraph.Walk.support w).head? = some x := by cases w <;> rfl
    have t : R.junction 0 = u := by
      simpa only [B, Option.some.injEq, a] using congrArg List.head? (p 0 (by omega)).2
    have c := o R O t H
    exact
      X.not_ge
        ((bounded ⟨u, M⟩ (R.extendFamily c) k O t
              ((h.of_safe_prefix O hR le p).extendFamily O c)).trans
          (J _))
  have c := o Q N a (by omega)
  exact
    ⟨u, M,
      ⟨E.1,
        (by
          rintro ⟨i, hi⟩
          exact
            E.2
              ⟨⟨i,
                  e u M m (by omega) _
                    (by
                      cases m with
                      | zero => exact j ▸ a
                      | succ n =>
                        exact
                          j ▸
                            mem_ball_of_mem_subfamily_link Q N a n (Nat.lt_succ_self n) _
                              (Q.link n).end_mem_support)
                    i hi⟩,
                hi⟩)⟩,
      _, m, N, a, j, h.extendFamily N c, ⟨F.some.extendFamily c⟩⟩

open scoped Classical in
lemma hasDistinctEnds_of_finite_subfamilies (S : Set V)
    (a :
      ∀ (D : Finset V),
        ↑D ⊆ S →
          (∀ u ∈ D, ¬hasInfiniteItinerary Z Y u) →
            ∀ I : Finset Y.Index,
              ∃ T : Finset V,
                D.card ≤ T.card ∧
                  ∀ v ∈ T, ∃ u ∈ D, v ∈ normalTerminals Z (Y.subfamily I) u) :
    hasDistinctEnds Z Y S := by
  apply hasDistinctEnds_of_hall_normalTerminals
  intro F
  let D := F.map (Function.Embedding.subtype _)
  have c {u} : u ∈ D ↔ ∃ x ∈ F, val x = u := Finset.mem_map
  have g (u) (f : u ∈ D) : ¬hasInfiniteItinerary Z Y u := by
    obtain ⟨x, _, rfl⟩ := c.1 f
    exact x.property.2
  have ⟨T, card, d⟩ :=
    exists_normalTerminals_of_finite_subfamilies D g (a D (by grind (splits := 4)) g)
  have le : F.card ≤ T.card := by simpa [D] using card
  apply le.trans (Finset.card_le_card ?_)
  intro v i
  have ⟨u, f, e⟩ := d v i
  obtain ⟨x, h, rfl⟩ := c.1 f
  exact
    Finset.mem_biUnion.2 ⟨x, h, (finite_normalTerminals _ x.property.2).mem_toFinset.2 e⟩
end AlternatingPath

namespace Warp
open Set
variable (W : Warp G) (M : VertexRelation V)

/-- The given path position starts an edge satisfying the chosen relation. -/
@[expose] def selectedAt (i : W.Index) (k : ℕ) :=
  k < (W.walk i).length ∧ M ((W.walk i).getVert k) ((W.walk i).getVert (k + 1))

/-- A maximal nonempty interval of consecutive selected edges on one path. -/
structure Segment where
  /-- The index of the path containing the segment. -/
  index : W.Index
  /-- The index of the first selected edge in the segment. -/
  lo : ℕ
  /-- The exclusive upper bound of the selected edge indices. -/
  hi : ℕ
  lo_lt_hi : lo < hi
  interior : ∀ k, lo ≤ k → k < hi → W.selectedAt M index k
  before : lo = 0 ∨ ¬W.selectedAt M index (lo - 1)
  after : ¬W.selectedAt M index hi
variable {W M}

open scoped Classical in
private lemma Segment.exists_of_selectedAt {i k} (l : W.selectedAt M i k) :
    ∃ r : W.Segment M, r.index = i ∧ r.lo ≤ k ∧ k < r.hi := by
  have n : ∃ a, (a ≤ k ∧ ∀ t, a ≤ t → t ≤ k → W.selectedAt M i t) :=
    ⟨k, le_rfl, fun t h g => h.antisymm g ▸ l⟩
  let a := Nat.find n
  have f := Nat.find_spec n
  have c : ∃ b, k ≤ b ∧ ¬W.selectedAt M i b := ⟨_, l.1.le, fun e => lt_irrefl _ e.1⟩
  have d := Nat.find_spec c
  have o := lt_of_le_of_ne d.1 (fun e => d.2 ((congrArg (W.selectedAt M i) e).mp l))
  refine ⟨⟨i, a, Nat.find c, lt_of_le_of_lt f.1 o, ?_, ?_, d.2⟩, rfl, f.1, o⟩
  · intro t p q
    by_cases m : t ≤ k
    · exact f.2 t p m
    · exact Classical.byContradiction (fun no => Nat.find_min c q ⟨by omega, no⟩)
  · by_cases zero : a = 0
    · exact .inl zero
    · right
      intro h
      apply Nat.find_min n (show a - 1 < a by omega)
      grind (splits := 3)

/-- The walk obtained by restricting the path to the selected interval. -/
def Segment.walk (r : W.Segment M) :=
  ((W.walk r.index).drop r.lo).take (r.hi - r.lo)

private lemma Segment.hi_le_length (r : W.Segment M) : r.hi ≤ (W.walk r.index).length := by
  have lt := r.lo_lt_hi
  have h := (r.interior (r.hi - 1) (by omega) (by omega)).1
  omega

private lemma Segment.length_walk (r : W.Segment M) : r.walk.length = r.hi - r.lo := by
  simp only [walk, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
  exact Nat.min_eq_left (Nat.sub_le_sub_right r.hi_le_length _)

private lemma Segment.getVert_walk (r : W.Segment M) {n} (a : n ≤ r.hi - r.lo) :
    r.walk.getVert n = (W.walk r.index).getVert (r.lo + n) := by
  simp only [walk, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
    Nat.min_eq_right a]

lemma Segment.exists_vertexAt_of_mem_support (r : W.Segment M) {x}
    (c : x ∈ SimpleGraph.Walk.support r.walk) :
    ∃ k, r.lo ≤ k ∧ k ≤ r.hi ∧ W.vertexAt r.index k x := by
  have ⟨n, b, h⟩ := List.mem_iff_getElem.mp c
  have bound : n ≤ r.hi - r.lo := by
    rw [SimpleGraph.Walk.length_support, r.length_walk] at b
    omega
  have lt := r.lo_lt_hi
  have a := (r.walk.support_getElem_eq_getVert b).symm.trans h
  refine ⟨r.lo + n, by omega, by omega, ?_⟩
  exact
    ((W.walk r.index).getVert_eq_support_getElem?
          (by
            have := r.hi_le_length
            omega)).symm.trans
      (congrArg some ((r.getVert_walk bound).symm.trans a))

/-- The path family of maximal nonempty runs of selected edges. -/
def segments (W : Warp G) (M : VertexRelation V) : Warp G
    where
  Index := W.Segment M
  start r := (W.walk r.index).getVert r.lo
  finish r := ((W.walk r.index).drop r.lo).getVert (r.hi - r.lo)
  walk r := r.walk
  isPath r := ((W.isPath r.index).drop _).take _
  disjoint := by
    intro r s ne
    apply Set.disjoint_left.mpr
    intro x f e
    have ⟨k, l, h, d⟩ := r.exists_vertexAt_of_mem_support f
    have ⟨m, a, b, c⟩ := s.exists_vertexAt_of_mem_support e
    obtain ⟨eq, rfl⟩ := W.vertexAt_unique d c
    exact
      ne
        ((by
          have a (r s : W.Segment M) (eq : r.index = s.index) (h : r.lo < s.lo)
            (c : s.lo ≤ r.hi) : False := by
            have b := s.before.resolve_left (by omega)
            exact b (eq ▸ r.interior _ (by omega) (by omega))
          have lo :=
            le_antisymm (le_of_not_gt (fun h => a s r eq.symm h (by omega)))
              (le_of_not_gt (fun h => a r s eq h (by omega)))
          have hi :=
            le_antisymm
              (le_of_not_gt (fun h => s.after (eq ▸ r.interior s.hi (by omega) h)))
              (le_of_not_gt (fun h => r.after (eq.symm ▸ s.interior r.hi (by omega) h)))
          cases r
          cases s
          simp_all))

lemma edge_iff_getVert {x y} :
    W.edge x y ↔
      ∃ i k,
        k < (W.walk i).length ∧ (W.walk i).getVert k = x ∧ (W.walk i).getVert (k + 1) = y := by
  constructor
  · intro e
    have ⟨i, k, a, b⟩ := W.exists_vertexAt_succ_of_edge e
    have c := (List.getElem?_eq_some_iff.mp b).1
    rw [SimpleGraph.Walk.length_support] at c
    exact
      ⟨i, k, by omega,
        Option.some.inj (((W.walk i).getVert_eq_support_getElem? (by omega)).trans a),
        Option.some.inj (((W.walk i).getVert_eq_support_getElem? (by omega)).trans b)⟩
  · rintro ⟨i, k, lt, rfl, rfl⟩
    refine
      ⟨i,
        List.infix_iff_getElem?.mpr
          ⟨k, by
            simp
            omega, ?_⟩⟩
    rintro (_ | _ | n) hn
    · simpa using ((W.walk i).getVert_eq_support_getElem? lt.le).symm
    · simpa [Nat.add_comm] using ((W.walk i).getVert_eq_support_getElem? lt).symm
    · simp at hn

private lemma segments_edge_iff {x y} : (W.segments M).edge x y ↔ W.edge x y ∧ M x y := by
  constructor
  · rintro e
    have ⟨r, n, lt, a, b⟩ := edge_iff_getVert.1 e
    change n < r.walk.length at lt
    rw [r.length_walk] at lt
    change r.walk.getVert n = x at a
    change r.walk.getVert (n + 1) = y at b
    rw [r.getVert_walk (by omega)] at a
    rw [r.getVert_walk (by omega)] at b
    have ⟨c, m⟩ := r.interior (r.lo + n) (by omega) (by omega)
    exact ⟨edge_iff_getVert.2 ⟨_, _, c, a, b⟩, a ▸ b ▸ m⟩
  · rintro ⟨e, m⟩
    obtain ⟨i, k, h, rfl, rfl⟩ := edge_iff_getVert.1 e
    have ⟨r, eq, lo, hi⟩ := Segment.exists_of_selectedAt ⟨h, m⟩
    apply edge_iff_getVert.2
    refine ⟨r, k - r.lo, ?_, ?_, ?_⟩
    · change k - r.lo < r.walk.length
      rw [r.length_walk]
      omega
    · change r.walk.getVert _ = _
      rw [r.getVert_walk (by omega), Nat.add_sub_of_le lo, eq]
    · change r.walk.getVert _ = _
      rw [r.getVert_walk (by omega), ← Nat.add_assoc, Nat.add_sub_of_le lo, eq]

/-- The family obtained by reversing each path. -/
def flip (W : Warp G) : Warp G where
  Index := W.Index
  start := W.finish
  finish := W.start
  walk i := (W.walk i).reverse
  isPath i := (W.isPath i).reverse
  disjoint := by
    simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using W.disjoint

private lemma flip_edge_iff {x y} : W.flip.edge x y ↔ W.edge y x := by
  constructor
  · rintro ⟨i, a, b, h⟩
    refine ⟨i, b.reverse, a.reverse, ?_⟩
    simpa [flip, List.append_assoc] using congrArg List.reverse h
  · rintro ⟨i, a, b, h⟩
    refine ⟨i, b.reverse, a.reverse, ?_⟩
    simpa [flip, List.append_assoc] using congrArg List.reverse h

private lemma flip_vertices : W.flip.vertices = W.vertices := by
  ext x
  simp [vertices, flip]

lemma mem_range_start_iff {x} : x ∈ Set.range W.start ↔ x ∈ W.vertices ∧ ¬∃ y, W.edge y x := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, (W.walk j).start_mem_support⟩, ?_⟩
    rintro ⟨y, e⟩
    have ⟨i, k, _, o⟩ := W.exists_vertexAt_succ_of_edge e
    have z : W.vertexAt j 0 (W.start j) := by simp [vertexAt]
    exact Nat.succ_ne_zero _ (W.vertexAt_unique o z).2
  · rintro ⟨⟨i, h⟩, no⟩
    obtain ⟨n, b, rfl⟩ := List.mem_iff_getElem.mp h
    cases n with
    | zero => exact ⟨i, by simp⟩
    | succ n =>
      exfalso
      have a := b
      rw [SimpleGraph.Walk.length_support] at a
      apply no
      exact
        ⟨_,
          edge_iff_getVert.mpr
            ⟨i, n, by omega, rfl, ((W.walk i).support_getElem_eq_getVert b).symm⟩⟩

lemma mem_range_finish_iff {x} :
    x ∈ Set.range W.finish ↔ x ∈ W.vertices ∧ ¬∃ y, W.edge x y := by
  have h := mem_range_start_iff (W := W.flip) (x := x)
  change (x ∈ Set.range W.finish ↔ x ∈ W.flip.vertices ∧ ¬∃ y, W.flip.edge y x) at h
  simpa only [flip_vertices, flip_edge_iff] using h

private lemma segments_endpoints_iff (x : V) :
    (x ∈ Set.range (W.segments M).start ↔
        (∃ y, W.edge x y ∧ M x y) ∧ ¬∃ y, W.edge y x ∧ M y x) ∧
      (x ∈ Set.range (W.segments M).finish ↔
        (∃ y, W.edge y x ∧ M y x) ∧ ¬∃ y, W.edge x y ∧ M x y) := by
  simp only [← segments_edge_iff]
  constructor
  · constructor
    · intro h
      obtain ⟨r, rfl⟩ := h
      exact
        ⟨(by
            have lt : 0 < r.walk.length := by
              rw [r.length_walk]
              exact Nat.sub_pos_of_lt r.lo_lt_hi
            exact ⟨_, edge_iff_getVert.2 ⟨r, 0, lt, Walk.getVert_zero _, rfl⟩⟩),
          (mem_range_start_iff.1 ⟨r, rfl⟩).2⟩
    · rintro ⟨⟨y, e⟩, none⟩
      have ⟨i, h⟩ := e
      exact mem_range_start_iff.2 ⟨⟨i, h.subset (by simp)⟩, none⟩
  · constructor
    · rintro ⟨r, rfl⟩
      exact
        ⟨(by
            have lt : 0 < r.walk.length := by
              rw [r.length_walk]
              exact Nat.sub_pos_of_lt r.lo_lt_hi
            refine
              ⟨_,
                edge_iff_getVert.2
                  ⟨r, r.walk.length - 1, by
                    change _ < r.walk.length
                    omega, rfl, ?_⟩⟩
            change r.walk.getVert _ = _
            rw [Nat.sub_add_cancel lt]
            exact SimpleGraph.Walk.getVert_length ..), (mem_range_finish_iff.1 ⟨r, rfl⟩).2⟩
    · rintro ⟨⟨y, e⟩, none⟩
      have ⟨i, h⟩ := e
      exact mem_range_finish_iff.2 ⟨⟨i, h.subset (by simp)⟩, none⟩
end Warp

namespace Warp
open Set
variable {Z Y : Warp G} {F : Set V}

/-- The nontrivial prefixes ending at the currently held vertices. -/
def RoutingState.prefixes (q : RoutingState Z Y F) : Warp G
    where
  Index := { i : Y.Index // 0 < q.positionIndex i }
  start i := Y.start i
  finish i := (Y.walk i).getVert (q.positionIndex i)
  walk i := (Y.walk i).take _
  isPath i := (Y.isPath i).take _
  disjoint := by
    intro i j ne
    apply (Y.disjoint (fun eq => ne (Subtype.ext eq))).mono
    all_goals
      intro x hx
      rw [SimpleGraph.Walk.support_take] at hx
      exact List.mem_of_mem_take hx

private lemma RoutingState.getVert_positionIndex (q : RoutingState Z Y F) (i : Y.Index) :
    (Y.walk i).getVert (q.positionIndex i) = q.held i := by
  have a := (List.getElem?_eq_some_iff.mp (q.position i)).1
  rw [SimpleGraph.Walk.length_support] at a
  exact
    Option.some.inj
      (((Y.walk i).getVert_eq_support_getElem? (by omega)).trans (q.position i))

private lemma RoutingState.index_eq_and_positionIndex_eq_zero (q : RoutingState Z Y F) {i j}
    (h : Y.start i = q.held j) : i = j ∧ q.positionIndex j = 0 := by
  have a : Y.vertexAt i 0 (Y.start i) := by simp [vertexAt]
  have eq := Y.vertexAt_unique (h ▸ a) (q.position j)
  exact ⟨eq.1, eq.2.symm⟩

private lemma RoutingState.held_eq_start_of_positionIndex_eq_zero (q : RoutingState Z Y F) {i}
    (h : q.positionIndex i = 0) : q.held i = Y.start i := by
  simpa [h] using (q.getVert_positionIndex i).symm

private lemma RoutingState.prefixes_vertices_subset (q : RoutingState Z Y F) :
    q.prefixes.vertices ⊆ Y.vertices := by
  rintro x ⟨i, h⟩
  refine ⟨i.1, ?_⟩
  change x ∈ SimpleGraph.Walk.support ((Y.walk i.1).take _) at h
  rw [SimpleGraph.Walk.support_take] at h
  exact List.mem_of_mem_take h

/-- Maximal segments of the first family whose edge tails have already been used. -/
def RoutingState.usedSegments (q : RoutingState Z Y F) :=
  Z.segments (fun x _ => x ∈ q.used)

private lemma RoutingState.usedSegments_endpoints (q : RoutingState Z Y F) {T : Set V}
    (k : F ⊆ Set.range Z.start) (p : Disjoint F Y.vertices)
    (s : Set.range Y.start ⊆ Set.range Z.start) (c : T ⊆ Set.range Z.finish \ Y.vertices)
    (r : q.current ∈ T) (l : ∀ t ∈ T, t = q.current ∨ t ∈ q.used)
    (m : ∀ d ∈ q.used, d ∈ T ∨ ∃ w, Z.edge d w) :
    Set.range q.usedSegments.start = (F \ T) ∪ Set.range q.prefixes.start ∧
      Set.range q.usedSegments.finish = (T \ F) ∪ Set.range q.prefixes.finish := by
  have ⟨lo, hi⟩ := q.boundary_of_used_edges k s (fun _ h => (c h).1) r l m
  have b (i) : Y.start i ∈ Y.vertices := ⟨i, (Y.walk i).start_mem_support⟩
  have n (i) : q.held i ∈ Y.vertices := ⟨i, List.mem_of_getElem? (q.position i)⟩
  have a :
    (F ∪ Set.range Y.start) \ (T ∪ Set.range q.held) =
      (F \ T) ∪ Set.range q.prefixes.start := by
    ext x
    constructor
    · rintro ⟨h, no⟩
      rcases h with f | ⟨i, rfl⟩
      · grind
      · have z :=
          Nat.pos_of_ne_zero
            (fun h => no (.inr ⟨i, q.held_eq_start_of_positionIndex_eq_zero h⟩))
        exact .inr ⟨⟨i, z⟩, rfl⟩
    · rintro (⟨f, nt⟩ | ⟨i, rfl⟩)
      · grind
      · refine ⟨.inr ⟨i.1, rfl⟩, ?_⟩
        rintro (t | ⟨j, eq⟩)
        · exact (c t).2 (b i.1)
        · have ⟨o, zero⟩ := q.index_eq_and_positionIndex_eq_zero eq.symm
          exact (Nat.ne_of_gt i.2) (o ▸ zero)
  have g :
    (T ∪ Set.range q.held) \ (F ∪ Set.range Y.start) =
      (T \ F) ∪ Set.range q.prefixes.finish := by
    ext x
    constructor
    · rintro ⟨h, no⟩
      rcases h with t | ⟨i, rfl⟩
      · grind
      · have z :=
          Nat.pos_of_ne_zero
            (fun h => no (.inr ⟨i, (q.held_eq_start_of_positionIndex_eq_zero h).symm⟩))
        exact .inr ⟨⟨i, z⟩, q.getVert_positionIndex i⟩
    · rintro (⟨t, nf⟩ | ⟨i, rfl⟩)
      · grind
      · have eq : q.prefixes.finish i = q.held i.1 := q.getVert_positionIndex _
        rw [eq]
        refine ⟨.inr ⟨_, rfl⟩, ?_⟩
        rintro (f | ⟨j, o⟩)
        · exact Set.disjoint_left.mp p f (n i.1)
        · exact Nat.ne_of_gt i.2 (q.index_eq_and_positionIndex_eq_zero o).2
  have u (x : V) : (∃ y, Z.edge x y ∧ x ∈ q.used) ↔ x ∈ q.used ∧ ∃ y, Z.edge x y :=
    ⟨fun ⟨y, e, h⟩ => ⟨h, y, e⟩, fun ⟨h, y, e⟩ => ⟨y, e, h⟩⟩
  have v (x : V) : (∃ y, Z.edge y x ∧ y ∈ q.used) ↔ ∃ y ∈ q.used, Z.edge y x :=
    ⟨fun ⟨y, e, h⟩ => ⟨y, h, e⟩, fun ⟨y, h, e⟩ => ⟨y, e, h⟩⟩
  constructor
  · rw [← a, ← lo]
    ext x
    exact
      (Z.segments_endpoints_iff (M := fun d _ => d ∈ q.used) x).1.trans
        ((u x).and (not_congr (v x)))
  · rw [← g, ← hi]
    ext x
    exact
      (Z.segments_endpoints_iff (M := fun d _ => d ∈ q.used) x).2.trans
        ((v x).and (not_congr (u x)))

private lemma RoutingState.mem_prefixes_vertices_of_vertexAt (q : RoutingState Z Y F) {i k x}
    (o : Y.vertexAt i k x) (b : 0 < q.positionIndex i) (le : k ≤ q.positionIndex i) :
    x ∈ q.prefixes.vertices := by
  refine ⟨⟨i, b⟩, ?_⟩
  change x ∈ SimpleGraph.Walk.support ((Y.walk i).take (q.positionIndex i))
  rw [SimpleGraph.Walk.support_take]
  have ⟨a, eq⟩ := List.getElem?_eq_some_iff.mp o
  have c := a
  rw [SimpleGraph.Walk.length_support] at c
  exact
    List.mem_iff_getElem.mpr
      ⟨k, by
        simp
        omega, by simpa using eq⟩

/-- Two reversed path families with prescribed endpoint sets and finitely many red paths. -/
structure ReverseCut (Z Y : Warp G) (F T : Set V) where
  /-- The family of paths following the first family in reverse. -/
  blue : Warp G
  /-- The finite family of reversed segments of the second family. -/
  red : Warp G
  finite : Finite red.Index
  starts : Set.range blue.start = T \ F ∪ Set.range red.start
  terminals : Set.range blue.finish = F \ T ∪ Set.range red.finish
  subset : red.vertices ⊆ Y.vertices
  /-- An injection assigning each red path its original path in the second family. -/
  parent : red.Index ↪ Y.Index
  reverse_infix :
    ∀ i,
      List.IsInfix (SimpleGraph.Walk.support (red.walk i).reverse)
        (SimpleGraph.Walk.support (Y.walk (parent i)))
  blue_edge : ∀ {x y}, blue.edge x y → Z.edge y x
  red_edge : ∀ {x y}, red.edge x y → Y.edge y x
  covered :
    ∀ {x y},
      blue.edge x y →
        (x ∈ Y.vertices → x ∈ red.vertices) ∧ (y ∈ Y.vertices → y ∈ red.vertices)

private lemma exists_reverseCut_of_finite [Finite Y.Index] (F : Finset V)
    (a : ↑F ⊆ Set.range Z.start) (h : Disjoint (F : Set V) Y.vertices)
    (d : Set.range Y.start ⊆ Set.range Z.start) (c : Z.terminalCompatible Y)
    (nonempty : F.Nonempty) :
    ∃ T : Finset V,
      T.card = F.card ∧
        (↑T ⊆ Set.range Z.finish \ Y.vertices) ∧
          Nonempty (ReverseCut Z Y (F : Set V) (T : Set V)) := by
  have ⟨q, T, f, e, i, g, b, j⟩ := RoutingState.exists_routing_of_finset F a h d c nonempty
  exact
    ⟨T, f, e,
      (by
        have ⟨m, l⟩ := q.usedSegments_endpoints a h d e i g b
        refine
          ⟨⟨q.usedSegments.flip, q.prefixes.flip, ?_, l, m, ?_, ⟨_, Subtype.val_injective⟩,
              ?_, ?_, ?_, ?_⟩⟩
        · change Finite { i : Y.Index // 0 < q.positionIndex i }
          infer_instance
        · rw [flip_vertices]
          exact q.prefixes_vertices_subset
        · intro i
          change
            List.IsInfix (SimpleGraph.Walk.support ((Y.walk i.1).take _).reverse.reverse) _
          rw [Walk.reverse_reverse, SimpleGraph.Walk.support_take]
          exact (List.take_prefix ..).isInfix
        · intro x y e
          exact (segments_edge_iff.mp (flip_edge_iff.mp e)).1
        · intro x y e
          have ⟨i, f⟩ := flip_edge_iff.mp e
          refine ⟨i.1, f.trans ?_⟩
          change List.IsInfix (SimpleGraph.Walk.support ((Y.walk i.1).take _)) _
          rw [SimpleGraph.Walk.support_take]
          exact (List.take_prefix ..).isInfix
        · intro x y e
          rw [flip_vertices]
          have ⟨edge, used⟩ := segments_edge_iff.mp (flip_edge_iff.mp e)
          have a {i k} (o : Y.vertexAt i k x) : 0 < k := by
            apply Nat.pos_of_ne_zero
            rintro rfl
            have eq : Y.start i = x := by simpa [vertexAt] using o
            exact (mem_range_start_iff.mp (d ⟨i, eq⟩)).2 ⟨y, edge⟩
          constructor
          · rintro ⟨i, h⟩
            have ⟨k, u, eq⟩ := List.mem_iff_getElem.mp h
            have o := (List.getElem?_eq_getElem u).trans (congrArg some eq)
            have le := j.target_le y used x edge i k o
            exact q.mem_prefixes_vertices_of_vertexAt o ((a o).trans_le le) le
          · rintro ⟨i, h⟩
            have ⟨k, u, eq⟩ := List.mem_iff_getElem.mp h
            have o := (List.getElem?_eq_getElem u).trans (congrArg some eq)
            have lt := j.source_lt y used x edge i k o
            exact
              q.mem_prefixes_vertices_of_vertexAt o (Nat.zero_le k |>.trans_lt lt) lt.le)⟩

namespace ReverseCut
variable {T : Set V} (C : ReverseCut Z Y F T)

private lemma starts_subset_and_terminalCompatible (b : Disjoint F Y.vertices) :
    Set.range C.red.start ⊆ Set.range C.blue.start ∧ C.blue.terminalCompatible C.red := by
  constructor
  · rw [C.starts]
    exact Set.subset_union_right
  · intro x h m
    rw [C.terminals] at h
    exact h.resolve_left (fun a => Set.disjoint_left.mp b a.1 (C.subset m))

private lemma mem_blue_starts_and_notMem_red {v} (b : v ∈ T \ F) (a : v ∉ Y.vertices) :
    v ∈ Set.range C.blue.start ∧ v ∉ C.red.vertices := by
  exact ⟨C.starts ▸ Or.inl b, fun h => a (C.subset h)⟩

private lemma exists_reverseCut_back (k : Disjoint F Y.vertices) {v} (m : v ∈ T \ F)
    (i : v ∉ Y.vertices) : ∃ u ∈ F \ T, Nonempty (ReverseCut C.blue C.red { v } { u }) := by
  let := C.finite
  have ⟨g, a⟩ := C.starts_subset_and_terminalCompatible k
  have ⟨b, c⟩ := C.mem_blue_starts_and_notMem_red m i
  have ⟨U, e, h, l⟩ :=
    exists_reverseCut_of_finite (Z := C.blue) (Y := C.red) { v } (by simpa using b)
      (by simpa using c) g a (by simp)
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (e.trans (Finset.card_singleton v))
  have d := h (Finset.mem_singleton_self u)
  exact
    ⟨u,
      ((C.terminals ▸ d.1).resolve_right
        (fun ⟨j, eq⟩ => d.2 ⟨j, eq ▸ (C.red.walk j).end_mem_support⟩)),
      by simpa only [Finset.coe_singleton] using l⟩
end ReverseCut

/-- Two restricted path families and a finite routing history between given vertices. -/
structure RoutingTrace (Z Y : Warp G) (u v : V) where
  /-- The forward paths whose edges belong to the first family. -/
  blue : Warp G
  /-- The segments taken from distinct paths of the second family. -/
  red : Warp G
  /-- The embedding of the red path indices into the second family. -/
  parent : red.Index ↪ Y.Index
  infix_parent :
    ∀ i,
      List.IsInfix (SimpleGraph.Walk.support (red.walk i))
        (SimpleGraph.Walk.support (Y.walk (parent i)))
  blue_edge : ∀ {x y}, blue.edge x y → Z.edge x y
  covered :
    ∀ {x y},
      blue.edge x y →
        (x ∈ Y.vertices → x ∈ red.vertices) ∧ (y ∈ Y.vertices → y ∈ red.vertices)
  source : u ∈ Set.range blue.start
  outside : u ∉ red.vertices
  included : Set.range red.start ⊆ Set.range blue.start
  /-- The sequence of routing states starting at the given source. -/
  history : ℕ → SingleSourceState blue red u
  /-- The number of routing steps used to reach the specified endpoint. -/
  length : ℕ
  initial : history 0 = SingleSourceState.initial source outside included
  final_vertex : (history length).current = v
  steps : ∀ j < length, (history j).Step (history (j + 1))

private lemma ReverseCut.exists_routingTrace {T : Set V} (C : ReverseCut Z Y F T)
    (s : Disjoint F Y.vertices) {v} (w : v ∈ T \ F) (t : v ∉ Y.vertices) :
    ∃ u ∈ F, Nonempty (RoutingTrace Z Y u v) := by
  obtain ⟨u, g, ⟨D⟩⟩ := C.exists_reverseCut_back s w t
  have ⟨c, d⟩ :=
    D.starts_subset_and_terminalCompatible
      (Set.disjoint_singleton_left.mpr (fun h => t (C.subset h)))
  have ⟨f, a⟩ :=
    D.mem_blue_starts_and_notMem_red (v := u) ⟨rfl, fun eq => g.2 (eq ▸ w.1)⟩
      (fun h => Set.disjoint_left.mp s g.1 (C.subset h))
  let := D.finite
  have ⟨q, o, _, r, n, B, A, p⟩ :=
    (SingleSourceState.initial f a c).exists_run_to_free_terminal
      (Set.singleton_subset_iff.mpr f) c d
  refine
    ⟨u, g.1,
      ⟨⟨D.blue, D.red, D.parent.trans C.parent, ?_, fun e => C.blue_edge (D.blue_edge e),
          ?_, f, a, c, r, n, B,
          A ▸
            (((D.terminals ▸ o.1).resolve_right
                (fun ⟨j, eq⟩ => o.2 ⟨j, eq ▸ (D.red.walk j).end_mem_support⟩)).1),
          p⟩⟩⟩
  · intro i
    have h := (D.reverse_infix i).reverse
    simp only [SimpleGraph.Walk.support_reverse, List.reverse_reverse] at h
    change
      List.IsInfix (SimpleGraph.Walk.support (D.red.walk i))
        (SimpleGraph.Walk.support (Y.walk (C.parent (D.parent i))))
    exact
      h.trans
        (by
          simpa only [SimpleGraph.Walk.support_reverse] using C.reverse_infix (D.parent i))
  · intro x y e
    have ⟨H, I⟩ := C.covered (D.blue_edge e)
    have ⟨G, E⟩ := D.covered e
    exact ⟨fun h => G (I h), fun h => E (H h)⟩

lemma exists_finset_with_routingTraces [Finite Y.Index] (F : Finset V)
    (a : ↑F ⊆ Set.range Z.start) (e : Disjoint (F : Set V) Y.vertices)
    (f : Set.range Y.start ⊆ Set.range Z.start) (b : Z.terminalCompatible Y) :
    ∃ T : Finset V,
      T.card = F.card ∧
        (↑T ⊆ Set.range Z.finish \ Y.vertices) ∧
          ∀ v ∈ T, v ∈ F ∨ ∃ u ∈ F, Nonempty (RoutingTrace Z Y u v) := by
  by_cases h : F.Nonempty
  · have ⟨T, card, d, ⟨C⟩⟩ := exists_reverseCut_of_finite F a e f b h
    refine ⟨T, card, d, fun v hv => ?_⟩
    by_cases c : v ∈ F
    · exact .inl c
    · exact .inr (C.exists_routingTrace e ⟨hv, c⟩ (d hv).2)
  · grind
end Warp
end Web.CardinalInduction
end PaperLib.Menger
end

end
