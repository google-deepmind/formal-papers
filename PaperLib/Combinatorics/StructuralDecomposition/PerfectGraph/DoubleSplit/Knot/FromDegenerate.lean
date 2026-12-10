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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A degenerate appearance of `K₄` is a knot

In a degenerate appearance of `K₄`, four of the six tracks have length zero. The other two tracks
give two paths, and the four single-edge tracks pair up into two antipaths of length one. This file
shows that these four lists form a knot with odd paths. It is the first step toward finding a
striation.

## Main results

* `exists_knot_of_degenerate_appearance`: the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Generic list plumbing

The two paths of the knot are the edge-lists of the two tracks, which we build as
`(List.range N).map f`.  These five lemmas are all we ever need about that shape. -/

section RangeMap

variable {A : Type*}

/-- Length of mapping a function over `List.range N`. -/
private theorem length_rangeMap (N : ℕ) (f : ℕ → A) : ((List.range N).map f).length = N := by simp

/-- Indexing into mapping a function over `List.range N`. -/
private theorem getElem_rangeMap {N : ℕ} (f : ℕ → A) (i : ℕ)
    (hi : i < ((List.range N).map f).length) : ((List.range N).map f)[i] = f i := by simp

/-- Membership in mapping a function over `List.range N`. -/
private theorem mem_rangeMap {N : ℕ} {f : ℕ → A} {a : A} :
    a ∈ (List.range N).map f ↔ ∃ i, i < N ∧ f i = a := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- The head of `(List.range (M + 1)).map f` is `f 0`. -/
private theorem head?_rangeMap_succ (M : ℕ) (f : ℕ → A) :
    ((List.range (M + 1)).map f).head? = some (f 0) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
  simp

/-- The last element of `(List.range (M + 1)).map f` is `f M`. -/
private theorem getLast?_rangeMap_succ (M : ℕ) (f : ℕ → A) :
    ((List.range (M + 1)).map f).getLast? = some (f M) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)]
  simp

end RangeMap

/-! ### Two elementary facts -/

/-- Two edges of a graph, written as unordered pairs, meet exactly when one of the four
pairings of their endpoints coincides. -/
private theorem sym2_meet_iff {W : Type*} (a b c d : W) :
    (∃ v, v ∈ s(a, b) ∧ v ∈ s(c, d)) ↔ (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨v, (rfl | rfl), (h | h)⟩ <;> simp [h]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨_, Or.inl rfl, Or.inl rfl⟩, ⟨_, Or.inl rfl, Or.inr rfl⟩,
            ⟨_, Or.inr rfl, Or.inl rfl⟩, ⟨_, Or.inr rfl, Or.inr rfl⟩]

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A two-vertex list of adjacent distinct vertices is a path of length one. -/
private theorem isPathFrom_pair {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hadj : G.Adj u v) :
    IsPathFrom G [u, v] u v := by
  refine ⟨⟨by simp, by simp [hne], ?_⟩, by simp, by simp⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  have hi2 : i = 0 ∨ i = 1 := by omega
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
    simp [hadj, hadj.symm, SimpleGraph.irrefl]

/-! ### The combinatorial core -/

omit [Fintype V] [DecidableEq V] in
/-- Consecutive edges along an injective track are adjacent in the line graph exactly when their
indices differ by one. -/
private theorem adj_track_edges_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Ψ : W → W → V} (key : ∀ a b c d : W, H.Adj a b → H.Adj c d →
      (G.Adj (Ψ a b) (Ψ c d) ↔ (s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d))))
    {N : ℕ} {r : ℕ → W} (hradj : ∀ i, i ≤ N → H.Adj (r i) (r (i + 1)))
    (hrinj : ∀ i j, i ≤ N + 1 → j ≤ N + 1 → r i = r j → i = j)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    G.Adj (Ψ (r i) (r (i + 1))) (Ψ (r j) (r (j + 1))) ↔ (i + 1 = j ∨ j + 1 = i) := by
  have req : ∀ a b, a ≤ N + 1 → b ≤ N + 1 → (r a = r b ↔ a = b) :=
    fun a b ha hb => ⟨hrinj a b ha hb, fun h => by rw [h]⟩
  rw [key _ _ _ _ (hradj i hi) (hradj j hj)]
  constructor
  · rintro ⟨hne, hm⟩
    rw [req i j (by omega) (by omega), req i (j + 1) (by omega) (by omega),
      req (i + 1) j (by omega) (by omega), req (i + 1) (j + 1) (by omega) (by omega)] at hm
    rcases hm with h | h | h | h
    · exact absurd (by rw [h]) hne
    · exact Or.inr h.symm
    · exact Or.inl h
    · exfalso
      apply hne
      have : i = j := by omega
      rw [this]
  · intro h
    refine ⟨fun heq => ?_, ?_⟩
    · rw [Sym2.eq_iff, req i j (by omega) (by omega), req (i + 1) (j + 1) (by omega) (by omega),
        req i (j + 1) (by omega) (by omega), req (i + 1) j (by omega) (by omega)] at heq
      omega
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl (by rw [h])))
      · exact Or.inr (Or.inl (by rw [h]))

omit [Fintype V] [DecidableEq V] in
/-- Consecutive edges along an injective track have equal labels only at equal indices. -/
private theorem eq_track_edges_iff {W : Type*} {H : SimpleGraph W} {Ψ : W → W → V}
    (keyeq : ∀ a b c d : W, H.Adj a b → H.Adj c d → (Ψ a b = Ψ c d ↔ s(a, b) = s(c, d)))
    {N : ℕ} {r : ℕ → W} (hradj : ∀ i, i ≤ N → H.Adj (r i) (r (i + 1)))
    (hrinj : ∀ i j, i ≤ N + 1 → j ≤ N + 1 → r i = r j → i = j)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    Ψ (r i) (r (i + 1)) = Ψ (r j) (r (j + 1)) ↔ i = j := by
  have req : ∀ a b, a ≤ N + 1 → b ≤ N + 1 → (r a = r b ↔ a = b) :=
    fun a b ha hb => ⟨hrinj a b ha hb, fun h => by rw [h]⟩
  rw [keyeq _ _ _ _ (hradj i hi) (hradj j hj), Sym2.eq_iff,
    req i j (by omega) (by omega), req (i + 1) (j + 1) (by omega) (by omega),
    req i (j + 1) (by omega) (by omega), req (i + 1) j (by omega) (by omega)]
  omega

omit [Fintype V] [DecidableEq V] in
/-- An injective sequence whose pairs are adjacent exactly at consecutive indices forms an induced
path. -/
private theorem isPathFrom_rangeMap {G : SimpleGraph V} {N : ℕ} {f : ℕ → V}
    (heq : ∀ i j, i ≤ N → j ≤ N → (f i = f j ↔ i = j))
    (hadj : ∀ i j, i ≤ N → j ≤ N → (G.Adj (f i) (f j) ↔ (i + 1 = j ∨ j + 1 = i))) :
    IsPathFrom G ((List.range (N + 1)).map f) (f 0) (f N) := by
  refine ⟨⟨by simp, ?_, ?_⟩, head?_rangeMap_succ N f, getLast?_rangeMap_succ N f⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    exact (heq a b (by omega) (by omega)).mp hab
  · intro i j hi hj
    have hi' : i ≤ N := by rw [length_rangeMap] at hi; omega
    have hj' : j ≤ N := by rw [length_rangeMap] at hj; omega
    rw [getElem_rangeMap f i hi, getElem_rangeMap f j hj]
    exact hadj i j hi' hj'

omit [Fintype V] [DecidableEq V] in
/-- Characterise edges between an indexed path and a pair of distinct vertices attached to its
two ends. -/
private theorem edge_clause_of_rangeMap {G : SimpleGraph V} {N : ℕ} {f : ℕ → V} {u₁ u₂ : V}
    (hu : u₁ ≠ u₂) (heq : ∀ i j, i ≤ N → j ≤ N → (f i = f j ↔ i = j))
    (ha₁ : ∀ i, i ≤ N → (G.Adj (f i) u₁ ↔ i = 0))
    (ha₂ : ∀ i, i ≤ N → (G.Adj (f i) u₂ ↔ i = N)) :
    ∀ u ∈ (List.range (N + 1)).map f, ∀ w ∈ ({u₁, u₂} : Set V),
      G.Adj u w ↔ ((u = f 0 ∧ w = u₁) ∨ (u = f N ∧ w = u₂)) := by
  intro u hmem w hw
  obtain ⟨i, hi, rfl⟩ := mem_rangeMap.mp hmem
  have hi' : i ≤ N := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · rw [ha₁ i hi', heq i 0 hi' (by omega), heq i N hi' (by omega)]
    constructor
    · intro h; exact Or.inl ⟨h, rfl⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h hu
  · rw [ha₂ i hi', heq i 0 hi' (by omega), heq i N hi' (by omega)]
    constructor
    · intro h; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h hu.symm
      · exact h

omit [Fintype V] [DecidableEq V] in
/-- Characterise nonedges between a two-vertex list `[u₁, u₂]` and the two ends of an indexed
path. -/
private theorem nonedge_clause_of_pair {G : SimpleGraph V} {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → V} {u₁ u₂ : V} (hu : u₁ ≠ u₂) (hf0N : f 0 ≠ f N)
    (ha₁ : ∀ i, i ≤ N → (G.Adj u₁ (f i) ↔ i = 0))
    (ha₂ : ∀ i, i ≤ N → (G.Adj u₂ (f i) ↔ i = N)) :
    ∀ u ∈ ([u₁, u₂] : List V), ∀ w ∈ ({f 0, f N} : Set V),
      ¬ G.Adj u w ↔ ((w = f 0 ∧ u = u₂) ∨ (w = f N ∧ u = u₁)) := by
  intro u hmem w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hmem with rfl | rfl <;> rcases hw with rfl | rfl
  · rw [ha₁ 0 (by omega)]
    constructor
    · intro h; exact absurd rfl h
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h hu
      · exact absurd h hf0N
  · rw [ha₁ N (by omega)]
    exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => by omega⟩
  · rw [ha₂ 0 (by omega)]
    exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => by omega⟩
  · rw [ha₂ N (by omega)]
    constructor
    · intro h; exact absurd rfl h
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hf0N.symm
      · exact absurd h hu.symm

omit [DecidableEq V] [Fintype V] in
/-- A line-graph isomorphism maps edges to vertices preserving adjacency and equality. -/
private lemma lineGraph_edge_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {a₀ b₀ : W} (h₀ : H.Adj a₀ b₀) :
    ∃ Ψ : W → W → V,
      (∀ a b c d : W, H.Adj a b → H.Adj c d →
        (G.Adj (Ψ a b) (Ψ c d) ↔ (s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d)))) ∧
      (∀ a b c d : W, H.Adj a b → H.Adj c d → (Ψ a b = Ψ c d ↔ s(a, b) = s(c, d))) := by
  classical
  refine ⟨fun a b => if h : H.Adj a b then ((φ ⟨s(a, b), h⟩ : ↥K) : V)
      else ((φ ⟨s(a₀, b₀), h₀⟩ : ↥K) : V), ?_, ?_⟩
  · intro a b c d hab hcd
    simp only [dite_eq_left hab, dite_eq_left hcd]
    have h1 : G.Adj ((φ ⟨s(a, b), hab⟩ : ↥K) : V) ((φ ⟨s(c, d), hcd⟩ : ↥K) : V)
        ↔ H.lineGraph.Adj ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ := φ.map_adj_iff
    rw [h1, SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, v, hv1, hv2⟩
      exact ⟨fun h => hne (Subtype.ext h), (sym2_meet_iff a b c d).mp ⟨v, hv1, hv2⟩⟩
    · rintro ⟨hne, hm⟩
      obtain ⟨v, hv1, hv2⟩ := (sym2_meet_iff a b c d).mpr hm
      exact ⟨fun h => hne (congrArg Subtype.val h), v, hv1, hv2⟩
  · intro a b c d hab hcd
    simp only [dite_eq_left hab, dite_eq_left hcd]
    exact ⟨fun h => congrArg Subtype.val (φ.injective (Subtype.ext h)),
      fun h => congrArg (fun e => ((φ e : ↥K) : V))
        (Subtype.ext h : (⟨s(a, b), hab⟩ : H.edgeSet) = ⟨s(c, d), hcd⟩)⟩

omit [DecidableEq V] [Fintype V] in
/-- A track edge is adjacent in `G` to a cross edge iff one endpoint matches on that track. -/
private lemma adj_track_cross_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Ψ : W → W → V} {M L : ℕ} {p q : ℕ → W}
    (key : ∀ a b c d : W, H.Adj a b → H.Adj c d →
      (G.Adj (Ψ a b) (Ψ c d) ↔ (s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d))))
    (hpadj : ∀ i, i ≤ M → H.Adj (p i) (p (i + 1)))
    (hpinj : ∀ i j, i ≤ M + 1 → j ≤ M + 1 → p i = p j → i = j)
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j)
    {i s t : ℕ} (hi : i ≤ M) (hs : s ≤ M + 1) (ht : t ≤ L + 1) (hst : H.Adj (p s) (q t)) :
    G.Adj (Ψ (p i) (p (i + 1))) (Ψ (p s) (q t)) ↔ (i = s ∨ i + 1 = s) := by
  rw [key _ _ _ _ (hpadj i hi) hst]
  constructor
  · rintro ⟨-, (h | h | h | h)⟩
    · exact Or.inl (hpinj _ _ (by omega) (by omega) h)
    · exact absurd h (hpq _ _ (by omega) (by omega))
    · exact Or.inr (hpinj _ _ (by omega) (by omega) h)
    · exact absurd h (hpq _ _ (by omega) (by omega))
  · intro h
    refine ⟨fun heq => ?_, ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hpq _ _ (by omega) (by omega) h2
      · exact hpq _ _ (by omega) (by omega) h1
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (by rw [h])))

omit [DecidableEq V] [Fintype V] in
/-- Two cross edges are adjacent in `G` iff they are distinct and share one track endpoint. -/
private lemma adj_cross_cross_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Ψ : W → W → V} {M L : ℕ} {p q : ℕ → W}
    (key : ∀ a b c d : W, H.Adj a b → H.Adj c d →
      (G.Adj (Ψ a b) (Ψ c d) ↔ (s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d))))
    (hpinj : ∀ i j, i ≤ M + 1 → j ≤ M + 1 → p i = p j → i = j)
    (hqinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → q i = q j → i = j)
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j)
    {s t s' t' : ℕ} (hs : s ≤ M + 1) (ht : t ≤ L + 1) (hs' : s' ≤ M + 1) (ht' : t' ≤ L + 1)
    (h1 : H.Adj (p s) (q t)) (h2 : H.Adj (p s') (q t')) :
    G.Adj (Ψ (p s) (q t)) (Ψ (p s') (q t')) ↔ (¬ (s = s' ∧ t = t') ∧ (s = s' ∨ t = t')) := by
  rw [key _ _ _ _ h1 h2]
  constructor
  · rintro ⟨hne, hm⟩
    refine ⟨fun ⟨rfl, rfl⟩ => hne rfl, ?_⟩
    rcases hm with h | h | h | h
    · exact Or.inl (hpinj _ _ (by omega) (by omega) h)
    · exact absurd h (hpq _ _ (by omega) (by omega))
    · exact absurd h.symm (hpq _ _ (by omega) (by omega))
    · exact Or.inr (hqinj _ _ (by omega) (by omega) h)
  · rintro ⟨hne, hm⟩
    refine ⟨fun heq => ?_, ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, -⟩
      · exact hne ⟨hpinj _ _ (by omega) (by omega) ha, hqinj _ _ (by omega) (by omega) hb⟩
      · exact hpq _ _ (by omega) (by omega) ha
    · rcases hm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))

omit [DecidableEq V] [Fintype V] in
/-- A track edge is never equal to a cross edge between disjoint tracks. -/
private lemma ne_track_cross {W : Type*} {H : SimpleGraph W} {Ψ : W → W → V} {M L : ℕ}
    {p q : ℕ → W}
    (keyeq : ∀ a b c d : W, H.Adj a b → H.Adj c d → (Ψ a b = Ψ c d ↔ s(a, b) = s(c, d)))
    (hpadj : ∀ i, i ≤ M → H.Adj (p i) (p (i + 1)))
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j)
    {i s t : ℕ} (hi : i ≤ M) (ht : t ≤ L + 1) (hst : H.Adj (p s) (q t)) :
    Ψ (p i) (p (i + 1)) ≠ Ψ (p s) (q t) := by
  intro h
  rw [keyeq _ _ _ _ (hpadj i hi) hst, Sym2.eq_iff] at h
  rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hpq _ _ (by omega) (by omega) h2
  · exact hpq _ _ (by omega) (by omega) h1

omit [DecidableEq V] [Fintype V] in
/-- Two cross edges coincide iff both their track indices coincide. -/
private lemma eq_cross_cross_iff {W : Type*} {H : SimpleGraph W} {Ψ : W → W → V} {M L : ℕ}
    {p q : ℕ → W}
    (keyeq : ∀ a b c d : W, H.Adj a b → H.Adj c d → (Ψ a b = Ψ c d ↔ s(a, b) = s(c, d)))
    (hpinj : ∀ i j, i ≤ M + 1 → j ≤ M + 1 → p i = p j → i = j)
    (hqinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → q i = q j → i = j)
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j)
    {s t s' t' : ℕ} (hs : s ≤ M + 1) (ht : t ≤ L + 1) (hs' : s' ≤ M + 1) (ht' : t' ≤ L + 1)
    (h1 : H.Adj (p s) (q t)) (h2 : H.Adj (p s') (q t')) :
    Ψ (p s) (q t) = Ψ (p s') (q t') ↔ (s = s' ∧ t = t') := by
  rw [keyeq _ _ _ _ h1 h2, Sym2.eq_iff]
  refine ⟨?_, fun ⟨rfl, rfl⟩ => Or.inl ⟨rfl, rfl⟩⟩
  rintro (⟨ha, hb⟩ | ⟨ha, -⟩)
  · exact ⟨hpinj _ _ (by omega) (by omega) ha, hqinj _ _ (by omega) (by omega) hb⟩
  · exact absurd ha (hpq _ _ (by omega) (by omega))

omit [DecidableEq V] [Fintype V] in
/-- A range-mapped list is disjoint from a two-element list when every entry avoids both values. -/
private lemma disjoint_rangeMap_pair {N : ℕ} {f : ℕ → V} {u w : V}
    (hu : ∀ i ≤ N, f i ≠ u) (hw : ∀ i ≤ N, f i ≠ w) :
    ∀ v ∈ (List.range (N + 1)).map f, v ∉ [u, w] := by
  intro v hv hv2
  obtain ⟨i, hi, rfl⟩ := mem_rangeMap.mp hv
  rcases List.mem_pair.mp hv2 with h | h
  · exact hu i (by omega) h
  · exact hw i (by omega) h

omit [DecidableEq V] [Fintype V] in
/-- Line-graph images of two vertex-disjoint tracks are disjoint and anticomplete. -/
private theorem rangeMap_disjoint_and_anticomplete {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {Ψ : W → W → V}
    (key : ∀ a b c d, H.Adj a b → H.Adj c d →
      (G.Adj (Ψ a b) (Ψ c d) ↔
        (s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d))))
    (keyeq : ∀ a b c d, H.Adj a b → H.Adj c d → (Ψ a b = Ψ c d ↔ s(a, b) = s(c, d)))
    {M L : ℕ} {p q : ℕ → W}
    (hpadj : ∀ i, i ≤ M → H.Adj (p i) (p (i + 1)))
    (hqadj : ∀ j, j ≤ L → H.Adj (q j) (q (j + 1)))
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j) :
    (∀ v ∈ (List.range (M + 1)).map (fun i => Ψ (p i) (p (i + 1))),
        v ∉ (List.range (L + 1)).map (fun j => Ψ (q j) (q (j + 1)))) ∧
      (∀ u ∈ (List.range (M + 1)).map (fun i => Ψ (p i) (p (i + 1))),
        ∀ w ∈ (List.range (L + 1)).map (fun j => Ψ (q j) (q (j + 1))), ¬ G.Adj u w) := by
  refine ⟨?_, ?_⟩
  · intro v hv hv2
    obtain ⟨i, hi, rfl⟩ := mem_rangeMap.mp hv; obtain ⟨j, hj, hj2⟩ := mem_rangeMap.mp hv2
    have h := hj2.symm
    rw [keyeq _ _ _ _ (hpadj i (by omega)) (hqadj j (by omega)), Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hpq _ _ (by omega) (by omega) h1
  · intro u hu w hw
    obtain ⟨i, hi, rfl⟩ := mem_rangeMap.mp hu; obtain ⟨j, hj, rfl⟩ := mem_rangeMap.mp hw
    rw [key _ _ _ _ (hpadj i (by omega)) (hqadj j (by omega))]
    rintro ⟨-, h | h | h | h⟩ <;> exact hpq _ _ (by omega) (by omega) h

omit [DecidableEq V] [Fintype V] in
/-- The two cross-edge pairs `[x₁, y₁]` and `[x₂, y₂]` form disjoint complete antiedges. -/
private theorem cross_pairs_properties {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Ψ : W → W → V} {M L : ℕ} {p q : ℕ → W}
    (c1 : H.Adj (p 0) (q 0)) (c2 : H.Adj (p 0) (q (L + 1)))
    (c3 : H.Adj (p (M + 1)) (q 0)) (c4 : H.Adj (p (M + 1)) (q (L + 1)))
    (eqXX : ∀ s t s' t', s ≤ M + 1 → t ≤ L + 1 → s' ≤ M + 1 → t' ≤ L + 1 →
      H.Adj (p s) (q t) → H.Adj (p s') (q t') →
      (Ψ (p s) (q t) = Ψ (p s') (q t') ↔ (s = s' ∧ t = t')))
    (adjXX : ∀ s t s' t', s ≤ M + 1 → t ≤ L + 1 → s' ≤ M + 1 → t' ≤ L + 1 →
      H.Adj (p s) (q t) → H.Adj (p s') (q t') →
      (G.Adj (Ψ (p s) (q t)) (Ψ (p s') (q t')) ↔ (¬ (s = s' ∧ t = t') ∧ (s = s' ∨ t = t')))) :
    let x₁ := Ψ (p 0) (q 0)
    let y₁ := Ψ (p (M + 1)) (q (L + 1))
    let x₂ := Ψ (p 0) (q (L + 1))
    let y₂ := Ψ (p (M + 1)) (q 0)
    x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ ¬ G.Adj x₁ y₁ ∧ ¬ G.Adj x₂ y₂ ∧
      (∀ v ∈ ([x₁, y₁] : List V), v ∉ ([x₂, y₂] : List V)) ∧
      (∀ u ∈ ([x₁, y₁] : List V), ∀ w ∈ ([x₂, y₂] : List V), G.Adj u w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := (eqXX 0 0 (M + 1) (L + 1) (by omega) (by omega) (by omega) (by omega) c1 c4).mp h
    omega
  · intro h
    have := (eqXX 0 (L + 1) (M + 1) 0 (by omega) (by omega) (by omega) (by omega) c2 c3).mp h
    omega
  · rw [adjXX 0 0 (M + 1) (L + 1) (by omega) (by omega) (by omega) (by omega) c1 c4]
    rintro ⟨-, h | h⟩ <;> omega
  · rw [adjXX 0 (L + 1) (M + 1) 0 (by omega) (by omega) (by omega) (by omega) c2 c3]
    rintro ⟨-, h | h⟩ <;> omega
  · intro v hv hv2
    rcases List.mem_pair.mp hv with rfl | rfl <;> rcases List.mem_pair.mp hv2 with h | h <;>
      have := (eqXX _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by assumption) (by assumption)).mp h <;> omega
  · intro u hu w hw
    rcases List.mem_pair.mp hu with rfl | rfl <;> rcases List.mem_pair.mp hw with rfl | rfl <;>
      (rw [adjXX _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by assumption)
        (by assumption)]; exact ⟨by omega, by omega⟩)

omit [DecidableEq V] [Fintype V] in
/-- Build a knot with short antipaths and odd paths from the line-graph image of two disjoint
odd tracks linked at their ends by four cross edges. -/
private theorem knot_of_index_data [Finite V] {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (M L : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hMo : Odd M) (hLo : Odd L) (p q : ℕ → W)
    (hpadj : ∀ i, i ≤ M → H.Adj (p i) (p (i + 1)))
    (hqadj : ∀ j, j ≤ L → H.Adj (q j) (q (j + 1)))
    (hpinj : ∀ i j, i ≤ M + 1 → j ≤ M + 1 → p i = p j → i = j)
    (hqinj : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → q i = q j → i = j)
    (hpq : ∀ i j, i ≤ M + 1 → j ≤ L + 1 → p i ≠ q j)
    (c1 : H.Adj (p 0) (q 0)) (c2 : H.Adj (p 0) (q (L + 1)))
    (c3 : H.Adj (p (M + 1)) (q 0)) (c4 : H.Adj (p (M + 1)) (q (L + 1))) :
    ∃ P₁ P₂ Q₁ Q₂ : List V,
      IsKnot G P₁ P₂ Q₁ Q₂ ∧
      pathLength Q₁ = 1 ∧ pathLength Q₂ = 1 ∧
      Odd (pathLength P₁) ∧ Odd (pathLength P₂) := by
  have := Fintype.ofFinite V
  obtain ⟨Ψ, key, keyeq⟩ := lineGraph_edge_map φ c1
  have hqp : ∀ j i, j ≤ L + 1 → i ≤ M + 1 → q j ≠ p i := fun j i hj hi h => hpq i j hi hj h.symm
  have hΨsymm : ∀ a b, H.Adj a b → Ψ a b = Ψ b a :=
    fun a b hab => (keyeq a b b a hab hab.symm).mpr Sym2.eq_swap
  have adjPX : ∀ i s t, i ≤ M → s ≤ M + 1 → t ≤ L + 1 → H.Adj (p s) (q t) →
      (G.Adj (Ψ (p i) (p (i + 1))) (Ψ (p s) (q t)) ↔ (i = s ∨ i + 1 = s)) :=
    fun _ _ _ hi hs ht hst => adj_track_cross_iff key hpadj hpinj hpq hi hs ht hst
  have adjQX : ∀ j s t, j ≤ L → s ≤ M + 1 → t ≤ L + 1 → H.Adj (p s) (q t) →
      (G.Adj (Ψ (q j) (q (j + 1))) (Ψ (p s) (q t)) ↔ (j = t ∨ j + 1 = t)) := by
    intro j s t hj hs ht hst
    rw [hΨsymm _ _ hst]; exact adj_track_cross_iff key hqadj hqinj hqp hj ht hs hst.symm
  have eqPX : ∀ i s t, i ≤ M → t ≤ L + 1 → H.Adj (p s) (q t) →
      Ψ (p i) (p (i + 1)) ≠ Ψ (p s) (q t) :=
    fun _ _ _ hi ht hst => ne_track_cross keyeq hpadj hpq hi ht hst
  have eqQX : ∀ j s t, j ≤ L → s ≤ M + 1 → H.Adj (p s) (q t) →
      Ψ (q j) (q (j + 1)) ≠ Ψ (p s) (q t) := by
    intro j s t hj hs hst
    rw [hΨsymm _ _ hst]; exact ne_track_cross keyeq hqadj hqp hj hs hst.symm
  let gp : ℕ → V := fun i => Ψ (p i) (p (i + 1))
  let gq : ℕ → V := fun j => Ψ (q j) (q (j + 1))
  let x₁ : V := Ψ (p 0) (q 0); let y₁ : V := Ψ (p (M + 1)) (q (L + 1))
  let x₂ : V := Ψ (p 0) (q (L + 1)); let y₂ : V := Ψ (p (M + 1)) (q 0)
  have egp : ∀ i j, i ≤ M → j ≤ M → (gp i = gp j ↔ i = j) :=
    fun _ _ hi hj => eq_track_edges_iff keyeq hpadj hpinj hi hj
  have egq : ∀ i j, i ≤ L → j ≤ L → (gq i = gq j ↔ i = j) :=
    fun _ _ hi hj => eq_track_edges_iff keyeq hqadj hqinj hi hj
  have apP : ∀ i j, i ≤ M → j ≤ M → (G.Adj (gp i) (gp j) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun _ _ hi hj => adj_track_edges_iff key hpadj hpinj hi hj
  have aqQ : ∀ i j, i ≤ L → j ≤ L → (G.Adj (gq i) (gq j) ↔ (i + 1 = j ∨ j + 1 = i)) :=
    fun _ _ hi hj => adj_track_edges_iff key hqadj hqinj hi hj
  obtain ⟨hx1y1, hx2y2, nx1y1, nx2y2, hQdisj, hQcomp⟩ := cross_pairs_properties c1 c2 c3 c4
    (fun _ _ _ _ hs ht hs' ht' h1 h2 =>
      eq_cross_cross_iff keyeq hpinj hqinj hpq hs ht hs' ht' h1 h2)
    (fun _ _ _ _ hs ht hs' ht' h1 h2 =>
      adj_cross_cross_iff key hpinj hqinj hpq hs ht hs' ht' h1 h2)
  obtain ⟨hPdisj, hPanti⟩ := rangeMap_disjoint_and_anticomplete key keyeq hpadj hqadj hpq
  have hab1 : gp 0 ≠ gp M := fun h => by have := (egp 0 M (by omega) (by omega)).mp h; omega
  have hab2 : gq 0 ≠ gq L := fun h => by have := (egq 0 L (by omega) (by omega)).mp h; omega
  have apx1 : ∀ i, i ≤ M → (G.Adj (gp i) x₁ ↔ i = 0) :=
    fun i hi => by rw [adjPX i 0 0 hi (by omega) (by omega) c1]; omega
  have apy1 : ∀ i, i ≤ M → (G.Adj (gp i) y₁ ↔ i = M) :=
    fun i hi => by rw [adjPX i (M + 1) (L + 1) hi (by omega) (by omega) c4]; omega
  have apx2 : ∀ i, i ≤ M → (G.Adj (gp i) x₂ ↔ i = 0) :=
    fun i hi => by rw [adjPX i 0 (L + 1) hi (by omega) (by omega) c2]; omega
  have apy2 : ∀ i, i ≤ M → (G.Adj (gp i) y₂ ↔ i = M) :=
    fun i hi => by rw [adjPX i (M + 1) 0 hi (by omega) (by omega) c3]; omega
  have aqx1 : ∀ j, j ≤ L → (G.Adj (gq j) x₁ ↔ j = 0) :=
    fun j hj => by rw [adjQX j 0 0 hj (by omega) (by omega) c1]; omega
  have aqy1 : ∀ j, j ≤ L → (G.Adj (gq j) y₁ ↔ j = L) :=
    fun j hj => by rw [adjQX j (M + 1) (L + 1) hj (by omega) (by omega) c4]; omega
  have aqx2 : ∀ j, j ≤ L → (G.Adj (gq j) x₂ ↔ j = L) :=
    fun j hj => by rw [adjQX j 0 (L + 1) hj (by omega) (by omega) c2]; omega
  have aqy2 : ∀ j, j ≤ L → (G.Adj (gq j) y₂ ↔ j = 0) :=
    fun j hj => by rw [adjQX j (M + 1) 0 hj (by omega) (by omega) c3]; omega
  refine ⟨(List.range (M + 1)).map gp, (List.range (L + 1)).map gq, [x₁, y₁], [x₂, y₂],
    ?_, by simp [pathLength], by simp [pathLength],
    by simpa only [pathLength, length_rangeMap, Nat.add_sub_cancel] using hMo,
    by simpa only [pathLength, length_rangeMap, Nat.add_sub_cancel] using hLo⟩
  refine ⟨gp 0, gp M, gq 0, gq L, x₁, y₁, x₂, y₂,
    isPathFrom_rangeMap egp apP, isPathFrom_rangeMap egq aqQ,
    isPathFrom_pair hx1y1 ((SimpleGraph.compl_adj G _ _).mpr ⟨hx1y1, nx1y1⟩),
    isPathFrom_pair hx2y2 ((SimpleGraph.compl_adj G _ _).mpr ⟨hx2y2, nx2y2⟩),
    hPdisj,
    disjoint_rangeMap_pair (fun i hi => eqPX i 0 0 hi (by omega) c1)
      (fun i hi => eqPX i (M + 1) (L + 1) hi (by omega) c4),
    disjoint_rangeMap_pair (fun i hi => eqPX i 0 (L + 1) hi (by omega) c2)
      (fun i hi => eqPX i (M + 1) 0 hi (by omega) c3),
    disjoint_rangeMap_pair (fun j hj => eqQX j 0 0 hj (by omega) c1)
      (fun j hj => eqQX j (M + 1) (L + 1) hj (by omega) c4),
    disjoint_rangeMap_pair (fun j hj => eqQX j 0 (L + 1) hj (by omega) c2)
      (fun j hj => eqQX j (M + 1) 0 hj (by omega) c3),
    hQdisj, by simp only [pathLength, length_rangeMap]; omega,
    by simp only [pathLength, length_rangeMap]; omega, by simp [pathLength], by simp [pathLength],
    hPanti, hQcomp,
    edge_clause_of_rangeMap hx1y1 egp apx1 apy1, edge_clause_of_rangeMap hx2y2 egp apx2 apy2,
    edge_clause_of_rangeMap hx1y1 egq aqx1 aqy1, ?_,
    nonedge_clause_of_pair hM hx1y1 hab1 (fun i hi => by rw [SimpleGraph.adj_comm]; exact apx1 i hi)
      (fun i hi => by rw [SimpleGraph.adj_comm]; exact apy1 i hi),
    nonedge_clause_of_pair hM hx2y2 hab1 (fun i hi => by rw [SimpleGraph.adj_comm]; exact apx2 i hi)
      (fun i hi => by rw [SimpleGraph.adj_comm]; exact apy2 i hi),
    nonedge_clause_of_pair hL hx1y1 hab2 (fun j hj => by rw [SimpleGraph.adj_comm]; exact aqx1 j hj)
      (fun j hj => by rw [SimpleGraph.adj_comm]; exact aqy1 j hj), ?_⟩
  · intro u hu w hw
    have hw' : w ∈ ({y₂, x₂} : Set V) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    exact edge_clause_of_rangeMap hx2y2.symm egq aqy2 aqx2 u hu w hw'
  · intro u hu w hw
    have hu' : u ∈ ([y₂, x₂] : List V) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto
    exact nonedge_clause_of_pair hL hx2y2.symm hab2
      (fun j hj => by rw [SimpleGraph.adj_comm]; exact aqy2 j hj)
      (fun j hj => by rw [SimpleGraph.adj_comm]; exact aqx2 j hj) u hu' w hw

/-! ### Existence of a knot from a degenerate appearance -/

omit [DecidableEq V] [Fintype V] in
/-- If `G` contains a degenerate appearance of `K₄`, then `G` has a knot `(P₁, P₂, Q₁, Q₂)` in which
`Q₁` and `Q₂` have length one and `P₁` and `P₂` have odd length. -/
theorem exists_knot_of_degenerate_appearance [Finite V] (G : SimpleGraph V)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (hdeg : DegenerateK4Appearance H) :
    ∃ P₁ P₂ Q₁ Q₂ : List V,
      IsKnot G P₁ P₂ Q₁ Q₂ ∧
      pathLength Q₁ = 1 ∧ pathLength Q₂ = 1 ∧
      Odd (pathLength P₁) ∧ Odd (pathLength P₂) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hsub, hbip⟩, ⟨φ⟩⟩ := happ
  obtain ⟨P, Q, hP3, hQ3, htP, htQ, hdisj, hoP, hoQ, e1, e2, e3, e4⟩ :=
    exists_two_tracks_of_degenerate hbip hsub hdeg
  have hP0 : 0 < P.length := by omega
  obtain ⟨pf, hpf⟩ : ∃ f : ℕ → Fin n, ∀ i, f i = P.getD i (P[0]'hP0) := ⟨_, fun _ => rfl⟩
  obtain ⟨qf, hqf⟩ : ∃ f : ℕ → Fin n, ∀ j, f j = Q.getD j (P[0]'hP0) := ⟨_, fun _ => rfl⟩
  have hpfv : ∀ (i : ℕ) (h : i < P.length), pf i = P[i] := by
    intro i h; rw [hpf]; exact List.getD_eq_getElem P _ h
  have hqfv : ∀ (j : ℕ) (h : j < Q.length), qf j = Q[j] := by
    intro j h; rw [hqf]; exact List.getD_eq_getElem Q _ h
  have hMe : P.length - 2 + 1 = P.length - 1 := by omega
  have hLe : Q.length - 2 + 1 = Q.length - 1 := by omega
  refine knot_of_index_data φ (P.length - 2) (Q.length - 2) (by omega) (by omega)
    ?_ ?_ pf qf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Nat.odd_iff] at hoP ⊢; omega
  · rw [Nat.odd_iff] at hoQ ⊢; omega
  · intro i hi
    rw [hpfv i (by omega), hpfv (i + 1) (by omega)]
    exact htP.2.2 i (by omega)
  · intro j hj
    rw [hqfv j (by omega), hqfv (j + 1) (by omega)]
    exact htQ.2.2 j (by omega)
  · intro i j hi hj h
    rw [hpfv i (by omega), hpfv j (by omega)] at h
    exact (List.Nodup.getElem_inj_iff htP.2.1).mp h
  · intro i j hi hj h
    rw [hqfv i (by omega), hqfv j (by omega)] at h
    exact (List.Nodup.getElem_inj_iff htQ.2.1).mp h
  · intro i j hi hj h
    rw [hpfv i (by omega), hqfv j (by omega)] at h
    refine hdisj P[i] (by apply List.getElem_mem) ?_
    rw [h]
    apply List.getElem_mem
  · rw [hpfv 0 (by omega), hqfv 0 (by omega)]
    exact e1
  · rw [hLe, hpfv 0 (by omega), hqfv (Q.length - 1) (by omega)]
    exact e2
  · rw [hMe, hpfv (P.length - 1) (by omega), hqfv 0 (by omega)]
    exact e3
  · rw [hMe, hLe, hpfv (P.length - 1) (by omega), hqfv (Q.length - 1) (by omega)]
    exact e4

end PaperLib.PerfectGraph
