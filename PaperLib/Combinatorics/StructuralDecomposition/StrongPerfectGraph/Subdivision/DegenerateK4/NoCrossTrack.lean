/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No cross track gives a subdivision of `K₄`

Let `P` and `Q` be odd tracks in a bipartite, cyclically 3-connected graph `H`, with the four edges
between their ends. Suppose every track from `P` to `Q` uses one of those four edges. This file
shows that `H` is then a subdivision of `K₄`. Deleting the two ends of `P` leaves the other
branch-vertices connected, which limits how components can attach.

## Main results

* `isSubdivision_k4_of_no_cross_track`: the subdivision of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-! ### Walks confined to a set of vertices -/

/-- A connection inside a set gives a walk of `H` with all vertices in that set. -/
theorem walk_of_reachableIn {H : SimpleGraph W} {X : Set W} {a b : W} (h : ReachableIn H X a b) :
    ∃ p : H.Walk a b, ∀ t ∈ p.support, t ∈ X := by
  obtain ⟨ha, hb, hr⟩ := h
  obtain ⟨p⟩ := hr
  refine ⟨p.map (⟨fun z => (z : W), fun {_ _} hz => hz⟩ : (H.induce X) →g H), ?_⟩
  intro t ht
  rw [SimpleGraph.Walk.support_map] at ht
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp ht
  exact z.2

/-- A set closed under `H`-adjacency inside `X` absorbs every walk that stays in `X`. -/
private theorem walk_stays {H : SimpleGraph W} {X C : Set W}
    (hcl : ∀ c ∈ C, ∀ t ∈ X, H.Adj c t → t ∈ C) :
    ∀ {a b : W} (p : H.Walk a b), (∀ t ∈ p.support, t ∈ X) → a ∈ C → b ∈ C := by
  intro a b p
  induction p with
  | nil => intro _ ha; exact ha
  | @cons u v w hadj q ih =>
      intro hp ha
      have hsub : ∀ t ∈ q.support, t ∈ X := by
        intro t ht
        exact hp t (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ ht)
      exact ih hsub (hcl u ha v (hsub v q.start_mem_support) hadj)

/-- If `C` is closed under taking neighbours inside `X`, then every vertex reachable inside `X` from
a vertex of `C` lies in `C`. -/
theorem reachableIn_closed {H : SimpleGraph W} {X C : Set W}
    (hcl : ∀ c ∈ C, ∀ t ∈ X, H.Adj c t → t ∈ C) {a b : W} (ha : a ∈ C)
    (h : ReachableIn H X a b) : b ∈ C := by
  obtain ⟨p, hp⟩ := walk_of_reachableIn h
  exact walk_stays hcl p hp ha

/-! ### Track edges of the support of a walk -/

/-- An edge of `u :: l` is either its first edge or an edge of `l`. -/
private theorem trackEdges_cons {α : Type*} (u : α) (l : List α) {e : Sym2 α}
    (he : e ∈ trackEdges (u :: l)) :
    (∃ h : 0 < l.length, e = s(u, l[0]'h)) ∨ e ∈ trackEdges l := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h0 : 0 < l.length := by
      have h := hi; simp only [List.length_cons] at h; omega
    exact Or.inl ⟨h0, by simp⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j + 1 < l.length := by
      have h := hi; simp only [List.length_cons] at h; omega
    exact Or.inr ⟨j, hj, by simp⟩

/-- Every edge of the support of a walk belongs to the walk's edge list. -/
private theorem mem_edges_of_mem_trackEdges {H : SimpleGraph W} :
    ∀ {a b : W} (p : H.Walk a b) {e : Sym2 W}, e ∈ trackEdges p.support → e ∈ p.edges := by
  intro a b p
  induction p with
  | nil =>
      intro e he
      obtain ⟨i, hi, -⟩ := he
      rw [SimpleGraph.Walk.support_nil] at hi
      simp only [List.length_cons, List.length_nil] at hi
      omega
  | @cons u v w hadj q ih =>
      intro e he
      rw [SimpleGraph.Walk.support_cons] at he
      rcases trackEdges_cons u q.support he with ⟨h0, rfl⟩ | h
      · have hv : ∀ (h : 0 < q.support.length), q.support[0]'h = v := by
          cases q with
          | nil => intro _; rfl
          | cons hh p => intro _; rfl
        rw [hv h0, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
      · rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ (ih h)

/-- Every walk contains a track between the same two ends, using only edges of the walk. -/
theorem exists_track_of_walk {H : SimpleGraph W} {a b : W} (p : H.Walk a b) :
    ∃ R : List W, IsTrackFrom H R a b ∧ (∀ t ∈ R, t ∈ p.support) ∧
      (∀ e ∈ trackEdges R, e ∈ p.edges) := by
  classical
  refine ⟨p.bypass.support,
    ⟨⟨p.bypass.support_ne_nil, p.bypass_isPath.support_nodup, ?_⟩, ?_, ?_⟩,
    fun t ht => p.support_bypass_subset_support ht,
    fun e he => p.edges_bypass_subset_edges (mem_edges_of_mem_trackEdges p.bypass he)⟩
  · intro i hi
    exact List.isChain_iff_getElem.mp p.bypass.isChain_adj_support i hi
  · rw [List.head?_eq_some_head p.bypass.support_ne_nil]
    exact congrArg some p.bypass.head_support
  · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil]
    exact congrArg some p.bypass.getLast_support

/-! ### The branch-vertices of a subdivision -/

/-- The branch-vertices of a subdivision of a 3-connected graph are the images of `ι`. -/
theorem branch_eq_range [Finite W] {U : Type*} [Finite U] {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hJ : IsKConnected J 3)
    (hS : IsSubdivisionWith J H ι T) : branchVertices H = Set.range ι :=
  Set.Subset.antisymm
    (branchVertices_subset_range hS.track hS.rev hS.disj hS.cover hS.edges)
    (range_subset_branchVertices hS.inj hS.track hS.len hS.disj hS.new
      (three_le_degree_of_three_connected J hJ))

/-! ### Deleting two vertices keeps the branch-vertices together -/

/-- Deleting two vertices of a 3-connected graph leaves the images of the remaining vertices
connected inside `X`. -/
private theorem branch_avoiding_two {H : SimpleGraph W} {X : Set W} {n : ℕ}
    {J : SimpleGraph (Fin n)} (hJ : IsKConnected J 3) (ι : Fin n → W) (a b : Fin n)
    (hmem : ∀ c : Fin n, c ≠ a → c ≠ b → ι c ∈ X)
    (hedge : ∀ c d : Fin n, J.Adj c d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      ReachableIn H X (ι c) (ι d))
    {p q : Fin n} (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ReachableIn H X (ι p) (ι q) := by
  have hcard : ({a, b} : Set (Fin n)).ncard < 3 := by
    have h1 := Set.ncard_insert_le a ({b} : Set (Fin n))
    have h2 : ({b} : Set (Fin n)).ncard = 1 := Set.ncard_singleton b
    omega
  have hc : (J.induce ((({a, b} : Set (Fin n)))ᶜ)).Connected := hJ.connected_induce_compl _ hcard
  have hpm : p ∈ ((({a, b} : Set (Fin n)))ᶜ) := by
    intro h; rcases h with h | h
    · exact hpa h
    · exact hpb h
  have hqm : q ∈ ((({a, b} : Set (Fin n)))ᶜ) := by
    intro h; rcases h with h | h
    · exact hqa h
    · exact hqb h
  obtain ⟨wk⟩ := hc.preconnected ⟨p, hpm⟩ ⟨q, hqm⟩
  exact reachableIn_of_walk (H := H) (X := X)
    (fun c : ↥((({a, b} : Set (Fin n)))ᶜ) => ι (c : Fin n))
    (fun c => hmem _ (fun h => c.2 (Or.inl h)) (fun h => c.2 (Or.inr h)))
    (fun c d hcd => hedge c.1 d.1 hcd (fun h => c.2 (Or.inl h)) (fun h => c.2 (Or.inr h))
      (fun h => d.2 (Or.inl h)) (fun h => d.2 (Or.inr h))) wk

/-- In a cyclically 3-connected graph, deleting two branch-vertices leaves all other branch-vertices
connected to each other. -/
theorem branch_reachableIn_of_two [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {x y : W}
    (hxb : x ∈ branchVertices H) (hyb : y ∈ branchVertices H)
    {u v : W} (hub : u ∈ branchVertices H) (hvb : v ∈ branchVertices H)
    (huA : u ∈ ((({x, y} : Set W))ᶜ)) (hvA : v ∈ ((({x, y} : Set W))ᶜ)) :
    ReachableIn H ((({x, y} : Set W))ᶜ) u v := by
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hS⟩ := hsub
  have hbr : branchVertices H = Set.range ι := branch_eq_range hJ hS
  rw [hbr] at hxb hyb hub hvb
  obtain ⟨a, ha⟩ := hxb
  obtain ⟨b, hb⟩ := hyb
  obtain ⟨p, hp⟩ := hub
  obtain ⟨q, hq⟩ := hvb
  subst ha; subst hb; subst hp; subst hq
  have hmem : ∀ c : Fin n, c ≠ a → c ≠ b → ι c ∈ ((({ι a, ι b} : Set W))ᶜ) := by
    intro c hca hcb hc
    rcases hc with h | h
    · exact hca (hS.inj h)
    · exact hcb (hS.inj h)
  have hedge : ∀ c d : Fin n, J.Adj c d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      ReachableIn H ((({ι a, ι b} : Set W))ᶜ) (ι c) (ι d) := by
    intro c d hcd hca hcb hda hdb
    obtain ⟨⟨-, -, hadj⟩, hhd, hlt⟩ := hS.track c d hcd
    refine reachableIn_of_chain (T c d) (List.isChain_iff_getElem.mpr hadj) ?_
      (List.mem_of_head? hhd) (List.mem_of_getLast? hlt)
    intro t ht hbad
    have hta : t = ι a ∨ t = ι b := hbad
    by_cases hint : t ∈ trackInterior (T c d)
    · refine hS.new c d hcd t hint ?_
      rcases hta with h | h
      · exact ⟨a, h.symm⟩
      · exact ⟨b, h.symm⟩
    · rcases mem_ends_of_mem hhd hlt ht hint with h | h
      · rcases hta with h2 | h2
        · exact hca (hS.inj (h.symm.trans h2))
        · exact hcb (hS.inj (h.symm.trans h2))
      · rcases hta with h2 | h2
        · exact hda (hS.inj (h.symm.trans h2))
        · exact hdb (hS.inj (h.symm.trans h2))
  refine branch_avoiding_two hJ ι a b hmem hedge ?_ ?_ ?_ ?_
  · intro h; exact huA (Or.inl (by rw [h]))
  · intro h; exact huA (Or.inr (by rw [h]; exact rfl))
  · intro h; exact hvA (Or.inl (by rw [h]))
  · intro h; exact hvA (Or.inr (by rw [h]; exact rfl))

/-! ### At most one branch-free piece after deleting two branch-vertices -/

/-- A nonempty set with no branch-vertex which is closed under `H`-adjacency inside
`{x,y}ᶜ` is exactly the interior of one of the tracks, and that track's two ends are `x`
and `y`. -/
private theorem branchless_interior [Finite W] {H : SimpleGraph W} {n : ℕ}
    {J : SimpleGraph (Fin n)} {ι : Fin n → W} {T : Fin n → Fin n → List W}
    (hJ : IsKConnected J 3) (hS : IsSubdivisionWith J H ι T) {x y : W}
    (hxr : x ∈ Set.range ι) (hyr : y ∈ Set.range ι) {E : Set W}
    (hEcl : ∀ c ∈ E, ∀ t ∈ ((({x, y} : Set W))ᶜ), H.Adj c t → t ∈ E)
    (hEnb : ∀ c ∈ E, c ∉ branchVertices H) (hEne : E.Nonempty) :
    ∃ c d : Fin n, J.Adj c d ∧ (∃ t, t ∈ trackInterior (T c d)) ∧
      (∀ t ∈ trackInterior (T c d), t ∈ E) ∧
      ι c ∈ (({x, y} : Set W)) ∧ ι d ∈ (({x, y} : Set W)) := by
  have hbr : branchVertices H = Set.range ι := branch_eq_range hJ hS
  obtain ⟨e₀, he₀⟩ := hEne
  have he₀r : e₀ ∉ Set.range ι := by
    intro h; exact hEnb e₀ he₀ (by rw [hbr]; exact h)
  -- the head of a track whose interior lies in `E` is `x` or `y`
  have hhead : ∀ c d : Fin n, J.Adj c d → (∀ t ∈ trackInterior (T c d), t ∈ E) →
      (∃ t, t ∈ trackInterior (T c d)) → ι c ∈ (({x, y} : Set W)) := by
    intro c d hcd hsubE hne
    obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨j, hj, -⟩ := (mem_trackInterior_iff _ _).mp ht₀
    have hlen3 : 2 < (T c d).length := by omega
    have h1int : (T c d)[1]'(by omega) ∈ trackInterior (T c d) := by
      have := mem_trackInterior_getElem (T c d) 0 (by omega)
      exact this
    have h1E : (T c d)[1]'(by omega) ∈ E := hsubE _ h1int
    have h0eq : (T c d)[0]'(by omega) = ι c :=
      track_head (hS.track c d hcd) (by omega)
    obtain ⟨⟨-, -, hadjT⟩, -, -⟩ := hS.track c d hcd
    have hadj0 : H.Adj ((T c d)[0]'(by omega)) ((T c d)[1]'(by omega)) := hadjT 0 (by omega)
    by_contra hbad
    have hmemE : ι c ∈ E := by
      refine hEcl _ h1E (ι c) hbad ?_
      rw [← h0eq]; exact hadj0.symm
    exact hEnb _ hmemE (by rw [hbr]; exact ⟨c, rfl⟩)
  rcases hS.cover e₀ with ⟨c, hc⟩ | ⟨c, d, hcd, hint⟩
  · exact absurd ⟨c, hc.symm⟩ he₀r
  have hintX : ∀ t ∈ trackInterior (T c d), t ∈ ((({x, y} : Set W))ᶜ) := by
    intro t ht hbad
    refine hS.new c d hcd t ht ?_
    rcases hbad with h | h
    · rw [h]; exact hxr
    · rw [h]; exact hyr
  obtain ⟨⟨-, -, hadjT⟩, -, -⟩ := hS.track c d hcd
  have hchain : List.IsChain H.Adj (trackInterior (T c d)) :=
    ((List.isChain_iff_getElem.mpr hadjT).tail).dropLast
  have hsubE : ∀ t ∈ trackInterior (T c d), t ∈ E := by
    intro t ht
    exact reachableIn_closed hEcl he₀ (reachableIn_of_chain _ hchain hintX hint ht)
  refine ⟨c, d, hcd, ⟨e₀, hint⟩, hsubE, hhead c d hcd hsubE ⟨e₀, hint⟩, ?_⟩
  -- the other end, via the reversed track
  have hcd' : J.Adj d c := hcd.symm
  have hrevT : T d c = (T c d).reverse := hS.rev c d hcd
  have hsubE' : ∀ t ∈ trackInterior (T d c), t ∈ E := by
    intro t ht
    rw [hrevT] at ht
    exact hsubE t (mem_trackInterior_reverse.mp ht)
  refine hhead d c hcd' hsubE' ⟨e₀, ?_⟩
  rw [hrevT]
  exact mem_trackInterior_reverse.mpr hint

/-- **After deleting two branch-vertices there is at most one branch-free piece.** -/
private theorem no_two_branchless [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {x y : W}
    (hxb : x ∈ branchVertices H) (hyb : y ∈ branchVertices H) {C D : Set W}
    (hCcl : ∀ c ∈ C, ∀ t ∈ ((({x, y} : Set W))ᶜ), H.Adj c t → t ∈ C)
    (hDcl : ∀ c ∈ D, ∀ t ∈ ((({x, y} : Set W))ᶜ), H.Adj c t → t ∈ D)
    (hCnb : ∀ c ∈ C, c ∉ branchVertices H) (hDnb : ∀ c ∈ D, c ∉ branchVertices H)
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hCD : ∀ c ∈ C, c ∉ D) : False := by
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hS⟩ := hsub
  have hbr : branchVertices H = Set.range ι := branch_eq_range hJ hS
  have hxr : x ∈ Set.range ι := by rw [← hbr]; exact hxb
  have hyr : y ∈ Set.range ι := by rw [← hbr]; exact hyb
  obtain ⟨c, d, hcd, ⟨t₀, ht₀⟩, hCsub, hcx, hdx⟩ :=
    branchless_interior hJ hS hxr hyr hCcl hCnb hCne
  obtain ⟨c', d', hcd', ⟨t₁, ht₁⟩, hDsub, hcx', hdx'⟩ :=
    branchless_interior hJ hS hxr hyr hDcl hDnb hDne
  -- the two tracks join the same pair of branch-vertices, hence are the same track
  obtain ⟨a, hxa⟩ := hxr
  obtain ⟨b, hyb'⟩ := hyr
  have hdec : ∀ (u v : Fin n), J.Adj u v → ι u ∈ (({x, y} : Set W)) →
      ι v ∈ (({x, y} : Set W)) → (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    intro u v huv hu hv
    have hune : u ≠ v := huv.ne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with h1 | h1
    · have hua : u = a := hS.inj (by rw [h1, ← hxa])
      rcases hv with h2 | h2
      · exact absurd (hS.inj (by rw [h1, h2] : ι u = ι v)) hune
      · exact Or.inl ⟨hua, hS.inj (by rw [h2, ← hyb'])⟩
    · have hub : u = b := hS.inj (by rw [h1, ← hyb'])
      rcases hv with h2 | h2
      · exact Or.inr ⟨hub, hS.inj (by rw [h2, ← hxa])⟩
      · exact absurd (hS.inj (by rw [h1, h2] : ι u = ι v)) hune
  have hJab : J.Adj a b := by
    rcases hdec c d hcd hcx hdx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hcd
    · rw [← h2, ← h1]; exact hcd.symm
  have hTab : ∀ (u v : Fin n), ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
      ∀ t : W, t ∈ trackInterior (T u v) ↔ t ∈ trackInterior (T a b) := by
    intro u v h t
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hS.rev a b hJab]
      exact mem_trackInterior_reverse
  have hstep1 := (hTab c d (hdec c d hcd hcx hdx) t₀).mp ht₀
  have hstep2 := (hTab c' d' (hdec c' d' hcd' hcx' hdx') t₀).mpr hstep1
  exact hCD t₀ (hCsub t₀ ht₀) (hDsub t₀ hstep2)

/-! ### The interior of one of the two tracks -/

/-- **The structural core.**  If no vertex of the track `P` reaches the branch-vertex `zz`
without passing through one of `P`'s two ends `x`, `y`, then the piece of `H - {x,y}` containing
`p₂` is exactly the interior of `P`, contains no branch-vertex, and every internal vertex of `P`
has exactly its two track-neighbours. -/
private theorem interior_core [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {P : List W} (hP : 3 ≤ P.length)
    (htP : IsTrackList H P) {x y : W} (hx : P[0] = x) (hy : P[P.length - 1] = y)
    (hxb : x ∈ branchVertices H) (hyb : y ∈ branchVertices H)
    {zz : W} (hzb : zz ∈ branchVertices H) (hzP : zz ∉ P)
    (hsep : ∀ t ∈ P, ¬ ReachableIn H ((({x, y} : Set W))ᶜ) t zz) :
    (∀ (j : ℕ) (hj : j + 2 < P.length),
        H.neighborSet (P[j + 1]'(by omega)) = {P[j]'(by omega), P[j + 2]'hj}) ∧
    (∀ v : W, ReachableIn H ((({x, y} : Set W))ᶜ) (P[1]'(by omega)) v → v ∈ P) ∧
    (∀ v : W, ReachableIn H ((({x, y} : Set W))ᶜ) (P[1]'(by omega)) v → v ∉ branchVertices H) := by
  have hnd : P.Nodup := htP.2.1
  have hAc : ∀ (j : ℕ) (hj : j + 2 < P.length),
      (P[j + 1]'(by omega)) ∈ ((({x, y} : Set W))ᶜ) := by
    intro j hj hbad
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbad
    rcases hbad with h | h
    · rw [← hx] at h
      have := hnd.getElem_inj_iff.mp h
      omega
    · rw [← hy] at h
      have := hnd.getElem_inj_iff.mp h
      omega
  have hchain : List.IsChain H.Adj (trackInterior P) :=
    ((List.isChain_iff_getElem.mpr htP.2.2).tail).dropLast
  have hintX : ∀ t ∈ trackInterior P, t ∈ ((({x, y} : Set W))ᶜ) := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := (mem_trackInterior_iff P t).mp ht
    rw [← hjt]
    exact hAc j hj
  have h1int : (P[1]'(by omega)) ∈ trackInterior P :=
    mem_trackInterior_getElem P 0 (by omega)
  have hrch : ∀ (j : ℕ) (hj : j + 2 < P.length),
      ReachableIn H ((({x, y} : Set W))ᶜ) (P[1]'(by omega)) (P[j + 1]'(by omega)) := by
    intro j hj
    exact reachableIn_of_chain (trackInterior P) hchain hintX h1int
      (mem_trackInterior_getElem P j hj)
  have hzA : zz ∈ ((({x, y} : Set W))ᶜ) := by
    intro hbad
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbad
    rcases hbad with h | h
    · exact hzP (by rw [h, ← hx]; exact List.getElem_mem _)
    · exact hzP (by rw [h, ← hy]; exact List.getElem_mem _)
  have hnb : ∀ v : W, ReachableIn H ((({x, y} : Set W))ᶜ) (P[1]'(by omega)) v →
      v ∉ branchVertices H := by
    intro v hv hvb
    exact hsep (P[1]'(by omega)) (List.getElem_mem _)
      (hv.trans (branch_reachableIn_of_two hc3 hxb hyb hvb hzb hv.mem_right hzA))
  have hnbr : ∀ (j : ℕ) (hj : j + 2 < P.length),
      H.neighborSet (P[j + 1]'(by omega)) = {P[j]'(by omega), P[j + 2]'hj} := by
    intro j hj
    have hnb2 : (H.neighborSet (P[j + 1]'(by omega))).ncard ≤ 2 := by
      by_contra hc
      exact hnb _ (hrch j hj) (by rw [mem_branchVertices_iff]; omega)
    have hne : (P[j]'(by omega)) ≠ (P[j + 2]'hj) := by
      intro hc
      have := hnd.getElem_inj_iff.mp hc
      omega
    have hsubset : ({P[j]'(by omega), P[j + 2]'hj} : Set W) ⊆
        H.neighborSet (P[j + 1]'(by omega)) := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with h | h
      · rw [h]; exact (htP.2.2 j (by omega)).symm
      · rw [h]; exact htP.2.2 (j + 1) (by omega)
    have hcard : ({P[j]'(by omega), P[j + 2]'hj} : Set W).ncard = 2 := Set.ncard_pair hne
    exact (Set.eq_of_subset_of_ncard_le hsubset (by omega) (Set.toFinite _)).symm
  refine ⟨hnbr, ?_, hnb⟩
  intro v hv
  have hcl : ∀ c ∈ {t : W | t ∈ P ∧ t ∈ ((({x, y} : Set W))ᶜ)},
      ∀ t ∈ ((({x, y} : Set W))ᶜ), H.Adj c t →
        t ∈ {t : W | t ∈ P ∧ t ∈ ((({x, y} : Set W))ᶜ)} := by
    rintro c ⟨hcP, hcA⟩ t htA hadj
    obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hcP
    have hi0 : i ≠ 0 := by
      intro h
      refine hcA (Or.inl ?_)
      rw [← hic, ← hx]
      exact getElem_eq_of_index_eq P h hi (by omega)
    have hil : i ≠ P.length - 1 := by
      intro h
      refine hcA (Or.inr ?_)
      rw [Set.mem_singleton_iff, ← hic, ← hy]
      exact getElem_eq_of_index_eq P h hi (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj2 : j + 2 < P.length := by omega
    have hmem : t ∈ H.neighborSet (P[j + 1]'(by omega)) := by
      have heq : (P[j + 1]'(by omega)) = c := by
        rw [← hic]
        exact getElem_eq_of_index_eq P hj.symm (by omega) hi
      rw [heq]; exact hadj
    rw [hnbr j hj2] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    refine ⟨?_, htA⟩
    rcases hmem with h | h
    · rw [h]; exact List.getElem_mem _
    · rw [h]; exact List.getElem_mem _
  have hP1mem : (P[1]'(by omega)) ∈ {t : W | t ∈ P ∧ t ∈ ((({x, y} : Set W))ᶜ)} :=
    ⟨List.getElem_mem _, hintX _ h1int⟩
  exact (reachableIn_closed hcl hP1mem hv).1

/-- Any edge between two vertices of a track with degree-two interior and nonadjacent ends joins
consecutive positions. -/
private theorem consec_of_interior_neighbors {H : SimpleGraph W} {R : List W} (hR3 : 3 ≤ R.length)
    (htR : IsTrackList H R)
    (hnbrR : ∀ (j : ℕ) (hj : j + 2 < R.length),
      H.neighborSet (R[j + 1]'(by omega)) = {R[j]'(by omega), R[j + 2]'hj})
    (hnadjR : ¬ H.Adj (R[0]'(by omega)) (R[R.length - 1]'(by omega)))
    {i k : ℕ} (hi : i < R.length) (hk : k < R.length)
    (hadj : H.Adj (R[i]'hi) (R[k]'hk)) : k = i + 1 ∨ i = k + 1 := by
  have hint : ∀ (a b : ℕ) (ha : a < R.length) (hb : b < R.length), 0 < a → a + 1 < R.length →
      H.Adj (R[a]'ha) (R[b]'hb) → (b + 1 = a ∨ b = a + 1) := by
    intro a b ha hb h0 h1 hab
    obtain ⟨j, hja⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    have hj2 : j + 2 < R.length := by omega
    have hmem : (R[b]'hb) ∈ H.neighborSet (R[j + 1]'(by omega)) := by
      have heq : (R[j + 1]'(by omega)) = (R[a]'ha) :=
        getElem_eq_of_index_eq R hja.symm (by omega) ha
      rw [heq]; exact hab
    rw [hnbrR j hj2] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · left; have := htR.2.1.getElem_inj_iff.mp h; omega
    · right; have := htR.2.1.getElem_inj_iff.mp h; omega
  by_cases hia : 0 < i ∧ i + 1 < R.length
  · rcases hint i k hi hk hia.1 hia.2 hadj with h | h
    · right; omega
    · left; omega
  · by_cases hkb : 0 < k ∧ k + 1 < R.length
    · rcases hint k i hk hi hkb.1 hkb.2 hadj.symm with h | h
      · left; omega
      · right; omega
    · exfalso
      have hik : i ≠ k := fun h =>
        H.irrefl (v := R[i]'hi) (getElem_eq_of_index_eq R h.symm hk hi ▸ hadj)
      refine hnadjR ?_
      have hi' : i = 0 ∨ i = R.length - 1 := by omega
      have hk' : k = 0 ∨ k = R.length - 1 := by omega
      rcases hi' with h1 | h1 <;> rcases hk' with h2 | h2
      · exact absurd (by omega : i = k) hik
      · have g5 := getElem_eq_of_index_eq R h1 hi (by omega : 0 < R.length)
        have g6 := getElem_eq_of_index_eq R h2 hk (by omega : R.length - 1 < R.length)
        rw [g5, g6] at hadj; exact hadj
      · have g5 := getElem_eq_of_index_eq R h1 hi (by omega : R.length - 1 < R.length)
        have g6 := getElem_eq_of_index_eq R h2 hk (by omega : 0 < R.length)
        rw [g5, g6] at hadj; exact hadj.symm
      · exact absurd (by omega : i = k) hik

/-- Every vertex on a track of length at least three is one of its ends or an interior vertex. -/
private lemma mem_ends_or_interior_of_mem_track {R : List W} {a b t : W}
    (hR : 3 ≤ R.length) (ha : R[0] = a) (hb : R[R.length - 1] = b) (ht : t ∈ R) :
    t = a ∨ t = b ∨ ∃ (j : ℕ) (hj : j + 2 < R.length), (R[j + 1]'(by omega)) = t := by
  obtain ⟨i, hi, hit⟩ := List.getElem_of_mem ht
  by_cases h0 : i = 0
  · left; rw [← hit, ← ha]; exact getElem_eq_of_index_eq R h0 hi (by omega)
  · by_cases hl : i = R.length - 1
    · right; left; rw [← hit, ← hb]; exact getElem_eq_of_index_eq R hl hi (by omega)
    · right; right; refine ⟨i - 1, by omega, ?_⟩
      rw [← hit]; exact getElem_eq_of_index_eq R (by omega) (by omega) hi

/-- An interior vertex of a track belongs to the track and differs from both ends. -/
private lemma mem_trackInterior_spec {H : SimpleGraph W} {R : List W} {a b t : W}
    (hR : 3 ≤ R.length) (htR : IsTrackList H R) (ha : R[0] = a) (hb : R[R.length - 1] = b)
    (ht : t ∈ trackInterior R) : t ∈ R ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨j, hj, hjt⟩ := (mem_trackInterior_iff R t).mp ht
  refine ⟨by rw [← hjt]; exact List.getElem_mem _, ?_, ?_⟩
  · rw [← hjt, ← ha]; intro hc; have := htR.nodup.getElem_inj_iff.mp hc; omega
  · rw [← hjt, ← hb]; intro hc; have := htR.nodup.getElem_inj_iff.mp hc; omega

/-- Two adjacent vertices form a length-one track between them. -/
private lemma isTrackFrom_pair {H : SimpleGraph W} {a b : W} (hab : H.Adj a b) :
    IsTrackFrom H [a, b] a b := by
  refine ⟨⟨by simp, by simp [hab.ne], ?_⟩, by simp, by simp⟩
  intro i hi
  have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  subst hi0; exact hab

/-- Two adjacent vertices of a track with consecutive indices form a track edge. -/
private lemma mem_trackEdges_of_consec {H : SimpleGraph W} {R : List W} {a b : W}
    (ha : a ∈ R) (hb : b ∈ R) (hab : H.Adj a b)
    (hconsec : ∀ (i k : ℕ) (hi : i < R.length) (hk : k < R.length),
      H.Adj (R[i]'hi) (R[k]'hk) → (k = i + 1 ∨ i = k + 1)) :
    s(a, b) ∈ trackEdges R := by
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
  rcases hconsec i k hi hk (by rw [hia, hkb]; exact hab) with h | h
  · have hb' := (getElem_eq_of_index_eq R h hk (by omega : i + 1 < R.length)).symm.trans hkb
    exact ⟨i, by omega, by rw [← hia, ← hb']⟩
  · have ha' := (getElem_eq_of_index_eq R h hi (by omega : k + 1 < R.length)).symm.trans hia
    exact ⟨k, by omega, by rw [← ha', ← hkb]; exact Sym2.eq_swap⟩

/-- The four branch-vertices of a `K₄`-subdivision given by two tracks. -/
private def k4Vert (x y z w : W) : Fin 4 → W
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => w

/-- The six tracks of a `K₄`-subdivision built from `P`, `Q`, and the four cross edges. -/
private def k4Track (P Q : List W) (x y z w : W) (i j : Fin 4) : List W :=
  match i, j with
  | 0, 1 => P
  | 1, 0 => P.reverse
  | 2, 3 => Q
  | 3, 2 => Q.reverse
  | i, j => [k4Vert x y z w i, k4Vert x y z w j]

/-- Every element of `Fin 4` is one of `0, 1, 2, 3`. -/
private lemma fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- Distinct ends make `k4Vert` injective. -/
private lemma k4Vert_injective {x y z w : W}
    (dxy : x ≠ y) (dxz : x ≠ z) (dxw : x ≠ w) (dyz : y ≠ z) (dyw : y ≠ w) (dzw : z ≠ w) :
    Function.Injective (k4Vert x y z w) := by
  intro u v h
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    simp only [k4Vert] at h <;>
    first
      | rfl | exact absurd h dxy | exact absurd h dxz | exact absurd h dxw
      | exact absurd h dyz | exact absurd h dyw | exact absurd h dzw
      | exact absurd h.symm dxy | exact absurd h.symm dxz | exact absurd h.symm dxw
      | exact absurd h.symm dyz | exact absurd h.symm dyw | exact absurd h.symm dzw

/-- Each pair of distinct indices maps under `k4Track` to a track between the corresponding ends. -/
private lemma isTrackFrom_k4Track {H : SimpleGraph W} {P Q : List W} {x y z w : W}
    (hPtrack : IsTrackFrom H P x y) (hQtrack : IsTrackFrom H Q z w)
    (e1 : H.Adj x z) (e2 : H.Adj x w) (e3 : H.Adj y z) (e4 : H.Adj y w)
    {u v : Fin 4} (huv : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    IsTrackFrom H (k4Track P Q x y z w u v) (k4Vert x y z w u) (k4Vert x y z w v) := by
  have hne : u ≠ v := huv
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | exact hPtrack | exact isTrackFrom_reverse hPtrack
      | exact hQtrack | exact isTrackFrom_reverse hQtrack
      | exact isTrackFrom_pair e1 | exact isTrackFrom_pair e2
      | exact isTrackFrom_pair e3 | exact isTrackFrom_pair e4
      | exact isTrackFrom_pair e1.symm | exact isTrackFrom_pair e2.symm
      | exact isTrackFrom_pair e3.symm | exact isTrackFrom_pair e4.symm

/-- An interior vertex of a `k4Track` avoids every vertex of any other `k4Track` and every
branch-vertex. -/
private lemma k4Track_interior_disjoint {H : SimpleGraph W} {P Q : List W} {x y z w : W}
    (hP : 3 ≤ P.length) (hQ : 3 ≤ Q.length)
    (htP : IsTrackList H P) (htQ : IsTrackList H Q) (hdisj : ∀ t ∈ P, t ∉ Q)
    (hx : P[0] = x) (hy : P[P.length - 1] = y) (hz : Q[0] = z) (hw : Q[Q.length - 1] = w) :
    (∀ u v u' v' : Fin 4, s(u, v) ≠ s(u', v') →
      ∀ t ∈ trackInterior (k4Track P Q x y z w u v), t ∉ k4Track P Q x y z w u' v') ∧
    (∀ u v : Fin 4, ∀ t ∈ trackInterior (k4Track P Q x y z w u v),
      t ∉ Set.range (k4Vert x y z w)) := by
  have hxP : x ∈ P := hx ▸ List.getElem_mem _
  have hyP : y ∈ P := hy ▸ List.getElem_mem _
  have hzQ : z ∈ Q := hz ▸ List.getElem_mem _
  have hwQ : w ∈ Q := hw ▸ List.getElem_mem _
  have hPintι : ∀ t ∈ trackInterior P, ∀ i : Fin 4, t ≠ k4Vert x y z w i := by
    intro t ht i
    obtain ⟨htP', htx, hty⟩ := mem_trackInterior_spec hP htP hx hy ht
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact htx
    · exact hty
    · intro hc; exact hdisj t htP' (by rw [hc]; exact hzQ)
    · intro hc; exact hdisj t htP' (by rw [hc]; exact hwQ)
  have hQintι : ∀ t ∈ trackInterior Q, ∀ i : Fin 4, t ≠ k4Vert x y z w i := by
    intro t ht i
    obtain ⟨htQ', htz, htw⟩ := mem_trackInterior_spec hQ htQ hz hw ht
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · intro hc; dsimp only [k4Vert] at hc; exact hdisj x hxP (hc ▸ htQ')
    · intro hc; dsimp only [k4Vert] at hc; exact hdisj y hyP (hc ▸ htQ')
    · exact htz
    · exact htw
  have hPnotmem : ∀ u' v' : Fin 4, s((0 : Fin 4), 1) ≠ s(u', v') →
      ∀ t ∈ trackInterior P, t ∉ k4Track P Q x y z w u' v' := by
    intro u' v' hne t ht
    obtain ⟨htP', -, -⟩ := mem_trackInterior_spec hP htP hx hy ht
    rcases fin4_cases u' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v' with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, List.mem_reverse] <;>
      first
        | exact absurd rfl hne | exact absurd Sym2.eq_swap hne
        | exact hdisj t htP'
        | (intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
           rcases hc with h | h <;> exact hPintι t ht _ h)
  have hQnotmem : ∀ u' v' : Fin 4, s((2 : Fin 4), 3) ≠ s(u', v') →
      ∀ t ∈ trackInterior Q, t ∉ k4Track P Q x y z w u' v' := by
    intro u' v' hne t ht
    obtain ⟨htQ', -, -⟩ := mem_trackInterior_spec hQ htQ hz hw ht
    rcases fin4_cases u' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v' with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, List.mem_reverse] <;>
      first
        | exact absurd rfl hne | exact absurd Sym2.eq_swap hne
        | exact fun hc => hdisj t hc htQ'
        | (intro hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
           rcases hc with h | h <;> exact hQintι t ht _ h)
  constructor
  · intro u v u' v' hne t ht
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, trackInterior_reverse, List.mem_reverse] at ht <;>
      first
        | exact hPnotmem u' v' hne t ht
        | exact hPnotmem u' v' (by rw [Sym2.eq_swap]; exact hne) t ht
        | exact hQnotmem u' v' hne t ht
        | exact hQnotmem u' v' (by rw [Sym2.eq_swap]; exact hne) t ht
        | exact absurd ht (by simp [trackInterior])
  · intro u v t ht ⟨i, hi⟩
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, trackInterior_reverse, List.mem_reverse] at ht <;>
      first
        | exact hPintι t ht i hi.symm
        | exact hQintι t ht i hi.symm
        | exact absurd ht (by simp [trackInterior])

/-- Every edge of `H` lies in one of the six tracks `k4Track P Q x y z w`. -/
private lemma edgeSet_eq_iUnion_k4Track {H : SimpleGraph W} {P Q : List W} {x y z w : W}
    (htrackall : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsTrackFrom H (k4Track P Q x y z w u v) (k4Vert x y z w u) (k4Vert x y z w v))
    (hcov : ∀ v : W, v ∈ P ∨ v ∈ Q)
    (hcross : ∀ a b : W, a ∈ P → b ∈ Q → H.Adj a b → (a = x ∨ a = y) ∧ (b = z ∨ b = w))
    (hconsecP : ∀ (i k : ℕ) (hi : i < P.length) (hk : k < P.length),
      H.Adj (P[i]'hi) (P[k]'hk) → (k = i + 1 ∨ i = k + 1))
    (hconsecQ : ∀ (i k : ℕ) (hi : i < Q.length) (hk : k < Q.length),
      H.Adj (Q[i]'hi) (Q[k]'hk) → (k = i + 1 ∨ i = k + 1)) :
    H.edgeSet = ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
      trackEdges (k4Track P Q x y z w u v) := by
  have hpairedge : ∀ a b : W, s(a, b) ∈ trackEdges [a, b] := fun _ _ => ⟨0, by simp, rfl⟩
  have hcrossEdge : ∀ {a b : W}, (a = x ∨ a = y) → (b = z ∨ b = w) →
      ∃ (u v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        s(a, b) ∈ trackEdges (k4Track P Q x y z w u v) := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact ⟨0, 2, by decide, hpairedge _ _⟩
    · exact ⟨0, 3, by decide, hpairedge _ _⟩
    · exact ⟨1, 2, by decide, hpairedge _ _⟩
    · exact ⟨1, 3, by decide, hpairedge _ _⟩
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro hab'
      have hab : H.Adj a b := hab'
      simp only [Set.mem_iUnion]
      rcases hcov a with haP | haQ
      · rcases hcov b with hbP | hbQ
        · exact ⟨0, 1, by decide, mem_trackEdges_of_consec haP hbP hab hconsecP⟩
        · obtain ⟨ha', hb'⟩ := hcross a b haP hbQ hab
          exact hcrossEdge ha' hb'
      · rcases hcov b with hbP | hbQ
        · obtain ⟨hb', ha'⟩ := hcross b a hbP haQ hab.symm
          obtain ⟨u, v, huv, hmem⟩ := hcrossEdge hb' ha'
          exact ⟨u, v, huv, Sym2.eq_swap ▸ hmem⟩
        · exact ⟨2, 3, by decide, mem_trackEdges_of_consec haQ hbQ hab hconsecQ⟩
    · intro he
      simp only [Set.mem_iUnion] at he
      obtain ⟨u, v, huv, i, hi, hEq⟩ := he
      rw [hEq]
      exact (htrackall u v huv).adj i hi

/-- Two disjoint tracks covering all vertices, with only consecutive internal edges and the four
end edges between them, form a `K₄`-subdivision of `H`. -/
private theorem isSubdivision_k4_of_two_tracks_cover {H : SimpleGraph W}
    {P Q : List W} (hP : 3 ≤ P.length) (hQ : 3 ≤ Q.length)
    (htP : IsTrackList H P) (htQ : IsTrackList H Q) (hdisj : ∀ t ∈ P, t ∉ Q)
    {x y z w : W} (hx : P[0] = x) (hy : P[P.length - 1] = y)
    (hz : Q[0] = z) (hw : Q[Q.length - 1] = w)
    (hPtrack : IsTrackFrom H P x y) (hQtrack : IsTrackFrom H Q z w)
    (e1 : H.Adj x z) (e2 : H.Adj x w) (e3 : H.Adj y z) (e4 : H.Adj y w)
    (hcov : ∀ v : W, v ∈ P ∨ v ∈ Q)
    (hcross : ∀ a b : W, a ∈ P → b ∈ Q → H.Adj a b → (a = x ∨ a = y) ∧ (b = z ∨ b = w))
    (hconsecP : ∀ (i k : ℕ) (hi : i < P.length) (hk : k < P.length),
      H.Adj (P[i]'hi) (P[k]'hk) → (k = i + 1 ∨ i = k + 1))
    (hconsecQ : ∀ (i k : ℕ) (hi : i < Q.length) (hk : k < Q.length),
      H.Adj (Q[i]'hi) (Q[k]'hk) → (k = i + 1 ∨ i = k + 1)) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H := by
  have hxP : x ∈ P := hx ▸ List.getElem_mem _
  have hyP : y ∈ P := hy ▸ List.getElem_mem _
  have hzQ : z ∈ Q := hz ▸ List.getElem_mem _
  have hwQ : w ∈ Q := hw ▸ List.getElem_mem _
  have dxy : x ≠ y := by
    rw [← hx, ← hy]; intro hc; have := htP.nodup.getElem_inj_iff.mp hc; omega
  have dzw : z ≠ w := by
    rw [← hz, ← hw]; intro hc; have := htQ.nodup.getElem_inj_iff.mp hc; omega
  have hinj := k4Vert_injective dxy (fun h => hdisj x hxP (h ▸ hzQ))
    (fun h => hdisj x hxP (h ▸ hwQ)) (fun h => hdisj y hyP (h ▸ hzQ))
    (fun h => hdisj y hyP (h ▸ hwQ)) dzw
  have htrackall : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsTrackFrom H (k4Track P Q x y z w u v) (k4Vert x y z w u) (k4Vert x y z w v) :=
    fun _ _ huv => isTrackFrom_k4Track hPtrack hQtrack e1 e2 e3 e4 huv
  obtain ⟨hdisjInt, hdisjVert⟩ := k4Track_interior_disjoint hP hQ htP htQ hdisj hx hy hz hw
  refine ⟨k4Vert x y z w, k4Track P Q x y z w, hinj, htrackall, ?_, ?_, ?_, ?_, ?_,
    edgeSet_eq_iUnion_k4Track htrackall hcov hcross hconsecP hconsecQ⟩
  · intro u v _
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, trackLength, List.length_reverse] <;>
      first | omega | simp
  · intro u v _
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      simp only [k4Track, List.reverse_reverse] <;> rfl
  · intro u v u' v' _ _ hne t ht
    exact hdisjInt u v u' v' hne t ht
  · intro u v _ t ht
    exact hdisjVert u v t ht
  · intro t
    rcases hcov t with htP' | htQ'
    · rcases mem_ends_or_interior_of_mem_track hP hx hy htP' with h | h | ⟨j, hj, hjt⟩
      · exact Or.inl ⟨0, h⟩
      · exact Or.inl ⟨1, h⟩
      · exact Or.inr ⟨0, 1, by decide,
          by rw [k4Track, ← hjt]; exact mem_trackInterior_getElem P j hj⟩
    · rcases mem_ends_or_interior_of_mem_track hQ hz hw htQ' with h | h | ⟨j, hj, hjt⟩
      · exact Or.inl ⟨2, h⟩
      · exact Or.inl ⟨3, h⟩
      · exact Or.inr ⟨2, 3, by decide,
          by rw [k4Track, ← hjt]; exact mem_trackInterior_getElem Q j hj⟩

/-! ### Building a `K₄` subdivision when there is no cross track -/

/-- A vertex with three pairwise distinct neighbours is a branch-vertex. -/
private lemma mem_branchVertices_of_three_adj [Finite W] {H : SimpleGraph W} (u a b c : W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : H.Adj u a) (hb : H.Adj u b) (hc : H.Adj u c) : u ∈ branchVertices H := by
  rw [mem_branchVertices_iff]
  have hsub : ({a, b, c} : Set W) ⊆ H.neighborSet u := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Set W).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  calc (3 : ℕ) = ({a, b, c} : Set W).ncard := hcard.symm
    _ ≤ (H.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- In a bipartite graph, the two ends of an odd-order track are non-adjacent. -/
private lemma not_adj_ends_of_odd_track {H : SimpleGraph W} {R : List W} {a b : W}
    (col : H.Coloring (Fin 2)) (hR : 3 ≤ R.length) (htR : IsTrackList H R) (hoR : Odd R.length)
    (ha : R[0] = a) (hb : R[R.length - 1] = b) : ¬ H.Adj a b := by
  intro hadj
  have h1 := track_color col htR (R.length - 1) (by omega) (by omega)
  rw [hb, ha] at h1
  have hodd : R.length % 2 = 1 := Nat.odd_iff.mp hoR
  have hb1 := (col a).isLt
  have hb2 := (col b).isLt
  exact col.valid hadj (Fin.val_injective (by omega))

/-- If every walk from `P` to `Q` uses one of the four end edges, then no vertex of `P` reaches
any vertex of `Q` after deleting the two ends of `P`. -/
private lemma not_reachableIn_of_no_cross {H : SimpleGraph W} {P Q : List W} {x y z w : W}
    (hkey : ∀ a b : W, a ∈ P → b ∈ Q → ∀ p : H.Walk a b,
      s(x, z) ∉ p.edges → s(x, w) ∉ p.edges → s(y, z) ∉ p.edges → s(y, w) ∉ p.edges → False)
    {a b : W} (ha : a ∈ P) (hb : b ∈ Q) : ¬ ReachableIn H ({x, y} : Set W)ᶜ a b := by
  intro hr
  obtain ⟨p, hp⟩ := walk_of_reachableIn hr
  have notedge : ∀ u v : W, u ∉ p.support → s(u, v) ∉ p.edges :=
    fun u v hu he => hu (p.fst_mem_support_of_mem_edges he)
  refine hkey a b ha hb p (notedge x z ?_) (notedge x w ?_) (notedge y z ?_) (notedge y w ?_)
  · exact fun hc => hp x hc (Or.inl rfl)
  · exact fun hc => hp x hc (Or.inl rfl)
  · exact fun hc => hp y hc (Or.inr rfl)
  · exact fun hc => hp y hc (Or.inr rfl)

/-- Every vertex of `H` lies on `P` or `Q` when no walk avoids the four end edges. -/
private lemma mem_track_or_mem_track_of_no_cross [Finite W] {H : SimpleGraph W} {P Q : List W}
    {x y z w : W} (hc3 : CyclicallyThreeConnected H)
    (hP : 3 ≤ P.length) (hQ : 3 ≤ Q.length) (htP : IsTrackList H P) (htQ : IsTrackList H Q)
    (hx : P[0] = x) (hy : P[P.length - 1] = y) (hz : Q[0] = z) (hw : Q[Q.length - 1] = w)
    (hxb : x ∈ branchVertices H) (hyb : y ∈ branchVertices H)
    (hzb : z ∈ branchVertices H) (hwb : w ∈ branchVertices H)
    (hzA : z ∈ ({x, y} : Set W)ᶜ) (hxB : x ∈ ({z, w} : Set W)ᶜ)
    (hinP : ∀ t, ReachableIn H ({x, y} : Set W)ᶜ (P[1]'(by omega)) t → t ∈ P)
    (hnbP : ∀ t, ReachableIn H ({x, y} : Set W)ᶜ (P[1]'(by omega)) t → t ∉ branchVertices H)
    (hinQ : ∀ t, ReachableIn H ({z, w} : Set W)ᶜ (Q[1]'(by omega)) t → t ∈ Q)
    (hnbQ : ∀ t, ReachableIn H ({z, w} : Set W)ᶜ (Q[1]'(by omega)) t → t ∉ branchVertices H)
    (hkey : ∀ a b : W, a ∈ P → b ∈ Q → ∀ p : H.Walk a b,
      s(x, z) ∉ p.edges → s(x, w) ∉ p.edges → s(y, z) ∉ p.edges → s(y, w) ∉ p.edges → False)
    (v : W) : v ∈ P ∨ v ∈ Q := by
  have hxP : x ∈ P := hx ▸ List.getElem_mem _
  have hyP : y ∈ P := hy ▸ List.getElem_mem _
  have hzQ : z ∈ Q := hz ▸ List.getElem_mem _
  have hwQ : w ∈ Q := hw ▸ List.getElem_mem _
  have hP1A : (P[1]'(by omega)) ∈ ({x, y} : Set W)ᶜ := by
    rintro (h | h)
    · rw [← hx] at h; have := htP.nodup.getElem_inj_iff.mp h; omega
    · rw [← hy] at h; have := htP.nodup.getElem_inj_iff.mp h; omega
  have hQ1B : (Q[1]'(by omega)) ∈ ({z, w} : Set W)ᶜ := by
    rintro (h | h)
    · rw [← hz] at h; have := htQ.nodup.getElem_inj_iff.mp h; omega
    · rw [← hw] at h; have := htQ.nodup.getElem_inj_iff.mp h; omega
  by_contra hbad
  push Not at hbad
  obtain ⟨hvP, hvQ⟩ := hbad
  have hvA : v ∈ ({x, y} : Set W)ᶜ := by rintro (rfl | rfl) <;> exact hvP (by assumption)
  have hvB : v ∈ ({z, w} : Set W)ᶜ := by rintro (rfl | rfl) <;> exact hvQ (by assumption)
  by_cases hCbr : ∃ u : W, ReachableIn H ({x, y} : Set W)ᶜ v u ∧ u ∈ branchVertices H
  · by_cases hDbr : ∃ u : W, ReachableIn H ({z, w} : Set W)ᶜ v u ∧ u ∈ branchVertices H
    · obtain ⟨u, hu, hub⟩ := hCbr
      obtain ⟨u', hu', hub'⟩ := hDbr
      have hvz : ReachableIn H ({x, y} : Set W)ᶜ v z :=
        hu.trans (branch_reachableIn_of_two hc3 hxb hyb hub hzb hu.mem_right hzA)
      have hvx : ReachableIn H ({z, w} : Set W)ᶜ v x :=
        hu'.trans (branch_reachableIn_of_two hc3 hzb hwb hub' hxb hu'.mem_right hxB)
      obtain ⟨p₂, hp₂⟩ := walk_of_reachableIn hvz
      obtain ⟨p₁, hp₁⟩ := walk_of_reachableIn hvx
      have hpp : ∀ e ∈ (p₁.reverse.append p₂).edges, e ∈ p₁.edges ∨ e ∈ p₂.edges := by
        intro e he
        rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse] at he
        exact (List.mem_append.mp he).imp List.mem_reverse.mp id
      refine hkey x z hxP hzQ (p₁.reverse.append p₂) ?_ ?_ ?_ ?_
      · intro he; rcases hpp _ he with h | h
        · exact hp₁ z (p₁.snd_mem_support_of_mem_edges h) (Or.inl rfl)
        · exact hp₂ x (p₂.fst_mem_support_of_mem_edges h) (Or.inl rfl)
      · intro he; rcases hpp _ he with h | h
        · exact hp₁ w (p₁.snd_mem_support_of_mem_edges h) (Or.inr rfl)
        · exact hp₂ x (p₂.fst_mem_support_of_mem_edges h) (Or.inl rfl)
      · intro he; rcases hpp _ he with h | h
        · exact hp₁ z (p₁.snd_mem_support_of_mem_edges h) (Or.inl rfl)
        · exact hp₂ y (p₂.fst_mem_support_of_mem_edges h) (Or.inr rfl)
      · intro he; rcases hpp _ he with h | h
        · exact hp₁ w (p₁.snd_mem_support_of_mem_edges h) (Or.inr rfl)
        · exact hp₂ y (p₂.fst_mem_support_of_mem_edges h) (Or.inr rfl)
    · push Not at hDbr
      refine no_two_branchless hc3 hzb hwb
        (C := {t | ReachableIn H ({z, w} : Set W)ᶜ (Q[1]'(by omega)) t})
        (D := {t | ReachableIn H ({z, w} : Set W)ᶜ v t})
        (fun _ hc _ ht hadj => hc.trans (ReachableIn.of_adj hc.mem_right ht hadj))
        (fun _ hc _ ht hadj => hc.trans (ReachableIn.of_adj hc.mem_right ht hadj))
        hnbQ (fun c hc => hDbr c hc) ⟨_, ReachableIn.refl hQ1B⟩ ⟨v, ReachableIn.refl hvB⟩ ?_
      intro c hc hcD; exact hvQ (hinQ v (hc.trans hcD.symm))
  · push Not at hCbr
    refine no_two_branchless hc3 hxb hyb
      (C := {t | ReachableIn H ({x, y} : Set W)ᶜ (P[1]'(by omega)) t})
      (D := {t | ReachableIn H ({x, y} : Set W)ᶜ v t})
      (fun _ hc _ ht hadj => hc.trans (ReachableIn.of_adj hc.mem_right ht hadj))
      (fun _ hc _ ht hadj => hc.trans (ReachableIn.of_adj hc.mem_right ht hadj))
      hnbP (fun c hc => hCbr c hc) ⟨_, ReachableIn.refl hP1A⟩ ⟨v, ReachableIn.refl hvA⟩ ?_
    intro c hc hcD; exact hvP (hinP v (hc.trans hcD.symm))

/-- A vertex on a track `R` with an adjacent vertex outside `R` must be an end of `R` once all
interior vertices of `R` have only their track neighbours. -/
private lemma eq_end_of_adj_not_mem_track {H : SimpleGraph W} {R : List W} {a b u v : W}
    (hR : 3 ≤ R.length) (ha : R[0] = a) (hb : R[R.length - 1] = b)
    (hnbr : ∀ (j : ℕ) (hj : j + 2 < R.length),
      H.neighborSet (R[j + 1]'(by omega)) = {R[j]'(by omega), R[j + 2]'hj})
    (hu : u ∈ R) (hv : v ∉ R) (hadj : H.Adj u v) : u = a ∨ u = b := by
  rcases mem_ends_or_interior_of_mem_track hR ha hb hu with h | h | ⟨j, hj, hju⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hmem : v ∈ H.neighborSet (R[j + 1]'(by omega)) := hju ▸ hadj
    rw [hnbr j hj] at hmem
    rcases hmem with rfl | rfl <;> exact hv (List.getElem_mem _)

/-- Let `H` be bipartite and cyclically 3-connected, and let `P` and `Q` be disjoint tracks with an
odd number of vertices, at least three each, joined by the four edges between their ends. If every
track from `P` to `Q` uses one of these four edges, then `H` is a subdivision of `K₄`. -/
theorem isSubdivision_k4_of_no_cross_track [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H)
    (P Q : List W) (hP : 3 ≤ P.length) (hQ : 3 ≤ Q.length)
    (htP : IsTrackList H P) (htQ : IsTrackList H Q) (hdisj : ∀ t ∈ P, t ∉ Q)
    (hoP : Odd P.length) (hoQ : Odd Q.length)
    (e1 : H.Adj P[0] Q[0]) (e2 : H.Adj P[0] Q[Q.length - 1])
    (e3 : H.Adj P[P.length - 1] Q[0]) (e4 : H.Adj P[P.length - 1] Q[Q.length - 1])
    (hno : ∀ (R : List W) (a b : W), IsTrackFrom H R a b → a ∈ P → b ∈ Q →
      s(P[0], Q[0]) ∈ trackEdges R ∨ s(P[0], Q[Q.length - 1]) ∈ trackEdges R ∨
      s(P[P.length - 1], Q[0]) ∈ trackEdges R ∨
      s(P[P.length - 1], Q[Q.length - 1]) ∈ trackEdges R) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H := by
  classical
  obtain ⟨x, y, z, w, hx, hy, hz, hw⟩ : ∃ x y z w : W,
      P[0] = x ∧ P[P.length - 1] = y ∧ Q[0] = z ∧ Q[Q.length - 1] = w :=
    ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  simp only [hx, hy, hz, hw] at e1 e2 e3 e4 hno
  have hxP : x ∈ P := hx ▸ List.getElem_mem _
  have hyP : y ∈ P := hy ▸ List.getElem_mem _
  have hzQ : z ∈ Q := hz ▸ List.getElem_mem _
  have hwQ : w ∈ Q := hw ▸ List.getElem_mem _
  have dxy : x ≠ y := by
    rw [← hx, ← hy]; intro hc; have := htP.nodup.getElem_inj_iff.mp hc; omega
  have dzw : z ≠ w := by
    rw [← hz, ← hw]; intro hc; have := htQ.nodup.getElem_inj_iff.mp hc; omega
  have hPtrack : IsTrackFrom H P x y := ⟨htP,
    by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < P.length), hx],
    by rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : P.length - 1 < P.length), hy]⟩
  have hQtrack : IsTrackFrom H Q z w := ⟨htQ,
    by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < Q.length), hz],
    by rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : Q.length - 1 < Q.length), hw]⟩
  have hP1 : (P[1]'(by omega)) ∈ P := List.getElem_mem _
  have hPm2 : (P[P.length - 2]'(by omega)) ∈ P := List.getElem_mem _
  have hQ1 : (Q[1]'(by omega)) ∈ Q := List.getElem_mem _
  have hQm2 : (Q[Q.length - 2]'(by omega)) ∈ Q := List.getElem_mem _
  have hxb : x ∈ branchVertices H := mem_branchVertices_of_three_adj x (P[1]'(by omega)) z w
    (fun h => hdisj _ hP1 (h ▸ hzQ)) (fun h => hdisj _ hP1 (h ▸ hwQ))
    dzw (hx ▸ htP.adj 0 (by omega)) e1 e2
  have hyb : y ∈ branchVertices H := by
    refine mem_branchVertices_of_three_adj y (P[P.length - 2]'(by omega)) z w
      (fun h => hdisj _ hPm2 (h ▸ hzQ)) (fun h => hdisj _ hPm2 (h ▸ hwQ)) dzw ?_ e3 e4
    have hh := htP.adj (P.length - 2) (by omega)
    rw [getElem_eq_of_index_eq P (by omega : P.length - 2 + 1 = P.length - 1) (by omega) (by omega),
      hy] at hh
    exact hh.symm
  have hzb : z ∈ branchVertices H := mem_branchVertices_of_three_adj z (Q[1]'(by omega)) x y
    (fun h => hdisj x hxP (h ▸ hQ1)) (fun h => hdisj y hyP (h ▸ hQ1))
    dxy (hz ▸ htQ.adj 0 (by omega)) e1.symm e3.symm
  have hwb : w ∈ branchVertices H := by
    refine mem_branchVertices_of_three_adj w (Q[Q.length - 2]'(by omega)) x y
      (fun h => hdisj x hxP (h ▸ hQm2)) (fun h => hdisj y hyP (h ▸ hQm2)) dxy ?_ e2.symm e4.symm
    have hh := htQ.adj (Q.length - 2) (by omega)
    rw [getElem_eq_of_index_eq Q (by omega : Q.length - 2 + 1 = Q.length - 1) (by omega) (by omega),
      hw] at hh
    exact hh.symm
  obtain ⟨col⟩ := hbip
  have hnadjP : ¬ H.Adj x y := not_adj_ends_of_odd_track col hP htP hoP hx hy
  have hnadjQ : ¬ H.Adj z w := not_adj_ends_of_odd_track col hQ htQ hoQ hz hw
  have hkey : ∀ a b : W, a ∈ P → b ∈ Q → ∀ p : H.Walk a b,
      s(x, z) ∉ p.edges → s(x, w) ∉ p.edges → s(y, z) ∉ p.edges → s(y, w) ∉ p.edges → False := by
    intro a b ha hb p h1 h2 h3 h4
    obtain ⟨R, hR, -, hRe⟩ := exists_track_of_walk p
    rcases hno R a b hR ha hb with h | h | h | h
    · exact h1 (hRe _ h)
    · exact h2 (hRe _ h)
    · exact h3 (hRe _ h)
    · exact h4 (hRe _ h)
  have hkey' : ∀ a b : W, a ∈ Q → b ∈ P → ∀ p : H.Walk a b,
      s(z, x) ∉ p.edges → s(z, y) ∉ p.edges → s(w, x) ∉ p.edges → s(w, y) ∉ p.edges → False := by
    intro a b ha hb p h1 h2 h3 h4
    have hrev : ∀ u v : W, s(v, u) ∉ p.edges → s(u, v) ∉ p.reverse.edges := by
      intro u v h he
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at he; exact h he
    exact hkey b a hb ha p.reverse (hrev _ _ h1) (hrev _ _ h3) (hrev _ _ h2) (hrev _ _ h4)
  obtain ⟨hnbrP, hinP, hnbP⟩ := interior_core hc3 hP htP hx hy hxb hyb hzb
    (fun h => hdisj z h hzQ) (fun t ht => not_reachableIn_of_no_cross hkey ht hzQ)
  obtain ⟨hnbrQ, hinQ, hnbQ⟩ := interior_core hc3 hQ htQ hz hw hzb hwb hxb (hdisj x hxP)
    (fun t ht => not_reachableIn_of_no_cross hkey' ht hxP)
  have hzA : z ∈ ({x, y} : Set W)ᶜ := by
    rintro (rfl | rfl)
    · exact hdisj z hxP hzQ
    · exact hdisj z hyP hzQ
  have hxB : x ∈ ({z, w} : Set W)ᶜ := by
    rintro (rfl | rfl)
    · exact hdisj x hxP hzQ
    · exact hdisj x hxP hwQ
  have hcov : ∀ v : W, v ∈ P ∨ v ∈ Q := mem_track_or_mem_track_of_no_cross hc3 hP hQ htP htQ
    hx hy hz hw hxb hyb hzb hwb hzA hxB hinP hnbP hinQ hnbQ hkey
  have hcross : ∀ a b : W, a ∈ P → b ∈ Q → H.Adj a b → (a = x ∨ a = y) ∧ (b = z ∨ b = w) :=
    fun a b ha hb hadj =>
      ⟨eq_end_of_adj_not_mem_track hP hx hy hnbrP ha (fun h => hdisj b h hb) hadj,
       eq_end_of_adj_not_mem_track hQ hz hw hnbrQ hb (hdisj a ha) hadj.symm⟩
  exact isSubdivision_k4_of_two_tracks_cover hP hQ htP htQ hdisj hx hy hz hw
    hPtrack hQtrack e1 e2 e3 e4 hcov hcross
    (fun _ _ hi hk hadj =>
      consec_of_interior_neighbors hP htP hnbrP (by rw [hx, hy]; exact hnadjP) hi hk hadj)
    (fun _ _ hi hk hadj =>
      consec_of_interior_neighbors hQ htQ hnbrQ (by rw [hz, hw]; exact hnadjQ) hi hk hadj)

end PaperLib.PerfectGraph
