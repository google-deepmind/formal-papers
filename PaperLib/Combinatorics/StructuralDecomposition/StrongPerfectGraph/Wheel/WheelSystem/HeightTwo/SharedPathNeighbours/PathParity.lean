/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# Path extensions and parity

Nothing here is specific to the height-two theorem. These are small facts about lists, paths and
parity used in the step on shared path neighbours. They attach a vertex to an end of a path, take
tails of paths, and count complete edges by position.

## Main results

* `ncard_pathEdges`: count complete edges by position

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The tail of a path from position `i` is a path from its vertex at position `i` to its last
vertex. -/
theorem isPathFrom_drop_getElem {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    {i : ℕ} (hi : i + 1 < P.length) :
    IsPathFrom G (P.drop i) (P[i]'(by omega)) (P[P.length - 1]'(by omega)) := by
  have hsl := isPathFrom_slice hP (i := i) (j := P.length - 1) (by omega) (by omega)
  have he : (P.drop i).take (P.length - 1 - i + 1) = P.drop i := by
    refine List.take_of_length_le ?_
    simp only [List.length_drop]
    omega
  rwa [he] at hsl

/-- Every vertex of `P.drop i` is `P[k]` for some `k ≥ i`. -/
theorem mem_drop_index {P : List V} {i : ℕ} {w : V} (hw : w ∈ P.drop i) :
    ∃ k, ∃ hk : k < P.length, i ≤ k ∧ (P[k]'hk) = w := by
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
  have hik : i + k < P.length := by
    simp only [List.length_drop] at hk; omega
  exact ⟨i + k, hik, by omega, by simpa only [List.getElem_drop] using hkw⟩

/-- Two distinct nonadjacent vertices form an anticonnected set. -/
theorem anticonnectedSet_pair {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    AnticonnectedSet G ({u, v} : Set V) := by
  have he : ({u, v} : Set V) = {v} ∪ {u} := by rw [Set.union_singleton]
  rw [AnticonnectedSet, he]
  exact connectedSet_union_singleton
    (connectedSet_singleton Gᶜ v) ⟨v, rfl, ⟨hne, huv⟩⟩

/-- The head of a rotation, in `getElem?` form. -/
private theorem head?_rotate {H : List V} (hn : 0 < H.length) (k : ℕ) :
    (H.rotate k).head? = H[k % H.length]? := by
  rw [List.head?_eq_getElem?, List.getElem?_rotate hn, Nat.zero_add]

/-- A rotation of a duplicate-free list is determined by its first entry. -/
theorem rotate_index {H : List V} (hnd : H.Nodup) {k j : ℕ} (hj : j < H.length)
    (hhead : (H.rotate k).head? = some (H[j]'hj)) : H.rotate k = H.rotate j := by
  classical
  have hn : 0 < H.length := by omega
  rw [head?_rotate hn, List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hhead
  have he := hnd.getElem_inj_iff.mp (Option.some.inj hhead)
  rw [← List.rotate_mod H k, he]

/-- If the running count of `Y`-complete rim edges strictly increases from `a` to `b`, then there is
a `Y`-complete rim edge at some position `m` with `a ≤ m < b`. -/
theorem exists_cycEdge_of_cycCount_lt {G : SimpleGraph V} {Y : Set V} {C : List V}
    {a b : ℕ} (h : cycCount G Y C a < cycCount G Y C b) :
    ∃ m, a ≤ m ∧ m < b ∧ CycEdge G Y C m := by
  classical
  by_contra hcon
  push Not at hcon
  have hab : a < b := by
    by_contra hba
    have hm := cycCount_mono (G := G) (Y := Y) (C := C) (show b ≤ a by omega)
    omega
  have key : ∀ d : ℕ, a + d ≤ b →
      cycCount G Y C (a + d) = cycCount G Y C a := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ n ih =>
        intro hle
        rw [show a + (n + 1) = (a + n) + 1 by omega, cycCount_succ,
          ih (by omega), ite_eq_right (hcon (a + n) (by omega) (by omega))]
        omega
  have := key (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at this
  omega

/-- A vertex of an anticonnected set with at least two elements has a nonneighbour in
the set: otherwise it would be isolated in the complement, which is connected. -/
theorem exists_nonneighbour_of_anticonnected {G : SimpleGraph V} {Y : Set V}
    (hY : AnticonnectedSet G Y) {y : V} (hyY : y ∈ Y) (hne : (Y \ {y}).Nonempty) :
    ¬ VertexComplete G y (Y \ {y}) := by
  obtain ⟨w, hwY, hwy⟩ := hne
  obtain ⟨p⟩ := hY ⟨y, hyY⟩ ⟨w, hwY⟩
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (by
    intro he
    exact hwy (congrArg Subtype.val he).symm)
  have hadj' : Gᶜ.Adj y ((p.snd : ↥Y) : V) := p.adj_snd hnil
  intro hc
  have h2 : ((p.snd : ↥Y) : V) ∈ Y \ {y} := by
    refine ⟨(p.snd : ↥Y).property, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro he
    exact Gᶜ.irrefl (he ▸ hadj')
  exact ((SimpleGraph.compl_adj G _ _).mp hadj').2 (hc _ h2)

/-- For a path, the set of `Y`-complete edges and the set of positions that carry a `Y`-complete
edge have the same size. The map `i ↦ {Qᵢ, Qᵢ₊₁}` is a bijection between them. This lets results
that count edges be used together with counts by position. -/
theorem ncard_pathEdges {G : SimpleGraph V} {Y : Set V} {Q : List V} (hQ : IsPathList G Q) :
    {e : Sym2 V | ∃ u ∈ Q, ∃ v ∈ Q, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard
      = {i : ℕ | ∃ h : i + 1 < Q.length,
          EdgeComplete G Y (Q[i]'(by omega)) (Q[i + 1]'h)}.ncard := by
  classical
  obtain ⟨u₀, hu₀⟩ : ∃ u : V, u ∈ Q := ⟨Q.head hQ.1, List.head_mem _⟩
  have hgetD : ∀ (m : ℕ) (hm : m < Q.length), Q.getD m u₀ = Q[m]'hm :=
    fun m hm => List.getD_eq_getElem Q u₀ hm
  have himg : {e : Sym2 V | ∃ u ∈ Q, ∃ v ∈ Q, e = s(u, v) ∧ EdgeComplete G Y u v}
      = (fun m => s(Q.getD m u₀, Q.getD (m + 1) u₀)) ''
        {i : ℕ | ∃ h : i + 1 < Q.length,
          EdgeComplete G Y (Q[i]'(by omega)) (Q[i + 1]'h)} := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
      rcases (hQ.adj_iff ha hb).mp hE.1 with h | h
      · subst h
        refine ⟨a, ⟨hb, hE⟩, ?_⟩
        dsimp only
        rw [hgetD a (by omega), hgetD (a + 1) hb]
      · subst h
        refine ⟨b, ⟨ha, edgeComplete_symm hE⟩, ?_⟩
        dsimp only
        rw [hgetD b (by omega), hgetD (b + 1) ha, Sym2.eq_swap]
    · rintro ⟨m, ⟨hm, hE⟩, rfl⟩
      refine ⟨_, List.getElem_mem (by omega), _, List.getElem_mem hm, ?_, hE⟩
      dsimp only
      rw [hgetD m (by omega), hgetD (m + 1) hm]
  have hinj : Set.InjOn (fun m => s(Q.getD m u₀, Q.getD (m + 1) u₀))
      {i : ℕ | ∃ h : i + 1 < Q.length,
        EdgeComplete G Y (Q[i]'(by omega)) (Q[i + 1]'h)} := by
    rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
    have hab' : s(Q[a]'(show a < Q.length by omega), Q[a + 1]'ha)
        = s(Q[b]'(show b < Q.length by omega), Q[b + 1]'hb) := by
      rw [← hgetD a (by omega), ← hgetD (a + 1) ha, ← hgetD b (by omega), ← hgetD (b + 1) hb]
      exact hab
    rcases Sym2.eq_iff.mp hab' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hQ.2.1.getElem_inj_iff.mp h1
    · have i1 := hQ.2.1.getElem_inj_iff.mp h1
      have i2 := hQ.2.1.getElem_inj_iff.mp h2
      omega
  rw [himg, hinj.ncard_image]

private theorem even_cycCount_of_three_complete [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y : Set V} (hY : AnticonnectedSet G Y) (hC : IsHoleList G C)
    (hCY : ∀ w ∈ C, w ∉ Y) {a b c : V} (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hca : VertexComplete G a Y) (hcb : VertexComplete G b Y)
    (hcc : VertexComplete G c Y) :
    Even (cycCount G Y C C.length) := by
  classical
  rw [← ncard_yEdges_eq_cycCount hC]
  rcases (completeEdge_parity G hBerge Y hY C hCY).2 hC
    with h | ⟨u, v, hset, huv, -⟩
  · exact h
  · exfalso
    have hmem : ∀ w : V, w ∈ C → VertexComplete G w Y → w = u ∨ w = v := by
      intro w hwC hwY
      have hw' : w ∈ ({u, v} : Set V) := by rw [← hset]; exact ⟨hwC, hwY⟩
      simpa using hw'
    have hsub : ({a, b, c} : Set V) ⊆ ({u, v} : Set V) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact hmem _ haC hca
      · exact hmem _ hbC hcb
      · exact hmem _ hcC hcc
    have h3 : ({a, b, c} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _),
        Set.ncard_pair hbc]
    have h2 : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

end PaperLib.PerfectGraph
