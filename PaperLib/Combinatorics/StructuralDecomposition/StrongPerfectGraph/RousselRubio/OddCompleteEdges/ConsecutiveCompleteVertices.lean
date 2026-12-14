/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# An interval with two complete vertices

Take an interval of the path whose ends see `x₁` and whose interior does not. With `x₁` it forms a
hole. The hole lemma shows that the interval has exactly two `W`-complete vertices, and they are
consecutive.

## Main results

* `FirstMissBlocks.x₁_not_complete`: `x₁` is not `W`-complete
* `two_consecutive_complete_vertices`: the two consecutive vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- The vertex `x₁` is not complete to `W`. -/
theorem FirstMissBlocks.x₁_not_complete (s : FirstMissBlocks c) : ¬ VertexComplete G s.x₁
    (FirstMissBlocks.missSet s) := by
  have hs := s.one_lt_length_qX
  have hqpath : IsPathList Gᶜ s.qX := by
    have hh := isPathList_take s.isAntipathFrom.isAntipathList (k := s.qX.length) (by omega)
    simpa only [List.take_left] using hh
  have h0 := getElem_zero_of_head? s.head?_qX_eq (by omega)
  have hadj := path_adj_succ hqpath (i := 0) hs
  rw [h0] at hadj
  have hne : s.qX[1]'hs ≠ s.x₁ := by
    intro he
    have := hqpath.nodup.getElem_inj_iff.mp (he.trans h0.symm)
    omega
  have hw : s.qX[1]'hs ∈ FirstMissBlocks.missSet s :=
    Or.inl ⟨(s.mem_qX_iff _).mp (List.getElem_mem hs), hne⟩
  intro hc
  exact ((SimpleGraph.compl_adj G _ _).mp hadj).2 (hc _ hw)

/-- Under the hypotheses of `two_consecutive_complete_vertices`, `p[d]` is not `W`-complete,
`s.x₁ :: T` is a hole disjoint from `W`, and `s.x₁ :: T` has the same `W`-complete edges as `T`. -/
private theorem hole_with_x₁_of_interval [Finite V] (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    {a d : ℕ} (had : a < d) (hd : d < c.core.p.length)
    (hxa : G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)))
    (hxd : G.Adj s.x₁ (c.core.p[d]'hd))
    (hno : ∀ k (hk : k < c.core.p.length), a < k → k < d → ¬ G.Adj s.x₁ (c.core.p[k]'hk))
    (hodd : Odd (listCompleteEdges G (FirstMissBlocks.missSet s)
      ((c.core.p.drop a).take (d - a + 1))).ncard) :
    let T := (c.core.p.drop a).take (d - a + 1)
    ¬ VertexComplete G (c.core.p[d]'hd) (FirstMissBlocks.missSet s) ∧
      IsHoleList G (s.x₁ :: T) ∧
      (∀ v ∈ s.x₁ :: T, v ∉ FirstMissBlocks.missSet s) ∧
      listCompleteEdges G (FirstMissBlocks.missSet s) (s.x₁ :: T) =
        listCompleteEdges G (FirstMissBlocks.missSet s) T := by
  classical
  intro T
  have hT := isPathFrom_slice c.core.isPathFrom.isPathList had hd
  have hTlen : T.length = d - a + 1 := length_slice c.core.p (by omega) hd
  have hTsub : ∀ v ∈ T, v ∈ c.core.p := fun v hv => List.drop_subset _ _ (List.take_subset _ _ hv)
  have hdnot : ¬ VertexComplete G (c.core.p[d]'hd) (FirstMissBlocks.missSet s) := by
    intro hc
    have he := (hfirst _ (List.getElem_mem hd)).mp
      (FirstMissBlocks.vertexComplete_X_of_missSet s hc hxd)
    have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hp0.symm)
    omega
  have hlong : a + 2 ≤ d := by
    have hpos : 0 < (listCompleteEdges G (FirstMissBlocks.missSet s) T).ncard := by
      dsimp only [T]; rw [Nat.odd_iff] at hodd; omega
    obtain ⟨e, u, hu, v, hv, he, hE⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    obtain ⟨i, hi, hai, hid, hiu⟩ := (mem_slice_iff c.core.p (by omega) hd).mp hu
    obtain ⟨j, hj, haj, hjd, hjv⟩ := (mem_slice_iff c.core.p (by omega) hd).mp hv
    have hin : i ≠ d := fun h => hdnot (by subst i; exact hiu ▸ hE.2.1)
    have hjn : j ≠ d := fun h => hdnot (by subst j; exact hjv ▸ hE.2.2)
    have hijn : i ≠ j := fun h => by subst j; rw [← hiu, ← hjv] at hE; exact G.irrefl hE.1
    omega
  have hxT : s.x₁ ∉ T := fun hm => FirstMissBlocks.x₁_notMem_path s (hTsub _ hm)
  have hxint : ∀ v ∈ interior T, ¬ G.Adj s.x₁ v := by
    intro v hv
    obtain ⟨k, hk, hak, hkd, hkv⟩ :=
      (mem_interior_slice_iff c.core.isPathFrom.isPathList had hd).mp hv
    exact hkv ▸ hno k hk hak hkd
  have hC : IsHoleList G (s.x₁ :: T) := isHoleList_of_path_add_vertex hT
    (by simp only [pathLength, hTlen]; omega) hxa hxd hxT hxint
  have hCout : ∀ v ∈ s.x₁ :: T, v ∉ FirstMissBlocks.missSet s := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact FirstMissBlocks.x₁_notMem_missSet s
    · exact FirstMissBlocks.notMem_missSet_of_mem_path s v (hTsub v hv)
  have hCE : listCompleteEdges G (FirstMissBlocks.missSet s) (s.x₁ :: T) =
      listCompleteEdges G (FirstMissBlocks.missSet s) T := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, he, hE⟩
      have huT : u ∈ T := (List.mem_cons.mp hu).resolve_left
        fun h => FirstMissBlocks.x₁_not_complete s (h ▸ hE.2.1)
      have hvT : v ∈ T := (List.mem_cons.mp hv).resolve_left
        fun h => FirstMissBlocks.x₁_not_complete s (h ▸ hE.2.2)
      exact ⟨u, huT, v, hvT, he, hE⟩
    · rintro ⟨u, hu, v, hv, he, hE⟩
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, he, hE⟩
  exact ⟨hdnot, hC, hCout, hCE⟩

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, let `a < d` be indices such that
`x₁` sees `p[a]` and `p[d]` but no vertex strictly between them, and the interval has an odd number
of `W`-complete edges. Then `d - a` is even, and the interval has exactly two `W`-complete vertices,
at consecutive indices. -/
theorem two_consecutive_complete_vertices [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (a d : ℕ) (had : a < d) (hd : d < c.core.p.length)
    (hxa : G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)))
    (hxd : G.Adj s.x₁ (c.core.p[d]'hd))
    (hno : ∀ k (hk : k < c.core.p.length), a < k → k < d → ¬ G.Adj s.x₁ (c.core.p[k]'hk))
    (hodd : Odd (listCompleteEdges G (FirstMissBlocks.missSet s) ((c.core.p.drop a).take (d - a +
        1))).ncard) :
    Even (d - a) ∧ ∃ i, ∃ hi : i + 1 < c.core.p.length,
      a ≤ i ∧ i + 1 < d ∧
      VertexComplete G (c.core.p[i]'(by omega)) (FirstMissBlocks.missSet s) ∧
      VertexComplete G (c.core.p[i + 1]'hi) (FirstMissBlocks.missSet s) ∧
      ∀ k (hk : k < c.core.p.length), a ≤ k → k ≤ d →
        VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) → k = i ∨ k = i + 1 := by
  classical
  let P := c.core.p
  let T := (P.drop a).take (d - a + 1)
  have hTlen : T.length = d - a + 1 := length_slice P (by omega) hd
  obtain ⟨hdnot, hC, hCout, hCE⟩ := hole_with_x₁_of_interval s hfirst had hd hxa hxd hno hodd
  have hB : IsBerge G := hG.isBerge
  have hpar : Even (d - a) := by
    have hh := hB.even_of_isHoleList hC
    rw [Nat.even_iff] at hh ⊢
    simp only [holeLength, List.length_cons] at hh
    dsimp only [T, P] at hTlen
    rw [hTlen] at hh
    omega
  refine ⟨hpar, ?_⟩
  rcases (completeEdge_parity G hB (FirstMissBlocks.missSet s)
    (FirstMissBlocks.anticonnectedSet_missSet s) (s.x₁ :: T) hCout).2 hC with heven |
      ⟨u, v, hpair, -, huv⟩
  · have heven' : Even (listCompleteEdges G (FirstMissBlocks.missSet s) (s.x₁ :: T)).ncard := heven
    rw [hCE] at heven'
    exact (Nat.not_odd_iff_even.mpr heven' hodd).elim
  · have hmem_pair : ∀ w ∈ ({u, v} : Set V),
        w ∈ s.x₁ :: T ∧ VertexComplete G w (FirstMissBlocks.missSet s) := fun w hw => by
      have : w ∈ {w | w ∈ s.x₁ :: T ∧ VertexComplete G w (FirstMissBlocks.missSet s)} := by
        rw [hpair]; exact hw
      exact this
    obtain ⟨hu1, hu2⟩ := hmem_pair u (Or.inl rfl)
    obtain ⟨hv1, hv2⟩ := hmem_pair v (Or.inr rfl)
    have huT : u ∈ T := (List.mem_cons.mp hu1).resolve_left
      fun h => FirstMissBlocks.x₁_not_complete s (h ▸ hu2)
    have hvT : v ∈ T := (List.mem_cons.mp hv1).resolve_left
      fun h => FirstMissBlocks.x₁_not_complete s (h ▸ hv2)
    obtain ⟨i, hi, hai, hid, hiu⟩ := (mem_slice_iff P (by omega) hd).mp huT
    obtain ⟨j, hj, haj, hjd, hjv⟩ := (mem_slice_iff P (by omega) hd).mp hvT
    have hiC : VertexComplete G (P[i]'hi) (FirstMissBlocks.missSet s) := hiu ▸ hu2
    have hjC : VertexComplete G (P[j]'hj) (FirstMissBlocks.missSet s) := hjv ▸ hv2
    have hin : i ≠ d := fun h => hdnot (by subst i; exact hiC)
    have hjn : j ≠ d := fun h => hdnot (by subst j; exact hjC)
    have honly : ∀ k (hk : k < P.length), a ≤ k → k ≤ d →
        VertexComplete G (P[k]'hk) (FirstMissBlocks.missSet s) → k = i ∨ k = j := by
      intro k hk hak hkd hc
      have hm : P[k]'hk ∈ ({u, v} : Set V) := by
        rw [← hpair]
        exact ⟨List.mem_cons_of_mem _ ((mem_slice_iff P (by omega) hd).mpr
          ⟨k, hk, hak, hkd, rfl⟩), hc⟩
      rcases hm with he | he
      · exact Or.inl (c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hiu.symm))
      · exact Or.inr (c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hjv.symm))
    have hadj : G.Adj (P[i]'hi) (P[j]'hj) := by rw [hiu, hjv]; exact huv
    rcases (c.core.isPathFrom.isPathList.adj_iff hi hj).mp hadj with hij | hji
    · subst j
      exact ⟨i, hj, hai, by omega, hiC, hjC, honly⟩
    · subst i
      exact ⟨j, hi, haj, by omega, hjC, hiC,
        fun k hk hak hkd hc => (honly k hk hak hkd hc).symm⟩

end PaperLib.PerfectGraph
