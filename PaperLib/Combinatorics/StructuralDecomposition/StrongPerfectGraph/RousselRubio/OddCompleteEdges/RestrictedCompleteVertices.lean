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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.CleanPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.ConsecutiveCompleteVertices
import Mathlib.Tactic.TypeStar

/-!
# Few complete vertices on the path

In the first part of the parity argument, the `W`-complete vertices of the path are `p₁`, `p₂` and
possibly `p₄`.

## Main results

* `restricted_complete_vertices`: the complete vertices are at indices 0, 1 and 3

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Extending a path `R` in `P` whose only `x₁`-neighbour is its start `u` by `z :: s.x₁` yields an
induced path from `z` to `v`. -/
private theorem path_via_x (s : FirstMissBlocks c) {R : List V} {u v : V}
    (hR : IsPathFrom G R u v) (hsub : ∀ w ∈ R, w ∈ c.core.p)
    (hxu : G.Adj s.x₁ u) (hxonly : ∀ w ∈ R, w ≠ u → ¬ G.Adj s.x₁ w) :
    IsPathFrom G (z :: s.x₁ :: R) z v := by
  classical
  have hxR : s.x₁ ∉ R := fun hx => FirstMissBlocks.x₁_notMem_path s (hsub _ hx)
  have hzx : G.Adj z s.x₁ := c.vertexComplete_z s.x₁ (Or.inl (FirstMissBlocks.x₁_mem s))
  apply isPathFrom_cons (isPathFrom_cons hR hxu hxR hxonly) hzx
  · intro hz
    rcases List.mem_cons.mp hz with he | hz
    · exact hzx.ne he
    · exact c.core.z_notMem (hsub z hz)
  · intro w hw hne
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · exact c.core.vertexAnticomplete_z w (hsub w hw)

/-- Every interior vertex of `z :: s.x₁ :: R` is either `s.x₁` or a vertex of `R` other than `v`. -/
private theorem interior_cases (s : FirstMissBlocks c) {R : List V} {v w : V}
    (hQ : IsPathFrom G (z :: s.x₁ :: R) z v)
    (hw : w ∈ interior (z :: s.x₁ :: R)) :
    w = s.x₁ ∨ (w ∈ R ∧ w ≠ v) := by
  have hh := (mem_interior_iff_of_pathFrom hQ).mp hw
  rcases List.mem_cons.mp hh.1 with he | hw
  · exact (hh.2.1 he).elim
  · rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    · exact Or.inr ⟨hw, hh.2.2⟩

/-- If `v` is the only `W`-complete vertex on `R`, then `z :: s.x₁ :: R` has no `W`-complete
interior vertex. -/
private theorem clean_via_x (s : FirstMissBlocks c) {R : List V} {v : V}
    (hQ : IsPathFrom G (z :: s.x₁ :: R) z v)
    (honly : ∀ w ∈ R, VertexComplete G w (FirstMissBlocks.missSet s) → w = v) :
    ∀ w ∈ interior (z :: s.x₁ :: R), ¬ VertexComplete G w (FirstMissBlocks.missSet s) := by
  classical
  intro w hw hc
  rcases interior_cases s hQ hw with he | ⟨hwR, hne⟩
  · exact FirstMissBlocks.x₁_not_complete s (he ▸ hc)
  · exact hne (honly w hwR hc)

/-- Every vertex of `z :: s.x₁ :: R` lies outside `W`. -/
private theorem out_via_x (s : FirstMissBlocks c) {R : List V} (hsub : ∀ w ∈ R, w ∈
    c.core.p) :
    ∀ w ∈ z :: s.x₁ :: R, w ∉ FirstMissBlocks.missSet s := by
  classical
  intro w hw
  rcases List.mem_cons.mp hw with he | hw
  · intro hc
    have hz : z ∈ FirstMissBlocks.missSet s :=
      (congrArg (fun v => v ∈ FirstMissBlocks.missSet s) he).mp hc
    exact G.irrefl (FirstMissBlocks.vertexComplete_z_missSet s z hz)
  · rcases List.mem_cons.mp hw with he | hw
    · exact fun hc => FirstMissBlocks.x₁_notMem_missSet s (he ▸ hc)
    · exact FirstMissBlocks.notMem_missSet_of_mem_path s w (hsub w hw)

/-- The left sub-interval `p[a]-⋯-p[i]` extended by `z :: s.x₁` is clean for `W` and missed by
`p[i + 1]`, so `i - a + 2` is even. -/
private theorem even_left_interval_via_x [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    {a d i : ℕ} (had : a < d) (hd : d < c.core.p.length)
    (hxa : G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)))
    (hno : ∀ k (hk : k < c.core.p.length), a < k → k < d → ¬ G.Adj s.x₁ (c.core.p[k]'hk))
    (hi : i + 1 < c.core.p.length) (hai : a ≤ i) (hijd : i + 1 < d)
    (hiW : VertexComplete G (c.core.p[i]'(by omega)) (FirstMissBlocks.missSet s))
    (hjW : VertexComplete G (c.core.p[i + 1]'hi) (FirstMissBlocks.missSet s))
    (hlocal : ∀ k (hk : k < c.core.p.length), a ≤ k → k ≤ d →
      VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) → k = i ∨ k = i + 1) :
    Even (i - a + 2) := by
  classical
  let P := c.core.p
  have hplen : P.length = c.core.p.length := rfl
  let T := (P.drop a).take (i - a + 1)
  have hT : IsPathFrom G T (P[a]'(by omega)) (P[i]'(by omega)) :=
    ⟨isPathList_take (isPathList_drop c.core.isPathFrom.isPathList (by omega)) (by omega),
      head?_slice P hai (by omega), getLast?_slice P hai (by omega)⟩
  have hTsub : ∀ w ∈ T, w ∈ c.core.p := fun w hw => List.drop_subset _ _ (List.take_subset _ _ hw)
  have hTlen : T.length = i - a + 1 := length_slice P hai (by omega)
  have hTonly : ∀ w ∈ T, VertexComplete G w (FirstMissBlocks.missSet s) → w = P[i]'(by omega) := by
    intro w hw hc
    obtain ⟨k, hk, hak, hki, hkw⟩ := (mem_slice_iff P hai (by omega)).mp hw
    have hh := hlocal k hk hak (by omega) (hkw ▸ hc)
    have he : k = i := by omega
    subst k; exact hkw.symm
  have hxTonly : ∀ w ∈ T, w ≠ P[a]'(by omega) → ¬ G.Adj s.x₁ w := by
    intro w hw hne ha
    obtain ⟨k, hk, hak, hki, hkw⟩ := (mem_slice_iff P hai (by omega)).mp hw
    have hka : k ≠ a := fun he => hne (by subst k; exact hkw.symm)
    exact hno k hk (by omega) (by omega) (hkw ▸ ha)
  have hQT := path_via_x s hT hTsub hxa hxTonly
  have hQTlen : pathLength (z :: s.x₁ :: T) = i - a + 2 := by simp [pathLength, hTlen]
  have hantiT : ∀ w ∈ interior (z :: s.x₁ :: T), ¬ G.Adj (P[i + 1]'hi) w := by
    intro w hw ha
    rcases interior_cases s hQT hw with he | ⟨hwT, hwne⟩
    · exact hno (i + 1) hi (by omega) hijd (by simpa only [he] using ha.symm)
    · obtain ⟨k, hk, hak, hki, hkw⟩ := (mem_slice_iff P hai (by omega)).mp hwT
      have hkin : k ≠ i := fun he => hwne (by subst k; exact hkw.symm)
      have hadj : G.Adj (P[i + 1]'hi) (P[k]'hk) := hkw ▸ ha
      have := (c.core.isPathFrom.isPathList.adj_iff hi hk).mp hadj
      omega
  have hTeven := even_of_clean_path hG.isBerge (FirstMissBlocks.anticonnectedSet_missSet s) hQT
    (by rw [hQTlen]; omega) (out_via_x s hTsub) (FirstMissBlocks.vertexComplete_z_missSet s) hiW
    (clean_via_x s hQT hTonly) (P[i + 1]'hi) hjW hantiT
  rwa [hQTlen] at hTeven

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, suppose an interval of `P` between
two neighbours of `x₁` has exactly two consecutive `W`-complete vertices. Then `p₂` is `W`-complete,
and every `W`-complete vertex of `P` has index 0, 1 or 3. -/
theorem restricted_complete_vertices [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (a d : ℕ) (had : a < d) (hd : d < c.core.p.length)
    (hxa : G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)))
    (hxd : G.Adj s.x₁ (c.core.p[d]'hd))
    (hno : ∀ k (hk : k < c.core.p.length), a < k → k < d → ¬ G.Adj s.x₁ (c.core.p[k]'hk))
    (heven : Even (d - a)) (i : ℕ) (hi : i + 1 < c.core.p.length)
    (hai : a ≤ i) (hijd : i + 1 < d)
    (hiW : VertexComplete G (c.core.p[i]'(by omega)) (FirstMissBlocks.missSet s))
    (hjW : VertexComplete G (c.core.p[i + 1]'hi) (FirstMissBlocks.missSet s))
    (hlocal : ∀ k (hk : k < c.core.p.length), a ≤ k → k ≤ d →
      VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) → k = i ∨ k = i + 1) :
    ∃ h1 : 1 < c.core.p.length,
      VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s) ∧
      ∀ k (hk : k < c.core.p.length),
        VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) → k = 0 ∨ k = 1 ∨ k = 3 := by
  classical
  let P := c.core.p
  have hplen : P.length = c.core.p.length := rfl
  have hTeven := even_left_interval_via_x hG s had hd hxa hno hi hai hijd hiW hjW hlocal
  let R := ((P.drop (i + 1)).take (d - (i + 1) + 1)).reverse
  have hR : IsPathFrom G R (P[d]'hd) (P[i + 1]'hi) :=
    isPathFrom_reverse (isPathFrom_slice c.core.isPathFrom.isPathList hijd hd)
  have hRsub : ∀ w ∈ R, w ∈ c.core.p := fun w hw =>
    List.drop_subset _ _ (List.take_subset _ _ (List.mem_reverse.mp hw))
  have hRlen : R.length = d - (i + 1) + 1 := by
    rw [List.length_reverse]; exact length_slice P (by omega) hd
  have hRonly : ∀ w ∈ R, VertexComplete G w (FirstMissBlocks.missSet s) → w = P[i + 1]'hi := by
    intro w hw hc
    obtain ⟨k, hk, hik, hkd, hkw⟩ := (mem_slice_iff P (by omega) hd).mp (List.mem_reverse.mp hw)
    have hh := hlocal k hk (by omega) hkd (hkw ▸ hc)
    have he : k = i + 1 := by omega
    subst k; exact hkw.symm
  have hxRonly : ∀ w ∈ R, w ≠ P[d]'hd → ¬ G.Adj s.x₁ w := by
    intro w hw hne ha
    obtain ⟨k, hk, hik, hkd, hkw⟩ := (mem_slice_iff P (by omega) hd).mp (List.mem_reverse.mp hw)
    have hkn : k ≠ d := fun he => hne (by subst k; exact hkw.symm)
    exact hno k hk (by omega) (by omega) (hkw ▸ ha)
  have hQR := path_via_x s hR hRsub hxd hxRonly
  have hQRlen : pathLength (z :: s.x₁ :: R) = d - (i + 1) + 2 := by simp [pathLength, hRlen]
  have hRodd : Odd (pathLength (z :: s.x₁ :: R)) := by
    rw [Nat.odd_iff, hQRlen]; rw [Nat.even_iff] at hTeven heven; omega
  have hthree := pathLength_eq_three_of_odd_clean hG.1.1 (FirstMissBlocks.anticonnectedSet_missSet
      s) hQR
    (by rw [hQRlen]; omega) (out_via_x s hRsub) (FirstMissBlocks.vertexComplete_z_missSet s) hjW
    (clean_via_x s hQR hRonly) hRodd
  have hdi : d = i + 2 := by rw [hQRlen] at hthree; omega
  have hcover : ∀ w, VertexComplete G w (FirstMissBlocks.missSet s) →
      G.Adj w s.x₁ ∨ G.Adj w (P[d]'hd) := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := exists_interior_adj_of_vertexComplete G hG.isBerge
      (FirstMissBlocks.missSet s) (FirstMissBlocks.anticonnectedSet_missSet s) (z :: s.x₁ :: R) z
      (P[i + 1]'hi) hQR (out_via_x s hRsub) hRodd (FirstMissBlocks.vertexComplete_z_missSet s) hjW
      (no_completeEdge_of_clean hQR (by rw [hQRlen]; omega) (clean_via_x s hQR hRonly)) w hw
    rcases interior_cases s hQR hv with he | ⟨hvR, hvne⟩
    · exact Or.inl (he ▸ hwv)
    · obtain ⟨k, hk, hik, hkd, hkv⟩ := (mem_slice_iff P (by omega) hd).mp (List.mem_reverse.mp hvR)
      have hkin : k ≠ i + 1 := fun he => hvne (by subst k; exact hkv.symm)
      have hkd' : k = d := by omega
      subst k; exact Or.inr (hkv ▸ hwv)
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hzero : ∀ k (hk : k < P.length), VertexComplete G (P[k]'hk) (FirstMissBlocks.missSet s) →
      G.Adj (P[k]'hk) s.x₁ → k = 0 := fun k hk hc ha =>
    c.core.isPathFrom.nodup.getElem_inj_iff.mp (((hfirst _ (List.getElem_mem hk)).mp
      (FirstMissBlocks.vertexComplete_X_of_missSet s hc ha.symm)).trans hp0.symm)
  have hi0 : i = 0 := by
    rcases hcover (P[i]'(by omega)) hiW with ha | ha
    · exact hzero i (by omega) hiW ha
    · have := (c.core.isPathFrom.isPathList.adj_iff (by omega : i < P.length) hd).mp ha
      omega
  refine ⟨by omega, by simpa only [hi0] using hjW, fun k hk hc => ?_⟩
  rcases hcover (P[k]'hk) hc with ha | ha
  · exact Or.inl (hzero k hk hc ha)
  · have := (c.core.isPathFrom.isPathList.adj_iff hk hd).mp ha
    omega

end PaperLib.PerfectGraph
