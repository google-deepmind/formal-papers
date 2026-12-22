module

public import PaperLib.Geometry.Metric.MedianCubeCompletion.GraphCubeCompletion

/-!
# Canonical $4$-Cycle Square Complexes, Median Cayley Groups, and Forward Chepoi

This module constructs the canonical $4$-cycle square complex of an arbitrary simple graph and
proves (under standard Lean axioms) the combinatorial Chepoi equivalence, the median-Cayley
$\mathrm{CAT}(0)$ group theorem, and the forward geometric direction of Chepoi's theorem:

1. **Canonical $4$-cycle square complex** (`PaperLib.SimpleGraph.fourCycleSquareComplex`): for any
   `G : SimpleGraph V`, filling every embedded $4$-cycle with a $2$-cell yields a square complex
   with $1$-skeleton `G` satisfying
   `PaperLib.SimpleGraph.IsMedianGraph G ↔ (fourCycleSquareComplex G).IsCATZero`.
2. **Median Cayley groups are $\mathrm{CAT}(0)$**
   (`PaperLib.SimpleGraph.isCATZeroGroup_of_isMedianGraph_mulCayley`): a finite symmetric
   generating set `S` (`1 ∉ S`) whose Cayley graph `_root_.SimpleGraph.mulCayley S` is median
   makes `G` a $\mathrm{CAT}(0)$ group (`TauCeti.IsCATZeroGroup G`).
3. **Forward geometric Chepoi**
   (`PaperLib.SimpleGraph.IsMedianGraph.isCATZeroSpace_cubeCompletion`):
   for every median graph `G`, `PaperLib.SimpleGraph.CubeCompletion G` is globally isometric to the
   median cube realization `PaperLib.CubicalComplex.MedianCubeSpace` of its hyperplane embedding,
   hence `TauCeti.IsCATZeroSpace`.

## Main declarations

- `PaperLib.SimpleGraph.FourCycleEdge`, `PaperLib.SimpleGraph.fourCycleSquareComplex`,
  `PaperLib.SimpleGraph.oneSkeleton_fourCycleSquareComplex`,
  `PaperLib.SimpleGraph.isEmbeddedSquares_fourCycleSquareComplex`,
  `PaperLib.SimpleGraph.IsMedianGraph.isCATZero_fourCycleSquareComplex`,
  `PaperLib.SimpleGraph.isMedianGraph_iff_isCATZero_fourCycleSquareComplex`.
- `PaperLib.SimpleGraph.isCATZeroGroup_of_isMedianGraph_mulCayley`.
- `PaperLib.SimpleGraph.IsMedianGraph.isCATZeroSpace_cubeCompletion`.

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453
  (2008), 49–86.
- M. Sageev, *Ends of Group Pairs and Non-Positively Curved Cube Complexes*, Proc. London Math.
  Soc. (3) 71 (1995), 585–617.
- F. Haglund and D. T. Wise, *Special Cube Complexes*, Geom. Funct. Anal. 17 (2007), 1551–1620.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Set
open scoped BigOperators
open PaperLib (SquareComplex)

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical $4$-Cycle Square Complex and Combinatorial Chepoi Equivalence -/

section FourCycleComplex

/-- Oriented edge type of `fourCycleSquareComplex G`. -/
@[ext]
structure FourCycleEdge {V : Type*} (G : _root_.SimpleGraph V) where
  /-- Source vertex of the oriented edge. -/
  src : V
  /-- Target vertex of the oriented edge. -/
  dst : V
  /-- Proof that `src` and `dst` are adjacent in `G`. -/
  adj : G.Adj src dst

instance FourCycleEdge.instFinite {V : Type*} (G : _root_.SimpleGraph V) [Finite V] :
    Finite (FourCycleEdge G) :=
  Finite.of_injective (fun e ↦ (e.src, e.dst)) fun _ _ h ↦
    FourCycleEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- The canonical combinatorial square complex associated to a simple graph `G`, whose $1$-skeleton
is `G` and whose $2$-cells are all embedded $4$-cycles of `G`. -/
@[expose] def fourCycleSquareComplex : SquareComplex V (FourCycleEdge G) where
  src e := e.src
  tgt e := e.dst
  opp e := ⟨e.dst, e.src, e.adj.symm⟩
  opp_opp _ := rfl
  src_opp _ := rfl
  src_ne_tgt e := e.adj.ne
  eq_of_src_tgt h₁ h₂ := FourCycleEdge.ext h₁ h₂
  squares := { q | q.1.dst = q.2.1.src ∧ q.2.1.dst = q.2.2.1.src ∧
    q.2.2.1.dst = q.2.2.2.src ∧ q.2.2.2.dst = q.1.src ∧
    q.1.src ≠ q.2.2.1.src ∧ q.2.1.src ≠ q.2.2.2.src }
  tgt_eq_src_of_mem_squares h := h.1
  rot_mem_squares h := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2, h.2.2.2.2.1.symm⟩
  rev_mem_squares {e₁ e₂ e₃ e₄} h := by
    obtain ⟨h1, h2, h3, h4, hd1, hd2⟩ := h
    exact ⟨h3.symm, h2.symm, h1.symm, h4.symm,
      by change e₄.dst ≠ e₂.dst; rw [h4, h2]; exact hd1,
      by change e₃.dst ≠ e₁.dst; rw [h3, h1]; exact hd2.symm⟩

@[simp] lemma fourCycleSquareComplex_src (e : FourCycleEdge G) :
    (fourCycleSquareComplex G).src e = e.src := rfl

@[simp] lemma fourCycleSquareComplex_tgt (e : FourCycleEdge G) :
    (fourCycleSquareComplex G).tgt e = e.dst := rfl

@[simp] lemma fourCycleSquareComplex_opp (e : FourCycleEdge G) :
    (fourCycleSquareComplex G).opp e = ⟨e.dst, e.src, e.adj.symm⟩ := rfl

lemma fourCycleSquareComplex_isSquare_iff (e₁ e₂ e₃ e₄ : FourCycleEdge G) :
    (fourCycleSquareComplex G).isSquare e₁ e₂ e₃ e₄ ↔
      e₁.dst = e₂.src ∧ e₂.dst = e₃.src ∧ e₃.dst = e₄.src ∧ e₄.dst = e₁.src ∧
        e₁.src ≠ e₃.src ∧ e₂.src ≠ e₄.src := Iff.rfl

/-- The $1$-skeleton of `fourCycleSquareComplex G` is equal to `G`. -/
@[simp] theorem oneSkeleton_fourCycleSquareComplex :
    (fourCycleSquareComplex G).oneSkeleton = G := by
  ext u v
  simp only [SquareComplex.oneSkeleton_adj, fourCycleSquareComplex]
  exact ⟨fun ⟨e, hs, ht⟩ ↦ hs ▸ ht ▸ e.adj, fun h ↦ ⟨⟨u, v, h⟩, rfl, rfl⟩⟩

/-- Every square in `fourCycleSquareComplex G` is embedded by construction. -/
theorem isEmbeddedSquares_fourCycleSquareComplex :
    (fourCycleSquareComplex G).IsEmbeddedSquares :=
  (SquareComplex.isEmbeddedSquares_iff_diag_ne _).2 fun _ _ _ _ h ↦ h.2.2.2.2.1

end FourCycleComplex

section FourCycleComplexCATZero
variable {V : Type*}

private lemma IsMedianGraph.dist_adj_ne {G : _root_.SimpleGraph V} (hG : IsMedianGraph G)
    (v₀ : V) {u v : V} (huv : G.Adj u v) : G.dist v₀ u ≠ G.dist v₀ v := by
  intro heq
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hG.existsUnique_median v₀ u v
  rw [G.dist_eq_one_iff_adj.mpr huv, G.dist_comm (u := u) (v := m)] at h2
  rw [G.dist_comm (u := v) (v := v₀), G.dist_comm (u := v) (v := m),
    G.dist_comm (u := m) (v := v₀)] at h3
  omega

private lemma IsMedianGraph.dist_adj_eq_pred_or_succ {G : _root_.SimpleGraph V}
    (hG : IsMedianGraph G) (v₀ : V) {u v : V} (huv : G.Adj u v) :
    G.dist v₀ u + 1 = G.dist v₀ v ∨ G.dist v₀ v + 1 = G.dist v₀ u := by
  have h1 : G.dist v₀ u ≤ G.dist v₀ v + 1 := by
    have ht := hG.connected.dist_triangle (u := v₀) (v := v) (w := u)
    rwa [G.dist_eq_one_iff_adj.mpr huv.symm] at ht
  have h2 : G.dist v₀ v ≤ G.dist v₀ u + 1 := by
    have ht := hG.connected.dist_triangle (u := v₀) (v := u) (w := v)
    rwa [G.dist_eq_one_iff_adj.mpr huv] at ht
  have hne := hG.dist_adj_ne v₀ huv
  omega

private noncomputable def peakMax {G : _root_.SimpleGraph V} (v₀ : V) :
    List (FourCycleEdge G) → ℕ
  | [] => 0
  | e :: w => max (G.dist v₀ e.src) (peakMax v₀ w)

private noncomputable def peakCount {G : _root_.SimpleGraph V} (v₀ : V) (M : ℕ) :
    List (FourCycleEdge G) → ℕ
  | [] => 0
  | e :: w => (if G.dist v₀ e.src = M then 1 else 0) + peakCount v₀ M w

private lemma peakMax_append {G : _root_.SimpleGraph V} (v₀ : V)
    (w₁ w₂ : List (FourCycleEdge G)) :
    peakMax v₀ (w₁ ++ w₂) = max (peakMax v₀ w₁) (peakMax v₀ w₂) := by
  induction w₁ with
  | nil => simp [peakMax]
  | cons _ _ ih => simp [peakMax, ih, max_assoc]

private lemma peakCount_append {G : _root_.SimpleGraph V} (v₀ : V) (M : ℕ)
    (w₁ w₂ : List (FourCycleEdge G)) :
    peakCount v₀ M (w₁ ++ w₂) = peakCount v₀ M w₁ + peakCount v₀ M w₂ := by
  induction w₁ with
  | nil => simp [peakCount]
  | cons _ _ ih => simp [peakCount, ih, add_assoc]

private lemma le_peakMax_of_mem {G : _root_.SimpleGraph V} (v₀ : V) {w : List (FourCycleEdge G)}
    {e : FourCycleEdge G} (he : e ∈ w) : G.dist v₀ e.src ≤ peakMax v₀ w := by
  induction w with
  | nil => cases he
  | cons a t ih =>
    rcases List.mem_cons.1 he with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma exists_mem_dist_eq_peakMax {G : _root_.SimpleGraph V} (v₀ : V)
    {w : List (FourCycleEdge G)} (hpos : 0 < peakMax v₀ w) :
    ∃ e ∈ w, G.dist v₀ e.src = peakMax v₀ w := by
  induction w with
  | nil => simp [peakMax] at hpos
  | cons a t ih =>
    simp only [peakMax] at hpos ⊢
    rcases le_total (G.dist v₀ a.src) (peakMax v₀ t) with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨e, he, hde⟩ := ih hpos
      exact ⟨e, List.mem_cons_of_mem _ he, hde⟩
    · rw [max_eq_left hle]
      exact ⟨a, List.mem_cons_self, rfl⟩

/-- Every median graph yields a combinatorial $\mathrm{CAT}(0)$ $4$-cycle square complex. -/
theorem IsMedianGraph.isCATZero_fourCycleSquareComplex {G : _root_.SimpleGraph V}
    (hG : IsMedianGraph G) : (fourCycleSquareComplex G).IsCATZero := by
  let X := fourCycleSquareComplex G
  have hEmb : X.IsEmbeddedSquares := isEmbeddedSquares_fourCycleSquareComplex G
  have hNoSh : X.NoSharedConsecutiveEdges := by
    rw [X.noSharedConsecutiveEdges_iff_corner_eq]
    intro e₁ e₂ e₃ e₄ e₃' e₄' h1 h2
    change e₄.src = e₄'.src
    by_contra hne
    have he3_eq : e₃'.src = e₃.src := h2.2.1.symm.trans h1.2.1
    exact hG.no_k23 h1.2.2.2.2.1 h1.2.2.2.2.2 hne (Ne.symm h2.2.2.2.2.2)
      (h1.1 ▸ e₁.adj) (h1.2.2.2.1 ▸ e₄.adj.symm) (h2.2.2.2.1 ▸ e₄'.adj.symm)
      (h1.2.1 ▸ e₂.adj.symm) (h1.2.2.1 ▸ e₃.adj) (he3_eq ▸ h2.2.2.1 ▸ e₃'.adj)
  have hCube : X.ThreeSquareCyclesSpanCube := by
    intro e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ hs12 hs23 hs13
    set u := e₁.src; set v₁ := e₁.dst; set v₂ := e₂.dst; set v₃ := e₃.dst
    set w₁₂ := f₁₂.dst; set w₂₃ := f₂₃.dst; set w₁₃ := f₁₃.dst
    have hf12_src : f₁₂.src = v₁ := hs12.1.symm
    have hf21_tgt : f₂₁.dst = w₁₂ := hs12.2.1.symm
    have hf21_src : f₂₁.src = v₂ := hs12.2.2.1
    have he2_src : e₂.src = u := hs12.2.2.2.1
    have hf23_src : f₂₃.src = v₂ := hs23.1.symm
    have hf32_tgt : f₃₂.dst = w₂₃ := hs23.2.1.symm
    have hf32_src : f₃₂.src = v₃ := hs23.2.2.1
    have he3_src : e₃.src = u := hs23.2.2.2.1.trans he2_src
    have hf13_src : f₁₃.src = v₁ := hs13.1.symm
    have hf31_tgt : f₃₁.dst = w₁₃ := hs13.2.1.symm
    have hf31_src : f₃₁.src = v₃ := hs13.2.2.1
    have hv12 : v₁ ≠ v₂ := by
      have h := hs12.2.2.2.2.2; change f₁₂.src ≠ e₂.dst at h; rwa [hf12_src] at h
    have hv23 : v₂ ≠ v₃ := by
      have h := hs23.2.2.2.2.2; change f₂₃.src ≠ e₃.dst at h; rwa [hf23_src] at h
    have hv13 : v₁ ≠ v₃ := by
      have h := hs13.2.2.2.2.2; change f₁₃.src ≠ e₃.dst at h; rwa [hf13_src] at h
    have hw12_u : u ≠ w₁₂ := by
      have h := hs12.2.2.2.2.1; change e₁.src ≠ f₂₁.dst at h; rwa [hf21_tgt] at h
    have hw23_u : u ≠ w₂₃ := by
      have h := hs23.2.2.2.2.1; change e₂.src ≠ f₃₂.dst at h; rwa [he2_src, hf32_tgt] at h
    have hw13_u : u ≠ w₁₃ := by
      have h := hs13.2.2.2.2.1; change e₁.src ≠ f₃₁.dst at h; rwa [hf31_tgt] at h
    have hau1 : G.Adj u v₁ := e₁.adj
    have hau2 : G.Adj u v₂ := he2_src ▸ e₂.adj
    have hau3 : G.Adj u v₃ := he3_src ▸ e₃.adj
    have ha1_12 : G.Adj v₁ w₁₂ := hf12_src ▸ f₁₂.adj
    have ha2_12 : G.Adj v₂ w₁₂ := hf21_src ▸ hf21_tgt ▸ f₂₁.adj
    have ha2_23 : G.Adj v₂ w₂₃ := hf23_src ▸ f₂₃.adj
    have ha3_23 : G.Adj v₃ w₂₃ := hf32_src ▸ hf32_tgt ▸ f₃₂.adj
    have ha1_13 : G.Adj v₁ w₁₃ := hf13_src ▸ f₁₃.adj
    have ha3_13 : G.Adj v₃ w₁₃ := hf31_src ▸ hf31_tgt ▸ f₃₁.adj
    have hw_ne12_23 : w₁₂ ≠ w₂₃ := fun heq ↦
      hG.no_k23 hw12_u hv12 hv23 hv13.symm hau1 hau2 hau3
        ha1_12.symm ha2_12.symm (heq ▸ ha3_23.symm)
    have hw_ne23_13 : w₂₃ ≠ w₁₃ := fun heq ↦
      hG.no_k23 hw23_u hv12 hv23 hv13.symm hau1 hau2 hau3
        (heq ▸ ha1_13.symm) ha2_23.symm ha3_23.symm
    have hw_ne13_12 : w₁₃ ≠ w₁₂ := fun heq ↦
      hG.no_k23 hw13_u hv12 hv23 hv13.symm hau1 hau2 hau3
        ha1_13.symm (heq ▸ ha2_12.symm) ha3_13.symm
    have hdist2 : ∀ {a b c : V}, a ≠ c → G.Adj b a → G.Adj b c → G.dist a c = 2 := by
      intro a b c hac hba hbc
      have hle : G.dist a c ≤ 2 := by
        have ht := hG.connected.dist_triangle (u := a) (v := b) (w := c)
        rwa [G.dist_eq_one_iff_adj.mpr hba.symm, G.dist_eq_one_iff_adj.mpr hbc] at ht
      have hne0 : G.dist a c ≠ 0 := fun h0 ↦ hac (hG.connected.dist_eq_zero_iff.mp h0)
      have hne1 : G.dist a c ≠ 1 := fun h1 ↦
        hG.triangle_free hba (G.dist_eq_one_iff_adj.mp h1) hbc.symm
      omega
    have hd12_23 : G.dist w₁₂ w₂₃ = 2 := hdist2 hw_ne12_23 ha2_12 ha2_23
    have hd23_13 : G.dist w₂₃ w₁₃ = 2 := hdist2 hw_ne23_13 ha3_23 ha3_13
    have hd13_12 : G.dist w₁₃ w₁₂ = 2 := hdist2 hw_ne13_12 ha1_13 ha1_12
    set m := hG.median w₁₂ w₂₃ w₁₃ with hm_def
    have hm := hG.isMedian_median w₁₂ w₂₃ w₁₃
    have hm1 := hm.1; have hm2 := hm.2.1; have hm3 := hm.2.2
    rw [← hm_def, hd12_23, G.dist_comm (u := m) (v := w₂₃)] at hm1
    rw [← hm_def, hd23_13, G.dist_comm (u := m) (v := w₁₃)] at hm2
    rw [← hm_def, hd13_12, G.dist_comm (u := m) (v := w₁₂)] at hm3
    have h12m : G.dist w₁₂ m = 1 := by omega
    have h23m : G.dist w₂₃ m = 1 := by omega
    have h13m : G.dist w₁₃ m = 1 := by omega
    have hm_12 : G.Adj w₁₂ m := G.dist_eq_one_iff_adj.mp h12m
    have hm_23 : G.Adj w₂₃ m := G.dist_eq_one_iff_adj.mp h23m
    have hm_13 : G.Adj w₁₃ m := G.dist_eq_one_iff_adj.mp h13m
    have hv1_ne_m : v₁ ≠ m := fun heq ↦
      hG.no_k23 hv13 hw13_u hw_ne23_13.symm hw23_u.symm
        hau1.symm ha1_13 (heq ▸ hm_23.symm) hau3.symm ha3_13 ha3_23
    have hv2_ne_m : v₂ ≠ m := fun heq ↦
      hG.no_k23 hv12.symm hw12_u hw_ne13_12.symm hw13_u.symm
        hau2.symm ha2_12 (heq ▸ hm_13.symm) hau1.symm ha1_12 ha1_13
    have hv3_ne_m : v₃ ≠ m := fun heq ↦
      hG.no_k23 hv23.symm hw23_u hw_ne12_23.symm hw12_u.symm
        hau3.symm ha3_23 (heq ▸ hm_12.symm) hau2.symm ha2_23 ha2_12
    refine ⟨⟨w₂₃, m, hm_23⟩, ⟨w₁₃, m, hm_13⟩, ⟨w₁₂, m, hm_12⟩,
      ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, hf13_src.trans hf12_src.symm,
        by change f₁₂.src ≠ m; rw [hf12_src]; exact hv1_ne_m,
        by change w₁₂ ≠ w₁₃; exact hw_ne13_12.symm⟩
    · exact ⟨hf21_tgt, rfl, rfl, hf23_src.trans hf21_src.symm,
        by change f₂₁.src ≠ m; rw [hf21_src]; exact hv2_ne_m,
        by change w₁₂ ≠ w₂₃; exact hw_ne12_23⟩
    · exact ⟨hf31_tgt, rfl, hf32_tgt.symm, hf32_src.trans hf31_src.symm,
        by change f₃₁.src ≠ m; rw [hf31_src]; exact hv3_ne_m,
        by change w₁₃ ≠ f₃₂.dst; rw [hf32_tgt]; exact hw_ne23_13.symm⟩
  have hSC : X.IsSimplyConnected := by
    obtain ⟨v₀⟩ := hG.connected.nonempty
    refine SquareComplex.isSimplyConnected_of_connected_basepoint
      (by simpa [X] using hG.connected) v₀ fun w hw ↦ ?_
    have hmain : ∀ M C : ℕ, ∀ w : List (FourCycleEdge G),
        X.IsPath v₀ w v₀ → peakMax v₀ w ≤ M → peakCount v₀ M w ≤ C →
        X.Homotopic v₀ v₀ w [] := by
      intro M
      induction M with
      | zero =>
        intro _ w hw hM _
        cases w with
        | nil => exact .refl _
        | cons e t =>
          have h1 : G.dist v₀ e.dst ≤ 0 := by
            cases t with
            | nil => exact absurd (hw.1.trans hw.2.symm) e.adj.ne
            | cons e' t' =>
              have hle := le_peakMax_of_mem v₀ (w := e :: e' :: t')
                (List.mem_cons_of_mem _ List.mem_cons_self)
              have : e'.src = e.dst := hw.2.1
              rw [← this]; omega
          have heq0 : v₀ = e.dst := hG.connected.dist_eq_zero_iff.mp (Nat.le_zero.1 h1)
          exact absurd (hw.1.trans heq0) e.adj.ne
      | succ M ihM =>
        intro C
        induction C with
        | zero =>
          intro w hw hM hC
          have hlt : peakMax v₀ w ≤ M := by
            by_contra hgt
            have heq : peakMax v₀ w = M + 1 := by omega
            have hpos_m : 0 < peakMax v₀ w := by omega
            obtain ⟨e, he, hde⟩ := exists_mem_dist_eq_peakMax v₀ hpos_m
            have hde' : G.dist v₀ e.src = M + 1 := hde.trans heq
            have hpos : 0 < peakCount v₀ (M + 1) w := by
              clear hw hM hC ihM hgt heq hpos_m hde
              induction w with
              | nil => cases he
              | cons a t ih =>
                rcases List.mem_cons.1 he with rfl | ht
                · simp [peakCount, hde']
                · have := ih ht; simp only [peakCount]; omega
            omega
          exact ihM (peakCount v₀ M w) w hw hlt le_rfl
        | succ C ihC =>
          intro w hw hM hC
          by_cases hlt : peakMax v₀ w ≤ M
          · exact ihM (peakCount v₀ M w) w hw hlt le_rfl
          · have hpeq : peakMax v₀ w = M + 1 := by omega
            have hpos_m : 0 < peakMax v₀ w := by omega
            obtain ⟨e₂, he₂, hde₂⟩ := exists_mem_dist_eq_peakMax v₀ hpos_m
            rw [hpeq] at hde₂
            obtain ⟨p, s, rfl⟩ := List.append_of_mem he₂
            cases hp_rev : p.reverse with
            | nil =>
              have hp_nil : p = [] := List.reverse_eq_nil_iff.1 hp_rev
              subst hp_nil
              have hsrc0 : e₂.src = v₀ := hw.1
              rw [hsrc0, G.dist_self] at hde₂; omega
            | cons e₁ pr =>
              have hp_eq : p = pr.reverse ++ [e₁] := by
                have := congrArg List.reverse hp_rev; simpa using this
              subst hp_eq
              set q := pr.reverse
              have hsplit : (q ++ [e₁]) ++ e₂ :: s = q ++ e₁ :: e₂ :: s := by simp
              rw [hsplit] at hw hM hC ⊢
              obtain ⟨y, hq_path, hy_path⟩ := SquareComplex.isPath_append.1 hw
              obtain ⟨he1_src, he2_src, hs_path⟩ := hy_path
              have he1_src' : e₁.src = y := he1_src
              set u := e₁.dst; set z := e₂.dst
              have hu_eq : e₂.src = u := he2_src
              have hdu : G.dist v₀ u = M + 1 := hu_eq ▸ hde₂
              have hdy_le : G.dist v₀ y ≤ M + 1 := by
                have hmem : e₁ ∈ q ++ e₁ :: e₂ :: s := by simp
                have := le_peakMax_of_mem v₀ hmem
                rw [he1_src'] at this; exact this.trans hM
              have hdz_le : G.dist v₀ z ≤ M + 1 := by
                cases s with
                | nil => have hz0 : z = v₀ := hs_path; rw [hz0, G.dist_self]; omega
                | cons e₃ s' =>
                  have hmem : e₃ ∈ q ++ e₁ :: e₂ :: e₃ :: s' := by simp
                  have hle := le_peakMax_of_mem v₀ hmem
                  have he3_src : e₃.src = z := hs_path.1
                  rw [he3_src] at hle; exact hle.trans hM
              have hay : G.Adj y u := he1_src' ▸ e₁.adj
              have haz : G.Adj u z := hu_eq ▸ e₂.adj
              have hdy : G.dist v₀ y = M := by
                rcases hG.dist_adj_eq_pred_or_succ v₀ hay with h | h <;> omega
              have hdz : G.dist v₀ z = M := by
                rcases hG.dist_adj_eq_pred_or_succ v₀ haz.symm with h | h <;> omega
              by_cases hyz : y = z
              · have he2_opp : e₂ = X.opp e₁ :=
                  X.eq_opp_of_src_tgt hu_eq (hyz.symm.trans he1_src.symm)
                rw [he2_opp] at hw hC ⊢
                have hs_y : X.IsPath y s v₀ := by
                  change X.IsPath z s v₀ at hs_path; rwa [← hyz] at hs_path
                have hstep : X.Homotopic v₀ v₀ (q ++ e₁ :: X.opp e₁ :: s) (q ++ s) :=
                  .single (.backtrack (.delete hq_path hs_y he1_src))
                refine hstep.trans (ihC (q ++ s) (hq_path.append hs_y) ?_ ?_)
                · rw [peakMax_append] at hM ⊢
                  simp only [peakMax] at hM
                  exact max_le (le_trans (le_max_left _ _) hM)
                    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) hM)))
                · rw [peakCount_append] at hC ⊢
                  simp only [peakCount, he1_src', hdy, show (X.opp e₁).src = u from rfl, hdu,
                    ↓reduceIte] at hC
                  omega
              · obtain ⟨m, hmy, hmz, hdm⟩ := hG.quadrangle_condition hyz hay.symm haz hdy hdz
                have hmu : u ≠ m := fun heq ↦ by subst heq; omega
                let f₁ : FourCycleEdge G := ⟨y, m, hmy.symm⟩
                let f₂ : FourCycleEdge G := ⟨m, z, hmz⟩
                have hsq : X.isSquare e₁ e₂ (X.opp f₂) (X.opp f₁) :=
                  ⟨he2_src.symm, rfl, rfl, he1_src.symm,
                    by change e₁.src ≠ z; rw [he1_src']; exact hyz,
                    by change e₂.src ≠ m; rw [hu_eq]; exact hmu⟩
                have hflip :
                    X.SquareFlipStep (q ++ e₁ :: e₂ :: s) (q ++ f₁ :: f₂ :: s) := by
                  simpa only [X.opp_opp] using
                    SquareComplex.SquareFlipStep.flip (X := X) q s hsq
                have hpath' : X.IsPath v₀ (q ++ f₁ :: f₂ :: s) v₀ := hflip.isPath_iff.1 hw
                have hstep :
                    X.Homotopic v₀ v₀ (q ++ e₁ :: e₂ :: s) (q ++ f₁ :: f₂ :: s) :=
                  .single (.squareFlip hw hflip)
                refine hstep.trans (ihC _ hpath' ?_ ?_)
                · rw [peakMax_append] at hM ⊢
                  simp only [peakMax, f₁, f₂] at hM ⊢
                  refine max_le (le_trans (le_max_left _ _) hM)
                    (max_le (by omega) (max_le (by omega) ?_))
                  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                    (le_trans (le_max_right _ _) hM))
                · rw [peakCount_append] at hC ⊢
                  simp only [peakCount, he1_src', hu_eq, hdu, hdy, f₁, f₂,
                    ↓reduceIte] at hC ⊢
                  have hne_y : M ≠ M + 1 := by omega
                  have hne_m : G.dist v₀ m ≠ M + 1 := by omega
                  simp only [hne_y, hne_m, ↓reduceIte] at hC ⊢
                  omega
    exact hmain (peakMax v₀ w) (peakCount v₀ (peakMax v₀ w) w) w hw le_rfl le_rfl
  exact ⟨hSC, hEmb, hNoSh, hCube⟩

end FourCycleComplexCATZero

section FourCycleComplexEquiv
variable {V : Type*} (G : _root_.SimpleGraph V)

/-- **Combinatorial Chepoi Theorem:** a simple graph `G` is a median graph if and only if its
canonical $4$-cycle square complex `fourCycleSquareComplex G` satisfies `SquareComplex.IsCATZero`.
-/
theorem isMedianGraph_iff_isCATZero_fourCycleSquareComplex :
    IsMedianGraph G ↔ (fourCycleSquareComplex G).IsCATZero :=
  ⟨IsMedianGraph.isCATZero_fourCycleSquareComplex, fun h ↦ by
    have hm := (fourCycleSquareComplex G).isMedianGraph_oneSkeleton h.simplyConnected
        h.embeddedSquares h.noSharedConsecutiveEdges h.threeSquareCyclesSpanCube
    rwa [oneSkeleton_fourCycleSquareComplex] at hm⟩

end FourCycleComplexEquiv

/-! ### 2. Median Cayley Graphs Yield $\mathrm{CAT}(0)$ Groups -/

section MedianCayley

/-- **$\mathrm{CAT}(0)$ group theorem for median Cayley graphs.** If a group `G` admits a finite
symmetric subset `S` (`1 ∉ S`) whose Cayley graph `_root_.SimpleGraph.mulCayley S` is a median
graph, then `G` is a $\mathrm{CAT}(0)$ group (`TauCeti.IsCATZeroGroup G`). -/
theorem isCATZeroGroup_of_isMedianGraph_mulCayley {G : Type*} [Group G] {S : Set G}
    (hS_fin : S.Finite) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hmed : IsMedianGraph (_root_.SimpleGraph.mulCayley S)) :
    TauCeti.IsCATZeroGroup G := by
  let R : G → G → G → G → Prop := fun s₁ s₂ s₃ s₄ ↦
    s₁ * s₂ * s₃ * s₄ = 1 ∧ s₁ * s₂ ≠ 1 ∧ s₂ * s₃ ≠ 1
  have hR_mul : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ →
      s₁ * s₂ * s₃ * s₄ = 1 :=
    fun h ↦ h.1
  have hR_rot : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₂ s₃ s₄ s₁ := by
    intro s₁ s₂ s₃ s₄ ⟨h1, h12, h23⟩
    have hmul : s₂ * s₃ * s₄ * s₁ = 1 := by
      have := congrArg (fun x ↦ s₁⁻¹ * x * s₁) h1; simpa [mul_assoc] using this
    refine ⟨hmul, h23, fun h34 ↦ h12 ?_⟩
    have : s₁ * s₂ * (s₃ * s₄) = 1 := by simpa [mul_assoc] using h1
    rwa [h34, mul_one] at this
  have hR_rev : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ →
      R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹ := by
    intro s₁ s₂ s₃ s₄ ⟨h1, h12, h23⟩
    have hmul : s₄⁻¹ * s₃⁻¹ * s₂⁻¹ * s₁⁻¹ = 1 := by
      have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
    refine ⟨hmul, fun h43 ↦ h12 ?_, fun h32 ↦ h23 ?_⟩
    · have h34 : s₃ * s₄ = 1 := by
        have := congrArg Inv.inv h43; simpa [mul_inv_rev] using this
      have : s₁ * s₂ * (s₃ * s₄) = 1 := by simpa [mul_assoc] using h1
      rwa [h34, mul_one] at this
    · have := congrArg Inv.inv h32; simpa [mul_inv_rev] using this
  let X := SquareComplex.cayley hS_symm hS_one R hR_mul hR_rot hR_rev
  let Y := fourCycleSquareComplex (_root_.SimpleGraph.mulCayley S)
  have hYcat : Y.IsCATZero := hmed.isCATZero_fourCycleSquareComplex
  have hEdge : ∀ (e : G × S), (_root_.SimpleGraph.mulCayley S).Adj e.1 (e.1 * e.2.val) :=
    fun ⟨g, s, hs⟩ ↦
    (_root_.SimpleGraph.mulCayley_adj S g (g * s)).2
      ⟨fun h ↦ hS_one (by
        have := mul_left_cancel (h.symm.trans (mul_one g).symm); rwa [← this]),
        Or.inl (by simp [hs])⟩
  let φ : G × S → FourCycleEdge (_root_.SimpleGraph.mulCayley S) :=
    fun e ↦ ⟨e.1, e.1 * e.2.val, hEdge e⟩
  let ψ : FourCycleEdge (_root_.SimpleGraph.mulCayley S) → G × S := fun e ↦
    ⟨e.src, ⟨e.src⁻¹ * e.dst, by
      rcases ((_root_.SimpleGraph.mulCayley_adj S e.src e.dst).1 e.adj).2 with h1 | h2
      · exact h1
      · simpa [mul_inv_rev] using hS_symm _ h2⟩⟩
  have hφψ : ∀ e, φ (ψ e) = e :=
    fun e ↦ FourCycleEdge.ext rfl (mul_inv_cancel_left _ _)
  have hψφ : ∀ e, ψ (φ e) = e :=
    fun ⟨g, s, _⟩ ↦ Prod.ext rfl (Subtype.ext (inv_mul_cancel_left g s))
  have hφ_src : ∀ e, Y.src (φ e) = X.src e := fun _ ↦ rfl
  have hφ_tgt : ∀ e, Y.tgt (φ e) = X.tgt e := fun _ ↦ rfl
  have hφ_opp : ∀ e, φ (X.opp e) = Y.opp (φ e) := fun ⟨_, _, _⟩ ↦
    FourCycleEdge.ext rfl (by
      simp only [X, Y, SquareComplex.cayley_opp, fourCycleSquareComplex_opp, φ,
        mul_inv_cancel_right])
  have hφ_sq : ∀ e₁ e₂ e₃ e₄,
      X.isSquare e₁ e₂ e₃ e₄ ↔ Y.isSquare (φ e₁) (φ e₂) (φ e₃) (φ e₄) := by
    intro ⟨g₁, s₁, _⟩ ⟨g₂, s₂, _⟩ ⟨g₃, s₃, _⟩ ⟨g₄, s₄, _⟩
    simp only [X, Y, SquareComplex.cayley_isSquare_iff, fourCycleSquareComplex_isSquare_iff,
      φ, R]
    constructor
    · rintro ⟨h1, h2, h3, hmul, h12, h23⟩
      have h4 : g₄ * s₄ = g₁ := by
        have h1' : g₄ * s₄ = g₁ * (s₁ * s₂ * s₃ * s₄) := by
          rw [← h3, ← h2, ← h1]; simp only [mul_assoc]
        rw [h1', hmul, mul_one]
      refine ⟨h1, h2, h3, h4, fun heq ↦ h12 ?_, fun heq ↦ h23 ?_⟩
      · exact mul_left_cancel (show g₁ * (s₁ * s₂) = g₁ * 1 by
          rw [← mul_assoc, h1, h2, heq, mul_one])
      · exact mul_left_cancel (show g₂ * (s₂ * s₃) = g₂ * 1 by
          rw [← mul_assoc, h2, h3, heq, mul_one])
    · rintro ⟨h1, h2, h3, h4, hd1, hd2⟩
      refine ⟨h1, h2, h3, ?_, fun h12 ↦ hd1 ?_, fun h23 ↦ hd2 ?_⟩
      · exact mul_left_cancel (show g₁ * (s₁ * s₂ * s₃ * s₄) = g₁ * 1 by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3, h4, mul_one])
      · rw [← h2, ← h1, mul_assoc, h12, mul_one]
      · rw [← h3, ← h2, mul_assoc, h23, mul_one]
  have hψ_sq : ∀ e₁ e₂ e₃ e₄,
      Y.isSquare e₁ e₂ e₃ e₄ ↔ X.isSquare (ψ e₁) (ψ e₂) (ψ e₃) (ψ e₄) :=
    fun _ _ _ _ ↦ by
    rw [hφ_sq, hφψ, hφψ, hφψ, hφψ]
  have hψ_opp : ∀ e, ψ (Y.opp e) = X.opp (ψ e) := fun e ↦ by
    have := congrArg ψ (hφ_opp (ψ e)); rw [hφψ, hψφ] at this; exact this.symm
  have hψ_path : ∀ {u v w}, Y.IsPath u w v → X.IsPath u (w.map ψ) v := by
    intro u v w hw; induction w generalizing u with
    | nil => exact hw
    | cons e _ ih =>
      exact ⟨by rw [← hφ_src (ψ e), hφψ]; exact hw.1,
        by rw [← hφ_tgt (ψ e), hφψ]; exact ih hw.2⟩
  have hφ_path : ∀ {u v w}, X.IsPath u w v → Y.IsPath u (w.map φ) v := by
    intro u v w hw; induction w generalizing u with
    | nil => exact hw
    | cons _ _ ih => exact ⟨hw.1, ih hw.2⟩
  have hψ_hom : ∀ {u v w₁ w₂},
      Y.Homotopic u v w₁ w₂ → X.Homotopic u v (w₁.map ψ) (w₂.map ψ) := by
    intro u v w₁ w₂ h; induction h with
    | refl => exact .refl _
    | tail _ hs ih =>
      refine ih.trans (.single ?_)
      cases hs with
      | squareFlip hp hf =>
        cases hf with
        | flip p s hsq =>
          refine .squareFlip (hψ_path hp) ?_
          simpa [List.map_append, hψ_opp] using
            SquareComplex.SquareFlipStep.flip (X := X)
              (p.map ψ) (s.map ψ) ((hψ_sq _ _ _ _).1 hsq)
      | backtrack hb =>
        cases hb with
        | insert hp hs he =>
          refine .backtrack ?_
          simpa [List.map_append, hψ_opp] using
            SquareComplex.BacktrackStep.insert (X := X) (hψ_path hp) (hψ_path hs)
              (by rw [← hφ_src (ψ _), hφψ]; exact he)
        | delete hp hs he =>
          refine .backtrack ?_
          simpa [List.map_append, hψ_opp] using
            SquareComplex.BacktrackStep.delete (X := X) (hψ_path hp) (hψ_path hs)
              (by rw [← hφ_src (ψ _), hφψ]; exact he)
  have hXcat : X.IsCATZero := by
    refine ⟨⟨by simpa [X, SquareComplex.oneSkeleton_cayley] using hmed.connected,
      fun u w hw ↦ ?_⟩,
      ?_, ?_, ?_⟩
    · have hhom := hψ_hom (hYcat.simplyConnected.2 u (w.map φ) (hφ_path hw))
      simpa [List.map_map, Function.comp_def, hψφ] using hhom
    · rw [X.isEmbeddedSquares_iff_diag_ne]
      intro _ _ _ _ hsq
      exact (Y.isEmbeddedSquares_iff_diag_ne.1 hYcat.embeddedSquares) ((hφ_sq _ _ _ _).1 hsq)
    · rw [X.noSharedConsecutiveEdges_iff_corner_eq]
      intro _ _ _ _ _ _ h1 h2
      exact (Y.noSharedConsecutiveEdges_iff_corner_eq.1 hYcat.noSharedConsecutiveEdges)
        ((hφ_sq _ _ _ _).1 h1) ((hφ_sq _ _ _ _).1 h2)
    · intro _ _ _ _ _ _ _ _ _ hs12 hs23 hs13
      have h1 := (hφ_sq _ _ _ _).1 hs12
      have h2 := (hφ_sq _ _ _ _).1 hs23
      have h3 := (hφ_sq _ _ _ _).1 hs13
      rw [hφ_opp, hφ_opp] at h1 h2 h3
      obtain ⟨g₁, g₂, g₃, hg1, hg2, hg3⟩ := hYcat.threeSquareCyclesSpanCube h1 h2 h3
      refine ⟨ψ g₁, ψ g₂, ψ g₃, ?_, ?_, ?_⟩
      · simpa [hψ_opp, hψφ] using (hψ_sq _ _ _ _).1 hg1
      · simpa [hψ_opp, hψφ] using (hψ_sq _ _ _ _).1 hg2
      · simpa [hψ_opp, hψφ] using (hψ_sq _ _ _ _).1 hg3
  exact SquareComplex.isCATZeroGroup_of_cayley hS_fin hS_symm hS_one hR_mul hR_rot hR_rev hXcat

end MedianCayley

/-! ### 3. Forward Direction: Median Graphs Have $\mathrm{CAT}(0)$ Cube Completions -/

section ForwardChepoi
universe u
variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Every median graph's intrinsic cube completion `CubeCompletion G` is globally isometric to the
median cube realization `PaperLib.CubicalComplex.MedianCubeSpace` of its hyperplane embedding,
and is therefore a $\mathrm{CAT}(0)$ metric space. -/
theorem IsMedianGraph.isCATZeroSpace_cubeCompletion (hG : IsMedianGraph G) :
    let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hG.connected
    TauCeti.IsCATZeroSpace (CubeCompletion G) := by
  let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hG.connected
  let X := fourCycleSquareComplex G
  have hcat : X.IsCATZero := hG.isCATZero_fourCycleSquareComplex
  obtain ⟨v₀⟩ := hG.connected.nonempty
  let emb : V → (X.Hyperplane → Bool) := X.hyperplaneEmbed v₀
  let VH : Set (X.Hyperplane → Bool) := Set.range emb
  have : CubicalComplex.IsMedianCubeSet VH :=
    SquareComplex.isMedianCubeSet_range_hyperplaneEmbed hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀
  have hemb_inj : Function.Injective emb :=
    X.hyperplaneEmbed_injective hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀
  have hedge_flip : ∀ e : FourCycleEdge G,
      emb e.dst = CubicalComplex.flipCoord (emb e.src) (X.hyperplaneOf e) := by
    intro e; ext H
    have hxor := SquareComplex.hyperplaneEmbed_xor hcat.simplyConnected v₀
      (SquareComplex.isPath_singleton.2
        (show X.src e = e.src ∧ X.tgt e = e.dst from ⟨rfl, rfl⟩)) H
    change xor (emb e.src H) (emb e.dst H) = X.crossingParity [e] H at hxor
    by_cases hH : H = X.hyperplaneOf e
    · subst hH; rw [CubicalComplex.flipCoord_self]
      have hcp : X.crossingParity [e] (X.hyperplaneOf e) = true := by
        simp only [SquareComplex.crossingParity_cons, SquareComplex.crossingParity_nil,
          ↓reduceIte, Bool.not_false]
      rw [hcp] at hxor
      cases h1 : emb e.src (X.hyperplaneOf e) <;>
        cases h2 : emb e.dst (X.hyperplaneOf e) <;> simp_all
    · rw [CubicalComplex.flipCoord_ne _ hH]
      have hcp : X.crossingParity [e] H = false := by
        simp only [SquareComplex.crossingParity_cons, SquareComplex.crossingParity_nil,
          Ne.symm hH, ↓reduceIte]
      rw [hcp] at hxor
      cases h1 : emb e.src H <;> cases h2 : emb e.dst H <;> simp_all
  have hdist_eq : ∀ u w : V, G.dist u w = (CubicalComplex.diffSet (emb u) (emb w)).ncard := by
    intro u w
    have h := X.dist_eq_ncard_hyperplaneDiff hcat.simplyConnected hcat.embeddedSquares
        hcat.noSharedConsecutiveEdges hcat.threeSquareCyclesSpanCube v₀ u w
    rwa [oneSkeleton_fourCycleSquareComplex] at h
  have hadj_iff : ∀ u w : V,
      G.Adj u w ↔ ∃ h : X.Hyperplane, emb w = CubicalComplex.flipCoord (emb u) h := by
    intro u w; rw [← G.dist_eq_one_iff_adj, hdist_eq, Set.ncard_eq_one]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, funext fun k ↦ ?_⟩
      by_cases hk : k = h
      · subst hk; rw [CubicalComplex.flipCoord_self]
        have hmem : emb u k ≠ emb w k := by
          have : k ∈ CubicalComplex.diffSet (emb u) (emb w) := by rw [hh]; rfl
          exact this
        cases hu : emb u k <;> cases hw : emb w k <;> simp_all
      · rw [CubicalComplex.flipCoord_ne _ hk]
        by_contra hne
        have hmem : k ∈ CubicalComplex.diffSet (emb u) (emb w) := Ne.symm hne
        rw [hh] at hmem; exact hk hmem
    · rintro ⟨h, hh⟩; exact ⟨h, by rw [hh, CubicalComplex.diffSet_flipCoord_self]⟩
  let eV : V ≃ VH := Equiv.ofBijective (fun v ↦ ⟨emb v, v, rfl⟩)
    ⟨fun _ _ h ↦ hemb_inj (congrArg Subtype.val h),
      fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
  -- Every induced `n`-cube `φ` of `G` embeds as an exact `n`-subcube of `VH`.
  have hcube_axes : ∀ {n : ℕ} (φ : (Fin n → Bool) ↪ V), IsInducedCube G φ →
      ∃ hax : Fin n ↪ X.Hyperplane, ∀ (a : Fin n → Bool) (h : X.Hyperplane),
        emb (φ a) h = @dite _ (h ∈ Set.range hax) (Classical.propDecidable _)
          (fun hh ↦ xor (emb (φ (fun _ ↦ false)) h) (a hh.choose))
          (fun _ ↦ emb (φ (fun _ ↦ false)) h) := by
    intro n φ hφ
    let a₀ : Fin n → Bool := fun _ ↦ false
    let edgeAt (a : Fin n → Bool) (i : Fin n) : FourCycleEdge G :=
      ⟨φ a, φ (CubicalComplex.flipCoord a i), (hφ a _).2 ⟨i, rfl⟩⟩
    let hax_fun : Fin n → X.Hyperplane := fun i ↦ X.hyperplaneOf (edgeAt a₀ i)
    have hax_inj : Function.Injective hax_fun := fun i j hij ↦ by
      have hi := hedge_flip (edgeAt a₀ i)
      have hj := hedge_flip (edgeAt a₀ j)
      change emb (φ (CubicalComplex.flipCoord a₀ i)) =
        CubicalComplex.flipCoord (emb (φ a₀)) (hax_fun i) at hi
      change emb (φ (CubicalComplex.flipCoord a₀ j)) =
        CubicalComplex.flipCoord (emb (φ a₀)) (hax_fun j) at hj
      rw [hij] at hi
      have hfeq : CubicalComplex.flipCoord a₀ i = CubicalComplex.flipCoord a₀ j :=
        φ.injective (hemb_inj (hi.trans hj.symm))
      by_contra hne
      have := congrFun hfeq i
      rw [CubicalComplex.flipCoord_self, CubicalComplex.flipCoord_ne _ hne] at this
      exact Bool.not_ne_self _ this
    let hax : Fin n ↪ X.Hyperplane := ⟨hax_fun, hax_inj⟩
    -- Every edge along coordinate `i` lies in hyperplane `hax i`.
    have hedge_hyp : ∀ (a : Fin n → Bool) (i : Fin n),
        X.hyperplaneOf (edgeAt a i) = hax i := by
      have hind : ∀ k : ℕ, ∀ (a : Fin n → Bool),
          (Finset.univ.filter fun j ↦ a j = true).card = k →
          ∀ i : Fin n, X.hyperplaneOf (edgeAt a i) = hax i := by
        intro k; induction k with
        | zero =>
          intro a hk i
          have ha : a = a₀ := funext fun j ↦ by
            cases hj : a j
            · rfl
            · exfalso
              have hmem : j ∈ Finset.univ.filter (fun r ↦ a r = true) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
              have := Finset.card_pos.2 ⟨j, hmem⟩; omega
          subst ha; rfl
        | succ k ih =>
          intro a hk i
          by_cases hai : a i = true
          · let b := CubicalComplex.flipCoord a i
            have hb_card : (Finset.univ.filter fun j ↦ b j = true).card = k := by
              have heq : (Finset.univ.filter fun j ↦ b j = true) =
                  (Finset.univ.filter fun j ↦ a j = true).erase i := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, b]
                by_cases hji : j = i
                · subst hji; simp [hai]
                · simp [hji]
              rw [heq, Finset.card_erase_of_mem (by simp [hai]), hk]; omega
            have hopp : edgeAt a i = X.opp (edgeAt b i) := by
              apply FourCycleEdge.ext
              · simp [X, fourCycleSquareComplex, edgeAt, b]
              · simp [X, fourCycleSquareComplex, edgeAt, b]
            rw [hopp, X.hyperplaneOf_opp]
            exact ih b hb_card i
          · obtain ⟨j, hj⟩ := Finset.card_pos.1
              (by omega : 0 < (Finset.univ.filter fun j ↦ a j = true).card)
            have haj : a j = true := (Finset.mem_filter.1 hj).2
            have hji : j ≠ i := fun h ↦ hai (h ▸ haj)
            let b := CubicalComplex.flipCoord a j
            have hb_card : (Finset.univ.filter fun r ↦ b r = true).card = k := by
              have heq : (Finset.univ.filter fun r ↦ b r = true) =
                  (Finset.univ.filter fun r ↦ a r = true).erase j := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, b]
                by_cases hrj : r = j
                · subst hrj; simp [haj]
                · simp [hrj]
              rw [heq, Finset.card_erase_of_mem hj, hk]; omega
            have hcomm : CubicalComplex.flipCoord (CubicalComplex.flipCoord a i) j =
                CubicalComplex.flipCoord b i := funext fun r ↦ by
              by_cases hri : r = i
              · subst hri; simp [b, CubicalComplex.flipCoord_ne _ (Ne.symm hji)]
              · by_cases hrj : r = j
                · subst hrj; simp [b, CubicalComplex.flipCoord_ne _ hji]
                · simp [b, CubicalComplex.flipCoord_ne _ hri, CubicalComplex.flipCoord_ne _ hrj]
            have hsq : X.isSquare (edgeAt a i)
                (edgeAt (CubicalComplex.flipCoord a i) j)
                (X.opp (edgeAt b i)) (edgeAt b j) := by
              refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
              · change φ (CubicalComplex.flipCoord (CubicalComplex.flipCoord a i) j) =
                  φ (CubicalComplex.flipCoord b i); rw [hcomm]
              · change φ (CubicalComplex.flipCoord b j) = φ a
                rw [CubicalComplex.flipCoord_flipCoord]
              · intro heq
                have := congrFun (φ.injective heq) j
                change a j = CubicalComplex.flipCoord b i j at this
                rw [CubicalComplex.flipCoord_ne _ hji] at this
                simp [b, haj] at this
              · intro heq
                have := congrFun (φ.injective heq) i
                change CubicalComplex.flipCoord a i i = b i at this
                rw [CubicalComplex.flipCoord_self] at this
                have hbi : b i = a i := CubicalComplex.flipCoord_ne a (Ne.symm hji)
                rw [hbi] at this; exact Bool.not_ne_self _ this
            rw [X.hyperplaneOf_opposite_of_isSquare hsq, X.hyperplaneOf_opp]
            exact ih b hb_card i
      intro a i; exact hind _ a rfl i
    refine ⟨hax, fun a h ↦ ?_⟩
    have hind : ∀ k : ℕ, ∀ a : Fin n → Bool,
        (Finset.univ.filter fun j ↦ a j = true).card = k →
        emb (φ a) h = @dite _ (h ∈ Set.range hax) (Classical.propDecidable _)
          (fun hh ↦ xor (emb (φ a₀) h) (a hh.choose)) (fun _ ↦ emb (φ a₀) h) := by
      intro k; induction k with
      | zero =>
        intro a hk
        have ha : a = a₀ := funext fun j ↦ by
          cases hj : a j
          · rfl
          · exfalso
            have hmem : j ∈ Finset.univ.filter (fun r ↦ a r = true) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
            have := Finset.card_pos.2 ⟨j, hmem⟩; omega
        subst ha
        by_cases hh : h ∈ Set.range hax
        · rw [dite_eq_left hh]; simp [a₀]
        · rw [dite_eq_right hh]
      | succ k ih =>
        intro a hk
        obtain ⟨j, hj⟩ := Finset.card_pos.1
          (by omega : 0 < (Finset.univ.filter fun j ↦ a j = true).card)
        have haj : a j = true := (Finset.mem_filter.1 hj).2
        let b := CubicalComplex.flipCoord a j
        have hb_card : (Finset.univ.filter fun r ↦ b r = true).card = k := by
          have heq : (Finset.univ.filter fun r ↦ b r = true) =
              (Finset.univ.filter fun r ↦ a r = true).erase j := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, b]
            by_cases hrj : r = j
            · subst hrj; simp [haj]
            · simp [hrj]
          rw [heq, Finset.card_erase_of_mem hj, hk]; omega
        have hfl := hedge_flip (edgeAt b j)
        have hbj : CubicalComplex.flipCoord b j = a := CubicalComplex.flipCoord_flipCoord a j
        change emb (φ (CubicalComplex.flipCoord b j)) =
          CubicalComplex.flipCoord (emb (φ b)) (X.hyperplaneOf (edgeAt b j)) at hfl
        rw [hbj, hedge_hyp b j] at hfl
        have hih := ih b hb_card
        rw [congrFun hfl h]
        by_cases hh : h ∈ Set.range hax
        · rw [dite_eq_left hh] at hih ⊢
          let idx := hh.choose
          have hidx : hax idx = h := hh.choose_spec
          by_cases hji : idx = j
          · have hax_eq_h : hax j = h := hji ▸ hidx
            rw [hax_eq_h, CubicalComplex.flipCoord_self, hih]
            have hbj_f : b hh.choose = false := by
              change b idx = false; rw [hji]; simp [b, haj]
            have haj_t : a hh.choose = true := by change a idx = true; rw [hji]; exact haj
            rw [hbj_f, haj_t]; simp
          · have hne : h ≠ hax j := fun heq ↦ hji (hax.injective (hidx.trans heq))
            rw [CubicalComplex.flipCoord_ne _ hne, hih]
            congr 1; exact CubicalComplex.flipCoord_ne a hji
        · rw [dite_eq_right hh] at hih ⊢
          have hne : h ≠ hax j := fun heq ↦ hh ⟨j, heq.symm⟩
          rw [CubicalComplex.flipCoord_ne _ hne, hih]
    exact hind _ a rfl
  -- Canonical weight map `MedianCubeSpace VH → (V → ℝ)`.
  let toWeight (x : PaperLib.CubicalComplex.MedianCubeSpace VH) (v : V) : ℝ :=
    ∏ᶠ h : X.Hyperplane, if emb v h then x.coord h else 1 - x.coord h
  have htoWeight_eq : ∀ (x : PaperLib.CubicalComplex.MedianCubeSpace VH) (n : ℕ)
      (φ : (Fin n → Bool) ↪ V)
      (tx : Fin n → ℝ) (S : Set X.Hyperplane) (hS_fin : S.Finite) (e : Fin n ≃ S),
      (∀ i, tx i = x.coord (e i).val) →
      (∀ h ∉ S, x.coord h = 0 ∨ x.coord h = 1) →
      (∀ a h, emb (φ a) h = @dite _ (h ∈ S) (Classical.propDecidable _)
        (fun hh ↦ a (e.symm ⟨h, hh⟩)) (fun _ ↦ decide (x.coord h = 1))) →
      toWeight x = cubePoint φ tx := by
    intro x n φ tx S hS_fin e htx hS01 hφ_emb
    ext v
    have hmulSupp_fin : ∀ u : V, (Function.mulSupport fun h : X.Hyperplane ↦
        if emb u h then x.coord h else 1 - x.coord h).Finite := fun u ↦ by
      refine ((CubicalComplex.IsMedianCubeSet.finite_diffSet (V := VH)
        ⟨u, rfl⟩ x.floor_mem).union x.finite_fracSupp).subset fun h hh ↦ ?_
      rw [Function.mem_mulSupport] at hh
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have heq_fl : emb u h = x.floor h := by
        by_contra hne; exact hnot.1 hne
      have h01 : x.coord h = 0 ∨ x.coord h = 1 := by
        have hm := x.coord_mem_Icc h
        have hf : ¬ (0 < x.coord h ∧ x.coord h < 1) := hnot.2
        rcases lt_or_eq_of_le hm.1 with hlt | heq
        · rcases lt_or_eq_of_le hm.2 with hlt2 | heq2
          · exact False.elim (hf ⟨hlt, hlt2⟩)
          · exact Or.inr heq2
        · exact Or.inl heq.symm
      rcases h01 with h0 | h1
      · have hfl0 : x.floor h = false :=
          PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_false_iff.2 (by linarith)
        rw [heq_fl, hfl0, h0] at hh; simp at hh
      · have hfl1 : x.floor h = true :=
          PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_true_iff.2 h1
        rw [heq_fl, hfl1, h1] at hh; simp at hh
    by_cases hv : v ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hv
      rw [cubePoint_apply_eq]; dsimp only [toWeight]
      have hsub : (Function.mulSupport fun h : X.Hyperplane ↦
          if emb (φ a) h then x.coord h else 1 - x.coord h) ⊆ S := by
        intro h hh; by_contra hnot
        rw [Function.mem_mulSupport, hφ_emb, dite_eq_right hnot] at hh
        rcases hS01 h hnot with h0 | h1
        · simp [h0] at hh
        · simp [h1] at hh
      have : Fintype S := hS_fin.fintype
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hS_fin.toFinset)
        (fun h hh ↦ hS_fin.mem_toFinset.2 (hsub hh))]
      have hsub2 : ∏ h ∈ hS_fin.toFinset, (if emb (φ a) h then x.coord h else 1 - x.coord h) =
          ∏ h : S, if emb (φ a) h.val then x.coord h.val else 1 - x.coord h.val :=
        Finset.prod_subtype hS_fin.toFinset (fun _ ↦ hS_fin.mem_toFinset)
          (fun h ↦ if emb (φ a) h then x.coord h else 1 - x.coord h)
      rw [hsub2]
      refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
      change (if a i then tx i else 1 - tx i) =
        if emb (φ a) (e i).val then x.coord (e i).val else 1 - x.coord (e i).val
      rw [hφ_emb, dite_eq_left (e i).property, Subtype.coe_eta, Equiv.symm_apply_apply, htx i]
    · rw [cubePoint_apply_of_not_mem _ _ hv]; dsimp only [toWeight]
      have hex : ∃ h ∉ S, emb v h ≠ decide (x.coord h = 1) := by
        by_contra hall; push Not at hall
        let a : Fin n → Bool := fun i ↦ emb v (e i).val
        have hveq : emb v = emb (φ a) := funext fun h ↦ by
          by_cases hh : h ∈ S
          · rw [hφ_emb, dite_eq_left hh]; simp [a]
          · rw [hφ_emb, dite_eq_right hh]; exact hall h hh
        exact hv ⟨a, (hemb_inj hveq).symm⟩
      obtain ⟨h₀, hh₀, hne⟩ := hex
      have hfac0 : (if emb v h₀ then x.coord h₀ else 1 - x.coord h₀) = 0 := by
        rcases hS01 h₀ hh₀ with h0 | h1
        · rw [h0] at hne ⊢
          have : emb v h₀ = true := by cases h : emb v h₀ <;> simp_all
          simp [this]
        · rw [h1] at hne ⊢
          have : emb v h₀ = false := by cases h : emb v h₀ <;> simp_all
          simp [this]
      rw [finprod_eq_prod _ (hmulSupp_fin v)]
      have hmem : h₀ ∈ (hmulSupp_fin v).toFinset := by
        rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, hfac0]; exact zero_ne_one
      exact Finset.prod_eq_zero hmem hfac0
  -- Pairwise subcube extraction for `InSameCube x y`.
  have hsubcube_pair : ∀ (x y : PaperLib.CubicalComplex.MedianCubeSpace VH),
      PaperLib.CubicalComplex.MedianCubeSpace.InSameCube x y →
      ∃ (n : ℕ) (φ : (Fin n → Bool) ↪ V) (tx ty : Fin n → ℝ)
        (S : Set X.Hyperplane) (_ : S.Finite) (e : Fin n ≃ S),
        IsInducedCube G φ ∧
        (∀ i, tx i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, ty i ∈ Icc (0 : ℝ) 1) ∧
        toWeight x = cubePoint φ tx ∧ toWeight y = cubePoint φ ty ∧
        PaperLib.CubicalComplex.MedianCubeSpace.l2Dist x y =
          Real.sqrt (∑ i : Fin n, (tx i - ty i) ^ 2) ∧
        (∀ i, tx i = x.coord (e i).val) ∧ (∀ h ∉ S, x.coord h = 0 ∨ x.coord h = 1) ∧
        (∀ a h, emb (φ a) h = @dite _ (h ∈ S) (Classical.propDecidable _)
          (fun hh ↦ a (e.symm ⟨h, hh⟩)) (fun _ ↦ decide (x.coord h = 1))) := by
    intro x y hxy
    let S : Set X.Hyperplane := {h | x.coord h ≠ y.coord h ∨
      (0 < x.coord h ∧ x.coord h < 1) ∨ (0 < y.coord h ∧ y.coord h < 1)}
    have hS_fin : S.Finite := by
      refine (((CubicalComplex.IsMedianCubeSet.finite_diffSet x.floor_mem y.floor_mem).union
        x.finite_fracSupp).union y.finite_fracSupp).subset fun h hh ↦ ?_
      rcases hh with hne | hx_fr | hy_fr
      · by_cases hx : 0 < x.coord h ∧ x.coord h < 1
        · exact Or.inl (Or.inr hx)
        · by_cases hy : 0 < y.coord h ∧ y.coord h < 1
          · exact Or.inr hy
          · left; left
            have h01x : x.coord h = 0 ∨ x.coord h = 1 := by
              have hm := x.coord_mem_Icc h
              rcases lt_or_eq_of_le hm.1 with h1 | h0
              · rcases lt_or_eq_of_le hm.2 with h2 | h1'
                · exact False.elim (hx ⟨h1, h2⟩)
                · exact Or.inr h1'
              · exact Or.inl h0.symm
            have h01y : y.coord h = 0 ∨ y.coord h = 1 := by
              have hm := y.coord_mem_Icc h
              rcases lt_or_eq_of_le hm.1 with h1 | h0
              · rcases lt_or_eq_of_le hm.2 with h2 | h1'
                · exact False.elim (hy ⟨h1, h2⟩)
                · exact Or.inr h1'
              · exact Or.inl h0.symm
            rcases h01x with hx0 | hx1 <;> rcases h01y with hy0 | hy1
            · exact absurd (hx0.trans hy0.symm) hne
            · change x.floor h ≠ y.floor h
              rw [PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_false_iff.2 (by linarith),
                PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_true_iff.2 hy1]; decide
            · change x.floor h ≠ y.floor h
              rw [PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_true_iff.2 hx1,
                PaperLib.CubicalComplex.MedianCubeSpace.floor_eq_false_iff.2 (by linarith)]; decide
            · exact absurd (hx1.trans hy1.symm) hne
      · exact Or.inl (Or.inr hx_fr)
      · exact Or.inr hy_fr
    have : Fintype S := hS_fin.fintype
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    have hS01x : ∀ h ∉ S, x.coord h = 0 ∨ x.coord h = 1 := fun h hn ↦ by
      have hm := x.coord_mem_Icc h
      rcases lt_or_eq_of_le hm.1 with hlt | h0
      · rcases lt_or_eq_of_le hm.2 with hlt2 | h1
        · exact False.elim (hn (Or.inr (Or.inl ⟨hlt, hlt2⟩)))
        · exact Or.inr h1
      · exact Or.inl h0.symm
    have hS01y : ∀ h ∉ S, y.coord h = 0 ∨ y.coord h = 1 := fun h hn ↦ by
      have hm := y.coord_mem_Icc h
      rcases lt_or_eq_of_le hm.1 with hlt | h0
      · rcases lt_or_eq_of_le hm.2 with hlt2 | h1
        · exact False.elim (hn (Or.inr (Or.inr ⟨hlt, hlt2⟩)))
        · exact Or.inr h1
      · exact Or.inl h0.symm
    have hSxy : ∀ h ∉ S, x.coord h = y.coord h := fun h hn ↦
      by_contra fun hne ↦ hn (Or.inl hne)
    have hmem_VH : ∀ a : Fin (Fintype.card S) → Bool,
        (fun h : X.Hyperplane ↦ @dite _ (h ∈ S) (Classical.propDecidable _)
          (fun hh ↦ a (e.symm ⟨h, hh⟩)) (fun _ ↦ decide (x.coord h = 1))) ∈ VH := by
      intro a
      refine hxy _ (fun h hx0 hy0 ↦ ?_) (fun h hx1 hy1 ↦ ?_)
      · have hn : h ∉ S := fun hs ↦ by
          rcases hs with hne | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne (hx0.trans hy0.symm)
          · linarith
          · linarith
        rw [dite_eq_right hn]; simp [hx0]
      · have hn : h ∉ S := fun hs ↦ by
          rcases hs with hne | ⟨_, h1⟩ | ⟨_, h1⟩
          · exact hne (hx1.trans hy1.symm)
          · linarith
          · linarith
        rw [dite_eq_right hn]; simp [hx1]
    let φ : (Fin (Fintype.card S) → Bool) ↪ V :=
      ⟨fun a ↦ eV.symm ⟨_, hmem_VH a⟩, fun a b hab ↦ funext fun i ↦ by
        have h := congrFun (congrArg Subtype.val (eV.symm.injective hab)) (e i).val
        dsimp only at h
        rw [dite_eq_left (e i).property, dite_eq_left (e i).property] at h
        simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using h⟩
    have hφ_emb : ∀ a h, emb (φ a) h = @dite _ (h ∈ S) (Classical.propDecidable _)
        (fun hh ↦ a (e.symm ⟨h, hh⟩)) (fun _ ↦ decide (x.coord h = 1)) := fun a h ↦
      congrFun (congrArg Subtype.val (eV.apply_symm_apply ⟨_, hmem_VH a⟩)) h
    have hφ_emb_y : ∀ a h, emb (φ a) h = @dite _ (h ∈ S) (Classical.propDecidable _)
        (fun hh ↦ a (e.symm ⟨h, hh⟩)) (fun _ ↦ decide (y.coord h = 1)) := fun a h ↦ by
      rw [hφ_emb]
      by_cases hh : h ∈ S
      · rw [dite_eq_left hh, dite_eq_left hh]
      · rw [dite_eq_right hh, dite_eq_right hh, hSxy h hh]
    have hφ_ind : IsInducedCube G φ := fun a b ↦ by
      rw [hadj_iff]
      constructor
      · rintro ⟨h, hh⟩
        by_cases hS : h ∈ S
        · refine ⟨e.symm ⟨h, hS⟩, funext fun i ↦ ?_⟩
          have := congrFun hh (e i).val
          by_cases hi : i = e.symm ⟨h, hS⟩
          · subst hi
            rw [CubicalComplex.flipCoord_self]
            have heeq : (e (e.symm ⟨h, hS⟩)).val = h := by simp
            rw [heeq, CubicalComplex.flipCoord_self, hφ_emb, hφ_emb,
              dite_eq_left hS, dite_eq_left hS] at this
            exact this
          · have hne : (e i).val ≠ h := fun heq ↦ hi ((e.eq_symm_apply).2 (Subtype.ext heq))
            rw [CubicalComplex.flipCoord_ne _ hne, hφ_emb, hφ_emb,
              dite_eq_left (e i).property, dite_eq_left (e i).property] at this
            rw [CubicalComplex.flipCoord_ne _ hi]
            simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using this
        · exfalso
          have := congrFun hh h
          rw [CubicalComplex.flipCoord_self, hφ_emb, hφ_emb, dite_eq_right hS,
            dite_eq_right hS] at this
          exact Bool.not_ne_self _ this.symm
      · rintro ⟨i, rfl⟩
        refine ⟨(e i).val, funext fun h ↦ ?_⟩
        by_cases hh : h = (e i).val
        · subst hh; rw [CubicalComplex.flipCoord_self, hφ_emb, hφ_emb, dite_eq_left (e i).property,
            dite_eq_left (e i).property]
          simp only [Subtype.coe_eta, Equiv.symm_apply_apply, CubicalComplex.flipCoord_self]
        · rw [CubicalComplex.flipCoord_ne _ hh, hφ_emb, hφ_emb]
          by_cases hS : h ∈ S
          · rw [dite_eq_left hS, dite_eq_left hS]
            have hne : e.symm ⟨h, hS⟩ ≠ i := fun heq ↦ hh (by rw [← heq]; simp)
            rw [CubicalComplex.flipCoord_ne _ hne]
          · rw [dite_eq_right hS, dite_eq_right hS]
    refine ⟨Fintype.card S, φ, fun i ↦ x.coord (e i).val, fun i ↦ y.coord (e i).val,
      S, hS_fin, e, hφ_ind, fun i ↦ x.coord_mem_Icc _, fun i ↦ y.coord_mem_Icc _,
      htoWeight_eq x _ φ _ S hS_fin e (fun _ ↦ rfl) hS01x hφ_emb,
      htoWeight_eq y _ φ _ S hS_fin e (fun _ ↦ rfl) hS01y hφ_emb_y, ?_,
      fun _ ↦ rfl, hS01x, hφ_emb⟩
    rw [PaperLib.CubicalComplex.MedianCubeSpace.l2Dist_def]
    congr 1
    have hsupp_sub :
        (Function.support fun h : X.Hyperplane ↦ (x.coord h - y.coord h) ^ 2) ⊆ S := by
      intro h hh; rw [Function.mem_support] at hh
      exact Or.inl fun heq ↦ hh (by simp [heq])
    rw [finsum_eq_sum_of_support_subset _ (s := hS_fin.toFinset)
      (fun h hh ↦ hS_fin.mem_toFinset.2 (hsupp_sub hh))]
    rw [Finset.sum_subtype hS_fin.toFinset (fun h ↦ hS_fin.mem_toFinset)
      (fun h ↦ (x.coord h - y.coord h) ^ 2)]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  -- Forward map `toCube : MedianCubeSpace VH → CubeCompletion G`.
  let toCube (x : PaperLib.CubicalComplex.MedianCubeSpace VH) : CubeCompletion G :=
    ⟨toWeight x, by
      obtain ⟨n, φ, tx, _, _, _, _, hφ, htx, _, hwx, _, _, _, _, _⟩ :=
        hsubcube_pair x x (PaperLib.CubicalComplex.MedianCubeSpace.inSameCube_refl x)
      exact ⟨n, φ, tx, hφ, htx, hwx⟩⟩
  -- Inverse map `fromCube : CubeCompletion G → MedianCubeSpace VH` on any induced cube.
  have hfrom_cube : ∀ {n : ℕ} (φ : (Fin n → Bool) ↪ V) (hφ : IsInducedCube G φ)
      (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1),
      ∃ x : PaperLib.CubicalComplex.MedianCubeSpace VH, toWeight x = cubePoint φ t ∧
        ∀ (s : Fin n → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1),
          ∃ y : PaperLib.CubicalComplex.MedianCubeSpace VH, toWeight y = cubePoint φ s ∧
            PaperLib.CubicalComplex.MedianCubeSpace.InSameCube x y ∧
            PaperLib.CubicalComplex.MedianCubeSpace.l2Dist x y =
              Real.sqrt (∑ i : Fin n, (t i - s i) ^ 2) := by
    intro n φ hφ t ht
    obtain ⟨hax, hax_eq⟩ := hcube_axes φ hφ
    let a₀ : Fin n → Bool := fun _ ↦ false
    let mkPt (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
        PaperLib.CubicalComplex.MedianCubeSpace VH :=
      { coord := fun h ↦ @dite _ (h ∈ Set.range hax) (Classical.propDecidable _)
          (fun hh ↦ if emb (φ a₀) h then 1 - u hh.choose else u hh.choose)
          (fun _ ↦ if emb (φ a₀) h then 1 else 0)
        coord_mem_Icc := fun h ↦ by
          by_cases hh : h ∈ Set.range hax
          · rw [dite_eq_left hh]
            cases emb (φ a₀) h
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hu _
            · simp only [↓reduceIte]
              have := hu hh.choose; exact ⟨by linarith [this.2], by linarith [this.1]⟩
          · rw [dite_eq_right hh]; cases emb (φ a₀) h <;> simp
        finite_fracSupp := by
          refine (Set.finite_range hax).subset fun h hh ↦ ?_
          by_contra hn
          change 0 < _ ∧ _ < 1 at hh
          rw [dite_eq_right hn] at hh
          cases h0 : emb (φ a₀) h <;> simp [h0] at hh
        rounding_mem := fun r h0 h1 ↦ by
          let a : Fin n → Bool := fun i ↦ xor (emb (φ a₀) (hax i)) (r (hax i))
          refine ⟨φ a, funext fun h ↦ ?_⟩
          rw [hax_eq a h]
          by_cases hh : h ∈ Set.range hax
          · rw [dite_eq_left hh]
            have hcho : hax hh.choose = h := hh.choose_spec
            dsimp only [a]; rw [hcho]
            cases emb (φ a₀) h <;> cases r h <;> rfl
          · rw [dite_eq_right hh]
            cases h0b : emb (φ a₀) h
            · exact (h0 h (by rw [dite_eq_right hh, h0b]; rfl)).symm
            · exact (h1 h (by rw [dite_eq_right hh, h0b]; rfl)).symm }
    have hmk_wt : ∀ (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1),
        toWeight (mkPt u hu) = cubePoint φ u := by
      intro u hu
      let e : Fin n ≃ Set.range hax := Equiv.ofBijective (fun i ↦ ⟨hax i, i, rfl⟩)
        ⟨fun _ _ h ↦ hax.injective (congrArg Subtype.val h),
          fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
      ext v
      have hfin_supp : (Function.mulSupport fun h : X.Hyperplane ↦
          if emb v h then (mkPt u hu).coord h else 1 - (mkPt u hu).coord h).Finite := by
        refine ((CubicalComplex.IsMedianCubeSet.finite_diffSet (V := VH)
          ⟨v, rfl⟩ ⟨φ a₀, rfl⟩).union (Set.finite_range hax)).subset fun h hh ↦ ?_
        rw [Function.mem_mulSupport] at hh
        by_contra hnot; rw [mem_union, not_or] at hnot
        have heq : emb v h = emb (φ a₀) h := by by_contra hne; exact hnot.1 hne
        dsimp only [mkPt] at hh
        rw [dite_eq_right hnot.2, heq] at hh
        cases hb : emb (φ a₀) h <;> simp [hb] at hh
      by_cases hv : v ∈ Set.range φ
      · obtain ⟨a, rfl⟩ := hv
        rw [cubePoint_apply_eq]; dsimp only [toWeight]
        have hsub : (Function.mulSupport fun h : X.Hyperplane ↦
            if emb (φ a) h then (mkPt u hu).coord h else 1 - (mkPt u hu).coord h) ⊆
            Set.range hax := by
          intro h hh; by_contra hn
          rw [Function.mem_mulSupport, hax_eq a h, dite_eq_right hn] at hh
          dsimp only [mkPt] at hh
          rw [dite_eq_right hn] at hh
          change ¬(if emb (φ a₀) h = true then if emb (φ a₀) h = true then (1 : ℝ) else 0
            else 1 - if emb (φ a₀) h = true then 1 else 0) = 1 at hh
          cases hb : emb (φ a₀) h <;> simp [hb] at hh
        have : Fintype (Set.range hax) := (Set.finite_range hax).fintype
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := (Set.finite_range hax).toFinset)
          (fun h hh ↦ (Set.finite_range hax).mem_toFinset.2 (hsub hh))]
        rw [Finset.prod_subtype (Set.finite_range hax).toFinset
          (fun _ ↦ (Set.finite_range hax).mem_toFinset)]
        refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
        have hmem : hax i ∈ Set.range hax := ⟨i, rfl⟩
        have hcho : hmem.choose = i := hax.injective hmem.choose_spec
        change (if a i then u i else 1 - u i) =
          if emb (φ a) (hax i) then (mkPt u hu).coord (hax i) else 1 - (mkPt u hu).coord (hax i)
        rw [hax_eq a (hax i), dite_eq_left hmem, hcho]
        dsimp only [mkPt]
        rw [dite_eq_left hmem, hcho]
        cases emb (φ a₀) (hax i) <;> cases a i <;> simp
      · rw [cubePoint_apply_of_not_mem _ _ hv]; dsimp only [toWeight]
        have hex : ∃ h ∉ Set.range hax, emb v h ≠ emb (φ a₀) h := by
          by_contra hall; push Not at hall
          let a : Fin n → Bool := fun i ↦ xor (emb (φ a₀) (hax i)) (emb v (hax i))
          have hveq : emb v = emb (φ a) := funext fun h ↦ by
            rw [hax_eq a h]
            by_cases hh : h ∈ Set.range hax
            · rw [dite_eq_left hh]
              have hcho : hax hh.choose = h := hh.choose_spec
              dsimp only [a]; rw [hcho]
              cases emb (φ a₀) h <;> cases emb v h <;> rfl
            · rw [dite_eq_right hh]; exact hall h hh
          exact hv ⟨a, (hemb_inj hveq).symm⟩
        obtain ⟨h₀, hh₀, hne⟩ := hex
        have hfac0 :
            (if emb v h₀ then (mkPt u hu).coord h₀ else 1 - (mkPt u hu).coord h₀) = 0 := by
          dsimp only [mkPt]; rw [dite_eq_right hh₀]
          cases hv0 : emb v h₀ <;> cases ha0 : emb (φ a₀) h₀
          · exact False.elim (hne (hv0.trans ha0.symm))
          · simp
          · simp
          · exact False.elim (hne (hv0.trans ha0.symm))
        rw [finprod_eq_prod _ hfin_supp]
        exact Finset.prod_eq_zero ((hfin_supp.mem_toFinset).2 (by
          rw [Function.mem_mulSupport, hfac0]; exact zero_ne_one)) hfac0
    refine ⟨mkPt t ht, hmk_wt t ht, fun s hs ↦ ⟨mkPt s hs, hmk_wt s hs, ?_, ?_⟩⟩
    · intro r h0 h1
      let a : Fin n → Bool := fun i ↦ xor (emb (φ a₀) (hax i)) (r (hax i))
      refine ⟨φ a, funext fun h ↦ ?_⟩
      rw [hax_eq a h]
      by_cases hh : h ∈ Set.range hax
      · rw [dite_eq_left hh]; dsimp only [a]; rw [hh.choose_spec]
        cases emb (φ a₀) h <;> cases r h <;> rfl
      · rw [dite_eq_right hh]
        cases h0b : emb (φ a₀) h
        · exact (h0 h (by dsimp only [mkPt]; rw [dite_eq_right hh, h0b]; rfl)
            (by dsimp only [mkPt]; rw [dite_eq_right hh, h0b]; rfl)).symm
        · exact (h1 h (by dsimp only [mkPt]; rw [dite_eq_right hh, h0b]; rfl)
            (by dsimp only [mkPt]; rw [dite_eq_right hh, h0b]; rfl)).symm
    · rw [PaperLib.CubicalComplex.MedianCubeSpace.l2Dist_def]; congr 1
      have hsub : (Function.support fun h : X.Hyperplane ↦
          ((mkPt t ht).coord h - (mkPt s hs).coord h) ^ 2) ⊆ Set.range hax := by
        intro h hh; rw [Function.mem_support] at hh
        by_contra hn; apply hh
        dsimp only [mkPt]; rw [dite_eq_right hn, dite_eq_right hn]; ring
      have : Fintype (Set.range hax) := (Set.finite_range hax).fintype
      let e : Fin n ≃ Set.range hax := Equiv.ofBijective (fun i ↦ ⟨hax i, i, rfl⟩)
        ⟨fun _ _ h ↦ hax.injective (congrArg Subtype.val h),
          fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
      rw [finsum_eq_sum_of_support_subset _ (s := (Set.finite_range hax).toFinset)
        (fun h hh ↦ (Set.finite_range hax).mem_toFinset.2 (hsub hh))]
      rw [Finset.sum_subtype (Set.finite_range hax).toFinset
        (fun _ ↦ (Set.finite_range hax).mem_toFinset) _]
      refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
      have hmem : hax i ∈ Set.range hax := ⟨i, rfl⟩
      have hcho : hmem.choose = i := hax.injective hmem.choose_spec
      change (t i - s i) ^ 2 = ((mkPt t ht).coord (hax i) - (mkPt s hs).coord (hax i)) ^ 2
      dsimp only [mkPt]; rw [dite_eq_left hmem, dite_eq_left hmem, hcho]
      cases emb (φ a₀) (hax i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; ring
  have hsum_coord : ∀ {n : ℕ} (t : Fin n → ℝ) (i : Fin n),
      ∑ a : Fin n → Bool, (if a i then cubeProdWeight t a else 0) = t i := by
    intro n t i
    let e : {a : Fin n → Bool // a i = true} ≃ ({j : Fin n // j ≠ i} → Bool) :=
      { toFun := fun a j ↦ a.val j.val
        invFun := fun f ↦ ⟨fun j ↦ if hj : j = i then true else f ⟨j, hj⟩, by simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [ha]
          · simp [hj])
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
    have hsub :
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a i = true), cubeProdWeight t a =
        ∑ a : {a : Fin n → Bool // a i = true}, cubeProdWeight t a.val :=
      Finset.sum_subtype (Finset.univ.filter fun a : Fin n → Bool ↦ a i = true)
        (fun _ ↦ by simp) (fun a ↦ cubeProdWeight t a)
    rw [← Finset.sum_filter, hsub]
    have h1 : ∀ a : {a : Fin n → Bool // a i = true},
        cubeProdWeight t a.val = t i * ∏ j : {j : Fin n // j ≠ i},
          if e a j then t j.val else 1 - t j.val := by
      intro ⟨a, ha⟩; rw [cubeProdWeight_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      dsimp only; simp only [ha, ↓reduceIte]; congr 1
      exact Finset.prod_subtype (Finset.univ.erase i) (fun _ ↦ by simp)
        (fun j ↦ if a j then t j else 1 - t j)
    simp_rw [h1, ← Finset.mul_sum]
    have hsum : (∑ a : {a : Fin n → Bool // a i = true},
        ∏ j : {j : Fin n // j ≠ i}, if e a j then t j.val else 1 - t j.val) = 1 := by
      rw [Fintype.sum_equiv e _ (fun f ↦ ∏ j : {j : Fin n // j ≠ i},
        if f j then t j.val else 1 - t j.val) (fun _ ↦ rfl)]
      have hp := (Fintype.prod_sum
        (fun (j : {j : Fin n // j ≠ i}) (b : Bool) ↦ if b then t j.val else 1 - t j.val)).symm
      simpa [Fintype.sum_bool] using hp
    rw [hsum, mul_one]
  have htoCube_inj : Function.Injective toCube := fun x y hxy ↦ by
    have hwt : toWeight x = toWeight y := congrArg CubeCompletion.weight hxy
    ext h
    have hmarg : ∀ z : PaperLib.CubicalComplex.MedianCubeSpace VH,
        z.coord h = ∑ᶠ v : V, if emb v h then toWeight z v else 0 := fun z ↦ by
      obtain ⟨n, φ, tz, _, S, _, e, _, _, _, hwz, _, _, htz_eq, hS01z, hφ_emb⟩ :=
        hsubcube_pair z z (PaperLib.CubicalComplex.MedianCubeSpace.inSameCube_refl z)
      have : Fintype (Set.range φ) := (Set.finite_range φ).fintype
      let eφ : (Fin n → Bool) ≃ Set.range φ :=
        Equiv.ofBijective (fun a ↦ ⟨φ a, a, rfl⟩)
        ⟨fun _ _ heq ↦ φ.injective (congrArg Subtype.val heq),
          fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
      rw [finsum_eq_sum_of_support_subset _ (s := (Set.finite_range φ).toFinset)
        (fun v hv ↦ (Set.finite_range φ).mem_toFinset.2 (by
          rw [Function.mem_support] at hv; by_contra hn
          apply hv; rw [hwz, cubePoint_apply_of_not_mem _ _ hn]; simp))]
      rw [Finset.sum_subtype (Set.finite_range φ).toFinset
        (fun _ ↦ (Set.finite_range φ).mem_toFinset) _]
      rw [← Fintype.sum_equiv eφ _ _ (fun a ↦ by
        change (if emb (φ a) h then cubeProdWeight tz a else 0) =
          if emb (φ a) h then toWeight z (φ a) else 0
        rw [hwz, cubePoint_apply_eq])]
      by_cases hh : h ∈ S
      · simp_rw [hφ_emb, dite_eq_left hh]
        rw [hsum_coord tz (e.symm ⟨h, hh⟩), htz_eq]
        simp
      · simp_rw [hφ_emb, dite_eq_right hh]
        rcases hS01z h hh with h0 | h1
        · simp [h0]
        · simp [h1, sum_cubeProdWeight]
    rw [hmarg x, hmarg y, hwt]
  have htoCube_surj : Function.Surjective toCube := fun p ↦ by
    obtain ⟨n, φ, t, hφ, ht, hp⟩ := p.exists_cube
    obtain ⟨x, hx, _⟩ := hfrom_cube φ hφ t ht
    exact ⟨x, CubeCompletion.ext (hx.trans hp.symm)⟩
  have hdist_le : ∀ x y : PaperLib.CubicalComplex.MedianCubeSpace VH,
      Dist.dist (toCube x) (toCube y) ≤ Dist.dist x y := by
    intro x y
    rw [PaperLib.CubicalComplex.MedianCubeSpace.dist_eq_cubeChainDist]
    change CubeCompletion.chainDist (toCube x) (toCube y) ≤
      PaperLib.CubicalComplex.MedianCubeSpace.cubeChainDist x y
    refine le_csInf ?_ ?_
    · obtain ⟨l, hl⟩ := PaperLib.CubicalComplex.MedianCubeSpace.exists_isCubeChain x y
      exact ⟨_, l, hl, rfl⟩
    · rintro _ ⟨l, hl, rfl⟩
      have hch : ∀ {a b : PaperLib.CubicalComplex.MedianCubeSpace VH}
          {l : List (PaperLib.CubicalComplex.MedianCubeSpace VH)},
          PaperLib.CubicalComplex.MedianCubeSpace.IsCubeChain a b l →
          CubeCompletion.HasChain (toCube a) (toCube b)
            (PaperLib.CubicalComplex.MedianCubeSpace.chainLength a b l) := by
        intro a b l hl; induction l generalizing a with
        | nil =>
          obtain ⟨n, φ, ta, tb, _, _, _, hφ, hta, htb, ha, hb, hl2, _, _, _⟩ :=
            hsubcube_pair a b hl
          exact .single ⟨n, φ, ta, tb, hφ, hta, htb, ha, hb, hl2⟩
        | cons c t ih =>
          obtain ⟨n, φ, ta, tc, _, _, _, hφ, hta, htc, ha, hc, hl2, _, _, _⟩ :=
            hsubcube_pair a c hl.1
          have hst : CubeCompletion.CubeStep (toCube a) (toCube c) (a.l2Dist c) :=
            ⟨n, φ, ta, tc, hφ, hta, htc, ha, hc, hl2⟩
          exact .cons hst (ih hl.2)
      exact CubeCompletion.chainDist_le_of_hasChain (hch hl)
  have hdist_ge : ∀ x y : PaperLib.CubicalComplex.MedianCubeSpace VH,
      Dist.dist x y ≤ Dist.dist (toCube x) (toCube y) := by
    intro x y
    change Dist.dist x y ≤ CubeCompletion.chainDist (toCube x) (toCube y)
    have hne_ch : {L | CubeCompletion.HasChain (toCube x) (toCube y) L}.Nonempty :=
      CubeCompletion.exists_hasChain_of_connected hG.connected _ _
    refine le_csInf hne_ch ?_
    intro L hL
    have hch : ∀ {p q : CubeCompletion G} {L : ℝ}, CubeCompletion.HasChain p q L →
        ∀ a b : PaperLib.CubicalComplex.MedianCubeSpace VH,
          toCube a = p → toCube b = q → Dist.dist a b ≤ L := by
      intro p q L hc; induction hc with
      | refl _ =>
        intro a b ha hb; rw [htoCube_inj (ha.trans hb.symm), _root_.dist_self]
      | @cons p₁ p₂ p₃ r L' hstep _ ih =>
        intro a b ha hb
        obtain ⟨c, hc⟩ := htoCube_surj p₂
        have hstep_le : Dist.dist a c ≤ r := by
          obtain ⟨n, φ, tp₁, tp₂, hφ, htp₁, htp₂, hp₁, hp₂, rfl⟩ := hstep
          obtain ⟨a', ha', hrest⟩ := hfrom_cube φ hφ tp₁ htp₁
          obtain ⟨c', hc', hsame, hl2⟩ := hrest tp₂ htp₂
          have ha_eq : a' = a := htoCube_inj (CubeCompletion.ext
            ((ha'.trans hp₁.symm).trans (congrArg CubeCompletion.weight ha).symm))
          have hc_eq : c' = c := htoCube_inj (CubeCompletion.ext
            ((hc'.trans hp₂.symm).trans (congrArg CubeCompletion.weight hc).symm))
          subst ha_eq; subst hc_eq
          exact le_of_eq ((PaperLib.CubicalComplex.MedianCubeSpace.dist_eq_l2Dist_of_inSameCube
            hsame).trans hl2)
        exact (_root_.dist_triangle a c b).trans (add_le_add hstep_le (ih c b hc hb))
    exact hch hL x y rfl rfl
  let iso : PaperLib.CubicalComplex.MedianCubeSpace VH ≃ᵢ CubeCompletion G :=
    ⟨Equiv.ofBijective toCube ⟨htoCube_inj, htoCube_surj⟩,
      Isometry.of_dist_eq fun x y ↦ le_antisymm (hdist_le x y) (hdist_ge x y)⟩
  exact PaperLib.Metric.isCATZeroSpace_of_isometryEquiv iso

end ForwardChepoi

end PaperLib.SimpleGraph
