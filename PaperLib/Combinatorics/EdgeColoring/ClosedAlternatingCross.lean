module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingPathRing

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cross-Edge Parity Blocks Between Disjoint Alternating Cycles

This module establishes the two-cycle cross-edge parity structure in closed-alternating
2-edge-colored multigraphs:

- `Graph.HasAlternatingCycleMerge` expresses that two closed walks can be merged into a single
  alternating cycle spanning the union of their vertex sets.
- `Graph.IsClosedAlternating.cycleHalf_crossEdges_of_no_merge` proves that if two vertex-disjoint
  alternating cycles `C₁` and `C₂` in a closed-alternating multigraph do not admit an alternating
  cycle merge, then any edge of color `γ` joining `C₁.cycleHalf b₁` to `C₂.cycleHalf b₂` forces
  complete monochromatic `γ`-adjacency across `C₁.cycleHalf b₁ × C₂.cycleHalf b₂` (with no
  `γ.flip`-edges) and complete monochromatic `γ.flip`-adjacency across
  `C₁.cycleHalf (!b₁) × C₂.cycleHalf (!b₂)` (with no `γ`-edges).

## Main declarations

- `Graph.HasAlternatingCycleMerge`, `Graph.HasAlternatingCycleMerge.symm`: pairwise alternating
  cycle mergeability on `C₁.vertexSet ∪ C₂.vertexSet`.
- `Graph.IsClosedAlternating.cycleHalf_crossEdges_of_no_merge`: complete monochromatic cross-edge
  blocks between same-parity and complementary subscript halves of unmergeable disjoint alternating
  cycles.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v

namespace Graph

/-! ### Pairwise alternating cycle mergeability and cycle orientation -/

section MergeDefsAndOrientation

variable {α : Type u} {β : Type v}

/-- Two closed walks `C₁` and `C₂` admit an alternating cycle merge in `(G, c)` if there exists an
alternating cycle whose vertex set equals `C₁.vertexSet ∪ C₂.vertexSet`. -/
def HasAlternatingCycleMerge (G : Graph α β) (c : G.TwoEdgeColoring)
    {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) : Prop :=
  ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet

theorem hasAlternatingCycleMerge_def (G : Graph α β) (c : G.TwoEdgeColoring)
    {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    G.HasAlternatingCycleMerge c C₁ C₂ ↔
      ∃ (z : α) (M : G.Walk z z),
        M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet := Iff.rfl

/-- Pairwise alternating cycle mergeability is symmetric. -/
theorem HasAlternatingCycleMerge.symm {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : G.HasAlternatingCycleMerge c C₁ C₂) : G.HasAlternatingCycleMerge c C₂ C₁ := by
  obtain ⟨z, M, hM, hMV⟩ := h
  exact ⟨z, M, hM, hMV.trans (Set.union_comm _ _)⟩

private lemma hasAlternatingCycleMerge_congr {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ y₁ y₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    {D₁ : G.Walk y₁ y₁} {D₂ : G.Walk y₂ y₂}
    (hv₁ : D₁.vertexSet = C₁.vertexSet) (hv₂ : D₂.vertexSet = C₂.vertexSet) :
    G.HasAlternatingCycleMerge c D₁ D₂ ↔ G.HasAlternatingCycleMerge c C₁ C₂ := by
  simp only [hasAlternatingCycleMerge_def, hv₁, hv₂]

private lemma firstColor_reverse_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    (hCr : C.reverse.IsAlternatingCycle c) :
    C.reverse.firstColor c hCr.isCycle.not_nil = (C.firstColor c hC.isCycle.not_nil).flip := by
  have hc0 := C.reverse.color_cycEdge hCr 0
  simp only [Even.zero, ↓reduceIte] at hc0
  have heq : (⟨C.reverse.cycEdge hCr.isCycle.not_nil 0,
      (C.reverse.isLink_cycEdge hCr.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
      ⟨C.cycEdge hC.isCycle.not_nil (-1),
        (C.isLink_cycEdge hC.isCycle.not_nil (-1)).edge_mem⟩ :=
    Subtype.ext (by simpa using C.cycEdge_reverse hC.isCycle.not_nil hCr.isCycle.not_nil 0)
  have hc1 := C.color_cycEdge hC (-1)
  simp only [show ¬ Even (-1 : ℤ) by decide, ↓reduceIte] at hc1
  rw [← hc0, heq, hc1]

private lemma firstColor_rotate_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {x y : α} {C : G.Walk x x} {R : G.Walk y y} (hC : C.IsAlternatingCycle c)
    (hR : R.IsAlternatingCycle c) (s : ℤ)
    (hR_cycE : ∀ t : ℤ, R.cycEdge hR.isCycle.not_nil t = C.cycEdge hC.isCycle.not_nil (s + t)) :
    R.firstColor c hR.isCycle.not_nil =
      if Even s then C.firstColor c hC.isCycle.not_nil
      else (C.firstColor c hC.isCycle.not_nil).flip := by
  have hc0 := R.color_cycEdge hR 0
  simp only [Even.zero, ↓reduceIte] at hc0
  have heq : (⟨R.cycEdge hR.isCycle.not_nil 0,
      (R.isLink_cycEdge hR.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
      ⟨C.cycEdge hC.isCycle.not_nil s,
        (C.isLink_cycEdge hC.isCycle.not_nil s).edge_mem⟩ :=
    Subtype.ext (by simpa using hR_cycE 0)
  rw [← hc0, heq, C.color_cycEdge hC s]

private lemma cycleHalf_shift_eq {G : Graph α β} {c : G.TwoEdgeColoring}
    {x y : α} {C : G.Walk x x} {R : G.Walk y y} (hC : C.IsAlternatingCycle c)
    (hR : R.IsAlternatingCycle c) (s : ℤ)
    (hshift : ∀ t : ℤ, R.cycVert t = C.cycVert (s + t)) (b : Bool) :
    R.cycleHalf b = if Even s then C.cycleHalf b else C.cycleHalf (!b) := by
  rcases Int.even_or_odd s with hs | hs
  · simp only [hs, ↓reduceIte]
    cases b
    · ext z
      simp only [Walk.cycleHalf_false, Walk.mem_oddSubscriptSet_iff_cycVert hR,
        Walk.mem_oddSubscriptSet_iff_cycVert hC, hshift]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add ht, hz⟩,
        fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub hs, by rwa [show s + (t - s) = t by omega]⟩⟩
    · ext z
      simp only [Walk.cycleHalf_true, Walk.mem_evenSubscriptSet_iff_cycVert hR,
        Walk.mem_evenSubscriptSet_iff_cycVert hC, hshift]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_odd ht, hz⟩,
        fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Odd.sub_even ht hs, by rwa [show s + (t - s) = t by omega]⟩⟩
  · have hnev : ¬ Even s := Int.not_even_iff_odd.mpr hs
    simp only [hnev, ↓reduceIte]
    cases b
    · ext z
      simp only [Walk.cycleHalf_false, Bool.not_false, Walk.cycleHalf_true,
        Walk.mem_oddSubscriptSet_iff_cycVert hR, Walk.mem_evenSubscriptSet_iff_cycVert hC, hshift]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_even ht, hz⟩,
        fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub_odd hs, by rwa [show s + (t - s) = t by omega]⟩⟩
    · ext z
      simp only [Walk.cycleHalf_true, Bool.not_true, Walk.cycleHalf_false,
        Walk.mem_evenSubscriptSet_iff_cycVert hR, Walk.mem_oddSubscriptSet_iff_cycVert hC, hshift]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_odd ht, hz⟩,
        fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Even.sub_odd ht hs, by rwa [show s + (t - s) = t by omega]⟩⟩

private lemma exists_oriented_cycleHalf {G : Graph α β} {c : G.TwoEdgeColoring}
    {x u : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c) {b : Bool}
    (hu : u ∈ C.cycleHalf b) (γ : EdgeColor) :
    ∃ (D : G.Walk u u) (hD : D.IsAlternatingCycle c),
      D.vertexSet = C.vertexSet ∧ D.length = C.length ∧
        D.firstColor c hD.isCycle.not_nil = γ ∧
        D.oddSubscriptSet = C.cycleHalf b ∧ D.evenSubscriptSet = C.cycleHalf (!b) := by
  have hex_i : ∃ i : ℤ, (Even i ↔ b = false) ∧ C.cycVert i = u := by
    cases b
    · obtain ⟨i, hi, hiu⟩ := (C.mem_oddSubscriptSet_iff_cycVert hC u).mp hu
      exact ⟨i, by simp [hi], hiu⟩
    · obtain ⟨i, hi, hiu⟩ := (C.mem_evenSubscriptSet_iff_cycVert hC u).mp hu
      exact ⟨i, by simp [Int.not_even_iff_odd.mpr hi], hiu⟩
  obtain ⟨i, hi_par, rfl⟩ := hex_i
  obtain ⟨R₀, hR₀, hR₀_len, hR₀_vset, hR₀_cycV, _⟩ := hC.exists_rotate i
  have hR₀_odd : R₀.oddSubscriptSet = C.cycleHalf b := by
    have h := cycleHalf_shift_eq hC hR₀ i hR₀_cycV false
    cases b <;> simp_all
  have hR₀_even : R₀.evenSubscriptSet = C.cycleHalf (!b) := by
    have h := cycleHalf_shift_eq hC hR₀ i hR₀_cycV true
    cases b <;> simp_all
  rcases EdgeColor.eq_or_eq_flip (R₀.firstColor c hR₀.isCycle.not_nil) γ with hfc | hfc
  · exact ⟨R₀, hR₀, hR₀_vset, hR₀_len, hfc, hR₀_odd, hR₀_even⟩
  · have hRr : R₀.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse R₀ c).mpr hR₀
    have hRr_fc : R₀.reverse.firstColor c hRr.isCycle.not_nil = γ := by
      rw [firstColor_reverse_cycle hR₀ hRr, hfc, EdgeColor.flip_flip]
    exact ⟨R₀.reverse, hRr, (Walk.vertexSet_reverse R₀).trans hR₀_vset,
      (Walk.length_reverse R₀).trans hR₀_len, hRr_fc,
      (R₀.oddSubscriptSet_reverse hR₀).trans hR₀_odd,
      (R₀.evenSubscriptSet_reverse hR₀).trans hR₀_even⟩

private lemma cycVert_eq_of_dvd_sub {G : Graph α β} {x : α} (C : G.Walk x x) {a b : ℤ}
    (hdvd : (C.length : ℤ) ∣ a - b) : C.cycVert a = C.cycVert b := by
  by_cases hpos : 0 < C.length
  · rw [← C.cycVert_emod a, ← C.cycVert_emod b]
    congr 1
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  · simp [Walk.cycVert_def, hpos]

private lemma exists_opened_cycle_path {G : Graph α β} {c : G.TwoEdgeColoring}
    {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c) {δ : EdgeColor}
    (hc : C.firstColor c hC.isCycle.not_nil = δ) :
    ∃ (S : G.Walk (C.cycVert 0) (C.cycVert (-1))) (hp : ¬ S.Nil),
      S.IsAlternatingPath c ∧ S.length = C.length - 1 ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = δ ∧ S.lastColor c hp = δ := by
  have h2 := hC.two_le_length
  obtain ⟨r, hr⟩ := hC.even_length
  let m : ℕ := C.length - 1
  have hm_def : m = C.length - 1 := rfl
  let w : Fin (m + 1) → α := fun i ↦ C.cycVert (i.val : ℤ)
  let f : Fin m → β := fun i ↦ C.cycEdge hC.isCycle.not_nil (i.val : ℤ)
  have hw_inj : Function.Injective w := fun a b hab ↦
    Fin.ext (C.cycVert_add_nat_inj hC.isCycle 0 (by omega) (by omega) (by simpa [w] using hab))
  have hlink : ∀ i : Fin m, G.IsLink (f i) (w i.castSucc) (w i.succ) := fun i ↦ by
    simpa [w, f, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      C.isLink_cycEdge hC.isCycle.not_nil (i.val : ℤ)
  have hcol : ∀ i : Fin m,
      c ⟨f i, (hlink i).edge_mem⟩ = if Even i.val then δ else δ.flip := fun i ↦ by
    have heq : (⟨f i, (hlink i).edge_mem⟩ : E(G)) =
        ⟨C.cycEdge hC.isCycle.not_nil (i.val : ℤ),
          (C.isLink_cycEdge hC.isCycle.not_nil (i.val : ℤ)).edge_mem⟩ := Subtype.ext rfl
    rw [heq, C.color_cycEdge hC _, hc]
    simp [Int.even_natCast]
  obtain ⟨S₀, hp₀, hS₀_ap, hS₀_len, hS₀_vset, hS₀_fc, hS₀_lc⟩ :=
    exists_isAlternatingPath_of_fin (by omega : 1 ≤ m) δ w hw_inj f hlink hcol
  have hstart : w 0 = C.cycVert 0 := by simp [w]
  have hend : w (Fin.last m) = C.cycVert (-1) :=
    cycVert_eq_of_dvd_sub C ⟨1, by dsimp [Fin.last]; omega⟩
  let S : G.Walk (C.cycVert 0) (C.cycVert (-1)) := S₀.copy hstart hend
  have hp : ¬ S.Nil := by simpa [S, ← Walk.length_eq_zero_iff, Walk.length_copy] using hp₀
  have hev : Even (m - 1) := ⟨r - 1, by omega⟩
  simp only [hev, ↓reduceIte] at hS₀_lc
  have hvset : S.vertexSet = C.vertexSet := by
    dsimp only [S]
    rw [Walk.vertexSet_copy, hS₀_vset, ← C.range_cycVert_eq_vertexSet]
    ext z
    simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), hi⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    let q : ℕ := (t % (C.length : ℤ)).toNat
    have hq_lt : q < m + 1 := by
      have := Int.emod_lt_of_pos t (show (0 : ℤ) < C.length by omega)
      have := Int.emod_nonneg t (show (C.length : ℤ) ≠ 0 by omega)
      omega
    have hq_mod : (q : ℤ) = t % (C.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    exact ⟨⟨q, hq_lt⟩, by dsimp [w]; rw [hq_mod, C.cycVert_emod, ht]⟩
  exact ⟨S, hp, (Walk.isAlternatingPath_copy _ _ _ c).mpr hS₀_ap,
    (Walk.length_copy _ _ _).trans hS₀_len, hvset,
    (Walk.firstColor_copy _ _ _ hp₀ hp c).trans hS₀_fc,
    (Walk.lastColor_copy _ _ _ hp₀ hp c).trans hS₀_lc⟩

private lemma merge_two_disjoint_paths {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ a₀ b₀ a₁ b₁ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) {δ : EdgeColor}
    {S₀ : G.Walk a₀ b₀} {S₁ : G.Walk a₁ b₁} (hp₀ : ¬ S₀.Nil) (hp₁ : ¬ S₁.Nil)
    (hS₀_ap : S₀.IsAlternatingPath c) (hS₁_ap : S₁.IsAlternatingPath c)
    (hS₀_v : S₀.vertexSet = C₁.vertexSet) (hS₁_v : S₁.vertexSet = C₂.vertexSet)
    (hS₀_fc : S₀.firstColor c hp₀ = δ) (hS₀_lc : S₀.lastColor c hp₀ = δ)
    (hS₁_fc : S₁.firstColor c hp₁ = δ) (hS₁_lc : S₁.lastColor c hp₁ = δ)
    {g₀ g₁ : β} (hg₀ : G.IsLink g₀ b₀ a₁) (hg₁ : G.IsLink g₁ b₁ a₀)
    (hcg₀ : c ⟨g₀, hg₀.edge_mem⟩ = δ.flip) (hcg₁ : c ⟨g₁, hg₁.edge_mem⟩ = δ.flip) :
    G.HasAlternatingCycleMerge c C₁ C₂ := by
  let a : Fin 2 → α | 0 => a₀ | 1 => a₁
  let b : Fin 2 → α | 0 => b₀ | 1 => b₁
  let S : ∀ t : Fin 2, G.Walk (a t) (b t) | 0 => S₀ | 1 => S₁
  have hp : ∀ t : Fin 2, ¬ (S t).Nil | 0 => hp₀ | 1 => hp₁
  have hS_disj : ∀ s t : Fin 2, s ≠ t → Disjoint (S s).vertexSet (S t).vertexSet := by
    intro s t hst
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨t, rfl⟩ with rfl | rfl
    · exact (hst rfl).elim
    · simpa [S, hS₀_v, hS₁_v] using hdisj
    · simpa [S, hS₀_v, hS₁_v] using hdisj.symm
    · exact (hst rfl).elim
  let g : Fin 2 → β | 0 => g₀ | 1 => g₁
  have hg : ∀ t : Fin 2, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % 2, by omega⟩)
    | 0 => hg₀
    | 1 => hg₁
  have hgc : ∀ t : Fin 2, c ⟨g t, (hg t).edge_mem⟩ = δ.flip
    | 0 => hcg₀
    | 1 => hcg₁
  obtain ⟨M, hM, hMV⟩ := exists_isAlternatingCycle_of_pathRing (by decide : 2 ≤ 2) δ a b S hp
    (fun t ↦ by fin_cases t; exacts [hS₀_ap, hS₁_ap]) hS_disj
    (fun t ↦ by fin_cases t; exacts [hS₀_fc, hS₁_fc])
    (fun t ↦ by fin_cases t; exacts [hS₀_lc, hS₁_lc]) g hg hgc
  refine ⟨_, M, hM, hMV.trans ?_⟩
  ext z
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
  simp [S, hS₀_v, hS₁_v]

end MergeDefsAndOrientation

/-! ### Parallel ladders, shifted-ladder merging, and half-pair cross-edge blocks -/

section TwoCycleStructure

variable {α : Type u} {β : Type v}

private lemma ladder_step_one {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno : ¬ G.HasAlternatingCycleMerge c C₁ C₂) {γ : EdgeColor}
    (hc₁ : C₁.firstColor c hC₁.isCycle.not_nil = γ)
    (hc₂ : C₂.firstColor c hC₂.isCycle.not_nil = γ)
    {e₀ : β} (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0))
    (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ) :
    ∃ (e₁ : β) (he₁ : G.IsLink e₁ (C₁.cycVert 1) (C₂.cycVert 1)),
      c ⟨e₁, he₁.edge_mem⟩ = γ.flip := by
  have hn2 := hC₁.two_le_length
  have hm2 := hC₂.two_le_length
  obtain ⟨n_half, hn_ev⟩ := hC₁.even_length
  obtain ⟨m_half, hm_ev⟩ := hC₂.even_length
  obtain ⟨R₁, hR₁, hR₁_len, hR₁_vset, hR₁_cycV, hR₁_cycE⟩ := hC₁.exists_rotate 1
  have hR₁_fc : R₁.firstColor c hR₁.isCycle.not_nil = γ.flip := by
    rw [firstColor_rotate_cycle hC₁ hR₁ 1 hR₁_cycE]
    simp [show ¬ Even (1 : ℤ) by decide, hc₁]
  obtain ⟨Q₁₀, hQ₁₀_ne, hQ₁₀_ap, hQ₁₀_len, hQ₁₀_vset, hQ₁₀_fc, hQ₁₀_lc⟩ :=
    exists_opened_cycle_path hR₁ hR₁_fc
  have hw₁_s : R₁.cycVert 0 = C₁.cycVert 1 := by simp [hR₁_cycV 0]
  have hw₁_e : R₁.cycVert (-1) = C₁.cycVert 0 := by simp [hR₁_cycV (-1)]
  let Q₁ : G.Walk (C₁.cycVert 1) (C₁.cycVert 0) := Q₁₀.copy hw₁_s hw₁_e
  have hQ₁_ne : ¬ Q₁.Nil := by simpa [Q₁, ← Walk.length_eq_zero_iff] using hQ₁₀_ne
  have hQ₁_ap : Q₁.IsAlternatingPath c := (Walk.isAlternatingPath_copy _ _ _ c).mpr hQ₁₀_ap
  have hQ₁_vset : Q₁.vertexSet = C₁.vertexSet :=
    (Walk.vertexSet_copy _ _ _).trans (hQ₁₀_vset.trans hR₁_vset)
  have hQ₁_fc : Q₁.firstColor c hQ₁_ne = γ.flip :=
    (Walk.firstColor_copy _ _ _ hQ₁₀_ne hQ₁_ne c).trans hQ₁₀_fc
  have hQ₁_lc : Q₁.lastColor c hQ₁_ne = γ.flip :=
    (Walk.lastColor_copy _ _ _ hQ₁₀_ne hQ₁_ne c).trans hQ₁₀_lc
  have hC₂r : C₂.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
  have hC₂r_fc : C₂.reverse.firstColor c hC₂r.isCycle.not_nil = γ.flip := by
    rw [firstColor_reverse_cycle hC₂ hC₂r, hc₂]
  obtain ⟨Q₂₀, hQ₂₀_ne, hQ₂₀_ap, hQ₂₀_len, hQ₂₀_vset, hQ₂₀_fc, hQ₂₀_lc⟩ :=
    exists_opened_cycle_path hC₂r hC₂r_fc
  have hw₂_s : C₂.reverse.cycVert 0 = C₂.cycVert 0 := by simp [C₂.cycVert_reverse]
  have hw₂_e : C₂.reverse.cycVert (-1) = C₂.cycVert 1 := by simp [C₂.cycVert_reverse]
  let Q₂ : G.Walk (C₂.cycVert 0) (C₂.cycVert 1) := Q₂₀.copy hw₂_s hw₂_e
  have hQ₂_ne : ¬ Q₂.Nil := by simpa [Q₂, ← Walk.length_eq_zero_iff] using hQ₂₀_ne
  have hQ₂_ap : Q₂.IsAlternatingPath c := (Walk.isAlternatingPath_copy _ _ _ c).mpr hQ₂₀_ap
  have hQ₂_vset : Q₂.vertexSet = C₂.vertexSet :=
    (Walk.vertexSet_copy _ _ _).trans (hQ₂₀_vset.trans (Walk.vertexSet_reverse C₂))
  have hQ₂_fc : Q₂.firstColor c hQ₂_ne = γ.flip :=
    (Walk.firstColor_copy _ _ _ hQ₂₀_ne hQ₂_ne c).trans hQ₂₀_fc
  have hQ₂_lc : Q₂.lastColor c hQ₂_ne = γ.flip :=
    (Walk.lastColor_copy _ _ _ hQ₂₀_ne hQ₂_ne c).trans hQ₂₀_lc
  let P₁ := Q₁.append he₀.toWalk
  let P := P₁.append Q₂
  have hto_ne : ¬ he₀.toWalk.Nil := by rw [he₀.toWalk_eq_cons]; exact Walk.not_nil_cons
  have hP₁_ne : ¬ P₁.Nil := fun h ↦ by
    have := Walk.length_eq_zero_iff.mpr h
    rw [Walk.length_append] at this
    exact hQ₁_ne (Walk.length_eq_zero_iff.mp (by omega))
  have hP₁_alt : P₁.IsAlternating c := by
    refine hQ₁_ap.isAlternating.append (Walk.isAlternating_toWalk he₀ c) fun _ _ ↦ ?_
    rw [hQ₁_lc, Walk.firstColor_toWalk he₀ c, hce₀]
    exact EdgeColor.flip_ne_self γ
  have hP₁_lc : P₁.lastColor c hP₁_ne = γ :=
    (Walk.lastColor_append_right Q₁ hto_ne hP₁_ne c).trans
      ((Walk.lastColor_toWalk he₀ c).trans hce₀)
  have hP_alt : P.IsAlternating c := by
    refine hP₁_alt.append hQ₂_ap.isAlternating fun _ _ ↦ ?_
    rw [hP₁_lc, hQ₂_fc]
    exact EdgeColor.self_ne_flip γ
  have hP_sup : P.support = Q₁.support ++ Q₂.support := by
    rw [Walk.support_append, Walk.support_append, he₀.toWalk_eq_cons]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [List.append_assoc, List.singleton_append, Q₂.cons_tail_support]
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_sup, List.nodup_append]
    refine ⟨hQ₁_ap.isPath.support_nodup, hQ₂_ap.isPath.support_nodup, fun u hu v hv huv ↦ ?_⟩
    subst huv
    exact Set.disjoint_left.mp hdisj
      (hQ₁_vset ▸ (Q₁.mem_vertexSet_iff u).mpr hu)
      (hQ₂_vset ▸ (Q₂.mem_vertexSet_iff u).mpr hv)
  have hP_odd : Odd P.length := by
    simp only [P, P₁, Q₁, Q₂, Walk.length_append, Walk.length_copy, hQ₁₀_len, hQ₂₀_len, hR₁_len,
      Walk.length_reverse, he₀.toWalk_eq_cons, Walk.length_cons, Walk.length_nil]
    exact ⟨n_half + m_half - 1, by omega⟩
  obtain ⟨e₁, he₁⟩ := hca.adj_of_odd_isAlternatingPath P
    ((Walk.isAlternatingPath_def P c).mpr ⟨hP_path, hP_alt⟩) hP_odd
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₁, he₁.edge_mem⟩) γ with hce₁ | hce₁
  · exfalso
    exact hno (merge_two_disjoint_paths hdisj hQ₁_ne hQ₂_ne hQ₁_ap hQ₂_ap hQ₁_vset hQ₂_vset
      hQ₁_fc hQ₁_lc hQ₂_fc hQ₂_lc he₀ he₁.symm
      (hce₀.trans (EdgeColor.flip_flip γ).symm)
      ((congrArg c (Subtype.ext rfl)).trans (hce₁.trans (EdgeColor.flip_flip γ).symm)))
  · exact ⟨e₁, he₁, hce₁⟩

private lemma full_ladder {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno : ¬ G.HasAlternatingCycleMerge c C₁ C₂) {γ : EdgeColor}
    (hc₁ : C₁.firstColor c hC₁.isCycle.not_nil = γ)
    (hc₂ : C₂.firstColor c hC₂.isCycle.not_nil = γ)
    {e₀ : β} (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0))
    (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ) (t : ℤ) :
    ∃ (e : β) (he : G.IsLink e (C₁.cycVert t) (C₂.cycVert t)),
      c ⟨e, he.edge_mem⟩ = if Even t then γ else γ.flip := by
  have hnat : ∀ k : ℕ, ∃ (e : β) (he : G.IsLink e (C₁.cycVert (k : ℤ)) (C₂.cycVert (k : ℤ))),
      c ⟨e, he.edge_mem⟩ = if Even k then γ else γ.flip := by
    intro k
    induction k with
    | zero => exact ⟨e₀, he₀, by simpa using hce₀⟩
    | succ k ih =>
        obtain ⟨ek, hek, hcek⟩ := ih
        obtain ⟨R₁, hR₁, _, hR₁_vset, hR₁_cycV, hR₁_cycE⟩ := hC₁.exists_rotate (k : ℤ)
        obtain ⟨R₂, hR₂, _, hR₂_vset, hR₂_cycV, hR₂_cycE⟩ := hC₂.exists_rotate (k : ℤ)
        let δ : EdgeColor := if Even k then γ else γ.flip
        have hR₁_fc : R₁.firstColor c hR₁.isCycle.not_nil = δ := by
          rw [firstColor_rotate_cycle hC₁ hR₁ (k : ℤ) hR₁_cycE, hc₁]
          simp [Int.even_natCast, δ]
        have hR₂_fc : R₂.firstColor c hR₂.isCycle.not_nil = δ := by
          rw [firstColor_rotate_cycle hC₂ hR₂ (k : ℤ) hR₂_cycE, hc₂]
          simp [Int.even_natCast, δ]
        have hno_R : ¬ G.HasAlternatingCycleMerge c R₁ R₂ :=
          fun h ↦ hno ((hasAlternatingCycleMerge_congr hR₁_vset hR₂_vset).mp h)
        obtain ⟨ek1, hek1, hcek1⟩ := ladder_step_one hca hR₁ hR₂
          (hR₁_vset.symm ▸ hR₂_vset.symm ▸ hdisj) hno_R hR₁_fc hR₂_fc
          (by simpa using hek) hcek
        rw [hR₁_cycV 1, hR₂_cycV 1] at hek1
        have hek1' : G.IsLink ek1 (C₁.cycVert ((k + 1 : ℕ) : ℤ)) (C₂.cycVert ((k + 1 : ℕ) : ℤ)) :=
          by simpa [Nat.cast_add, Nat.cast_one] using hek1
        refine ⟨ek1, hek1', ?_⟩
        have hcol_eq : c ⟨ek1, hek1'.edge_mem⟩ = c ⟨ek1, hek1.edge_mem⟩ :=
          congrArg c (Subtype.ext rfl)
        rw [hcol_eq, hcek1]
        by_cases hk : Even k <;> simp [Nat.even_add_one, hk, δ]
  have hn2 := hC₁.two_le_length
  have hm2 := hC₂.two_le_length
  obtain ⟨n_half, hn_ev⟩ := hC₁.even_length
  let per : ℕ := C₁.length * C₂.length
  have hper_pos : (0 : ℤ) < per := by
    have : 0 < C₁.length * C₂.length := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  let k : ℕ := (t % (per : ℤ)).toNat
  have hk_mod : (k : ℤ) = t % (per : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hsub : (k : ℤ) - t = -(per : ℤ) * (t / (per : ℤ)) := by
    have := Int.mul_ediv_add_emod t (per : ℤ)
    rw [hk_mod, neg_mul]
    omega
  have hdvd₁ : (C₁.length : ℤ) ∣ (k : ℤ) - t :=
    ⟨-(C₂.length : ℤ) * (t / (per : ℤ)), by rw [hsub]; push_cast [per]; ring⟩
  have hdvd₂ : (C₂.length : ℤ) ∣ (k : ℤ) - t :=
    ⟨-(C₁.length : ℤ) * (t / (per : ℤ)), by rw [hsub]; push_cast [per]; ring⟩
  have hev_iff : Even k ↔ Even t := by
    have hsub_ev : Even ((k : ℤ) - t) := by
      rw [hsub]
      exact ⟨-(n_half : ℤ) * (C₂.length : ℤ) * (t / (per : ℤ)), by
        have hn_int : (C₁.length : ℤ) = (n_half : ℤ) + (n_half : ℤ) := by exact_mod_cast hn_ev
        push_cast [per]
        rw [hn_int]
        ring⟩
    rw [← Int.even_natCast]
    simpa [Int.even_sub] using hsub_ev
  obtain ⟨e, he, hce⟩ := hnat k
  have hv₁ := cycVert_eq_of_dvd_sub C₁ hdvd₁
  have hv₂ := cycVert_eq_of_dvd_sub C₂ hdvd₂
  have he' : G.IsLink e (C₁.cycVert t) (C₂.cycVert t) := hv₁ ▸ hv₂ ▸ he
  refine ⟨e, he', ?_⟩
  have hcol_eq : c ⟨e, he'.edge_mem⟩ = c ⟨e, he.edge_mem⟩ := congrArg c (Subtype.ext rfl)
  rw [hcol_eq, hce]
  simp [hev_iff]

private lemma merge_of_bipartite_idx {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (δ : EdgeColor)
    (isLeft : ℕ → Bool) (idx : ℕ → ℕ) (vAt : ℕ → α)
    (hvAt : ∀ s, vAt s =
      if isLeft s then C₁.cycVert (idx s : ℕ) else C₂.cycVert (idx s : ℕ))
    (hbound₁ : ∀ t < C₁.length + C₂.length, isLeft t = true → idx t < C₁.length)
    (hbound₂ : ∀ t < C₁.length + C₂.length, isLeft t = false → idx t < C₂.length)
    (hinj₁ : ∀ a < C₁.length + C₂.length, ∀ b < C₁.length + C₂.length,
      isLeft a = true → isLeft b = true → idx a = idx b → a = b)
    (hinj₂ : ∀ a < C₁.length + C₂.length, ∀ b < C₁.length + C₂.length,
      isLeft a = false → isLeft b = false → idx a = idx b → a = b)
    (e : Fin (C₁.length + C₂.length) → β)
    (hlink : ∀ t : Fin (C₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (C₁.length + C₂.length))))
    (hcol : ∀ t : Fin (C₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then δ else δ.flip) :
    G.HasAlternatingCycleMerge c C₁ C₂ := by
  let k := C₁.length + C₂.length
  let v : Fin k → α := fun t ↦ vAt t.val
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    dsimp only [v] at hab
    rw [hvAt a.val, hvAt b.val] at hab
    cases ha : isLeft a.val <;> cases hb : isLeft b.val <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
    · exact Fin.ext (hinj₂ a.val a.isLt b.val b.isLt ha hb
        (C₂.cycVert_add_nat_inj hC₂.isCycle 0 (hbound₂ a.val a.isLt ha)
          (hbound₂ b.val b.isLt hb) (by simpa using hab)))
    · exact (Set.disjoint_left.mp hdisj (hab ▸ C₁.mem_vertexSet_cycVert _)
        (C₂.mem_vertexSet_cycVert _)).elim
    · exact (Set.disjoint_left.mp hdisj (C₁.mem_vertexSet_cycVert _)
        (hab ▸ C₂.mem_vertexSet_cycVert _)).elim
    · exact Fin.ext (hinj₁ a.val a.isLt b.val b.isLt ha hb
        (C₁.cycVert_add_nat_inj hC₁.isCycle 0 (hbound₁ a.val a.isLt ha)
          (hbound₁ b.val b.isLt hb) (by simpa using hab)))
  have hge : 2 ≤ k := Nat.le_trans hC₁.two_le_length (Nat.le_add_right _ _)
  obtain ⟨M, hM, _, hM_vset, _, _⟩ := exists_isAlternatingCycle_of_fin
    (hC₁.even_length.add hC₂.even_length) hge δ v hv_inj e hlink hcol
  have hfin₁ := C₁.vertexSet_finite
  have hfin₂ := C₂.vertexSet_finite
  have hcard_u : (C₁.vertexSet ∪ C₂.vertexSet).ncard = k := by
    rw [Set.ncard_union_eq hdisj hfin₁ hfin₂, hC₁.ncard_vertexSet, hC₂.ncard_vertexSet]
  have hcard_r : (Set.range v).ncard = k := by
    rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
  refine ⟨_, M, hM,
    hM_vset.trans (Set.eq_of_subset_of_ncard_le ?_ (by omega) (hfin₁.union hfin₂))⟩
  rintro _ ⟨t, rfl⟩
  dsimp only [v]
  rw [hvAt t.val]
  split_ifs
  · exact Or.inl (C₁.mem_vertexSet_cycVert _)
  · exact Or.inr (C₂.mem_vertexSet_cycVert _)

private def ladderBlockVert {G : Graph α β} {x₁ x₂ : α} (D₁ : G.Walk x₁ x₁) (D₂ : G.Walk x₂ x₂)
    (s : ℕ) : α :=
  if s % 4 = 0 then D₂.cycVert (2 * (s / 4) : ℕ)
  else if s % 4 = 1 then D₂.cycVert (2 * (s / 4) + 1 : ℕ)
  else if s % 4 = 2 then D₁.cycVert (2 * (s / 4) + 1 : ℕ)
  else D₁.cycVert (2 * (s / 4) : ℕ)

private def ladderBlockEdge {G : Graph α β} {c : G.TwoEdgeColoring} {x₁ x₂ : α}
    {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    (eSame ePlus2 : ℤ → β) (t : ℕ) : β :=
  if t % 4 = 0 then D₂.cycEdge hD₂.isCycle.not_nil (2 * (t / 4) : ℕ)
  else if t % 4 = 1 then eSame ((2 * (t / 4) + 1 : ℕ) : ℤ)
  else if t % 4 = 2 then D₁.cycEdge hD₁.isCycle.not_nil (2 * (t / 4) : ℕ)
  else ePlus2 ((2 * (t / 4) : ℕ) : ℤ)

private lemma ladderBlock_isLink {G : Graph α β} {c : G.TwoEdgeColoring} {x₁ x₂ : α}
    {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    {eSame ePlus2 : ℤ → β}
    (hSame : ∀ s : ℤ, G.IsLink (eSame s) (D₁.cycVert s) (D₂.cycVert s))
    (hPlus2 : ∀ s : ℤ, G.IsLink (ePlus2 s) (D₁.cycVert s) (D₂.cycVert (s + 2)))
    (t : ℕ) :
    G.IsLink (ladderBlockEdge hD₁ hD₂ eSame ePlus2 t)
      (ladderBlockVert D₁ D₂ t) (ladderBlockVert D₁ D₂ (t + 1)) := by
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with hr | hr | hr | hr
  · simp only [ladderBlockEdge, ladderBlockVert, hr, show (t + 1) % 4 = 1 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    simpa [Nat.cast_add, Nat.cast_one] using D₂.isLink_cycEdge hD₂.isCycle.not_nil (2 * (t / 4) : ℕ)
  · simp only [ladderBlockEdge, ladderBlockVert, hr, show (t + 1) % 4 = 2 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    exact (hSame ((2 * (t / 4) + 1 : ℕ) : ℤ)).symm
  · simp only [ladderBlockEdge, ladderBlockVert, hr, show (t + 1) % 4 = 3 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    simpa [Nat.cast_add, Nat.cast_one] using
      (D₁.isLink_cycEdge hD₁.isCycle.not_nil (2 * (t / 4) : ℕ)).symm
  · simp only [ladderBlockEdge, ladderBlockVert, hr, show (t + 1) % 4 = 0 by omega,
      show 2 * ((t + 1) / 4) = 2 * (t / 4) + 2 by omega, ↓reduceIte]
    simpa [Nat.cast_add] using hPlus2 ((2 * (t / 4) : ℕ) : ℤ)

private lemma ladderBlock_color {G : Graph α β} {c : G.TwoEdgeColoring} {x₁ x₂ : α}
    {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c) {δ : EdgeColor}
    (hc₁ : D₁.firstColor c hD₁.isCycle.not_nil = δ)
    (hc₂ : D₂.firstColor c hD₂.isCycle.not_nil = δ)
    {eSame ePlus2 : ℤ → β}
    (hSame : ∀ s : ℤ, G.IsLink (eSame s) (D₁.cycVert s) (D₂.cycVert s))
    (hcSame : ∀ s : ℤ, c ⟨eSame s, (hSame s).edge_mem⟩ = if Even s then δ else δ.flip)
    (hPlus2 : ∀ s : ℤ, G.IsLink (ePlus2 s) (D₁.cycVert s) (D₂.cycVert (s + 2)))
    (hcPlus2 : ∀ s : ℤ, c ⟨ePlus2 s, (hPlus2 s).edge_mem⟩ = if Even s then δ.flip else δ)
    {e : β} {he : e ∈ E(G)} (t : ℕ) (he_eq : e = ladderBlockEdge hD₁ hD₂ eSame ePlus2 t) :
    c ⟨e, he⟩ = if Even t then δ else δ.flip := by
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with hr | hr | hr | hr
  · have hev : Even t := ⟨2 * (t / 4), by omega⟩
    have hsub : (⟨e, he⟩ : E(G)) = ⟨D₂.cycEdge hD₂.isCycle.not_nil (2 * (t / 4) : ℕ),
        (D₂.isLink_cycEdge hD₂.isCycle.not_nil (2 * (t / 4) : ℕ)).edge_mem⟩ :=
      Subtype.ext (by simpa [ladderBlockEdge, hr] using he_eq)
    rw [hsub, D₂.color_cycEdge hD₂ _, hc₂]
    simp [hev]
  · have hodd : ¬ Even t := fun ⟨q, hq⟩ ↦ by omega
    have hsub : (⟨e, he⟩ : E(G)) = ⟨eSame ((2 * (t / 4) + 1 : ℕ) : ℤ),
        (hSame ((2 * (t / 4) + 1 : ℕ) : ℤ)).edge_mem⟩ :=
      Subtype.ext (by simpa [ladderBlockEdge, hr] using he_eq)
    rw [hsub, hcSame]
    simp [hodd]
  · have hev : Even t := ⟨2 * (t / 4) + 1, by omega⟩
    have hsub : (⟨e, he⟩ : E(G)) = ⟨D₁.cycEdge hD₁.isCycle.not_nil (2 * (t / 4) : ℕ),
        (D₁.isLink_cycEdge hD₁.isCycle.not_nil (2 * (t / 4) : ℕ)).edge_mem⟩ :=
      Subtype.ext (by simpa [ladderBlockEdge, hr] using he_eq)
    rw [hsub, D₁.color_cycEdge hD₁ _, hc₁]
    simp [hev]
  · have hodd : ¬ Even t := fun ⟨q, hq⟩ ↦ by omega
    have hsub : (⟨e, he⟩ : E(G)) = ⟨ePlus2 ((2 * (t / 4) : ℕ) : ℤ),
        (hPlus2 ((2 * (t / 4) : ℕ) : ℤ)).edge_mem⟩ :=
      Subtype.ext (by simpa [ladderBlockEdge, hr] using he_eq)
    rw [hsub, hcPlus2]
    simp [hodd]

private lemma merge_of_two_ladders_le {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    (hdisj : Disjoint D₁.vertexSet D₂.vertexSet) {δ : EdgeColor}
    (hc₁ : D₁.firstColor c hD₁.isCycle.not_nil = δ)
    (hc₂ : D₂.firstColor c hD₂.isCycle.not_nil = δ)
    {eSame ePlus2 : ℤ → β}
    (hSame : ∀ s : ℤ, G.IsLink (eSame s) (D₁.cycVert s) (D₂.cycVert s))
    (hcSame : ∀ s : ℤ, c ⟨eSame s, (hSame s).edge_mem⟩ = if Even s then δ else δ.flip)
    (hPlus2 : ∀ s : ℤ, G.IsLink (ePlus2 s) (D₁.cycVert s) (D₂.cycVert (s + 2)))
    (hcPlus2 : ∀ s : ℤ, c ⟨ePlus2 s, (hPlus2 s).edge_mem⟩ = if Even s then δ.flip else δ)
    (hle : D₁.length ≤ D₂.length) (hm4 : 4 ≤ D₂.length) :
    G.HasAlternatingCycleMerge c D₁ D₂ := by
  obtain ⟨n₂, hn₂⟩ := hD₁.even_length
  obtain ⟨m₂, hm₂⟩ := hD₂.even_length
  have hn2 := hD₁.two_le_length
  let isLeft : ℕ → Bool := fun t ↦ decide (t < 2 * D₁.length ∧ (t % 4 = 2 ∨ t % 4 = 3))
  let idx : ℕ → ℕ := fun t ↦
    if t < 2 * D₁.length then
      if t % 4 = 0 ∨ t % 4 = 3 then 2 * (t / 4) else 2 * (t / 4) + 1
    else D₁.length + (t - 2 * D₁.length)
  let vAt : ℕ → α := fun s ↦
    if s < 2 * D₁.length then ladderBlockVert D₁ D₂ s
    else D₂.cycVert (D₁.length + (s - 2 * D₁.length) : ℕ)
  let e : Fin (D₁.length + D₂.length) → β := fun t ↦
    if t.val < 2 * D₁.length then ladderBlockEdge hD₁ hD₂ eSame ePlus2 t.val
    else D₂.cycEdge hD₂.isCycle.not_nil (D₁.length + (t.val - 2 * D₁.length) : ℕ)
  have hlink : ∀ t : Fin (D₁.length + D₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (D₁.length + D₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases ht : t.val < 2 * D₁.length
    · simp only [e, ht, ↓reduceIte]
      have hfb := ladderBlock_isLink hD₁ hD₂ hSame hPlus2 t.val
      by_cases hlt' : t.val + 1 < 2 * D₁.length
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + D₂.length)]
        simp only [hlt', ↓reduceIte]
        exact hfb
      · have hfb_end : ladderBlockVert D₁ D₂ (t.val + 1) = D₂.cycVert (D₁.length : ℕ) := by
          simp [ladderBlockVert, show (t.val + 1) % 4 = 0 by omega,
            show 2 * ((t.val + 1) / 4) = D₁.length by omega]
        by_cases hnm_eq : D₁.length = D₂.length
        · rw [show t.val + 1 = D₁.length + D₂.length by omega, Nat.mod_self]
          simp only [show 0 < 2 * D₁.length by omega, ladderBlockVert, Nat.zero_mod, Nat.zero_div,
            mul_zero, ↓reduceIte, Nat.cast_zero]
          exact (cycVert_eq_of_dvd_sub D₂ (a := (D₁.length : ℕ)) (b := 0) ⟨1, by omega⟩) ▸
            (hfb_end ▸ hfb)
        · rw [show t.val + 1 = 2 * D₁.length by omega,
            Nat.mod_eq_of_lt (by omega : 2 * D₁.length < D₁.length + D₂.length)]
          simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, add_zero]
          exact hfb_end ▸ hfb
    · simp only [e, ht, ↓reduceIte]
      by_cases hlast : t.val + 1 = D₁.length + D₂.length
      · rw [hlast, Nat.mod_self]
        simp only [show 0 < 2 * D₁.length by omega, ladderBlockVert, Nat.zero_mod, Nat.zero_div,
          mul_zero, ↓reduceIte, Nat.cast_zero]
        exact (cycVert_eq_of_dvd_sub D₂
          (a := ((D₁.length + (t.val - 2 * D₁.length) : ℕ) : ℤ) + 1) (b := 0) ⟨1, by omega⟩) ▸
          D₂.isLink_cycEdge hD₂.isCycle.not_nil _
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + D₂.length)]
        simp only [show ¬ t.val + 1 < 2 * D₁.length by omega, ↓reduceIte]
        exact (show ((D₁.length + (t.val - 2 * D₁.length) : ℕ) : ℤ) + 1 =
          ((D₁.length + (t.val + 1 - 2 * D₁.length) : ℕ) : ℤ) by omega) ▸
          D₂.isLink_cycEdge hD₂.isCycle.not_nil _
  have hcol : ∀ t : Fin (D₁.length + D₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then δ else δ.flip := fun t ↦ by
    by_cases ht : t.val < 2 * D₁.length
    · exact ladderBlock_color hD₁ hD₂ hc₁ hc₂ hSame hcSame hPlus2 hcPlus2 t.val
        (by simp [e, ht])
    · let r : ℕ := D₁.length + (t.val - 2 * D₁.length)
      have heq : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
          ⟨D₂.cycEdge hD₂.isCycle.not_nil (r : ℤ),
            (D₂.isLink_cycEdge hD₂.isCycle.not_nil (r : ℤ)).edge_mem⟩ :=
        Subtype.ext (by simp [e, ht, r])
      have hev_iff : Even (r : ℤ) ↔ Even t.val := by
        rw [Int.even_natCast]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨q + n₂, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - n₂, by omega⟩⟩
      rw [heq, D₂.color_cycEdge hD₂ _, hc₂]
      simp [hev_iff]
  refine merge_of_bipartite_idx hD₁ hD₂ hdisj δ isLeft idx vAt ?_ ?_ ?_ ?_ ?_ e hlink hcol
  · intro s
    simp only [vAt, ladderBlockVert, isLeft, idx, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t _ hL
    rw [decide_eq_true_eq] at hL
    simp only [idx, hL.1, ↓reduceIte]
    split_ifs <;> omega
  · intro t hlt hR
    rw [decide_eq_false_iff_not] at hR
    dsimp only [idx]
    split_ifs <;> omega
  · intro a _ b _ ha hb hab
    rw [decide_eq_true_eq] at ha hb
    simp only [idx, ha.1, hb.1, ↓reduceIte] at hab
    split_ifs at hab <;> omega
  · intro a ha_lt b hb_lt ha hb hab
    rw [decide_eq_false_iff_not] at ha hb
    dsimp only [idx] at hab
    split_ifs at hab <;> omega

private lemma merge_of_two_ladders_gt {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    (hdisj : Disjoint D₁.vertexSet D₂.vertexSet) {δ : EdgeColor}
    (hc₁ : D₁.firstColor c hD₁.isCycle.not_nil = δ)
    (hc₂ : D₂.firstColor c hD₂.isCycle.not_nil = δ)
    {eSame ePlus2 : ℤ → β}
    (hSame : ∀ s : ℤ, G.IsLink (eSame s) (D₁.cycVert s) (D₂.cycVert s))
    (hcSame : ∀ s : ℤ, c ⟨eSame s, (hSame s).edge_mem⟩ = if Even s then δ else δ.flip)
    (hPlus2 : ∀ s : ℤ, G.IsLink (ePlus2 s) (D₁.cycVert s) (D₂.cycVert (s + 2)))
    (hcPlus2 : ∀ s : ℤ, c ⟨ePlus2 s, (hPlus2 s).edge_mem⟩ = if Even s then δ.flip else δ)
    (hgt : D₂.length < D₁.length) (hm4 : 4 ≤ D₂.length) :
    G.HasAlternatingCycleMerge c D₁ D₂ := by
  obtain ⟨n₂, hn₂⟩ := hD₁.even_length
  obtain ⟨m₂, hm₂⟩ := hD₂.even_length
  let isLeft : ℕ → Bool := fun t ↦
    decide ((t < 2 * D₂.length - 4 ∧ (t % 4 = 2 ∨ t % 4 = 3)) ∨ 2 * D₂.length - 2 ≤ t)
  let idx : ℕ → ℕ := fun t ↦
    if t < 2 * D₂.length - 4 then
      if t % 4 = 0 ∨ t % 4 = 3 then 2 * (t / 4) else 2 * (t / 4) + 1
    else if t = 2 * D₂.length - 4 then D₂.length - 2
    else if t = 2 * D₂.length - 3 then D₂.length - 1
    else D₁.length - 1 - (t - (2 * D₂.length - 2))
  let vAt : ℕ → α := fun s ↦
    if s < 2 * D₂.length - 4 then ladderBlockVert D₁ D₂ s
    else if s = 2 * D₂.length - 4 then D₂.cycVert (D₂.length - 2 : ℕ)
    else if s = 2 * D₂.length - 3 then D₂.cycVert (D₂.length - 1 : ℕ)
    else D₁.cycVert (D₁.length - 1 - (s - (2 * D₂.length - 2)) : ℕ)
  let e : Fin (D₁.length + D₂.length) → β := fun t ↦
    if t.val < 2 * D₂.length - 4 then ladderBlockEdge hD₁ hD₂ eSame ePlus2 t.val
    else if t.val = 2 * D₂.length - 4 then D₂.cycEdge hD₂.isCycle.not_nil (D₂.length - 2 : ℕ)
    else if t.val = 2 * D₂.length - 3 then eSame (-1)
    else if t.val + 1 < D₁.length + D₂.length then
      D₁.cycEdge hD₁.isCycle.not_nil (D₁.length - 2 - (t.val - (2 * D₂.length - 2)) : ℕ)
    else ePlus2 ((D₂.length - 2 : ℕ) : ℤ)
  have hlink : ∀ t : Fin (D₁.length + D₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (D₁.length + D₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases ht : t.val < 2 * D₂.length - 4
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + D₂.length)]
      simp only [e, ht, ↓reduceIte]
      have hfb := ladderBlock_isLink hD₁ hD₂ hSame hPlus2 t.val
      by_cases hlt' : t.val + 1 < 2 * D₂.length - 4
      · simp only [hlt', ↓reduceIte]; exact hfb
      · rw [show t.val + 1 = 2 * D₂.length - 4 by omega] at hfb ⊢
        simp only [lt_self_iff_false, ↓reduceIte]
        simpa [ladderBlockVert, show (2 * D₂.length - 4) % 4 = 0 by omega,
          show 2 * ((2 * D₂.length - 4) / 4) = D₂.length - 2 by omega] using hfb
    · by_cases ht4 : t.val = 2 * D₂.length - 4
      · have he_t : e t = D₂.cycEdge hD₂.isCycle.not_nil (D₂.length - 2 : ℕ) := by
          dsimp only [e]; split_ifs; rfl
        rw [he_t, show t.val + 1 = 2 * D₂.length - 3 by omega,
          Nat.mod_eq_of_lt (by omega : 2 * D₂.length - 3 < D₁.length + D₂.length), ht4]
        simp only [lt_self_iff_false, show ¬ 2 * D₂.length - 3 < 2 * D₂.length - 4 by omega,
          show 2 * D₂.length - 3 ≠ 2 * D₂.length - 4 by omega, ↓reduceIte]
        exact (show ((D₂.length - 2 : ℕ) : ℤ) + 1 = ((D₂.length - 1 : ℕ) : ℤ) by omega) ▸
          D₂.isLink_cycEdge hD₂.isCycle.not_nil (D₂.length - 2 : ℕ)
      · by_cases ht3 : t.val = 2 * D₂.length - 3
        · have he_t : e t = eSame (-1) := by dsimp only [e]; split_ifs; rfl
          rw [he_t, show t.val + 1 = 2 * D₂.length - 2 by omega,
            Nat.mod_eq_of_lt (by omega : 2 * D₂.length - 2 < D₁.length + D₂.length), ht3]
          simp only [show ¬ 2 * D₂.length - 3 < 2 * D₂.length - 4 by omega,
            show 2 * D₂.length - 3 ≠ 2 * D₂.length - 4 by omega,
            show ¬ 2 * D₂.length - 2 < 2 * D₂.length - 4 by omega,
            show 2 * D₂.length - 2 ≠ 2 * D₂.length - 4 by omega,
            show 2 * D₂.length - 2 ≠ 2 * D₂.length - 3 by omega, ↓reduceIte, Nat.sub_self]
          have hv₁ := cycVert_eq_of_dvd_sub D₁ (a := -1) (b := (D₁.length - 1 : ℕ)) ⟨-1, by omega⟩
          have hv₂ := cycVert_eq_of_dvd_sub D₂ (a := -1) (b := (D₂.length - 1 : ℕ)) ⟨-1, by omega⟩
          exact hv₁ ▸ hv₂ ▸ (hSame (-1)).symm
        · by_cases hlt_end : t.val + 1 < D₁.length + D₂.length
          · rw [Nat.mod_eq_of_lt hlt_end]
            simp only [e, ht, ht4, ht3, hlt_end,
              show ¬ t.val + 1 < 2 * D₂.length - 4 by omega,
              show t.val + 1 ≠ 2 * D₂.length - 4 by omega,
              show t.val + 1 ≠ 2 * D₂.length - 3 by omega, ↓reduceIte]
            rw [show D₁.length - 1 - (t.val + 1 - (2 * D₂.length - 2)) =
              D₁.length - 2 - (t.val - (2 * D₂.length - 2)) by omega]
            exact (show ((D₁.length - 2 - (t.val - (2 * D₂.length - 2)) : ℕ) : ℤ) + 1 =
              ((D₁.length - 1 - (t.val - (2 * D₂.length - 2)) : ℕ) : ℤ) by omega) ▸
              (D₁.isLink_cycEdge hD₁.isCycle.not_nil _).symm
          · rw [show t.val + 1 = D₁.length + D₂.length by omega, Nat.mod_self]
            simp only [e, ht, ht4, ht3, hlt_end, show 0 < 2 * D₂.length - 4 by omega,
              ladderBlockVert, Nat.zero_mod, Nat.zero_div, mul_zero, ↓reduceIte, Nat.cast_zero,
              show D₁.length - 1 - (t.val - (2 * D₂.length - 2)) = D₂.length - 2 by omega]
            have hv₂ := cycVert_eq_of_dvd_sub D₂
              (a := ((D₂.length - 2 : ℕ) : ℤ) + 2) (b := 0) ⟨1, by omega⟩
            exact hv₂ ▸ hPlus2 ((D₂.length - 2 : ℕ) : ℤ)
  have hcol : ∀ t : Fin (D₁.length + D₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then δ else δ.flip := fun t ↦ by
    by_cases ht : t.val < 2 * D₂.length - 4
    · exact ladderBlock_color hD₁ hD₂ hc₁ hc₂ hSame hcSame hPlus2 hcPlus2 t.val
        (by simp [e, ht])
    · by_cases ht4 : t.val = 2 * D₂.length - 4
      · have heq : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
            ⟨D₂.cycEdge hD₂.isCycle.not_nil (D₂.length - 2 : ℕ),
              (D₂.isLink_cycEdge hD₂.isCycle.not_nil (D₂.length - 2 : ℕ)).edge_mem⟩ :=
          Subtype.ext (by dsimp only [e]; split_ifs; rfl)
        have hev_t : Even t.val := ⟨D₂.length - 2, by omega⟩
        have hev_d : Even ((D₂.length - 2 : ℕ) : ℤ) := by
          rw [Int.even_natCast]
          exact ⟨m₂ - 1, by omega⟩
        rw [heq, D₂.color_cycEdge hD₂ _, hc₂]
        simp [hev_t, hev_d]
      · by_cases ht3 : t.val = 2 * D₂.length - 3
        · have heq : (⟨e t, (hlink t).edge_mem⟩ : E(G)) = ⟨eSame (-1), (hSame (-1)).edge_mem⟩ :=
            Subtype.ext (by dsimp only [e]; split_ifs; rfl)
          have hodd_t : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
          rw [heq, hcSame (-1)]
          simp [hodd_t, show ¬ Even (-1 : ℤ) by decide]
        · by_cases hlt_end : t.val + 1 < D₁.length + D₂.length
          · let r : ℕ := D₁.length - 2 - (t.val - (2 * D₂.length - 2))
            have heq : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
                ⟨D₁.cycEdge hD₁.isCycle.not_nil (r : ℤ),
                  (D₁.isLink_cycEdge hD₁.isCycle.not_nil (r : ℤ)).edge_mem⟩ :=
              Subtype.ext (by dsimp only [e]; split_ifs; rfl)
            have hev_iff : Even (r : ℤ) ↔ Even t.val := by
              rw [Int.even_natCast]
              exact ⟨fun ⟨q, hq⟩ ↦ ⟨n₂ + 2 * m₂ - 2 - q, by omega⟩,
                fun ⟨q, hq⟩ ↦ ⟨n₂ + 2 * m₂ - 2 - q, by omega⟩⟩
            rw [heq, D₁.color_cycEdge hD₁ _, hc₁]
            simp [hev_iff]
          · have heq : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
                ⟨ePlus2 ((D₂.length - 2 : ℕ) : ℤ),
                  (hPlus2 ((D₂.length - 2 : ℕ) : ℤ)).edge_mem⟩ :=
              Subtype.ext (by dsimp only [e]; split_ifs; rfl)
            have hodd_t : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
            have hev_d : Even ((D₂.length - 2 : ℕ) : ℤ) := by
              rw [Int.even_natCast]
              exact ⟨m₂ - 1, by omega⟩
            rw [heq, hcPlus2]
            simp [hodd_t, hev_d]
  refine merge_of_bipartite_idx hD₁ hD₂ hdisj δ isLeft idx vAt ?_ ?_ ?_ ?_ ?_ e hlink hcol
  · intro s
    simp only [vAt, ladderBlockVert, isLeft, idx, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t hlt hL
    rw [decide_eq_true_eq] at hL
    dsimp only [idx]
    split_ifs <;> omega
  · intro t _ hR
    rw [decide_eq_false_iff_not] at hR
    dsimp only [idx]
    split_ifs <;> omega
  · intro a ha_lt b hb_lt ha hb hab
    rw [decide_eq_true_eq] at ha hb
    dsimp only [idx] at hab
    split_ifs at hab <;> omega
  · intro a _ b _ ha hb hab
    rw [decide_eq_false_iff_not] at ha hb
    dsimp only [idx] at hab
    split_ifs at hab <;> omega

private lemma merge_digon_of_two_ladders {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) {γ : EdgeColor}
    (hc₁ : C₁.firstColor c hC₁.isCycle.not_nil = γ)
    (hc₂ : C₂.firstColor c hC₂.isCycle.not_nil = γ)
    (hn_eq2 : C₁.length = 2)
    {g₀ g₁ : β} (hg₀ : G.IsLink g₀ (C₁.cycVert (-1)) (C₂.cycVert (-1)))
    (hcg₀ : c ⟨g₀, hg₀.edge_mem⟩ = γ.flip)
    (hg₁ : G.IsLink g₁ (C₁.cycVert 2) (C₂.cycVert 0))
    (hcg₁ : c ⟨g₁, hg₁.edge_mem⟩ = γ.flip) :
    G.HasAlternatingCycleMerge c C₁ C₂ := by
  obtain ⟨S₀', hp₀', hS₀'_ap, _, hS₀'_vset, hS₀'_fc, hS₀'_lc⟩ :=
    exists_opened_cycle_path hC₁ hc₁
  obtain ⟨S₁₀, hp₁₀, hS₁₀_ap, _, hS₁₀_vset, hS₁₀_fc, hS₁₀_lc⟩ :=
    exists_opened_cycle_path hC₂ hc₂
  have hv₁_1 : C₁.cycVert (-1) = C₁.cycVert 1 := cycVert_eq_of_dvd_sub C₁ ⟨-1, by omega⟩
  have hv₁_0 : C₁.cycVert 2 = C₁.cycVert 0 := cycVert_eq_of_dvd_sub C₁ ⟨1, by omega⟩
  let S₀ : G.Walk (C₁.cycVert 0) (C₁.cycVert 1) := S₀'.copy rfl hv₁_1
  have hp₀ : ¬ S₀.Nil := by simpa [S₀, ← Walk.length_eq_zero_iff, Walk.length_copy] using hp₀'
  have hp₁ : ¬ S₁₀.reverse.Nil := by
    simpa [← Walk.length_eq_zero_iff, Walk.length_reverse] using hp₁₀
  have hg₀' : G.IsLink g₀ (C₁.cycVert 1) (C₂.cycVert (-1)) := hv₁_1 ▸ hg₀
  have hg₁' : G.IsLink g₁ (C₂.cycVert 0) (C₁.cycVert 0) := (hv₁_0 ▸ hg₁).symm
  exact merge_two_disjoint_paths hdisj hp₀ hp₁
    ((Walk.isAlternatingPath_copy _ _ _ c).mpr hS₀'_ap)
    ((Walk.isAlternatingPath_reverse S₁₀ c).mpr hS₁₀_ap)
    ((Walk.vertexSet_copy _ _ _).trans hS₀'_vset)
    ((Walk.vertexSet_reverse S₁₀).trans hS₁₀_vset)
    ((Walk.firstColor_copy _ _ _ hp₀' hp₀ c).trans hS₀'_fc)
    ((Walk.lastColor_copy _ _ _ hp₀' hp₀ c).trans hS₀'_lc)
    ((Walk.firstColor_reverse hp₁₀ hp₁ c).trans hS₁₀_lc)
    ((Walk.lastColor_reverse hp₁₀ hp₁ c).trans hS₁₀_fc)
    hg₀' hg₁'
    ((congrArg c (Subtype.ext rfl)).trans hcg₀)
    ((congrArg c (Subtype.ext rfl)).trans hcg₁)

private lemma not_flip_color_neg_two {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno : ¬ G.HasAlternatingCycleMerge c C₁ C₂) {γ : EdgeColor}
    (hc₁ : C₁.firstColor c hC₁.isCycle.not_nil = γ)
    (hc₂ : C₂.firstColor c hC₂.isCycle.not_nil = γ)
    {e₀ : β} (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0))
    (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ)
    {f : β} (hf : G.IsLink f (C₁.cycVert 0) (C₂.cycVert (-2)))
    (hcf : c ⟨f, hf.edge_mem⟩ = γ.flip) : False := by
  have hL1 := full_ladder hca hC₁ hC₂ hdisj hno hc₁ hc₂ he₀ hce₀
  have hC₁r : C₁.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
  have hC₂r : C₂.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
  obtain ⟨R₂, hR₂, hR₂_len, hR₂_vset, hR₂_cycV, hR₂_cycE⟩ := hC₂r.exists_rotate 2
  have hC₁r_fc : C₁.reverse.firstColor c hC₁r.isCycle.not_nil = γ.flip := by
    rw [firstColor_reverse_cycle hC₁ hC₁r, hc₁]
  have hR₂_fc : R₂.firstColor c hR₂.isCycle.not_nil = γ.flip := by
    rw [firstColor_rotate_cycle hC₂r hR₂ 2 hR₂_cycE, firstColor_reverse_cycle hC₂ hC₂r, hc₂]
    simp [show Even (2 : ℤ) by decide]
  have hno_R : ¬ G.HasAlternatingCycleMerge c C₁.reverse R₂ :=
    fun h ↦ hno ((hasAlternatingCycleMerge_congr (Walk.vertexSet_reverse C₁)
      (hR₂_vset.trans (Walk.vertexSet_reverse C₂))).mp h)
  have hf_R : G.IsLink f (C₁.reverse.cycVert 0) (R₂.cycVert 0) := by
    simpa [hR₂_cycV 0, C₂.cycVert_reverse] using hf
  have hL2_raw := full_ladder hca hC₁r hR₂
    ((Walk.vertexSet_reverse C₁).symm ▸ (hR₂_vset.trans (Walk.vertexSet_reverse C₂)).symm ▸ hdisj)
    hno_R hC₁r_fc hR₂_fc hf_R hcf
  have hL2 : ∀ t : ℤ, ∃ (e : β) (he : G.IsLink e (C₁.cycVert t) (C₂.cycVert (t - 2))),
      c ⟨e, he.edge_mem⟩ = if Even t then γ.flip else γ := by
    intro t
    obtain ⟨e, he, hce⟩ := hL2_raw (-t)
    have hv₁ : C₁.reverse.cycVert (-t) = C₁.cycVert t := by simp [C₁.cycVert_reverse]
    have hv₂ : R₂.cycVert (-t) = C₂.cycVert (t - 2) := by
      rw [hR₂_cycV (-t), C₂.cycVert_reverse]
      congr 1
      omega
    have he' : G.IsLink e (C₁.cycVert t) (C₂.cycVert (t - 2)) := hv₁ ▸ hv₂ ▸ he
    refine ⟨e, he', ?_⟩
    have hcol_eq : c ⟨e, he'.edge_mem⟩ = c ⟨e, he.edge_mem⟩ := congrArg c (Subtype.ext rfl)
    rw [hcol_eq, hce]
    simp
  have hn2 := hC₁.two_le_length
  obtain ⟨n₂, hn_ev⟩ := hC₁.even_length
  by_cases hn_eq2 : C₁.length = 2
  · obtain ⟨g₀, hg₀, hcg₀⟩ := hL1 (-1)
    simp only [show ¬ Even (-1 : ℤ) by decide, ↓reduceIte] at hcg₀
    obtain ⟨g₁, hg₁, hcg₁⟩ := hL2 2
    simp only [show Even (2 : ℤ) by decide, ↓reduceIte, show (2 : ℤ) - 2 = 0 by omega] at hg₁ hcg₁
    exact hno (merge_digon_of_two_ladders hC₁ hC₂ hdisj hc₁ hc₂ hn_eq2 hg₀ hcg₀ hg₁ hcg₁)
  · have hn4 : 4 ≤ C₁.length := by omega
    obtain ⟨D₂, hD₂, hD₂_len, hD₂_vset, hD₂_cycV, hD₂_cycE⟩ := hC₁r.exists_rotate (-2)
    let D₁ := C₂.reverse
    have hD₁ : D₁.IsAlternatingCycle c := hC₂r
    have hD₁_fc : D₁.firstColor c hD₁.isCycle.not_nil = γ.flip := by
      rw [firstColor_reverse_cycle hC₂ hC₂r, hc₂]
    have hD₂_fc : D₂.firstColor c hD₂.isCycle.not_nil = γ.flip := by
      rw [firstColor_rotate_cycle hC₁r hD₂ (-2) hD₂_cycE, hC₁r_fc]
      simp [show Even (-2 : ℤ) by decide]
    have hD_disj : Disjoint D₁.vertexSet D₂.vertexSet := by
      rw [Walk.vertexSet_reverse, hD₂_vset, Walk.vertexSet_reverse]
      exact hdisj.symm
    have hSame_ex : ∀ u : ℤ, ∃ (e : β) (he : G.IsLink e (D₁.cycVert u) (D₂.cycVert u)),
        c ⟨e, he.edge_mem⟩ = if Even u then γ.flip else γ.flip.flip := by
      intro u
      obtain ⟨e, he, hce⟩ := hL2 (2 - u)
      have hv₁ : D₁.cycVert u = C₂.cycVert ((2 - u) - 2) := by
        simp [D₁, C₂.cycVert_reverse, show (2 - u) - 2 = -u by omega]
      have hv₂ : D₂.cycVert u = C₁.cycVert (2 - u) := by
        rw [hD₂_cycV u, C₁.cycVert_reverse]
        congr 1
        omega
      have he' : G.IsLink e (D₁.cycVert u) (D₂.cycVert u) := hv₁ ▸ hv₂ ▸ he.symm
      refine ⟨e, he', ?_⟩
      have hcol_eq : c ⟨e, he'.edge_mem⟩ = c ⟨e, he.edge_mem⟩ := congrArg c (Subtype.ext rfl)
      have hev_iff : Even (2 - u) ↔ Even u := by
        simp [Int.even_sub, show Even (2 : ℤ) by decide]
      rw [hcol_eq, hce]
      simp [hev_iff]
    have hPlus2_ex : ∀ u : ℤ, ∃ (e : β) (he : G.IsLink e (D₁.cycVert u) (D₂.cycVert (u + 2))),
        c ⟨e, he.edge_mem⟩ = if Even u then γ.flip.flip else γ.flip := by
      intro u
      obtain ⟨e, he, hce⟩ := hL1 (-u)
      have hv₁ : D₁.cycVert u = C₂.cycVert (-u) := C₂.cycVert_reverse u
      have hv₂ : D₂.cycVert (u + 2) = C₁.cycVert (-u) := by
        rw [hD₂_cycV (u + 2), C₁.cycVert_reverse]
        congr 1
        omega
      have he' : G.IsLink e (D₁.cycVert u) (D₂.cycVert (u + 2)) := hv₁ ▸ hv₂ ▸ he.symm
      refine ⟨e, he', ?_⟩
      have hcol_eq : c ⟨e, he'.edge_mem⟩ = c ⟨e, he.edge_mem⟩ := congrArg c (Subtype.ext rfl)
      rw [hcol_eq, hce]
      simp
    let eSame : ℤ → β := fun u ↦ (hSame_ex u).choose
    have hSame : ∀ u : ℤ, G.IsLink (eSame u) (D₁.cycVert u) (D₂.cycVert u) :=
      fun u ↦ (hSame_ex u).choose_spec.choose
    have hcSame : ∀ u : ℤ, c ⟨eSame u, (hSame u).edge_mem⟩ =
        if Even u then γ.flip else γ.flip.flip :=
      fun u ↦ (hSame_ex u).choose_spec.choose_spec
    let ePlus2 : ℤ → β := fun u ↦ (hPlus2_ex u).choose
    have hPlus2 : ∀ u : ℤ, G.IsLink (ePlus2 u) (D₁.cycVert u) (D₂.cycVert (u + 2)) :=
      fun u ↦ (hPlus2_ex u).choose_spec.choose
    have hcPlus2 : ∀ u : ℤ, c ⟨ePlus2 u, (hPlus2 u).edge_mem⟩ =
        if Even u then γ.flip.flip else γ.flip :=
      fun u ↦ (hPlus2_ex u).choose_spec.choose_spec
    have hD₂_len' : D₂.length = C₁.length := hD₂_len.trans (Walk.length_reverse C₁)
    have hmerge_D : G.HasAlternatingCycleMerge c D₁ D₂ := by
      rcases le_or_gt D₁.length D₂.length with hle | hgt
      · exact merge_of_two_ladders_le hD₁ hD₂ hD_disj hD₁_fc hD₂_fc hSame hcSame hPlus2 hcPlus2
          hle (hD₂_len'.symm ▸ hn4)
      · exact merge_of_two_ladders_gt hD₁ hD₂ hD_disj hD₁_fc hD₂_fc hSame hcSame hPlus2 hcPlus2
          hgt (hD₂_len'.symm ▸ hn4)
    exact hno ((hasAlternatingCycleMerge_congr (Walk.vertexSet_reverse C₂)
      (hD₂_vset.trans (Walk.vertexSet_reverse C₁))).mp hmerge_D).symm

private lemma no_opposite_color_of_comp {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    (hD_disj : Disjoint D₁.vertexSet D₂.vertexSet)
    (hD_no : ¬ G.HasAlternatingCycleMerge c D₁ D₂) (b : Bool) (δ : EdgeColor)
    (hex_comp : ∀ z₁ ∈ D₁.cycleHalf (!b), ∀ z₂ ∈ D₂.cycleHalf (!b),
      ∃ (g : β) (hg : G.IsLink g z₁ z₂), c ⟨g, hg.edge_mem⟩ = δ.flip)
    {w₁ w₂ : α} (hw₁ : w₁ ∈ D₁.cycleHalf b) (hw₂ : w₂ ∈ D₂.cycleHalf b)
    (e : β) (he : G.IsLink e w₁ w₂) :
    c ⟨e, he.edge_mem⟩ = δ := by
  by_contra hne_col
  have hce : c ⟨e, he.edge_mem⟩ = δ.flip := EdgeColor.ne_iff_eq_flip.mp hne_col
  obtain ⟨E₁, hE₁, hE₁_vset, _, hE₁_fc, _, hE₁_even⟩ := exists_oriented_cycleHalf hD₁ hw₁ δ
  obtain ⟨E₂, hE₂, hE₂_vset, _, hE₂_fc, _, hE₂_even⟩ := exists_oriented_cycleHalf hD₂ hw₂ δ
  obtain ⟨S₁, hS₁_ne, hS₁_ap, _, hS₁_vset, hS₁_fc, hS₁_lc⟩ := exists_opened_cycle_path hE₁ hE₁_fc
  obtain ⟨S₂₀, hS₂₀_ne, hS₂₀_ap, _, hS₂₀_vset, hS₂₀_fc, hS₂₀_lc⟩ :=
    exists_opened_cycle_path hE₂ hE₂_fc
  have hS₂_ne : ¬ S₂₀.reverse.Nil := by simpa [← Walk.length_eq_zero_iff] using hS₂₀_ne
  have hb₁_mem : E₁.cycVert (-1) ∈ D₁.cycleHalf (!b) :=
    hE₁_even ▸ (E₁.mem_evenSubscriptSet_iff_cycVert hE₁ _).mpr ⟨-1, ⟨-1, by omega⟩, rfl⟩
  have ha₂_mem : E₂.cycVert (-1) ∈ D₂.cycleHalf (!b) :=
    hE₂_even ▸ (E₂.mem_evenSubscriptSet_iff_cycVert hE₂ _).mpr ⟨-1, ⟨-1, by omega⟩, rfl⟩
  obtain ⟨g₀, hg₀, hcg₀⟩ := hex_comp _ hb₁_mem _ ha₂_mem
  have hg₁ : G.IsLink e (E₂.cycVert 0) (E₁.cycVert 0) := by simpa using he.symm
  exact hD_no (merge_two_disjoint_paths hD_disj hS₁_ne hS₂_ne hS₁_ap
    ((Walk.isAlternatingPath_reverse S₂₀ c).mpr hS₂₀_ap)
    (hS₁_vset.trans hE₁_vset) ((Walk.vertexSet_reverse S₂₀).trans (hS₂₀_vset.trans hE₂_vset))
    hS₁_fc hS₁_lc
    ((Walk.firstColor_reverse hS₂₀_ne hS₂_ne c).trans hS₂₀_lc)
    ((Walk.lastColor_reverse hS₂₀_ne hS₂_ne c).trans hS₂₀_fc)
    hg₀ hg₁ hcg₀ ((congrArg c (Subtype.ext rfl)).trans hce))

private lemma zero_to_even_neg_color {G : Graph α β} {c : G.TwoEdgeColoring}
    (hca : G.IsClosedAlternating c) {x₁ x₂ : α} {D₁ : G.Walk x₁ x₁} {D₂ : G.Walk x₂ x₂}
    (hD₁ : D₁.IsAlternatingCycle c) (hD₂ : D₂.IsAlternatingCycle c)
    (hD_disj : Disjoint D₁.vertexSet D₂.vertexSet)
    (hD_no : ¬ G.HasAlternatingCycleMerge c D₁ D₂) {γ : EdgeColor}
    (hD₁_fc : D₁.firstColor c hD₁.isCycle.not_nil = γ)
    (hD₂_fc : D₂.firstColor c hD₂.isCycle.not_nil = γ)
    {e₀ : β} (he₀_D : G.IsLink e₀ (D₁.cycVert 0) (D₂.cycVert 0))
    (hce₀ : c ⟨e₀, he₀_D.edge_mem⟩ = γ) (k : ℕ) :
    ∃ (e : β) (he : G.IsLink e (D₁.cycVert 0) (D₂.cycVert (-2 * (k : ℤ)))),
      c ⟨e, he.edge_mem⟩ = γ := by
  induction k with
  | zero => exact ⟨e₀, by simpa using he₀_D, (congrArg c (Subtype.ext rfl)).trans hce₀⟩
  | succ k ih =>
      obtain ⟨ek, hek, hcek⟩ := ih
      have hm2 := hD₂.two_le_length
      obtain ⟨m₂, hm_ev⟩ := hD₂.even_length
      by_cases hm_eq2 : D₂.length = 2
      · have hv₂ : D₂.cycVert (-2 * ((k + 1 : ℕ) : ℤ)) = D₂.cycVert (-2 * (k : ℤ)) :=
          cycVert_eq_of_dvd_sub D₂ ⟨-1, by omega⟩
        have hek' : G.IsLink ek (D₁.cycVert 0) (D₂.cycVert (-2 * ((k + 1 : ℕ) : ℤ))) :=
          hv₂.symm ▸ hek
        exact ⟨ek, hek', (congrArg c (Subtype.ext rfl)).trans hcek⟩
      · have hm4 : 4 ≤ D₂.length := by omega
        obtain ⟨R₂, hR₂, hR₂_len, hR₂_vset, hR₂_cycV, hR₂_cycE⟩ :=
          hD₂.exists_rotate (-2 * (k : ℤ))
        have hR₂_fc : R₂.firstColor c hR₂.isCycle.not_nil = γ := by
          rw [firstColor_rotate_cycle hD₂ hR₂ (-2 * (k : ℤ)) hR₂_cycE, hD₂_fc]
          simp
        have hR_no : ¬ G.HasAlternatingCycleMerge c D₁ R₂ :=
          fun h ↦ hD_no ((hasAlternatingCycleMerge_congr rfl hR₂_vset).mp h)
        have hek_R : G.IsLink ek (D₁.cycVert 0) (R₂.cycVert 0) := by
          simpa [hR₂_cycV 0] using hek
        have hlink_m1 : G.IsLink (R₂.cycEdge hR₂.isCycle.not_nil (-1))
            (R₂.cycVert 0) (R₂.cycVert (-1)) := by
          simpa using (R₂.isLink_cycEdge hR₂.isCycle.not_nil (-1)).symm
        have hlink_m2 : G.IsLink (R₂.cycEdge hR₂.isCycle.not_nil (-2))
            (R₂.cycVert (-1)) (R₂.cycVert (-2)) := by
          simpa [show (-2 : ℤ) + 1 = -1 by omega] using
            (R₂.isLink_cycEdge hR₂.isCycle.not_nil (-2)).symm
        have hdisj_R : Disjoint D₁.vertexSet R₂.vertexSet := hR₂_vset.symm ▸ hD_disj
        have hne_cross : ∀ s : ℤ, D₁.cycVert 0 ≠ R₂.cycVert s := fun s h ↦
          Set.disjoint_left.mp hdisj_R (D₁.mem_vertexSet_cycVert 0)
            (h ▸ R₂.mem_vertexSet_cycVert s)
        have hne_R : ∀ (a b : ℕ), a ≤ 2 → b ≤ 2 → a ≠ b →
            R₂.cycVert (-(a : ℤ)) ≠ R₂.cycVert (-(b : ℤ)) := by
          intro a b ha hb hab heq
          have h1 : (-2 : ℤ) + ((2 - a : ℕ) : ℤ) = -(a : ℤ) := by omega
          have h2 : (-2 : ℤ) + ((2 - b : ℕ) : ℤ) = -(b : ℤ) := by omega
          have := R₂.cycVert_add_nat_inj hR₂.isCycle (-2) (a := 2 - a) (b := 2 - b)
            (by omega) (by omega) (by rwa [h1, h2])
          omega
        have hc_m1 : c ⟨R₂.cycEdge hR₂.isCycle.not_nil (-1), hlink_m1.edge_mem⟩ = γ.flip := by
          have heq : (⟨R₂.cycEdge hR₂.isCycle.not_nil (-1), hlink_m1.edge_mem⟩ : E(G)) =
              ⟨R₂.cycEdge hR₂.isCycle.not_nil (-1),
                (R₂.isLink_cycEdge hR₂.isCycle.not_nil (-1)).edge_mem⟩ := Subtype.ext rfl
          rw [heq, R₂.color_cycEdge hR₂ (-1), hR₂_fc]
          simp [show ¬ Even (-1 : ℤ) by decide]
        have hc_m2 : c ⟨R₂.cycEdge hR₂.isCycle.not_nil (-2), hlink_m2.edge_mem⟩ = γ := by
          have heq : (⟨R₂.cycEdge hR₂.isCycle.not_nil (-2), hlink_m2.edge_mem⟩ : E(G)) =
              ⟨R₂.cycEdge hR₂.isCycle.not_nil (-2),
                (R₂.isLink_cycEdge hR₂.isCycle.not_nil (-2)).edge_mem⟩ := Subtype.ext rfl
          rw [heq, R₂.color_cycEdge hR₂ (-2), hR₂_fc]
          simp [show Even (-2 : ℤ) by decide]
        have hcek_R : c ⟨ek, hek_R.edge_mem⟩ = γ :=
          (congrArg c (Subtype.ext rfl)).trans hcek
        obtain ⟨f, hf⟩ := hca.exists_isLink_of_three_edges hek_R hlink_m1 hlink_m2
          (hne_cross 0) (hne_cross (-1)) (hne_cross (-2))
          (by simpa using hne_R 0 1 (by omega) (by omega) (by omega))
          (by simpa using hne_R 0 2 (by omega) (by omega) (by omega))
          (by simpa using hne_R 1 2 (by omega) (by omega) (by omega))
          (by rw [hcek_R, hc_m1]; exact EdgeColor.self_ne_flip γ)
          (by rw [hc_m1, hc_m2]; exact EdgeColor.flip_ne_self γ)
        rcases EdgeColor.eq_or_eq_flip (c ⟨f, hf.edge_mem⟩) γ with hcf | hcf
        · have hv_end : R₂.cycVert (-2) = D₂.cycVert (-2 * ((k + 1 : ℕ) : ℤ)) := by
            rw [hR₂_cycV (-2)]
            congr 1
            push_cast
            ring
          have hf' : G.IsLink f (D₁.cycVert 0) (D₂.cycVert (-2 * ((k + 1 : ℕ) : ℤ))) :=
            hv_end ▸ hf
          exact ⟨f, hf', (congrArg c (Subtype.ext rfl)).trans hcf⟩
        · exfalso
          exact not_flip_color_neg_two hca hD₁ hR₂ hdisj_R hR_no hD₁_fc hR₂_fc hek_R hcek_R
            hf hcf

/-- **Half-Pair Cross-Edge Structure Lemma**: if `C₁` and `C₂` are vertex-disjoint alternating
cycles in a closed-alternating multigraph `(G, c)` that do not merge into a single alternating
cycle on `C₁.vertexSet ∪ C₂.vertexSet`, and an edge `e₀` of color `γ` joins `C₁.cycleHalf b₁` to
`C₂.cycleHalf b₂`, then every pair in `C₁.cycleHalf b₁ × C₂.cycleHalf b₂` is joined exclusively by
`γ`-edges (with at least one such edge) and every pair in
`C₁.cycleHalf (!b₁) × C₂.cycleHalf (!b₂)` is joined exclusively by `γ.flip`-edges (with at least
one such edge). -/
theorem IsClosedAlternating.cycleHalf_crossEdges_of_no_merge {G : Graph α β}
    {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c)
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno : ¬ G.HasAlternatingCycleMerge c C₁ C₂)
    {b₁ b₂ : Bool} {u₁ u₂ : α} (hu₁ : u₁ ∈ C₁.cycleHalf b₁) (hu₂ : u₂ ∈ C₂.cycleHalf b₂)
    {e₀ : β} (he₀ : G.IsLink e₀ u₁ u₂) :
    let γ := c ⟨e₀, he₀.edge_mem⟩
    (∀ w₁ ∈ C₁.cycleHalf b₁, ∀ w₂ ∈ C₂.cycleHalf b₂,
      (∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ) ∧
      (∀ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ)) ∧
    (∀ w₁ ∈ C₁.cycleHalf (!b₁), ∀ w₂ ∈ C₂.cycleHalf (!b₂),
      (∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ.flip) ∧
      (∀ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ.flip)) := by
  let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
  obtain ⟨D₁, hD₁, hD₁_vset, _, hD₁_fc, hD₁_odd, hD₁_even⟩ :=
    exists_oriented_cycleHalf hC₁ hu₁ γ
  obtain ⟨D₂, hD₂, hD₂_vset, _, hD₂_fc, hD₂_odd, hD₂_even⟩ :=
    exists_oriented_cycleHalf hC₂ hu₂ γ
  have hD_disj : Disjoint D₁.vertexSet D₂.vertexSet := hD₁_vset.symm ▸ hD₂_vset.symm ▸ hdisj
  have hD_no : ¬ G.HasAlternatingCycleMerge c D₁ D₂ :=
    fun h ↦ hno ((hasAlternatingCycleMerge_congr hD₁_vset hD₂_vset).mp h)
  have he₀_D : G.IsLink e₀ (D₁.cycVert 0) (D₂.cycVert 0) := by simpa using he₀
  have hce₀_D : c ⟨e₀, he₀_D.edge_mem⟩ = γ := congrArg c (Subtype.ext rfl)
  have hex_shift : ∀ s : ℤ, Even s → ∀ t : ℤ,
      ∃ (e : β) (he : G.IsLink e (D₁.cycVert t) (D₂.cycVert (s + t))),
        c ⟨e, he.edge_mem⟩ = if Even t then γ else γ.flip := by
    intro s hs t
    have ⟨a, ha⟩ := hs
    obtain ⟨m₂, hm_ev⟩ := hD₂.even_length
    have hm_pos : (0 : ℤ) < m₂ := by have := hD₂.two_le_length; omega
    let k : ℕ := ((-a) % (m₂ : ℤ)).toNat
    have hk_mod : (k : ℤ) = (-a) % (m₂ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    obtain ⟨es, hes, hces⟩ :=
      zero_to_even_neg_color hca hD₁ hD₂ hD_disj hD_no hD₁_fc hD₂_fc he₀_D hce₀_D k
    have hdvd_s : (D₂.length : ℤ) ∣ (-2 * (k : ℤ)) - s := by
      have h1 : (m₂ : ℤ) * ((-a) / (m₂ : ℤ)) = (-a) - (k : ℤ) := by
        have := Int.mul_ediv_add_emod (-a) (m₂ : ℤ); omega
      exact ⟨(-a) / (m₂ : ℤ), by
        have hm_int : (D₂.length : ℤ) = 2 * (m₂ : ℤ) := by omega
        rw [hm_int, mul_assoc, h1]; omega⟩
    have hv_s : D₂.cycVert (-2 * (k : ℤ)) = D₂.cycVert s := cycVert_eq_of_dvd_sub D₂ hdvd_s
    obtain ⟨R₂, hR₂, _, hR₂_vset, hR₂_cycV, hR₂_cycE⟩ := hD₂.exists_rotate s
    have hR₂_fc : R₂.firstColor c hR₂.isCycle.not_nil = γ := by
      rw [firstColor_rotate_cycle hD₂ hR₂ s hR₂_cycE, hD₂_fc]
      simp [hs]
    have hR_no : ¬ G.HasAlternatingCycleMerge c D₁ R₂ :=
      fun h ↦ hD_no ((hasAlternatingCycleMerge_congr rfl hR₂_vset).mp h)
    have hes_R : G.IsLink es (D₁.cycVert 0) (R₂.cycVert 0) := by
      rw [hR₂_cycV 0, add_zero, ← hv_s]
      exact hes
    obtain ⟨e, he, hce⟩ := full_ladder hca hD₁ hR₂ (hR₂_vset.symm ▸ hD_disj) hR_no
      hD₁_fc hR₂_fc hes_R ((congrArg c (Subtype.ext rfl)).trans hces) t
    have he' : G.IsLink e (D₁.cycVert t) (D₂.cycVert (s + t)) := hR₂_cycV t ▸ he
    exact ⟨e, he', (congrArg c (Subtype.ext rfl)).trans hce⟩
  have hex_odd : ∀ w₁ ∈ D₁.oddSubscriptSet, ∀ w₂ ∈ D₂.oddSubscriptSet,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨i₁, hi₁, rfl⟩ := (D₁.mem_oddSubscriptSet_iff_cycVert hD₁ w₁).mp hw₁
    obtain ⟨i₂, hi₂, rfl⟩ := (D₂.mem_oddSubscriptSet_iff_cycVert hD₂ w₂).mp hw₂
    obtain ⟨e, he, hce⟩ := hex_shift (i₂ - i₁) (hi₂.sub hi₁) i₁
    simp only [hi₁, ↓reduceIte] at hce
    have he' : G.IsLink e (D₁.cycVert i₁) (D₂.cycVert i₂) :=
      (show i₂ - i₁ + i₁ = i₂ by omega) ▸ he
    exact ⟨e, he', (congrArg c (Subtype.ext rfl)).trans hce⟩
  have hex_even : ∀ w₁ ∈ D₁.evenSubscriptSet, ∀ w₂ ∈ D₂.evenSubscriptSet,
      ∃ (e : β) (he : G.IsLink e w₁ w₂), c ⟨e, he.edge_mem⟩ = γ.flip := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨i₁, hi₁, rfl⟩ := (D₁.mem_evenSubscriptSet_iff_cycVert hD₁ w₁).mp hw₁
    obtain ⟨i₂, hi₂, rfl⟩ := (D₂.mem_evenSubscriptSet_iff_cycVert hD₂ w₂).mp hw₂
    obtain ⟨e, he, hce⟩ := hex_shift (i₂ - i₁) (hi₂.sub_odd hi₁) i₁
    simp only [Int.not_even_iff_odd.mpr hi₁, ↓reduceIte] at hce
    have he' : G.IsLink e (D₁.cycVert i₁) (D₂.cycVert i₂) :=
      (show i₂ - i₁ + i₁ = i₂ by omega) ▸ he
    exact ⟨e, he', (congrArg c (Subtype.ext rfl)).trans hce⟩
  refine ⟨fun w₁ hw₁ w₂ hw₂ ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · have hw₁' : w₁ ∈ D₁.oddSubscriptSet := hD₁_odd.symm ▸ hw₁
    have hw₂' : w₂ ∈ D₂.oddSubscriptSet := hD₂_odd.symm ▸ hw₂
    exact ⟨hex_odd w₁ hw₁' w₂ hw₂',
      no_opposite_color_of_comp hD₁ hD₂ hD_disj hD_no false γ
        (fun z₁ hz₁ z₂ hz₂ ↦ hex_even z₁ hz₁ z₂ hz₂) hw₁' hw₂'⟩
  · have hw₁' : w₁ ∈ D₁.evenSubscriptSet := hD₁_even.symm ▸ hw₁
    have hw₂' : w₂ ∈ D₂.evenSubscriptSet := hD₂_even.symm ▸ hw₂
    exact ⟨hex_even w₁ hw₁' w₂ hw₂',
      no_opposite_color_of_comp hD₁ hD₂ hD_disj hD_no true γ.flip
        (fun z₁ hz₁ z₂ hz₂ ↦ by simpa using hex_odd z₁ hz₁ z₂ hz₂) hw₁' hw₂'⟩

end TwoCycleStructure

end Graph
