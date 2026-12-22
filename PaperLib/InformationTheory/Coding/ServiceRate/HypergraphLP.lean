module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Fractional Matchings, Fractional Vertex Covers, and Hypergraph LP Duality

This module develops fractional matchings, fractional vertex covers, weak and strong linear
programming duality, edge-induced subhypergraphs, and subhypergraph monotonicity on edge-indexed
finite multi-hypergraphs (`MultiHypergraph V E`).

## Main declarations

- `MultiHypergraph.matchingSize`, `MultiHypergraph.IsFracMatching`,
  `MultiHypergraph.vertexCoverSize`, `MultiHypergraph.IsFracVertexCover`,
  `MultiHypergraph.matchingNumber`, `MultiHypergraph.vertexCoverNumber`: fractional matching and
  fractional vertex cover functionals and numbers `ν*(H)` and `τ*(H)`.
- `MultiHypergraph.matchingSize_le_vertexCoverSize`: weak LP duality via flag-sum double counting.
- `MultiHypergraph.exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc`,
  `MultiHypergraph.matchingNumber_eq_vertexCoverNumber`: strong LP duality `ν*(H) = τ*(H)` and
  primal/dual attainment whenever every active hyperedge of `H` is nonempty.
- `MultiHypergraph.induceEdges`, `MultiHypergraph.isSubhypergraph_induceEdges`,
  `MultiHypergraph.IsFracMatching.of_isSubhypergraph`,
  `MultiHypergraph.IsFracVertexCover.of_isSubhypergraph`,
  `MultiHypergraph.matchingNumber_mono_of_isSubhypergraph`,
  `MultiHypergraph.vertexCoverNumber_mono_of_isSubhypergraph`: edge-induced subhypergraphs and
  subhypergraph monotonicity of `ν*` and `τ*`.
- `MultiHypergraph.regularCycleWitness_matchingNumber_eq`,
  `MultiHypergraph.regularCycleWitness_vertexCoverNumber_eq`: nontrivial triangle witness `K_3`
  with `ν*(K_3) = τ*(K_3) = 3 / 2`.

## References

* Hoang Ly, Emina Soljanin, V. Lalitha, *On the Service Rate Region of Reed-Muller Codes*,
  arXiv:2501.13105 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace MultiHypergraph

/-! ### Fractional matchings, fractional vertex covers, and LP duality -/

section FractionalMatchingCover

variable {V E : Type*}

/-- Total edge weight `∑ e ∈ H.edges, w e` of a weight vector `w : E → ℝ` on `H`. -/
def matchingSize (H : MultiHypergraph V E) (w : E → ℝ) : ℝ := ∑ e ∈ H.edges, w e

/-- Definitional unfolding of `MultiHypergraph.matchingSize`. -/
lemma matchingSize_def (H : MultiHypergraph V E) (w : E → ℝ) :
    H.matchingSize w = ∑ e ∈ H.edges, w e := rfl

/-- The matching size on `MultiHypergraph.empty` is `0`. -/
@[simp] lemma matchingSize_empty (w : E → ℝ) : (empty : MultiHypergraph V E).matchingSize w = 0 :=
  by simp [matchingSize_def]

/-- A *fractional matching* of `H` is nonnegative on `H.edges` with incident sum `≤ 1`. -/
def IsFracMatching (H : MultiHypergraph V E) (w : E → ℝ) : Prop :=
  (∀ e ∈ H.edges, 0 ≤ w e) ∧ ∀ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e ≤ 1

/-- Definitional unfolding of `MultiHypergraph.IsFracMatching`. -/
lemma isFracMatching_def (H : MultiHypergraph V E) (w : E → ℝ) :
    H.IsFracMatching w =
      ((∀ e ∈ H.edges, 0 ≤ w e) ∧ ∀ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e ≤ 1) := rfl

/-- Characterization of `MultiHypergraph.IsFracMatching`. -/
@[simp, grind =] lemma isFracMatching_iff {H : MultiHypergraph V E} {w : E → ℝ} :
    H.IsFracMatching w ↔
      (∀ e ∈ H.edges, 0 ≤ w e) ∧ ∀ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e ≤ 1 := Iff.rfl

/-- Every active hyperedge receives nonnegative weight in a fractional matching. -/
theorem IsFracMatching.nonneg {H : MultiHypergraph V E} {w : E → ℝ}
    (hw : H.IsFracMatching w) {e : E} (he : e ∈ H.edges) : 0 ≤ w e := hw.1 e he

/-- At every active vertex, the sum of weights of incident hyperedges is at most `1`. -/
theorem IsFracMatching.sum_incEdges_le {H : MultiHypergraph V E} {w : E → ℝ}
    (hw : H.IsFracMatching w) {v : V} (hv : v ∈ H.verts) :
    ∑ e ∈ H.incEdges v, w e ≤ 1 := hw.2 v hv

/-- The zero weight function is always a fractional matching. -/
theorem isFracMatching_zero (H : MultiHypergraph V E) : H.IsFracMatching 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- Total vertex weight `∑ v ∈ H.verts, y v` of a vertex-weight vector `y : V → ℝ` on `H`. -/
def vertexCoverSize (H : MultiHypergraph V E) (y : V → ℝ) : ℝ := ∑ v ∈ H.verts, y v

/-- Definitional unfolding of `MultiHypergraph.vertexCoverSize`. -/
lemma vertexCoverSize_def (H : MultiHypergraph V E) (y : V → ℝ) :
    H.vertexCoverSize y = ∑ v ∈ H.verts, y v := rfl

/-- The vertex-cover size on `MultiHypergraph.empty` is `0`. -/
@[simp] lemma vertexCoverSize_empty (y : V → ℝ) :
    (empty : MultiHypergraph V E).vertexCoverSize y = 0 := by simp [vertexCoverSize_def]

/-- A *fractional vertex cover* of `H` is nonnegative on `H.verts` with edge sum `≥ 1`. -/
def IsFracVertexCover (H : MultiHypergraph V E) (y : V → ℝ) : Prop :=
  (∀ v ∈ H.verts, 0 ≤ y v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ H.inc e, y v

/-- Definitional unfolding of `MultiHypergraph.IsFracVertexCover`. -/
lemma isFracVertexCover_def (H : MultiHypergraph V E) (y : V → ℝ) :
    H.IsFracVertexCover y =
      ((∀ v ∈ H.verts, 0 ≤ y v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ H.inc e, y v) := rfl

/-- Characterization of `MultiHypergraph.IsFracVertexCover`. -/
@[simp, grind =] lemma isFracVertexCover_iff {H : MultiHypergraph V E} {y : V → ℝ} :
    H.IsFracVertexCover y ↔
      (∀ v ∈ H.verts, 0 ≤ y v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ H.inc e, y v := Iff.rfl

/-- Every active vertex receives nonnegative weight in a fractional vertex cover. -/
theorem IsFracVertexCover.nonneg {H : MultiHypergraph V E} {y : V → ℝ}
    (hy : H.IsFracVertexCover y) {v : V} (hv : v ∈ H.verts) : 0 ≤ y v := hy.1 v hv

/-- On every active hyperedge, the incident vertex weights sum to at least `1`. -/
theorem IsFracVertexCover.one_le_sum_inc {H : MultiHypergraph V E} {y : V → ℝ}
    (hy : H.IsFracVertexCover y) {e : E} (he : e ∈ H.edges) :
    1 ≤ ∑ v ∈ H.inc e, y v := hy.2 e he

/-- The *fractional matching number* `ν*(H)` of `H`. -/
noncomputable def matchingNumber (H : MultiHypergraph V E) : ℝ :=
  sSup (H.matchingSize '' {w | H.IsFracMatching w})

/-- Definitional unfolding of `MultiHypergraph.matchingNumber`. -/
lemma matchingNumber_def (H : MultiHypergraph V E) :
    H.matchingNumber = sSup (H.matchingSize '' {w | H.IsFracMatching w}) := rfl

/-- The *fractional vertex cover number* `τ*(H)` of `H`. -/
noncomputable def vertexCoverNumber (H : MultiHypergraph V E) : ℝ :=
  sInf (H.vertexCoverSize '' {y | H.IsFracVertexCover y})

/-- Definitional unfolding of `MultiHypergraph.vertexCoverNumber`. -/
lemma vertexCoverNumber_def (H : MultiHypergraph V E) :
    H.vertexCoverNumber = sInf (H.vertexCoverSize '' {y | H.IsFracVertexCover y}) := rfl

/-- **Weak LP duality for hypergraphs.** Every fractional matching has total weight at most the
total weight of any fractional vertex cover, proved via flag-sum double counting. -/
theorem matchingSize_le_vertexCoverSize {H : MultiHypergraph V E} {w : E → ℝ} {y : V → ℝ}
    (hw : H.IsFracMatching w) (hy : H.IsFracVertexCover y) :
    H.matchingSize w ≤ H.vertexCoverSize y := by
  classical
  have h1 : H.matchingSize w ≤ ∑ e ∈ H.edges, ∑ v ∈ H.inc e, w e * y v := by
    rw [matchingSize_def]
    refine Finset.sum_le_sum fun e he ↦ ?_
    calc w e = w e * 1 := (mul_one _).symm
      _ ≤ w e * ∑ v ∈ H.inc e, y v :=
        mul_le_mul_of_nonneg_left (hy.one_le_sum_inc he) (hw.nonneg he)
      _ = ∑ v ∈ H.inc e, w e * y v := Finset.mul_sum _ _ _
  have hswap :
      ∑ e ∈ H.edges, ∑ v ∈ H.inc e, w e * y v =
        ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e * y v := by
    have hL :
        ∑ e ∈ H.edges, ∑ v ∈ H.inc e, w e * y v =
          ∑ e ∈ H.edges, ∑ v ∈ H.verts, if v ∈ H.inc e then w e * y v else 0 :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (H.inc_subset_verts he)]
    have hR :
        ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e * y v =
          ∑ v ∈ H.verts, ∑ e ∈ H.edges, if v ∈ H.inc e then w e * y v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        have hfilt : H.incEdges v = H.edges.filter (fun e ↦ v ∈ H.inc e) := by
          ext e; rw [mem_incEdges_iff, Finset.mem_filter]
        rw [hfilt, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
  have h2 : ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e * y v ≤ H.vertexCoverSize y := by
    rw [vertexCoverSize_def]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    calc ∑ e ∈ H.incEdges v, w e * y v
        = (∑ e ∈ H.incEdges v, w e) * y v := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * y v := mul_le_mul_of_nonneg_right (hw.sum_incEdges_le hv) (hy.nonneg hv)
      _ = y v := one_mul _
  exact h1.trans (hswap.trans_le h2)

/-- If every hyperedge of `H` is nonempty, the all-ones vertex weighting is a fractional vertex
cover. -/
theorem nonempty_fracVertexCover_of_nonempty_inc {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) : ∃ y : V → ℝ, H.IsFracVertexCover y := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun e he ↦ ?_⟩
  obtain ⟨v, hv⟩ := hH e he
  simpa using Finset.single_le_sum (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) hv

/-- If every hyperedge of `H` is nonempty, fractional matching sizes of `H` are bounded above. -/
theorem bddAbove_matchingSize_of_nonempty_inc {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    BddAbove (H.matchingSize '' {w | H.IsFracMatching w}) := by
  obtain ⟨y, hy⟩ := nonempty_fracVertexCover_of_nonempty_inc hH
  exact ⟨H.vertexCoverSize y, by rintro _ ⟨w, hw, rfl⟩; exact matchingSize_le_vertexCoverSize hw hy⟩

/-- Fractional vertex-cover sizes of `H` are bounded below by `0`. -/
theorem bddBelow_vertexCoverSize (H : MultiHypergraph V E) :
    BddBelow (H.vertexCoverSize '' {y | H.IsFracVertexCover y}) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact Finset.sum_nonneg fun _ hv ↦ hy.nonneg hv⟩

/-- Every fractional matching size is at most `H.matchingNumber` when all hyperedges are nonempty.
-/
theorem matchingSize_le_matchingNumber {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) {w : E → ℝ} (hw : H.IsFracMatching w) :
    H.matchingSize w ≤ H.matchingNumber :=
  le_csSup (bddAbove_matchingSize_of_nonempty_inc hH) ⟨w, hw, rfl⟩

/-- `H.vertexCoverNumber` is at most the size of every fractional vertex cover of `H`. -/
theorem vertexCoverNumber_le_vertexCoverSize {H : MultiHypergraph V E} {y : V → ℝ}
    (hy : H.IsFracVertexCover y) : H.vertexCoverNumber ≤ H.vertexCoverSize y :=
  csInf_le (bddBelow_vertexCoverSize H) ⟨y, hy, rfl⟩

/-- `H.matchingNumber` is nonnegative when all hyperedges of `H` are nonempty. -/
theorem matchingNumber_nonneg {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) : 0 ≤ H.matchingNumber := by
  simpa [matchingSize_def] using matchingSize_le_matchingNumber hH (isFracMatching_zero H)

/-- `H.vertexCoverNumber` is nonnegative. -/
theorem vertexCoverNumber_nonneg (H : MultiHypergraph V E) : 0 ≤ H.vertexCoverNumber :=
  Real.sInf_nonneg fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun _ hv ↦ hy.nonneg hv

/-- **Strong LP duality for hypergraph fractional matching and vertex cover (attainment)**: when
every active hyperedge of `H` is nonempty, optimal primal/dual weights exist and attain
`H.matchingNumber = H.vertexCoverNumber`. -/
theorem exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    ∃ (y : V → ℝ) (w : E → ℝ),
      H.IsFracVertexCover y ∧ H.IsFracMatching w ∧
        H.matchingSize w = H.matchingNumber ∧
        H.vertexCoverSize y = H.vertexCoverNumber ∧
        H.matchingNumber = H.vertexCoverNumber := by
  classical
  let A : Matrix (↥H.edges) (↥H.verts) ℝ :=
    Matrix.of fun e v ↦ if (v : V) ∈ H.inc (e : E) then 1 else 0
  let b : ↥H.edges → ℝ := fun _ ↦ 1
  let c : ↥H.verts → ℝ := fun _ ↦ 1
  have hP : ∃ x : ↥H.verts → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x := by
    refine ⟨fun _ ↦ 1,
      LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun e ↦ ?_, fun _ ↦ zero_le_one⟩⟩
    obtain ⟨v, hv⟩ := hH e.val e.property
    let v' : ↥H.verts := ⟨v, H.inc_subset_verts e.property hv⟩
    calc b e = 1 := rfl
      _ = if (v' : V) ∈ H.inc e.val then (1 : ℝ) else 0 := by simp [v', hv]
      _ ≤ ∑ u : ↥H.verts, if (u : V) ∈ H.inc e.val then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun u : ↥H.verts ↦ if (u : V) ∈ H.inc e.val then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ v')
      _ = (A *ᵥ fun _ : ↥H.verts ↦ (1 : ℝ)) e := by simp [A, Matrix.mulVec, dotProduct]
  have hD : ∃ u : ↥H.edges → ℝ, LinearProgramming.IsIneqDualFeasible A c u :=
    ⟨0, LinearProgramming.isIneqDualFeasible_iff.mpr ⟨fun _ ↦ by simp [c], fun _ ↦ le_rfl⟩⟩
  obtain ⟨x, u, hxopt, huopt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hx := (LinearProgramming.isIneqPrimalFeasible_iff).mp hxopt.isIneqPrimalFeasible
  have hu := (LinearProgramming.isIneqDualFeasible_iff).mp huopt.isIneqDualFeasible
  let y : V → ℝ := fun v ↦ if hv : v ∈ H.verts then x ⟨v, hv⟩ else 0
  let w : E → ℝ := fun e ↦ if he : e ∈ H.edges then u ⟨e, he⟩ else 0
  have hy_cover : H.IsFracVertexCover y := by
    refine ⟨fun v hv ↦ by simp [y, hv, hx.2 ⟨v, hv⟩], fun e he ↦ ?_⟩
    have hAx : (A *ᵥ x) ⟨e, he⟩ = ∑ v ∈ H.inc e, y v := by
      calc (A *ᵥ x) ⟨e, he⟩
          = ∑ v : ↥H.verts, if (v : V) ∈ H.inc e then x v else 0 := by
            simp [A, Matrix.mulVec, dotProduct]
        _ = ∑ v : ↥H.verts, if (v : V) ∈ H.inc e then y v else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by simp [y, v.property]
        _ = ∑ v ∈ H.verts, if v ∈ H.inc e then y v else 0 :=
          Finset.sum_coe_sort H.verts (fun v ↦ if v ∈ H.inc e then y v else 0)
        _ = ∑ v ∈ H.inc e, y v := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (H.inc_subset_verts he)]
    simpa [b, hAx] using hx.1 ⟨e, he⟩
  have hw_match : H.IsFracMatching w := by
    refine ⟨fun e he ↦ by simp [w, he, hu.2 ⟨e, he⟩], fun v hv ↦ ?_⟩
    have hfilt : H.incEdges v = H.edges.filter (fun e ↦ v ∈ H.inc e) := by
      ext e; rw [mem_incEdges_iff, Finset.mem_filter]
    have hAu : (Aᵀ *ᵥ u) ⟨v, hv⟩ = ∑ e ∈ H.incEdges v, w e := by
      calc (Aᵀ *ᵥ u) ⟨v, hv⟩
          = ∑ e : ↥H.edges, if v ∈ H.inc e.val then u e else 0 := by
            simp [A, Matrix.mulVec, dotProduct]
        _ = ∑ e : ↥H.edges, if (e : E) ∈ H.edges ∧ v ∈ H.inc e then w e else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by simp [w, e.property]
        _ = ∑ e ∈ H.edges, if e ∈ H.edges ∧ v ∈ H.inc e then w e else 0 :=
          Finset.sum_coe_sort H.edges (fun e ↦ if e ∈ H.edges ∧ v ∈ H.inc e then w e else 0)
        _ = ∑ e ∈ H.incEdges v, w e := by
          rw [hfilt, Finset.sum_filter]
          exact Finset.sum_congr rfl fun e he ↦ by simp [he]
    simpa [c, hAu] using hu.1 ⟨v, hv⟩
  have hy_size : H.vertexCoverSize y = c ⬝ᵥ x := by
    rw [vertexCoverSize_def, ← Finset.sum_coe_sort H.verts y]
    simpa [c, dotProduct] using Finset.sum_congr rfl fun v _ ↦ by simp [y, v.property]
  have hw_size : H.matchingSize w = b ⬝ᵥ u := by
    rw [matchingSize_def, ← Finset.sum_coe_sort H.edges w]
    simpa [b, dotProduct] using Finset.sum_congr rfl fun e _ ↦ by simp [w, e.property]
  have hmatch_eq_cover : H.matchingSize w = H.vertexCoverSize y := by rw [hw_size, hy_size, ← hEq]
  have hmatch_num : H.matchingSize w = H.matchingNumber := by
    refine le_antisymm (matchingSize_le_matchingNumber hH hw_match) ?_
    rw [hmatch_eq_cover, matchingNumber_def]
    exact csSup_le ⟨H.matchingSize 0, ⟨0, isFracMatching_zero H, rfl⟩⟩
      (by rintro _ ⟨w', hw', rfl⟩; exact matchingSize_le_vertexCoverSize hw' hy_cover)
  have hcover_num : H.vertexCoverSize y = H.vertexCoverNumber := by
    refine le_antisymm ?_ (vertexCoverNumber_le_vertexCoverSize hy_cover)
    rw [← hmatch_eq_cover, vertexCoverNumber_def]
    obtain ⟨y₀, hy₀⟩ := nonempty_fracVertexCover_of_nonempty_inc hH
    exact le_csInf ⟨H.vertexCoverSize y₀, ⟨y₀, hy₀, rfl⟩⟩
      (by rintro _ ⟨y', hy', rfl⟩; exact matchingSize_le_vertexCoverSize hw_match hy')
  exact ⟨y, w, hy_cover, hw_match, hmatch_num, hcover_num,
    hmatch_num.symm.trans (hmatch_eq_cover.trans hcover_num)⟩

/-- **LP strong duality for hypergraphs.** Whenever every active hyperedge of `H` is nonempty,
`H.matchingNumber = H.vertexCoverNumber`. -/
theorem matchingNumber_eq_vertexCoverNumber {H : MultiHypergraph V E}
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    H.matchingNumber = H.vertexCoverNumber :=
  (exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc
    hH).choose_spec.choose_spec.2.2.2.2

end FractionalMatchingCover

/-! ### Edge-induced subhypergraphs and subhypergraph monotonicity -/

section EdgeInducedSubhypergraph

variable {V E : Type*}

/-- The *edge-induced subhypergraph* `H.induceEdges S` retaining hyperedges `e ∈ H.edges` with
`e ∈ S` and all vertices incident to at least one retained hyperedge. -/
noncomputable def induceEdges (H : MultiHypergraph V E) (S : Finset E) : MultiHypergraph V E :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ S)
  let _ := Classical.decPred (fun e ↦ e ∈ H.edges ∧ e ∈ S)
  { verts := (H.edges.filter (· ∈ S)).biUnion H.inc
    edges := H.edges.filter (· ∈ S)
    inc := fun e ↦ if e ∈ H.edges ∧ e ∈ S then H.inc e else ∅
    inc_subset_verts := fun e he ↦ by
      have he' : e ∈ H.edges ∧ e ∈ S := Finset.mem_filter.mp he
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h he')]
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr he', hv⟩
    inc_eq_empty_of_notMem := fun e he ↦ by
      have he' : ¬(e ∈ H.edges ∧ e ∈ S) := fun h ↦ he (Finset.mem_filter.mpr h)
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (he' h) }

/-- Membership characterization of `(H.induceEdges S).edges`. -/
@[grind =] lemma mem_induceEdges_edges_iff {H : MultiHypergraph V E} {S : Finset E} {e : E} :
    e ∈ (H.induceEdges S).edges ↔ e ∈ H.edges ∧ e ∈ S := by
  classical
  change e ∈ @Finset.filter E (· ∈ S) (Classical.decPred _) H.edges ↔ e ∈ H.edges ∧ e ∈ S
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- Definitional unfolding of `MultiHypergraph.induceEdges`. -/
lemma induceEdges_def [DecidableEq V] (H : MultiHypergraph V E) (S : Finset E) :
    (H.induceEdges S).verts =
        (@Finset.filter E (· ∈ S) (Classical.decPred _) H.edges).biUnion H.inc ∧
      (H.induceEdges S).edges = @Finset.filter E (· ∈ S) (Classical.decPred _) H.edges ∧
      ∀ e : E, (H.induceEdges S).inc e =
        @ite _ (e ∈ H.edges ∧ e ∈ S) (Classical.dec _) (H.inc e) ∅ := by
  classical
  refine ⟨?_, ?_, fun e ↦ ?_⟩
  · ext v; simp [induceEdges]
  · ext e; simp [mem_induceEdges_edges_iff, @Finset.mem_filter _ _ (Classical.decPred _)]
  · simp [induceEdges]

/-- The vertex set of `H.induceEdges S` is the union of `H.inc e` over retained hyperedges. -/
@[simp, grind =] lemma induceEdges_verts [DecidableEq V] (H : MultiHypergraph V E) (S : Finset E) :
    (H.induceEdges S).verts =
      (@Finset.filter E (· ∈ S) (Classical.decPred _) H.edges).biUnion H.inc :=
  (induceEdges_def H S).1

/-- The edge-index set of `H.induceEdges S` is `H.edges` filtered by membership in `S`. -/
@[simp, grind =] lemma induceEdges_edges (H : MultiHypergraph V E) (S : Finset E) :
    (H.induceEdges S).edges = @Finset.filter E (· ∈ S) (Classical.decPred _) H.edges := by
  ext e; simp [mem_induceEdges_edges_iff, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Membership characterization of `(H.induceEdges S).verts`. -/
@[simp, grind =] lemma mem_induceEdges_verts_iff {H : MultiHypergraph V E} {S : Finset E} {v : V} :
    v ∈ (H.induceEdges S).verts ↔ ∃ e ∈ H.edges, e ∈ S ∧ v ∈ H.inc e := by
  classical
  rw [induceEdges_verts, Finset.mem_biUnion]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), and_assoc]

/-- On retained hyperedges `e ∈ (H.induceEdges S).edges`, the incidence map agrees with `H.inc`.
-/
lemma induceEdges_inc_of_mem {H : MultiHypergraph V E} {S : Finset E} {e : E}
    (he : e ∈ (H.induceEdges S).edges) : (H.induceEdges S).inc e = H.inc e := by
  classical
  rw [(induceEdges_def H S).2.2 e, Subsingleton.elim (Classical.dec _) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_induceEdges_edges_iff.mp he))

/-- Every edge-induced subhypergraph `H.induceEdges S` is a subhypergraph of `H`. -/
theorem isSubhypergraph_induceEdges (H : MultiHypergraph V E) (S : Finset E) :
    (H.induceEdges S).IsSubhypergraph H :=
  isSubhypergraph_iff.mpr
    ⟨fun _ hv ↦ by
        obtain ⟨e, he, _, hve⟩ := mem_induceEdges_verts_iff.mp hv
        exact H.inc_subset_verts he hve,
     fun _ he ↦ (mem_induceEdges_edges_iff.mp he).1,
     fun _ he ↦ induceEdges_inc_of_mem he⟩

/-- Restricting a fractional matching of `H₂` to any subhypergraph `H₁` remains a fractional
matching of `H₁`. -/
theorem IsFracMatching.of_isSubhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) {w : E → ℝ} (hw : H₂.IsFracMatching w) :
    H₁.IsFracMatching w := by
  refine ⟨fun e he ↦ hw.nonneg (hsub.2.1 he), fun v hv ↦ ?_⟩
  calc ∑ e ∈ H₁.incEdges v, w e
      ≤ ∑ e ∈ H₂.incEdges v, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub.incEdges_subset v)
          fun e he _ ↦ hw.nonneg (H₂.incEdges_subset_edges v he)
    _ ≤ 1 := hw.sum_incEdges_le (hsub.1 hv)

/-- Every fractional vertex cover of `H₂` restricts to a fractional vertex cover of any
subhypergraph `H₁`. -/
theorem IsFracVertexCover.of_isSubhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) {y : V → ℝ} (hy : H₂.IsFracVertexCover y) :
    H₁.IsFracVertexCover y :=
  ⟨fun v hv ↦ hy.nonneg (hsub.1 hv), fun e he ↦ by
    rw [hsub.2.2 he]; exact hy.one_le_sum_inc (hsub.2.1 he)⟩

/-- Monotonicity of `matchingNumber` under subhypergraph inclusion when all hyperedges of `H₂` are
nonempty. -/
theorem matchingNumber_mono_of_isSubhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) (hH₂ : ∀ e ∈ H₂.edges, (H₂.inc e).Nonempty) :
    H₁.matchingNumber ≤ H₂.matchingNumber := by
  classical
  rw [matchingNumber_def]
  refine csSup_le ⟨H₁.matchingSize 0, ⟨0, isFracMatching_zero H₁, rfl⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  let w' : E → ℝ := fun e ↦ if e ∈ H₁.edges then w e else 0
  have hw' : H₂.IsFracMatching w' := by
    refine ⟨fun e _ ↦ by by_cases he : e ∈ H₁.edges <;> simp [w', he, hw.nonneg], fun v _ ↦ ?_⟩
    have hsum : ∑ e ∈ H₂.incEdges v, w' e = ∑ e ∈ H₁.incEdges v, w e := by
      calc ∑ e ∈ H₂.incEdges v, w' e
          = ∑ e ∈ H₁.incEdges v, w' e := by
            refine (Finset.sum_subset (hsub.incEdges_subset v) fun e he₂ he₁ ↦ ?_).symm
            have hnot : e ∉ H₁.edges := fun he_edge ↦ he₁ <|
              mem_incEdges_iff.mpr ⟨he_edge, hsub.2.2 he_edge ▸ (mem_incEdges_iff.mp he₂).2⟩
            simp [w', hnot]
        _ = ∑ e ∈ H₁.incEdges v, w e :=
          Finset.sum_congr rfl fun e he ↦ by simp [w', H₁.incEdges_subset_edges v he]
    rw [hsum]
    by_cases hv₁ : v ∈ H₁.verts
    · exact hw.sum_incEdges_le hv₁
    · rw [H₁.incEdges_eq_empty_of_notMem hv₁, Finset.sum_empty]; exact zero_le_one
  have hsz : H₁.matchingSize w = H₂.matchingSize w' := by
    rw [matchingSize_def, matchingSize_def]
    calc ∑ e ∈ H₁.edges, w e
        = ∑ e ∈ H₁.edges, w' e := Finset.sum_congr rfl fun e he ↦ by simp [w', he]
      _ = ∑ e ∈ H₂.edges, w' e := Finset.sum_subset hsub.2.1 fun e _ he₁ ↦ by simp [w', he₁]
  exact hsz ▸ matchingSize_le_matchingNumber hH₂ hw'

/-- Monotonicity of `vertexCoverNumber` under subhypergraph inclusion when all hyperedges of `H₂`
are nonempty. -/
theorem vertexCoverNumber_mono_of_isSubhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) (hH₂ : ∀ e ∈ H₂.edges, (H₂.inc e).Nonempty) :
    H₁.vertexCoverNumber ≤ H₂.vertexCoverNumber := by
  obtain ⟨y₀, hy₀⟩ := nonempty_fracVertexCover_of_nonempty_inc hH₂
  rw [vertexCoverNumber_def]
  refine le_csInf ⟨H₂.vertexCoverSize y₀, ⟨y₀, hy₀, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  calc H₁.vertexCoverNumber
      ≤ H₁.vertexCoverSize y := vertexCoverNumber_le_vertexCoverSize (hy.of_isSubhypergraph hsub)
    _ ≤ H₂.vertexCoverSize y := by
        rw [vertexCoverSize_def, vertexCoverSize_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub.1 fun _ hv _ ↦ hy.nonneg hv

end EdgeInducedSubhypergraph

/-! ### Triangle hypergraph fractional LP duality witness (`K_3`) -/

section TriangleWitness

private lemma regularCycleWitness_incEdges_eq (v : Fin 3) {S : Finset (Fin 3)}
    (hS : ∀ e : Fin 3, v ∈ regularCycleWitness.inc e ↔ e ∈ S) :
    regularCycleWitness.incEdges v = S := by
  ext e; rw [mem_incEdges_iff, regularCycleWitness_def.2.1, and_iff_right (Finset.mem_univ _), hS e]

private lemma regularCycleWitness_inc_nonempty :
    ∀ e ∈ regularCycleWitness.edges, (regularCycleWitness.inc e).Nonempty := by
  intro e _
  have hdef := regularCycleWitness_def
  match e with
  | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hdef.2.2.1]; exact ⟨0, by simp⟩
  | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hdef.2.2.2.1]; exact ⟨1, by simp⟩
  | ⟨2, _⟩ => rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, hdef.2.2.2.2]; exact ⟨0, by simp⟩

/-- **Nontrivial triangle witness (`K_3`)**: `regularCycleWitness` on `Fin 3` has fractional
matching number `3 / 2`. -/
theorem regularCycleWitness_matchingNumber_eq : regularCycleWitness.matchingNumber = 3 / 2 := by
  have hdef := regularCycleWitness_def
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let y : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hw : regularCycleWitness.IsFracMatching w := by
    refine ⟨fun _ _ ↦ by norm_num, fun v _ ↦ ?_⟩
    have hcard : (regularCycleWitness.incEdges v).card = 2 := match v with
      | ⟨0, _⟩ => by
        rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, regularCycleWitness_incEdges_eq 0 (S := {0, 2})
          fun e ↦ by fin_cases e <;> simp [hdef.2.2.1, hdef.2.2.2.1, hdef.2.2.2.2]]
        decide
      | ⟨1, _⟩ => by
        rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, regularCycleWitness_incEdges_eq 1 (S := {0, 1})
          fun e ↦ by fin_cases e <;> simp [hdef.2.2.1, hdef.2.2.2.1, hdef.2.2.2.2]]
        decide
      | ⟨2, _⟩ => by
        rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, regularCycleWitness_incEdges_eq 2 (S := {1, 2})
          fun e ↦ by fin_cases e <;> simp [hdef.2.2.1, hdef.2.2.2.1, hdef.2.2.2.2]]
        decide
    simp [w, hcard]
  have hy : regularCycleWitness.IsFracVertexCover y := by
    refine ⟨fun _ _ ↦ by norm_num, fun e _ ↦ ?_⟩
    have hcard : (regularCycleWitness.inc e).card = 2 := match e with
      | ⟨0, _⟩ => by rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hdef.2.2.1]; decide
      | ⟨1, _⟩ => by rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hdef.2.2.2.1]; decide
      | ⟨2, _⟩ => by rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, hdef.2.2.2.2]; decide
    simp [y, hcard]
  have hw_sz : regularCycleWitness.matchingSize w = 3 / 2 := by
    rw [matchingSize_def, hdef.2.1]; norm_num [w, Fin.sum_univ_three]
  have hy_sz : regularCycleWitness.vertexCoverSize y = 3 / 2 := by
    rw [vertexCoverSize_def, hdef.1]; norm_num [y, Fin.sum_univ_three]
  refine le_antisymm ?_ (hw_sz ▸ matchingSize_le_matchingNumber regularCycleWitness_inc_nonempty hw)
  rw [matchingNumber_eq_vertexCoverNumber regularCycleWitness_inc_nonempty, ← hy_sz]
  exact vertexCoverNumber_le_vertexCoverSize hy

/-- **Nontrivial triangle witness (`K_3`)**: `regularCycleWitness` on `Fin 3` has fractional
vertex cover number `3 / 2`. -/
theorem regularCycleWitness_vertexCoverNumber_eq :
    regularCycleWitness.vertexCoverNumber = 3 / 2 := by
  rw [← matchingNumber_eq_vertexCoverNumber regularCycleWitness_inc_nonempty]
  exact regularCycleWitness_matchingNumber_eq

end TriangleWitness

end MultiHypergraph
