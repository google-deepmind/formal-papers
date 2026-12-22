/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import PaperLib.Combinatorics.SkewSpectrum.SkewSpectralRadius

/-!
# Odd-Cycle Graph Cospectrality and Matching Polynomial Equivalence

This module proves the Cavers et al. characterization of finite odd-cycle graphs via skew
characteristic polynomials, matching polynomials, and uniform skew spectral radii.

In the forward direction, the Hou–Gutman / Cavers et al. skew Sachs coefficient theorem
(`SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even`) reduces every
coefficient `c_k(S)` of a skew adjacency matrix `S` of an odd-cycle graph `G` to the `k`-vertex
matching count `m_k(G)`, yielding the complex matching polynomial identity
`p_S(x) = (-i)^n m(G, ix)`, cospectrality of all skew adjacency matrices of `G`, and uniform skew
spectral radius `ρ(S) = ρ_s(G)` (in particular for all trees).

In the converse direction, whenever `G` contains an even cycle, we take a shortest even cycle `C₀`
of length `k₀` and average the `k₀`-th skew characteristic polynomial coefficient weighted by
`(-1) ^ |F|` over all edge-flip subsets `F ⊆ E(C₀)`. Uniqueness of an even cycle from its
edge set isolates the `C₀` contribution `± 2 ^ k₀ ≠ 0`, while any constant function has zero
alternating sum over a nonempty powerset, producing two non-cospectral skew adjacency matrices
of `G`.

## Main declarations

* **Forward direction and uniform skew spectral radius**:
  `SimpleGraph.IsOddCycleGraph.skewCharpolyCoeff_eq_matchingCount`,
  `SimpleGraph.IsOddCycleGraph.charpoly_map_complex_eq_matchingPoly`,
  `SimpleGraph.IsOddCycleGraph.charpoly_eq_of_isSkewAdjMatrix`,
  `SimpleGraph.IsOddCycleGraph.realSpectralRadius_eq_skewSpectralRadius`,
  `SimpleGraph.IsOddCycleGraph.realSpectralRadius_eq_of_isSkewAdjMatrix`,
  `SimpleGraph.IsTree.realSpectralRadius_eq_skewSpectralRadius`,
  `SimpleGraph.IsTree.realSpectralRadius_eq_of_isSkewAdjMatrix`.
* **Cycle edge sets, edge-flipping, and shortest-even-cycle Sachs expansion**:
  `SimpleGraph.dicycleEdges`, `SimpleGraph.cycleEdges`,
  `SimpleGraph.IsEvenDicycle.card_dicycleEdges`,
  `SimpleGraph.IsEvenDicycle.eq_or_eq_inv_of_dicycleEdges_eq`,
  `SimpleGraph.IsEvenDicycle.pair_inv_eq_of_dicycleEdges_eq`,
  `SimpleGraph.flipEdges`, `SimpleGraph.flipEdge`,
  `SimpleGraph.IsSkewAdjMatrix.flipEdges`, `SimpleGraph.IsSkewAdjMatrix.flipEdge`,
  `SimpleGraph.IsEvenDicycle.dicycleSign_flipEdges`,
  `SimpleGraph.IsEvenDicycle.cycleSign_flipEdges`,
  `SimpleGraph.IsEvenDicycle.cycleSign_flipEdge`,
  `SimpleGraph.evenCyclesOfLen`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_of_min_evenDicycle`.
* **Converse and main TFAE equivalences**:
  `SimpleGraph.exists_isSkewAdjMatrix_charpoly_ne_of_not_isOddCycleGraph`,
  `SimpleGraph.isOddCycleGraph_tfae`,
  `SimpleGraph.isOddCycleGraph_iff_forall_isSkewAdjMatrix_charpoly_eq_matchingPoly`,
  `SimpleGraph.forall_isSkewAdjMatrix_charpoly_eq_iff_isOddCycleGraph`.
* **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.forall_isSkewAdjMatrix_charpoly_eq_top_fin_three`,
  `SimpleGraph.charpoly_map_complex_eq_matchingPoly_top_fin_three`,
  `SimpleGraph.exists_isSkewAdjMatrix_charpoly_ne_cycleGraph_four`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

/-! ### Forward Direction and Uniform Skew Spectral Radius -/

section Forward

variable {V : Type*} [Fintype V]

/-- For every skew adjacency matrix `S` of a finite odd-cycle graph `G` and every `k : ℕ`, the
`k`-th skew characteristic polynomial coefficient `c_k(S)` equals the `k`-vertex matching count
`m_k(G)`. -/
theorem IsOddCycleGraph.skewCharpolyCoeff_eq_matchingCount [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsOddCycleGraph) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (k : ℕ) :
    S.skewCharpolyCoeff k = (G.matchingCount k : ℝ) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even hk]
    have hzero :
        ∑ U ∈ (G.elemEvenSubgraphs k).filter (fun U ↦ 0 < U.cycleCount),
          (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ False.elim ?_
      obtain ⟨hUmem, hUpos⟩ := Finset.mem_filter.mp hU
      have hU' : G.IsElemEvenSubgraph k U := mem_elemEvenSubgraphs_iff.mp hUmem
      rw [ElemEvenSubgraph.cycleCount_def] at hUpos
      obtain ⟨C, hC⟩ := Finset.card_pos.mp hUpos
      obtain ⟨c, hc, -⟩ := hU'.2.1 C hC
      exact hc.not_isOddCycleGraph hG
    rw [hzero, add_zero]
  · rw [hS.skewCharpolyCoeff_eq_zero_of_odd hk, G.matchingCount_eq_zero_of_odd hk, Nat.cast_zero]

/-- For every skew adjacency matrix `S` of a finite odd-cycle graph `G`, its complexified
characteristic polynomial equals `(-i)^{|V|} m(G, i x)`. -/
theorem IsOddCycleGraph.charpoly_map_complex_eq_matchingPoly [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsOddCycleGraph) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.charpoly.map (algebraMap ℝ ℂ) =
      Polynomial.C (-Complex.I) ^ Fintype.card V *
        (G.matchingPoly.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X) :=
  (G.charpoly_map_complex_eq_matchingPoly_iff S).mpr fun k _ ↦
    hG.skewCharpolyCoeff_eq_matchingCount hS k

/-- All skew adjacency matrices of a finite odd-cycle graph are cospectral. -/
theorem IsOddCycleGraph.charpoly_eq_of_isSkewAdjMatrix [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsOddCycleGraph) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.charpoly = S₂.charpoly :=
  (Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq S₁ S₂).mpr fun k ↦
    (hG.skewCharpolyCoeff_eq_matchingCount hS₁ k).trans
      (hG.skewCharpolyCoeff_eq_matchingCount hS₂ k).symm

/-- Every skew adjacency matrix of a finite odd-cycle graph attains the maximum skew spectral
radius `ρ_s(G)`. -/
theorem IsOddCycleGraph.realSpectralRadius_eq_skewSpectralRadius
    {G : SimpleGraph V} (hG : G.IsOddCycleGraph) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.realSpectralRadius = G.skewSpectralRadius := by
  classical
  exact hS.realSpectralRadius_eq_skewSpectralRadius_of_forall_charpoly_eq fun _ hT ↦
    hG.charpoly_eq_of_isSkewAdjMatrix hT hS

/-- All skew adjacency matrices of a finite odd-cycle graph share the same real spectral radius. -/
theorem IsOddCycleGraph.realSpectralRadius_eq_of_isSkewAdjMatrix
    {G : SimpleGraph V} (hG : G.IsOddCycleGraph) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.realSpectralRadius = S₂.realSpectralRadius :=
  (hG.realSpectralRadius_eq_skewSpectralRadius hS₁).trans
    (hG.realSpectralRadius_eq_skewSpectralRadius hS₂).symm

/-- Every skew adjacency matrix of a finite tree attains the maximum skew spectral radius
`ρ_s(G)`. -/
theorem IsTree.realSpectralRadius_eq_skewSpectralRadius
    {G : SimpleGraph V} (hG : G.IsTree) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.realSpectralRadius = G.skewSpectralRadius :=
  hG.isOddCycleGraph.realSpectralRadius_eq_skewSpectralRadius hS

/-- All skew adjacency matrices of a finite tree share the same real spectral radius. -/
theorem IsTree.realSpectralRadius_eq_of_isSkewAdjMatrix
    {G : SimpleGraph V} (hG : G.IsTree) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.realSpectralRadius = S₂.realSpectralRadius :=
  hG.isOddCycleGraph.realSpectralRadius_eq_of_isSkewAdjMatrix hS₁ hS₂

end Forward

/-! ### Cycle Edge Sets and Uniqueness from Undirected Edges -/

section CycleEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of undirected edges `{s(u, c u) | u ∈ c.support}` traversed by `c`. -/
def dicycleEdges (c : Equiv.Perm V) : Finset (Sym2 V) :=
  c.supportFinset.image (fun u ↦ s(u, c u))

/-- Definitional unfolding of `SimpleGraph.dicycleEdges`. -/
theorem dicycleEdges_def (c : Equiv.Perm V) :
    dicycleEdges c = c.supportFinset.image (fun u ↦ s(u, c u)) :=
  rfl

/-- Membership characterization for `SimpleGraph.dicycleEdges`. -/
@[simp, grind =]
theorem mem_dicycleEdges_iff {c : Equiv.Perm V} {e : Sym2 V} :
    e ∈ dicycleEdges c ↔ ∃ u ∈ c.supportFinset, s(u, c u) = e :=
  Finset.mem_image

/-- The identity permutation traverses no undirected edges. -/
@[simp]
theorem dicycleEdges_one : dicycleEdges (1 : Equiv.Perm V) = ∅ := by
  simp [dicycleEdges]

/-- Reversing a permutation preserves its set of undirected edges. -/
@[simp]
theorem dicycleEdges_inv (c : Equiv.Perm V) : dicycleEdges c⁻¹ = dicycleEdges c := by
  ext e
  simp only [mem_dicycleEdges_iff, Equiv.Perm.supportFinset_inv]
  refine ⟨fun ⟨u, hu, hEq⟩ ↦ ?_, fun ⟨u, hu, hEq⟩ ↦ ?_⟩
  · refine ⟨c⁻¹ u, ?_, ?_⟩
    · rw [← Equiv.Perm.supportFinset_inv] at hu ⊢
      exact Equiv.Perm.apply_mem_supportFinset.mpr hu
    · rw [show c (c⁻¹ u) = u by simp, Sym2.eq_swap, hEq]
  · refine ⟨c u, Equiv.Perm.apply_mem_supportFinset.mpr hu, ?_⟩
    rw [show c⁻¹ (c u) = u by simp, Sym2.eq_swap, hEq]

/-- A vertex lies in `c.support` if and only if it is incident to some edge in `dicycleEdges c`. -/
theorem mem_support_iff_exists_mem_dicycleEdges {c : Equiv.Perm V} {u : V} :
    u ∈ c.supportFinset ↔ ∃ e ∈ dicycleEdges c, u ∈ e := by
  refine ⟨fun hu ↦ ⟨s(u, c u), mem_dicycleEdges_iff.mpr ⟨u, hu, rfl⟩, by simp⟩, ?_⟩
  rintro ⟨e, he, hu⟩
  obtain ⟨x, hx, rfl⟩ := mem_dicycleEdges_iff.mp he
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hx
  · exact Equiv.Perm.apply_mem_supportFinset.mpr hx

/-- The undirected edge set of an unordered pair of permutations `C : Sym2 (Equiv.Perm V)`, defined
symmetrically via `Sym2.lift`. For an undirected cycle pair `s(c, c⁻¹)`, this equals
`dicycleEdges c`. -/
def cycleEdges (C : Sym2 (Equiv.Perm V)) : Finset (Sym2 V) :=
  C.lift ⟨fun c₁ c₂ ↦ dicycleEdges c₁ ∪ dicycleEdges c₂,
    fun _ _ ↦ Finset.union_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.cycleEdges`. -/
theorem cycleEdges_def (C : Sym2 (Equiv.Perm V)) :
    cycleEdges C =
      C.lift ⟨fun c₁ c₂ ↦ dicycleEdges c₁ ∪ dicycleEdges c₂,
        fun _ _ ↦ Finset.union_comm _ _⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.cycleEdges` on an explicit pair `s(c₁, c₂)`. -/
theorem cycleEdges_mk (c₁ c₂ : Equiv.Perm V) :
    cycleEdges s(c₁, c₂) = dicycleEdges c₁ ∪ dicycleEdges c₂ :=
  rfl

/-- For an undirected cycle pair `s(c, c⁻¹)`, `SimpleGraph.cycleEdges` equals
`dicycleEdges c`. -/
@[simp]
theorem cycleEdges_pair_inv (c : Equiv.Perm V) : cycleEdges s(c, c⁻¹) = dicycleEdges c := by
  simp [cycleEdges_mk]

private theorem injOn_mk_apply_of_isEvenDicycle {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    Set.InjOn (fun u ↦ s(u, c u)) (c.supportFinset : Set V) := by
  intro u hu v hv hEq
  rcases Sym2.eq_iff.mp hEq with ⟨huv, _⟩ | ⟨huv, hvu⟩
  · exact huv
  · exact (hc.apply_apply_ne_self hv (huv ▸ hvu)).elim

/-- Every even dicycle has as many undirected edges as vertices in its support. -/
theorem IsEvenDicycle.card_dicycleEdges {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) :
    #(dicycleEdges c) = #c.supportFinset :=
  Finset.card_image_of_injOn (injOn_mk_apply_of_isEvenDicycle hc)

/-- Every undirected edge of an even dicycle of `G` lies in `G.edgeSet`. -/
theorem IsEvenDicycle.mem_edgeSet_of_mem_dicycleEdges {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) {e : Sym2 V} (he : e ∈ dicycleEdges c) :
    e ∈ G.edgeSet := by
  obtain ⟨u, hu, rfl⟩ := mem_dicycleEdges_iff.mp he
  exact hc.adj_apply hu

private theorem eq_apply_or_eq_inv_apply_of_mem_dicycleEdges {c : Equiv.Perm V} {u v : V}
    (huv : s(u, v) ∈ dicycleEdges c) :
    v = c u ∨ v = c⁻¹ u := by
  obtain ⟨x, _, hEq⟩ := mem_dicycleEdges_iff.mp huv
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl rfl
  · right
    rw [h1]
    simp

private theorem eq_of_dicycleEdges_eq_of_apply_eq {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : G.IsEvenDicycle c₁) (hc₂ : G.IsEvenDicycle c₂)
    (hE : dicycleEdges c₁ = dicycleEdges c₂) {u₀ : V} (hu₀ : u₀ ∈ c₁.supportFinset)
    (hstep : c₂ u₀ = c₁ u₀) :
    c₁ = c₂ := by
  have hsupp : c₁.supportFinset = c₂.supportFinset := by
    ext x
    rw [mem_support_iff_exists_mem_dicycleEdges, mem_support_iff_exists_mem_dicycleEdges, hE]
  have hpow :
      ∀ n : ℕ, (c₂ ^ n) u₀ = (c₁ ^ n) u₀ ∧
        (c₂ ^ (n + 1)) u₀ = (c₁ ^ (n + 1)) u₀ := by
    intro n
    induction n with
    | zero => simpa using hstep
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      let x : V := (c₁ ^ n) u₀
      let y : V := (c₁ ^ (n + 1)) u₀
      have hx₁ : x ∈ c₁.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀
      have hx₂ : x ∈ c₂.supportFinset := hsupp ▸ hx₁
      have hy₁ : y ∈ c₁.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀
      have hy₂ : y ∈ c₂.supportFinset := hsupp ▸ hy₁
      have hcy : c₂ y = (c₂ ^ (n + 2)) u₀ := by
        dsimp only [y]
        rw [← ih.2, ← Equiv.Perm.mul_apply, ← pow_succ']
      have hc₁y : c₁ y = (c₁ ^ (n + 2)) u₀ := by
        dsimp only [y]
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hc₂x : c₂ x = y := by
        dsimp only [x, y]
        rw [← ih.1, ← Equiv.Perm.mul_apply, ← pow_succ', ih.2]
      have hinv : c₁⁻¹ y = x := by
        dsimp only [x, y]
        rw [pow_succ', Equiv.Perm.mul_apply]
        simp
      have hmem : s(y, c₂ y) ∈ dicycleEdges c₁ :=
        hE ▸ mem_dicycleEdges_iff.mpr ⟨y, hy₂, rfl⟩
      rcases eq_apply_or_eq_inv_apply_of_mem_dicycleEdges hmem with h1 | h2
      · rw [← hcy, h1, hc₁y]
      · rw [hinv] at h2
        exact (hc₂.apply_apply_ne_self hx₂ (hc₂x.symm ▸ h2)).elim
  ext v
  by_cases hv : v ∈ c₁.supportFinset
  · obtain ⟨n, hn⟩ := hc₁.isCycle.exists_pow_eq
      (Equiv.Perm.mem_supportFinset_iff.mp hu₀) (Equiv.Perm.mem_supportFinset_iff.mp hv)
    have h1 : c₁ v = (c₁ ^ (n + 1)) u₀ := by
      rw [← hn, ← Equiv.Perm.mul_apply, ← pow_succ']
    have h2 : c₂ v = (c₂ ^ (n + 1)) u₀ := by
      rw [← hn, ← (hpow n).1, ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [h1, h2, (hpow n).2]
  · have hv₂ : v ∉ c₂.supportFinset := hsupp ▸ hv
    rw [Equiv.Perm.notMem_supportFinset_iff.mp hv, Equiv.Perm.notMem_supportFinset_iff.mp hv₂]

/-- Two even dicycles of `G` with the same undirected edge set are either equal or inverses of one
another. -/
theorem IsEvenDicycle.eq_or_eq_inv_of_dicycleEdges_eq {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : G.IsEvenDicycle c₁) (hc₂ : G.IsEvenDicycle c₂)
    (hE : dicycleEdges c₁ = dicycleEdges c₂) :
    c₁ = c₂ ∨ c₁ = c₂⁻¹ := by
  obtain ⟨u₀, hu₀⟩ :=
    Finset.card_pos.mp (by linarith [hc₁.four_le_card_support] : 0 < #c₁.supportFinset)
  have hu₀₂ : u₀ ∈ c₂.supportFinset := by
    rw [mem_support_iff_exists_mem_dicycleEdges, ← hE]
    exact mem_support_iff_exists_mem_dicycleEdges.mp hu₀
  have hmem : s(u₀, c₂ u₀) ∈ dicycleEdges c₁ :=
    hE ▸ mem_dicycleEdges_iff.mpr ⟨u₀, hu₀₂, rfl⟩
  rcases eq_apply_or_eq_inv_apply_of_mem_dicycleEdges hmem with h1 | h2
  · exact Or.inl (eq_of_dicycleEdges_eq_of_apply_eq hc₁ hc₂ hE hu₀ h1)
  · right
    have hinv_eq : c₁⁻¹ = c₂ :=
      eq_of_dicycleEdges_eq_of_apply_eq hc₁.inv hc₂ (by simpa using hE)
        (by simpa [Equiv.Perm.supportFinset_inv] using hu₀) h2
    exact inv_eq_iff_eq_inv.mp hinv_eq

/-- Two even dicycles of `G` with the same undirected edge set define the same undirected cycle pair
`s(c, c⁻¹)`. -/
theorem IsEvenDicycle.pair_inv_eq_of_dicycleEdges_eq {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : G.IsEvenDicycle c₁) (hc₂ : G.IsEvenDicycle c₂)
    (hE : dicycleEdges c₁ = dicycleEdges c₂) :
    s(c₁, c₁⁻¹) = s(c₂, c₂⁻¹) := by
  rcases hc₁.eq_or_eq_inv_of_dicycleEdges_eq hc₂ hE with rfl | rfl
  · rfl
  · rw [inv_inv, Sym2.eq_swap]

end CycleEdges

/-! ### Edge-Flipping on Skew Adjacency Matrices and Cycle Signs -/

section EdgeFlipping

variable {V : Type*} [DecidableEq V]

/-- Flip (negate) the entries of a matrix `S` on every undirected edge `s(i, j) ∈ F`. -/
def flipEdges (S : Matrix V V ℝ) (F : Finset (Sym2 V)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if s(i, j) ∈ F then -S i j else S i j

/-- Definitional unfolding of `SimpleGraph.flipEdges`. -/
theorem flipEdges_def (S : Matrix V V ℝ) (F : Finset (Sym2 V)) :
    flipEdges S F = Matrix.of fun i j ↦ if s(i, j) ∈ F then -S i j else S i j :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.flipEdges`. -/
@[simp, grind =]
theorem flipEdges_apply (S : Matrix V V ℝ) (F : Finset (Sym2 V)) (i j : V) :
    flipEdges S F i j = if s(i, j) ∈ F then -S i j else S i j :=
  rfl

/-- Flipping the empty edge set leaves a matrix unchanged. -/
@[simp]
theorem flipEdges_empty (S : Matrix V V ℝ) : flipEdges S ∅ = S := by
  ext i j
  simp

/-- Flip (negate) the entries of a matrix `S` on a single undirected edge `e`. -/
def flipEdge (S : Matrix V V ℝ) (e : Sym2 V) : Matrix V V ℝ :=
  flipEdges S {e}

/-- Definitional unfolding of `SimpleGraph.flipEdge`. -/
theorem flipEdge_def (S : Matrix V V ℝ) (e : Sym2 V) :
    flipEdge S e = flipEdges S {e} :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.flipEdge`. -/
@[simp, grind =]
theorem flipEdge_apply (S : Matrix V V ℝ) (e : Sym2 V) (i j : V) :
    flipEdge S e i j = if s(i, j) = e then -S i j else S i j := by
  simp [flipEdge_def]

/-- Flipping any set of undirected edges preserves skew-symmetry (`Sᵀ = -S`). -/
theorem transpose_flipEdges_eq_neg {S : Matrix V V ℝ} (hS : Sᵀ = -S) (F : Finset (Sym2 V)) :
    (flipEdges S F)ᵀ = -flipEdges S F := by
  ext i j
  have hji : S j i = -S i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, flipEdges_apply, Sym2.eq_swap, hji]
  split_ifs <;> ring

/-- Flipping any set of undirected edges preserves `SimpleGraph.IsSkewAdjMatrix`. -/
theorem IsSkewAdjMatrix.flipEdges {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (F : Finset (Sym2 V)) :
    G.IsSkewAdjMatrix (flipEdges S F) := by
  refine ⟨transpose_flipEdges_eq_neg hS.transpose_eq_neg F,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [flipEdges_apply]
    split_ifs
    · rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]
    · exact hS.eq_one_or_neg_one_of_adj hij
  · simp only [flipEdges_apply, hS.eq_zero_of_not_adj hij, neg_zero, ite_self]

/-- Flipping a single undirected edge preserves `SimpleGraph.IsSkewAdjMatrix`. -/
theorem IsSkewAdjMatrix.flipEdge {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (e : Sym2 V) :
    G.IsSkewAdjMatrix (flipEdge S e) :=
  hS.flipEdges {e}

variable [Fintype V]

/-- Flipping an edge set `F` multiplies the dicycle sign of an even dicycle `c` by
`(-1) ^ #(dicycleEdges c ∩ F)`. -/
theorem IsEvenDicycle.dicycleSign_flipEdges {G : SimpleGraph V} {c : Equiv.Perm V}
    (hc : G.IsEvenDicycle c) (S : Matrix V V ℝ) (F : Finset (Sym2 V)) :
    dicycleSign (flipEdges S F) c = (-1 : ℝ) ^ #(dicycleEdges c ∩ F) * dicycleSign S c := by
  rw [dicycleSign_eq_prod, dicycleSign_eq_prod]
  have hfac :
      ∏ u ∈ c.supportFinset, flipEdges S F u (c u) =
        ∏ u ∈ c.supportFinset, ((if s(u, c u) ∈ F then (-1 : ℝ) else 1) * S u (c u)) :=
    Finset.prod_congr rfl fun u _ ↦ by
      simp only [flipEdges_apply]
      split_ifs <;> ring
  rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not c.supportFinset (fun u ↦ s(u, c u) ∈ F)]
  have h1 :
      ∏ u ∈ c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F),
          (if s(u, c u) ∈ F then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ #(c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F)) := by
    calc
      ∏ u ∈ c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F),
          (if s(u, c u) ∈ F then (-1 : ℝ) else 1)
          = ∏ _u ∈ c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F), (-1 : ℝ) :=
            Finset.prod_congr rfl fun u hu ↦ by
              simp only [(Finset.mem_filter.mp hu).2, ↓reduceIte]
      _ = (-1 : ℝ) ^ #(c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F)) :=
            Finset.prod_const (-1 : ℝ)
  have h2 :
      ∏ u ∈ c.supportFinset.filter (fun u ↦ s(u, c u) ∉ F),
          (if s(u, c u) ∈ F then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun u hu ↦ by simp only [(Finset.mem_filter.mp hu).2, ↓reduceIte]
  rw [h1, h2, mul_one]
  congr 1
  have himg :
      (c.supportFinset.filter (fun u ↦ s(u, c u) ∈ F)).image (fun u ↦ s(u, c u)) =
        dicycleEdges c ∩ F := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, mem_dicycleEdges_iff]
    refine ⟨fun ⟨u, ⟨hu, huF⟩, hEq⟩ ↦ ⟨⟨u, hu, hEq⟩, hEq ▸ huF⟩,
      fun ⟨⟨u, hu, hEq⟩, heF⟩ ↦ ⟨u, ⟨hu, hEq.symm ▸ heF⟩, hEq⟩⟩
  rw [← himg]
  exact (Finset.card_image_of_injOn
    ((injOn_mk_apply_of_isEvenDicycle hc).mono (Finset.filter_subset _ _))).symm

/-- Flipping an edge set `F` multiplies the undirected cycle sign of an even cycle `s(c, c⁻¹)` by
`(-1) ^ #(cycleEdges s(c, c⁻¹) ∩ F)`. -/
theorem IsEvenDicycle.cycleSign_flipEdges {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) {c : Equiv.Perm V} (hc : G.IsEvenDicycle c) (F : Finset (Sym2 V)) :
    cycleSign (flipEdges S F) s(c, c⁻¹) =
      (-1 : ℝ) ^ #(cycleEdges s(c, c⁻¹) ∩ F) * cycleSign S s(c, c⁻¹) := by
  rw [cycleSign_pair_inv (transpose_flipEdges_eq_neg hS F) hc.even_card_support,
    cycleSign_pair_inv hS hc.even_card_support, cycleEdges_pair_inv]
  exact hc.dicycleSign_flipEdges S F

/-- Flipping a single edge `e` negates `cycleSign S s(c, c⁻¹)` when
`e ∈ cycleEdges s(c, c⁻¹)` and leaves it unchanged otherwise. -/
theorem IsEvenDicycle.cycleSign_flipEdge {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) {c : Equiv.Perm V} (hc : G.IsEvenDicycle c) (e : Sym2 V) :
    cycleSign (flipEdge S e) s(c, c⁻¹) =
      if e ∈ cycleEdges s(c, c⁻¹) then -cycleSign S s(c, c⁻¹)
      else cycleSign S s(c, c⁻¹) := by
  rw [flipEdge_def, hc.cycleSign_flipEdges hS {e}]
  by_cases he : e ∈ cycleEdges s(c, c⁻¹)
  · have hinter : cycleEdges s(c, c⁻¹) ∩ {e} = {e} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr he)
    rw [hinter, Finset.card_singleton, pow_one, neg_one_mul]
    simp only [he, ↓reduceIte]
  · have hinter : cycleEdges s(c, c⁻¹) ∩ {e} = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr he)
    rw [hinter, Finset.card_empty, pow_zero, one_mul]
    simp only [he, ↓reduceIte]

end EdgeFlipping

/-! ### Shortest Even Cycles and Converse Cospectrality Theorem -/

section Converse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of undirected even cycles `s(c, c⁻¹)` of length `k` in a finite simple
graph `G`. -/
noncomputable def evenCyclesOfLen (G : SimpleGraph V) (k : ℕ) : Finset (Sym2 (Equiv.Perm V)) :=
  (@Finset.filter _ (fun c : Equiv.Perm V ↦ G.IsEvenDicycle c ∧ #c.supportFinset = k)
    (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.evenCyclesOfLen`. -/
theorem evenCyclesOfLen_def (G : SimpleGraph V) (k : ℕ) :
    G.evenCyclesOfLen k =
      (@Finset.filter _ (fun c : Equiv.Perm V ↦ G.IsEvenDicycle c ∧ #c.supportFinset = k)
        (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹)) :=
  rfl

/-- Membership characterization for `SimpleGraph.evenCyclesOfLen`. -/
@[simp, grind =]
theorem mem_evenCyclesOfLen_iff {G : SimpleGraph V} {k : ℕ} {C : Sym2 (Equiv.Perm V)} :
    C ∈ G.evenCyclesOfLen k ↔
      ∃ c, G.IsEvenDicycle c ∧ #c.supportFinset = k ∧ C = s(c, c⁻¹) := by
  simp only [evenCyclesOfLen_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, ⟨hc, hlen⟩, hEq⟩ ↦ ⟨c, hc, hlen, hEq.symm⟩,
    fun ⟨c, hc, hlen, hEq⟩ ↦ ⟨c, ⟨hc, hlen⟩, hEq.symm⟩⟩

/-- If `k` is even and no even cycle of `G` has length strictly less than `k`, then the `k`-th skew
characteristic polynomial coefficient of any skew adjacency matrix `S` of `G` satisfies
`c_k(S) = m_k(G) - 2 ∑_{C ∈ evenCyclesOfLen G k} cycleSign S C`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_eq_of_min_evenDicycle
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {k : ℕ} (hk : Even k) (hmin : ∀ c, G.IsEvenDicycle c → k ≤ #c.supportFinset) :
    S.skewCharpolyCoeff k =
      (G.matchingCount k : ℝ) - 2 * ∑ C ∈ G.evenCyclesOfLen k, cycleSign S C := by
  classical
  rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even hk, sub_eq_add_neg, ← neg_mul,
    Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_nbij (fun C : Sym2 (Equiv.Perm V) ↦ (⟨∅, {C}⟩ : ElemEvenSubgraph V))
    (fun C hC ↦ ?_) (fun C₁ _ C₂ _ hEq ↦ ?_) (fun U hU ↦ ?_) (fun C hC ↦ ?_)
  · obtain ⟨c, hc, hlen, rfl⟩ := mem_evenCyclesOfLen_iff.mp hC
    refine Finset.mem_filter.mpr ⟨mem_elemEvenSubgraphs_iff.mpr ?_, ?_⟩
    · refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun C' hC' ↦ ⟨c, hc, Finset.mem_singleton.mp hC'⟩,
        fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h₁ _ h₂ hne ↦
          (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
      simpa [cycleSupport_pair_inv] using hlen
    · simp [ElemEvenSubgraph.cycleCount_def]
  · exact Finset.singleton_injective (congrArg ElemEvenSubgraph.cycles hEq)
  · obtain ⟨hUmem, hUpos⟩ := Finset.mem_filter.mp hU
    have hU' : G.IsElemEvenSubgraph k U := mem_elemEvenSubgraphs_iff.mp hUmem
    rw [ElemEvenSubgraph.cycleCount_def] at hUpos
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hUpos
    obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hsub : cycleSupport s(c, c⁻¹) ⊆
        U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport :=
      Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem cycleSupport hC)
    have hle : k ≤ #(cycleSupport s(c, c⁻¹)) := by
      rw [cycleSupport_pair_inv]
      exact hmin c hc
    have hEqSupp : cycleSupport s(c, c⁻¹) =
        U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport :=
      Finset.eq_of_subset_of_card_le hsub (hU'.2.2.2.2.2.le.trans hle)
    have hlen : #c.supportFinset = k := by
      rw [← cycleSupport_pair_inv, hEqSupp, hU'.2.2.2.2.2]
    have hedges : U.edges = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hU'.1 e he)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by rw [Sym2.card_toFinset_of_not_isDiag e hnd]; decide : 0 < #e.toFinset)
      have huC : u ∈ cycleSupport s(c, c⁻¹) := by
        rw [hEqSupp]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hu⟩)
      exact Finset.disjoint_left.mp (hU'.2.2.2.2.1 he hC) hu huC
    have hcycles : U.cycles = {s(c, c⁻¹)} := by
      ext C'
      rw [Finset.mem_singleton]
      refine ⟨fun hC' ↦ ?_, fun hEq ↦ hEq ▸ hC⟩
      by_contra hne
      obtain ⟨c', hc', rfl⟩ := hU'.2.1 C' hC'
      obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by linarith [hc'.four_le_card_support] : 0 < #c'.supportFinset)
      have hu' : u ∈ cycleSupport s(c', c'⁻¹) := by rwa [cycleSupport_pair_inv]
      have huC : u ∈ cycleSupport s(c, c⁻¹) := by
        rw [hEqSupp]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s(c', c'⁻¹), hC', hu'⟩)
      exact Finset.disjoint_left.mp (hU'.2.2.2.1 hC' hC hne) hu' huC
    exact ⟨s(c, c⁻¹), Finset.mem_coe.mpr (mem_evenCyclesOfLen_iff.mpr ⟨c, hc, hlen, rfl⟩),
      ElemEvenSubgraph.ext hedges.symm hcycles.symm⟩
  · obtain ⟨c, hc, -, rfl⟩ := mem_evenCyclesOfLen_iff.mp hC
    have hcnt :
        ({ edges := ∅, cycles := {s(c, c⁻¹)} } : ElemEvenSubgraph V).cycleCount = 1 := by
      simp [ElemEvenSubgraph.cycleCount_def]
    rw [hcnt, pow_one, ElemEvenSubgraph.posCycleCount_def]
    rcases cycleSign_eq_one_or_neg_one hS hc with h | h
    · have hfilt :
          @Finset.filter _ (fun C' ↦ cycleSign S C' = 1) (Classical.decPred _) {s(c, c⁻¹)} =
            {s(c, c⁻¹)} := by
        ext C'
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact h
      rw [hfilt, Finset.card_singleton, h]
      norm_num
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hfilt :
          @Finset.filter _ (fun C' ↦ cycleSign S C' = 1) (Classical.decPred _) {s(c, c⁻¹)} =
            ∅ := by
        ext C'
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        rw [h]
        exact hne
      rw [hfilt, Finset.card_empty, h]
      norm_num

private theorem sum_powerset_neg_one_pow_inter_eq_zero {α : Type*} [DecidableEq α]
    {E₀ E : Finset α} {e : α} (he₀ : e ∈ E₀) (he : e ∉ E) :
    ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * (-1 : ℝ) ^ #(E ∩ F) = 0 := by
  let E₁ : Finset α := E₀.erase e
  have hE₀ : insert e E₁ = E₀ := Finset.insert_erase he₀
  have hdisj : Disjoint E₁.powerset (E₁.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    obtain ⟨F', _, rfl⟩ := Finset.mem_image.mp hF₂
    exact (Finset.notMem_erase e E₀) (Finset.mem_powerset.mp hF₁ (Finset.mem_insert_self e F'))
  have hinj : Set.InjOn (insert e) (E₁.powerset : Set (Finset α)) := by
    intro F₁ hF₁ F₂ hF₂ hEq
    have h1 : e ∉ F₁ := fun h ↦ Finset.notMem_erase e E₀ (Finset.mem_powerset.mp hF₁ h)
    have h2 : e ∉ F₂ := fun h ↦ Finset.notMem_erase e E₀ (Finset.mem_powerset.mp hF₂ h)
    have := congrArg (fun s ↦ s.erase e) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  rw [← hE₀, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  have heF : e ∉ F := fun h ↦ Finset.notMem_erase e E₀ (Finset.mem_powerset.mp hF h)
  have hinter : E ∩ insert e F = E ∩ F := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hxE, hx⟩ ↦ ⟨hxE, hx.resolve_left fun hEq ↦ he (hEq ▸ hxE)⟩,
      fun ⟨hxE, hxF⟩ ↦ ⟨hxE, Or.inr hxF⟩⟩
  rw [Finset.card_insert_of_notMem heF, hinter, pow_succ]
  ring

/-- **Converse cospectrality theorem**: every finite graph containing an even cycle admits two skew
adjacency matrices with distinct characteristic polynomials. -/
theorem exists_isSkewAdjMatrix_charpoly_ne_of_not_isOddCycleGraph
    {G : SimpleGraph V} (hG : ¬ G.IsOddCycleGraph) :
    ∃ S₁ S₂ : Matrix V V ℝ,
      G.IsSkewAdjMatrix S₁ ∧ G.IsSkewAdjMatrix S₂ ∧ S₁.charpoly ≠ S₂.charpoly := by
  classical
  have hex : ∃ k : ℕ, ∃ c : Equiv.Perm V, G.IsEvenDicycle c ∧ #c.supportFinset = k := by
    obtain ⟨c, hc⟩ := (not_isOddCycleGraph_iff_exists_isEvenDicycle G).mp hG
    exact ⟨#c.supportFinset, c, hc, rfl⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨c₀, hc₀, hc₀_len⟩ := Nat.find_spec hex
  change #c₀.supportFinset = k₀ at hc₀_len
  have hk₀_even : Even k₀ := hc₀_len ▸ hc₀.even_card_support
  have hk₀_min : ∀ c : Equiv.Perm V, G.IsEvenDicycle c → k₀ ≤ #c.supportFinset :=
    fun c hc ↦ Nat.find_min' hex ⟨c, hc, rfl⟩
  let C₀ : Sym2 (Equiv.Perm V) := s(c₀, c₀⁻¹)
  have hC₀_mem : C₀ ∈ G.evenCyclesOfLen k₀ :=
    mem_evenCyclesOfLen_iff.mpr ⟨c₀, hc₀, hc₀_len, rfl⟩
  let E₀ : Finset (Sym2 V) := cycleEdges C₀
  have hE₀_card : #E₀ = k₀ := by
    have hE₀_eq : E₀ = dicycleEdges c₀ := cycleEdges_pair_inv c₀
    rw [hE₀_eq, hc₀.card_dicycleEdges, hc₀_len]
  have hE₀_pos : 0 < #E₀ := by linarith [hc₀.four_le_card_support, hc₀_len, hE₀_card]
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hE₀_pos
  let S₀ : Matrix V V ℝ := G.defaultSkewAdjMatrix
  have hS₀ : G.IsSkewAdjMatrix S₀ := G.isSkewAdjMatrix_defaultSkewAdjMatrix
  let f : Finset (Sym2 V) → ℝ := fun F ↦
    ∑ C ∈ G.evenCyclesOfLen k₀, cycleSign (flipEdges S₀ F) C
  have hsum_f :
      ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * f F = (2 : ℝ) ^ k₀ * cycleSign S₀ C₀ := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_single C₀ ?_ (fun hnot ↦ (hnot hC₀_mem).elim)).trans ?_
    · intro C hC hne
      obtain ⟨c, hc, hclen, rfl⟩ := mem_evenCyclesOfLen_iff.mp hC
      have hE_ne : cycleEdges s(c, c⁻¹) ≠ E₀ := fun hEq ↦ by
        rw [cycleEdges_pair_inv, show E₀ = dicycleEdges c₀ from cycleEdges_pair_inv c₀] at hEq
        exact hne (hc.pair_inv_eq_of_dicycleEdges_eq hc₀ hEq)
      have hE_card : #(cycleEdges s(c, c⁻¹)) = #E₀ := by
        rw [cycleEdges_pair_inv, hc.card_dicycleEdges, hclen, hE₀_card]
      have hnot_sub : ¬ E₀ ⊆ cycleEdges s(c, c⁻¹) := fun hsub ↦
        hE_ne (Finset.eq_of_subset_of_card_le hsub hE_card.le).symm
      obtain ⟨e, heE₀, henot⟩ := Finset.not_subset.mp hnot_sub
      have hterm :
          ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * cycleSign (flipEdges S₀ F) s(c, c⁻¹) =
            (∑ F ∈ E₀.powerset,
                (-1 : ℝ) ^ #F * (-1 : ℝ) ^ #(cycleEdges s(c, c⁻¹) ∩ F)) *
              cycleSign S₀ s(c, c⁻¹) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [hc.cycleSign_flipEdges hS₀.transpose_eq_neg F]
        ring
      rw [hterm, sum_powerset_neg_one_pow_inter_eq_zero heE₀ henot, zero_mul]
    · have hterm :
          ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * cycleSign (flipEdges S₀ F) C₀ =
            (∑ F ∈ E₀.powerset, (1 : ℝ)) * cycleSign S₀ C₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        have hinter : E₀ ∩ F = F := Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hF)
        have hfl : cycleSign (flipEdges S₀ F) C₀ = (-1 : ℝ) ^ #F * cycleSign S₀ C₀ := by
          simpa only [C₀, E₀, hinter] using hc₀.cycleSign_flipEdges hS₀.transpose_eq_neg F
        rw [hfl, ← mul_assoc, ← mul_pow]
        norm_num
      rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, hE₀_card,
        Nat.cast_pow, Nat.cast_ofNat]
  have hsum_ne : ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * f F ≠ 0 := by
    rw [hsum_f]
    refine mul_ne_zero (pow_ne_zero k₀ two_ne_zero) ?_
    rcases cycleSign_eq_one_or_neg_one hS₀ hc₀ with h | h <;> (rw [h]; norm_num)
  have hsum_const : ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * f ∅ = 0 := by
    have h0 := sum_powerset_neg_one_pow_inter_eq_zero (E := (∅ : Finset (Sym2 V))) he₀
      (Finset.notMem_empty e₀)
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, mul_one] at h0
    rw [← Finset.sum_mul, h0, zero_mul]
  have hexF : ∃ F ∈ E₀.powerset, f F ≠ f ∅ := by
    by_contra hall
    push Not at hall
    have hEq : ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * f F =
        ∑ F ∈ E₀.powerset, (-1 : ℝ) ^ #F * f ∅ :=
      Finset.sum_congr rfl fun F hF ↦ by rw [hall F hF]
    exact hsum_ne (hEq.trans hsum_const)
  obtain ⟨F, _, hF_ne⟩ := hexF
  refine ⟨S₀, flipEdges S₀ F, hS₀, hS₀.flipEdges F, fun hchar ↦ hF_ne ?_⟩
  have hcoeff : S₀.skewCharpolyCoeff k₀ = (flipEdges S₀ F).skewCharpolyCoeff k₀ :=
    (Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq S₀ (flipEdges S₀ F)).mp hchar k₀
  rw [hS₀.skewCharpolyCoeff_eq_of_min_evenDicycle hk₀_even hk₀_min,
    (hS₀.flipEdges F).skewCharpolyCoeff_eq_of_min_evenDicycle hk₀_even hk₀_min] at hcoeff
  have h0 : f ∅ = ∑ C ∈ G.evenCyclesOfLen k₀, cycleSign S₀ C := by simp [f]
  change ∑ C ∈ G.evenCyclesOfLen k₀, cycleSign (flipEdges S₀ F) C = f ∅
  rw [h0]
  linarith

/-- **Three-way equivalence for finite odd-cycle graphs**: for any finite simple graph `G`, the
following are equivalent:
1. `G` is an odd-cycle graph (contains no even cycle);
2. every skew adjacency matrix `S` of `G` satisfies `p_S(x) = (-i)^{|V|} m(G, i x)` over `ℂ[X]`;
3. all skew adjacency matrices of `G` are cospectral. -/
theorem isOddCycleGraph_tfae (G : SimpleGraph V) :
    List.TFAE
      [ G.IsOddCycleGraph,
        ∀ S : Matrix V V ℝ, G.IsSkewAdjMatrix S →
          S.charpoly.map (algebraMap ℝ ℂ) =
            Polynomial.C (-Complex.I) ^ Fintype.card V *
              (G.matchingPoly.map (algebraMap ℝ ℂ)).comp
                (Polynomial.C Complex.I * Polynomial.X),
        ∀ S₁ S₂ : Matrix V V ℝ, G.IsSkewAdjMatrix S₁ → G.IsSkewAdjMatrix S₂ →
          S₁.charpoly = S₂.charpoly ] := by
  tfae_have 1 → 2 := fun hG _ hS ↦ hG.charpoly_map_complex_eq_matchingPoly hS
  tfae_have 2 → 3 := fun h S₁ S₂ hS₁ hS₂ ↦
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      ((h S₁ hS₁).trans (h S₂ hS₂).symm)
  tfae_have 3 → 1 := fun h ↦ by
    by_contra hnot
    obtain ⟨S₁, S₂, hS₁, hS₂, hne⟩ :=
      exists_isSkewAdjMatrix_charpoly_ne_of_not_isOddCycleGraph hnot
    exact hne (h S₁ S₂ hS₁ hS₂)
  tfae_finish

/-- A finite simple graph `G` is an odd-cycle graph if and only if every skew adjacency matrix `S`
of `G` satisfies `p_S(x) = (-i)^{|V|} m(G, i x)` over `ℂ[X]`. -/
theorem isOddCycleGraph_iff_forall_isSkewAdjMatrix_charpoly_eq_matchingPoly (G : SimpleGraph V) :
    G.IsOddCycleGraph ↔
      ∀ S : Matrix V V ℝ, G.IsSkewAdjMatrix S →
        S.charpoly.map (algebraMap ℝ ℂ) =
          Polynomial.C (-Complex.I) ^ Fintype.card V *
            (G.matchingPoly.map (algebraMap ℝ ℂ)).comp
              (Polynomial.C Complex.I * Polynomial.X) :=
  G.isOddCycleGraph_tfae.out 1 2

/-- All skew adjacency matrices of a finite simple graph `G` are cospectral if and only if `G` is an
odd-cycle graph. -/
theorem forall_isSkewAdjMatrix_charpoly_eq_iff_isOddCycleGraph (G : SimpleGraph V) :
    (∀ S₁ S₂ : Matrix V V ℝ, G.IsSkewAdjMatrix S₁ → G.IsSkewAdjMatrix S₂ →
      S₁.charpoly = S₂.charpoly) ↔ G.IsOddCycleGraph :=
  (G.isOddCycleGraph_tfae.out 1 3).symm

end Converse

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3` (`K₃`): all skew adjacency matrices of `⊤ : SimpleGraph (Fin 3)`
are cospectral. -/
theorem forall_isSkewAdjMatrix_charpoly_eq_top_fin_three
    {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hS₁ : (⊤ : SimpleGraph (Fin 3)).IsSkewAdjMatrix S₁)
    (hS₂ : (⊤ : SimpleGraph (Fin 3)).IsSkewAdjMatrix S₂) :
    S₁.charpoly = S₂.charpoly :=
  isOddCycleGraph_top_fin_three.charpoly_eq_of_isSkewAdjMatrix hS₁ hS₂

/-- Positive witness on `Fin 3` (`K₃`): every skew adjacency matrix `S` of
`⊤ : SimpleGraph (Fin 3)` satisfies `p_S(x) = (-i)^3 m(K₃, i x)` over `ℂ[X]`. -/
theorem charpoly_map_complex_eq_matchingPoly_top_fin_three
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : (⊤ : SimpleGraph (Fin 3)).IsSkewAdjMatrix S) :
    S.charpoly.map (algebraMap ℝ ℂ) =
      Polynomial.C (-Complex.I) ^ Fintype.card (Fin 3) *
        ((⊤ : SimpleGraph (Fin 3)).matchingPoly.map (algebraMap ℝ ℂ)).comp
          (Polynomial.C Complex.I * Polynomial.X) :=
  isOddCycleGraph_top_fin_three.charpoly_map_complex_eq_matchingPoly hS

/-- Negative witness on `Fin 4` (`C₄`): `cycleGraph 4` admits two skew adjacency matrices with
distinct characteristic polynomials. -/
theorem exists_isSkewAdjMatrix_charpoly_ne_cycleGraph_four :
    ∃ S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ,
      (cycleGraph 4).IsSkewAdjMatrix S₁ ∧ (cycleGraph 4).IsSkewAdjMatrix S₂ ∧
        S₁.charpoly ≠ S₂.charpoly :=
  exists_isSkewAdjMatrix_charpoly_ne_of_not_isOddCycleGraph not_isOddCycleGraph_cycleGraph_four

end Witnesses

end SimpleGraph
