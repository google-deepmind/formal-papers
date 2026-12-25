/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.Nosal
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Nonnegative Matrix Spectral Bounds and Spectral Extremal Foundations

Develops Collatz–Wielandt and row-sum/column-sum spectral-radius bounds for entrywise nonnegative
real matrices, applies them to squared adjacency matrices and max-normalized Perron eigenvectors of
finite simple graphs, proves component-restriction invariance and disconnected edge-addition strict
monotonicity, and sets up the spectral extremal graph-theory API (`SimpleGraph.spexRadius`,
`SimpleGraph.IsSpexExtremal`, `SimpleGraph.IsMinorSpexExtremal`) together with concrete nontrivial
positive, negative, and hypothesis-sharpness witnesses under standard Lean axioms.

## Main definitions

- `SimpleGraph.spexRadius`: the spectral extremal radius `ex_sp(n, H)` of a forbidden graph `H` at
  order `n`.
- `SimpleGraph.IsSpexExtremal`: spectral `H`-extremality among `H`-free graphs on a finite vertex
  type `V`.
- `SimpleGraph.IsMinorSpexExtremal`: spectral `H`-minor-extremality among `H`-minor-free graphs on
  a finite vertex type `V`.

## Main results

- `Matrix.le_realSpectralRadius_of_le_mulVec`, `Matrix.realSpectralRadius_le_of_rowSum_le`,
  `Matrix.realSpectralRadius_le_of_colSum_le`: Collatz–Wielandt lower bound and row-sum/column-sum
  upper bounds for entrywise nonnegative real matrices.
- `SimpleGraph.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le`,
  `SimpleGraph.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le_nat`: second-order
  neighbor-degree sum bounds on `G.adjSpectralRadius ^ 2`.
- `SimpleGraph.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius`,
  `SimpleGraph.adjSpectralRadius_mul_apply_eq_sum_neighborFinset`,
  `SimpleGraph.adjSpectralRadius_mul_apply_le_degree`,
  `SimpleGraph.apply_le_degree_div_adjSpectralRadius`: max-normalized Perron eigenvectors and
  coordinatewise degree bounds.
- `SimpleGraph.adjSpectralRadius_induce_eq_of_component_of_ne_zero`,
  `SimpleGraph.adjSpectralRadius_induce_eq_of_component`,
  `SimpleGraph.adjSpectralRadius_lt_add_edge_of_not_connected`,
  `SimpleGraph.adjSpectralRadius_lt_sup_edge_of_not_mem_component`: component spectral-radius
  invariance and strict spectral increase under disconnected edge addition.
- `SimpleGraph.adjSpectralRadius_le_spexRadius`,
  `SimpleGraph.exists_adjSpectralRadius_eq_spexRadius`,
  `SimpleGraph.isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius`,
  `SimpleGraph.exists_isSpexExtremal`, `SimpleGraph.IsSpexExtremal.isMinorSpexExtremal`,
  `SimpleGraph.exists_isMinorSpexExtremal`: basic spectral extremal existence, characterization,
  and isomorphism-invariance API.
- `Matrix.exists_le_mulVec_realSpectralRadius_lt_of_eq_zero`,
  `Matrix.exists_le_mulVec_realSpectralRadius_lt_of_neg_entry`,
  `Matrix.exists_rowSum_le_realSpectralRadius_gt_of_neg_entry`,
  `SimpleGraph.isSpexExtremal_pathGraph_three_top_fin_three`,
  `SimpleGraph.spexRadius_three_top_fin_three`,
  `SimpleGraph.isMinorSpexExtremal_pathGraph_three_top_fin_three`,
  `SimpleGraph.not_isSpexExtremal_bot_fin_three`,
  `SimpleGraph.isSpexExtremal_completeBipartiteGraph_fin_two_two_and_not_isMinorSpexExtremal`:
  concrete nontrivial extremal evaluations and hypothesis-sharpness witnesses.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, `doi:10.1017/cbo9781139020411`.
- Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991, `doi:10.1017/cbo9780511840371`.
- Yuan Hong, *A bound on the spectral radius of graphs*, Linear Algebra and its Applications
  (1988), `doi:10.1016/0024-3795(88)90183-8`.
- Yuan Hong, Jin-Long Shu, and Kunfu Fang, *A Sharp Upper Bound of the Spectral Radius of Graphs*,
  Journal of Combinatorial Theory, Series B (2001), `doi:10.1006/jctb.2000.1997`.
- Jinlong Shu and Yarong Wu, *Sharp upper bounds on the spectral radius of graphs*, Linear Algebra
  and its Applications (2003), `doi:10.1016/j.laa.2003.07.015`.
- Michael Tait and Josh Tobin, *Three conjectures in extremal spectral graph theory*, Journal of
  Combinatorial Theory, Series B (2017), `doi:10.1016/j.jctb.2017.04.006`.
* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Matrix

/-! ### 1. Nonnegative Matrix Spectral Bounds -/

namespace Matrix

section NonnegBounds

variable {V : Type*} [Fintype V]

/-- **Collatz–Wielandt lower bound**: if `B` is entrywise nonnegative and `y ≠ 0` is nonnegative
with `∀ i, c * y i ≤ (B *ᵥ y) i`, then `c ≤ B.realSpectralRadius`. -/
theorem le_realSpectralRadius_of_le_mulVec {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) {c : ℝ}
    (hcy : ∀ i, c * y i ≤ (B *ᵥ y) i) : c ≤ B.realSpectralRadius := by
  have hle : ENNReal.ofReal c ≤ ENNReal.ofReal B.realSpectralRadius := by
    rw [B.ofReal_realSpectralRadius_eq]
    exact ofReal_le_spectralRadius_of_smul_le_mulVec hB hy hy0 hcy
  exact (ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg).mp hle

/-- **Row-sum upper bound**: if `B` is entrywise nonnegative on `[Nonempty V]` and every row sum
satisfies `∑ j, B i j ≤ M`, then `B.realSpectralRadius ≤ M`. -/
theorem realSpectralRadius_le_of_rowSum_le [Nonempty V] {B : Matrix V V ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {M : ℝ} (hrow : ∀ i, ∑ j, B i j ≤ M) :
    B.realSpectralRadius ≤ M := by
  obtain ⟨r, hr0, hρ, x, hx0, hx_ne, hBx⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB
  have hr_eq : B.realSpectralRadius = r := by
    rw [realSpectralRadius_def]
    change (spectralRadius ℂ (B.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx_ne
  have hxi_pos : 0 < x i₀ := lt_of_lt_of_le ((hx0 k).lt_of_ne' hk) (hi₀ k (Finset.mem_univ k))
  have hmul : r * x i₀ ≤ M * x i₀ := calc
    r * x i₀ = (B *ᵥ x) i₀ := by rw [hBx, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j : V, B i₀ j * x j := rfl
    _ ≤ ∑ j : V, B i₀ j * x i₀ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hB i₀ j)
    _ = (∑ j : V, B i₀ j) * x i₀ := (Finset.sum_mul Finset.univ (B i₀) (x i₀)).symm
    _ ≤ M * x i₀ := mul_le_mul_of_nonneg_right (hrow i₀) (hx0 i₀)
  exact hr_eq ▸ le_of_mul_le_mul_right hmul hxi_pos

/-- **Column-sum upper bound**: if `B` is entrywise nonnegative on `[Nonempty V]` and every column
sum satisfies `∑ i, B i j ≤ M`, then `B.realSpectralRadius ≤ M`. -/
theorem realSpectralRadius_le_of_colSum_le [Nonempty V] {B : Matrix V V ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {M : ℝ} (hcol : ∀ j, ∑ i, B i j ≤ M) :
    B.realSpectralRadius ≤ M := by
  rw [← B.realSpectralRadius_transpose]
  exact realSpectralRadius_le_of_rowSum_le (fun i j ↦ hB j i) hcol

end NonnegBounds

end Matrix

/-! ### 2. Neighbor-Degree Spectral Bounds and Normalized Perron Eigenvectors -/

namespace SimpleGraph

private lemma adjMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

section NeighborDegreeAndEigenvector

variable {V : Type*} [Fintype V]

/-- **Neighbor-degree sum bound**: on `[Nonempty V]`, if
`∀ u, ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) ≤ M`, then `G.adjSpectralRadius ^ 2 ≤ M`. -/
theorem adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℝ}
    (hM : ∀ u : V, ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) ≤ M) :
    G.adjSpectralRadius ^ 2 ≤ M := by
  classical
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hB_nn : ∀ i j : V, 0 ≤ (A * A) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (G.adjMatrix_nonneg i k) (G.adjMatrix_nonneg k j)
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hB_eig : ∀ i : V, G.adjSpectralRadius ^ 2 * v i ≤ ((A * A) *ᵥ v) i := fun i ↦ by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq,
      Pi.smul_apply, smul_eq_mul]
  have hB_row : ∀ u : V, ∑ w : V, (A * A) u w ≤ M := fun u ↦ by
    have hA1 : A *ᵥ (1 : V → ℝ) = fun x ↦ (G.degree x : ℝ) := by
      ext x; simp [A, adjMatrix_mulVec_apply]
    have hrow : ∑ w : V, (A * A) u w = ((A * A) *ᵥ (1 : V → ℝ)) u := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow, ← Matrix.mulVec_mulVec, hA1, adjMatrix_mulVec_apply]; exact hM u
  exact (Matrix.le_realSpectralRadius_of_le_mulVec hB_nn hv_nn hv_ne hB_eig).trans
    (Matrix.realSpectralRadius_le_of_rowSum_le hB_nn hB_row)

/-- Natural-number form of `SimpleGraph.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le`,
requiring no nonemptiness assumption on `V`. -/
theorem adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le_nat (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : ℕ}
    (hM : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ≤ M) :
    G.adjSpectralRadius ^ 2 ≤ M := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]; norm_num
  · exact G.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le fun u ↦ by exact_mod_cast hM u

/-- Every finite simple graph on `[Nonempty V]` admits a nonnegative eigenvector `x` for
`G.adjSpectralRadius` with `0 ≤ x v ≤ 1` everywhere and `x z = 1` at some `z`. -/
theorem exists_maxUnit_nonneg_eigenvector_adjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ (∃ z, x z = 1) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  obtain ⟨y, hy_nn, hy1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
  obtain ⟨z, -, hz_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hyz_pos : 0 < y z := lt_of_lt_of_le ((hy_nn k).lt_of_ne' hk) (hz_max k (Finset.mem_univ k))
  refine ⟨(y z)⁻¹ • y, fun v ↦ ⟨mul_nonneg (inv_nonneg.mpr hyz_pos.le) (hy_nn v), ?_⟩,
    ⟨z, ?_⟩, by rw [Matrix.mulVec_smul, heig, smul_comm]⟩
  · change (y z)⁻¹ * y v ≤ 1; rw [inv_mul_le_one₀ hyz_pos]; exact hz_max v (Finset.mem_univ v)
  · change (y z)⁻¹ * y z = 1; exact inv_mul_cancel₀ hyz_pos.ne'

/-- Coordinatewise eigenvalue equation for `G.adjSpectralRadius` over `G.neighborFinset v`. -/
theorem adjSpectralRadius_mul_apply_eq_sum_neighborFinset {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (v : V) : G.adjSpectralRadius * x v = ∑ u ∈ G.neighborFinset v, x u := by
  simpa [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hx v).symm

/-- Degree upper bound `G.adjSpectralRadius * x v ≤ G.degree v` when `∀ u, x u ≤ 1`. -/
theorem adjSpectralRadius_mul_apply_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx_le : ∀ u, x u ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    G.adjSpectralRadius * x v ≤ G.degree v := by
  rw [adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v]
  calc ∑ u ∈ G.neighborFinset v, x u ≤ ∑ _u ∈ G.neighborFinset v, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ hx_le u
    _ = (G.degree v : ℝ) := by
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

/-- Guarded coordinate bound `x v ≤ G.degree v / G.adjSpectralRadius` when
`0 < G.adjSpectralRadius`. -/
theorem apply_le_degree_div_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hρ : 0 < G.adjSpectralRadius) (hx_le : ∀ u, x u ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    x v ≤ (G.degree v : ℝ) / G.adjSpectralRadius := by
  refine (le_div_iff₀ hρ).mpr ?_; rw [mul_comm]
  exact adjSpectralRadius_mul_apply_le_degree hx_le hx_eig v

end NeighborDegreeAndEigenvector

/-! ### 3. Component Restriction and Disconnected Edge-Addition Monotonicity -/

section ComponentAndEdgeAddition

variable {V : Type*} [Fintype V]

/-- If `x` is a nonnegative eigenvector for `G.adjSpectralRadius` with `x z ≠ 0`, then
`(G.induce (G.connectedComponentMk z).supp).adjSpectralRadius = G.adjSpectralRadius`. -/
theorem adjSpectralRadius_induce_eq_of_component_of_ne_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) {z : V} (hxz : x z ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    [Fintype (G.connectedComponentMk z).supp]
    [DecidableRel (G.induce (G.connectedComponentMk z).supp).Adj] :
    (G.induce (G.connectedComponentMk z).supp).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  let C : G.ConnectedComponent := G.connectedComponentMk z
  let H : SimpleGraph C.supp := G.induce C.supp
  let xC : C.supp → ℝ := fun v ↦ x v.val
  have hxC_eig : H.adjMatrix ℝ *ᵥ xC = G.adjSpectralRadius • xC := by
    ext v; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have himg : (H.neighborFinset v).image Subtype.val = G.neighborFinset v.val := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset, H, comap_adj,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hvw, rfl⟩ ↦ hvw,
        fun hvw ↦ ⟨w, C.mem_supp_of_adj_mem_supp v.property hvw, hvw, rfl⟩⟩
    rw [show ∑ w ∈ H.neighborFinset v, xC w = ∑ w ∈ G.neighborFinset v.val, x w from by
        rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h],
      adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v.val]
  have hconn : H.Connected := C.connected_toSimpleGraph
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun v ↦ hx_nn v.val) (Function.ne_iff.mpr ⟨⟨z, rfl⟩, hxz⟩) hxC_eig).symm

/-- Component spectral-radius equality when `x z = 1`. -/
theorem adjSpectralRadius_induce_eq_of_component (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) {z : V} (hxz : x z = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    [Fintype (G.connectedComponentMk z).supp]
    [DecidableRel (G.induce (G.connectedComponentMk z).supp).Adj] :
    (G.induce (G.connectedComponentMk z).supp).adjSpectralRadius = G.adjSpectralRadius :=
  G.adjSpectralRadius_induce_eq_of_component_of_ne_zero hx_nn (hxz ▸ one_ne_zero) hx_eig

omit [Fintype V] in
/-- Adjacency in `(G.induce S).spanningCoe ⊔ SimpleGraph.fromEdgeSet {s(u, z)}` when `u ≠ z`. -/
theorem spanningCoe_induce_sup_edge_adj (G : SimpleGraph V) (S : Set V) {u z : V}
    (huz : u ≠ z) (a b : V) :
    ((G.induce S).spanningCoe ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Adj a b ↔
      (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = u ∧ b = z) ∨ (a = z ∧ b = u) := by
  simp only [sup_adj, map_adj, comap_adj, Function.Embedding.coe_subtype, Subtype.exists,
    fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨_, ha, _, hb, hab, rfl, rfl⟩ | ⟨hp, _⟩)
    · exact Or.inl ⟨ha, hb, hab⟩
    · exact Or.inr hp
  · rintro (⟨ha, hb, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨a, ha, b, hb, hab, rfl, rfl⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huz⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huz.symm⟩

/-- Deleting all edges outside `C = (G.connectedComponentMk z).supp` (where `x z = 1`) and adding
the edge `s(u, z)` for `u ∉ C` strictly increases `G.adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_add_edge_of_not_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) {z : V} (hxz : x z = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {u : V} (hu : u ∉ (G.connectedComponentMk z).supp)
    [DecidableRel ((G.induce (G.connectedComponentMk z).supp).spanningCoe ⊔
      SimpleGraph.fromEdgeSet {s(u, z)}).Adj] :
    G.adjSpectralRadius <
      ((G.induce (G.connectedComponentMk z).supp).spanningCoe ⊔
        SimpleGraph.fromEdgeSet {s(u, z)}).adjSpectralRadius := by
  classical
  let C : G.ConnectedComponent := G.connectedComponentMk z
  let S : Set V := C.supp
  let S' : Set V := insert u S
  let G₀ : SimpleGraph V := (G.induce S).spanningCoe
  let G' : SimpleGraph V := G₀ ⊔ SimpleGraph.fromEdgeSet {s(u, z)}
  have hzS : z ∈ S := rfl
  have huz : u ≠ z := fun heq ↦ hu (heq.symm ▸ hzS)
  -- Step 1: Identify `ρ(G)` with `ρ(G[S])` and embed `G[S]` into `G₀[S']`.
  have hcomp_eq := (G.adjSpectralRadius_induce_eq_of_component hx_nn hxz hx_eig).symm
  let f₀ : G.induce S →g G₀.induce S' :=
    ⟨fun a ↦ ⟨a.val, Set.mem_insert_of_mem u a.property⟩, fun {a b} hab ↦ by simpa [G₀] using hab⟩
  have hle_G₀ := f₀.adjSpectralRadius_le_of_injective
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : S' ↦ x.val) h)
  -- Step 2: Adding `s(u, z)` makes `G₀[S'] < G'[S']` and connects `G'[S']`.
  have hlt : G₀.induce S' < G'.induce S' := by
    refine lt_of_le_of_ne (fun _ _ hab ↦ Or.inl hab) fun heq ↦ ?_
    have hadj' : (G'.induce S').Adj ⟨u, Set.mem_insert u S⟩ ⟨z, Set.mem_insert_of_mem u hzS⟩ :=
      (G.spanningCoe_induce_sup_edge_adj S huz u z).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [← heq] at hadj'
    simp only [comap_adj, G₀, map_adj, Function.Embedding.coe_subtype, Subtype.exists] at hadj'
    rcases hadj' with ⟨_, ha, _, _, _, hau, _⟩
    exact hu (hau ▸ ha)
  have hconn : (G'.induce S').Connected := by
    rw [connected_iff]
    let z' : S' := ⟨z, Set.mem_insert_of_mem u hzS⟩
    refine ⟨fun a b ↦ ?_, ⟨z'⟩⟩
    have hreach_z : ∀ w : S', (G'.induce S').Reachable w z' := fun ⟨w, hw⟩ ↦ by
      rcases Set.mem_insert_iff.mp hw with rfl | hwS
      · exact Adj.reachable ((G.spanningCoe_induce_sup_edge_adj S huz w z).mpr
          (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · obtain ⟨p⟩ := C.connected_toSimpleGraph.preconnected ⟨w, hwS⟩ ⟨z, hzS⟩
        let f : G.induce S →g G'.induce S' := ⟨fun a ↦ ⟨a.val, Set.mem_insert_of_mem u a.property⟩,
          fun {a b} hab ↦ (G.spanningCoe_induce_sup_edge_adj S huz a.val b.val).mpr
            (Or.inl ⟨a.property, b.property, hab⟩)⟩
        exact (p.map f).reachable
    exact (hreach_z a).trans (hreach_z b).symm
  -- Step 3: Chain connected strict subgraph monotonicity with induced-subgraph monotonicity.
  exact hcomp_eq ▸ lt_of_le_of_lt hle_G₀ (lt_of_lt_of_le
    (hconn.adjSpectralRadius_lt_of_lt_right hlt) (G'.adjSpectralRadius_induce_le S'))

/-- Adding `s(u, z)` directly to `G` strictly increases `G.adjSpectralRadius` whenever
`u ∉ (G.connectedComponentMk z).supp` and `x z = 1`. -/
theorem adjSpectralRadius_lt_sup_edge_of_not_mem_component (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) {z : V} (hxz : x z = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {u : V} (hu : u ∉ (G.connectedComponentMk z).supp)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Adj] :
    G.adjSpectralRadius < (G ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).adjSpectralRadius := by
  classical
  exact (G.adjSpectralRadius_lt_add_edge_of_not_connected hx_nn hxz hx_eig hu).trans_le
    (adjSpectralRadius_mono (sup_le (le_sup_of_le_left (G.spanningCoe_induce_le _)) le_sup_right))

end ComponentAndEdgeAddition

/-! ### 4. Spectral Extremal Radius and Extremal Graphs -/

section SpectralExtremal

/-- The **spectral extremal radius** `spexRadius n H` of `H` at order `n`: the supremum of
`G.adjSpectralRadius` over all `H`-free graphs `G` on `Fin n` (`0` if `n = 0` or empty). -/
@[expose] noncomputable def spexRadius (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℝ :=
  sSup { ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    H.Free G ∧ G.adjSpectralRadius = ρ }

/-- Definitional unfolding of `SimpleGraph.spexRadius`. -/
theorem spexRadius_def (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    spexRadius n H = sSup { ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      H.Free G ∧ G.adjSpectralRadius = ρ } := rfl

private lemma spexRadius_set_finite (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    { ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      H.Free G ∧ G.adjSpectralRadius = ρ }.Finite := by
  classical
  refine (Set.finite_range fun G : SimpleGraph (Fin n) ↦ G.adjSpectralRadius).subset ?_
  rintro ρ ⟨G, dG, _, rfl⟩; exact ⟨G, adjSpectralRadius_congr _ dG⟩

/-- At order `0`, `spexRadius 0 H = 0`. -/
@[simp]
theorem spexRadius_zero {W : Type*} (H : SimpleGraph W) : spexRadius 0 H = 0 := by
  rw [spexRadius_def]
  set S : Set ℝ := { ρ : ℝ | ∃ (G : SimpleGraph (Fin 0)) (_ : DecidableRel G.Adj),
    H.Free G ∧ G.adjSpectralRadius = ρ }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS
      (fun _ ⟨G, dG, _, h⟩ ↦ h ▸ (@adjSpectralRadius_isEmpty _ _ _ G dG).le) fun w hw ↦ ?_
    obtain ⟨_, G, dG, hfree, rfl⟩ := hS; exact ⟨_, ⟨G, dG, hfree, rfl⟩, by simpa using hw⟩

/-- Nonnegativity of `SimpleGraph.spexRadius`. -/
theorem spexRadius_nonneg (n : ℕ) {W : Type*} (H : SimpleGraph W) : 0 ≤ spexRadius n H :=
  Real.sSup_nonneg fun _ ⟨G, _, _, h⟩ ↦ h ▸ G.adjSpectralRadius_nonneg

/-- Congruence of `SimpleGraph.spexRadius` under vertex-count equality and isomorphism. -/
theorem spexRadius_congr {n₁ n₂ : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hn : n₁ = n₂) (e : H₁ ≃g H₂) : spexRadius n₁ H₁ = spexRadius n₂ H₂ := by
  subst hn; simp only [spexRadius_def]; congr 1; ext ρ; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨G, dG, h, heq⟩ ↦ ⟨G, dG, (free_congr e .refl).mp h, heq⟩,
    fun ⟨G, dG, h, heq⟩ ↦ ⟨G, dG, (free_congr e .refl).mpr h, heq⟩⟩

/-- Every `H`-free graph on `n` vertices satisfies `G.adjSpectralRadius ≤ spexRadius n H`. -/
theorem adjSpectralRadius_le_spexRadius {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} {n : ℕ} (hfree : H.Free G)
    (hcard : Fintype.card V = n) : G.adjSpectralRadius ≤ spexRadius n H := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  exact le_csSup (spexRadius_set_finite n H).bddAbove
    ⟨G.map e.toEmbedding, inferInstance, (free_congr_right (Iso.map e G)).mp hfree,
      (Iso.map e G).adjSpectralRadius_eq.symm⟩

/-- Whenever `H ≠ ⊥`, `spexRadius n H` is attained by some `H`-free simple graph on `Fin n`. -/
theorem exists_adjSpectralRadius_eq_spexRadius (n : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H ≠ ⊥) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      H.Free G ∧ G.adjSpectralRadius = spexRadius n H := by
  classical
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (H.Free ·)
  obtain ⟨G, hGS, hGmax⟩ := S.exists_max_image (fun G ↦ G.adjSpectralRadius)
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, free_bot hH⟩⟩
  have hfree : H.Free G := (Finset.mem_filter.mp hGS).2
  refine ⟨G, inferInstance, hfree, le_antisymm (adjSpectralRadius_le_spexRadius hfree (by simp)) ?_⟩
  refine csSup_le ⟨G.adjSpectralRadius, G, inferInstance, hfree, rfl⟩ fun ρ ⟨G₀, dG₀, hG₀, hρ⟩ ↦ ?_
  rw [← hρ]
  exact (adjSpectralRadius_congr dG₀ _).trans_le
    (hGmax G₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀⟩))

section ExtremalPredicates

/-- `G` is **spectrally `H`-extremal** if `H.Free G` and `G` maximizes `adjSpectralRadius` among
`H`-free simple graphs on `V`. -/
@[expose] def IsSpexExtremal {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) : Prop :=
  H.Free G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    H.Free G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius

/-- Definitional unfolding of `SimpleGraph.IsSpexExtremal`. -/
theorem isSpexExtremal_def {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) :
    G.IsSpexExtremal H = (H.Free G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      H.Free G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) := rfl

/-- Characterization of `SimpleGraph.IsSpexExtremal` as `H`-freeness plus spectral maximality. -/
@[simp, grind =]
theorem isSpexExtremal_iff {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) :
    G.IsSpexExtremal H ↔ H.Free G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      H.Free G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius := Iff.rfl

/-- A spectrally `H`-extremal graph is `H`-free. -/
theorem IsSpexExtremal.free {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} (hG : G.IsSpexExtremal H) : H.Free G := hG.1

/-- Every `H`-free graph on `V` has spectral radius at most that of a spectrally `H`-extremal
graph on `V`. -/
theorem IsSpexExtremal.adjSpectralRadius_le {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hG : G.IsSpexExtremal H) {G' : SimpleGraph V}
    [DecidableRel G'.Adj] (hG' : H.Free G') : G'.adjSpectralRadius ≤ G.adjSpectralRadius :=
  hG.2 G' hG'

private lemma iso_isSpexExtremal_imp {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {H : SimpleGraph W} (h : G₁.IsSpexExtremal H) : G₂.IsSpexExtremal H := by
  classical
  refine ⟨(free_congr_right e).mp h.1, fun G₂' _ hG₂' ↦ ?_⟩
  let iso := Iso.map e.symm.toEquiv G₂'
  have hle := h.adjSpectralRadius_le ((free_congr_right iso).mp hG₂')
  rw [← iso.adjSpectralRadius_eq, e.adjSpectralRadius_eq] at hle
  exact hle

/-- Graph isomorphism invariance of `SimpleGraph.IsSpexExtremal` in the host graph. -/
theorem Iso.isSpexExtremal_iff {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (H : SimpleGraph W) : G₁.IsSpexExtremal H ↔ G₂.IsSpexExtremal H :=
  ⟨iso_isSpexExtremal_imp e, iso_isSpexExtremal_imp e.symm⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsSpexExtremal` in the forbidden graph. -/
theorem isSpexExtremal_congr_right {V W₁ W₂ : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.IsSpexExtremal H₁ ↔ G.IsSpexExtremal H₂ := by
  simp only [isSpexExtremal_iff, free_congr_left e]

/-- `G` is spectrally `H`-extremal iff `H.Free G` and `G.adjSpectralRadius = spexRadius |V| H`. -/
theorem isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) :
    G.IsSpexExtremal H ↔ H.Free G ∧ G.adjSpectralRadius = spexRadius (Fintype.card V) H := by
  classical
  refine ⟨fun h ↦ ⟨h.1, le_antisymm (adjSpectralRadius_le_spexRadius h.1 rfl) ?_⟩,
    fun ⟨hfree, heq⟩ ↦ ⟨hfree, fun G' _ hG' ↦ heq ▸ adjSpectralRadius_le_spexRadius hG' rfl⟩⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine csSup_le ⟨G.adjSpectralRadius, G.map e.toEmbedding, inferInstance,
      (free_congr_right (Iso.map e G)).mp h.1, (Iso.map e G).adjSpectralRadius_eq.symm⟩ ?_
  rintro ρ ⟨G₀, _, hG₀, rfl⟩
  rw [(Iso.map e.symm G₀).adjSpectralRadius_eq]
  exact h.adjSpectralRadius_le ((free_congr_right (Iso.map e.symm G₀)).mp hG₀)

/-- Whenever `H ≠ ⊥`, every finite vertex type `V` carries a spectrally `H`-extremal graph. -/
theorem exists_isSpexExtremal {V W : Type*} [Fintype V] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.IsSpexExtremal H := by
  classical
  obtain ⟨G₀, _, hfree, heq⟩ := exists_adjSpectralRadius_eq_spexRadius (Fintype.card V) hH
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨G₀.map e.toEmbedding, inferInstance,
    (isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius _ H).mpr
      ⟨(free_congr_right (Iso.map e G₀)).mp hfree,
        (Iso.map e G₀).adjSpectralRadius_eq.symm.trans heq⟩⟩

/-- `G` is **spectrally `H`-minor-extremal** if `¬ H.IsMinor G` and `G` maximizes
`adjSpectralRadius` among `H`-minor-free simple graphs on `V`. -/
@[expose] def IsMinorSpexExtremal {V W : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : SimpleGraph W) : Prop :=
  ¬ H.IsMinor G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    ¬ H.IsMinor G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius

/-- Definitional unfolding of `SimpleGraph.IsMinorSpexExtremal`. -/
theorem isMinorSpexExtremal_def {V W : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : SimpleGraph W) :
    G.IsMinorSpexExtremal H = (¬ H.IsMinor G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ H.IsMinor G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) := rfl

/-- Characterization of `SimpleGraph.IsMinorSpexExtremal` as `H`-minor exclusion plus spectral
maximality. -/
@[simp, grind =]
theorem isMinorSpexExtremal_iff {V W : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : SimpleGraph W) :
    G.IsMinorSpexExtremal H ↔ ¬ H.IsMinor G ∧ ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ H.IsMinor G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius := Iff.rfl

/-- A spectrally `H`-minor-extremal graph excludes `H` as a minor. -/
theorem IsMinorSpexExtremal.not_isMinor {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hG : G.IsMinorSpexExtremal H) :
    ¬ H.IsMinor G := hG.1

/-- Every `H`-minor-free graph on `V` has spectral radius at most that of a spectrally
`H`-minor-extremal graph on `V`. -/
theorem IsMinorSpexExtremal.adjSpectralRadius_le {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hG : G.IsMinorSpexExtremal H) {G' : SimpleGraph V}
    [DecidableRel G'.Adj] (hG' : ¬ H.IsMinor G') : G'.adjSpectralRadius ≤ G.adjSpectralRadius :=
  hG.2 G' hG'

private lemma iso_isMinorSpexExtremal_imp {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {H : SimpleGraph W} (h : G₁.IsMinorSpexExtremal H) :
    G₂.IsMinorSpexExtremal H := by
  classical
  refine ⟨mt e.isMinor_congr_right.mpr h.1, fun G₂' _ hG₂' ↦ ?_⟩
  let iso := Iso.map e.symm.toEquiv G₂'
  have hle := h.adjSpectralRadius_le (mt iso.isMinor_congr_right.mpr hG₂')
  rw [← iso.adjSpectralRadius_eq, e.adjSpectralRadius_eq] at hle; exact hle

/-- Graph isomorphism invariance of `SimpleGraph.IsMinorSpexExtremal` in the host graph. -/
theorem Iso.isMinorSpexExtremal_iff {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    G₁.IsMinorSpexExtremal H ↔ G₂.IsMinorSpexExtremal H :=
  ⟨iso_isMinorSpexExtremal_imp e, iso_isMinorSpexExtremal_imp e.symm⟩

/-- Every spectrally `H`-extremal graph excluding `H` as a minor is `H`-minor-extremal. -/
theorem IsSpexExtremal.isMinorSpexExtremal {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hG : G.IsSpexExtremal H) (hn : ¬ H.IsMinor G) :
    G.IsMinorSpexExtremal H :=
  ⟨hn, fun _ _ hG' ↦ hG.adjSpectralRadius_le fun hcon ↦ hG' hcon.isMinor⟩

/-- Whenever `H ≠ ⊥`, every finite vertex type `V` carries a spectrally `H`-minor-extremal graph. -/
theorem exists_isMinorSpexExtremal {V W : Type*} [Fintype V] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.IsMinorSpexExtremal H := by
  classical
  let S : Set (SimpleGraph V) := { G : SimpleGraph V | ¬ H.IsMinor G }
  have hbot : (⊥ : SimpleGraph V) ∈ S := by
    rintro ⟨B, hB⟩; obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hH
    induction e using Sym2.ind with | _ u v => obtain ⟨_, _, _, _, h⟩ := hB.exists_adj he; exact h
  obtain ⟨G, hGS, hGmax⟩ := S.toFinset.exists_max_image (fun G ↦ G.adjSpectralRadius)
    ⟨⊥, Set.mem_toFinset.mpr hbot⟩
  refine ⟨G, inferInstance, Set.mem_toFinset.mp hGS, fun G' dG' hG' ↦ ?_⟩
  exact (adjSpectralRadius_congr dG' _).trans_le (hGmax G' (Set.mem_toFinset.mpr hG'))

end ExtremalPredicates

end SpectralExtremal

end SimpleGraph

/-! ### 5. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

section Witnesses

namespace Matrix

/-- Sharpness of `y ≠ 0` in `Matrix.le_realSpectralRadius_of_le_mulVec`. -/
theorem exists_le_mulVec_realSpectralRadius_lt_of_eq_zero :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (c : ℝ),
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, c * y i ≤ (B *ᵥ y) i) ∧
        B.realSpectralRadius < c :=
  ⟨0, 0, 1, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ by simp, by simp [realSpectralRadius_zero]⟩

/-- Sharpness of `0 ≤ B i j` in `Matrix.le_realSpectralRadius_of_le_mulVec`. -/
theorem exists_le_mulVec_realSpectralRadius_lt_of_neg_entry :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (c : ℝ),
      (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ (∀ i, c * y i ≤ (B *ᵥ y) i) ∧ B.realSpectralRadius < c := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => 4 | 1, 1 => -2
  have hB_sq : (B.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hρ0 : B.realSpectralRadius = 0 := by
    rw [realSpectralRadius_def, show spectralRadius ℂ (B.map Complex.ofRealHom :
        Matrix (Fin 2) (Fin 2) ℂ) = 0 from by
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) bot_le
      obtain ⟨v, hv_ne, hv_eig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hv_sq : (0 : Fin 2 → ℂ) = (μ ^ 2) • v := by
        rw [← Matrix.zero_mulVec v, ← hB_sq, pow_two, ← Matrix.mulVec_mulVec, hv_eig,
          Matrix.mulVec_smul, hv_eig, smul_smul, sq]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      have hi0 := congrFun hv_sq i
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at hi0
      simp [sq_eq_zero_iff.mp (hi0.resolve_right hi)], ENNReal.toReal_zero]
  refine ⟨B, fun _ ↦ 1, 1, fun _ ↦ zero_le_one, fun h ↦ by simpa using congrFun h 0,
    fun i ↦ ?_, by rw [hρ0]; exact zero_lt_one⟩
  fin_cases i <;> norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Sharpness of `0 ≤ B i j` in `Matrix.realSpectralRadius_le_of_rowSum_le`. -/
theorem exists_rowSum_le_realSpectralRadius_gt_of_neg_entry :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ),
      (∀ i, ∑ j, B i j ≤ M) ∧ M < B.realSpectralRadius := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
  let v : Fin 2 → ℝ := ![1, -1]
  have heig : B *ᵥ v = (1 : ℝ) • v := by
    ext i
    fin_cases i <;> simp [B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (1 : ℝ) ≤ B.realSpectralRadius := by
    simpa using Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul
      (fun h0 ↦ by simpa [v] using congrFun h0 0) heig
  refine ⟨B, 0, fun i ↦ ?_, lt_of_lt_of_le zero_lt_one h1⟩
  fin_cases i <;> simp [B, Fin.sum_univ_two]

end Matrix

namespace SimpleGraph

private lemma disjoint_neighborFinset_of_free_top_fin_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (⊤ : SimpleGraph (Fin 3)).Free G)
    {u v : V} (huv : G.Adj u v) : Disjoint (G.neighborFinset v) (G.neighborFinset u) := by
  refine Finset.disjoint_left.mpr fun w hwv hwu ↦ ?_
  rw [mem_neighborFinset] at hwv hwu
  let f : Fin 3 → V := fun i ↦ match i with | 0 => u | 1 => v | 2 => w
  refine hfree ⟨⟨f, fun {a b} hab ↦ match a, b with
    | 0, 1 => huv | 0, 2 => hwu | 1, 0 => huv.symm | 1, 2 => hwv
    | 2, 0 => hwu.symm | 2, 1 => hwv.symm | 0, 0 | 1, 1 | 2, 2 => absurd rfl hab⟩,
    fun a b heq ↦ match a, b with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => absurd heq (G.ne_of_adj huv) | 0, 2 => absurd heq (G.ne_of_adj hwu)
    | 1, 0 => absurd heq.symm (G.ne_of_adj huv) | 1, 2 => absurd heq (G.ne_of_adj hwv)
    | 2, 0 => absurd heq.symm (G.ne_of_adj hwu) | 2, 1 => absurd heq.symm (G.ne_of_adj hwv)⟩

private lemma free_top_fin_three_pathGraph_three :
    (⊤ : SimpleGraph (Fin 3)).Free (pathGraph 3) := by
  rintro ⟨f, _⟩
  have h01 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h02 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have h12 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  rw [pathGraph_adj] at h01 h02 h12
  have ha := (f 0).isLt
  have hb := (f 1).isLt
  have hc := (f 2).isLt
  omega

/-- Positive witness: `pathGraph 3` is spectrally `K₃`-extremal (`IsSpexExtremal`) on `Fin 3`. -/
theorem isSpexExtremal_pathGraph_three_top_fin_three :
    (pathGraph 3).IsSpexExtremal (⊤ : SimpleGraph (Fin 3)) := by
  classical
  refine ⟨free_top_fin_three_pathGraph_three, fun G' _ hG' ↦ ?_⟩
  rw [adjSpectralRadius_pathGraph_three]
  have hcf : G'.CliqueFree 3 := fun t ht ↦ by
    rw [isNClique_iff] at ht
    have hcard := Finset.eq_univ_of_card t (by simp [ht.2])
    exact hG' ⟨⟨id, fun hab ↦ ht.1 (hcard ▸ Finset.mem_univ _)
      (hcard ▸ Finset.mem_univ _) hab⟩, Function.injective_id⟩
  have hlt3 : G'.edgeFinset.card < 3 := by
    have hsub := edgeFinset_subset_edgeFinset.mpr (le_top : G' ≤ ⊤)
    have htop3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    refine lt_of_le_of_ne ((Finset.card_le_card hsub).trans_eq htop3) fun heq ↦ ?_
    have htop : G' = ⊤ := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (by omega))
    exact hG' ⟨⟨id, fun hab ↦ htop ▸ hab⟩, Function.injective_id⟩
  exact Real.le_sqrt_of_sq_le
    (hcf.adjSpectralRadius_sq_le_card_edgeFinset.trans (by exact_mod_cast Nat.lt_succ_iff.mp hlt3))

/-- Exact evaluation witness: `spexRadius 3 (⊤ : SimpleGraph (Fin 3)) = √2`. -/
theorem spexRadius_three_top_fin_three : spexRadius 3 (⊤ : SimpleGraph (Fin 3)) = √2 := by
  have h := (isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius
    (pathGraph 3) (⊤ : SimpleGraph (Fin 3))).mp isSpexExtremal_pathGraph_three_top_fin_three
  rw [Fintype.card_fin] at h
  rw [← h.2, adjSpectralRadius_pathGraph_three]

/-- Positive minor-extremal witness: `pathGraph 3` is spectrally `K₃`-minor-extremal on `Fin 3`. -/
theorem isMinorSpexExtremal_pathGraph_three_top_fin_three :
    (pathGraph 3).IsMinorSpexExtremal (⊤ : SimpleGraph (Fin 3)) := by
  refine isSpexExtremal_pathGraph_three_top_fin_three.isMinorSpexExtremal fun hmin ↦ ?_
  have hpath_hasse : (pathGraph 3).IsMinor (hasse ℤ) :=
    IsMinor.of_injective_of_adj (f := fun i : Fin 3 ↦ (i.val : ℤ))
      (fun _ _ h ↦ Fin.ext (Int.ofNat.inj h))
      fun {u v} huv ↦ by rw [pathGraph_adj] at huv; rw [adj_hasse_int_iff]; omega
  exact not_isMinor_completeGraph_fin3_hasse_int (hmin.trans hpath_hasse)

/-- Negative witness: on `Fin 3`, the edgeless graph `⊥` is `K₃`-free yet fails to be spectrally
`K₃`-extremal (`0 < √2`). -/
theorem not_isSpexExtremal_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsSpexExtremal (⊤ : SimpleGraph (Fin 3)) := by
  intro hbot
  have hle := hbot.adjSpectralRadius_le free_top_fin_three_pathGraph_three
  rw [adjSpectralRadius_bot, adjSpectralRadius_pathGraph_three] at hle
  linarith [Real.sqrt_pos.mpr two_pos]

/-- Sharpness witness for `IsSpexExtremal.isMinorSpexExtremal`: on `Fin 2 ⊕ Fin 2`, `C₄` is
spectrally `K₃`-extremal (`ρ(C₄) = 2`), yet contains `K₃` as a minor and is not spectrally
`K₃`-minor-extremal. -/
theorem isSpexExtremal_completeBipartiteGraph_fin_two_two_and_not_isMinorSpexExtremal :
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsSpexExtremal (⊤ : SimpleGraph (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).IsMinor (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsMinorSpexExtremal (⊤ : SimpleGraph (Fin 3)) := by
  classical
  let C4 : SimpleGraph (Fin 2 ⊕ Fin 2) := completeBipartiteGraph (Fin 2) (Fin 2)
  -- Step 1: Show `C₄` is `K₃`-free with spectral radius `2`.
  have hC4_free : (⊤ : SimpleGraph (Fin 3)).Free C4 := by
    rintro ⟨f, _⟩
    have h01 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    have h02 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
    have h12 := f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
    rcases h0 : f 0 with _ | _ <;> rcases h1 : f 1 with _ | _ <;>
      rcases h2 : f 2 with _ | _ <;> simp [C4, h0, h1, h2] at h01 h02 h12
  have hC4_rad : C4.adjSpectralRadius = 2 := by
    have heig : C4.adjMatrix ℝ *ᵥ (1 : Fin 2 ⊕ Fin 2 → ℝ) = (2 : ℝ) • (1 : Fin 2 ⊕ Fin 2 → ℝ) := by
      ext x
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rcases x with a | b <;> simp [C4, adjMatrix_apply]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      C4.adjMatrix_nonneg (fun _ ↦ zero_lt_one) heig
  -- Step 2: Bound every `K₃`-free graph on `Fin 2 ⊕ Fin 2` by `ρ(G') ≤ 2 = ρ(C₄)`.
  have hC4_spex : C4.IsSpexExtremal (⊤ : SimpleGraph (Fin 3)) := by
    refine ⟨hC4_free, fun G' _ hG' ↦ ?_⟩
    rw [hC4_rad]
    have hdeg_sum : ∀ u : Fin 2 ⊕ Fin 2, ∑ v ∈ G'.neighborFinset u, G'.degree v ≤ 4 := fun u ↦ by
      have hle_deg : ∀ v ∈ G'.neighborFinset u, G'.degree v ≤ 4 - G'.degree u := fun v hv ↦ by
        have hdisj := disjoint_neighborFinset_of_free_top_fin_three
          hG' ((mem_neighborFinset ..).mp hv)
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hcard := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj⟩)
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_sum, Fintype.card_fin] at hcard
      calc ∑ v ∈ G'.neighborFinset u, G'.degree v ≤
            ∑ _v ∈ G'.neighborFinset u, (4 - G'.degree u) := Finset.sum_le_sum hle_deg
        _ = G'.degree u * (4 - G'.degree u) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
        _ ≤ 4 := by
          have hd : G'.degree u ≤ 4 := by
            simpa [Fintype.card_sum, Fintype.card_fin] using (G'.degree_lt_card_verts u).le
          zify [hd]
          nlinarith [sq_nonneg ((G'.degree u : ℤ) - 2)]
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h2 ▸ Real.le_sqrt_of_sq_le (by simpa using
      G'.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le_nat hdeg_sum)
  -- Step 3: Exhibit a `K₃`-minor model in `C₄` by contracting `{inl 0, inr 0}`.
  have hC4_min : (⊤ : SimpleGraph (Fin 3)).IsMinor C4 := by
    let B : Fin 3 → Set (Fin 2 ⊕ Fin 2) := fun i ↦ match i with
      | 0 => {Sum.inl 1} | 1 => {Sum.inr 1} | 2 => {Sum.inl 0, Sum.inr 0}
    refine ⟨B, fun i ↦ by fin_cases i <;> simp [B], fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> rw [connected_iff]
      · exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inl 1, rfl⟩⟩⟩
      · exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inr 1, rfl⟩⟩⟩
      · refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨Sum.inl 0, Or.inl rfl⟩⟩⟩
        have hadj : (C4.induce (B 2)).Adj ⟨Sum.inl 0, Or.inl rfl⟩ ⟨Sum.inr 0, Or.inr rfl⟩ := by
          simp [C4]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [.refl _, hadj.reachable, hadj.symm.reachable, .refl _]
    · fin_cases i <;> fin_cases j <;> simp_all [B, Set.disjoint_left]
    · exact fun {i j} hij ↦ match i, j with
        | 0, 1 => ⟨Sum.inl 1, rfl, Sum.inr 1, rfl, by simp [C4]⟩
        | 0, 2 => ⟨Sum.inl 1, rfl, Sum.inr 0, Or.inr rfl, by simp [C4]⟩
        | 1, 0 => ⟨Sum.inr 1, rfl, Sum.inl 1, rfl, by simp [C4]⟩
        | 1, 2 => ⟨Sum.inr 1, rfl, Sum.inl 0, Or.inl rfl, by simp [C4]⟩
        | 2, 0 => ⟨Sum.inr 0, Or.inr rfl, Sum.inl 1, rfl, by simp [C4]⟩
        | 2, 1 => ⟨Sum.inl 0, Or.inl rfl, Sum.inr 1, rfl, by simp [C4]⟩
        | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij
  have hsp : @IsSpexExtremal (Fin 2 ⊕ Fin 2) (Fin 3) _ C4 (Classical.decRel C4.Adj) ⊤ :=
    @Eq.ndrec (DecidableRel C4.Adj) _
      (fun d ↦ @IsSpexExtremal (Fin 2 ⊕ Fin 2) (Fin 3) _ C4 d ⊤) hC4_spex _
      (Subsingleton.elim _ _)
  refine ⟨hsp, hC4_min, fun hminor ↦ ?_⟩
  have hm : @IsMinorSpexExtremal (Fin 2 ⊕ Fin 2) (Fin 3) _ C4
      instDecidableRelCompleteBipartiteGraphAdj ⊤ :=
    @Eq.ndrec (DecidableRel C4.Adj) _
      (fun d ↦ @IsMinorSpexExtremal (Fin 2 ⊕ Fin 2) (Fin 3) _ C4 d ⊤) hminor _
      (Subsingleton.elim _ _)
  exact hm.not_isMinor hC4_min

end SimpleGraph

end Witnesses
