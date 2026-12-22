/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Canonical Perron Vectors, Independent Perron Mass, Cioabă's Theorem, and Vertex-Critical Bounds

This module develops canonical Perron vectors for finite simple graphs, connected spectral
degree bounds and shortest-path Perron decay, independent Perron mass and complement Rayleigh
quotients (including Cioabă's theorem and the minimum-eigenvalue gap characterization), and
minimum-degree and subgraph-extraction bounds for vertex-critical graphs:

1. **Symmetric matrix minimum-eigenvalue Rayleigh rigidity (`Matrix`)**:
   `Matrix.IsSymm.mulVec_eq_minEigenvalue_smul_of_rayleigh_eq` proves that equality in the
   minimum-eigenvalue Rayleigh lower bound forces an eigenvector.
2. **Canonical Perron vector & uniqueness (`SimpleGraph`)**: `SimpleGraph.perronVector` chooses
   the unique strictly positive unit Perron eigenvector of a connected finite simple graph
   (defaulting to `0` otherwise), with `_def`, `_congr`, positivity, unit norm, neighbor-sum
   eigenequation, uniqueness from positive or nonnegative unit eigenvectors, isomorphism
   equivariance, and regular-graph evaluation `1 / √|V|`.
3. **Connected spectral degree bounds & shortest-path Perron decay (`SimpleGraph`)**: positivity
   and `1 ≤ ρ(G)` on nontrivial connected graphs, strict inequality `ρ(G) < d` and
   `ρ(G) < G.maxDegree` for non-regular connected graphs, `1 / |V| ≤ x(v₀)^2` at a maximum entry,
   and shortest-path exponential decay `x(u) ≤ ρ(G)^dist(u, v) * x(v)`.
4. **Perron mass, independent Perron mass, complement Rayleigh quotient, and Cioabă's theorem**:
   `SimpleGraph.perronMass`, `SimpleGraph.indepPerronMass`, `SimpleGraph.perronComplEdgeSum`,
   `SimpleGraph.perronComplRayleigh`, the gap identities
   `1 / 2 - perronMass S = perronComplEdgeSum S / ρ(G) = R_S / (4 ρ(G) - 2 R_S)` for independent
   sets `S`, the minimum-eigenvalue lower bound and equality characterization on `G[Sᶜ]`, and
   Cioabă's theorem `indepPerronMass ≤ 1 / 2` with equality iff `G` is bipartite.
5. **Vertex-critical minimum degree & minimal induced subgraph extraction**:
   `SimpleGraph.IsVertexCritical.pred_le_degree` and
   `SimpleGraph.exists_isVertexCritical_induce_of_le_chromaticNumber`.
6. **Concrete `[Nontrivial]` and sharpness witnesses**: exact Perron vectors and masses on `K₂`,
   `K₃`, `P₃`, and the `K₁` sharpness witness for `[Nontrivial V]` in Cioabă's theorem.

## Main declarations

- `Matrix.IsSymm.mulVec_eq_minEigenvalue_smul_of_rayleigh_eq`
- `SimpleGraph.perronVector`, `SimpleGraph.perronVector_def`, `SimpleGraph.perronVector_congr`,
  `SimpleGraph.Connected.perronVector_pos`, `SimpleGraph.Connected.perronVector_dotProduct_self`,
  `SimpleGraph.Connected.sum_sq_perronVector_eq_one`, `SimpleGraph.Connected.perronVector_le_one`,
  `SimpleGraph.Connected.adjMatrix_mulVec_perronVector`,
  `SimpleGraph.Connected.perronVector_neighbor_sum`,
  `SimpleGraph.Connected.eq_perronVector_of_pos_unit_eigenvector`,
  `SimpleGraph.Connected.eq_perronVector_of_nonneg_unit_eigenvector`,
  `SimpleGraph.Connected.Iso.perronVector_comp`,
  `SimpleGraph.Connected.perronVector_eq_of_isRegularOfDegree`
- `SimpleGraph.Connected.adjSpectralRadius_pos_of_nontrivial`,
  `SimpleGraph.Connected.one_le_adjSpectralRadius_of_nontrivial`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_of_forall_degree_le_of_not_isRegular`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_maxDegree_of_not_isRegular`,
  `SimpleGraph.Connected.exists_max_perronVector`,
  `SimpleGraph.Connected.inv_card_le_max_perronVector_sq`,
  `SimpleGraph.Connected.perronVector_le_adjSpectralRadius_pow_mul`,
  `SimpleGraph.Connected.perronVector_dist_lower_bound`
- `SimpleGraph.perronMass`, `SimpleGraph.indepPerronMass`,
  `SimpleGraph.perronComplEdgeSum`, `SimpleGraph.perronComplRayleigh`,
  `SimpleGraph.Connected.compl_nonempty_of_isIndepSet_of_nontrivial`,
  `SimpleGraph.Connected.half_sub_perronMass_eq_div_perronComplEdgeSum`,
  `SimpleGraph.Connected.half_sub_perronMass_eq_rayleigh_gap`,
  `SimpleGraph.Connected.half_sub_perronMass_ge_minEigenvalue_gap`,
  `SimpleGraph.Connected.half_sub_perronMass_eq_minEigenvalue_gap_iff`,
  `SimpleGraph.Connected.perronMass_le_half`, `SimpleGraph.Connected.indepPerronMass_le_half`,
  `SimpleGraph.Connected.perronMass_eq_half_iff_isBipartiteWith`,
  `SimpleGraph.Connected.indepPerronMass_eq_half_iff_isBipartite`
- `SimpleGraph.IsVertexCritical.pred_le_degree`,
  `SimpleGraph.exists_isVertexCritical_induce_of_le_chromaticNumber`
- `SimpleGraph.perronVector_completeGraph_fin_two`,
  `SimpleGraph.indepPerronMass_completeGraph_fin_two`,
  `SimpleGraph.perronVector_completeGraph_fin_three`,
  `SimpleGraph.perronMass_completeGraph_fin_three_singleton`,
  `SimpleGraph.adjSpectralRadius_pathGraph_three_lt_maxDegree`,
  `SimpleGraph.perronMass_completeGraph_fin_one_univ`

## References

* Hongzhang Chen, Jianxi Li, Yongtao Li, Lele Liu, Bo Ning, *An exponentially small gap of the
  Perron vector on independent sets*, arXiv:2604.24077 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Symmetric Matrix Minimum-Eigenvalue Rayleigh Rigidity -/

namespace Matrix

section MinEigenvalueRigidity

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ}

/-- If a vector `v` achieves equality in the Rayleigh lower bound
`v ⬝ᵥ (A *ᵥ v) = λ_min(A) * (v ⬝ᵥ v)` for a real symmetric matrix `A`, then `v` is an eigenvector
of `A` with eigenvalue `λ_min(A)`. -/
theorem IsSymm.mulVec_eq_minEigenvalue_smul_of_rayleigh_eq (hA : A.IsSymm) {v : V → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = hA.minEigenvalue * (v ⬝ᵥ v)) :
    A *ᵥ v = hA.minEigenvalue • v := by
  let μ := hA.minEigenvalue
  let w : V → ℝ := A *ᵥ v - μ • v
  have hC : 0 ≤ w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w) :=
    sub_nonneg.mpr (hA.minEigenvalue_mul_dotProduct_le w)
  let C : ℝ := w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w)
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := fun t ↦ by
    let c : V → ℝ := v + t • w
    have hc : 0 ≤ c ⬝ᵥ (A *ᵥ c) - μ * (c ⬝ᵥ c) :=
      sub_nonneg.mpr (hA.minEigenvalue_mul_dotProduct_le c)
    have hsym : v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w :=
      hA.dotProduct_mulVec_comm.trans (dotProduct_comm w (A *ᵥ v))
    have hw_sq : w ⬝ᵥ w = (A *ᵥ v) ⬝ᵥ w - μ * (v ⬝ᵥ w) := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hexp : c ⬝ᵥ (A *ᵥ c) - μ * (c ⬝ᵥ c) = 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := by
      simp only [c, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        mulVec_add, mulVec_smul, smul_eq_mul]
      rw [hsym, dotProduct_comm w v, dotProduct_comm w (A *ᵥ v),
        show C = w ⬝ᵥ (A *ᵥ w) - μ * (w ⬝ᵥ w) from rfl, hw_sq]
      linear_combination hv
    linarith
  have hww_le : w ⬝ᵥ w ≤ 0 := by
    have ht := hquad (-(w ⬝ᵥ w) / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have hmul : 0 ≤ -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
      have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (C + 1))
      have hne : C + 1 ≠ 0 := hC1.ne'
      have hid : (2 * (-(w ⬝ᵥ w) / (C + 1)) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / (C + 1)) ^ 2 * C) * (C + 1) ^ 2 = -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
        field_simp
        ring
      linarith
    have hsq_nonpos : (w ⬝ᵥ w) ^ 2 ≤ 0 := by nlinarith
    have hsq0 : (w ⬝ᵥ w) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    exact (sq_eq_zero_iff.mp hsq0).le
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w)).mpr hne
    linarith
  exact sub_eq_zero.mp hw0

end MinEigenvalueRigidity

end Matrix

/-! ### 2. Canonical Perron Vector and Uniqueness -/

namespace SimpleGraph

section PerronVector

variable {V : Type*} [Fintype V]

/-- The canonical Euclidean unit Perron eigenvector of a finite simple graph `G` when `G` is
connected, and `0` otherwise. -/
noncomputable def perronVector (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ := by
  classical
  exact if hG : G.Connected then
    Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
  else 0

/-- Definitional unfolding of `SimpleGraph.perronVector`. -/
theorem perronVector_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.perronVector = by
      classical
      exact if hG : G.Connected then
        Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
      else 0 :=
  rfl

/-- `SimpleGraph.perronVector` is independent of the choice of `DecidableRel` instance. -/
theorem perronVector_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @perronVector V _ G d₁ = @perronVector V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma Connected.perronVector_eq_choose {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.perronVector = Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius := by
  classical
  rw [perronVector_def]
  simp only [hG, ↓reduceDIte]

/-- Every entry of `G.perronVector` is strictly positive when `G` is connected. -/
theorem Connected.perronVector_pos {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (v : V) :
    0 < G.perronVector v := by
  rw [hG.perronVector_eq_choose]
  exact (Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius).1 v

/-- Every entry of `G.perronVector` is nonnegative. -/
theorem perronVector_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 ≤ G.perronVector v := by
  by_cases hG : G.Connected
  · exact (hG.perronVector_pos v).le
  · classical
    rw [perronVector_def]
    simp only [hG, ↓reduceDIte, Pi.zero_apply, le_refl]

/-- When `G` is connected, `G.perronVector` has Euclidean unit norm: `p ⬝ᵥ p = 1`. -/
theorem Connected.perronVector_dotProduct_self {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.perronVector ⬝ᵥ G.perronVector = 1 := by
  rw [hG.perronVector_eq_choose]
  exact (Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius).2.1

/-- When `G` is connected, the squares of the entries of `G.perronVector` sum to `1`. -/
theorem Connected.sum_sq_perronVector_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ∑ v : V, G.perronVector v ^ 2 = 1 := by
  simpa only [dotProduct, sq] using hG.perronVector_dotProduct_self

/-- Every entry of `G.perronVector` is at most `1` when `G` is connected. -/
theorem Connected.perronVector_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    G.perronVector v ≤ 1 := by
  have hsq : G.perronVector v ^ 2 ≤ 1 := by
    calc G.perronVector v ^ 2
        ≤ ∑ w : V, G.perronVector w ^ 2 :=
          Finset.single_le_sum (fun w _ ↦ sq_nonneg (G.perronVector w)) (Finset.mem_univ v)
      _ = 1 := hG.sum_sq_perronVector_eq_one
  nlinarith [hG.perronVector_pos v]

/-- When `G` is connected, `G.perronVector` is an eigenvector of `G.adjMatrix ℝ` for
`G.adjSpectralRadius`. -/
theorem Connected.adjMatrix_mulVec_perronVector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjMatrix ℝ *ᵥ G.perronVector = G.adjSpectralRadius • G.perronVector := by
  rw [hG.perronVector_eq_choose]
  exact (Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius).2.2

/-- Neighbor-sum eigenequation for `G.perronVector`:
`∑ w ∈ G.neighborFinset v, G.perronVector w = G.adjSpectralRadius * G.perronVector v`. -/
theorem Connected.perronVector_neighbor_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.perronVector w = G.adjSpectralRadius * G.perronVector v := by
  rw [← adjMatrix_mulVec_apply, hG.adjMatrix_mulVec_perronVector, Pi.smul_apply, smul_eq_mul]

/-- Uniqueness of the positive unit Perron eigenvector of a connected finite simple graph `G`:
any strictly positive unit eigenvector `x` of `G.adjMatrix ℝ` equals `G.perronVector`. -/
theorem Connected.eq_perronVector_of_pos_unit_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_unit : x ⬝ᵥ x = 1) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) :
    x = G.perronVector := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := this
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨v₀, (hx_pos v₀).ne'⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hx0 : x v₀ ^ 2 = 1 := by
      have hsum : x ⬝ᵥ x = x v₀ ^ 2 := by
        simp [dotProduct, Fintype.sum_subsingleton _ v₀, sq]
      linarith [hx_unit]
    have hp0 : G.perronVector v₀ ^ 2 = 1 := by
      have hsum : G.perronVector ⬝ᵥ G.perronVector = G.perronVector v₀ ^ 2 := by
        simp [dotProduct, Fintype.sum_subsingleton _ v₀, sq]
      linarith [hG.perronVector_dotProduct_self]
    have hxeq : x v₀ = G.perronVector v₀ := by
      have hx1 : x v₀ = 1 := by nlinarith [hx_pos v₀]
      have hp1 : G.perronVector v₀ = 1 := by nlinarith [hG.perronVector_pos v₀]
      exact hx1.trans hp1.symm
    ext v
    exact congrArg x (Subsingleton.elim v v₀) |>.trans
      (hxeq.trans (congrArg G.perronVector (Subsingleton.elim v₀ v)))
  · obtain ⟨c, hc_pos, hxc⟩ :=
      hG.isIrreducible_adjMatrix.exists_pos_eq_smul_of_mulVec_eq_smul hG.perronVector_pos
        hG.adjMatrix_mulVec_perronVector (fun v ↦ (hx_pos v).le) hx_ne heig
    have hc_sq : c ^ 2 = 1 := by
      have hdot : x ⬝ᵥ x = c ^ 2 * (G.perronVector ⬝ᵥ G.perronVector) := by
        rw [hxc, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hx_unit, hG.perronVector_dotProduct_self, mul_one] at hdot
      exact hdot.symm
    have hc1 : c = 1 := by nlinarith
    rw [hxc, hc1, one_smul]

/-- Uniqueness of the nonnegative unit Perron eigenvector of a connected finite simple graph `G`:
any nonnegative unit eigenvector `x` of `G.adjMatrix ℝ` equals `G.perronVector`. -/
theorem Connected.eq_perronVector_of_nonneg_unit_eigenvector {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_unit : x ⬝ᵥ x = 1) {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = r • x) :
    x = G.perronVector := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_unit
  exact hG.eq_perronVector_of_pos_unit_eigenvector
    (hG.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne heig) hx_unit heig

/-- Graph isomorphisms preserve the canonical Perron vector on connected finite simple graphs:
`H.perronVector (e v) = G.perronVector v`. -/
theorem Connected.Iso.perronVector_comp {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (e : G ≃g H) (v : V) :
    H.perronVector (e v) = G.perronVector v := by
  have : Nonempty W := hG.nonempty.map e
  have hH : H.Connected := Connected.mk fun x y ↦ by
    obtain ⟨w⟩ := hG (e.symm x) (e.symm y)
    exact ⟨by simpa using w.map e.toHom⟩
  let x : V → ℝ := fun u ↦ H.perronVector (e u)
  have hx_pos : ∀ u, 0 < x u := fun u ↦ hH.perronVector_pos (e u)
  have hx_unit : x ⬝ᵥ x = 1 := by
    calc x ⬝ᵥ x
        = ∑ u : V, H.perronVector (e u) * H.perronVector (e u) := rfl
      _ = ∑ w : W, H.perronVector w * H.perronVector w :=
          Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
      _ = 1 := hH.perronVector_dotProduct_self
  have heig : G.adjMatrix ℝ *ᵥ x = H.adjSpectralRadius • x := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hmap : (G.neighborFinset u).map e.toEquiv.toEmbedding = H.neighborFinset (e u) := by
      ext w
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, mem_neighborFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact e.map_rel_iff.mpr ha
      · intro hw
        refine ⟨e.symm w, e.map_rel_iff.mp ?_, e.apply_symm_apply w⟩
        simpa [e.apply_symm_apply] using hw
    calc ∑ a ∈ G.neighborFinset u, x a
        = ∑ w ∈ (G.neighborFinset u).map e.toEquiv.toEmbedding, H.perronVector w := by
          rw [Finset.sum_map]
          rfl
      _ = ∑ w ∈ H.neighborFinset (e u), H.perronVector w := by rw [hmap]
      _ = H.adjSpectralRadius * H.perronVector (e u) := hH.perronVector_neighbor_sum (e u)
  exact congrFun (hG.eq_perronVector_of_pos_unit_eigenvector hx_pos hx_unit heig) v

/-- For a connected `d`-regular finite simple graph `G`, every entry of `G.perronVector` equals
`1 / √|V|`. -/
theorem Connected.perronVector_eq_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    G.perronVector v = 1 / Real.sqrt (Fintype.card V) := by
  have : Nonempty V := hG.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hcard_pos
  let c : ℝ := 1 / Real.sqrt (Fintype.card V)
  let x : V → ℝ := Function.const V c
  have hx_pos : ∀ u, 0 < x u := fun _ ↦ one_div_pos.mpr hsqrt_pos
  have hx_unit : x ⬝ᵥ x = 1 := by
    simp only [dotProduct, x, Function.const_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, c]
    have hsq : Real.sqrt (Fintype.card V) ^ 2 = Fintype.card V :=
      Real.sq_sqrt hcard_pos.le
    field_simp [hsqrt_pos.ne']
    exact hsq.symm
  have heig : G.adjMatrix ℝ *ᵥ x = (d : ℝ) • x := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [x, Function.const_apply, Finset.sum_const, card_neighborFinset_eq_degree,
      hd u, nsmul_eq_mul]
  exact (congrFun (hG.eq_perronVector_of_pos_unit_eigenvector hx_pos hx_unit heig) v).symm

end PerronVector

/-! ### 3. Connected Spectral Degree Bounds and Shortest-Path Perron Decay -/

section DegreeAndDecay

variable {V : Type*} [Fintype V]

/-- Every connected finite simple graph on a nontrivial vertex type has `1 ≤ G.adjSpectralRadius`.
-/
theorem Connected.one_le_adjSpectralRadius_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ G.adjSpectralRadius := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    have h1 : G.perronVector w ≤ G.adjSpectralRadius * G.perronVector u := by
      rw [← hG.perronVector_neighbor_sum u]
      exact Finset.single_le_sum (fun z _ ↦ (hG.perronVector_pos z).le)
        ((G.mem_neighborFinset u w).mpr huw)
    have h2 : G.perronVector u ≤ G.adjSpectralRadius * G.perronVector w := by
      rw [← hG.perronVector_neighbor_sum w]
      exact Finset.single_le_sum (fun z _ ↦ (hG.perronVector_pos z).le)
        ((G.mem_neighborFinset w u).mpr huw.symm)
    have hsum : G.perronVector u + G.perronVector w ≤
        G.adjSpectralRadius * (G.perronVector u + G.perronVector w) := by
      linarith
    have hpos : 0 < G.perronVector u + G.perronVector w :=
      add_pos (hG.perronVector_pos u) (hG.perronVector_pos w)
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hsum) hpos

/-- Every connected finite simple graph on a nontrivial vertex type has `0 < G.adjSpectralRadius`.
-/
theorem Connected.adjSpectralRadius_pos_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.adjSpectralRadius :=
  zero_lt_one.trans_le hG.one_le_adjSpectralRadius_of_nontrivial

/-- Existence of a vertex maximizing `G.perronVector` on a connected finite simple graph. -/
theorem Connected.exists_max_perronVector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ∃ v₀ : V, ∀ v : V, G.perronVector v ≤ G.perronVector v₀ := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀, -, hv₀⟩ :=
    Finset.exists_max_image Finset.univ G.perronVector Finset.univ_nonempty
  exact ⟨v₀, fun v ↦ hv₀ v (Finset.mem_univ v)⟩

/-- At any vertex `v₀` maximizing `G.perronVector`, `1 / |V| ≤ G.perronVector v₀ ^ 2`. -/
theorem Connected.inv_card_le_max_perronVector_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {v₀ : V} (hv₀ : ∀ v : V, G.perronVector v ≤ G.perronVector v₀) :
    1 / (Fintype.card V : ℝ) ≤ G.perronVector v₀ ^ 2 := by
  have : Nonempty V := hG.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (1 : ℝ) ≤ (Fintype.card V : ℝ) * G.perronVector v₀ ^ 2 := by
    calc (1 : ℝ)
        = ∑ v : V, G.perronVector v ^ 2 := hG.sum_sq_perronVector_eq_one.symm
      _ ≤ ∑ _v : V, G.perronVector v₀ ^ 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact pow_le_pow_left₀ (hG.perronVector_pos v).le (hv₀ v) 2
      _ = (Fintype.card V : ℝ) * G.perronVector v₀ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact (div_le_iff₀' hcard_pos).mpr hsum

/-- If `G` is connected, every vertex has degree at most `d`, and `G` is not `d`-regular, then
`G.adjSpectralRadius < d`. -/
theorem Connected.adjSpectralRadius_lt_of_forall_degree_le_of_not_isRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (hnot : ¬ G.IsRegularOfDegree d) :
    G.adjSpectralRadius < d := by
  obtain ⟨v₀, hv₀⟩ := hG.exists_max_perronVector
  have hv₀_pos : 0 < G.perronVector v₀ := hG.perronVector_pos v₀
  have hle_deg : G.adjSpectralRadius ≤ G.degree v₀ := by
    have hmul : G.adjSpectralRadius * G.perronVector v₀ ≤ (G.degree v₀ : ℝ) * G.perronVector v₀ :=
      calc G.adjSpectralRadius * G.perronVector v₀
          = ∑ w ∈ G.neighborFinset v₀, G.perronVector w :=
            (hG.perronVector_neighbor_sum v₀).symm
        _ ≤ ∑ _w ∈ G.neighborFinset v₀, G.perronVector v₀ :=
            Finset.sum_le_sum fun w _ ↦ hv₀ w
        _ = (G.degree v₀ : ℝ) * G.perronVector v₀ := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact le_of_mul_le_mul_right hmul hv₀_pos
  have hle_d : G.adjSpectralRadius ≤ d := hle_deg.trans (Nat.cast_le.mpr (hdeg v₀))
  refine hle_d.lt_of_ne fun heq ↦ hnot fun u ↦ ?_
  have hmax_all : ∀ {a b : V}, G.Walk a b → G.perronVector a = G.perronVector v₀ →
      G.perronVector b = G.perronVector v₀ := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a x b hax q ih =>
      intro ha
      have hdeg_a_le : G.degree a ≤ d := hdeg a
      have hdiff_zero :
          ∑ w ∈ G.neighborFinset a, (G.perronVector v₀ - G.perronVector w) = 0 := by
        have hsum_w : ∑ w ∈ G.neighborFinset a, G.perronVector w = (d : ℝ) * G.perronVector v₀ := by
          rw [hG.perronVector_neighbor_sum a, ha, heq]
        have hsum_v₀ : ∑ _w ∈ G.neighborFinset a, G.perronVector v₀ =
            (G.degree a : ℝ) * G.perronVector v₀ := by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        have hsub_le : (d : ℝ) * G.perronVector v₀ ≤ (G.degree a : ℝ) * G.perronVector v₀ := by
          have hnn : 0 ≤ ∑ w ∈ G.neighborFinset a, (G.perronVector v₀ - G.perronVector w) :=
            Finset.sum_nonneg fun w _ ↦ sub_nonneg.mpr (hv₀ w)
          rw [Finset.sum_sub_distrib, hsum_v₀, hsum_w] at hnn
          linarith
        have hd_le_a : (d : ℝ) ≤ (G.degree a : ℝ) := le_of_mul_le_mul_right hsub_le hv₀_pos
        have hdeg_eq : (G.degree a : ℝ) = d :=
          le_antisymm (Nat.cast_le.mpr hdeg_a_le) hd_le_a
        rw [Finset.sum_sub_distrib, hsum_v₀, hsum_w, hdeg_eq, sub_self]
      have hx_eq : G.perronVector v₀ - G.perronVector x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.mpr (hv₀ w)).mp hdiff_zero
          x ((G.mem_neighborFinset a x).mpr hax)
      exact ih (sub_eq_zero.mp hx_eq).symm
  obtain ⟨p⟩ := hG v₀ u
  have hu_eq : G.perronVector u = G.perronVector v₀ := hmax_all p rfl
  have hrow_u : (G.degree u : ℝ) * G.perronVector v₀ = (d : ℝ) * G.perronVector v₀ := by
    have hdiff_zero :
        ∑ w ∈ G.neighborFinset u, (G.perronVector v₀ - G.perronVector w) = 0 := by
      have hu_all : ∀ w ∈ G.neighborFinset u, G.perronVector w = G.perronVector v₀ := fun w hw ↦
        hmax_all (p.append ((G.mem_neighborFinset u w).mp hw).toWalk) rfl
      exact Finset.sum_eq_zero fun w hw ↦ sub_eq_zero.mpr (hu_all w hw).symm
    have hsum_w : ∑ w ∈ G.neighborFinset u, G.perronVector w = (d : ℝ) * G.perronVector v₀ := by
      rw [hG.perronVector_neighbor_sum u, hu_eq, heq]
    have hsum_v₀ : ∑ _w ∈ G.neighborFinset u, G.perronVector v₀ =
        (G.degree u : ℝ) * G.perronVector v₀ := by
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hsum_v₀, hsum_w] at hdiff_zero
    linarith
  exact_mod_cast mul_right_cancel₀ hv₀_pos.ne' hrow_u

/-- A connected finite simple graph that is not regular satisfies
`G.adjSpectralRadius < G.maxDegree`. -/
theorem Connected.adjSpectralRadius_lt_maxDegree_of_not_isRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnot : ¬ G.IsRegular) :
    G.adjSpectralRadius < G.maxDegree :=
  hG.adjSpectralRadius_lt_of_forall_degree_le_of_not_isRegular G.degree_le_maxDegree
    fun hreg ↦ hnot hreg.isRegular

private lemma Connected.perronVector_le_adjSpectralRadius_pow_mul_walk {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∀ {u v : V} (p : G.Walk u v),
      G.perronVector u ≤ G.adjSpectralRadius ^ p.length * G.perronVector v
  | _, _, .nil => by simp
  | u, v, .cons (v := w) huw q => by
    have ih := hG.perronVector_le_adjSpectralRadius_pow_mul_walk q
    have hstep : G.perronVector u ≤ G.adjSpectralRadius * G.perronVector w := by
      rw [← hG.perronVector_neighbor_sum w]
      exact Finset.single_le_sum (fun z _ ↦ (hG.perronVector_pos z).le)
        ((G.mem_neighborFinset w u).mpr huw.symm)
    calc G.perronVector u
        ≤ G.adjSpectralRadius * G.perronVector w := hstep
      _ ≤ G.adjSpectralRadius * (G.adjSpectralRadius ^ q.length * G.perronVector v) :=
          mul_le_mul_of_nonneg_left ih G.adjSpectralRadius_nonneg
      _ = G.adjSpectralRadius ^ (q.length + 1) * G.perronVector v := by
          rw [pow_succ', mul_assoc]

/-- Shortest-path Perron decay inequality: for any connected finite simple graph `G` and vertices
`u, v : V`, `G.perronVector u ≤ G.adjSpectralRadius ^ G.dist u v * G.perronVector v`. -/
theorem Connected.perronVector_le_adjSpectralRadius_pow_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u v : V) :
    G.perronVector u ≤ G.adjSpectralRadius ^ G.dist u v * G.perronVector v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  simpa [hp] using hG.perronVector_le_adjSpectralRadius_pow_mul_walk p

/-- Distance lower bound on the Perron vector for nontrivial connected finite simple graphs:
`G.perronVector u / G.adjSpectralRadius ^ G.dist u v ≤ G.perronVector v`. -/
theorem Connected.perronVector_dist_lower_bound [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u v : V) :
    G.perronVector u / G.adjSpectralRadius ^ G.dist u v ≤ G.perronVector v := by
  have hpow_pos : 0 < G.adjSpectralRadius ^ G.dist u v :=
    pow_pos hG.adjSpectralRadius_pos_of_nontrivial _
  exact (div_le_iff₀ hpow_pos).mpr
    (by simpa [mul_comm] using hG.perronVector_le_adjSpectralRadius_pow_mul u v)

end DegreeAndDecay

/-! ### 4. Perron Mass, Independent Perron Mass, and Cioabă's Theorem -/

section PerronMassAndCioaba

variable {V : Type*} [Fintype V]

/-- The **Perron mass** `∑ v ∈ S, G.perronVector v ^ 2` of a vertex subset `S : Set V`. -/
noncomputable def perronMass (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : ℝ := by
  classical
  exact ∑ v : V, if v ∈ S then G.perronVector v ^ 2 else 0

/-- Definitional unfolding of `SimpleGraph.perronMass`. -/
theorem perronMass_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.perronMass S = by
      classical
      exact ∑ v : V, if v ∈ S then G.perronVector v ^ 2 else 0 :=
  rfl

/-- `SimpleGraph.perronMass` is independent of the choice of `DecidableRel` instance. -/
theorem perronMass_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) (S : Set V) :
    @perronMass V _ G d₁ S = @perronMass V _ G d₂ S := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- On a `Finset V`, `G.perronMass (S : Set V)` equals `∑ v ∈ S, G.perronVector v ^ 2`. -/
theorem perronMass_finset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.perronMass (S : Set V) = ∑ v ∈ S, G.perronVector v ^ 2 := by
  classical
  rw [perronMass_def]
  calc (∑ v : V, _)
      = ∑ v : V, if v ∈ S then G.perronVector v ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : v ∈ S <;> simp [hv]
    _ = ∑ v ∈ S, G.perronVector v ^ 2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The Perron mass of the empty set is `0`. -/
@[simp]
theorem perronMass_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.perronMass ∅ = 0 := by
  classical
  rw [perronMass_def]
  simp

/-- When `G` is connected, the Perron mass of `Set.univ` is `1`. -/
theorem Connected.perronMass_univ {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.perronMass Set.univ = 1 := by
  classical
  rw [perronMass_def]
  simpa using hG.sum_sq_perronVector_eq_one

/-- Perron mass is always nonnegative. -/
theorem perronMass_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    0 ≤ G.perronMass S := by
  classical
  rw [perronMass_def]
  exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity

/-- When `G` is connected, `G.perronMass S ≤ 1` for every subset `S : Set V`. -/
theorem Connected.perronMass_le_one {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (S : Set V) :
    G.perronMass S ≤ 1 := by
  classical
  rw [perronMass_def, ← hG.sum_sq_perronVector_eq_one]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Complement partition identity for Perron mass on connected finite simple graphs:
`G.perronMass S + G.perronMass Sᶜ = 1`. -/
theorem Connected.perronMass_add_perronMass_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (S : Set V) :
    G.perronMass S + G.perronMass Sᶜ = 1 := by
  classical
  rw [perronMass_def, perronMass_def, ← Finset.sum_add_distrib, ← hG.sum_sq_perronVector_eq_one]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S <;> simp [hv]

/-- Complement formula for Perron mass on connected finite simple graphs:
`G.perronMass Sᶜ = 1 - G.perronMass S`. -/
theorem Connected.perronMass_compl {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (S : Set V) :
    G.perronMass Sᶜ = 1 - G.perronMass S := by
  linarith [hG.perronMass_add_perronMass_compl S]

/-- Graph isomorphisms preserve Perron mass on connected finite simple graphs. -/
theorem Connected.Iso.perronMass_image {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected)
    (e : G ≃g H) (S : Set V) :
    H.perronMass (e '' S) = G.perronMass S := by
  classical
  rw [perronMass_def, perronMass_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_).symm
  simp only [RelIso.coe_fn_toEquiv]
  by_cases hv : v ∈ S
  · simp [hv, e.injective.mem_set_image, Connected.Iso.perronVector_comp hG e v]
  · simp [hv, e.injective.mem_set_image]

/-- The **independent Perron mass** of `G`, defined as the supremum of `G.perronMass S` over all
independent sets `S : Set V`. -/
noncomputable def indepPerronMass (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {m : ℝ | ∃ S : Set V, G.IsIndepSet S ∧ m = G.perronMass S}

/-- Definitional unfolding of `SimpleGraph.indepPerronMass`. -/
theorem indepPerronMass_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepPerronMass = sSup {m : ℝ | ∃ S : Set V, G.IsIndepSet S ∧ m = G.perronMass S} :=
  rfl

/-- `SimpleGraph.indepPerronMass` is independent of the choice of `DecidableRel` instance. -/
theorem indepPerronMass_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @indepPerronMass V _ G d₁ = @indepPerronMass V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma exists_max_indep_finset_perronMass (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S₀ : Finset V, G.IsIndepSet (S₀ : Set V) ∧
      ∀ S : Set V, G.IsIndepSet S → G.perronMass S ≤ G.perronMass (S₀ : Set V) := by
  classical
  let I : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
  have hI_empty : (∅ : Finset V) ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, Finset.coe_empty, true_and]
    intro _ h
    exact False.elim h
  obtain ⟨S₀, hS₀I, hS₀max⟩ :=
    Finset.exists_max_image I (fun S ↦ G.perronMass (S : Set V)) ⟨∅, hI_empty⟩
  refine ⟨S₀, (Finset.mem_filter.mp hS₀I).2, fun S hS ↦ ?_⟩
  have hSfin : S.toFinset ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
    exact hS
  have hmax := hS₀max S.toFinset hSfin
  simpa only [Set.coe_toFinset] using hmax

/-- Every independent set `S` satisfies `G.perronMass S ≤ G.indepPerronMass`. -/
theorem IsIndepSet.perronMass_le_indepPerronMass {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hS : G.IsIndepSet S) :
    G.perronMass S ≤ G.indepPerronMass := by
  obtain ⟨S₀, _, hS₀max⟩ := exists_max_indep_finset_perronMass G
  refine le_csSup ⟨G.perronMass (S₀ : Set V), ?_⟩ ⟨S, hS, rfl⟩
  rintro _ ⟨T, hT, rfl⟩
  exact hS₀max T hT

/-- Attainment of `G.indepPerronMass` by a concrete independent set `S : Set V`. -/
theorem exists_isIndepSet_perronMass_eq_indepPerronMass (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Set V, G.IsIndepSet S ∧ G.perronMass S = G.indepPerronMass := by
  obtain ⟨S₀, hS₀, hS₀max⟩ := exists_max_indep_finset_perronMass G
  refine ⟨(S₀ : Set V), hS₀, le_antisymm hS₀.perronMass_le_indepPerronMass ?_⟩
  refine csSup_le ⟨0, ∅, (fun _ h ↦ False.elim h), G.perronMass_empty.symm⟩ ?_
  rintro _ ⟨T, hT, rfl⟩
  exact hS₀max T hT

/-- `G.indepPerronMass` is nonnegative. -/
theorem indepPerronMass_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.indepPerronMass := by
  have h0 : G.IsIndepSet (∅ : Set V) := fun _ h ↦ False.elim h
  exact G.perronMass_empty.symm.trans_le h0.perronMass_le_indepPerronMass

/-- When `G` is connected, `G.indepPerronMass ≤ 1`. -/
theorem Connected.indepPerronMass_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.indepPerronMass ≤ 1 := by
  obtain ⟨S, _, hS⟩ := G.exists_isIndepSet_perronMass_eq_indepPerronMass
  exact hS ▸ hG.perronMass_le_one S

/-- Graph isomorphisms preserve `SimpleGraph.indepPerronMass` on connected finite simple graphs. -/
theorem Connected.Iso.indepPerronMass_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected)
    (e : G ≃g H) :
    G.indepPerronMass = H.indepPerronMass := by
  have : Nonempty W := hG.nonempty.map e
  have hH : H.Connected := Connected.mk fun x y ↦ by
    obtain ⟨w⟩ := hG (e.symm x) (e.symm y)
    exact ⟨by simpa using w.map e.toHom⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hSeq⟩ := G.exists_isIndepSet_perronMass_eq_indepPerronMass
    have heS : H.IsIndepSet (e '' S) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
      exact hS hu hv (fun h ↦ huv (congrArg e h)) (e.map_rel_iff.mp hadj)
    rw [← hSeq, ← Connected.Iso.perronMass_image hG e S]
    exact heS.perronMass_le_indepPerronMass
  · obtain ⟨T, hT, hTeq⟩ := H.exists_isIndepSet_perronMass_eq_indepPerronMass
    have heT : G.IsIndepSet (e.symm '' T) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
      exact hT hu hv (fun h ↦ huv (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
    rw [← hTeq, ← Connected.Iso.perronMass_image hH e.symm T]
    exact heT.perronMass_le_indepPerronMass

/-- The sum of `G.perronVector u.1 * G.perronVector v.1` over all edges `s(u, v)` of the
complement induced subgraph `G.induce Sᶜ`. -/
noncomputable def perronComplEdgeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : ℝ := by
  classical
  exact ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
    Sym2.lift ⟨fun u v ↦ G.perronVector u.val * G.perronVector v.val, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.perronComplEdgeSum`. -/
theorem perronComplEdgeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.perronComplEdgeSum S = by
      classical
      exact ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
        Sym2.lift ⟨fun u v ↦ G.perronVector u.val * G.perronVector v.val,
          fun _ _ ↦ mul_comm _ _⟩ e :=
  rfl

/-- `SimpleGraph.perronComplEdgeSum` agrees with the edge sum over `(G.induce Sᶜ).edgeFinset` for
any `Fintype` instance on `(G.induce Sᶜ).edgeSet`. -/
theorem perronComplEdgeSum_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype (G.induce (Sᶜ : Set V)).edgeSet] :
    G.perronComplEdgeSum S =
      ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
        Sym2.lift ⟨fun u v ↦ G.perronVector u.val * G.perronVector v.val,
          fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  rw [perronComplEdgeSum_def]
  congr!

/-- `SimpleGraph.perronComplEdgeSum` is nonnegative. -/
theorem perronComplEdgeSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    0 ≤ G.perronComplEdgeSum S := by
  classical
  rw [perronComplEdgeSum_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact mul_nonneg (G.perronVector_nonneg u.val) (G.perronVector_nonneg v.val)

/-- For a connected finite simple graph `G`, `G.perronComplEdgeSum S = 0` if and only if the
complement `Sᶜ` is an independent set. -/
theorem perronComplEdgeSum_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (S : Set V) :
    G.perronComplEdgeSum S = 0 ↔ G.IsIndepSet (Sᶜ : Set V) := by
  classical
  rw [perronComplEdgeSum_def]
  have hnn : ∀ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
      0 ≤ Sym2.lift ⟨fun u v ↦ G.perronVector u.val * G.perronVector v.val,
        fun _ _ ↦ mul_comm _ _⟩ e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact mul_nonneg (hG.perronVector_pos u.val).le (hG.perronVector_pos v.val).le
  constructor
  · intro hsum u hu v hv huv hadj
    have hmem : s((⟨u, hu⟩ : (Sᶜ : Set V)), (⟨v, hv⟩ : (Sᶜ : Set V))) ∈
        (G.induce (Sᶜ : Set V)).edgeFinset :=
      (G.induce (Sᶜ : Set V)).mem_edgeFinset.mpr hadj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum _ hmem
    simp only [Sym2.lift_mk] at h0
    linarith [mul_pos (hG.perronVector_pos u) (hG.perronVector_pos v)]
  · intro hcompl
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.val v.val := (G.induce (Sᶜ : Set V)).mem_edgeFinset.mp he
      exact absurd hadj (hcompl u.property v.property (G.ne_of_adj hadj))

/-- The Rayleigh quotient of the restriction of `G.perronVector` to the complement `Sᶜ` with
respect to `(G.induce Sᶜ).adjMatrix ℝ`. -/
noncomputable def perronComplRayleigh (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : ℝ := by
  classical
  let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
  exact (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z)) / (z ⬝ᵥ z)

/-- Definitional unfolding of `SimpleGraph.perronComplRayleigh`. -/
theorem perronComplRayleigh_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.perronComplRayleigh S = by
      classical
      let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
      exact (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z)) / (z ⬝ᵥ z) :=
  rfl

/-- Evaluation of `SimpleGraph.perronComplRayleigh` for arbitrary `Fintype (Sᶜ : Set V)` and
`DecidableRel (G.induce Sᶜ).Adj` instances. -/
theorem perronComplRayleigh_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    G.perronComplRayleigh S =
      let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
      (z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z)) / (z ⬝ᵥ z) := by
  classical
  rw [perronComplRayleigh_def]
  dsimp only
  congr!

private lemma dotProduct_induce_compl_eq_two_mul_perronComplEdgeSum (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype (Sᶜ : Set V)]
    [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
    z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) = 2 * G.perronComplEdgeSum S := by
  classical
  intro z
  let H := G.induce (Sᶜ : Set V)
  have hdart : z ⬝ᵥ (H.adjMatrix ℝ *ᵥ z) = ∑ d : H.Dart, z d.fst * z d.snd := by
    calc z ⬝ᵥ (H.adjMatrix ℝ *ᵥ z)
        = ∑ u : (Sᶜ : Set V), ∑ v ∈ H.neighborFinset u, z u * z v := by
          simp only [dotProduct, adjMatrix_mulVec_apply, Finset.mul_sum]
      _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : (Sᶜ : Set V) × (Sᶜ : Set V) ↦
            H.Adj p.1 p.2), z p.1 * z p.2 := by
          rw [Finset.sum_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ d : H.Dart, z d.fst * z d.snd := by
          refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
            (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
            (fun d _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun _ _ ↦ rfl)).symm
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := H.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem),
    G.perronComplEdgeSum_eq_sum_edgeFinset S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    let d : H.Dart := ⟨(a, b), mem_edgeFinset.mp he⟩
    have hfib : Finset.univ.filter (fun d' : H.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact H.dart_edge_eq_iff d' d
    rw [hfib, Finset.sum_pair d.symm_ne.symm]
    have hsym : d.symm.fst = b ∧ d.symm.snd = a := ⟨rfl, rfl⟩
    simp only [d, hsym, Sym2.lift_mk, z]
    change G.perronVector a.val * G.perronVector b.val +
        G.perronVector b.val * G.perronVector a.val =
      2 * (G.perronVector a.val * G.perronVector b.val)
    ring

private lemma sum_filter_compl_eq_sum_subtype (S : Set V) [DecidablePred (· ∈ (Sᶜ : Set V))]
    [Fintype (Sᶜ : Set V)] (f : V → ℝ) :
    ∑ v ∈ Finset.univ.filter (· ∈ (Sᶜ : Set V)), f v = ∑ v : (Sᶜ : Set V), f v.val := by
  refine (Finset.sum_bij (fun (v : (Sᶜ : Set V)) _ ↦ v.val)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma dotProduct_induce_compl_self_eq_perronMass_compl (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype (Sᶜ : Set V)] :
    let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
    z ⬝ᵥ z = G.perronMass Sᶜ := by
  classical
  intro z
  rw [perronMass_def]
  let sC : Finset V := Finset.univ.filter (· ∈ (Sᶜ : Set V))
  calc z ⬝ᵥ z
      = ∑ v : (Sᶜ : Set V), G.perronVector v.val ^ 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp [z, sq]
    _ = ∑ v ∈ sC, G.perronVector v ^ 2 := by
        simpa only [sC] using (sum_filter_compl_eq_sum_subtype S fun v ↦ G.perronVector v ^ 2).symm
    _ = ∑ v : V, if v ∈ sC then G.perronVector v ^ 2 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ v : V, _ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S <;> simp [sC, hv]

private lemma Connected.dotProduct_induce_compl_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} (hne : (Sᶜ : Set V).Nonempty) [Fintype (Sᶜ : Set V)] :
    0 < (fun v : (Sᶜ : Set V) ↦ G.perronVector v.val) ⬝ᵥ
      (fun v : (Sᶜ : Set V) ↦ G.perronVector v.val) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hsq_pos : 0 < G.perronVector v₀ * G.perronVector v₀ :=
    mul_pos (hG.perronVector_pos v₀) (hG.perronVector_pos v₀)
  exact lt_of_lt_of_le hsq_pos (Finset.single_le_sum
    (fun w _ ↦ mul_self_nonneg (G.perronVector w.val)) (Finset.mem_univ (⟨v₀, hv₀⟩ : (Sᶜ : Set V))))

/-- `SimpleGraph.perronComplRayleigh` is nonnegative. -/
theorem perronComplRayleigh_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    0 ≤ G.perronComplRayleigh S := by
  classical
  rw [G.perronComplRayleigh_eq_div S]
  dsimp only
  rw [dotProduct_induce_compl_eq_two_mul_perronComplEdgeSum G S,
    dotProduct_induce_compl_self_eq_perronMass_compl G S]
  exact div_nonneg (mul_nonneg zero_le_two (G.perronComplEdgeSum_nonneg S))
    (G.perronMass_nonneg Sᶜ)

/-- For a connected finite simple graph `G`, `G.perronComplRayleigh S ≤ G.adjSpectralRadius`. -/
theorem Connected.perronComplRayleigh_le_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (S : Set V) :
    G.perronComplRayleigh S ≤ G.adjSpectralRadius := by
  classical
  rw [G.perronComplRayleigh_eq_div S]
  dsimp only
  let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
  by_cases hne : (Sᶜ : Set V).Nonempty
  · have hz_pos : 0 < z ⬝ᵥ z := hG.dotProduct_induce_compl_pos hne
    let z' : V → ℝ := fun v ↦ if v ∈ (Sᶜ : Set V) then G.perronVector v else 0
    have hdot_eq : z' ⬝ᵥ z' = z ⬝ᵥ z := by
      rw [dotProduct_induce_compl_self_eq_perronMass_compl G S, perronMass_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ S <;> simp [z', hv, sq]
    have hquad_eq : z ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ z) =
        z' ⬝ᵥ (G.adjMatrix ℝ *ᵥ z') := by
      simp only [dotProduct, Matrix.mulVec, adjMatrix_apply]
      let sC : Finset V := Finset.univ.filter (· ∈ (Sᶜ : Set V))
      have hz'_out : ∀ v : V, v ∉ sC →
          z' v * ∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * z' w = 0 := fun v hv ↦ by
        have hvS : v ∈ S := by simpa [sC] using hv
        simp [z', hvS]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ sC),
        Finset.sum_eq_zero (fun v hv ↦ hz'_out v (Finset.mem_filter.mp hv).2), add_zero]
      have hfilt : Finset.univ.filter (· ∈ sC) = sC := by ext v; simp [sC]
      rw [hfilt, sum_filter_compl_eq_sum_subtype S]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu_nS : u.val ∉ S := u.property
      have hsub_in : z' u.val = z u := by simp [z', z, hu_nS]
      rw [hsub_in]
      congr 1
      have hinner_out : ∀ w : V, w ∉ sC → (if G.Adj u.val w then (1 : ℝ) else 0) * z' w = 0 :=
        fun w hw ↦ by
          have hwS : w ∈ S := by simpa [sC] using hw
          simp [z', hwS]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ sC),
        Finset.sum_eq_zero (fun w hw ↦ hinner_out w (Finset.mem_filter.mp hw).2), add_zero, hfilt,
        sum_filter_compl_eq_sum_subtype S]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv_nS : v.val ∉ S := v.property
      simp [z', z, hv_nS]
    have hray := G.adjSpectralRadius_dotProduct_mulVec_le z'
    rw [← hquad_eq, hdot_eq] at hray
    exact (div_le_iff₀ hz_pos).mpr hray
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : z ⬝ᵥ z = 0 := by
      have : IsEmpty (Sᶜ : Set V) := by simp [hne]
      simp
    rw [h0, div_zero]
    exact G.adjSpectralRadius_nonneg

omit [Fintype V] in
/-- In a nontrivial connected finite simple graph, the complement of any independent set is
nonempty. -/
theorem Connected.compl_nonempty_of_isIndepSet_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    (Sᶜ : Set V).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    exact hS (hne ▸ Set.mem_univ u) (hne ▸ Set.mem_univ w) huw.ne huw

/-- Cioabă's edge-sum identity: for an independent set `S` in a nontrivial connected finite simple
graph `G`, `1 / 2 - G.perronMass S = G.perronComplEdgeSum S / G.adjSpectralRadius`. -/
theorem Connected.half_sub_perronMass_eq_div_perronComplEdgeSum [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    1 / 2 - G.perronMass S = G.perronComplEdgeSum S / G.adjSpectralRadius := by
  classical
  let x := G.perronVector
  let ρ := G.adjSpectralRadius
  have hρ_pos : 0 < ρ := hG.adjSpectralRadius_pos_of_nontrivial
  let s : Finset V := Finset.univ.filter (· ∈ S)
  let sC : Finset V := Finset.univ.filter (· ∈ (Sᶜ : Set V))
  have hpart : ∀ f : V → ℝ, ∑ v : V, f v = (∑ v ∈ s, f v) + ∑ v ∈ sC, f v := fun f ↦ by
    have hcs : sC = Finset.univ.filter (· ∉ S) := by ext v; simp [sC]
    rw [hcs, Finset.sum_filter_add_sum_filter_not]
  have hrho_eq : ρ = ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) := by
    calc ρ
        = ρ * (x ⬝ᵥ x) := by rw [hG.perronVector_dotProduct_self, mul_one]
      _ = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by rw [hG.adjMatrix_mulVec_perronVector, dotProduct_smul,
            smul_eq_mul]
      _ = ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hS_zero : ∀ u ∈ s, ∀ v ∈ s, G.adjMatrix ℝ u v = 0 := fun u hu v hv ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    by_cases huv : G.Adj u v
    · exact absurd huv (hS hu hv huv.ne)
    · simp [adjMatrix_apply, huv]
  have hSS_sum : ∑ u ∈ s, ∑ v ∈ s, G.adjMatrix ℝ u v * (x u * x v) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by rw [hS_zero u hu v hv, zero_mul]
  have hSC_sum : ∑ u ∈ s, ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v) = ρ * G.perronMass S := by
    have hrow : ∀ u ∈ s, ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v) = ρ * x u ^ 2 := fun u hu ↦ by
      have h0 : ∑ v ∈ s, G.adjMatrix ℝ u v * (x u * x v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [hS_zero u hu v hv, zero_mul]
      have htot := hpart (fun v ↦ G.adjMatrix ℝ u v * (x u * x v))
      rw [h0, zero_add] at htot
      calc ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v)
          = ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) := htot.symm
        _ = x u * ∑ v : V, G.adjMatrix ℝ u v * x v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by ring
        _ = x u * (G.adjMatrix ℝ *ᵥ x) u := rfl
        _ = ρ * x u ^ 2 := by
            rw [hG.adjMatrix_mulVec_perronVector, Pi.smul_apply, smul_eq_mul]
            ring
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, perronMass_def]
    have hcongr : (∑ v : V, if v ∈ S then x v ^ 2 else 0) =
        ∑ v : V, if v ∈ s then x v ^ 2 else 0 := Finset.sum_congr rfl fun v _ ↦ by simp [s]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]
  have hCS_sum : ∑ u ∈ sC, ∑ v ∈ s, G.adjMatrix ℝ u v * (x u * x v) = ρ * G.perronMass S := by
    rw [Finset.sum_comm, ← hSC_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [adjMatrix_apply, G.adj_comm]
    ring
  have hCC_sum :
      ∑ u ∈ sC, ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v) = 2 * G.perronComplEdgeSum S := by
    rw [← dotProduct_induce_compl_eq_two_mul_perronComplEdgeSum G S]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [sum_filter_compl_eq_sum_subtype S]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).symm
    rw [sum_filter_compl_eq_sum_subtype S]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [adjMatrix_apply, induce_adj]
    ring
  have hsplit : ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) =
      2 * ρ * G.perronMass S + 2 * G.perronComplEdgeSum S := by
    rw [hpart]
    have hs_part : ∑ u ∈ s, ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) =
        (∑ u ∈ s, ∑ v ∈ s, G.adjMatrix ℝ u v * (x u * x v)) +
          ∑ u ∈ s, ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v) := by
      simp_rw [hpart]; exact Finset.sum_add_distrib
    have hsC_part : ∑ u ∈ sC, ∑ v : V, G.adjMatrix ℝ u v * (x u * x v) =
        (∑ u ∈ sC, ∑ v ∈ s, G.adjMatrix ℝ u v * (x u * x v)) +
          ∑ u ∈ sC, ∑ v ∈ sC, G.adjMatrix ℝ u v * (x u * x v) := by
      simp_rw [hpart]; exact Finset.sum_add_distrib
    rw [hs_part, hsC_part, hSS_sum, hSC_sum, hCS_sum, hCC_sum]
    ring
  have heq : G.adjSpectralRadius =
      2 * G.adjSpectralRadius * G.perronMass S + 2 * G.perronComplEdgeSum S :=
    hrho_eq.trans hsplit
  have hρ_ne : G.adjSpectralRadius ≠ 0 := hρ_pos.ne'
  field_simp [hρ_ne]
  linarith

/-- Complement Rayleigh-gap identity: for an independent set `S` in a nontrivial connected finite
simple graph `G`, `1 / 2 - G.perronMass S = R / (4 * ρ - 2 * R)` where
`R := G.perronComplRayleigh S` and `ρ := G.adjSpectralRadius`. -/
theorem Connected.half_sub_perronMass_eq_rayleigh_gap [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    1 / 2 - G.perronMass S =
      G.perronComplRayleigh S / (4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S) := by
  classical
  have hρ_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hR_le : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hden_pos : 0 < 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S := by linarith
  have hcompl_ne : (Sᶜ : Set V).Nonempty := hG.compl_nonempty_of_isIndepSet_of_nontrivial hS
  have hz_pos : 0 < G.perronMass Sᶜ := by
    rw [← dotProduct_induce_compl_self_eq_perronMass_compl G S]
    exact hG.dotProduct_induce_compl_pos hcompl_ne
  have hR_eq : G.perronComplRayleigh S = 2 * G.perronComplEdgeSum S / (1 - G.perronMass S) := by
    rw [perronComplRayleigh_eq_div]
    dsimp only
    rw [dotProduct_induce_compl_eq_two_mul_perronComplEdgeSum,
      dotProduct_induce_compl_self_eq_perronMass_compl, hG.perronMass_compl S]
  have h1m_pos : 0 < 1 - G.perronMass S := hG.perronMass_compl S ▸ hz_pos
  have hE_eq : 2 * G.perronComplEdgeSum S = G.perronComplRayleigh S * (1 - G.perronMass S) := by
    rw [hR_eq, div_mul_cancel₀ _ h1m_pos.ne']
  have hgap := hG.half_sub_perronMass_eq_div_perronComplEdgeSum hS
  have hid : 2 * G.adjSpectralRadius * (1 / 2 - G.perronMass S) = 2 * G.perronComplEdgeSum S := by
    rw [hgap]
    field_simp [hρ_pos.ne']
  rw [hE_eq] at hid
  field_simp [hden_pos.ne']
  linarith

/-- Minimum-eigenvalue lower bound on the half-mass gap: for an independent set `S` in a
nontrivial connected finite simple graph `G`, letting `μ` be the minimum eigenvalue of `G[Sᶜ]`,
`μ / (4 * G.adjSpectralRadius - 2 * μ) ≤ 1 / 2 - G.perronMass S`. -/
theorem Connected.half_sub_perronMass_ge_minEigenvalue_gap [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    let μ := ((G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)).minEigenvalue
    μ / (4 * G.adjSpectralRadius - 2 * μ) ≤ 1 / 2 - G.perronMass S := by
  intro μ
  let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
  have hz_pos : 0 < z ⬝ᵥ z :=
    hG.dotProduct_induce_compl_pos (hG.compl_nonempty_of_isIndepSet_of_nontrivial hS)
  have hμ_le_R : μ ≤ G.perronComplRayleigh S := by
    rw [G.perronComplRayleigh_eq_div S]
    exact (le_div_iff₀ hz_pos).mpr
      (((G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le z)
  have hρ_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hR_le_ρ : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hden1 : 0 < 4 * G.adjSpectralRadius - 2 * μ := by linarith
  have hden2 : 0 < 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S := by linarith
  rw [hG.half_sub_perronMass_eq_rayleigh_gap hS, div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Minimum-eigenvalue equality characterization on the half-mass gap: equality holds in
`half_sub_perronMass_ge_minEigenvalue_gap` if and only if the restricted Perron vector on `Sᶜ` is
a `μ`-eigenvector of `(G.induce Sᶜ).adjMatrix ℝ`. -/
theorem Connected.half_sub_perronMass_eq_minEigenvalue_gap_iff [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    let μ := ((G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)).minEigenvalue
    1 / 2 - G.perronMass S = μ / (4 * G.adjSpectralRadius - 2 * μ) ↔
      (G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ (fun v : (Sᶜ : Set V) ↦ G.perronVector v.val) =
        μ • (fun v : (Sᶜ : Set V) ↦ G.perronVector v.val) := by
  intro μ
  let z : (Sᶜ : Set V) → ℝ := fun v ↦ G.perronVector v.val
  have hSymm := (G.induce (Sᶜ : Set V)).isSymm_adjMatrix (α := ℝ)
  have hz_pos : 0 < z ⬝ᵥ z :=
    hG.dotProduct_induce_compl_pos (hG.compl_nonempty_of_isIndepSet_of_nontrivial hS)
  have hμ_le_R : μ ≤ G.perronComplRayleigh S := by
    rw [G.perronComplRayleigh_eq_div S]
    exact (le_div_iff₀ hz_pos).mpr (hSymm.minEigenvalue_mul_dotProduct_le z)
  have hρ_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hR_le_ρ : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hden1 : 0 < 4 * G.adjSpectralRadius - 2 * μ := by linarith
  have hden2 : 0 < 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S := by linarith
  constructor
  · intro heq
    rw [hG.half_sub_perronMass_eq_rayleigh_gap hS, div_eq_div_iff hden2.ne' hden1.ne'] at heq
    have hR_eq : G.perronComplRayleigh S = μ := by
      have hmul : 4 * G.adjSpectralRadius * (G.perronComplRayleigh S - μ) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
    rw [G.perronComplRayleigh_eq_div S] at hR_eq
    exact hSymm.mulVec_eq_minEigenvalue_smul_of_rayleigh_eq ((div_eq_iff hz_pos.ne').mp hR_eq)
  · intro heig
    have hR_eq : G.perronComplRayleigh S = μ := by
      rw [G.perronComplRayleigh_eq_div S]
      dsimp only
      rw [heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hz_pos.ne']
    rw [hG.half_sub_perronMass_eq_rayleigh_gap hS, hR_eq]

/-- **Cioabă's theorem (Perron-mass bound for a single independent set)**: in a nontrivial
connected finite simple graph `G`, every independent set `S` has `G.perronMass S ≤ 1 / 2`. -/
theorem Connected.perronMass_le_half [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    G.perronMass S ≤ 1 / 2 := by
  have hgap := hG.half_sub_perronMass_eq_div_perronComplEdgeSum hS
  have hnn : 0 ≤ G.perronComplEdgeSum S / G.adjSpectralRadius :=
    div_nonneg (G.perronComplEdgeSum_nonneg S) G.adjSpectralRadius_nonneg
  linarith

/-- **Cioabă's theorem (independent Perron mass bound)**: every nontrivial connected finite simple
graph `G` satisfies `G.indepPerronMass ≤ 1 / 2`. -/
theorem Connected.indepPerronMass_le_half [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.indepPerronMass ≤ 1 / 2 := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_isIndepSet_perronMass_eq_indepPerronMass
  exact hSeq ▸ hG.perronMass_le_half hS

/-- **Cioabă's theorem (bipartition equality criterion)**: for an independent set `S` in a
nontrivial connected finite simple graph `G`, `G.perronMass S = 1 / 2 ↔ G.IsBipartiteWith S Sᶜ`.
-/
theorem Connected.perronMass_eq_half_iff_isBipartiteWith [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) :
    G.perronMass S = 1 / 2 ↔ G.IsBipartiteWith S Sᶜ := by
  have hρ_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  constructor
  · intro heq
    have hdiv0 : G.perronComplEdgeSum S / G.adjSpectralRadius = 0 := by
      linarith [hG.half_sub_perronMass_eq_div_perronComplEdgeSum hS]
    have hE0 : G.perronComplEdgeSum S = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hρ_pos.ne'
    have hScompl : G.IsIndepSet (Sᶜ : Set V) := (perronComplEdgeSum_eq_zero_iff hG S).mp hE0
    refine ⟨disjoint_compl_right, fun u v huv ↦ ?_⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd huv (hS hu hv huv.ne)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd huv (hScompl hu hv huv.ne)
  · intro hbip
    have hScompl : G.IsIndepSet (Sᶜ : Set V) := fun u hu v hv _ huv ↦ by
      rcases hbip.mem_of_adj huv with ⟨huS, _⟩ | ⟨_, hvS⟩
      · exact hu huS
      · exact hv hvS
    have hE0 : G.perronComplEdgeSum S = 0 := (perronComplEdgeSum_eq_zero_iff hG S).mpr hScompl
    have hgap := hG.half_sub_perronMass_eq_div_perronComplEdgeSum hS
    rw [hE0, zero_div] at hgap
    linarith

/-- **Cioabă's theorem (bipartite characterization)**: a nontrivial connected finite simple graph
`G` has `G.indepPerronMass = 1 / 2` if and only if `G` is bipartite. -/
theorem Connected.indepPerronMass_eq_half_iff_isBipartite [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.indepPerronMass = 1 / 2 ↔ G.IsBipartite := by
  constructor
  · intro heq
    obtain ⟨S, hS, hSeq⟩ := G.exists_isIndepSet_perronMass_eq_indepPerronMass
    exact ((hG.perronMass_eq_half_iff_isBipartiteWith hS).mp (hSeq.trans heq)).isBipartite
  · intro hbip
    obtain ⟨c⟩ := hbip
    let S : Set V := {v : V | c v = 0}
    have hS : G.IsIndepSet S := fun u hu v hv _ huv ↦
      c.valid huv (hu.trans hv.symm)
    have hbipW : G.IsBipartiteWith S Sᶜ := by
      refine ⟨disjoint_compl_right, fun u v huv ↦ ?_⟩
      have hne : c u ≠ c v := c.valid huv
      have hu01 : c u = 0 ∨ c u = 1 := by omega
      have hv01 : c v = 0 ∨ c v = 1 := by omega
      rcases hu01 with hu0 | hu1 <;> rcases hv01 with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) hne
      · exact Or.inl ⟨hu0, by simp [S, hv1]⟩
      · exact Or.inr ⟨by simp [S, hu1], hv0⟩
      · exact absurd (hu1.trans hv1.symm) hne
    have hmass : G.perronMass S = 1 / 2 :=
      (hG.perronMass_eq_half_iff_isBipartiteWith hS).mpr hbipW
    exact le_antisymm hG.indepPerronMass_le_half (hmass ▸ hS.perronMass_le_indepPerronMass)

end PerronMassAndCioaba

/-! ### 5. Vertex-Critical Minimum Degree and Minimal Induced Subgraph Extraction -/

section VertexCritical

private def isoInduceEraseCompl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
  invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
    (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every vertex of a `k`-vertex-critical finite simple graph (`1 ≤ k`) has degree at least
`k - 1`. -/
theorem IsVertexCritical.pred_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexCritical k) (v : V) :
    k - 1 ≤ G.degree v := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG
  by_contra! hlt
  obtain ⟨C⟩ := hc v
  let usedColors : Finset (Fin m) :=
    (G.neighborFinset v).attach.image fun ⟨w, hw⟩ ↦
      C ⟨w, (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm⟩
  have hcard_lt : usedColors.card < Fintype.card (Fin m) := by
    calc usedColors.card
        ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = G.degree v := by rw [Finset.card_attach, card_neighborFinset_eq_degree]
      _ < m := hlt
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
  obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine hnc ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else C ⟨x, hx⟩) ?_⟩
  intro x y hxy heq
  split_ifs at heq with hx hy hy
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
  · apply hc₀_not
    refine Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset v y).mpr (hx ▸ hxy)⟩,
      Finset.mem_attach _ _, heq.symm⟩
  · apply hc₀_not
    refine Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset v x).mpr (hy ▸ hxy.symm)⟩,
      Finset.mem_attach _ _, heq⟩
  · exact C.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) heq

/-- Every finite simple graph `G` with `(k : ℕ∞) ≤ G.chromaticNumber` contains an induced subgraph
`G.induce U` that is `k`-vertex-critical. -/
theorem exists_isVertexCritical_induce_of_le_chromaticNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Set V, (G.induce U).IsVertexCritical k := by
  classical
  have := Fintype.ofFinite V
  have hP : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧
      (k : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      rwa [Finset.coe_univ, chromaticNumber_congr (induceUnivIso G)]⟩
  obtain ⟨S, hScard, hSch⟩ := Nat.find_spec hP
  have hdrop : ∀ v : (S : Set V),
      ((G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V))).chromaticNumber < k := by
    intro v
    rw [chromaticNumber_congr (isoInduceEraseCompl S v)]
    by_contra! hge
    have hlt : (S.erase v.val).card < Nat.find hP := by
      rw [Finset.card_erase_of_mem v.property, hScard]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v.val, v.property⟩
      omega
    exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, hge⟩
  refine ⟨(S : Set V), ?_, hdrop⟩
  cases k with
  | zero =>
    by_contra hne0
    have hSne : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      apply hne0
      rw [Finset.coe_empty, Nat.cast_zero, chromaticNumber_eq_zero_iff]
      exact inferInstance
    obtain ⟨v₀, hv₀⟩ := hSne
    have h0 := hdrop ⟨v₀, hv₀⟩
    simp at h0
  | succ m =>
    have hSne : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      have hch0 : (G.induce (∅ : Set V)).chromaticNumber = 0 :=
        chromaticNumber_eq_zero_iff.mpr inferInstance
      rw [Finset.coe_empty, hch0] at hSch
      simp at hSch
    obtain ⟨v₀, hv₀⟩ := hSne
    have hv₀_lt := hdrop ⟨v₀, hv₀⟩
    rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hv₀_lt
    have hcol : (G.induce (S : Set V)).Colorable (m + 1) :=
      colorable_succ_of_colorable_induce_compl_singleton hv₀_lt
    exact le_antisymm (by simpa using hcol.chromaticNumber_le) hSch

end VertexCritical

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- On `Fin 2`, every coordinate of `(completeGraph (Fin 2)).perronVector` equals `1 / √2`. -/
theorem perronVector_completeGraph_fin_two (v : Fin 2) :
    (completeGraph (Fin 2)).perronVector v = 1 / Real.sqrt 2 := by
  simpa [Fintype.card_fin] using
    (connected_top (V := Fin 2)).perronVector_eq_of_isRegularOfDegree IsRegularOfDegree.top v

/-- On `Fin 2`, the complete bipartite graph `K₂` attains Cioabă's bound
`(completeGraph (Fin 2)).indepPerronMass = 1 / 2`. -/
theorem indepPerronMass_completeGraph_fin_two :
    (completeGraph (Fin 2)).indepPerronMass = 1 / 2 := by
  refine (connected_top (V := Fin 2)).indepPerronMass_eq_half_iff_isBipartite.mpr ?_
  refine ⟨Coloring.mk id fun huv ↦ huv⟩

/-- On `Fin 3`, every coordinate of `(completeGraph (Fin 3)).perronVector` equals `1 / √3`. -/
theorem perronVector_completeGraph_fin_three (v : Fin 3) :
    (completeGraph (Fin 3)).perronVector v = 1 / Real.sqrt 3 := by
  simpa [Fintype.card_fin] using
    (connected_top (V := Fin 3)).perronVector_eq_of_isRegularOfDegree IsRegularOfDegree.top v

/-- On `Fin 3`, every singleton `{v}` has Perron mass `1 / 3` in `K₃` (strictly below `1 / 2`). -/
theorem perronMass_completeGraph_fin_three_singleton (v : Fin 3) :
    (completeGraph (Fin 3)).perronMass {v} = 1 / 3 := by
  rw [show ({v} : Set (Fin 3)) = (({v} : Finset (Fin 3)) : Set (Fin 3)) by simp,
    perronMass_finset, Finset.sum_singleton, perronVector_completeGraph_fin_three v]
  norm_num [div_pow, Real.sq_sqrt]

/-- On `Fin 3`, the non-regular connected path `pathGraph 3` satisfies
`(pathGraph 3).adjSpectralRadius < (pathGraph 3).maxDegree`. -/
theorem adjSpectralRadius_pathGraph_three_lt_maxDegree :
    (pathGraph 3).adjSpectralRadius < ((pathGraph 3).maxDegree : ℝ) := by
  refine (connected_pathGraph_add_one 2).adjSpectralRadius_lt_maxDegree_of_not_isRegular ?_
  rintro ⟨d, hd⟩
  have hd0 := hd 0
  have hd1 := hd 1
  rw [← card_neighborFinset_eq_degree] at hd0 hd1
  have h0 : (pathGraph 3).neighborFinset 0 = {1} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  have h1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  rw [h0, Finset.card_singleton] at hd0
  rw [h1] at hd1
  have hcard1 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  omega

/-- Sharpness of `[Nontrivial V]` for Cioabă's bound: on `Fin 1`, `Set.univ` is an independent set
of `completeGraph (Fin 1)` with `perronMass Set.univ = 1 > 1 / 2`. -/
theorem perronMass_completeGraph_fin_one_univ :
    (completeGraph (Fin 1)).IsIndepSet Set.univ ∧
      (completeGraph (Fin 1)).perronMass Set.univ = 1 := by
  refine ⟨fun u _ v _ huv _ ↦ absurd (Subsingleton.elim u v) huv, ?_⟩
  exact (connected_top (V := Fin 1)).perronMass_univ

end Witnesses

end SimpleGraph
