/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity

/-!
# Inertia, Ratio, and Normalized Laplacian Bounds for the Independence Number

This module develops spectral upper bounds on the independence number `SimpleGraph.indepNum`
of a finite simple graph, together with an isolated-vertex reduction extending
positive-minimum-degree bounds to arbitrary graphs with at least one edge:

1. **Real adjacency inertia bound**: `Matrix.IsHermitian.minInertiaCount` (with Cauchy interlacing
   submatrix monotonicity and interval-enclosure bounds) and `SimpleGraph.adjInertiaBound`, proving
   Cvetković's bound `G.indepNum ≤ G.adjInertiaBound` and monotonicity under `SimpleGraph.comap`.
2. **Haemers ratio bound for arbitrary `G ≠ ⊥`**: extending `SimpleGraph.indepNum_le_haemers_bound`
   to arbitrary graphs with `G ≠ ⊥` (including `G.minDegree = 0`), together with an outward-rounding
   monotone certificate lemma.
3. **Godsil–Newman Laplacian ratio bound**: proving `0 < G.largestLapEigenvalue` and
   `(G.indepNum : ℝ) ≤ |V| * (λ_max(L) - δ) / λ_max(L)` for every `G ≠ ⊥`, with an outward-rounding
   monotone certificate lemma.
4. **Harant–Richter normalized Laplacian ratio bound**: `SimpleGraph.maxNormLapEigenvalue` (guarded
   with `0` on empty vertex types), its Rayleigh upper bound, `1 ≤ G.maxNormLapEigenvalue` when
   `0 < G.minDegree`, `(G.indepNum : ℝ) ≤ (2 * |E| / δ) * ((λ_max(ℒ) - 1) / λ_max(ℒ))`, and an
   outward-rounding monotone certificate lemma.
5. **Isolated-vertex decomposition**: `SimpleGraph.isolatedVertices` together with Mathlib's
   `SimpleGraph.support`, proving `α(G) = |V₀| + α(G[G.support])` and showing that `G ≠ ⊥`
   forces `0 < (G.induce G.support).minDegree` and `G.induce G.support ≠ ⊥`.
6. **Concrete witnesses**: tight evaluations and separation witnesses on `Fin 3`.

## Main declarations

- `Matrix.IsHermitian.minInertiaCount`, `Matrix.IsHermitian.minInertiaCount_def`,
  `Matrix.IsHermitian.minInertiaCount_eq_inertiaBound`,
  `Matrix.IsHermitian.minInertiaCount_eq_min_nonnegInertia`,
  `Matrix.IsHermitian.minInertiaCount_congr`, `Matrix.IsHermitian.minInertiaCount_le_card`,
  `Matrix.IsHermitian.minInertiaCount_zero`, `Matrix.IsHermitian.minInertiaCount_neg`,
  `Matrix.IsHermitian.minInertiaCount_map_algebraMap_real`,
  `Matrix.IsHermitian.minInertiaCount_submatrix_le`,
  `Matrix.IsHermitian.minInertiaCount_le_of_bounds`,
  `SimpleGraph.adjInertiaBound`, `SimpleGraph.adjInertiaBound_def`,
  `SimpleGraph.adjInertiaBound_le_card`, `SimpleGraph.adjInertiaBound_comap_le`,
  `SimpleGraph.indepNum_le_adjInertiaBound`.
- `SimpleGraph.indepNum_le_haemers_bound_of_ne_bot`,
  `SimpleGraph.indepNum_le_haemers_bound_of_bounds`.
- `SimpleGraph.largestLapEigenvalue_pos_of_ne_bot`,
  `SimpleGraph.indepNum_le_godsil_newman_bound`,
  `SimpleGraph.indepNum_le_godsil_newman_bound_of_le`.
- `SimpleGraph.maxNormLapEigenvalue`, `SimpleGraph.maxNormLapEigenvalue_def`,
  `SimpleGraph.maxNormLapEigenvalue_isEmpty`, `SimpleGraph.maxNormLapEigenvalue_nonneg`,
  `SimpleGraph.maxNormLapEigenvalue_le_two`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_le_maxNormLapEigenvalue`,
  `SimpleGraph.one_le_maxNormLapEigenvalue_of_minDegree_pos`,
  `SimpleGraph.indepNum_le_harant_richter_bound`,
  `SimpleGraph.indepNum_le_harant_richter_bound_of_le`.
- `SimpleGraph.isolatedVertices`, `SimpleGraph.isolatedVertices_def`,
  `SimpleGraph.mem_isolatedVertices_iff`,
  `SimpleGraph.indepNum_eq_card_isolated_add_indepNum_induce_support`,
  `SimpleGraph.minDegree_induce_support_pos_of_ne_bot`,
  `SimpleGraph.induce_support_ne_bot_of_ne_bot`.
- `SimpleGraph.adjInertiaBound_top_fin_three`,
  `SimpleGraph.godsil_newman_and_harant_richter_top_fin_three`,
  `SimpleGraph.isolated_decomposition_fin_three_witness`.

## References

* Aida Abiad, Julian Golak, Arne Schulz, *Branch-and-Cut for Maximum $k$-Independent Sets with
  Spectral Bounds*, arXiv:2611.20957 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

/-! ### 1. Hermitian Minimum Inertia Count and Adjacency Inertia Bound -/

namespace Matrix

section MinInertiaCount

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The minimum Hermitian inertia count `min #{i | 0 ≤ λ_i(A)} #{i | λ_i(A) ≤ 0}` of a
Hermitian matrix `A`. -/
noncomputable def IsHermitian.minInertiaCount {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  min #{i : n | 0 ≤ hA.eigenvalues i} #{i : n | hA.eigenvalues i ≤ 0}

/-- Definitional unfolding of `Matrix.IsHermitian.minInertiaCount`. -/
theorem IsHermitian.minInertiaCount_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minInertiaCount =
      min #{i : n | 0 ≤ hA.eigenvalues i} #{i : n | hA.eigenvalues i ≤ 0} :=
  rfl

/-- `Matrix.IsHermitian.minInertiaCount` coincides with `Matrix.IsHermitian.inertiaBound`. -/
theorem IsHermitian.minInertiaCount_eq_inertiaBound {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minInertiaCount = hA.inertiaBound :=
  rfl

/-- `Matrix.IsHermitian.minInertiaCount` equals `min hA.nonnegInertia hA.neg.nonnegInertia`. -/
theorem IsHermitian.minInertiaCount_eq_min_nonnegInertia {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minInertiaCount = min hA.nonnegInertia hA.neg.nonnegInertia := by
  have hneg : #{i : n | hA.eigenvalues i ≤ 0} = hA.neg.nonnegInertia := by
    rw [hA.neg.nonnegInertia_eq_card_sub_negInertia, hA.negInertia_neg]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
      (p := fun i ↦ hA.eigenvalues i ≤ 0)
    have hpos : #{i : n | ¬ hA.eigenvalues i ≤ 0} = hA.posInertia := by
      rw [hA.posInertia_def]
      congr 1
      ext i
      simp [not_le]
    rw [hpos, Finset.card_univ] at hpart
    omega
  rw [minInertiaCount_def, hA.nonnegInertia_def, hneg]

/-- `IsHermitian.minInertiaCount` depends only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.minInertiaCount_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.minInertiaCount = hB.minInertiaCount := by
  subst h
  rfl

/-- `IsHermitian.minInertiaCount` never exceeds `Fintype.card n`. -/
theorem IsHermitian.minInertiaCount_le_card {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minInertiaCount ≤ Fintype.card n :=
  hA.inertiaBound_le_card

/-- The zero matrix has `minInertiaCount` equal to `Fintype.card n`. -/
@[simp, grind =]
theorem IsHermitian.minInertiaCount_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).minInertiaCount = Fintype.card n :=
  IsHermitian.inertiaBound_zero

/-- Negating a Hermitian matrix preserves `IsHermitian.minInertiaCount`. -/
@[simp, grind =]
theorem IsHermitian.minInertiaCount_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.minInertiaCount = hA.minInertiaCount :=
  hA.inertiaBound_neg

/-- Casting a real symmetric matrix to an `RCLike` scalar field `𝕜` preserves
`IsHermitian.minInertiaCount`. -/
@[grind =]
theorem IsHermitian.minInertiaCount_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).minInertiaCount = hA.minInertiaCount :=
  hA.inertiaBound_map_algebraMap_real

/-- **Principal submatrix monotonicity**: any principal submatrix `A.submatrix f f` satisfies
`minInertiaCount (hA.submatrix f) ≤ hA.minInertiaCount`. -/
theorem IsHermitian.minInertiaCount_submatrix_le [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : m ↪ n) :
    (hA.submatrix f).minInertiaCount ≤ hA.minInertiaCount :=
  min_le_min ((Interlaces.submatrix hA f).card_eigenvalues_ge_le 0)
    ((Interlaces.submatrix hA f).card_eigenvalues_le_le 0)

/-- **Interval enclosure bound**: if `a i ≤ hA.eigenvalues i ≤ b i` for all `i`, then
`hA.minInertiaCount ≤ min #{i | 0 ≤ b i} #{i | a i ≤ 0}`. -/
theorem IsHermitian.minInertiaCount_le_of_bounds {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {a b : n → ℝ} (ha : ∀ i, a i ≤ hA.eigenvalues i) (hb : ∀ i, hA.eigenvalues i ≤ b i) :
    hA.minInertiaCount ≤ min #{i : n | 0 ≤ b i} #{i : n | a i ≤ 0} := by
  refine min_le_min (Finset.card_le_card fun i hi ↦ ?_) (Finset.card_le_card fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hb i)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (ha i).trans hi

end MinInertiaCount

end Matrix

namespace SimpleGraph

section AdjInertiaBound

variable {V W : Type*}

/-- The real adjacency inertia bound `min #{i | 0 ≤ λ_i(A(G))} #{i | λ_i(A(G)) ≤ 0}` of a finite
simple graph `G`. -/
noncomputable def adjInertiaBound [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  (G.isSymm_adjMatrix (α := ℝ)).isHermitian.minInertiaCount

/-- Definitional unfolding of `SimpleGraph.adjInertiaBound`. -/
theorem adjInertiaBound_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjInertiaBound = (G.isSymm_adjMatrix (α := ℝ)).isHermitian.minInertiaCount := by
  unfold adjInertiaBound
  congr!

/-- The adjacency inertia bound never exceeds the vertex cardinality `Fintype.card V`. -/
theorem adjInertiaBound_le_card [Fintype V] (G : SimpleGraph V) :
    G.adjInertiaBound ≤ Fintype.card V := by
  classical
  rw [adjInertiaBound_def]
  exact Matrix.IsHermitian.minInertiaCount_le_card _

/-- Monotonicity of `SimpleGraph.adjInertiaBound` under vertex embeddings `f : W ↪ V` via
`SimpleGraph.comap`. -/
theorem adjInertiaBound_comap_le [Fintype V] [Fintype W] (G : SimpleGraph V) (f : W ↪ V) :
    (G.comap f).adjInertiaBound ≤ G.adjInertiaBound := by
  classical
  rw [adjInertiaBound_def, adjInertiaBound_def]
  have hsub : (G.comap f).adjMatrix ℝ = (G.adjMatrix ℝ).submatrix f f := by
    ext u v
    simp [adjMatrix_apply]
  have hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  rw [Matrix.IsHermitian.minInertiaCount_congr hsub _ (hA.submatrix f)]
  exact hA.minInertiaCount_submatrix_le f

/-- **Cvetković's real adjacency inertia bound**: for every finite simple graph `G`,
`G.indepNum ≤ G.adjInertiaBound`. -/
theorem indepNum_le_adjInertiaBound [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ G.adjInertiaBound := by
  classical
  rw [adjInertiaBound_def]
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hAmem : A.map (algebraMap ℝ ℂ) ∈ G.hermitianWeightedAdjSet :=
    G.weightedAdjSet_map_subset_hermitianWeightedAdjSet ⟨A, G.adjMatrix_mem_weightedAdjSet, rfl⟩
  have hneg_mem : (-A).map (algebraMap ℝ ℂ) ∈ G.hermitianWeightedAdjSet := by
    refine G.weightedAdjSet_map_subset_hermitianWeightedAdjSet ⟨-A, ?_, rfl⟩
    have hA_mem := G.adjMatrix_mem_weightedAdjSet
    rw [mem_weightedAdjSet_iff] at hA_mem ⊢
    exact ⟨hA_mem.1.neg, fun u ↦ by simp [A],
      fun u v huv hna ↦ by simp [A, adjMatrix_apply, hna]⟩
  have hpos : G.indepNum ≤ hA.nonnegInertia := by
    have h := G.indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet
      (hA.map_algebraMap_real (𝕜 := ℂ)) hAmem
    rwa [Matrix.IsHermitian.nonnegInertia_map_algebraMap_real] at h
  have hneg : G.indepNum ≤ hA.neg.nonnegInertia := by
    have h := G.indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet
      (hA.neg.map_algebraMap_real (𝕜 := ℂ)) hneg_mem
    rwa [Matrix.IsHermitian.nonnegInertia_map_algebraMap_real] at h
  rw [hA.minInertiaCount_eq_min_nonnegInertia]
  exact le_min hpos hneg

end AdjInertiaBound

/-! ### 2. Haemers Ratio Bound for Arbitrary Non-Edgeless Graphs -/

section HaemersExtension

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra hno
  push Not at hno
  exact hG (by ext u v; simp [hno u v])

/-- Every non-edgeless simple graph `G ≠ ⊥` has a nonempty vertex type. -/
theorem nonempty_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    Nonempty V :=
  let ⟨u, _, _⟩ := exists_adj_of_ne_bot hG
  ⟨u⟩

private lemma adjMatrix_ne_zero_of_ne_bot {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) : G.adjMatrix ℝ ≠ 0 := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
  intro hzero
  have hentry := congrFun (congrFun hzero u) v
  simp [adjMatrix_apply, huv] at hentry

/-- **Haemers ratio bound for arbitrary `G ≠ ⊥`**: for every finite simple graph `G ≠ ⊥`, the
extreme eigenvalues of `G.adjMatrix ℝ` satisfy `λ_n < 0 < λ₁`, `0 < δ ^ 2 - λ₁ * λ_n`, and
`(G.indepNum : ℝ) ≤ |V| * (-λ₁ * λ_n) / (δ ^ 2 - λ₁ * λ_n)` (including when `δ = 0`, where the
right-hand side equals `|V|`). -/
theorem indepNum_le_haemers_bound_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    let _ := nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    lamN < 0 ∧ 0 < lam₁ ∧ 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN ∧
      (G.indepNum : ℝ) ≤
        (Fintype.card V : ℝ) * (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
  have : Nonempty V := nonempty_of_ne_bot hG
  dsimp only
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have htr : (G.adjMatrix ℝ).trace = 0 := by simp [SimpleGraph.trace_adjMatrix]
  have hne0 : G.adjMatrix ℝ ≠ 0 := adjMatrix_ne_zero_of_ne_bot hG
  have hlamN_lt : lamN < 0 :=
    eigenvalues₀_last_lt_zero_of_trace_eq_zero G.isSymm_adjMatrix htr hne0
  have hlam₁_pos : 0 < lam₁ :=
    eigenvalues₀_zero_pos_of_trace_eq_zero G.isSymm_adjMatrix htr hne0
  have hprod_pos : 0 < -lam₁ * lamN := by nlinarith
  have hdenom_pos : 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN := by nlinarith
  refine ⟨hlamN_lt, hlam₁_pos, hdenom_pos, ?_⟩
  rcases Nat.eq_zero_or_pos G.minDegree with hδ0 | hδpos
  · have hden : (G.minDegree : ℝ) ^ 2 - lam₁ * lamN = -lam₁ * lamN := by
      simp [hδ0]
    rw [hden, mul_div_cancel_right₀ _ hprod_pos.ne']
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    exact_mod_cast (hs.card_eq ▸ s.card_le_univ)
  · exact (G.indepNum_le_haemers_bound hδpos).2.2.2

/-- **Monotone outward-rounding certificate for Haemers's bound**: if `G ≠ ⊥` and `u, v : ℝ`
upper-bound `λ₁ ≤ u` and `-λ_n ≤ v` (`0 < u`, `0 < v`), then
`(G.indepNum : ℝ) ≤ |V| * (u * v) / (δ ^ 2 + u * v)`. -/
theorem indepNum_le_haemers_bound_of_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlam₁ :
      let _ := nonempty_of_ne_bot hG;
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ u)
    (hlamN :
      let _ := nonempty_of_ne_bot hG;
      -(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ v) :
    (G.indepNum : ℝ) ≤
      (Fintype.card V : ℝ) * (u * v) / ((G.minDegree : ℝ) ^ 2 + u * v) := by
  have : Nonempty V := nonempty_of_ne_bot hG
  obtain ⟨hlamN_lt, hlam₁_pos, hdenom_pos, hbound⟩ := G.indepNum_le_haemers_bound_of_ne_bot hG
  set lam₁ := (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamN := (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hp : -lam₁ * lamN ≤ u * v := by
    have h1 : lam₁ * (-lamN) ≤ u * v :=
      mul_le_mul hlam₁ hlamN (neg_pos.mpr hlamN_lt).le hu.le
    linarith
  have hden2 : 0 < (G.minDegree : ℝ) ^ 2 + u * v := by positivity
  have hfrac : (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) ≤
      (u * v) / ((G.minDegree : ℝ) ^ 2 + u * v) := by
    rw [div_le_div_iff₀ hdenom_pos hden2]
    nlinarith [sq_nonneg (G.minDegree : ℝ)]
  calc (G.indepNum : ℝ)
      ≤ (Fintype.card V : ℝ) * (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := hbound
    _ = (Fintype.card V : ℝ) * ((-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN)) := by
        ring
    _ ≤ (Fintype.card V : ℝ) * ((u * v) / ((G.minDegree : ℝ) ^ 2 + u * v)) :=
        mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) * (u * v) / ((G.minDegree : ℝ) ^ 2 + u * v) := by ring

end HaemersExtension

/-! ### 3. Godsil–Newman Laplacian Ratio Bound -/

section GodsilNewman

private lemma dotProduct_lapMatrix_mulVec_indepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = ∑ u ∈ S, (G.degree u : ℝ) := by
  intro x
  rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hinner :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        2 * ∑ u ∈ S, (G.degree u : ℝ) := by
    have hsplit : ∀ u v : V,
        (if G.Adj u v then (x u - x v) ^ 2 else 0) =
          (if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
            (if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
      intro u v
      by_cases hadj : G.Adj u v
      · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact False.elim (hS hu hv (G.ne_of_adj hadj) hadj)
        · simp [x, hadj, hu, hv]
        · simp [x, hadj, hu, hv]
        · simp [x, hadj, hu, hv]
      · simp [hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
        ∑ u ∈ S, (G.degree u : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)]
      have hzero : (∑ u ∈ Finset.univ.filter (· ∉ S),
          ∑ v : V, if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      rw [hzero, add_zero]
      have hSfilt : Finset.univ.filter (· ∈ S) = S := by ext u; simp
      rw [hSfilt]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hdeg : ∑ v : V, (if G.Adj u v ∧ u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
          ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hadj : G.Adj u v
        · have hv : v ∉ S := fun hv ↦ hS hu hv (G.ne_of_adj hadj) hadj
          simp [hadj, hu, hv]
        · simp [hadj]
      rw [hdeg, G.degree_eq_sum_if_adj]
    have h2 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
        ∑ u ∈ S, (G.degree u : ℝ) := by
      rw [Finset.sum_comm]
      calc (∑ v : V, ∑ u : V, if G.Adj u v ∧ u ∉ S ∧ v ∈ S then (1 : ℝ) else 0)
          = ∑ v : V, ∑ u : V, if G.Adj v u ∧ v ∈ S ∧ u ∉ S then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [G.adj_comm, and_comm]
        _ = ∑ u ∈ S, (G.degree u : ℝ) := h1
    rw [h1, h2]
    ring
  rw [hinner]
  ring

/-- For any non-edgeless finite simple graph `G ≠ ⊥`, the largest Laplacian eigenvalue is
strictly positive (`0 < G.largestLapEigenvalue`). -/
theorem largestLapEigenvalue_pos_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hG : G ≠ ⊥) :
    0 < G.largestLapEigenvalue := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
  let y : V → ℝ := fun w ↦ if w = u then 1 else 0
  have hyy : y ⬝ᵥ y = 1 := by simp [dotProduct, y]
  have hray := G.dotProduct_mulVec_lapMatrix_le y
  rw [hyy, mul_one] at hray
  have hquad_pos : 0 < y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity)
      ⟨u, Finset.mem_univ u, Finset.sum_pos' (fun b _ ↦ by split_ifs <;> positivity)
        ⟨v, Finset.mem_univ v, ?_⟩⟩
    simp [y, huv, (G.ne_of_adj huv).symm]
  exact hquad_pos.trans_le hray

/-- **Godsil–Newman Laplacian ratio bound**: for every finite simple graph `G ≠ ⊥`,
`0 < G.largestLapEigenvalue` and `(G.indepNum : ℝ) ≤ |V| * (λ_max(L) - δ) / λ_max(L)`. -/
theorem indepNum_le_godsil_newman_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hG : G ≠ ⊥) :
    0 < G.largestLapEigenvalue ∧
      (G.indepNum : ℝ) ≤
        (Fintype.card V : ℝ) * (G.largestLapEigenvalue - G.minDegree) /
          G.largestLapEigenvalue := by
  have hmax_pos : 0 < G.largestLapEigenvalue := largestLapEigenvalue_pos_of_ne_bot hG
  refine ⟨hmax_pos, ?_⟩
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let k : ℝ := S.card
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : 0 < k := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : 1 ≤ S.card := by simpa [hS.card_eq] using hsing.card_le_indepNum
    dsimp [k]
    exact_mod_cast h1
  let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let c : ℝ := k / n
  let y : V → ℝ := fun u ↦ x u - c
  have hx_sum : (∑ u : V, x u) = k := by simp [x, k]
  have hxx : x ⬝ᵥ x = k := by simp [dotProduct, x, k]
  have hyy : y ⬝ᵥ y = k * (n - k) / n := by
    have hxc : x ⬝ᵥ Function.const V c = k * c := by
      simp [dotProduct, Function.const_apply, ← Finset.sum_mul, hx_sum]
    have hcx : Function.const V c ⬝ᵥ x = c * k := by
      simp [dotProduct, Function.const_apply, ← Finset.mul_sum, hx_sum]
    have hcc : Function.const V c ⬝ᵥ Function.const V c = c * c * n := by
      simp [dotProduct, Function.const_apply, n]
      ring
    have hy_vec : y = x - Function.const V c := funext fun _ ↦ rfl
    rw [hy_vec, dotProduct_sub, sub_dotProduct, sub_dotProduct, hxx, hxc, hcx, hcc]
    dsimp [c]
    field_simp [hn_pos.ne']
    ring
  have hL1 : G.lapMatrix ℝ *ᵥ Function.const V c = 0 := by
    ext u
    have hconst : Function.const V c = c • (1 : V → ℝ) := funext fun _ ↦ by simp
    rw [hconst, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, Pi.zero_apply]
  have hyLy : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = ∑ u ∈ S, (G.degree u : ℝ) := by
    have hy_vec : y = x - Function.const V c := funext fun _ ↦ rfl
    have hcomm : Function.const V c ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
      rw [← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, hL1, dotProduct_zero]
    rw [hy_vec, Matrix.mulVec_sub, hL1, sub_zero, sub_dotProduct, hcomm, sub_zero]
    exact dotProduct_lapMatrix_mulVec_indepSet G hS.isIndepSet
  have hdeg_ge : k * (G.minDegree : ℝ) ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    rw [hyLy]
    have hnat : S.card * G.minDegree ≤ ∑ u ∈ S, G.degree u := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
    dsimp [k]
    exact_mod_cast hnat
  have hray := G.dotProduct_mulVec_lapMatrix_le y
  rw [hyy] at hray
  have h1 : k * (G.minDegree : ℝ) ≤ G.largestLapEigenvalue * (k * (n - k) / n) :=
    hdeg_ge.trans hray
  have h2 : k * (n * (G.minDegree : ℝ)) ≤ k * (G.largestLapEigenvalue * (n - k)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have hcancel : n * (G.largestLapEigenvalue * (k * (n - k) / n)) =
        k * (G.largestLapEigenvalue * (n - k)) := by
      field_simp [hn_pos.ne']
    linarith
  have h3 : n * (G.minDegree : ℝ) ≤ G.largestLapEigenvalue * (n - k) :=
    le_of_mul_le_mul_left h2 hk_pos
  have hk_eq : (G.indepNum : ℝ) = k := by
    dsimp [k]
    exact_mod_cast hS.card_eq.symm
  rw [hk_eq, le_div_iff₀ hmax_pos]
  linarith

/-- **Monotone outward-rounding certificate for Godsil–Newman's bound**: if `G ≠ ⊥` and
`G.largestLapEigenvalue ≤ M`, then
`(G.indepNum : ℝ) ≤ |V| * (M - δ) / M`. -/
theorem indepNum_le_godsil_newman_bound_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hG : G ≠ ⊥) {M : ℝ}
    (hM : G.largestLapEigenvalue ≤ M) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (M - G.minDegree) / M := by
  obtain ⟨hmax_pos, hbound⟩ := G.indepNum_le_godsil_newman_bound hG
  have hM_pos : 0 < M := hmax_pos.trans_le hM
  have hfrac : (G.largestLapEigenvalue - G.minDegree) / G.largestLapEigenvalue ≤
      (M - G.minDegree) / M := by
    rw [div_le_div_iff₀ hmax_pos hM_pos]
    nlinarith [show (0 : ℝ) ≤ G.minDegree from Nat.cast_nonneg _]
  calc (G.indepNum : ℝ)
      ≤ (Fintype.card V : ℝ) * (G.largestLapEigenvalue - G.minDegree) /
          G.largestLapEigenvalue := hbound
    _ = (Fintype.card V : ℝ) *
          ((G.largestLapEigenvalue - G.minDegree) / G.largestLapEigenvalue) := by
        ring
    _ ≤ (Fintype.card V : ℝ) * ((M - G.minDegree) / M) :=
        mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) * (M - G.minDegree) / M := by ring

end GodsilNewman

/-! ### 4. Maximum Normalized Laplacian Eigenvalue and Harant–Richter Bound -/

section HarantRichter

variable {V : Type*} [Fintype V]

/-- The maximum eigenvalue of Fan Chung's normalized Laplacian `G.normLapMatrix` on a finite
vertex type `V` (evaluating to `0` when `V` is empty). -/
noncomputable def maxNormLapEigenvalue (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  if h : 0 < Fintype.card V then
    G.isHermitian_normLapMatrix.eigenvalues₀ ⟨0, h⟩
  else 0

/-- Definitional unfolding of `SimpleGraph.maxNormLapEigenvalue`. -/
theorem maxNormLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxNormLapEigenvalue =
      if h : 0 < Fintype.card V then
        G.isHermitian_normLapMatrix.eigenvalues₀ ⟨0, h⟩
      else 0 := by
  unfold maxNormLapEigenvalue
  congr!

/-- On an empty vertex type, `SimpleGraph.maxNormLapEigenvalue` equals `0`. -/
theorem maxNormLapEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.maxNormLapEigenvalue = 0 := by
  classical
  rw [maxNormLapEigenvalue_def]
  simp [Fintype.card_eq_zero]

/-- The maximum normalized Laplacian eigenvalue is always nonnegative. -/
theorem maxNormLapEigenvalue_nonneg (G : SimpleGraph V) : 0 ≤ G.maxNormLapEigenvalue := by
  classical
  rw [maxNormLapEigenvalue_def]
  split_ifs with h
  · exact G.eigenvalues₀_normLapMatrix_nonneg ⟨0, h⟩
  · exact le_rfl

/-- The maximum normalized Laplacian eigenvalue is always at most `2`. -/
theorem maxNormLapEigenvalue_le_two (G : SimpleGraph V) : G.maxNormLapEigenvalue ≤ 2 := by
  classical
  rw [maxNormLapEigenvalue_def]
  split_ifs with h
  · exact G.eigenvalues₀_normLapMatrix_le_two ⟨0, h⟩
  · norm_num

/-- Rayleigh upper bound for the normalized graph Laplacian: for every `y : V → ℝ`,
`y ⬝ᵥ (G.normLapMatrix *ᵥ y) ≤ G.maxNormLapEigenvalue * (y ⬝ᵥ y)`. -/
theorem dotProduct_normLapMatrix_mulVec_le_maxNormLapEigenvalue [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    y ⬝ᵥ (G.normLapMatrix *ᵥ y) ≤ G.maxNormLapEigenvalue * (y ⬝ᵥ y) := by
  by_cases hne : Nonempty V
  · rw [maxNormLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]
    exact dotProduct_mulVec_le_eigenvalues₀_zero G.isSymm_normLapMatrix y
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [dotProduct, maxNormLapEigenvalue_isEmpty]

private lemma nonempty_of_minDegree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 0 < G.minDegree) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : G.minDegree = 0 := by
    have hle := G.minDegree_le_maxDegree
    rw [G.maxDegree_of_subsingleton] at hle
    omega
  omega

/-- When `0 < G.minDegree`, every vertex is non-isolated, so the normalized Laplacian has trace
`|V|` and maximum eigenvalue at least `1`. -/
theorem one_le_maxNormLapEigenvalue_of_minDegree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 0 < G.minDegree) : 1 ≤ G.maxNormLapEigenvalue := by
  classical
  have : Nonempty V := nonempty_of_minDegree_pos hδ
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ hδ.trans_le (G.minDegree_le_degree v)
  let hH := G.isHermitian_normLapMatrix
  have htr : G.normLapMatrix.trace = (Fintype.card V : ℝ) := by
    rw [G.trace_normLapMatrix]
    have hsum : (∑ v : V, if G.degree v = 0 then (0 : ℝ) else 1) = ∑ _v : V, (1 : ℝ) :=
      Finset.sum_congr rfl fun v _ ↦ by simp [(hdeg_pos v).ne']
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have htr_eig : (Fintype.card V : ℝ) = ∑ i : V, hH.eigenvalues i := by
    rw [← htr]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues
  have hle_sum : ∑ i : V, hH.eigenvalues i ≤ (Fintype.card V : ℝ) * G.maxNormLapEigenvalue := by
    rw [maxNormLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos)]
    calc ∑ i : V, hH.eigenvalues i
        ≤ ∑ _i : V, hH.eigenvalues₀ ⟨0, hpos⟩ :=
          Finset.sum_le_sum fun i _ ↦ hH.eigenvalues₀_antitone (Nat.zero_le _)
      _ = (Fintype.card V : ℝ) * hH.eigenvalues₀ ⟨0, hpos⟩ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hpos
  nlinarith

/-- **Harant–Richter normalized Laplacian ratio bound**: for every finite simple graph `G` with
positive minimum degree `0 < G.minDegree`, `0 < G.maxNormLapEigenvalue` and
`(G.indepNum : ℝ) ≤ (2 * |E| / δ) * ((λ_max(ℒ) - 1) / λ_max(ℒ))`. -/
theorem indepNum_le_harant_richter_bound {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) :
    0 < G.maxNormLapEigenvalue ∧
      (G.indepNum : ℝ) ≤
        (2 * (G.edgeFinset.card : ℝ) / (G.minDegree : ℝ)) *
          ((G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue) := by
  classical
  have hmax_ge : 1 ≤ G.maxNormLapEigenvalue := one_le_maxNormLapEigenvalue_of_minDegree_pos hδ
  have hmax_pos : 0 < G.maxNormLapEigenvalue := zero_lt_one.trans_le hmax_ge
  refine ⟨hmax_pos, ?_⟩
  have : Nonempty V := nonempty_of_minDegree_pos hδ
  have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hS_pos : 0 < S.card := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : 1 ≤ S.card := by simpa [hS.card_eq] using hsing.card_le_indepNum
    omega
  let volS : ℝ := ∑ u ∈ S, (G.degree u : ℝ)
  let m2 : ℝ := 2 * (G.edgeFinset.card : ℝ)
  have hm2_eq : m2 = ∑ u : V, (G.degree u : ℝ) := by
    have hnat : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    dsimp [m2]
    exact_mod_cast hnat.symm
  have hvolS_ge : (S.card : ℝ) * (G.minDegree : ℝ) ≤ volS := by
    have hnat : S.card * G.minDegree ≤ ∑ u ∈ S, G.degree u := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u
    dsimp [volS]
    exact_mod_cast hnat
  have hvolS_pos : 0 < volS :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hS_pos) hδ_pos) hvolS_ge
  have hvolS_le_m2 : volS ≤ m2 := by
    rw [hm2_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
      Nat.cast_nonneg _
  have hm2_pos : 0 < m2 := hvolS_pos.trans_le hvolS_le_m2
  let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let f : V → ℝ := G.sqrtDegMatrix *ᵥ x
  let v₀ : V → ℝ := fun u ↦ Real.sqrt (G.degree u)
  let c : ℝ := volS / m2
  let y : V → ℝ := fun u ↦ f u - c * v₀ u
  have hv₀_dot : v₀ ⬝ᵥ v₀ = m2 := by
    rw [hm2_eq]
    simp only [dotProduct, v₀]
    exact Finset.sum_congr rfl fun u _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hf_dot : f ⬝ᵥ f = volS := by
    have hpt : ∀ u : V, f u * f u = if u ∈ S then (G.degree u : ℝ) else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp [f, x, hu, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [f, x, hu]
    simp only [dotProduct]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hfv₀_dot : f ⬝ᵥ v₀ = volS := by
    have hpt : ∀ u : V, f u * v₀ u = if u ∈ S then (G.degree u : ℝ) else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp [f, x, v₀, hu, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [f, x, v₀, hu]
    simp only [dotProduct]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hyy : y ⬝ᵥ y = volS * (m2 - volS) / m2 := by
    have hy_vec : y = f - c • v₀ := funext fun _ ↦ rfl
    have hv₀f_dot : v₀ ⬝ᵥ f = volS := by rw [dotProduct_comm, hfv₀_dot]
    rw [hy_vec, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hf_dot, hfv₀_dot, hv₀f_dot, hv₀_dot]
    dsimp [c]
    field_simp [hm2_pos.ne']
    ring
  have hyLy : y ⬝ᵥ (G.normLapMatrix *ᵥ y) = volS := by
    have hy_vec : y = f - c • v₀ := funext fun _ ↦ rfl
    have hNv₀ : G.normLapMatrix *ᵥ v₀ = 0 := G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    have hv₀Nf : v₀ ⬝ᵥ (G.normLapMatrix *ᵥ f) = 0 := by
      rw [← G.isSymm_normLapMatrix.dotProduct_mulVec_comm, hNv₀, dotProduct_zero]
    rw [hy_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, hNv₀, smul_zero, sub_zero, sub_dotProduct,
      smul_dotProduct, smul_eq_mul, hv₀Nf, mul_zero, sub_zero]
    rw [show f = G.sqrtDegMatrix *ᵥ x from rfl, G.dotProduct_normLapMatrix_mulVec_sqrtDeg]
    exact dotProduct_lapMatrix_mulVec_indepSet G hS.isIndepSet
  have hray := G.dotProduct_normLapMatrix_mulVec_le_maxNormLapEigenvalue y
  rw [hyLy, hyy] at hray
  have hvol_le : volS ≤ m2 * ((G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue) := by
    have hmul : volS * m2 ≤ volS * (G.maxNormLapEigenvalue * (m2 - volS)) := by
      have h1 := mul_le_mul_of_nonneg_right hray hm2_pos.le
      have hcancel : G.maxNormLapEigenvalue * (volS * (m2 - volS) / m2) * m2 =
          volS * (G.maxNormLapEigenvalue * (m2 - volS)) := by
        field_simp [hm2_pos.ne']
      linarith
    have h2 : m2 ≤ G.maxNormLapEigenvalue * (m2 - volS) := le_of_mul_le_mul_left hmul hvolS_pos
    rw [← mul_div_assoc, le_div_iff₀ hmax_pos]
    linarith
  have hk_eq : (G.indepNum : ℝ) = (S.card : ℝ) := by exact_mod_cast hS.card_eq.symm
  rw [hk_eq]
  calc (S.card : ℝ)
      ≤ volS / (G.minDegree : ℝ) := (le_div_iff₀ hδ_pos).mpr hvolS_ge
    _ ≤ (m2 * ((G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue)) / (G.minDegree : ℝ) :=
        div_le_div_of_nonneg_right hvol_le hδ_pos.le
    _ = (2 * (G.edgeFinset.card : ℝ) / (G.minDegree : ℝ)) *
          ((G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue) := by
        dsimp [m2]; ring

/-- **Monotone outward-rounding certificate for Harant–Richter's bound**: if `0 < G.minDegree`
and `G.maxNormLapEigenvalue ≤ S`, then
`(G.indepNum : ℝ) ≤ (2 * |E| / δ) * ((S - 1) / S)`. -/
theorem indepNum_le_harant_richter_bound_of_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) {S : ℝ}
    (hS : G.maxNormLapEigenvalue ≤ S) :
    (G.indepNum : ℝ) ≤
      (2 * (G.edgeFinset.card : ℝ) / (G.minDegree : ℝ)) * ((S - 1) / S) := by
  obtain ⟨hmax_pos, hbound⟩ := G.indepNum_le_harant_richter_bound hδ
  have hS_pos : 0 < S := hmax_pos.trans_le hS
  have hfrac : (G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue ≤ (S - 1) / S := by
    rw [div_le_div_iff₀ hmax_pos hS_pos]
    linarith
  have hcoef_nn : 0 ≤ 2 * (G.edgeFinset.card : ℝ) / (G.minDegree : ℝ) := by positivity
  exact hbound.trans (mul_le_mul_of_nonneg_left hfrac hcoef_nn)

end HarantRichter

/-! ### 5. Isolated-Vertex Decomposition -/

section IsolatedDecomposition

variable {V : Type*}

/-- The finset of isolated vertices (`G.degree v = 0`) of a finite simple graph `G`. -/
def isolatedVertices [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = 0

/-- Definitional unfolding of `SimpleGraph.isolatedVertices`. -/
theorem isolatedVertices_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.isolatedVertices = Finset.univ.filter fun v ↦ G.degree v = 0 :=
  rfl

/-- Membership characterization for `SimpleGraph.isolatedVertices`. -/
@[simp, grind =]
theorem mem_isolatedVertices_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ G.isolatedVertices ↔ G.degree v = 0 := by
  simp [isolatedVertices_def]

/-- **Isolated-vertex decomposition of `SimpleGraph.indepNum`**: every maximum independent set
contains all isolated vertices together with a maximum independent set of the induced subgraph on
`G.support`, so
`G.indepNum = G.isolatedVertices.card + (G.induce G.support).indepNum`.
-/
theorem indepNum_eq_card_isolated_add_indepNum_induce_support [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum = G.isolatedVertices.card + (G.induce G.support).indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    let S₁ : Finset V := S.filter fun v ↦ G.degree v = 0
    let S₂ : Finset V := S.filter fun v ↦ G.degree v ≠ 0
    have hpart : S₁.card + S₂.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun v ↦ G.degree v = 0)
    have hS₁ : S₁.card ≤ G.isolatedVertices.card := by
      refine Finset.card_le_card fun v hv ↦ ?_
      simp only [S₁, Finset.mem_filter] at hv
      exact mem_isolatedVertices_iff.mpr hv.2
    let T : Finset G.support := S₂.subtype (· ∈ G.support)
    have hT_card : T.card = S₂.card := by
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr]
      intro v hv
      simp only [S₂, Finset.mem_filter] at hv
      exact (G.degree_pos_iff_mem_support v).mp (Nat.pos_of_ne_zero hv.2)
    have hT_ind : (G.induce G.support).IsIndepSet (T : Set G.support) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, T, Finset.mem_subtype, S₂, Finset.mem_filter] at hu hv
      exact hS.isIndepSet hu.1 hv.1 (fun h ↦ huv (Subtype.ext h)) hadj
    have hS₂ : S₂.card ≤ (G.induce G.support).indepNum :=
      hT_card ▸ hT_ind.card_le_indepNum
    rw [← hS.card_eq, ← hpart]
    exact Nat.add_le_add hS₁ hS₂
  · obtain ⟨T, hT⟩ := (G.induce G.support).exists_isNIndepSet_indepNum
    let T' : Finset V := T.map (Function.Embedding.subtype (· ∈ G.support))
    have hdisj : Disjoint G.isolatedVertices T' := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [T', Finset.mem_map, Function.Embedding.subtype_apply, Subtype.exists] at hv2
      rcases hv2 with ⟨_, hmem, _, rfl⟩
      exact ((G.degree_pos_iff_mem_support _).mpr hmem).ne' (mem_isolatedVertices_iff.mp hv1)
    let S : Finset V := G.isolatedVertices ∪ T'
    have hS_ind : G.IsIndepSet (S : Set V) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S] at hu hv
      have hu_deg : G.degree u ≠ 0 :=
        ((G.degree_pos_iff_mem_support u).mpr hadj.mem_support_left).ne'
      have hv_deg : G.degree v ≠ 0 :=
        ((G.degree_pos_iff_mem_support v).mpr hadj.mem_support_right).ne'
      have huT : u ∈ T' := hu.resolve_left fun h ↦ hu_deg (mem_isolatedVertices_iff.mp h)
      have hvT : v ∈ T' := hv.resolve_left fun h ↦ hv_deg (mem_isolatedVertices_iff.mp h)
      simp only [T', Finset.mem_map, Function.Embedding.subtype_apply, Subtype.exists] at huT hvT
      rcases huT with ⟨u', hu_mem, huT, rfl⟩
      rcases hvT with ⟨v', hv_mem, hvT, rfl⟩
      exact hT.isIndepSet huT hvT (fun h ↦ huv (congrArg Subtype.val h)) hadj
    have hS_card : S.card = G.isolatedVertices.card + (G.induce G.support).indepNum := by
      rw [Finset.card_union_of_disjoint hdisj]
      simp [T', hT.card_eq]
    exact hS_card ▸ hS_ind.card_le_indepNum

/-- If `G ≠ ⊥`, the induced subgraph `G.induce G.support` on the non-isolated vertices
has strictly positive minimum degree. -/
theorem minDegree_induce_support_pos_of_ne_bot [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    0 < (G.induce G.support).minDegree := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
  have : Nonempty G.support := ⟨⟨u, huv.mem_support_left⟩⟩
  obtain ⟨w, hw⟩ := (G.induce G.support).exists_minimal_degree_vertex
  rw [hw, G.degree_induce_support]
  exact (G.degree_pos_iff_mem_support w.val).mpr w.property

/-- If `G ≠ ⊥`, the induced subgraph `G.induce G.support` is also non-edgeless. -/
theorem induce_support_ne_bot_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.induce G.support ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG
  intro hbot
  have hadj : (G.induce G.support).Adj ⟨u, huv.mem_support_left⟩ ⟨v, huv.mem_support_right⟩ := huv
  rw [hbot] at hadj
  exact hadj

end IsolatedDecomposition

/-! ### 6. Concrete Witnesses and Tight Evaluations on `Fin 3` -/

section ConcreteWitnesses

open Polynomial

private lemma indepNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    exact hS.isIndepSet ha hb hab (by simp [hab])
  · have hsing : (⊤ : SimpleGraph (Fin 3)).IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
      simp
    simpa using hsing.card_le_indepNum

private lemma eigenvalues₀_fin_three_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b)
    (hchar : A.charpoly = (X - C a) * (X - C b) * (X - C c)) :
    ∀ i : Fin 3, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) = ![a, b, c] i := by
  have hroots : A.charpoly.roots = (([a, b, c] : List ℝ) : Multiset ℝ) := by
    rw [hchar,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.singleton_add]
    rfl
  have h := hA.sort_roots_charpoly_eq_eigenvalues₀
  simp only [hroots, Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real] at h
  rw [Multiset.coe_sort, List.mergeSort_eq_self _ (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hab, hbc.trans hab⟩, hbc, fun _ h ↦ h.elim⟩)] at h
  intro i
  have hi := congrArg (·[i.val]!) h.symm
  fin_cases i <;> simpa using hi

private lemma charpoly_top_fin_three_adj :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (X - C (2 : ℝ)) * (X - C (-1 : ℝ)) * (X - C (-1 : ℝ)) := by
  have hA : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ =
      Matrix.of ![![(0 : ℝ), 1, 1], ![1, 0, 1], ![1, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply]
  rw [hA, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_one, map_zero,
    map_ofNat]
  ring

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, the adjacency inertia bound evaluates tightly to
`1 = K₃.indepNum`. -/
theorem adjInertiaBound_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).adjInertiaBound = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  have hind : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := indepNum_top_fin_three
  have hA := ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix (α := ℝ)).isHermitian
  have he := eigenvalues₀_fin_three_eq hA (by norm_num) (by norm_num) charpoly_top_fin_three_adj
  classical
  have hcard : hA.minInertiaCount = 1 := by
    rw [Matrix.IsHermitian.minInertiaCount_def]
    have hpos : #{i : Fin 3 | 0 ≤ hA.eigenvalues i} = 1 := by
      rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 ≤ x),
        Finset.card_filter, ← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm]
      change ∑ i : Fin 3,
          (if 0 ≤ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) then 1 else 0) = 1
      simp only [he, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hneg : #{i : Fin 3 | hA.eigenvalues i ≤ 0} = 2 := by
      rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x ≤ 0),
        Finset.card_filter, ← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm]
      change ∑ i : Fin 3,
          (if hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) ≤ 0 then 1 else 0) = 2
      simp only [he, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hpos, hneg]
    decide
  rw [(⊤ : SimpleGraph (Fin 3)).adjInertiaBound_def]
  exact ⟨hcard, hind⟩

private lemma charpoly_top_fin_three_lap :
    ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ).charpoly =
      (X - C (3 : ℝ)) * (X - C (3 : ℝ)) * (X - C (0 : ℝ)) := by
  have hdeg : ∀ i : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree i = 2 :=
    fun i ↦ IsRegularOfDegree.top.degree_eq i
  have hL : (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ =
      Matrix.of ![![(2 : ℝ), -1, -1], ![-1, 2, -1], ![-1, -1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lapMatrix, degMatrix, hdeg]
  rw [hL, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_one, map_zero,
    map_ofNat]
  ring

private lemma charpoly_top_fin_three_normLap :
    ((⊤ : SimpleGraph (Fin 3)).normLapMatrix).charpoly =
      (X - C (3 / 2 : ℝ)) * (X - C (3 / 2 : ℝ)) * (X - C (0 : ℝ)) := by
  have hdeg : ∀ i : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree i = 2 :=
    fun i ↦ IsRegularOfDegree.top.degree_eq i
  have hN : (⊤ : SimpleGraph (Fin 3)).normLapMatrix =
      Matrix.of ![![(1 : ℝ), -(2 : ℝ)⁻¹, -(2 : ℝ)⁻¹], ![-(2 : ℝ)⁻¹, 1, -(2 : ℝ)⁻¹],
        ![-(2 : ℝ)⁻¹, -(2 : ℝ)⁻¹, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hdeg]
  rw [hN, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_one, map_zero]
  have h2 : (2 : ℝ[X]) * C (1 / 2 : ℝ) = 1 := by
    rw [← C_ofNat 2, ← C_mul]
    norm_num
  have h32 : C (3 / 2 : ℝ) = (3 : ℝ[X]) * C (1 / 2 : ℝ) := by
    rw [← C_ofNat 3, ← C_mul]
    norm_num
  apply mul_left_cancel₀ (by norm_num : (8 : ℝ[X]) ≠ 0)
  rw [h32, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  calc (8 : ℝ[X]) * _
      = 8 * X ^ 3 - 24 * X ^ 2 + 24 * X - 8 - 6 * X * (2 * C (1 / 2 : ℝ)) ^ 2 +
          6 * (2 * C (1 / 2 : ℝ)) ^ 2 + 2 * (2 * C (1 / 2 : ℝ)) ^ 3 := by ring
    _ = 8 * X ^ 3 - 24 * X ^ 2 + 18 * X := by rw [h2]; ring
    _ = 8 * X ^ 3 - 24 * X ^ 2 * (2 * C (1 / 2 : ℝ)) +
          18 * X * (2 * C (1 / 2 : ℝ)) ^ 2 := by rw [h2]; ring
    _ = 8 * ((X - 3 * C (1 / 2 : ℝ)) * (X - 3 * C (1 / 2 : ℝ)) * X) := by ring

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, `minDegree = 2`, `largestLapEigenvalue = 3`,
`maxNormLapEigenvalue = 3 / 2`, and both the Godsil–Newman and Harant–Richter ratio bounds evaluate
tightly to `1 = K₃.indepNum`. -/
theorem godsil_newman_and_harant_richter_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.minDegree = 2 ∧
      G.largestLapEigenvalue = 3 ∧
      G.maxNormLapEigenvalue = 3 / 2 ∧
      (Fintype.card (Fin 3) : ℝ) * (G.largestLapEigenvalue - G.minDegree) /
          G.largestLapEigenvalue = (G.indepNum : ℝ) ∧
      (2 * (G.edgeFinset.card : ℝ) / (G.minDegree : ℝ)) *
          ((G.maxNormLapEigenvalue - 1) / G.maxNormLapEigenvalue) = (G.indepNum : ℝ) := by
  intro G
  have hmin : G.minDegree = 2 := by simp [G, minDegree_top]
  have hind : G.indepNum = 1 := indepNum_top_fin_three
  have hLmax : G.largestLapEigenvalue = 3 := by
    have hL := eigenvalues₀_fin_three_eq (G.isHermitian_lapMatrix ℝ)
      (by norm_num) (by norm_num) charpoly_top_fin_three_lap
    rw [G.largestLapEigenvalue_def, G.lapEigenvalues_def]
    exact hL 0
  have hNmax : G.maxNormLapEigenvalue = 3 / 2 := by
    have hN := eigenvalues₀_fin_three_eq G.isHermitian_normLapMatrix
      (by norm_num) (by norm_num) charpoly_top_fin_three_normLap
    rw [G.maxNormLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]
    exact hN 0
  have hedge : G.edgeFinset.card = 3 := by
    have hsum : ∑ v : Fin 3, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hreg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ IsRegularOfDegree.top.degree_eq v
    simp [hreg] at hsum
    omega
  refine ⟨hmin, hLmax, hNmax, ?_, ?_⟩
  · rw [hLmax, hmin, hind]; norm_num
  · rw [hNmax, hmin, hedge, hind]; norm_num

/-- Non-vacuity and sharpness witness for isolated-vertex decomposition and `G ≠ ⊥` Haemers
extension on `Fin 3`: the single-edge graph `K₂ ⊔ K₁` has `G ≠ ⊥`, `G.minDegree = 0` (so
positive-minimum-degree bounds do not apply directly), `G.isolatedVertices = {2}`, positive minimum
degree `(G.induce G.support).minDegree = 1`, `G.indepNum = 2`, and `G.adjInertiaBound = 2`.
-/
theorem isolated_decomposition_fin_three_witness :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    G ≠ ⊥ ∧ G.minDegree = 0 ∧ G.isolatedVertices = {2} ∧
      0 < (G.induce G.support).minDegree ∧
      G.indepNum = 2 ∧ G.adjInertiaBound = 2 := by
  classical
  intro G
  have hadj : ∀ i j : Fin 3, G.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    intro i j
    simp only [G, SimpleGraph.fromRel_adj, ne_eq]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩) (fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨by decide, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hne_bot : G ≠ ⊥ := by
    intro h0
    have h01 : G.Adj 0 1 := (hadj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [h0] at h01
    exact h01
  have hdeg0 : G.degree 0 = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset 0 = {1} := by
      ext x; fin_cases x <;> simp [G.mem_neighborFinset, hadj]
    simp [hnf]
  have hdeg1 : G.degree 1 = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset 1 = {0} := by
      ext x; fin_cases x <;> simp [G.mem_neighborFinset, hadj]
    simp [hnf]
  have hdeg2 : G.degree 2 = 0 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset 2 = ∅ := by
      ext x; fin_cases x <;> simp [G.mem_neighborFinset, hadj]
    simp [hnf]
  have hiso : G.isolatedVertices = {2} := by
    ext x
    rw [mem_isolatedVertices_iff]
    fin_cases x <;> simp [hdeg0, hdeg1, hdeg2]
  have hmin0 : G.minDegree = 0 := by
    rw [minDegree_eq_zero_iff]
    exact ⟨2, by rw [← G.degree_eq_zero]; exact hdeg2⟩
  have hsub_pos : 0 < (G.induce G.support).minDegree :=
    minDegree_induce_support_pos_of_ne_bot hne_bot
  have hchar : (G.adjMatrix ℝ).charpoly =
      (X - C (1 : ℝ)) * (X - C (0 : ℝ)) * (X - C (-1 : ℝ)) := by
    have hA : G.adjMatrix ℝ = Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply, hadj]
    rw [hA, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_one, map_zero]
    ring
  have hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have he := eigenvalues₀_fin_three_eq hA (by norm_num) (by norm_num) hchar
  have hinertia : G.adjInertiaBound = 2 := by
    rw [G.adjInertiaBound_def, Matrix.IsHermitian.minInertiaCount_def]
    have hpos : #{i : Fin 3 | 0 ≤ hA.eigenvalues i} = 2 := by
      rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 ≤ x),
        Finset.card_filter, ← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm]
      change ∑ i : Fin 3,
          (if 0 ≤ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) then 1 else 0) = 2
      simp only [he, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hneg : #{i : Fin 3 | hA.eigenvalues i ≤ 0} = 2 := by
      rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x ≤ 0),
        Finset.card_filter, ← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm]
      change ∑ i : Fin 3,
          (if hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) ≤ 0 then 1 else 0) = 2
      simp only [he, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hpos, hneg]
    decide
  have hind : G.indepNum = 2 := by
    apply le_antisymm
    · exact hinertia ▸ G.indepNum_le_adjInertiaBound
    · have h02 : G.IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro x hx y hy hne hadj_xy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hadj] at hne hadj_xy
      simpa using h02.card_le_indepNum
  exact ⟨hne_bot, hmin0, hiso, hsub_pos, hind, hinertia⟩

end ConcreteWitnesses

end SimpleGraph
