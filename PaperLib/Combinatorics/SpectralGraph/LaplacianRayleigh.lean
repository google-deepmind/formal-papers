/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Laplacian Rayleigh Bounds, Centering Projections, Vector Laplacians, and Cycle Spectra

This module develops spectral Rayleigh bounds and matrix-algebraic infrastructure for combinatorial
graph Laplacians `SimpleGraph.lapMatrix` on finite simple graphs, building on
`Mathlib.Combinatorics.SimpleGraph.LapMatrix`,
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues` (`SimpleGraph.lapEigenvalues`,
`SimpleGraph.largestLapEigenvalue`, `SimpleGraph.algebraicConnectivity`),
`PaperLib.Combinatorics.SpectralGraph.BoxProduct`, and
`PaperLib.Combinatorics.Optimization.IncidenceMatrix`:

1. **Laplacian spectral bounds**: eigenvector upper bound, $a(G) \le \nu_1(G)$, degree bound
   $\nu_1(G) \le 2 d$, Rayleigh sandwich, and spectral norm bounds for $L$ and $a I + b L$ over
   `TauCeti`'s canonical `SimpleGraph.largestLapEigenvalue` and `SimpleGraph.algebraicConnectivity`.
2. **Centering projection**: `Matrix.centeringProj V` ($M = I - \frac{1}{|V|} J$), symmetry,
   idempotence, zero-sum projection, compatibility with `G.lapMatrix ℝ` and `D.incMatrix ℝ`
   (reusing `SimpleGraph.exists_isOrientationOf`), and quadratic/Euclidean contractions.
3. **Vector Laplacian & pathwise bounds**: `SimpleGraph.vecLap`, coordinate identification with
   `G.lapMatrix ℝ`, Kronecker-lifted Rayleigh bounds on `EuclideanSpace ℝ ι`, and connected
   pathwise pair-difference and mean-zero inner-product bounds.
4. **Cycle graph Laplacian spectrum (`m ≥ 3`)**: real Fourier eigenbasis,
   $a(C_m) = 2 - 2\cos(2\pi / m)$, $\nu_1(C_m) \le 4$ (equality for even $m$),
   $C_{10}$ evaluation, and `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

- **Laplacian spectral bounds**:
  `SimpleGraph.le_largestLapEigenvalue_of_eigenvector`,
  `SimpleGraph.algebraicConnectivity_le_largestLapEigenvalue`,
  `SimpleGraph.largestLapEigenvalue_le_two_mul_of_forall_degree_le`,
  `SimpleGraph.lapMatrix_rayleigh_sandwich`,
  `SimpleGraph.Connected.lapMatrix_rayleigh_sandwich`,
  `SimpleGraph.sum_sq_lapMatrix_mulVec_le_mul_dotProduct`,
  `SimpleGraph.sum_sq_lapMatrix_mulVec_le`,
  `SimpleGraph.sum_sq_affine_lapMatrix_le_of_mul_nonpos`, `SimpleGraph.sum_sq_affine_lapMatrix_le`.
- **Centering projection**: `Matrix.centeringProj`, `Matrix.centeringProj_def`,
  `Matrix.centeringProj_apply`, `Matrix.isSymm_centeringProj`, `Matrix.isHermitian_centeringProj`,
  `Matrix.centeringProj_mulVec_apply`, `Matrix.centeringProj_mul_centeringProj`,
  `Matrix.centeringProj_mulVec_one`, `Matrix.sum_centeringProj_mulVec`,
  `Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero`,
  `Matrix.dotProduct_centeringProj_mulVec_eq_self`, `Matrix.dotProduct_centeringProj_mulVec_le`,
  `Matrix.sum_sq_centeringProj_mulVec_le`, `SimpleGraph.centeringProj_mul_lapMatrix`,
  `SimpleGraph.lapMatrix_mul_centeringProj`, `Digraph.centeringProj_mul_incMatrix`.
- **Vector Laplacian & pathwise bounds**: `SimpleGraph.vecLap`, `SimpleGraph.vecLap_def`,
  `SimpleGraph.vecLap_apply`, `SimpleGraph.vecLap_apply_coord`, `SimpleGraph.sum_vecLap_eq_zero`,
  `SimpleGraph.vecLap_sub_const`, `SimpleGraph.vecLap_sub_mean`,
  `SimpleGraph.sum_inner_vecLap_ge_algebraicConnectivity`,
  `SimpleGraph.sum_inner_vecLap_le_largestLapEigenvalue`,
  `SimpleGraph.Connected.sum_norm_sub_le_neighbor_sum`,
  `SimpleGraph.Connected.abs_sum_inner_le_neighbor_sum`.
- **Cycle Laplacian spectrum & witnesses**:
  `SimpleGraph.algebraicConnectivity_cycleGraph`, `SimpleGraph.largestLapEigenvalue_cycleGraph_le`,
  `SimpleGraph.largestLapEigenvalue_cycleGraph_of_even`,
  `SimpleGraph.algebraicConnectivity_cycleGraph_ten`,
  `SimpleGraph.largestLapEigenvalue_cycleGraph_ten`,
  `SimpleGraph.largestLapEigenvalue_top_fin_two`, `SimpleGraph.largestLapEigenvalue_bot_fin_two`,
  `SimpleGraph.lapEigenvalues_top_fin_two_one`, `SimpleGraph.lapEigenvalues_top_fin_two_zero`,
  `SimpleGraph.lapEigenvalues_bot_fin_two_zero`, `Matrix.centeringProj_fin_two_ne_zero`,
  `Matrix.centeringProj_fin_two_ne_one`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

/-! ### 1. Laplacian Eigenvalue and Spectral Norm Bounds -/

namespace SimpleGraph

section LargestLapEigenvalue

variable {V : Type*} [Fintype V]

private lemma spectral_affine_lapMatrix_expansion [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℝ) (y : V → ℝ) :
    let hH := G.isHermitian_lapMatrix ℝ
    let q := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (∑ v : V, y v ^ 2 = ∑ i : V, (q.repr x i) ^ 2) ∧
      (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2) ∧
      (∑ v : V, (a * y v + b * (G.lapMatrix ℝ *ᵥ y) v) ^ 2 =
        ∑ i : V, (a + b * hH.eigenvalues i) ^ 2 * (q.repr x i) ^ 2) := by
  intro hH q x
  have hnorm_x : ∑ v : V, y v ^ 2 = ∑ i : V, (q.repr x i) ^ 2 := by
    calc ∑ v : V, y v ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq_abs]
      _ = ‖q.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : V, (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrepr_L : ∀ i : V,
      q.repr (WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y)) i = hH.eigenvalues i * q.repr x i := fun i ↦ by
    rw [q.repr_apply_apply, q.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
    calc y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = ⟪x, WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y)⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪q.repr x, q.repr (WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y))⟫_ℝ :=
            (q.repr.inner_map_map _ _).symm
      _ = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_L]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have haff :
      ∑ v : V, (a * y v + b * (G.lapMatrix ℝ *ᵥ y) v) ^ 2 =
        ∑ i : V, (a + b * hH.eigenvalues i) ^ 2 * (q.repr x i) ^ 2 := by
    let w : EuclideanSpace ℝ V := a • x + b • WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y)
    have hw_sq : ∑ v : V, (a * y v + b * (G.lapMatrix ℝ *ᵥ y) v) ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [w, x, Real.norm_eq_abs, sq_abs]
    rw [hw_sq, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, w, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hrepr_L]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm_x, hquad, haff⟩

private lemma eigenvalues_lapMatrix_mem_Icc [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ G.largestLapEigenvalue := by
  let hH := G.isHermitian_lapMatrix ℝ
  let j : Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm i
  have hEq : hH.eigenvalues i = G.lapEigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, lapEigenvalues_def, j]
  rw [hEq]
  exact ⟨G.lapEigenvalues_nonneg j, G.lapEigenvalues_le_largestLapEigenvalue j⟩

/-- Any eigenvalue `μ` of `G.lapMatrix ℝ` with a nonzero eigenvector is bounded above by
`G.largestLapEigenvalue`. -/
theorem le_largestLapEigenvalue_of_eigenvector [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ} (hu : u ≠ 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    μ ≤ G.largestLapEigenvalue := by
  have hpos : 0 < u ⬝ᵥ u := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu
    have hsum : 0 < ∑ v : V, u v ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
    simpa [dotProduct, sq] using hsum
  have hle := G.dotProduct_mulVec_lapMatrix_le u
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- On any nontrivial finite vertex set, the algebraic connectivity is at most the largest
Laplacian eigenvalue. -/
theorem algebraicConnectivity_le_largestLapEigenvalue [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤ G.largestLapEigenvalue := by
  rw [G.algebraicConnectivity_of_two_le Fintype.one_lt_card]
  exact G.lapEigenvalues_le_largestLapEigenvalue _

/-- Maximum-degree upper bound: if every vertex of `G` has degree at most `d`, then
`G.largestLapEigenvalue ≤ 2 * d`. -/
theorem largestLapEigenvalue_le_two_mul_of_forall_degree_le [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    G.largestLapEigenvalue ≤ 2 * (d : ℝ) := by
  rw [G.largestLapEigenvalue_def]
  refine (G.lapEigenvalues_le_two_mul_maxDegree _).trans ?_
  gcongr
  exact_mod_cast G.maxDegree_le_of_forall_degree_le d hd

/-- Mean-zero Laplacian Rayleigh sandwich: for any finite simple graph `G` on a nonempty vertex
type and any mean-zero vector `y : V → ℝ` (`∑ v, y v = 0`),
`G.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)` and
`y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ G.largestLapEigenvalue * (y ⬝ᵥ y)`. -/
theorem lapMatrix_rayleigh_sandwich [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    G.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ∧
      y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ G.largestLapEigenvalue * (y ⬝ᵥ y) := by
  refine ⟨?_, G.dotProduct_mulVec_lapMatrix_le y⟩
  have hsq : y ⬝ᵥ y = ∑ v : V, y v ^ 2 := by simp [dotProduct, sq]
  rw [hsq]
  exact algebraicConnectivity_mul_sum_sq_le_lapMatrix G hy

/-- Connected mean-zero Laplacian Rayleigh sandwich on a nontrivial finite vertex set:
`G.algebraicConnectivity` is strictly positive and sandwiches the Rayleigh quotient of every
mean-zero vector `y : V → ℝ` together with `G.largestLapEigenvalue`. -/
theorem Connected.lapMatrix_rayleigh_sandwich [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    0 < G.algebraicConnectivity ∧
      G.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ∧
      y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ G.largestLapEigenvalue * (y ⬝ᵥ y) :=
  ⟨(algebraicConnectivity_pos_iff_connected G Fintype.one_lt_card).mpr hG,
    SimpleGraph.lapMatrix_rayleigh_sandwich G hy⟩

/-- Spectral quadratic norm bound for the combinatorial Laplacian:
`∑ v, ((G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤ G.largestLapEigenvalue * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y))`. -/
theorem sum_sq_lapMatrix_mulVec_le_mul_dotProduct [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    ∑ v : V, ((G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤
      G.largestLapEigenvalue * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)) := by
  have ⟨_, hquad, haff⟩ := spectral_affine_lapMatrix_expansion G 0 1 y
  simp only [zero_mul, one_mul, zero_add] at haff
  rw [haff, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨h0, hmax⟩ := eigenvalues_lapMatrix_mem_Icc G i
  have hsq : (G.isHermitian_lapMatrix ℝ).eigenvalues i ^ 2 ≤
      G.largestLapEigenvalue * (G.isHermitian_lapMatrix ℝ).eigenvalues i := by nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Spectral operator-norm bound for the combinatorial Laplacian:
`∑ v, ((G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤ G.largestLapEigenvalue ^ 2 * ∑ v, (y v) ^ 2`. -/
theorem sum_sq_lapMatrix_mulVec_le [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    ∑ v : V, ((G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤ G.largestLapEigenvalue ^ 2 * ∑ v : V, y v ^ 2 := by
  have h1 := sum_sq_lapMatrix_mulVec_le_mul_dotProduct G y
  have h2 := G.dotProduct_mulVec_lapMatrix_le y
  have hsq : y ⬝ᵥ y = ∑ v : V, y v ^ 2 := by simp [dotProduct, sq]
  rw [hsq] at h2
  have hnn : 0 ≤ G.largestLapEigenvalue := G.largestLapEigenvalue_nonneg
  nlinarith

/-- Spectral norm bound for opposite-sign affine combinations `a • I + b • L` (`a * b ≤ 0`):
`∑ v, (a * y v + b * (L *ᵥ y) v) ^ 2 ≤ (a ^ 2 + b ^ 2 * ν₁(G) ^ 2) * ∑ v, y v ^ 2`. -/
theorem sum_sq_affine_lapMatrix_le_of_mul_nonpos [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : ℝ} (hab : a * b ≤ 0) (y : V → ℝ) :
    ∑ v : V, (a * y v + b * (G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤
      (a ^ 2 + b ^ 2 * G.largestLapEigenvalue ^ 2) * ∑ v : V, y v ^ 2 := by
  have ⟨hnorm, _, haff⟩ := spectral_affine_lapMatrix_expansion G a b y
  rw [haff, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨h0, hmax⟩ := eigenvalues_lapMatrix_mem_Icc G i
  have hlam_sq : (G.isHermitian_lapMatrix ℝ).eigenvalues i ^ 2 ≤ G.largestLapEigenvalue ^ 2 :=
    pow_le_pow_left₀ h0 hmax 2
  have hcross : 2 * a * b * (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ 0 := by
    have : 2 * (a * b) * (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h0
    linarith
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg b]) (sq_nonneg _)

/-- General spectral norm bound for affine combinations `a • I + b • L`:
`∑ v, (a * y v + b * (L *ᵥ y) v) ^ 2 ≤ (|a| + |b| * ν₁(G)) ^ 2 * ∑ v, y v ^ 2`. -/
theorem sum_sq_affine_lapMatrix_le [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℝ) (y : V → ℝ) :
    ∑ v : V, (a * y v + b * (G.lapMatrix ℝ *ᵥ y) v) ^ 2 ≤
      (|a| + |b| * G.largestLapEigenvalue) ^ 2 * ∑ v : V, y v ^ 2 := by
  have ⟨hnorm, _, haff⟩ := spectral_affine_lapMatrix_expansion G a b y
  rw [haff, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨h0, hmax⟩ := eigenvalues_lapMatrix_mem_Icc G i
  have habs :
      |a + b * (G.isHermitian_lapMatrix ℝ).eigenvalues i| ≤ |a| + |b| * G.largestLapEigenvalue := by
    calc |a + b * (G.isHermitian_lapMatrix ℝ).eigenvalues i|
          ≤ |a| + |b * (G.isHermitian_lapMatrix ℝ).eigenvalues i| := abs_add_le _ _
      _ = |a| + |b| * (G.isHermitian_lapMatrix ℝ).eigenvalues i := by
            rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |a| + |b| * G.largestLapEigenvalue := by gcongr
  have hcoef :
      (a + b * (G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 ≤
        (|a| + |b| * G.largestLapEigenvalue) ^ 2 := by
    rw [← sq_abs (a + b * (G.isHermitian_lapMatrix ℝ).eigenvalues i)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

end LargestLapEigenvalue

end SimpleGraph

/-! ### 2. Centering Projection Matrix -/

namespace Matrix

section CenteringProj

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The centering orthogonal projection matrix $M = I - \frac{1}{|V|} \mathbf{1}\mathbf{1}^\top$
projecting $\mathbb{R}^V$ orthogonally onto the mean-zero subspace $\{y : \sum_v y_v = 0\}$. -/
noncomputable def centeringProj : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹

/-- Definitional unfolding of `Matrix.centeringProj`. -/
lemma centeringProj_def :
    centeringProj V =
      Matrix.of fun u v ↦ (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := rfl

/-- Entrywise evaluation of `Matrix.centeringProj`. -/
@[simp, grind =]
lemma centeringProj_apply (u v : V) :
    centeringProj V u v = (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := rfl

/-- The centering projection matrix `Matrix.centeringProj V` is symmetric. -/
theorem isSymm_centeringProj : (centeringProj V).IsSymm := by
  ext u v; simp [eq_comm]

/-- The centering projection matrix `Matrix.centeringProj V` is Hermitian. -/
theorem isHermitian_centeringProj : (centeringProj V).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_centeringProj V)

/-- Coordinatewise action of `Matrix.centeringProj V`: subtracts the vertex mean from each entry. -/
theorem centeringProj_mulVec_apply (y : V → ℝ) (u : V) :
    (centeringProj V *ᵥ y) u = y u - (Fintype.card V : ℝ)⁻¹ * ∑ v : V, y v := by
  simp only [mulVec, dotProduct, centeringProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- The centering projection matrix is idempotent: `M * M = M`. -/
theorem centeringProj_mul_centeringProj : centeringProj V * centeringProj V = centeringProj V := by
  ext u v
  have : Nonempty V := ⟨u⟩
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply]
  simp only [centeringProj_apply]
  calc
    ∑ w : V, ((if u = w then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) *
        ((if w = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹)
        = (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ - (Fintype.card V : ℝ)⁻¹ +
            (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) := by
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul,
            one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    _ = (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := by
          field_simp [hne]; ring

/-- The centering projection annihilates the all-ones vector: `M *ᵥ 1 = 0`. -/
theorem centeringProj_mulVec_one : centeringProj V *ᵥ (1 : V → ℝ) = 0 := by
  ext u
  have : Nonempty V := ⟨u⟩
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [centeringProj_mulVec_apply]; simp [hne]

/-- The image of every vector under `Matrix.centeringProj V` has sum `0`. -/
theorem sum_centeringProj_mulVec (y : V → ℝ) : ∑ u : V, (centeringProj V *ᵥ y) u = 0 := by
  by_cases hne : Nonempty V
  · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [centeringProj_mulVec_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hc]; ring
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

/-- `Matrix.centeringProj V` acts as the identity on every mean-zero vector. -/
theorem centeringProj_mulVec_eq_self_of_sum_eq_zero {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    centeringProj V *ᵥ y = y := by
  ext u; rw [centeringProj_mulVec_apply, hy, mul_zero, sub_zero]

/-- On every mean-zero vector `x`, `x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x`. -/
theorem dotProduct_centeringProj_mulVec_eq_self {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    x ⬝ᵥ (centeringProj V *ᵥ x) = x ⬝ᵥ x := by
  rw [centeringProj_mulVec_eq_self_of_sum_eq_zero V hx]

/-- Quadratic contraction of the centering projection: `y ⬝ᵥ (M *ᵥ y) ≤ y ⬝ᵥ y`. -/
theorem dotProduct_centeringProj_mulVec_le (y : V → ℝ) :
    y ⬝ᵥ (centeringProj V *ᵥ y) ≤ y ⬝ᵥ y := by
  have hsub :
      y ⬝ᵥ (centeringProj V *ᵥ y) =
        y ⬝ᵥ y - (Fintype.card V : ℝ)⁻¹ * (∑ v : V, y v) ^ 2 := by
    simp only [dotProduct, centeringProj_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul]; ring
  rw [hsub]
  linarith [show 0 ≤ (Fintype.card V : ℝ)⁻¹ * (∑ v : V, y v) ^ 2 by positivity]

/-- Euclidean norm contraction of the centering projection: `∑ v, (M *ᵥ y) v ^ 2 ≤ ∑ v, y v ^ 2`.
-/
theorem sum_sq_centeringProj_mulVec_le (y : V → ℝ) :
    ∑ v : V, (centeringProj V *ᵥ y) v ^ 2 ≤ ∑ v : V, y v ^ 2 := by
  have hlhs : ∑ v : V, (centeringProj V *ᵥ y) v ^ 2 = y ⬝ᵥ (centeringProj V *ᵥ y) := by
    calc ∑ v : V, (centeringProj V *ᵥ y) v ^ 2
          = (centeringProj V *ᵥ y) ⬝ᵥ (centeringProj V *ᵥ y) := by simp [dotProduct, sq]
      _ = (y ᵥ* (centeringProj V)ᵀ) ⬝ᵥ (centeringProj V *ᵥ y) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ ((centeringProj V)ᵀ *ᵥ (centeringProj V *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
      _ = y ⬝ᵥ ((centeringProj V * centeringProj V) *ᵥ y) := by
            rw [(isSymm_centeringProj V).eq, mulVec_mulVec]
      _ = y ⬝ᵥ (centeringProj V *ᵥ y) := by rw [centeringProj_mul_centeringProj]
  have hrhs : ∑ v : V, y v ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
  rw [hlhs, hrhs]
  exact dotProduct_centeringProj_mulVec_le V y

end CenteringProj

end Matrix

namespace SimpleGraph

section LapCenteringProj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Left multiplication by `Matrix.centeringProj V` leaves the graph Laplacian invariant:
`M * L = L`. -/
theorem centeringProj_mul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.centeringProj V * G.lapMatrix ℝ = G.lapMatrix ℝ := by
  ext u v
  change (Matrix.centeringProj V *ᵥ fun w ↦ G.lapMatrix ℝ w v) u = G.lapMatrix ℝ u v
  rw [Matrix.centeringProj_mulVec_apply]
  have hcol : ∑ w : V, G.lapMatrix ℝ w v = 0 := by
    have h1 := congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) v
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun w _ ↦ congr_fun (congr_fun (G.isSymm_lapMatrix ℝ).eq v) w
  rw [hcol, mul_zero, sub_zero]

/-- Right multiplication by `Matrix.centeringProj V` leaves the graph Laplacian invariant:
`L * M = L`. -/
theorem lapMatrix_mul_centeringProj (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * Matrix.centeringProj V = G.lapMatrix ℝ := by
  calc G.lapMatrix ℝ * Matrix.centeringProj V
        = (G.lapMatrix ℝ)ᵀ * (Matrix.centeringProj V)ᵀ := by
          rw [(G.isSymm_lapMatrix ℝ).eq, (Matrix.isSymm_centeringProj V).eq]
    _ = (Matrix.centeringProj V * G.lapMatrix ℝ)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = (G.lapMatrix ℝ)ᵀ := by rw [centeringProj_mul_lapMatrix]
    _ = G.lapMatrix ℝ := (G.isSymm_lapMatrix ℝ).eq

end LapCenteringProj

end SimpleGraph

namespace Digraph

/-- Left multiplication by `Matrix.centeringProj V` leaves the oriented incidence matrix of any
digraph invariant: `M * D.incMatrix ℝ = D.incMatrix ℝ`. -/
theorem centeringProj_mul_incMatrix {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    Matrix.centeringProj V * D.incMatrix ℝ = D.incMatrix ℝ := by
  ext u e
  change (Matrix.centeringProj V *ᵥ fun w ↦ D.incMatrix ℝ w e) u = D.incMatrix ℝ u e
  rw [Matrix.centeringProj_mulVec_apply, D.sum_incMatrix_col ℝ e, mul_zero, sub_zero]

end Digraph

/-! ### 3. Vector-Valued (Kronecker-Lifted) Graph Laplacian and Connected Pathwise Bounds -/

namespace SimpleGraph

section VecLap

variable {V E : Type*}

private lemma norm_sub_le_walk_edges_sum [SeminormedAddCommGroup E] {G : SimpleGraph V}
    (z : V → E) :
    ∀ {u v : V} (w : G.Walk u v),
      ‖z u - z v‖ ≤
        (w.edges.map (Sym2.lift ⟨fun x y ↦ ‖z x - z y‖, fun x y ↦ norm_sub_rev (z x) (z y)⟩)).sum
  | _, _, .nil => by simp
  | u, v, .cons (v := x) _ w' => by
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    have htri : ‖z u - z v‖ ≤ ‖z u - z x‖ + ‖z x - z v‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z u - z x) (z x - z v)
    linarith [norm_sub_le_walk_edges_sum z w']

variable [Fintype V]

/-- The vector-valued (Kronecker-lifted) combinatorial graph Laplacian acting on a vertex-indexed
family `z : V → E` in an additive commutative group `E`:
`(G.vecLap z) v = ∑ u ∈ G.neighborFinset v, (z v - z u)`. -/
def vecLap [AddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → E) (v : V) : E :=
  ∑ u ∈ G.neighborFinset v, (z v - z u)

/-- Definitional unfolding of `SimpleGraph.vecLap`. -/
lemma vecLap_def [AddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → E) :
    G.vecLap z = fun v ↦ ∑ u ∈ G.neighborFinset v, (z v - z u) := rfl

/-- Pointwise evaluation of `SimpleGraph.vecLap`. -/
@[simp, grind =]
lemma vecLap_apply [AddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → E) (v : V) :
    G.vecLap z v = ∑ u ∈ G.neighborFinset v, (z v - z u) := rfl

/-- Coordinatewise identification of `SimpleGraph.vecLap` on `EuclideanSpace ℝ ι` with the scalar
graph Laplacian `G.lapMatrix ℝ`. -/
theorem vecLap_apply_coord {ι : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → EuclideanSpace ℝ ι) (v : V) (k : ι) :
    G.vecLap z v k = (G.lapMatrix ℝ *ᵥ fun u ↦ z u k) v := by
  rw [vecLap_apply, G.lapMatrix_mulVec_apply']
  simp [WithLp.ofLp_sum]

/-- The sum of `G.vecLap z v` over all vertices vanishes in any additive commutative group `E`. -/
theorem sum_vecLap_eq_zero [AddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → E) :
    ∑ v : V, G.vecLap z v = 0 := by
  have hrewrite :
      ∑ v : V, G.vecLap z v = ∑ v : V, ∑ u : V, if G.Adj v u then z v - z u else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vecLap_apply, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext u; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hrewrite]
  have hsplit : ∀ v u : V,
      (if G.Adj v u then z v - z u else 0) =
        (if G.Adj v u then z v else 0) - (if G.Adj v u then z u else 0) :=
    fun v u ↦ by split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hsymm :
      (∑ v : V, ∑ u : V, if G.Adj v u then z u else 0) =
        ∑ v : V, ∑ u : V, if G.Adj v u then z v else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
      if_congr (G.adj_comm u v) rfl rfl
  rw [hsymm, sub_self]

/-- Subtracting any constant vector `c : E` leaves `SimpleGraph.vecLap` unchanged. -/
theorem vecLap_sub_const [AddCommGroup E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → E) (c : E) :
    G.vecLap (fun v ↦ z v - c) = G.vecLap z := by
  ext v; simp only [vecLap_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by abel

/-- Centering `z : V → E` by subtracting its vertex average leaves `SimpleGraph.vecLap` unchanged.
-/
theorem vecLap_sub_mean [AddCommGroup E] [Module ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → E) :
    G.vecLap (fun v ↦ z v - (Fintype.card V : ℝ)⁻¹ • ∑ u : V, z u) = G.vecLap z :=
  vecLap_sub_const G z _

private lemma sum_inner_vecLap_eq_sum_coord {ι : Type*} [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → EuclideanSpace ℝ ι) :
    ∑ v : V, inner ℝ (z v) (G.vecLap z v) =
      ∑ k : ι, (fun u ↦ z u k) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun u ↦ z u k) := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vecLap_apply_coord]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_norm_sq_eq_sum_coord {ι : Type*} [Fintype ι] (z : V → EuclideanSpace ℝ ι) :
    ∑ v : V, ‖z v‖ ^ 2 = ∑ k : ι, (fun u ↦ z u k) ⬝ᵥ (fun u ↦ z u k) := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct, sq]

/-- Kronecker-lifted Rayleigh lower bound: for any mean-zero vector field
`z : V → EuclideanSpace ℝ ι` (`∑ v, z v = 0`),
`G.algebraicConnectivity * ∑ v, ‖z v‖ ^ 2 ≤ ∑ v, inner ℝ (z v) (G.vecLap z v)`. -/
theorem sum_inner_vecLap_ge_algebraicConnectivity {ι : Type*} [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → EuclideanSpace ℝ ι}
    (hz : ∑ v : V, z v = 0) :
    G.algebraicConnectivity * ∑ v : V, ‖z v‖ ^ 2 ≤ ∑ v : V, inner ℝ (z v) (G.vecLap z v) := by
  rw [sum_inner_vecLap_eq_sum_coord, sum_norm_sq_eq_sum_coord, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hzk : ∑ v : V, z v k = 0 := by
    simpa [WithLp.ofLp_sum] using congr_fun (congrArg WithLp.ofLp hz) k
  simpa [dotProduct, sq] using algebraicConnectivity_mul_sum_sq_le_lapMatrix G hzk

/-- Kronecker-lifted Rayleigh upper bound: for any vector field `z : V → EuclideanSpace ℝ ι`,
`∑ v, inner ℝ (z v) (G.vecLap z v) ≤ G.largestLapEigenvalue * ∑ v, ‖z v‖ ^ 2`. -/
theorem sum_inner_vecLap_le_largestLapEigenvalue {ι : Type*} [Fintype ι] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → EuclideanSpace ℝ ι) :
    ∑ v : V, inner ℝ (z v) (G.vecLap z v) ≤ G.largestLapEigenvalue * ∑ v : V, ‖z v‖ ^ 2 := by
  rw [sum_inner_vecLap_eq_sum_coord, sum_norm_sq_eq_sum_coord, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ G.dotProduct_mulVec_lapMatrix_le _

private lemma two_mul_sum_edgeFinset_eq_sum_neighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
  classical
  have h1 :
      ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v =
        ∑ u : V, ∑ e ∈ G.incidenceFinset u, Sym2.lift ⟨f, hf⟩ e := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun v _ ↦ s(u, v))
      (fun v hv ↦ by
        rw [mem_neighborFinset] at hv; rw [mem_incidenceFinset]
        exact ⟨G.mem_edgeSet.mpr hv, Sym2.mem_mk_left u v⟩)
      (fun v₁ _ v₂ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl])
      (fun e he ↦ by
        rw [mem_incidenceFinset] at he
        obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp he.2
        exact ⟨v, by simp [mem_neighborFinset, G.mem_edgeSet.mp he.1], rfl⟩)
      (fun _ _ ↦ by simp)
  rw [h1]
  have h2 :
      ∑ u : V, ∑ e ∈ G.incidenceFinset u, Sym2.lift ⟨f, hf⟩ e =
        ∑ e ∈ G.edgeFinset, ∑ u ∈ Finset.univ.filter (fun u ↦ u ∈ e), Sym2.lift ⟨f, hf⟩ e := by
    trans ∑ u : V, ∑ e ∈ G.edgeFinset, if u ∈ e then Sym2.lift ⟨f, hf⟩ e else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext e; simp [mem_incidenceFinset, mem_edgeFinset, incidenceSet])
        fun _ _ ↦ rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun u : V ↦ u ∈ e).card = 2 := by
    induction e with
    | mk a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [show (Finset.univ.filter fun u : V ↦ u ∈ s(a, b)) = {a, b} by ext u; simp [Sym2.mem_iff],
        Finset.card_pair hab]
  rw [hcard]; norm_num

/-- Connected-graph pathwise pair-difference bound: for any connected finite simple graph `G` and
any `z : V → E` into a seminormed additive commutative group `E`,
`∑ u, ∑ v, ‖z u - z v‖ ≤ (card V * (card V - 1) / 2) * ∑ u, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖`.
-/
theorem Connected.sum_norm_sub_le_neighbor_sum [SeminormedAddCommGroup E] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (z : V → E) :
    ∑ u : V, ∑ v : V, ‖z u - z v‖ ≤
      (Fintype.card V * (Fintype.card V - 1) : ℝ) / 2 *
        ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖ := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ ‖z x - z y‖, fun x y ↦ norm_sub_rev (z x) (z y)⟩
  have hg_nn : ∀ e : Sym2 V, 0 ≤ g e := fun e ↦ by
    induction e with | mk x y => exact norm_nonneg (z x - z y)
  have hpair : ∀ u v : V, ‖z u - z v‖ ≤ ∑ e ∈ G.edgeFinset, g e := fun u v ↦ by
    let p : G.Path u v := (Classical.choice (hG u v)).toPath
    calc ‖z u - z v‖ ≤ (p.val.edges.map g).sum := norm_sub_le_walk_edges_sum z p.val
      _ = ∑ e ∈ p.val.edges.toFinset, g e :=
          (List.sum_toFinset g p.property.isTrail.edges_nodup).symm
      _ ≤ ∑ e ∈ G.edgeFinset, g e :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he ↦ G.mem_edgeFinset.mpr (p.val.edges_subset_edgeSet
                  (List.mem_toFinset.mp he)))
              fun e _ _ ↦ hg_nn e
  have hdouble :
      2 * ∑ e ∈ G.edgeFinset, g e = ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖ :=
    two_mul_sum_edgeFinset_eq_sum_neighborFinset G (fun x y ↦ ‖z x - z y‖)
      (fun x y ↦ norm_sub_rev (z x) (z y))
  have hdiag : ∀ u : V,
      ∑ v : V, ‖z u - z v‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ e ∈ G.edgeFinset, g e := fun u ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), sub_self (z u), norm_zero, zero_add]
    calc ∑ v ∈ Finset.univ.erase u, ‖z u - z v‖
          ≤ ∑ _v ∈ Finset.univ.erase u, ∑ e ∈ G.edgeFinset, g e :=
            Finset.sum_le_sum fun v _ ↦ hpair u v
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ e ∈ G.edgeFinset, g e := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
              nsmul_eq_mul]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hsum_le :
      ∑ u : V, ∑ v : V, ‖z u - z v‖ ≤
        (Fintype.card V * (Fintype.card V - 1) : ℝ) * ∑ e ∈ G.edgeFinset, g e := by
    calc ∑ u : V, ∑ v : V, ‖z u - z v‖
          ≤ ∑ _u : V, ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ e ∈ G.edgeFinset, g e :=
            Finset.sum_le_sum fun u _ ↦ hdiag u
      _ = (Fintype.card V * (Fintype.card V - 1) : ℝ) * ∑ e ∈ G.edgeFinset, g e := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
            ring
  rw [← hdouble]; linarith

/-- Connected-graph mean-zero inner-product bound: if `G` is connected, `∑ u, z u = 0`, and
`∀ u v, ‖a u - a v‖ ≤ B`, then
`|∑ u, inner ℝ (z u) (a u)| ≤ ((card V - 1) * B / 4) * ∑ u, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖`.
-/
theorem Connected.abs_sum_inner_le_neighbor_sum [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {z a : V → E}
    (hz : ∑ u : V, z u = 0) {B : ℝ} (hB : ∀ u v : V, ‖a u - a v‖ ≤ B) :
    |∑ u : V, inner ℝ (z u) (a u)| ≤
      ((Fintype.card V - 1 : ℝ) * B / 4) *
        ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖ := by
  have hne : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hid :
      2 * (Fintype.card V : ℝ) * ∑ u : V, inner ℝ (z u) (a u) =
        ∑ u : V, ∑ v : V, inner ℝ (z u - z v) (a u - a v) := by
    have hexp : ∀ u v : V,
        inner ℝ (z u - z v) (a u - a v) =
          inner ℝ (z u) (a u) - inner ℝ (z u) (a v) - inner ℝ (z v) (a u) +
            inner ℝ (z v) (a v) := fun u v ↦ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc1 : ∑ u : V, ∑ v : V, inner ℝ (z u) (a v) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun v _ ↦ by rw [← sum_inner, hz, inner_zero_left]
    have hc2 : ∑ u : V, ∑ v : V, inner ℝ (z v) (a u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [← sum_inner, hz, inner_zero_left]
    have hd1 : ∑ u : V, ∑ _v : V, inner ℝ (z u) (a u) =
        (Fintype.card V : ℝ) * ∑ u : V, inner ℝ (z u) (a u) := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hd2 : ∑ _u : V, ∑ v : V, inner ℝ (z v) (a v) =
        (Fintype.card V : ℝ) * ∑ v : V, inner ℝ (z v) (a v) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hc1, hc2, hd1, hd2]; ring
  have habs_le :
      2 * (Fintype.card V : ℝ) * |∑ u : V, inner ℝ (z u) (a u)| ≤
        B * ∑ u : V, ∑ v : V, ‖z u - z v‖ := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * (Fintype.card V : ℝ)), ← abs_mul, hid]
    calc |∑ u : V, ∑ v : V, inner ℝ (z u - z v) (a u - a v)|
          ≤ ∑ u : V, |∑ v : V, inner ℝ (z u - z v) (a u - a v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, ∑ v : V, |inner ℝ (z u - z v) (a u - a v)| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, ∑ v : V, ‖z u - z v‖ * ‖a u - a v‖ :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_real_inner_le_norm _ _
      _ ≤ ∑ u : V, ∑ v : V, B * ‖z u - z v‖ :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB u v) (norm_nonneg _)
      _ = B * ∑ u : V, ∑ v : V, ‖z u - z v‖ := by simp_rw [← Finset.mul_sum]
  have hB0 : 0 ≤ B := by obtain ⟨v₀⟩ := hne; simpa using hB v₀ v₀
  have hcomb := habs_le.trans (mul_le_mul_of_nonneg_left (hG.sum_norm_sub_le_neighbor_sum z) hB0)
  have hring :
      B * ((Fintype.card V * (Fintype.card V - 1) : ℝ) / 2 *
        ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖) =
      2 * (Fintype.card V : ℝ) *
        (((Fintype.card V - 1 : ℝ) * B / 4) *
          ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖z u - z v‖) := by ring
  rw [hring] at hcomb
  exact le_of_mul_le_mul_left hcomb (by positivity)

end VecLap

/-! ### 4. Laplacian Spectrum of Cycle Graphs -/

section CycleGraphSpectrum

private lemma sum_cos_sin_root_of_unity {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (∑ x ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℝ) else 0) ∧
    (∑ x ∈ Finset.range m, Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) = 0) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdvd : (m : ℤ) ∣ r
  · obtain ⟨q, rfl⟩ := hdvd
    have harg : ∀ x : ℕ,
        2 * Real.pi * (((m : ℤ) * q : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
          ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := fun x ↦ by push_cast; field_simp [hm_ne]
    simp only [dvd_mul_right, ↓reduceIte]
    refine ⟨?_, Finset.sum_eq_zero fun x _ ↦ ?_⟩
    · calc ∑ x ∈ Finset.range m,
            Real.cos (2 * Real.pi * (((m : ℤ) * q : ℤ) : ℝ) * (x : ℝ) / (m : ℝ))
          = ∑ _x ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [harg x, Real.cos_int_mul_two_pi]
        _ = (m : ℝ) := by simp
    · rw [harg x, show ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
        ((2 * (q * (x : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  · simp only [hdvd, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hre : θ = (q : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hq
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have hθ' : 2 * Real.pi * (r : ℝ) = 2 * Real.pi * ((m : ℝ) * (q : ℝ)) := by
        have := congrArg (· * (m : ℝ)) hre
        dsimp [θ] at this; rw [div_mul_cancel₀ _ hm_ne] at this; linarith
      have hr_int : r = (m : ℤ) * q := by exact_mod_cast mul_left_cancel₀ h2pi hθ'
      exact hdvd ⟨q, hr_int⟩
    have hζ_pow : ζ ^ m = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) = (r : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        dsimp [θ]; push_cast; field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsum0 : ∑ x ∈ Finset.range m, ζ ^ x = 0 := by
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
    have hpow : ∀ x : ℕ,
        (ζ ^ x).re = Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) ∧
        (ζ ^ x).im = Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) := fun x ↦ by
      rw [← Complex.exp_natCast_mul]
      set φ : ℝ := 2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)
      have harg : (x : ℂ) * ((θ : ℂ) * Complex.I) = (φ : ℂ) * Complex.I := by
        dsimp [θ, φ]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      exact ⟨by ring, by ring⟩
    exact ⟨by
        have hre := congrArg Complex.re hsum0; rw [Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]; exact Finset.sum_congr rfl fun x _ ↦ (hpow x).1.symm,
      by
        have him := congrArg Complex.im hsum0; rw [Complex.im_sum, Complex.zero_im] at him
        rw [← him]; exact Finset.sum_congr rfl fun x _ ↦ (hpow x).2.symm⟩

private lemma sum_fin_trig_prod {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    (∑ x : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (x.val : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ)) =
      (1 / 2 : ℝ) * ((if (m : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ)) then (m : ℝ) else 0) +
        (if (m : ℤ) ∣ ((j.val : ℤ) + (k.val : ℤ)) then (m : ℝ) else 0))) ∧
    (∑ x : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (x.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ)) =
      (1 / 2 : ℝ) * ((if (m : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ)) then (m : ℝ) else 0) -
        (if (m : ℤ) ∣ ((j.val : ℤ) + (k.val : ℤ)) then (m : ℝ) else 0))) ∧
    (∑ x : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (x.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ)) = 0) := by
  have hsub : ∀ x : ℕ, 2 * Real.pi * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
      2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ) -
        2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ) := fun _ ↦ by push_cast; ring
  have hadd : ∀ x : ℕ, 2 * Real.pi * (((j.val : ℤ) + (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
      2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ) +
        2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ) := fun _ ↦ by push_cast; ring
  have hsub' : ∀ x : ℕ, 2 * Real.pi * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
      2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ) -
        2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ) := fun _ ↦ by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦ Real.cos (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ))
      * Real.cos (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)))]
    have hp : ∀ x : ℕ, Real.cos (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)) = (1 / 2 : ℝ) *
      (Real.cos (2 * Real.pi * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ)) +
       Real.cos (2 * Real.pi * (((j.val : ℤ) + (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ))) :=
      fun x ↦ by rw [hsub x, hadd x, Real.cos_sub, Real.cos_add]; ring
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_add_distrib, (sum_cos_sin_root_of_unity hm _).1]
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦ Real.sin (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ))
      * Real.sin (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)))]
    have hp : ∀ x : ℕ, Real.sin (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)) = (1 / 2 : ℝ) *
      (Real.cos (2 * Real.pi * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ)) -
       Real.cos (2 * Real.pi * (((j.val : ℤ) + (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ))) :=
      fun x ↦ by rw [hsub x, hadd x, Real.cos_sub, Real.cos_add]; ring
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_sub_distrib, (sum_cos_sin_root_of_unity hm _).1]
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦ Real.cos (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ))
      * Real.sin (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)))]
    have hp : ∀ x : ℕ, Real.cos (2 * Real.pi * (j.val : ℝ) * (x : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (k.val : ℝ) * (x : ℝ) / (m : ℝ)) = (1 / 2 : ℝ) *
      (Real.sin (2 * Real.pi * (((j.val : ℤ) + (k.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ)) +
       Real.sin (2 * Real.pi * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * (x : ℝ) / (m : ℝ))) :=
      fun x ↦ by rw [hadd x, hsub' x, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_add_distrib, (sum_cos_sin_root_of_unity hm _).2]; ring

private noncomputable def cycleFourierScale (m : ℕ) (k : Fin m) : ℝ :=
  if k.val = 0 ∨ 2 * k.val = m then 1 / Real.sqrt (m : ℝ) else Real.sqrt (2 / (m : ℝ))

private noncomputable def cycleFourierTrig (m : ℕ) (k x : Fin m) : ℝ :=
  if 2 * k.val ≤ m then Real.cos (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ))
  else Real.sin (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ))

private noncomputable def cycleFourierVec (m : ℕ) (k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun x : Fin m ↦ cycleFourierScale m k * cycleFourierTrig m k x

private lemma int_dvd_sub_iff_eq_of_fin {m : ℕ} (j k : Fin m) :
    ((m : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ))) ↔ j = k := by
  refine ⟨fun ⟨q, hq⟩ ↦ Fin.ext ?_, fun h ↦ by subst h; simp⟩
  have hj := j.isLt; have hk := k.isLt
  have hq0 : q = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
  subst hq0; omega

private lemma int_dvd_add_iff_of_two_mul_le {m : ℕ} {j k : Fin m}
    (hj : 2 * j.val ≤ m) (hk : 2 * k.val ≤ m) :
    ((m : ℤ) ∣ ((j.val : ℤ) + (k.val : ℤ))) ↔
      (j.val = 0 ∧ k.val = 0) ∨ (2 * j.val = m ∧ 2 * k.val = m) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, ?_⟩
  · have hm0 : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr j.pos
    have hq_ge : 0 ≤ q := by by_contra h; push Not at h; nlinarith
    have hq_le : q ≤ 1 := by by_contra h; push Not at h; nlinarith
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl <;> [left; right] <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]

private lemma not_int_dvd_add_of_lt_two_mul {m : ℕ} {j k : Fin m}
    (hj : m < 2 * j.val) (hk : m < 2 * k.val) :
    ¬ ((m : ℤ) ∣ ((j.val : ℤ) + (k.val : ℤ))) := fun ⟨q, hq⟩ ↦ by
  have h1 := j.isLt; have h2 := k.isLt
  have hm0 : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr j.pos
  have hq_gt : 1 < q := by by_contra h; push Not at h; nlinarith
  have hq_lt : q < 2 := by by_contra h; push Not at h; nlinarith
  omega

private lemma orthonormal_cycleFourierVec (m : ℕ) : Orthonormal ℝ (cycleFourierVec m) := by
  rw [orthonormal_iff_ite]; intro j k
  have hm : 0 < m := j.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, cycleFourierVec, WithLp.ofLp_toLp]
  have hpull :
      ∑ x : Fin m, cycleFourierScale m k * cycleFourierTrig m k x *
        (cycleFourierScale m j * cycleFourierTrig m j x) =
      (cycleFourierScale m j * cycleFourierScale m k) *
        ∑ x : Fin m, cycleFourierTrig m j x * cycleFourierTrig m k x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]
  by_cases hj : 2 * j.val ≤ m <;> by_cases hk : 2 * k.val ≤ m
  · simp only [cycleFourierTrig, hj, hk, ↓reduceIte, (sum_fin_trig_prod hm j k).1,
      int_dvd_sub_iff_eq_of_fin, int_dvd_add_iff_of_two_mul_le hj hk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, cycleFourierScale]
      by_cases hspec : j.val = 0 ∨ 2 * j.val = m
      · have hadd : (j.val = 0 ∧ j.val = 0) ∨ (2 * j.val = m ∧ 2 * j.val = m) := by omega
        simp only [hspec, hadd, ↓reduceIte]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le]; field_simp [hm_ne]; ring
      · have hadd : ¬ ((j.val = 0 ∧ j.val = 0) ∨ (2 * j.val = m ∧ 2 * j.val = m)) := by omega
        simp only [hspec, hadd, ↓reduceIte, add_zero]
        rw [Real.mul_self_sqrt (by positivity)]; field_simp [hm_ne]
    · have hadd : ¬ ((j.val = 0 ∧ k.val = 0) ∨ (2 * j.val = m ∧ 2 * k.val = m)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hjk (Fin.ext (by omega))
      simp [hjk, hadd]
  · have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp only [cycleFourierTrig, hj, hk, ↓reduceIte, hne, (sum_fin_trig_prod hm j k).2.2, mul_zero]
  · have hne : j ≠ k := fun h ↦ hj (h.symm ▸ hk)
    simp only [cycleFourierTrig, hj, hk, ↓reduceIte, hne]
    have hcomm :
        ∑ x : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (x.val : ℝ) / (m : ℝ)) *
          Real.cos (2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (m : ℝ)) = 0 := by
      simp_rw [mul_comm (Real.sin _)]; exact (sum_fin_trig_prod hm k j).2.2
    rw [hcomm, mul_zero]
  · have hj' : m < 2 * j.val := by omega
    have hk' : m < 2 * k.val := by omega
    have hndvd := not_int_dvd_add_of_lt_two_mul (j := j) (k := k) hj' hk'
    simp only [cycleFourierTrig, hj, hk, ↓reduceIte, (sum_fin_trig_prod hm j k).2.1,
      int_dvd_sub_iff_eq_of_fin, hndvd, sub_zero]
    by_cases hjk : j = k
    · subst hjk
      have hns : ¬ (j.val = 0 ∨ 2 * j.val = m) := by omega
      simp only [↓reduceIte, cycleFourierScale, hns]
      rw [Real.mul_self_sqrt (by positivity)]; field_simp [hm_ne]
    · simp [hjk]

private lemma cos_sin_fin_shift {n : ℕ} (k x : Fin (n + 3)) :
    let m : ℝ := ((n + 3 : ℕ) : ℝ)
    let α : ℝ := 2 * Real.pi * (k.val : ℝ) / m
    Real.cos (α * ((x - 1 : Fin (n + 3)).val : ℝ)) = Real.cos (α * (x.val : ℝ) - α) ∧
    Real.cos (α * ((x + 1 : Fin (n + 3)).val : ℝ)) = Real.cos (α * (x.val : ℝ) + α) ∧
    Real.sin (α * ((x - 1 : Fin (n + 3)).val : ℝ)) = Real.sin (α * (x.val : ℝ) - α) ∧
    Real.sin (α * ((x + 1 : Fin (n + 3)).val : ℝ)) = Real.sin (α * (x.val : ℝ) + α) := by
  intro m α
  have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  have hsub_mod : ((x - 1 : Fin (n + 3)).val : ℝ) =
      (x.val : ℝ) - 1 + (if x.val = 0 then m else 0) := by
    rw [Fin.val_sub, h1]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte, m]
      rw [show (n + 3 - 1 + 0) % (n + 3) = n + 2 from Nat.mod_eq_of_lt (by omega)]
      push_cast; ring
    · simp only [hx0, ↓reduceIte, add_zero]; have hxlt := x.isLt
      have hmod : (n + 3 - 1 + x.val) % (n + 3) = x.val - 1 := by
        rw [show n + 3 - 1 + x.val = (x.val - 1) + (n + 3) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub (by omega), Nat.cast_one]
  have hadd_mod : ((x + 1 : Fin (n + 3)).val : ℝ) =
      (x.val : ℝ) + 1 - (if x.val = n + 2 then m else 0) := by
    rw [Fin.val_add, h1]
    by_cases hxl : x.val = n + 2
    · simp only [hxl, ↓reduceIte, m]
      rw [show (n + 2 + 1) % (n + 3) = 0 by simp]; push_cast; ring
    · simp only [hxl, ↓reduceIte, sub_zero]
      have hxlt := x.isLt; rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
  have hαm : α * m = (k.val : ℝ) * (2 * Real.pi) := by dsimp [α]; field_simp [hm_ne]
  have hsub_arg : α * ((x - 1 : Fin (n + 3)).val : ℝ) =
      (α * (x.val : ℝ) - α) + ((if x.val = 0 then (k.val : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hsub_mod]; split_ifs <;> simp [mul_add, mul_sub, hαm]
  have hadd_arg : α * ((x + 1 : Fin (n + 3)).val : ℝ) =
      (α * (x.val : ℝ) + α) +
        ((if x.val = n + 2 then -(k.val : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hadd_mod]; split_ifs <;> simp [mul_add, mul_sub, hαm]; ring
  exact ⟨by rw [hsub_arg, Real.cos_add_int_mul_two_pi],
    by rw [hadd_arg, Real.cos_add_int_mul_two_pi],
    by rw [hsub_arg, Real.sin_add_int_mul_two_pi],
    by rw [hadd_arg, Real.sin_add_int_mul_two_pi]⟩

private lemma lapMatrix_mulVec_cycleGraph_apply {n : ℕ} (u : Fin (n + 3) → ℝ) (x : Fin (n + 3)) :
    ((cycleGraph (n + 3)).lapMatrix ℝ *ᵥ u) x = 2 * u x - u (x - 1) - u (x + 1) := by
  rw [lapMatrix_mulVec_apply, cycleGraph_degree_three_le, cycleGraph_neighborFinset]
  have hne : x - 1 ≠ x + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc x, left_eq_add]
    exact ne_of_beq_false rfl
  rw [Finset.sum_pair hne]; push_cast; ring

private lemma lapMatrix_mulVec_cycleFourierVec (n : ℕ) (k : Fin (n + 3)) :
    (cycleGraph (n + 3)).lapMatrix ℝ *ᵥ ⇑(cycleFourierVec (n + 3) k) =
      (2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((n + 3 : ℕ) : ℝ))) •
        ⇑(cycleFourierVec (n + 3) k) := by
  ext x; rw [lapMatrix_mulVec_cycleGraph_apply, Pi.smul_apply, smul_eq_mul]
  set α : ℝ := 2 * Real.pi * (k.val : ℝ) / ((n + 3 : ℕ) : ℝ)
  have harg : ∀ y : Fin (n + 3),
      2 * Real.pi * (k.val : ℝ) * (y.val : ℝ) / ((n + 3 : ℕ) : ℝ) = α * (y.val : ℝ) :=
    fun _ ↦ by dsimp [α]; ring
  have ⟨hc_sub, hc_add, hs_sub, hs_add⟩ := cos_sin_fin_shift k x
  simp only [cycleFourierVec, cycleFourierTrig, WithLp.ofLp_toLp, harg]
  split_ifs
  · rw [hc_sub, hc_add, Real.cos_sub, Real.cos_add]; ring
  · rw [hs_sub, hs_add, Real.sin_sub, Real.sin_add]; ring

/-- Exact algebraic connectivity of the cycle graph $C_m$ ($m \ge 3$):
`(cycleGraph m).algebraicConnectivity = 2 - 2 * Real.cos (2 * Real.pi / m)`. -/
theorem algebraicConnectivity_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).algebraicConnectivity = 2 - 2 * Real.cos (2 * Real.pi / (m : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  let b : OrthonormalBasis (Fin (n + 3)) ℝ (EuclideanSpace ℝ (Fin (n + 3))) :=
    OrthonormalBasis.mk (orthonormal_cycleFourierVec (n + 3))
      ((orthonormal_cycleFourierVec (n + 3)).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp)).ge
  have hbk : ∀ k, b k = cycleFourierVec (n + 3) k := fun k ↦ by
    dsimp [b]; rw [OrthonormalBasis.coe_mk]
  let lam : Fin (n + 3) → ℝ := fun k ↦
    2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((n + 3 : ℕ) : ℝ))
  have hm_pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have hm3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
  have hcos_le : ∀ k : Fin (n + 3), k ≠ 0 →
      Real.cos (2 * Real.pi * (k.val : ℝ) / ((n + 3 : ℕ) : ℝ)) ≤
        Real.cos (2 * Real.pi / ((n + 3 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
    have hk_lt := k.isLt
    have hfirst : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ n + 3 →
        Real.cos (2 * Real.pi * (r : ℝ) / ((n + 3 : ℕ) : ℝ)) ≤
          Real.cos (2 * Real.pi / ((n + 3 : ℕ) : ℝ)) := fun r hr1 hr2 ↦
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by
          rw [div_le_iff₀ hm_pos]
          have : (2 : ℝ) * (r : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast hr2
          nlinarith [Real.pi_pos]⟩
        (by
          rw [div_le_div_iff_of_pos_right hm_pos]
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          nlinarith [Real.pi_pos])
    by_cases hhalf : 2 * k.val ≤ n + 3
    · exact hfirst k.val hk_pos hhalf
    · let r : ℕ := (n + 3) - k.val
      have harg : 2 * Real.pi * (k.val : ℝ) / ((n + 3 : ℕ) : ℝ) =
          2 * Real.pi - 2 * Real.pi * (r : ℝ) / ((n + 3 : ℕ) : ℝ) := by
        have hr_cast : (r : ℝ) = ((n + 3 : ℕ) : ℝ) - (k.val : ℝ) := by
          dsimp [r]; rw [Nat.cast_sub (by omega)]
        rw [hr_cast]; field_simp [hm_pos.ne']; ring
      rw [harg, Real.cos_two_pi_sub]
      exact hfirst r (by omega) (by omega)
  refine algebraicConnectivity_eq_of_orthonormalBasis (cycleGraph (n + 3)) b lam 0
    (c := 1 / Real.sqrt ((n + 3 : ℕ) : ℝ))
    (2 - 2 * Real.cos (2 * Real.pi / ((n + 3 : ℕ) : ℝ)))
    (fun k ↦ by rw [hbk k]; exact lapMatrix_mulVec_cycleFourierVec n k)
    (fun x ↦ by simp [hbk 0, cycleFourierVec, cycleFourierScale, cycleFourierTrig])
    (fun k hk ↦ by dsimp [lam]; linarith [hcos_le k hk])
    ⟨⟨1, by omega⟩, by simp, by simp [lam]⟩

/-- For every cycle graph $C_m$ ($m \ge 3$), the largest Laplacian eigenvalue is at most `4`. -/
theorem largestLapEigenvalue_cycleGraph_le {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (cycleGraph m).largestLapEigenvalue ≤ 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have h := largestLapEigenvalue_le_two_mul_of_forall_degree_le (cycleGraph (n + 3))
    (fun v ↦ by rw [cycleGraph_degree_three_le])
  norm_num at h; exact h

/-- For every even cycle graph $C_m$ ($m \ge 3$), the largest Laplacian eigenvalue equals `4`. -/
theorem largestLapEigenvalue_cycleGraph_of_even {m : ℕ} [NeZero m] (hm : 3 ≤ m) (heven : Even m) :
    (cycleGraph m).largestLapEigenvalue = 4 := by
  refine le_antisymm (largestLapEigenvalue_cycleGraph_le hm) ?_
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  obtain ⟨t, ht⟩ := heven
  let u : Fin (n + 3) → ℝ := fun x ↦ (-1 : ℝ) ^ x.val
  have hu_ne : u ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [u] at h
  have hu_eig : (cycleGraph (n + 3)).lapMatrix ℝ *ᵥ u = (4 : ℝ) • u := by
    ext x; rw [lapMatrix_mulVec_cycleGraph_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (1 : Fin (n + 3)).val = 1 := by simp
    have hsub : u (x - 1) = -u x := by
      dsimp [u]; rw [Fin.val_sub, h1]
      by_cases hx0 : x.val = 0
      · rw [hx0, show (n + 3 - 1 + 0) % (n + 3) = n + 2 from Nat.mod_eq_of_lt (by omega)]
        simp [Odd.neg_one_pow (⟨t - 1, by omega⟩ : Odd (n + 2))]
      · have hxlt := x.isLt
        have hmod : (n + 3 - 1 + x.val) % (n + 3) = x.val - 1 := by
          rw [show n + 3 - 1 + x.val = (x.val - 1) + (n + 3) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        conv_rhs => rw [show x.val = (x.val - 1) + 1 by omega, pow_succ]
        ring
    have hadd : u (x + 1) = -u x := by
      dsimp [u]; rw [Fin.val_add, h1]
      by_cases hxl : x.val = n + 2
      · rw [hxl, show (n + 2 + 1) % (n + 3) = 0 by simp]
        simp [Odd.neg_one_pow (⟨t - 1, by omega⟩ : Odd (n + 2))]
      · have hxlt := x.isLt; rw [Nat.mod_eq_of_lt (by omega), pow_succ]; ring
    rw [hsub, hadd]; ring
  exact le_largestLapEigenvalue_of_eigenvector (cycleGraph (n + 3)) hu_ne hu_eig

/-- Exact algebraic connectivity of the $10$-cycle $C_{10}$: `(3 - Real.sqrt 5) / 2`. -/
theorem algebraicConnectivity_cycleGraph_ten :
    (cycleGraph 10).algebraicConnectivity = (3 - Real.sqrt 5) / 2 := by
  rw [algebraicConnectivity_cycleGraph (by norm_num)]
  rw [show 2 * Real.pi / ((10 : ℕ) : ℝ) = Real.pi / 5 by norm_num; ring, Real.cos_pi_div_five]
  ring

/-- The largest Laplacian eigenvalue of the $10$-cycle $C_{10}$ equals `4`. -/
theorem largestLapEigenvalue_cycleGraph_ten : (cycleGraph 10).largestLapEigenvalue = 4 :=
  largestLapEigenvalue_cycleGraph_of_even (by norm_num) ⟨5, rfl⟩

end CycleGraphSpectrum

/-! ### 5. Concrete Nontrivial Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: `K₂` has largest Laplacian eigenvalue `2`. -/
theorem largestLapEigenvalue_top_fin_two : (⊤ : SimpleGraph (Fin 2)).largestLapEigenvalue = 2 := by
  refine le_antisymm ?_ ?_
  · have h := largestLapEigenvalue_le_two_mul_of_forall_degree_le (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ by fin_cases v <;> decide : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1)
    norm_num at h; exact h
  · rw [← algebraicConnectivity_top_fin_two]
    exact algebraicConnectivity_le_largestLapEigenvalue (⊤ : SimpleGraph (Fin 2))

/-- Concrete `[Nontrivial]` zero witness: the edgeless graph on `Fin 2` has largest Laplacian
eigenvalue `0`. -/
theorem largestLapEigenvalue_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).largestLapEigenvalue = 0 := by
  refine le_antisymm ?_ (largestLapEigenvalue_nonneg _)
  have h := largestLapEigenvalue_le_two_mul_of_forall_degree_le (⊥ : SimpleGraph (Fin 2))
    (fun _ ↦ by simp : ∀ v : Fin 2, (⊥ : SimpleGraph (Fin 2)).degree v ≤ 0)
  norm_num at h; exact h

/-- Concrete `[Nontrivial]` witness: the smallest Laplacian eigenvalue of `K₂` is `0`. -/
theorem lapEigenvalues_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨1, by decide⟩ = 0 :=
  (⊤ : SimpleGraph (Fin 2)).lapEigenvalues_eq_zero_of_add_one_eq (by decide)

/-- Concrete `[Nontrivial]` witness: the largest Laplacian eigenvalue of `K₂` is `2`. -/
theorem lapEigenvalues_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨0, by decide⟩ = 2 := by
  simpa [largestLapEigenvalue_def] using largestLapEigenvalue_top_fin_two

/-- Concrete `[Nontrivial]` non-connected witness: the largest Laplacian eigenvalue of the
edgeless graph on `Fin 2` is `0`. -/
theorem lapEigenvalues_bot_fin_two_zero :
    (⊥ : SimpleGraph (Fin 2)).lapEigenvalues ⟨0, by decide⟩ = 0 := by
  simpa [largestLapEigenvalue_def] using largestLapEigenvalue_bot_fin_two

end Witnesses

end SimpleGraph

namespace Matrix

/-- Concrete `[Nontrivial]` witness: `Matrix.centeringProj (Fin 2)` is nonzero. -/
theorem centeringProj_fin_two_ne_zero : centeringProj (Fin 2) ≠ 0 := fun h0 ↦ by
  have h := congr_fun (congr_fun h0 0) 0; simp at h; norm_num at h

/-- Concrete `[Nontrivial]` witness: `Matrix.centeringProj (Fin 2)` is not the identity matrix. -/
theorem centeringProj_fin_two_ne_one : centeringProj (Fin 2) ≠ 1 := fun h1 ↦ by
  have h := congr_fun (congr_fun h1 0) 0; simp at h

end Matrix
