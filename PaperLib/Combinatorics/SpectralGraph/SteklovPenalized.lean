module

public import PaperLib.Combinatorics.SpectralGraph.Steklov
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Hassannezhad–Miclo Penalized Laplacian and Steklov Eigenvalue Upper Bounds

This module develops the Hassannezhad–Miclo penalized Laplacian `L^(r) = D^(r) L_G D^(r)` for a
finite simple graph `G = (V, E)` with boundary `B ⊆ V`, establishes its spectral convergence to
the discrete Steklov eigenvalues as `r → +∞` under boundary reachability (together with a sharp
counterexample when an interior component is disjoint from `B`), proves the spectral eigenspace
removal inequality for real symmetric matrices, and derives unconditional Steklov upper bounds in
terms of minimum boundary degree, principal Laplacian submatrix eigenvalues (via Cauchy
interlacing), and independent boundary vertex degrees.

## Main declarations

- `SimpleGraph.penalizedDiag`, `SimpleGraph.penalizedLaplacian`,
  `SimpleGraph.isHermitian_penalizedLaplacian`, `SimpleGraph.posSemidef_penalizedLaplacian`,
  `SimpleGraph.dotProduct_penalizedLaplacian_mulVec`, `SimpleGraph.penalizedLaplacian_diag_of_mem`,
  `SimpleGraph.penalizedLaplacian_submatrix_eq`, `SimpleGraph.penalizedEigenvalue`,
  `SimpleGraph.penalizedEigenvalue_nonneg`, `SimpleGraph.penalizedEigenvalue_mono`,
  `SimpleGraph.penalizedEigenvalue_zero_eq_zero`.
- `SimpleGraph.penalizedFirstEigenvector`,
  `SimpleGraph.penalizedLaplacian_mulVec_penalizedFirstEigenvector`,
  `SimpleGraph.dotProduct_penalizedFirstEigenvector_self`,
  `SimpleGraph.penalizedUnitFirstEigenvector`,
  `SimpleGraph.dotProduct_penalizedUnitFirstEigenvector_self`,
  `SimpleGraph.penalizedLaplacian_mulVec_penalizedUnitFirstEigenvector`,
  `SimpleGraph.penalizedUnitFirstEigenvector_apply_sq_of_mem`.
- `SimpleGraph.penalizedEigenvalue_le_steklovEigenvalue`,
  `SimpleGraph.forall_edgeDirichletEnergy_eq_zero_imp_eq_zero_iff`,
  `SimpleGraph.tendsto_penalizedEigenvalue_steklovEigenvalue`,
  `SimpleGraph.tendsto_penalizedEigenvalue_atTop`,
  `SimpleGraph.not_tendsto_penalizedEigenvalue_atTop_bot_fin_three`.
- `SimpleGraph.posSemidef_sub_smul_vecMulVec`, `SimpleGraph.sub_smul_vecMulVec_diag_nonneg`,
  `SimpleGraph.minBoundaryDegree`, `SimpleGraph.minBoundaryDegree_le_degree`,
  `SimpleGraph.exists_mem_degree_eq_minBoundaryDegree`,
  `SimpleGraph.penalizedEigenvalue_two_le_div_mul_degree`,
  `SimpleGraph.steklovEigenvalue_two_le_card_div_sub_one_mul_degree_of_reachable`,
  `SimpleGraph.steklovEigenvalue_two_le_card_div_sub_one_mul_degree`,
  `SimpleGraph.steklovEigenvalue_two_le_card_div_sub_one_mul_minBoundaryDegree`,
  `SimpleGraph.steklovEigenvalue_two_le_two_mul_minBoundaryDegree`,
  `SimpleGraph.steklovEigenvalue_two_le_two_mul_maxDegree`.
- `SimpleGraph.laplacianPrincipalSubmatrix`,
  `SimpleGraph.isHermitian_laplacianPrincipalSubmatrix`,
  `SimpleGraph.posSemidef_laplacianPrincipalSubmatrix`,
  `SimpleGraph.laplacianPrincipalSubmatrixEigenvalue`,
  `SimpleGraph.interlaces_laplacianPrincipalSubmatrix_penalizedLaplacian`,
  `SimpleGraph.penalizedEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue`,
  `SimpleGraph.steklovEigenvalue_eq_induce_reachable_boundary`,
  `SimpleGraph.steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue_of_reachable`,
  `SimpleGraph.steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue`,
  `SimpleGraph.laplacianPrincipalSubmatrix_eq_diagonal_of_isIndepSet`,
  `SimpleGraph.laplacianPrincipalSubmatrixEigenvalue_eq_degree_of_isIndepSet`,
  `SimpleGraph.steklovEigenvalue_le_degree_of_isIndepSet`.
- `SimpleGraph.steklovEigenvalue_two_top_fin_two_eq_minBoundaryDegree_bound`,
  `SimpleGraph.steklovEigenvalue_two_top_fin_three_eq_minBoundaryDegree_bound`,
  `SimpleGraph.steklovEigenvalue_univ_eq_laplacianPrincipalSubmatrixEigenvalue`,
  `SimpleGraph.exists_sharp_indepSet_steklov_bound_fin_three`.
-/

@[expose] public section

open Finset Filter Matrix Topology

namespace SimpleGraph

section PenalizedLaplacian
variable {V : Type*} [DecidableEq V]

/-- Penalty diagonal matrix `D^(r)` with entries `1` on `B` and `r` on `V \ B`. -/
def penalizedDiag (B : Finset V) (r : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun x ↦ if x ∈ B then 1 else r

theorem penalizedDiag_def (B : Finset V) (r : ℝ) :
    penalizedDiag B r = Matrix.diagonal fun x ↦ if x ∈ B then 1 else r := rfl

@[simp, grind =]
theorem penalizedDiag_apply_diag (B : Finset V) (r : ℝ) (x : V) :
    penalizedDiag B r x x = if x ∈ B then 1 else r := by
  simp [penalizedDiag_def]

/-- The penalty diagonal matrix `D^(r)` is real symmetric (`IsHermitian`). -/
theorem isHermitian_penalizedDiag (B : Finset V) (r : ℝ) :
    (penalizedDiag B r).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- Explicit null vector `η_r` of `L^(r)`: `1` on `B` and `1 / r` on `V \ B`. -/
noncomputable def penalizedFirstEigenvector (B : Finset V) (r : ℝ) : V → ℝ :=
  fun x ↦ if x ∈ B then 1 else 1 / r

theorem penalizedFirstEigenvector_def (B : Finset V) (r : ℝ) :
    penalizedFirstEigenvector B r = fun x ↦ if x ∈ B then 1 else 1 / r := rfl

@[simp, grind =]
theorem penalizedFirstEigenvector_apply (B : Finset V) (r : ℝ) (x : V) :
    penalizedFirstEigenvector B r x = if x ∈ B then 1 else 1 / r := rfl

variable [Fintype V]

/-- For `r ≠ 0`, `D^(r) * D^(r⁻¹) = 1`. -/
theorem penalizedDiag_mul_inv (B : Finset V) {r : ℝ} (hr : r ≠ 0) :
    penalizedDiag B r * penalizedDiag B r⁻¹ = 1 := by
  rw [penalizedDiag_def, penalizedDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  by_cases hx : x ∈ B <;> simp [hx, mul_inv_cancel₀ hr]

/-- For `r ≠ 0`, `D^(r⁻¹) * D^(r) = 1`. -/
theorem penalizedDiag_inv_mul (B : Finset V) {r : ℝ} (hr : r ≠ 0) :
    penalizedDiag B r⁻¹ * penalizedDiag B r = 1 := by
  simpa only [inv_inv] using penalizedDiag_mul_inv B (inv_ne_zero hr)

@[simp, grind =]
theorem penalizedDiag_mulVec_apply (B : Finset V) (r : ℝ) (f : V → ℝ) (x : V) :
    (penalizedDiag B r *ᵥ f) x = (if x ∈ B then 1 else r) * f x := by
  simp [penalizedDiag_def, Matrix.mulVec_diagonal]

/-- Squared Euclidean norm of `D^(r⁻¹) f` splits into boundary norm plus `r⁻²`-weighted interior
norm. -/
theorem dotProduct_penalizedDiag_inv_mulVec (B : Finset V) (r : ℝ) (f : V → ℝ) :
    (penalizedDiag B r⁻¹ *ᵥ f) ⬝ᵥ (penalizedDiag B r⁻¹ *ᵥ f) =
      boundaryNormSq B f + (∑ x ∈ Bᶜ, (f x) ^ 2) / r ^ 2 := by
  rw [dotProduct, ← Finset.sum_add_sum_compl B, boundaryNormSq_def, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx, sq]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      have hx' : x ∉ B := Finset.mem_compl.mp hx
      simp only [penalizedDiag_mulVec_apply, hx', ↓reduceIte]; ring

/-- Hassannezhad–Miclo penalized Laplacian `L^(r) = D^(r) L_G D^(r)`. -/
def penalizedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (r : ℝ) :
    Matrix V V ℝ :=
  penalizedDiag B r * G.lapMatrix ℝ * penalizedDiag B r

theorem penalizedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (r : ℝ) :
    G.penalizedLaplacian B r = penalizedDiag B r * G.lapMatrix ℝ * penalizedDiag B r := rfl

/-- The penalized Laplacian `L^(r)` is real symmetric (`IsHermitian`). -/
theorem isHermitian_penalizedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) : (G.penalizedLaplacian B r).IsHermitian := by
  rw [penalizedLaplacian_def]
  simpa only [(isHermitian_penalizedDiag B r).eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (penalizedDiag B r) (G.isHermitian_lapMatrix ℝ)

/-- Quadratic form of the penalized Laplacian: `f ⬝ᵥ L^(r) f = ℰ_G(D^(r) f)`. -/
theorem dotProduct_penalizedLaplacian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) (f : V → ℝ) :
    f ⬝ᵥ (G.penalizedLaplacian B r *ᵥ f) = G.edgeDirichletEnergy (penalizedDiag B r *ᵥ f) := by
  rw [penalizedLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, G.edgeDirichletEnergy_eq_dotProduct_lapMatrix]
  congr 1
  rw [← Matrix.mulVec_transpose,
    show (penalizedDiag B r)ᵀ = penalizedDiag B r from (isHermitian_penalizedDiag B r).eq]

/-- The penalized Laplacian `L^(r)` is positive semidefinite for every `r : ℝ`. -/
theorem posSemidef_penalizedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) : (G.penalizedLaplacian B r).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_penalizedLaplacian B r, fun x ↦ ?_⟩
  simpa only [star_trivial, G.dotProduct_penalizedLaplacian_mulVec] using
    G.edgeDirichletEnergy_nonneg (penalizedDiag B r *ᵥ x)

/-- For every boundary vertex `u ∈ B`, the `(u, u)`-entry of `L^(r)` equals `deg_G(u)`. -/
theorem penalizedLaplacian_diag_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {u : V} (hu : u ∈ B) (r : ℝ) :
    G.penalizedLaplacian B r u u = (G.degree u : ℝ) := by
  simp [penalizedLaplacian_def, penalizedDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, hu,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

/-- Restricting the penalized Laplacian `L^(r)` to `B × B` recovers `L_G[B, B]` independently of
`r`. -/
theorem penalizedLaplacian_submatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) :
    (G.penalizedLaplacian B r).submatrix (Subtype.val : B → V) (Subtype.val : B → V) =
      (G.lapMatrix ℝ).submatrix (Subtype.val : B → V) (Subtype.val : B → V) := by
  ext u v
  simp [penalizedLaplacian_def, penalizedDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    u.property, v.property]

/-- Ascending eigenvalues `μ_0^(r) ≤ μ_1^(r) ≤ ... ≤ μ_{|V|-1}^(r)` of `L^(r)`. -/
noncomputable def penalizedEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) (i : Fin (Fintype.card V)) : ℝ :=
  (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc i

theorem penalizedEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) (i : Fin (Fintype.card V)) :
    G.penalizedEigenvalue B r i = (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc i := rfl

/-- Every ascending eigenvalue of `L^(r)` is nonnegative. -/
theorem penalizedEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) (i : Fin (Fintype.card V)) : 0 ≤ G.penalizedEigenvalue B r i :=
  (G.posSemidef_penalizedLaplacian B r).eigenvaluesInc_nonneg i

/-- The penalized eigenvalues `μ_i^(r)` are nondecreasing in `i`. -/
theorem penalizedEigenvalue_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : ℝ) : Monotone (G.penalizedEigenvalue B r) :=
  (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc_mono

theorem penalizedFirstEigenvector_eq_penalizedDiag_inv_mulVec_one (B : Finset V) (r : ℝ) :
    penalizedFirstEigenvector B r = penalizedDiag B r⁻¹ *ᵥ 1 := by
  ext x; by_cases hx : x ∈ B <;> simp [hx, one_div]

/-- For `r ≠ 0`, `η_r` lies in the kernel of `L^(r)`: `L^(r) η_r = 0`. -/
theorem penalizedLaplacian_mulVec_penalizedFirstEigenvector (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) {r : ℝ} (hr : r ≠ 0) :
    G.penalizedLaplacian B r *ᵥ penalizedFirstEigenvector B r = 0 := by
  rw [penalizedLaplacian_def, penalizedFirstEigenvector_eq_penalizedDiag_inv_mulVec_one,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, penalizedDiag_mul_inv B hr,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, Matrix.mulVec_zero]

/-- Squared Euclidean norm of `η_r`: `η_r ⬝ᵥ η_r = #B + (|V| - #B) / r ^ 2`. -/
theorem dotProduct_penalizedFirstEigenvector_self (B : Finset V) (r : ℝ) :
    penalizedFirstEigenvector B r ⬝ᵥ penalizedFirstEigenvector B r =
      (#B : ℝ) + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2 := by
  rw [penalizedFirstEigenvector_eq_penalizedDiag_inv_mulVec_one,
    dotProduct_penalizedDiag_inv_mulVec]
  simp [boundaryNormSq_def, Finset.card_compl]

/-- For nonempty `V` and `r ≠ 0`, the smallest eigenvalue of `L^(r)` vanishes: `μ_0^(r) = 0`. -/
theorem penalizedEigenvalue_zero_eq_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {r : ℝ} (hr : r ≠ 0) :
    G.penalizedEigenvalue B r ⟨0, Fintype.card_pos⟩ = 0 := by
  refine le_antisymm ?_ (G.penalizedEigenvalue_nonneg B r ⟨0, Fintype.card_pos⟩)
  have hne : penalizedFirstEigenvector B r ≠ 0 := fun h ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hx := congrFun h x₀
    by_cases hmem : x₀ ∈ B <;> simp [hmem, hr] at hx
  have hle := (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc_zero_le_rayleighQuotient hne
  rw [Matrix.rayleighQuotient_def, G.penalizedLaplacian_mulVec_penalizedFirstEigenvector B hr,
    dotProduct_zero, zero_div] at hle
  exact hle

/-- Unit normalization `ξ_1 = η_r / ‖η_r‖_2` of the null eigenvector of `L^(r)`. -/
noncomputable def penalizedUnitFirstEigenvector (B : Finset V) (r : ℝ) : V → ℝ :=
  (Real.sqrt (penalizedFirstEigenvector B r ⬝ᵥ penalizedFirstEigenvector B r))⁻¹ •
    penalizedFirstEigenvector B r

theorem penalizedUnitFirstEigenvector_def (B : Finset V) (r : ℝ) :
    penalizedUnitFirstEigenvector B r =
      (Real.sqrt (penalizedFirstEigenvector B r ⬝ᵥ penalizedFirstEigenvector B r))⁻¹ •
        penalizedFirstEigenvector B r := rfl

private lemma dotProduct_penalizedFirstEigenvector_self_pos {B : Finset V} (hB : B.Nonempty)
    (r : ℝ) : 0 < penalizedFirstEigenvector B r ⬝ᵥ penalizedFirstEigenvector B r := by
  rw [dotProduct_penalizedFirstEigenvector_self]
  have h1 : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have h2 : 0 ≤ ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2 := by positivity
  linarith

/-- For nonempty `B`, `ξ_1` is a unit vector: `ξ_1 ⬝ᵥ ξ_1 = 1`. -/
theorem dotProduct_penalizedUnitFirstEigenvector_self {B : Finset V} (hB : B.Nonempty) (r : ℝ) :
    penalizedUnitFirstEigenvector B r ⬝ᵥ penalizedUnitFirstEigenvector B r = 1 := by
  have hpos := dotProduct_penalizedFirstEigenvector_self_pos hB r
  rw [penalizedUnitFirstEigenvector_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- For `r ≠ 0`, `ξ_1` lies in the kernel of `L^(r)`: `L^(r) ξ_1 = 0`. -/
theorem penalizedLaplacian_mulVec_penalizedUnitFirstEigenvector (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) {r : ℝ} (hr : r ≠ 0) :
    G.penalizedLaplacian B r *ᵥ penalizedUnitFirstEigenvector B r = 0 := by
  rw [penalizedUnitFirstEigenvector_def, Matrix.mulVec_smul,
    G.penalizedLaplacian_mulVec_penalizedFirstEigenvector B hr, smul_zero]

/-- For every boundary vertex `u ∈ B`, `ξ_1(u)^2 = 1 / (#B + (|V| - #B) / r ^ 2)`. -/
theorem penalizedUnitFirstEigenvector_apply_sq_of_mem {B : Finset V} {u : V} (hu : u ∈ B) (r : ℝ) :
    (penalizedUnitFirstEigenvector B r u) ^ 2 =
      1 / ((#B : ℝ) + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) := by
  have hpos := dotProduct_penalizedFirstEigenvector_self_pos ⟨u, hu⟩ r
  rw [penalizedUnitFirstEigenvector_def, Pi.smul_apply, smul_eq_mul,
    penalizedFirstEigenvector_apply, ite_eq_left hu, mul_one, sq, ← mul_inv,
    Real.mul_self_sqrt hpos.le, dotProduct_penalizedFirstEigenvector_self, one_div]

end PenalizedLaplacian

section PrivateHelpers

private lemma exists_submodule_le_finrank_eq_pen {V : Type*} {U : Submodule ℝ (V → ℝ)} {k : ℕ}
    (hk : k ≤ Module.finrank ℝ U) :
    ∃ W : Submodule ℝ (V → ℝ), W ≤ U ∧ Module.finrank ℝ W = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  exact ⟨Submodule.span ℝ (Set.range (U.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).property),
    by rw [finrank_span_eq_card (hv.map' U.subtype (Submodule.ker_subtype _)), Fintype.card_fin]⟩

private lemma exists_mem_ne_zero_of_finrank_pos_pen {V : Type*} {W : Submodule ℝ (V → ℝ)}
    (hW : 1 ≤ Module.finrank ℝ W) : ∃ f ∈ W, f ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h : W = ⊥ ↦ by rw [h, finrank_bot] at hW; omega

private lemma dotProduct_self_pos_pen {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦
    hx (funext fun i ↦ ?_)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
    h.symm i (Finset.mem_univ i))

private lemma bddBelow_minMaxSet_pen {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    BddBelow {s : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k ∧ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) F = s} := by
  obtain ⟨m, hm⟩ := hA.bddBelow_rayleighQuotient ⊤
  refine ⟨m, fun _ ⟨F, hFk, hs⟩ ↦ hs ▸ ?_⟩
  obtain ⟨v, hvF, hv0⟩ := exists_mem_ne_zero_of_finrank_pos_pen (hFk ▸ hk)
  rw [Matrix.subspaceSupNonZero_def]
  exact (hm ⟨v, trivial, hv0, rfl⟩).trans
    (le_csSup (hA.bddAbove_rayleighQuotient F) ⟨v, hvF, hv0, rfl⟩)

end PrivateHelpers

section HassannezhadMicloLimit
variable {V : Type*} [Fintype V]

/-- Vanishing of every zero-energy function on `B` is equivalent to every vertex being able to
reach the boundary `B`. -/
theorem forall_edgeDirichletEnergy_eq_zero_imp_eq_zero_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    (∀ f : V → ℝ, G.edgeDirichletEnergy f = 0 → (∀ x ∈ B, f x = 0) → f = 0) ↔
      ∀ x : V, ∃ u ∈ B, G.Reachable x u := by
  classical
  constructor
  · intro h x
    by_contra hno; push Not at hno
    let f : V → ℝ := fun y ↦ if G.Reachable x y then 1 else 0
    have he : G.edgeDirichletEnergy f = 0 :=
      (G.edgeDirichletEnergy_eq_zero_iff_forall_reachable f).mpr fun a b hab ↦ by
        by_cases ha : G.Reachable x a
        · simp [f, ha, ha.trans hab]
        · simp [f, ha, show ¬ G.Reachable x b from fun hb ↦ ha (hb.trans hab.symm)]
    have hfx : f x = 0 := congrFun (h f he fun u hu ↦ by simp [f, hno u hu]) x
    simp [f] at hfx
  · intro hreach f he h0
    ext x
    obtain ⟨u, huB, hxu⟩ := hreach x
    rw [(G.edgeDirichletEnergy_eq_zero_iff_forall_reachable f).mp he x u hxu, h0 u huB]; rfl

private lemma exists_poincare_const_of_reachable [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hreach : ∀ x : V, ∃ u ∈ B, G.Reachable x u) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : V → ℝ, c * (f ⬝ᵥ f) ≤ G.edgeDirichletEnergy f + boundaryNormSq B f := by
  classical
  let M : Matrix V V ℝ := G.lapMatrix ℝ + Matrix.diagonal (fun x ↦ if x ∈ B then (1 : ℝ) else 0)
  have hMH : M.IsHermitian :=
    (G.isHermitian_lapMatrix ℝ).add (Matrix.isHermitian_diagonal _)
  have hMquad : ∀ f : V → ℝ, f ⬝ᵥ (M *ᵥ f) = G.edgeDirichletEnergy f + boundaryNormSq B f :=
    fun f ↦ by
      rw [Matrix.add_mulVec, dotProduct_add, ← G.edgeDirichletEnergy_eq_dotProduct_lapMatrix,
        boundaryNormSq_def]
      congr 1
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ B) fun x _ hxB ↦ by
        simp [Matrix.mulVec_diagonal, hxB]]
      exact Finset.sum_congr rfl fun x hxB ↦ by simp [Matrix.mulVec_diagonal, hxB, sq]
  have hMpos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMH, fun f hf0 ↦ ?_⟩
    rw [star_trivial, hMquad f]
    have hnn := add_nonneg (G.edgeDirichletEnergy_nonneg f) (boundaryNormSq_nonneg B f)
    refine lt_of_le_of_ne hnn fun hzero ↦ hf0 ?_
    have he0 : G.edgeDirichletEnergy f = 0 :=
      le_antisymm (by linarith [boundaryNormSq_nonneg B f]) (G.edgeDirichletEnergy_nonneg f)
    have hb0 : boundaryNormSq B f = 0 :=
      le_antisymm (by linarith [G.edgeDirichletEnergy_nonneg f]) (boundaryNormSq_nonneg B f)
    exact (G.forall_edgeDirichletEnergy_eq_zero_imp_eq_zero_iff B).mpr hreach f he0
      ((boundaryNormSq_eq_zero_iff B f).mp hb0)
  let c : ℝ := hMH.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  have hc_pos : 0 < c := by
    have h0 := hMpos.eigenvalues_pos
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
        (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev)
    simpa only [c, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply] using h0
  refine ⟨c, hc_pos, fun f ↦ ?_⟩
  by_cases hf0 : f = 0
  · subst hf0; simp
  · rw [← hMquad f, ← Matrix.le_rayleighQuotient_iff hf0]
    exact hMH.eigenvaluesInc_zero_le_rayleighQuotient hf0

variable [DecidableEq V]

/-- Unconditional upper bound `μ_i^(r) ≤ σ_{i+1}(G, B)` for all `r ≠ 0` and `i < #B`. -/
theorem penalizedEigenvalue_le_steklovEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {r : ℝ} (hr : r ≠ 0) (i : Fin (Fintype.card V)) (hi : i.val < #B) :
    G.penalizedEigenvalue B r i ≤ G.steklovEigenvalue B (i.val + 1) := by
  have hH := G.isHermitian_penalizedLaplacian B r
  rw [penalizedEigenvalue_def, hH.eigenvaluesInc_eq_minMaxFunctional i, Matrix.minMaxFunctional_def,
    steklovEigenvalue_def]
  refine le_csInf (G.steklovUpperBounds_nonempty (Nat.succ_le_of_lt hi)) fun s hs ↦ ?_
  rw [mem_steklovUpperBounds_iff] at hs
  rcases hs with ⟨W, hWdim, hWinj, hWbd⟩
  have hs0 : 0 ≤ s := by
    obtain ⟨f, hfW, hf0⟩ :=
      exists_mem_ne_zero_of_finrank_pos_pen (by omega : 1 ≤ Module.finrank ℝ W)
    have hne : ∃ x ∈ B, f x ≠ 0 := by by_contra h; push Not at h; exact hf0 (hWinj f hfW h)
    exact nonneg_of_mul_nonneg_left ((G.edgeDirichletEnergy_nonneg f).trans (hWbd f hfW))
      ((boundaryNormSq_pos_iff B f).mpr hne)
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.mulVecLin (penalizedDiag B r⁻¹)
  have hTinj : Function.Injective T := fun x y hxy ↦ by
    have h1 := congrArg (penalizedDiag B r *ᵥ ·) hxy
    simpa only [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, penalizedDiag_mul_inv B hr,
      Matrix.one_mulVec] using h1
  let F : Submodule ℝ (V → ℝ) := W.map T
  have hFdim : Module.finrank ℝ F = i.val + 1 := by
    rw [← (Submodule.equivMapOfInjective T hTinj W).finrank_eq, hWdim]
  obtain ⟨v₀, hv₀F, hv₀0⟩ :=
    exists_mem_ne_zero_of_finrank_pos_pen (by omega : 1 ≤ Module.finrank ℝ F)
  refine (csInf_le (bddBelow_minMaxSet_pen hH (Nat.succ_pos i.val)) ⟨F, hFdim, rfl⟩).trans ?_
  rw [Matrix.subspaceSupNonZero_def]
  refine csSup_le ⟨_, v₀, hv₀F, hv₀0, rfl⟩ fun _ ⟨v, hvF, hv0, hrq⟩ ↦ ?_
  rw [← hrq, Matrix.rayleighQuotient_le_iff hv0]
  obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hvF
  have hnum : T f ⬝ᵥ G.penalizedLaplacian B r *ᵥ T f = G.edgeDirichletEnergy f := by
    rw [G.dotProduct_penalizedLaplacian_mulVec, show penalizedDiag B r *ᵥ T f = f by
      simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, penalizedDiag_mul_inv B hr,
        Matrix.one_mulVec]]
  have hden : boundaryNormSq B f ≤ T f ⬝ᵥ T f := by
    rw [show T f = penalizedDiag B r⁻¹ *ᵥ f from rfl, dotProduct_penalizedDiag_inv_mulVec]
    have hnn : 0 ≤ (∑ x ∈ Bᶜ, (f x) ^ 2) / r ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg r)
    linarith
  rw [hnum]
  exact (hWbd f hfW).trans (mul_le_mul_of_nonneg_left hden hs0)

/-- **Hassannezhad–Miclo limit theorem (Steklov eigenvalues)**: if every vertex of `G` can reach
`B`, then `μ_i^(r) → σ_{i+1}(G, B)` as `r → +∞` for every `i < #B`. -/
theorem tendsto_penalizedEigenvalue_steklovEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hreach : ∀ x : V, ∃ u ∈ B, G.Reachable x u)
    (i : Fin (Fintype.card V)) (hi : i.val < #B) :
    Tendsto (fun r ↦ G.penalizedEigenvalue B r i) atTop
      (𝓝 (G.steklovEigenvalue B (i.val + 1))) := by
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨c, hc_pos, hpoin⟩ := exists_poincare_const_of_reachable G hreach
  set σ := G.steklovEigenvalue B (i.val + 1)
  have hσ_nn : 0 ≤ σ := G.steklovEigenvalue_nonneg B (Nat.succ_pos i.val)
  let low : ℝ → ℝ := fun r ↦
    ((1 - (σ + 1) / (c * r ^ 2)) / (1 + 1 / (c * r ^ 2))) * σ - 1 / r
  have hlow_tendsto : Tendsto low atTop (𝓝 σ) := by
    have hcr2 : Tendsto (fun r : ℝ ↦ c * r ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hinv_cr2 : Tendsto (fun r : ℝ ↦ (c * r ^ 2)⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop hcr2
    have hnum : Tendsto (fun r : ℝ ↦ 1 - (σ + 1) / (c * r ^ 2)) atTop (𝓝 (1 - (σ + 1) * 0)) := by
      simpa only [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := σ + 1)).mul hinv_cr2)
    have hden : Tendsto (fun r : ℝ ↦ 1 + 1 / (c * r ^ 2)) atTop (𝓝 (1 + 0)) := by
      simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_cr2
    have hinv_r : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h := ((hnum.div hden (by norm_num)).mul (tendsto_const_nhds (x := σ))).sub hinv_r
    simpa [low] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨max 1 (Real.sqrt ((σ + 2) / c) + 1), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hcr2_pos : 0 < c * r ^ 2 := by positivity
    have hcr2_gt : σ + 1 < c * r ^ 2 := by
      have hsq : Real.sqrt ((σ + 2) / c) < r := by
        have := (le_max_right 1 _).trans hr; linarith
      have hsq2 : (σ + 2) / c < r ^ 2 := by
        have hlt := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity : 0 ≤ (σ + 2) / c)] at hlt
      linarith [(div_lt_iff₀' hc_pos).mp hsq2]
    have hμ_le : G.penalizedEigenvalue B r i ≤ σ :=
      G.penalizedEigenvalue_le_steklovEigenvalue B hr_pos.ne' i hi
    set t : ℝ := G.penalizedEigenvalue B r i + 1 / r
    have ht_le : t ≤ σ + 1 := by linarith [(div_le_one hr_pos).mpr hr1]
    have ht_nn : 0 ≤ t := add_nonneg (G.penalizedEigenvalue_nonneg B r i) (by positivity)
    have hH := G.isHermitian_penalizedLaplacian B r
    obtain ⟨F₀, _, hF₀dim⟩ := exists_submodule_le_finrank_eq_pen (U := (⊤ : Submodule ℝ (V → ℝ)))
      (k := i.val + 1) (by rw [finrank_top, Module.finrank_pi]; exact i.isLt)
    have hlt_inf : G.penalizedEigenvalue B r i < t := by
      dsimp [t]; linarith [show (0 : ℝ) < 1 / r by positivity]
    rw [penalizedEigenvalue_def, hH.eigenvaluesInc_eq_minMaxFunctional i,
      Matrix.minMaxFunctional_def] at hlt_inf
    have hne_mm : {s : ℝ | ∃ F : Submodule ℝ (V → ℝ), Module.finrank ℝ F = i.val + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (G.penalizedLaplacian B r)) F =
          s}.Nonempty := ⟨_, F₀, hF₀dim, rfl⟩
    obtain ⟨_, ⟨F, hFdim, rfl⟩, hFlt⟩ := exists_lt_of_csInf_lt hne_mm hlt_inf
    have hFbd : ∀ v ∈ F, v ⬝ᵥ (G.penalizedLaplacian B r *ᵥ v) ≤ t * (v ⬝ᵥ v) := fun v hvF ↦ by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · rw [← Matrix.rayleighQuotient_le_iff hv0]
        exact ((le_csSup (hH.bddAbove_rayleighQuotient F) ⟨v, hvF, hv0, rfl⟩).trans_eq
          (Matrix.subspaceSupNonZero_def _ _).symm).trans hFlt.le
    let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.mulVecLin (penalizedDiag B r)
    have hTinj : Function.Injective T := fun x y hxy ↦ by
      have h1 := congrArg (penalizedDiag B r⁻¹ *ᵥ ·) hxy
      simpa only [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        penalizedDiag_inv_mul B hr_pos.ne', Matrix.one_mulVec] using h1
    let W : Submodule ℝ (V → ℝ) := F.map T
    have hWdim : Module.finrank ℝ W = i.val + 1 := by
      rw [← (Submodule.equivMapOfInjective T hTinj F).finrank_eq, hFdim]
    have hden_pos : 0 < 1 - t / (c * r ^ 2) := by rw [sub_pos, div_lt_one hcr2_pos]; linarith
    have hW_ineq : ∀ f ∈ W,
        (1 - t / (c * r ^ 2)) * G.edgeDirichletEnergy f ≤
          t * (1 + 1 / (c * r ^ 2)) * boundaryNormSq B f := fun f hfW ↦ by
      obtain ⟨v, hvF, rfl⟩ := Submodule.mem_map.mp hfW
      have hv_eq : v = penalizedDiag B r⁻¹ *ᵥ T v := by
        simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          penalizedDiag_inv_mul B hr_pos.ne', Matrix.one_mulVec]
      have hvv : v ⬝ᵥ v ≤ boundaryNormSq B (T v) + (T v ⬝ᵥ T v) / r ^ 2 := by
        conv_lhs => rw [hv_eq]
        rw [dotProduct_penalizedDiag_inv_mulVec]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg r))
        rw [dotProduct]
        exact (Finset.sum_le_univ_sum_of_nonneg (f := fun x ↦ (T v x) ^ 2)
          (fun _ ↦ sq_nonneg _)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ sq _)
      have hpoin_v : (T v ⬝ᵥ T v) / r ^ 2 ≤
          (G.edgeDirichletEnergy (T v) + boundaryNormSq B (T v)) / (c * r ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) hcr2_pos]
        nlinarith [hpoin (T v), sq_pos_of_pos hr_pos]
      have hE_le : G.edgeDirichletEnergy (T v) ≤
          t * (boundaryNormSq B (T v) +
            (G.edgeDirichletEnergy (T v) + boundaryNormSq B (T v)) / (c * r ^ 2)) := by
        have h1 := hFbd v hvF
        rw [G.dotProduct_penalizedLaplacian_mulVec] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hvv.trans (add_le_add le_rfl hpoin_v)) ht_nn)
      have hring : t * (boundaryNormSq B (T v) +
            (G.edgeDirichletEnergy (T v) + boundaryNormSq B (T v)) / (c * r ^ 2)) =
          (t / (c * r ^ 2)) * G.edgeDirichletEnergy (T v) +
            t * (1 + 1 / (c * r ^ 2)) * boundaryNormSq B (T v) := by ring
      rw [hring] at hE_le; linarith
    have hWinj : ∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0 := fun f hfW h0 ↦ by
      have h1 := hW_ineq f hfW
      rw [(boundaryNormSq_eq_zero_iff B f).mpr h0, mul_zero] at h1
      have hE0 : G.edgeDirichletEnergy f = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 hden_pos) (G.edgeDirichletEnergy_nonneg f)
      exact (G.forall_edgeDirichletEnergy_eq_zero_imp_eq_zero_iff B).mpr hreach f hE0 h0
    set bound : ℝ := t * (1 + 1 / (c * r ^ 2)) / (1 - t / (c * r ^ 2))
    have hσ_le_bound : σ ≤ bound := by
      rw [show σ = G.steklovEigenvalue B (i.val + 1) from rfl, steklovEigenvalue_def]
      refine csInf_le (G.bddBelow_steklovUpperBounds B (Nat.succ_pos i.val)) ?_
      rw [mem_steklovUpperBounds_iff]
      exact ⟨W, hWdim, hWinj, fun f hfW ↦ by
        have h1 := hW_ineq f hfW
        rw [show bound * boundaryNormSq B f =
          t * (1 + 1 / (c * r ^ 2)) * boundaryNormSq B f / (1 - t / (c * r ^ 2)) by
          dsimp [bound]; ring, le_div_iff₀ hden_pos]
        linarith⟩
    have hσ_mul : (1 - (σ + 1) / (c * r ^ 2)) * σ ≤ t * (1 + 1 / (c * r ^ 2)) := by
      have h1 := (le_div_iff₀ hden_pos).mp hσ_le_bound
      have h2 : 1 - (σ + 1) / (c * r ^ 2) ≤ 1 - t / (c * r ^ 2) := by
        linarith [div_le_div_of_nonneg_right ht_le hcr2_pos.le]
      nlinarith
    have hdiv : ((1 - (σ + 1) / (c * r ^ 2)) / (1 + 1 / (c * r ^ 2))) * σ ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + 1 / (c * r ^ 2))]; linarith
    dsimp [low, t] at hdiv ⊢; linarith
  · exact Filter.eventually_atTop.mpr
      ⟨1, fun r hr ↦ G.penalizedEigenvalue_le_steklovEigenvalue B (by linarith) i hi⟩

/-- **Hassannezhad–Miclo divergence theorem**: if every vertex of `G` can reach `B`, then
`μ_i^(r) → +∞` as `r → +∞` for every `i ≥ #B`. -/
theorem tendsto_penalizedEigenvalue_atTop (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hreach : ∀ x : V, ∃ u ∈ B, G.Reachable x u)
    (i : Fin (Fintype.card V)) (hi : #B ≤ i.val) :
    Tendsto (fun r ↦ G.penalizedEigenvalue B r i) atTop atTop := by
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨c, hc_pos, hpoin⟩ := exists_poincare_const_of_reachable G hreach
  let resB : (V → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun f x := f x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hker_dim : Fintype.card V - i.val ≤ Module.finrank ℝ (LinearMap.ker resB) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resB
    have hdom : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
    have hran : Module.finrank ℝ (LinearMap.range resB) ≤ #B :=
      (Submodule.finrank_le _).trans_eq ((Module.finrank_pi ℝ).trans (Fintype.card_coe B))
    rw [hdom] at hrn; omega
  obtain ⟨F, hFle, hFdim⟩ := exists_submodule_le_finrank_eq_pen hker_dim
  have hF_zero : ∀ v ∈ F, ∀ x ∈ B, v x = 0 := fun v hvF x hxB ↦
    congrFun (hFle hvF) ⟨x, hxB⟩
  have hbound : ∀ r : ℝ, c * r ^ 2 ≤ G.penalizedEigenvalue B r i := fun r ↦ by
    have hH := G.isHermitian_penalizedLaplacian B r
    rw [penalizedEigenvalue_def, hH.eigenvaluesInc_eq_maxMinFunctional i,
      Matrix.maxMinFunctional_def]
    have hbdd : BddAbove {s : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
        Module.finrank ℝ F' = Fintype.card V - i.val ∧
          Matrix.subspaceInfNonZero
            (Matrix.rayleighQuotient (G.penalizedLaplacian B r)) F' = s} := by
      refine ⟨hH.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
        fun _ ⟨F', hF'dim, hs⟩ ↦ hs ▸ ?_⟩
      obtain ⟨v, hvF', hv0⟩ := exists_mem_ne_zero_of_finrank_pos_pen
        (by rw [hF'dim]; have := i.isLt; omega)
      rw [Matrix.subspaceInfNonZero_def]
      exact (csInf_le (hH.bddBelow_rayleighQuotient F') ⟨v, hvF', hv0, rfl⟩).trans
        (hH.rayleighQuotient_le_eigenvaluesInc_last hv0)
    refine le_trans ?_ (le_csSup hbdd ⟨F, hFdim, rfl⟩)
    obtain ⟨v₀, hv₀F, hv₀0⟩ := exists_mem_ne_zero_of_finrank_pos_pen
      (by rw [hFdim]; have := i.isLt; omega)
    rw [Matrix.subspaceInfNonZero_def]
    refine le_csInf ⟨_, v₀, hv₀F, hv₀0, rfl⟩ fun _ ⟨v, hvF, hv0, hs⟩ ↦ ?_
    rw [← hs, Matrix.le_rayleighQuotient_iff hv0, G.dotProduct_penalizedLaplacian_mulVec]
    have hDv : penalizedDiag B r *ᵥ v = r • v := by
      ext x; by_cases hx : x ∈ B <;> simp [hx, hF_zero v hvF]
    rw [hDv, edgeDirichletEnergy_smul]
    have hpoin_v := hpoin v
    rw [(boundaryNormSq_eq_zero_iff B v).mpr (hF_zero v hvF), add_zero] at hpoin_v
    nlinarith [sq_nonneg r]
  exact tendsto_atTop_mono hbound
    (Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

/-- **Erratum witness**: on the edgeless graph `⊥ : SimpleGraph (Fin 3)` with boundary
`B = {0, 1}`, vertex `2` cannot reach `B`, and `μ_2^(r) = 0` for all `r : ℝ`, refuting
`μ_2^(r) → +∞` without boundary reachability. -/
theorem not_tendsto_penalizedEigenvalue_atTop_bot_fin_three :
    ¬ Tendsto (fun r : ℝ ↦ (⊥ : SimpleGraph (Fin 3)).penalizedEigenvalue
      ({0, 1} : Finset (Fin 3)) r ⟨2, by decide⟩) atTop atTop := by
  have hzero : ∀ r : ℝ, (⊥ : SimpleGraph (Fin 3)).penalizedEigenvalue
      ({0, 1} : Finset (Fin 3)) r ⟨2, by decide⟩ = 0 := fun r ↦ by
    have hL : (⊥ : SimpleGraph (Fin 3)).penalizedLaplacian ({0, 1} : Finset (Fin 3)) r =
        Matrix.diagonal (fun _ : Fin 3 ↦ (0 : ℝ)) := by
      ext i j
      simp [penalizedLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, Matrix.mul_apply]
    rw [penalizedEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr hL _ (Matrix.isHermitian_diagonal _),
      Matrix.IsHermitian.eigenvaluesInc_diagonal monotone_const]
    rfl
  simp_rw [hzero]
  intro h
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (h.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  linarith [ha a le_rfl]

end HassannezhadMicloLimit

section SpectralRemoval
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Spectral eigenspace removal**: for a real symmetric matrix `A` on `V` (`2 ≤ |V|`) with unit
eigenvector `ξ` for `μ_0(A)`, the matrix `A - μ_0(A) ξξᵀ - μ_1(A) (I - ξξᵀ)` is positive
semidefinite. -/
theorem posSemidef_sub_smul_vecMulVec {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hV : 2 ≤ Fintype.card V) {ξ : V → ℝ} (hξ_norm : ξ ⬝ᵥ ξ = 1)
    (hAξ : A *ᵥ ξ = hA.eigenvaluesInc ⟨0, by omega⟩ • ξ) :
    (A - hA.eigenvaluesInc ⟨0, by omega⟩ • Matrix.vecMulVec ξ ξ -
      hA.eigenvaluesInc ⟨1, hV⟩ • (1 - Matrix.vecMulVec ξ ξ)).PosSemidef := by
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set μ₁ := hA.eigenvaluesInc ⟨0, by omega⟩
  set μ₂ := hA.eigenvaluesInc ⟨1, hV⟩
  set P : Matrix V V ℝ := Matrix.vecMulVec ξ ξ
  have hM_herm : (A - μ₁ • P - μ₂ • (1 - P)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, P, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
    rw [show A j i = A i j from
      (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i : A i j = A j i).symm]
    by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]
  have hP_mulVec : ∀ x : V → ℝ, P *ᵥ x = (ξ ⬝ᵥ x) • ξ := fun x ↦ by
    ext i
    simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsym : ∀ x y : V → ℝ, x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, show Aᵀ = A from hA.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun v ↦ ?_⟩
  rw [star_trivial]
  set c := ξ ⬝ᵥ v
  set w : V → ℝ := v - c • ξ
  have hw_orth : ξ ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hξ_norm, mul_one, c, sub_self]
  have hv_split : v = c • ξ + w := by simp [w]
  have hAw_orth : ξ ⬝ᵥ (A *ᵥ w) = 0 := by
    rw [hsym, hAξ, smul_dotProduct, smul_eq_mul, hw_orth, mul_zero]
  have hlin_quad : ∀ a b : ℝ,
      (a • ξ + b • w) ⬝ᵥ (A *ᵥ (a • ξ + b • w)) = μ₁ * a ^ 2 + b ^ 2 * (w ⬝ᵥ (A *ᵥ w)) :=
    fun a b ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAξ, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hξ_norm, hAw_orth, dotProduct_comm w ξ,
        hw_orth]
      ring
  have hvAv : v ⬝ᵥ (A *ᵥ v) = μ₁ * c ^ 2 + w ⬝ᵥ (A *ᵥ w) := by
    conv_lhs => rw [hv_split, show w = (1 : ℝ) • w by simp]
    simpa only [one_pow, one_mul] using hlin_quad c 1
  have hvPv : v ⬝ᵥ (P *ᵥ v) = c ^ 2 := by
    rw [hP_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v ξ]; ring
  have hv1Pv : v ⬝ᵥ ((1 - P) *ᵥ v) = w ⬝ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP_mulVec]
    change v ⬝ᵥ w = w ⬝ᵥ w
    conv_lhs => rw [hv_split]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hw_orth, mul_zero, zero_add]
  have hquad : v ⬝ᵥ ((A - μ₁ • P - μ₂ • (1 - P)) *ᵥ v) = w ⬝ᵥ (A *ᵥ w) - μ₂ * (w ⬝ᵥ w) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hvAv, hvPv, hv1Pv]
    ring
  rw [hquad, sub_nonneg]
  by_cases hw0 : w = 0
  · rw [hw0]; simp
  · rw [← Matrix.le_rayleighQuotient_iff hw0]
    let F : Submodule ℝ (V → ℝ) := Submodule.span ℝ ({ξ, w} : Set (V → ℝ))
    have hlin : LinearIndependent ℝ ![ξ, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • ξ + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg0 : g 0 = 0 := by
        have := congrArg (ξ ⬝ᵥ ·) h0
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hξ_norm, hw_orth, mul_one,
          mul_zero, add_zero, dotProduct_zero] at this
        exact this
      have hg1 : g 1 = 0 := by
        have := congrArg (w ⬝ᵥ ·) h0
        simp only [hg0, zero_smul, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
        exact (mul_eq_zero.mp this).resolve_right (dotProduct_self_pos_pen hw0).ne'
      intro i; fin_cases i <;> [exact hg0; exact hg1]
    have hFdim : Module.finrank ℝ F = 2 := by
      have hrange : Set.range ![ξ, w] = ({ξ, w} : Set (V → ℝ)) := by ext x; simp [or_comm]
      rw [show F = Submodule.span ℝ (Set.range ![ξ, w]) by rw [hrange],
        finrank_span_eq_card hlin, Fintype.card_fin]
    have hμ₂_le : μ₂ ≤ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) F := by
      rw [show μ₂ = hA.eigenvaluesInc ⟨1, hV⟩ from rfl, hA.eigenvaluesInc_eq_minMaxFunctional,
        Matrix.minMaxFunctional_def]
      exact csInf_le (bddBelow_minMaxSet_pen hA (by omega)) ⟨F, hFdim, rfl⟩
    refine hμ₂_le.trans ?_
    obtain ⟨u₀, hu₀F, hu₀0⟩ :=
      exists_mem_ne_zero_of_finrank_pos_pen (by omega : 1 ≤ Module.finrank ℝ F)
    rw [Matrix.subspaceSupNonZero_def]
    refine csSup_le ⟨_, u₀, hu₀F, hu₀0, rfl⟩ fun _ ⟨u, huF, hu0, hrq⟩ ↦ ?_
    rw [← hrq, Matrix.rayleighQuotient_le_iff hu0]
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, a • ξ + b • w = u := Submodule.mem_span_pair.mp huF
    have huu : (a • ξ + b • w) ⬝ᵥ (a • ξ + b • w) = a ^ 2 + b ^ 2 * (w ⬝ᵥ w) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hξ_norm, hw_orth, dotProduct_comm w ξ]
      ring
    have hμ₁_le : μ₁ ≤ Matrix.rayleighQuotient A w :=
      hA.eigenvaluesInc_zero_le_rayleighQuotient hw0
    have hw_eq : w ⬝ᵥ (A *ᵥ w) = Matrix.rayleighQuotient A w * (w ⬝ᵥ w) := by
      rw [Matrix.rayleighQuotient_def, div_mul_cancel₀ _ (dotProduct_self_pos_pen hw0).ne']
    rw [hlin_quad a b, huu, hw_eq]
    nlinarith [sq_nonneg a]

/-- Diagonal entries of `A - μ_0(A) ξξᵀ - μ_1(A) (I - ξξᵀ)` are nonnegative. -/
theorem sub_smul_vecMulVec_diag_nonneg {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hV : 2 ≤ Fintype.card V) {ξ : V → ℝ} (hξ_norm : ξ ⬝ᵥ ξ = 1)
    (hAξ : A *ᵥ ξ = hA.eigenvaluesInc ⟨0, by omega⟩ • ξ) (u : V) :
    0 ≤ A u u - hA.eigenvaluesInc ⟨0, by omega⟩ * ξ u ^ 2 -
      hA.eigenvaluesInc ⟨1, hV⟩ * (1 - ξ u ^ 2) := by
  have hpsd := posSemidef_sub_smul_vecMulVec hA hV hξ_norm hAξ
  have hdiag := hpsd.dotProduct_mulVec_nonneg (Pi.single u 1)
  simpa [star_trivial, Matrix.vecMulVec_apply, sq] using hdiag

/-- Finite-`r` penalized degree upper bound on `μ_1^(r)` for any boundary vertex `u ∈ B`
(`2 ≤ #B`, `r ≠ 0`). -/
theorem penalizedEigenvalue_two_le_div_mul_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) {B : Finset V} (hB : 2 ≤ #B) {r : ℝ} (hr : r ≠ 0)
    {u : V} (hu : u ∈ B) :
    G.penalizedEigenvalue B r ⟨1, hV⟩ ≤
      ((#B : ℝ) + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) /
        ((#B : ℝ) - 1 + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) * (G.degree u : ℝ) := by
  have hVne : Nonempty V := ⟨u⟩
  have hBne : B.Nonempty := ⟨u, hu⟩
  have h0 : (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc ⟨0, by omega⟩ = 0 :=
    G.penalizedEigenvalue_zero_eq_zero B hr
  have hLξ : G.penalizedLaplacian B r *ᵥ penalizedUnitFirstEigenvector B r =
      (G.isHermitian_penalizedLaplacian B r).eigenvaluesInc ⟨0, by omega⟩ •
        penalizedUnitFirstEigenvector B r := by
    rw [G.penalizedLaplacian_mulVec_penalizedUnitFirstEigenvector B hr, h0, zero_smul]
  have hdiag := sub_smul_vecMulVec_diag_nonneg (G.isHermitian_penalizedLaplacian B r) hV
    (dotProduct_penalizedUnitFirstEigenvector_self hBne r) hLξ u
  rw [G.penalizedLaplacian_diag_of_mem hu r, h0, zero_mul, sub_zero,
    penalizedUnitFirstEigenvector_apply_sq_of_mem hu r, ← penalizedEigenvalue_def] at hdiag
  set S : ℝ := (#B : ℝ) + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2
  have hB_ge : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB
  have hBc_nn : 0 ≤ ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2 := by positivity
  have hS_pos : 0 < S := by linarith
  have hS_sub_pos : 0 < S - 1 := by linarith
  have h1_sub : 1 - 1 / S = (S - 1) / S := by rw [sub_div, div_self hS_pos.ne']
  have hle : G.penalizedEigenvalue B r ⟨1, hV⟩ * ((S - 1) / S) ≤ (G.degree u : ℝ) := by
    rw [← h1_sub]; linarith
  have hS_sub_eq : (#B : ℝ) - 1 + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2 = S - 1 := by
    dsimp [S]; ring
  rw [hS_sub_eq, div_mul_eq_mul_div, le_div_iff₀ hS_sub_pos]
  have hle' := mul_le_mul_of_nonneg_right hle hS_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hS_pos.ne'] at hle'
  linarith

end SpectralRemoval

section MinimumBoundaryDegreeBound
variable {V : Type*} [Fintype V]

/-- Per-vertex boundary degree upper bound on `σ_2(G, B)` under boundary reachability. -/
theorem steklovEigenvalue_two_le_card_div_sub_one_mul_degree_of_reachable (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B)
    (hreach : ∀ x : V, ∃ u ∈ B, G.Reachable x u) {u : V} (hu : u ∈ B) :
    G.steklovEigenvalue B 2 ≤ ((#B : ℝ) / ((#B : ℝ) - 1)) * (G.degree u : ℝ) := by
  classical
  have hV : 2 ≤ Fintype.card V := hB.trans (Finset.card_le_univ B)
  have hB_ge : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB
  have hB_sub_ne : (#B : ℝ) - 1 ≠ 0 := by linarith
  have hlim_rhs : Tendsto (fun r : ℝ ↦
      ((#B : ℝ) + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) /
        ((#B : ℝ) - 1 + ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) * (G.degree u : ℝ))
      atTop (𝓝 (((#B : ℝ) / ((#B : ℝ) - 1)) * (G.degree u : ℝ))) := by
    have hinv_pow : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hinv : Tendsto (fun r : ℝ ↦ ((Fintype.card V - #B : ℕ) : ℝ) / r ^ 2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := ((Fintype.card V - #B : ℕ) : ℝ))).mul hinv_pow
    have hnum := (tendsto_const_nhds (x := (#B : ℝ))).add hinv
    have hden := (tendsto_const_nhds (x := (#B : ℝ) - 1)).add hinv
    have hdiv := (hnum.div hden (by simpa only [add_zero] using hB_sub_ne)).mul
      (tendsto_const_nhds (x := (G.degree u : ℝ)))
    simpa only [add_zero, Pi.div_apply] using hdiv
  refine le_of_tendsto_of_tendsto
    (G.tendsto_penalizedEigenvalue_steklovEigenvalue hreach ⟨1, hV⟩ (by dsimp; omega)) hlim_rhs ?_
  exact Filter.eventually_atTop.mpr
    ⟨1, fun r hr ↦ G.penalizedEigenvalue_two_le_div_mul_degree hV hB (by linarith) hu⟩

/-- **Unconditional per-vertex boundary degree bound**: for any finite simple graph `G`, boundary
`B` with `2 ≤ #B`, and `u ∈ B`, `σ_2(G, B) ≤ (#B / (#B - 1)) * deg_G(u)`. -/
theorem steklovEigenvalue_two_le_card_div_sub_one_mul_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) {u : V} (hu : u ∈ B) :
    G.steklovEigenvalue B 2 ≤ ((#B : ℝ) / ((#B : ℝ) - 1)) * (G.degree u : ℝ) := by
  classical
  by_cases hconn : ∀ v ∈ B, G.Reachable u v
  · let S : Set V := {v : V | G.Reachable u v}
    let B_S : Finset S := Finset.univ.filter (fun x : S ↦ (x : V) ∈ B)
    have hcard : #B_S = #B := Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hconn v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    let uS : S := ⟨u, Reachable.refl u⟩
    have huS : uS ∈ B_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hreachS : ∀ x : S, ∃ w ∈ B_S, (G.induce S).Reachable x w := fun x ↦
      ⟨uS, huS, (G.connected_induce_reachable u) x uS⟩
    have hdeg : (G.induce S).degree uS = G.degree u := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      exact Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ by simpa [SimpleGraph.mem_neighborFinset] using hy)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ by
          have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
          exact ⟨⟨y, hadj.reachable⟩, by simpa [SimpleGraph.mem_neighborFinset] using hadj, rfl⟩)
    rw [G.steklovEigenvalue_two_eq_induce_component hconn, ← hcard, ← hdeg]
    exact (G.induce S).steklovEigenvalue_two_le_card_div_sub_one_mul_degree_of_reachable
      (hcard.symm ▸ hB) hreachS huS
  · push Not at hconn
    obtain ⟨v, hvB, huv⟩ := hconn
    rw [G.steklovEigenvalue_two_eq_zero_of_exists_not_reachable ⟨u, hu, v, hvB, huv⟩]
    have hB_ge : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB
    have hsub_pos : 0 < (#B : ℝ) - 1 := by linarith
    positivity

/-- Minimum vertex degree over a nonempty boundary `B ⊆ V`: `δ_B = min_{x ∈ B} deg_G(x)`. -/
def minBoundaryDegree (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (hB : B.Nonempty) :
    ℕ :=
  B.inf' hB (G.degree ·)

theorem minBoundaryDegree_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : B.Nonempty) :
    G.minBoundaryDegree B hB = B.inf' hB (G.degree ·) := rfl

/-- The minimum boundary degree is at most `deg_G(u)` for every `u ∈ B`. -/
theorem minBoundaryDegree_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hB : B.Nonempty) {u : V} (hu : u ∈ B) :
    G.minBoundaryDegree B hB ≤ G.degree u :=
  Finset.inf'_le (G.degree ·) hu

/-- There exists a boundary vertex `u ∈ B` attaining `minBoundaryDegree G B hB`. -/
theorem exists_mem_degree_eq_minBoundaryDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hB : B.Nonempty) :
    ∃ u ∈ B, G.degree u = G.minBoundaryDegree B hB := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' hB (G.degree ·)
  exact ⟨u, hu, hmin.symm⟩

/-- **Unconditional minimum boundary degree bound**: for `2 ≤ #B`,
`σ_2(G, B) ≤ (#B / (#B - 1)) * minBoundaryDegree G B hB`. -/
theorem steklovEigenvalue_two_le_card_div_sub_one_mul_minBoundaryDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 ≤
      ((#B : ℝ) / ((#B : ℝ) - 1)) *
        (G.minBoundaryDegree B (Finset.card_pos.mp (by omega)) : ℝ) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu, hdeg⟩ := G.exists_mem_degree_eq_minBoundaryDegree hBne
  rw [← hdeg]
  exact G.steklovEigenvalue_two_le_card_div_sub_one_mul_degree hB hu

/-- **Unconditional factor-2 minimum boundary degree bound**: for `2 ≤ #B`,
`σ_2(G, B) ≤ 2 * minBoundaryDegree G B hB`. -/
theorem steklovEigenvalue_two_le_two_mul_minBoundaryDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 ≤
      2 * (G.minBoundaryDegree B (Finset.card_pos.mp (by omega)) : ℝ) := by
  have hB_ge : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB
  have hfrac : (#B : ℝ) / ((#B : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (G.steklovEigenvalue_two_le_card_div_sub_one_mul_minBoundaryDegree hB).trans
    (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))

/-- **Unconditional factor-2 maximum degree bound**: for `2 ≤ #B`, `σ_2(G, B) ≤ 2 * G.maxDegree`. -/
theorem steklovEigenvalue_two_le_two_mul_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 ≤ 2 * (G.maxDegree : ℝ) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, _, hdeg⟩ := G.exists_mem_degree_eq_minBoundaryDegree hBne
  have hle : (G.minBoundaryDegree B hBne : ℝ) ≤ (G.maxDegree : ℝ) := by
    exact_mod_cast hdeg ▸ G.degree_le_maxDegree u
  exact (G.steklovEigenvalue_two_le_two_mul_minBoundaryDegree hB).trans
    (mul_le_mul_of_nonneg_left hle (by positivity))

end MinimumBoundaryDegreeBound

section PrincipalSubmatrixAndIndependentSet
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Principal submatrix `L_G[B, B]` of the combinatorial Laplacian indexed by `B`. -/
def laplacianPrincipalSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    Matrix B B ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

theorem laplacianPrincipalSubmatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    G.laplacianPrincipalSubmatrix B = (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val := rfl

/-- The principal Laplacian submatrix `L_G[B, B]` is real symmetric (`IsHermitian`). -/
theorem isHermitian_laplacianPrincipalSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : (G.laplacianPrincipalSubmatrix B).IsHermitian :=
  (G.isHermitian_lapMatrix ℝ).submatrix Subtype.val

/-- The principal Laplacian submatrix `L_G[B, B]` is positive semidefinite. -/
theorem posSemidef_laplacianPrincipalSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : (G.laplacianPrincipalSubmatrix B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_laplacianPrincipalSubmatrix B, fun x ↦ ?_⟩
  let f : V → ℝ := fun v ↦ if hv : v ∈ B then x ⟨v, hv⟩ else 0
  have hquad : star x ⬝ᵥ (G.laplacianPrincipalSubmatrix B *ᵥ x) = G.edgeDirichletEnergy f := by
    rw [star_trivial, G.edgeDirichletEnergy_eq_dotProduct_lapMatrix,
      laplacianPrincipalSubmatrix_def]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    have hsum : ∀ g : V → ℝ, (∀ v, v ∉ B → g v = 0) →
        ∑ v : V, g v = ∑ v : B, g v.val := fun g hg ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ B) fun v _ hv ↦ hg v hv]
      exact (Finset.sum_coe_sort B g).symm
    rw [hsum _ (fun v hv ↦ by simp [f, hv])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [f, u.property, ↓reduceDIte]
    congr 1
    rw [hsum _ (fun v hv ↦ by simp [hv])]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [v.property]
  rw [hquad]
  exact G.edgeDirichletEnergy_nonneg f

/-- Ascending eigenvalues `μ_0(L_G[B, B]) ≤ ... ≤ μ_{|B|-1}(L_G[B, B])` of `L_G[B, B]`. -/
noncomputable def laplacianPrincipalSubmatrixEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (i : Fin (Fintype.card B)) : ℝ :=
  (G.isHermitian_laplacianPrincipalSubmatrix B).eigenvaluesInc i

theorem laplacianPrincipalSubmatrixEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (i : Fin (Fintype.card B)) :
    G.laplacianPrincipalSubmatrixEigenvalue B i =
      (G.isHermitian_laplacianPrincipalSubmatrix B).eigenvaluesInc i := rfl

/-- The ascending eigenvalues of `L_G[B, B]` are monotone nondecreasing. -/
theorem laplacianPrincipalSubmatrixEigenvalue_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : Monotone (G.laplacianPrincipalSubmatrixEigenvalue B) :=
  (G.isHermitian_laplacianPrincipalSubmatrix B).eigenvaluesInc_mono

/-- Every eigenvalue of `L_G[B, B]` is nonnegative. -/
theorem laplacianPrincipalSubmatrixEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (i : Fin (Fintype.card B)) :
    0 ≤ G.laplacianPrincipalSubmatrixEigenvalue B i :=
  (G.posSemidef_laplacianPrincipalSubmatrix B).eigenvaluesInc_nonneg i

/-- Cauchy interlacing between the principal Laplacian submatrix `L_G[B, B]` and the penalized
Laplacian `L^(r)` for every `r : ℝ`. -/
theorem interlaces_laplacianPrincipalSubmatrix_penalizedLaplacian (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (r : ℝ) :
    Matrix.Interlaces (G.isHermitian_laplacianPrincipalSubmatrix B)
      (G.isHermitian_penalizedLaplacian B r) := by
  have hsub := Matrix.Interlaces.submatrix (G.isHermitian_penalizedLaplacian B r)
    (Function.Embedding.subtype (· ∈ B))
  have heq : (G.penalizedLaplacian B r).submatrix (Function.Embedding.subtype (· ∈ B))
      (Function.Embedding.subtype (· ∈ B)) = G.laplacianPrincipalSubmatrix B :=
    G.penalizedLaplacian_submatrix_eq B r
  rw [Matrix.interlaces_iff] at hsub ⊢
  rcases hsub with ⟨hcard, hbounds⟩
  refine ⟨hcard, fun i ↦ ?_⟩
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr heq
    ((G.isHermitian_penalizedLaplacian B r).submatrix (Function.Embedding.subtype (· ∈ B)))
    (G.isHermitian_laplacianPrincipalSubmatrix B)) i
  simpa only [hcongr] using hbounds i

/-- Finite-`r` Cauchy interlacing upper bound `μ_i^(r) ≤ μ_i(L_G[B, B])` for all `r : ℝ` and
`i : Fin (Fintype.card B)`. -/
theorem penalizedEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (r : ℝ) (i : Fin (Fintype.card B)) :
    G.penalizedEigenvalue B r
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ B))) i) ≤
      G.laplacianPrincipalSubmatrixEigenvalue B i :=
  (G.interlaces_laplacianPrincipalSubmatrix_penalizedLaplacian B r).le_eigenvaluesInc i

/-- Restriction to the union `R = {x | ∃ u ∈ B, G.Reachable x u}` of all connected components
meeting `B` preserves every Steklov eigenvalue `σ_k(G, B)`. -/
theorem steklovEigenvalue_eq_induce_reachable_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) :
    G.steklovEigenvalue B k =
      (G.induce {x : V | ∃ u ∈ B, G.Reachable x u}).steklovEigenvalue
        (Finset.univ.filter (fun x : {x : V | ∃ u ∈ B, G.Reachable x u} ↦ (x : V) ∈ B)) k := by
  classical
  let R : Set V := {x : V | ∃ u ∈ B, G.Reachable x u}
  let B_R : Finset R := Finset.univ.filter (fun x : R ↦ (x : V) ∈ B)
  have hmemR : ∀ u ∈ B, u ∈ R := fun u hu ↦ ⟨u, hu, Reachable.refl u⟩
  let res : (V → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun f x := f x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let ext0 : (R → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun g x := if hx : x ∈ R then g ⟨x, hx⟩ else 0
      map_add' _ _ := by ext x; by_cases hx : x ∈ R <;> simp [hx]
      map_smul' _ _ := by ext x; by_cases hx : x ∈ R <;> simp [hx] }
  have hres_ext0 : ∀ g : R → ℝ, res (ext0 g) = g := fun g ↦ by ext ⟨x, hx⟩; simp [res, ext0, hx]
  have hsumR : ∀ h : V → ℝ, ∑ x : R, h x.val = ∑ x : V, if x ∈ R then h x else 0 := fun h ↦
    (Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).trans
      (Finset.sum_filter _ _)
  have hadj : ∀ f : V → ℝ,
      ∑ x : R, ∑ y : R, (if (G.induce R).Adj x y then (f x.val - f y.val) ^ 2 else 0) =
      ∑ x : V, ∑ y : V, if x ∈ R ∧ y ∈ R ∧ G.Adj x y then (f x - f y) ^ 2 else 0 := fun f ↦ by
    simp_rw [show ∀ x : R,
        ∑ y : R, (if (G.induce R).Adj x y then (f x.val - f y.val) ^ 2 else 0) =
        ∑ y : V, if y ∈ R ∧ G.Adj x.val y then (f x.val - f y) ^ 2 else 0 from fun x ↦ by
      simpa only [SimpleGraph.induce_adj] using
        (hsumR (fun y ↦ if G.Adj x.val y then (f x.val - f y) ^ 2 else 0)).trans
          (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ R <;> simp [hy])]
    exact (hsumR (fun x ↦ ∑ y : V, if y ∈ R ∧ G.Adj x y then (f x - f y) ^ 2 else 0)).trans
      (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ R <;> simp [hx])
  have hnorm_res : ∀ f : V → ℝ, boundaryNormSq B_R (res f) = boundaryNormSq B f := fun f ↦
    Finset.sum_bij (fun (x : R) _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hmemR v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [steklovEigenvalue_def, steklovEigenvalue_def]; congr 1; ext s
  simp only [mem_steklovUpperBounds_iff]; constructor
  · rintro ⟨W, hWdim, hWinj, hWbd⟩
    have hker : LinearMap.ker (res.comp W.subtype) = ⊥ := by
      rw [Submodule.eq_bot_iff]; exact fun ⟨f, hfW⟩ h ↦
        Subtype.ext (hWinj f hfW fun x hxB ↦ congrFun h ⟨x, hmemR x hxB⟩)
    refine ⟨W.map res, ?_, fun g hg h0 ↦ ?_, fun g hg ↦ ?_⟩
    · have h := LinearMap.finrank_range_add_finrank_ker (res.comp W.subtype)
      rw [hker, finrank_bot, add_zero, hWdim,
        show LinearMap.range (res.comp W.subtype) = W.map res by
          ext g; simp [Submodule.mem_map]] at h; exact h
    · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
      simp [hWinj f hfW fun x hxB ↦
        h0 ⟨x, hmemR x hxB⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩)]
    · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
      rw [hnorm_res f, edgeDirichletEnergy_def]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hWbd f hfW)
      change ∑ x : R, ∑ y : R, (if (G.induce R).Adj x y then (f x.val - f y.val) ^ 2 else 0) ≤ _
      rw [hadj f]
      exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 h1.2.2).elim; positivity; exact le_rfl]
  · rintro ⟨U, hUdim, hUinj, hUbd⟩
    refine ⟨U.map ext0, by rw [← (Submodule.equivMapOfInjective ext0
      (Function.LeftInverse.injective hres_ext0) U).finrank_eq, hUdim], fun f hf h0 ↦ ?_,
      fun f hf ↦ ?_⟩
    · obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      simp [hUinj g hgU fun x hxB ↦ by
        simpa [ext0, x.property] using h0 x.val (Finset.mem_filter.mp hxB).2]
    · obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      have he : G.edgeDirichletEnergy (ext0 g) = (G.induce R).edgeDirichletEnergy g := by
        rw [edgeDirichletEnergy_def, edgeDirichletEnergy_def]; congr 1
        simp_rw [show ∀ x y : V, (if G.Adj x y then (ext0 g x - ext0 g y) ^ 2 else 0) =
            if x ∈ R ∧ y ∈ R ∧ G.Adj x y then (ext0 g x - ext0 g y) ^ 2 else 0 from fun x y ↦ by
          by_cases hadj' : G.Adj x y
          · by_cases hx : x ∈ R
            · rcases hx with ⟨u, huB, hxu⟩
              have hy : y ∈ R := ⟨u, huB, hadj'.symm.reachable.trans hxu⟩
              simp [hadj', show x ∈ R from ⟨u, huB, hxu⟩, hy]
            · have hy : y ∉ R := fun ⟨u, huB, hyu⟩ ↦ hx ⟨u, huB, hadj'.reachable.trans hyu⟩
              simp [hadj', hx, hy, ext0]
          · simp [hadj']]
        rw [← hadj (ext0 g)]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          simp [ext0, x.property, y.property]
      rw [he, ← hnorm_res (ext0 g), hres_ext0]; exact hUbd g hgU

/-- Principal submatrix interlacing upper bound on `σ_{i+1}(G, B)` under boundary reachability. -/
theorem steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue_of_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (hreach : ∀ x : V, ∃ u ∈ B, G.Reachable x u) (i : Fin (Fintype.card B)) :
    G.steklovEigenvalue B (i.val + 1) ≤ G.laplacianPrincipalSubmatrixEigenvalue B i := by
  have hiB : i.val < #B := by simpa only [Fintype.card_coe] using i.isLt
  refine le_of_tendsto
    (G.tendsto_penalizedEigenvalue_steklovEigenvalue hreach
      (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ B))) i) hiB) ?_
  exact Filter.Eventually.of_forall fun r ↦
    G.penalizedEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue B r i

/-- **Unconditional principal submatrix interlacing upper bound**: for any finite simple graph `G`,
boundary `B ⊆ V`, and `i : Fin (Fintype.card B)`, `σ_{i+1}(G, B) ≤ μ_i(L_G[B, B])`. -/
theorem steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (i : Fin (Fintype.card B)) :
    G.steklovEigenvalue B (i.val + 1) ≤ G.laplacianPrincipalSubmatrixEigenvalue B i := by
  classical
  let R : Set V := {x : V | ∃ u ∈ B, G.Reachable x u}
  let B_R : Finset R := Finset.univ.filter (fun x : R ↦ (x : V) ∈ B)
  have hreachR : ∀ x : R, ∃ u ∈ B_R, (G.induce R).Reachable x u := fun ⟨x, u, huB, hxu⟩ ↦ by
    obtain ⟨p⟩ := hxu
    have lift : ∀ {a b : V} (q : G.Walk a b) (hb : b ∈ B),
        (G.induce R).Reachable ⟨a, ⟨b, hb, q.reachable⟩⟩ ⟨b, ⟨b, hb, Reachable.refl b⟩⟩ := by
      intro a b q hb
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b hac q ih =>
        exact (@Adj.reachable _ (G.induce R)
          ⟨a, ⟨b, hb, (Walk.cons hac q).reachable⟩⟩ ⟨c, ⟨b, hb, q.reachable⟩⟩ hac).trans (ih hb)
    exact ⟨⟨u, ⟨u, huB, Reachable.refl u⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, lift p huB⟩
  let eB : B ≃ B_R :=
    { toFun x := ⟨⟨x.val, ⟨x.val, x.property, Reachable.refl x.val⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      invFun y := ⟨y.val.val, (Finset.mem_filter.mp y.property).2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  have hdegR : ∀ u : B, (G.induce R).degree (eB u).val = G.degree u.val := fun u ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    exact Finset.card_bij (fun y _ ↦ y.val)
      (fun y hy ↦ by simpa [SimpleGraph.mem_neighborFinset, eB] using hy)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ by
        have hadj : G.Adj u.val y := (G.mem_neighborFinset u.val y).mp hy
        exact ⟨⟨y, ⟨u.val, u.property, hadj.symm.reachable⟩⟩,
          by simpa [SimpleGraph.mem_neighborFinset, eB] using hadj, rfl⟩)
  have hmat : (G.induce R).laplacianPrincipalSubmatrix B_R =
      (G.laplacianPrincipalSubmatrix B).reindex eB eB := by
    ext x y
    simp only [laplacianPrincipalSubmatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy
      have hdeg := hdegR (eB.symm x)
      rw [Equiv.apply_symm_apply] at hdeg
      simp [hdeg, eB]
    · have hne_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      have hne_base : x.val.val ≠ y.val.val := fun h ↦ hne_val (Subtype.ext h)
      simp [hne_val, hne_base, eB]
  let iR : Fin (Fintype.card B_R) := Fin.cast (Fintype.card_congr eB) i
  have heig : (G.induce R).laplacianPrincipalSubmatrixEigenvalue B_R iR =
      G.laplacianPrincipalSubmatrixEigenvalue B i := by
    rw [laplacianPrincipalSubmatrixEigenvalue_def, laplacianPrincipalSubmatrixEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr hmat
        ((G.induce R).isHermitian_laplacianPrincipalSubmatrix B_R)
        ((G.isHermitian_laplacianPrincipalSubmatrix B).reindex eB),
      Matrix.IsHermitian.eigenvaluesInc_reindex]
    rfl
  rw [G.steklovEigenvalue_eq_induce_reachable_boundary B (i.val + 1), ← heig]
  exact (G.induce R).steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue_of_reachable
    hreachR iR

/-- When `B` is an independent set of `G`, `L_G[B, B]` is the diagonal matrix of boundary vertex
degrees. -/
theorem laplacianPrincipalSubmatrix_eq_diagonal_of_isIndepSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : G.IsIndepSet (B : Set V)) :
    G.laplacianPrincipalSubmatrix B = Matrix.diagonal (fun u : B ↦ (G.degree u.val : ℝ)) := by
  ext u v
  rw [laplacianPrincipalSubmatrix_def, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hval : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    have hnotadj : ¬ G.Adj u.val v.val := hB u.property v.property hval
    simp [huv, hval, hnotadj]

/-- When `B` is an independent set and `e : Fin #B ≃ B` orders `B` by nondecreasing degree, the
`i`-th eigenvalue of `L_G[B, B]` equals `deg_G(e i)`. -/
theorem laplacianPrincipalSubmatrixEigenvalue_eq_degree_of_isIndepSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (hB : G.IsIndepSet (B : Set V))
    (e : Fin #B ≃ B) (he : Monotone (fun i ↦ G.degree (e i).val)) (i : Fin #B) :
    G.laplacianPrincipalSubmatrixEigenvalue B (Fin.cast (Fintype.card_coe B).symm i) =
      (G.degree (e i).val : ℝ) := by
  have hdiag : (G.laplacianPrincipalSubmatrix B).reindex e.symm e.symm =
      Matrix.diagonal (fun j : Fin #B ↦ (G.degree (e j).val : ℝ)) := by
    rw [G.laplacianPrincipalSubmatrix_eq_diagonal_of_isIndepSet hB]
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, e.injective.ne hab]
  have hd : Monotone (fun j : Fin #B ↦ (G.degree (e j).val : ℝ)) :=
    fun _ _ h ↦ Nat.cast_le.mpr (he h)
  have hre := Matrix.IsHermitian.eigenvaluesInc_reindex
    (G.isHermitian_laplacianPrincipalSubmatrix B) e.symm
    (Fin.cast (Fintype.card_fin #B).symm i)
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hdiag
    ((G.isHermitian_laplacianPrincipalSubmatrix B).reindex e.symm)
    (Matrix.isHermitian_diagonal _)) (Fin.cast (Fintype.card_fin #B).symm i)
  rw [Matrix.IsHermitian.eigenvaluesInc_diagonal hd] at hcongr
  rw [laplacianPrincipalSubmatrixEigenvalue_def]
  have hidx : Fin.cast (Fintype.card_congr e.symm).symm (Fin.cast (Fintype.card_fin #B).symm i) =
      Fin.cast (Fintype.card_coe B).symm i := Fin.ext rfl
  rw [← hidx, ← hre, hcongr]; rfl

end PrincipalSubmatrixAndIndependentSet

section IndependentBoundaryDegreeBound
variable {V : Type*} [Fintype V]

/-- **Unconditional independent-boundary degree bound**: if `B` is an independent set of `G` and
`e : Fin #B ≃ B` sorts boundary vertices by nondecreasing degree, then `σ_{i+1}(G, B) ≤ deg_G(e i)`
for all `i : Fin #B`. -/
theorem steklovEigenvalue_le_degree_of_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hB : G.IsIndepSet (B : Set V))
    (e : Fin #B ≃ B) (he : Monotone (fun i ↦ G.degree (e i).val)) (i : Fin #B) :
    G.steklovEigenvalue B (i.val + 1) ≤ (G.degree (e i).val : ℝ) := by
  classical
  have h := G.steklovEigenvalue_le_laplacianPrincipalSubmatrixEigenvalue B
    (Fin.cast (Fintype.card_coe B).symm i)
  rwa [G.laplacianPrincipalSubmatrixEigenvalue_eq_degree_of_isIndepSet hB e he i] at h

end IndependentBoundaryDegreeBound

section ConcreteWitnesses

/-- Sharpness witness on `K_2` for the minimum boundary degree bound: `σ_2(K_2, V) = 2 =
(2 / (2 - 1)) * δ_V(K_2)`. -/
theorem steklovEigenvalue_two_top_fin_two_eq_minBoundaryDegree_bound :
    (⊤ : SimpleGraph (Fin 2)).steklovEigenvalue Finset.univ 2 =
      ((#(Finset.univ : Finset (Fin 2)) : ℝ) / ((#(Finset.univ : Finset (Fin 2)) : ℝ) - 1)) *
        ((⊤ : SimpleGraph (Fin 2)).minBoundaryDegree Finset.univ Finset.univ_nonempty : ℝ) := by
  rw [steklovEigenvalue_two_top_univ (n := 2) le_rfl]
  have hmin : (⊤ : SimpleGraph (Fin 2)).minBoundaryDegree Finset.univ Finset.univ_nonempty = 1 := by
    rw [minBoundaryDegree_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp))
      (Finset.le_inf' _ _ fun x _ ↦ by simp)
  rw [hmin]; norm_num

/-- Sharpness witness on `K_3` for the minimum boundary degree bound: `σ_2(K_3, V) = 3 =
(3 / (3 - 1)) * δ_V(K_3)`. -/
theorem steklovEigenvalue_two_top_fin_three_eq_minBoundaryDegree_bound :
    (⊤ : SimpleGraph (Fin 3)).steklovEigenvalue Finset.univ 2 =
      ((#(Finset.univ : Finset (Fin 3)) : ℝ) / ((#(Finset.univ : Finset (Fin 3)) : ℝ) - 1)) *
        ((⊤ : SimpleGraph (Fin 3)).minBoundaryDegree Finset.univ Finset.univ_nonempty : ℝ) := by
  rw [steklovEigenvalue_two_top_univ (n := 3) (by omega)]
  have hmin : (⊤ : SimpleGraph (Fin 3)).minBoundaryDegree Finset.univ Finset.univ_nonempty = 2 := by
    rw [minBoundaryDegree_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans_eq (by simp))
      (Finset.le_inf' _ _ fun x _ ↦ by simp)
  rw [hmin]; norm_num

/-- Full-boundary sharpness for the principal submatrix interlacing bound (including `K_2` and
`K_3`): when `B = Finset.univ`, `σ_{i+1}(G, V) = μ_i(L_G[V, V])` for every `i`. -/
theorem steklovEigenvalue_univ_eq_laplacianPrincipalSubmatrixEigenvalue {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Finset.univ : Finset V))) :
    G.steklovEigenvalue Finset.univ (i.val + 1) =
      G.laplacianPrincipalSubmatrixEigenvalue Finset.univ i := by
  let e : V ≃ (Finset.univ : Finset V) :=
    { toFun x := ⟨x, Finset.mem_univ x⟩, invFun x := x.val, left_inv _ := rfl, right_inv _ := rfl }
  have hmat : G.laplacianPrincipalSubmatrix Finset.univ = (G.lapMatrix ℝ).reindex e e := by
    ext x y; rfl
  have hiV : i.val < Fintype.card V := by simpa using i.isLt
  rw [G.steklovEigenvalue_univ_eq_eigenvaluesInc hiV, laplacianPrincipalSubmatrixEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (G.isHermitian_laplacianPrincipalSubmatrix Finset.univ)
      ((G.isHermitian_lapMatrix ℝ).reindex e),
    Matrix.IsHermitian.eigenvaluesInc_reindex]
  rfl

/-- Concrete independent-boundary sharpness witness on the 3-vertex path `P_3` (`0 - 1 - 2`) with
independent boundary `B = {0, 2}`: both boundary degrees equal `1` and `σ_2(P_3, {0, 2}) = 1`,
attaining equality in the independent-boundary degree bound and principal submatrix bound. -/
theorem exists_sharp_indepSet_steklov_bound_fin_three :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (B : Finset (Fin 3)) (hB : #B = 2)
      (e : Fin #B ≃ B),
      G.IsIndepSet (B : Set (Fin 3)) ∧ Monotone (fun i ↦ G.degree (e i).val) ∧
        G.steklovEigenvalue B 2 = (G.degree (e ⟨1, by omega⟩).val : ℝ) := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  let B : Finset (Fin 3) := {0, 2}
  have hcardB : #B = 2 := by decide
  let e : Fin #B ≃ B :=
    { toFun i := if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      invFun x := if x.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      left_inv i := by
        rcases i with ⟨v, hv⟩; rw [hcardB] at hv; interval_cases v <;> simp
      right_inv x := by
        rcases x with ⟨v, hv⟩
        have hv' : v = 0 ∨ v = 2 := by simpa [B] using hv
        rcases hv' with rfl | rfl <;> simp }
  have hind : G.IsIndepSet (B : Set (Fin 3)) := by
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 2 := by simpa [B] using ha
    have hb' : b = 0 ∨ b = 2 := by simpa [B] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [G] at hab ⊢
  have hdeg0 : G.degree 0 = 1 := by decide
  have hdeg2 : G.degree 2 = 1 := by decide
  have he_deg : ∀ i : Fin #B, G.degree (e i).val = 1 := fun i ↦ by
    rcases i with ⟨v, hv⟩; rw [hcardB] at hv
    interval_cases v
    · change G.degree 0 = 1; exact hdeg0
    · change G.degree 2 = 1; exact hdeg2
  have hmono : Monotone (fun i : Fin #B ↦ G.degree (e i).val) := fun i j _ ↦ by
    dsimp only; rw [he_deg i, he_deg j]
  refine ⟨G, inferInstance, B, hcardB, e, hind, hmono, ?_⟩
  have hle : G.steklovEigenvalue B 2 ≤ (G.degree (e ⟨1, by omega⟩).val : ℝ) :=
    G.steklovEigenvalue_le_degree_of_isIndepSet hind e hmono ⟨1, by omega⟩
  rw [he_deg ⟨1, by omega⟩, Nat.cast_one] at hle ⊢
  refine le_antisymm hle ?_
  rw [G.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero (by omega)]
  refine le_csInf ⟨G.steklovRayleigh B ![1, 0, -1], ![1, 0, -1], by simp [B],
      ⟨0, by decide, by simp⟩, rfl⟩ fun _ ⟨f, hsum, hne, hr⟩ ↦ ?_
  rw [← hr, steklovRayleigh_def, le_div_iff₀ ((boundaryNormSq_pos_iff B f).mpr hne), one_mul]
  have hf2 : f 2 = -f 0 := by
    have h02 : f 0 + f 2 = 0 := by simpa [B] using hsum
    linarith
  have he : G.edgeDirichletEnergy f = (f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 := by
    rw [edgeDirichletEnergy_def, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, G]
    ring
  have hb : boundaryNormSq B f = (f 0) ^ 2 + (f 2) ^ 2 := by simp [boundaryNormSq_def, B]
  rw [he, hb, hf2]
  nlinarith [sq_nonneg (f 1)]

end ConcreteWitnesses

end SimpleGraph
