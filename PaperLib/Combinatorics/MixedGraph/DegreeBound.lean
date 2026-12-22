module

public import PaperLib.Combinatorics.MixedGraph.HermitianSpectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Maximum-Degree Eigenvalue Bounds, Equality Characterization, and Triangle Witnesses

This module establishes the general and unimodular maximum-degree bounds on the eigenvalues of the
$\alpha$-Hermitian adjacency matrix $H_\alpha(X)$ of a finite nonempty mixed graph, characterizes
equality for the largest eigenvalue on connected mixed graphs, and evaluates the characteristic
polynomials, sorted eigenvalues, and $\alpha$-spectra on concrete $2$- and $3$-vertex benchmark
mixed graphs:

1. **General-$\alpha$ and unit-modulus maximum-degree bounds**:
   `MixedGraph.abs_hermitianEigenvalues_le_max_one_norm_mul_maxDegree`,
   `MixedGraph.abs_hermitianEigenvalues₀_le_max_one_norm_mul_maxDegree`,
   `MixedGraph.abs_hermitianEigenvalues_le_maxDegree`, and
   `MixedGraph.abs_hermitianEigenvalues₀_le_maxDegree`, together with sharpness of `‖α‖ = 1` on
   `MixedGraph.singleArcFinTwo`.
2. **Three-vertex monostore and non-monostore witnesses (`Fin 3`)**:
   explicit characteristic polynomials, diagonal gauge matrices, sorted eigenvalue tuples, and
   $\alpha$-spectra on `MixedGraph.directedTriangle` (at `exp (2 * π * I / 3)` and `Complex.I`) and
   `MixedGraph.mixedTriangle` (at `-1` and `Complex.I`).
3. **Connected equality characterization for the largest eigenvalue**:
   `MixedGraph.hermitianEigenvalues₀_zero_eq_maxDegree_iff` proving that for a connected finite
   nonempty mixed graph `X` and `‖α‖ = 1`, the largest eigenvalue of `X.hermitianAdjMatrix α`
   equals `Δ = max_u X.degree u` if and only if `X.underlyingGraph` is `Δ`-regular and `X` is
   $\alpha$-monostore, contrasted with `MixedGraph.mixedTriangle` at `Complex.I` where the minimum
   eigenvalue equals `-Δ = -2` without $\alpha$-monostoricity.

## Main declarations

- `MixedGraph.abs_hermitianEigenvalues_le_max_one_norm_mul_maxDegree`,
  `MixedGraph.abs_hermitianEigenvalues₀_le_max_one_norm_mul_maxDegree`,
  `MixedGraph.abs_hermitianEigenvalues_le_maxDegree`,
  `MixedGraph.abs_hermitianEigenvalues₀_le_maxDegree`,
  `MixedGraph.abs_mem_alphaSpectrum_le_maxDegree`
- `MixedGraph.singleArcFinTwo`, `MixedGraph.charpoly_hermitianAdjMatrix_singleArcFinTwo`,
  `MixedGraph.hermitianEigenvalues₀_singleArcFinTwo`,
  `MixedGraph.norm_mem_alphaSpectrum_singleArcFinTwo`
- `MixedGraph.charpoly_hermitianAdjMatrix_directedTriangle`,
  `MixedGraph.directedTriangle_isMonostore_exp_two_pi_I_div_three`,
  `MixedGraph.hermitianEigenvalues₀_directedTriangle_exp_two_pi_I_div_three`,
  `MixedGraph.directedTriangle_alphaSpectrum_exp_two_pi_I_div_three`,
  `MixedGraph.hermitianEigenvalues₀_directedTriangle_I`,
  `MixedGraph.not_isMonostore_directedTriangle_I`, `MixedGraph.directedTriangle_alphaSpectrum_I_ne`
- `MixedGraph.charpoly_hermitianAdjMatrix_mixedTriangle`,
  `MixedGraph.mixedTriangle_isMonostore_neg_one`,
  `MixedGraph.hermitianEigenvalues₀_mixedTriangle_neg_one`,
  `MixedGraph.mixedTriangle_alphaSpectrum_neg_one`,
  `MixedGraph.hermitianEigenvalues₀_mixedTriangle_I`,
  `MixedGraph.not_isMonostore_mixedTriangle_I`, `MixedGraph.mixedTriangle_alphaSpectrum_I_ne`
- `MixedGraph.hermitianEigenvalues₀_zero_eq_maxDegree_iff`,
  `MixedGraph.hermitianEigenvalues₀_mixedTriangle_I_two`,
  `MixedGraph.mixedTriangle_min_eigenvalue_eq_neg_maxDegree_not_isMonostore`

## References

* Omar Alomari, Mohammad Abudayah, Manal Ghanem, *The $\gamma$-Signless Laplacian Adjacency
  Matrix of Mixed Graphs*, arXiv:2205.12359 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace MixedGraph

/-! ### 1. Maximum-Degree Eigenvalue Bounds (`α : ℂ` and `‖α‖ = 1`) -/

section DegreeBounds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {X : MixedGraph V} {α : ℂ}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- **General-$\alpha$ maximum-degree bound (`hermitianEigenvalues`)**: for any `α : ℂ` on a finite
nonempty mixed graph `X`, every eigenvalue satisfies
`|X.hermitianEigenvalues α v| ≤ max 1 ‖α‖ * max_u X.degree u`. -/
theorem abs_hermitianEigenvalues_le_max_one_norm_mul_maxDegree (v : V) :
    |X.hermitianEigenvalues α v| ≤
      max 1 ‖α‖ * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  let hH := X.isHermitian_hermitianAdjMatrix α
  let x : V → ℂ := ⇑(hH.eigenvectorBasis v)
  have hx : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero v)
  have hHx : X.hermitianAdjMatrix α *ᵥ x = (X.hermitianEigenvalues α v : ℂ) • x := by
    simpa [hermitianEigenvalues_def, Complex.real_smul, x] using hH.mulVec_eigenvectorBasis v
  obtain ⟨u₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun w ↦ ‖x w‖) Finset.univ_nonempty
  have hxpos : 0 < ‖x u₀‖ := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
    exact (norm_pos_iff.mpr hw).trans_le (hmax w (Finset.mem_univ w))
  have hrow := congrFun hHx u₀
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← Finset.sum_subset
    (Finset.subset_univ (X.underlyingGraph.neighborFinset u₀)) fun w _ hw ↦ by
      rw [X.underlyingGraph.mem_neighborFinset] at hw
      rw [X.hermitianAdjMatrix_of_not_adj α hw, zero_mul]] at hrow
  have hc_nonneg : 0 ≤ max 1 ‖α‖ := zero_le_one.trans (le_max_left 1 ‖α‖)
  have hbound : |X.hermitianEigenvalues α v| * ‖x u₀‖ ≤
      (max 1 ‖α‖ * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ))) * ‖x u₀‖ := by
    calc |X.hermitianEigenvalues α v| * ‖x u₀‖
        = ‖(X.hermitianEigenvalues α v : ℂ) * x u₀‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ w ∈ X.underlyingGraph.neighborFinset u₀, ‖X.hermitianAdjMatrix α u₀ w * x w‖ := by
            rw [← hrow]; exact norm_sum_le _ _
      _ ≤ ∑ _w ∈ X.underlyingGraph.neighborFinset u₀, max 1 ‖α‖ * ‖x u₀‖ :=
            Finset.sum_le_sum fun w hw ↦ by
              rw [norm_mul]
              exact mul_le_mul
                (X.norm_hermitianAdjMatrix_apply_le_max_one_norm α
                  ((X.underlyingGraph.mem_neighborFinset u₀ w).mp hw))
                (hmax w (Finset.mem_univ w)) (norm_nonneg _) hc_nonneg
      _ = (max 1 ‖α‖ * (X.degree u₀ : ℝ)) * ‖x u₀‖ := by
            rw [Finset.sum_const, nsmul_eq_mul, X.underlyingGraph.card_neighborFinset_eq_degree,
              ← degree_def]; ring
      _ ≤ (max 1 ‖α‖ * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ))) *
            ‖x u₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun u ↦ (X.degree u : ℝ)) (Finset.mem_univ u₀)) hc_nonneg)
              (norm_nonneg _)
  exact le_of_mul_le_mul_right hbound hxpos

/-- **General-$\alpha$ maximum-degree bound (`hermitianEigenvalues₀`)**: for any `α : ℂ` on a
finite nonempty mixed graph `X`, every sorted eigenvalue satisfies
`|X.hermitianEigenvalues₀ α i| ≤ max 1 ‖α‖ * max_u X.degree u`. -/
theorem abs_hermitianEigenvalues₀_le_max_one_norm_mul_maxDegree (i : Fin (Fintype.card V)) :
    |X.hermitianEigenvalues₀ α i| ≤
      max 1 ‖α‖ * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : X.hermitianEigenvalues₀ α i = X.hermitianEigenvalues α (e i) := by
    simp [hermitianEigenvalues_def, hermitianEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, e]
  exact heq ▸ X.abs_hermitianEigenvalues_le_max_one_norm_mul_maxDegree (e i)

/-- Every `μ ∈ X.alphaSpectrum α` satisfies `|μ| ≤ max 1 ‖α‖ * max_u X.degree u`. -/
theorem abs_mem_alphaSpectrum_le_max_one_norm_mul_maxDegree {μ : ℝ} (hμ : μ ∈ X.alphaSpectrum α) :
    |μ| ≤ max 1 ‖α‖ * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hμ
  exact X.abs_hermitianEigenvalues₀_le_max_one_norm_mul_maxDegree i

/-- **Maximum-degree eigenvalue bound (`hermitianEigenvalues`)** when `‖α‖ = 1`. -/
theorem abs_hermitianEigenvalues_le_maxDegree (hα : ‖α‖ = 1) (v : V) :
    |X.hermitianEigenvalues α v| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  simpa [hα] using X.abs_hermitianEigenvalues_le_max_one_norm_mul_maxDegree (α := α) v

/-- **Maximum-degree eigenvalue bound (`hermitianEigenvalues₀`)** when `‖α‖ = 1`. -/
theorem abs_hermitianEigenvalues₀_le_maxDegree (hα : ‖α‖ = 1) (i : Fin (Fintype.card V)) :
    |X.hermitianEigenvalues₀ α i| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  simpa [hα] using X.abs_hermitianEigenvalues₀_le_max_one_norm_mul_maxDegree (α := α) i

/-- Every `μ ∈ X.alphaSpectrum α` satisfies `|μ| ≤ max_u X.degree u` when `‖α‖ = 1`. -/
theorem abs_mem_alphaSpectrum_le_maxDegree (hα : ‖α‖ = 1) {μ : ℝ} (hμ : μ ∈ X.alphaSpectrum α) :
    |μ| ≤ Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  simpa [hα] using X.abs_mem_alphaSpectrum_le_max_one_norm_mul_maxDegree hμ

end DegreeBounds

/-! ### 2. Factored Characteristic Polynomial Helper and Single-Arc Sharpness on `Fin 2` -/

private lemma hermitianEigenvalues₀_eq_of_charpoly_eq_prod {n : ℕ} (X : MixedGraph (Fin n))
    (α : ℂ) [DecidableRel X.digon.Adj] [DecidableRel X.arc] {v : Fin n → ℝ} (hv : Antitone v)
    (hcp : (X.hermitianAdjMatrix α).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (v i : ℂ))) :
    List.ofFn (X.hermitianEigenvalues₀ α) = List.ofFn v := by
  have hroots : (X.hermitianAdjMatrix α).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ (v i : ℂ)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hermitianEigenvalues₀_def, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots,
    Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
  simp only [Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hv.sortedGE_ofFn

section SingleArcSharpness

/-- The single-arc mixed graph `0 → 1` on `Fin 2`. -/
def singleArcFinTwo : MixedGraph (Fin 2) :=
  ⟨⊥, fun u v ↦ u = 0 ∧ v = 1, by decide, fun _ _ h ↦ h.elim⟩

/-- Decidability of digon adjacency on `singleArcFinTwo`. -/
instance instDecidableRelSingleArcFinTwoDigonAdj : DecidableRel singleArcFinTwo.digon.Adj :=
  fun _ _ ↦ isFalse id

/-- Decidability of the arc relation on `singleArcFinTwo`. -/
instance instDecidableRelSingleArcFinTwoArc : DecidableRel singleArcFinTwo.arc :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- Every vertex of `singleArcFinTwo` has degree `1`. -/
@[simp] theorem degree_singleArcFinTwo (u : Fin 2) : singleArcFinTwo.degree u = 1 := by
  revert u; decide

/-- The maximum degree of `singleArcFinTwo` is `1`. -/
theorem maxDegree_singleArcFinTwo :
    Finset.univ.sup' Finset.univ_nonempty (fun u ↦ singleArcFinTwo.degree u) = 1 := by simp

/-- Characteristic polynomial of `singleArcFinTwo.hermitianAdjMatrix α` (`X^2 - ‖α‖^2`). -/
theorem charpoly_hermitianAdjMatrix_singleArcFinTwo (α : ℂ) :
    (singleArcFinTwo.hermitianAdjMatrix α).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, hermitianAdjMatrix_diag,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    singleArcFinTwo.hermitianAdjMatrix_of_arc α ⟨rfl, rfl⟩,
    singleArcFinTwo.hermitianAdjMatrix_of_arc_symm α ⟨rfl, rfl⟩,
    map_zero, sub_zero]
  calc Polynomial.X * Polynomial.X - (-Polynomial.C α) * (-Polynomial.C (star α))
      = Polynomial.X ^ 2 - Polynomial.C α * Polynomial.C (star α) := by ring
    _ = Polynomial.X ^ 2 - Polynomial.C (α * star α) := by rw [← Polynomial.C_mul]
    _ = Polynomial.X ^ 2 - Polynomial.C ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]

/-- Sorted eigenvalues `![‖α‖, -‖α‖]` of `singleArcFinTwo.hermitianAdjMatrix α`. -/
theorem hermitianEigenvalues₀_singleArcFinTwo (α : ℂ) :
    singleArcFinTwo.hermitianEigenvalues₀ α = ![‖α‖, -‖α‖] := by
  have hv : Antitone (![‖α‖, -‖α‖] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [neg_le_self (norm_nonneg α)]
  have hcp : (singleArcFinTwo.hermitianAdjMatrix α).charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((![‖α‖, -‖α‖] i : ℝ) : ℂ)) := by
    rw [charpoly_hermitianAdjMatrix_singleArcFinTwo, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, Complex.ofReal_pow,
      Polynomial.C_neg, Polynomial.C_pow]
    ring
  exact List.ofFn_inj.mp (hermitianEigenvalues₀_eq_of_charpoly_eq_prod singleArcFinTwo α hv hcp)

/-- The $\alpha$-spectrum of `singleArcFinTwo` is `{‖α‖, -‖α‖}`. -/
theorem alphaSpectrum_singleArcFinTwo (α : ℂ) :
    singleArcFinTwo.alphaSpectrum α = {‖α‖, -‖α‖} :=
  (congrArg (fun f : Fin 2 → ℝ ↦ Multiset.map f (0 ::ₘ {1}))
    (hermitianEigenvalues₀_singleArcFinTwo α)).trans (by simp)

/-- `‖α‖` belongs to `singleArcFinTwo.alphaSpectrum α` (showing unscaled `≤ max deg` fails when
`1 < ‖α‖`). -/
theorem norm_mem_alphaSpectrum_singleArcFinTwo (α : ℂ) :
    ‖α‖ ∈ singleArcFinTwo.alphaSpectrum α := by
  rw [alphaSpectrum_singleArcFinTwo]; simp

end SingleArcSharpness

/-! ### 3. Three-Vertex Witnesses (`directedTriangle`, `mixedTriangle`) -/

section ThreeVertexWitnesses

private lemma star_mul_self_of_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma adjMatrix_eq_top_of_underlyingGraph_eq_top {X : MixedGraph (Fin 3)}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (h : X.underlyingGraph = ⊤) :
    X.underlyingGraph.adjMatrix ℂ = (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ := by
  ext i j; simp [SimpleGraph.adjMatrix_apply, h]

/-- Characteristic polynomial of `directedTriangle.hermitianAdjMatrix α` (algebraic form). -/
theorem charpoly_hermitianAdjMatrix_directedTriangle_alg (α : ℂ) :
    (directedTriangle.hermitianAdjMatrix α).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (3 * α * star α) * Polynomial.X -
        Polynomial.C (α ^ 3 + star α ^ 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, hermitianAdjMatrix_diag,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    directedTriangle.hermitianAdjMatrix_of_arc α (by decide : (0 : Fin 3) + 1 = 1),
    directedTriangle.hermitianAdjMatrix_of_arc α (by decide : (1 : Fin 3) + 1 = 2),
    directedTriangle.hermitianAdjMatrix_of_arc α (by decide : (2 : Fin 3) + 1 = 0),
    directedTriangle.hermitianAdjMatrix_of_arc_symm α (by decide : (0 : Fin 3) + 1 = 1),
    directedTriangle.hermitianAdjMatrix_of_arc_symm α (by decide : (1 : Fin 3) + 1 = 2),
    directedTriangle.hermitianAdjMatrix_of_arc_symm α (by decide : (2 : Fin 3) + 1 = 0),
    map_zero, sub_zero, map_add, map_mul, map_pow, map_ofNat]; ring

/-- Characteristic polynomial of `directedTriangle.hermitianAdjMatrix α`:
`X^3 - 3‖α‖^2 X - 2 Re(α^3)`. -/
theorem charpoly_hermitianAdjMatrix_directedTriangle (α : ℂ) :
    (directedTriangle.hermitianAdjMatrix α).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((3 * ‖α‖ ^ 2 : ℝ) : ℂ) * Polynomial.X -
        Polynomial.C ((2 * (α ^ 3).re : ℝ) : ℂ) := by
  have h1 : 3 * α * star α = ((3 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have h2 : α ^ 3 + star α ^ 3 = ((2 * (α ^ 3).re : ℝ) : ℂ) := by
    rw [← star_pow, Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [charpoly_hermitianAdjMatrix_directedTriangle_alg, h1, h2]

/-- Sorted eigenvalues `![2, -1, -1]` of `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`. -/
theorem hermitianEigenvalues₀_ofSimpleGraph_top_fin_three (α : ℂ) :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).hermitianEigenvalues₀ α = ![2, -1, -1] := by
  have hmat : (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).hermitianAdjMatrix α =
      directedTriangle.hermitianAdjMatrix 1 := by
    ext i j; rw [hermitianAdjMatrix_ofSimpleGraph, hermitianAdjMatrix_one]
    simp [SimpleGraph.adjMatrix_apply, underlyingGraph_directedTriangle]
  have hv : Antitone (![2, -1, -1] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hcp : ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).hermitianAdjMatrix α).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C ((![2, -1, -1] i : ℝ) : ℂ)) := by
    rw [hmat, charpoly_hermitianAdjMatrix_directedTriangle_alg, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, star_one, one_pow, mul_one, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_one, map_add, map_neg, map_one, map_ofNat]; ring
  exact List.ofFn_inj.mp (hermitianEigenvalues₀_eq_of_charpoly_eq_prod _ α hv hcp)

/-- The $\alpha$-spectrum of `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is `{2, -1, -1}`. -/
theorem alphaSpectrum_ofSimpleGraph_top_fin_three (α : ℂ) :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum α = {2, -1, -1} :=
  (congrArg (fun f : Fin 3 → ℝ ↦ Multiset.map f (0 ::ₘ 1 ::ₘ {2}))
    (hermitianEigenvalues₀_ofSimpleGraph_top_fin_three α)).trans (by simp)

/-- `(0 : ℝ)` does not belong to `(ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum α`. -/
theorem zero_notMem_alphaSpectrum_ofSimpleGraph_top_fin_three (α : ℂ) :
    (0 : ℝ) ∉ (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum α := by
  rw [alphaSpectrum_ofSimpleGraph_top_fin_three]; norm_num

private lemma norm_exp_two_pi_I_div_three :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I / 3)‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  exact heq ▸ Complex.norm_exp_ofReal_mul_I _

private lemma exp_two_pi_I_div_three_pow_three :
    Complex.exp (2 * ↑Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_natCast_mul]
  have heq : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_two_pi_mul_I]

/-- Explicit unitary diagonal gauge conjugation `H_γ(C⃗_3) = Sᴴ A(K_3) S` for
`S = diagonal ![1, γ, γ^2]` at `γ = exp (2 * π * I / 3)`. -/
theorem hermitianAdjMatrix_directedTriangle_exp_two_pi_I_div_three :
    let γ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 3)
    directedTriangle.hermitianAdjMatrix γ =
      (Matrix.diagonal ![1, γ, γ ^ 2])ᴴ * (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ *
        Matrix.diagonal ![1, γ, γ ^ 2] := by
  intro γ
  have hγ : ‖γ‖ = 1 := norm_exp_two_pi_I_div_three
  have hγ3 : γ ^ 3 = 1 := exp_two_pi_I_div_three_pow_three
  have hunit : star γ * γ = 1 := star_mul_self_of_unit hγ
  let s : Fin 3 → ℂ := ![1, γ, γ ^ 2]
  set B := (Matrix.diagonal s)ᴴ * (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ * Matrix.diagonal s with hB
  have htop_herm : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ).IsHermitian := by
    ext i j; simp [SimpleGraph.adjMatrix_apply, eq_comm]
  have h01 : directedTriangle.hermitianAdjMatrix γ 0 1 = B 0 1 := by
    rw [hB, directedTriangle.hermitianAdjMatrix_of_arc γ (by decide),
      Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp [s]
  have h02 : directedTriangle.hermitianAdjMatrix γ 0 2 = B 0 2 := by
    rw [hB, directedTriangle.hermitianAdjMatrix_of_arc_symm γ (by decide),
      Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [SimpleGraph.top_adj, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, s,
      Matrix.cons_val_zero, star_one, one_mul, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    calc star γ = star γ * γ ^ 3 := by rw [hγ3, mul_one]
      _ = (star γ * γ) * γ ^ 2 := by ring
      _ = γ ^ 2 := by rw [hunit, one_mul]
  have h12 : directedTriangle.hermitianAdjMatrix γ 1 2 = B 1 2 := by
    rw [hB, directedTriangle.hermitianAdjMatrix_of_arc γ (by decide),
      Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [SimpleGraph.top_adj, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, s,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
    calc γ = (star γ * γ) * γ := by rw [hunit, one_mul]
      _ = star γ * γ ^ 2 := by ring
  have hsym : ∀ i j : Fin 3, directedTriangle.hermitianAdjMatrix γ i j = B i j →
      directedTriangle.hermitianAdjMatrix γ j i = B j i := fun i j hij ↦ by
    rw [← (directedTriangle.isHermitian_hermitianAdjMatrix γ).apply j i, hB,
      ← (Matrix.isHermitian_conjTranspose_mul_mul (Matrix.diagonal s) htop_herm).apply j i, ← hB,
      hij]
  have hdiag : ∀ i : Fin 3, directedTriangle.hermitianAdjMatrix γ i i = B i i := fun i ↦ by
    rw [hB, hermitianAdjMatrix_diag, Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply,
      SimpleGraph.adjMatrix_apply]; simp
  ext i j; fin_cases i <;> fin_cases j
  exacts [hdiag 0, h01, h02, hsym 0 1 h01, hdiag 1, h12, hsym 0 2 h02, hsym 1 2 h12, hdiag 2]

/-- At `γ = exp (2 * π * I / 3)`, `directedTriangle` is `γ`-monostore. -/
theorem directedTriangle_isMonostore_exp_two_pi_I_div_three :
    directedTriangle.IsMonostore (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) := by
  set γ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 3)
  have hγ : ‖γ‖ = 1 := norm_exp_two_pi_I_div_three
  refine (directedTriangle.isMonostore_iff_exists_unitary_diagonal_conj_adjMatrix hγ).mpr
    ⟨![1, γ, γ ^ 2], fun i ↦ by fin_cases i <;> simp [hγ], ?_⟩
  rw [adjMatrix_eq_top_of_underlyingGraph_eq_top underlyingGraph_directedTriangle]
  exact hermitianAdjMatrix_directedTriangle_exp_two_pi_I_div_three

/-- At `γ = exp (2 * π * I / 3)`, `directedTriangle` has sorted eigenvalues `![2, -1, -1]`. -/
theorem hermitianEigenvalues₀_directedTriangle_exp_two_pi_I_div_three :
    directedTriangle.hermitianEigenvalues₀ (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) =
      ![2, -1, -1] := by
  refine (directedTriangle_isMonostore_exp_two_pi_I_div_three.hermitianEigenvalues₀_eq
    norm_exp_two_pi_I_div_three).trans ?_
  exact (hermitianEigenvalues₀_congr _ (congrArg ofSimpleGraph underlyingGraph_directedTriangle)
    ).trans (hermitianEigenvalues₀_ofSimpleGraph_top_fin_three _)

/-- At `γ = exp (2 * π * I / 3)`, `directedTriangle` and `⊤ : SimpleGraph (Fin 3)` have equal
$\gamma$-spectra (with algebraic multiplicity). -/
theorem directedTriangle_alphaSpectrum_exp_two_pi_I_div_three :
    directedTriangle.alphaSpectrum (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) =
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum
        (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) :=
  (directedTriangle_isMonostore_exp_two_pi_I_div_three.alphaSpectrum_eq_ofSimpleGraph
    norm_exp_two_pi_I_div_three).trans
    (alphaSpectrum_congr _ (congrArg ofSimpleGraph underlyingGraph_directedTriangle))

/-- At `Complex.I`, the sorted eigenvalues of `directedTriangle` are `![√3, 0, -√3]`. -/
theorem hermitianEigenvalues₀_directedTriangle_I :
    directedTriangle.hermitianEigenvalues₀ Complex.I = ![Real.sqrt 3, 0, -Real.sqrt 3] := by
  have hv : Antitone (![Real.sqrt 3, 0, -Real.sqrt 3] : Fin 3 → ℝ) := fun i j hij ↦ by
    have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    fin_cases i <;> fin_cases j <;> simp_all
  have hcp : (directedTriangle.hermitianAdjMatrix Complex.I).charpoly =
      ∏ i : Fin 3,
        (Polynomial.X - Polynomial.C ((![Real.sqrt 3, 0, -Real.sqrt 3] i : ℝ) : ℂ)) := by
    have hI3 : (Complex.I ^ 3).re = 0 := by norm_num [pow_three]
    have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [charpoly_hermitianAdjMatrix_directedTriangle, Complex.norm_I, hI3, Fin.prod_univ_three]
    simp only [one_pow, mul_one, mul_zero, Complex.ofReal_zero, Complex.ofReal_ofNat, map_zero,
      sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Complex.ofReal_neg, map_neg]
    calc Polynomial.X ^ 3 - 3 * Polynomial.X
        = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C ((Real.sqrt 3 : ℂ) ^ 2)) := by
          rw [hsq, map_ofNat]; ring
      _ = (Polynomial.X - Polynomial.C (Real.sqrt 3 : ℂ)) * Polynomial.X *
            (Polynomial.X - -Polynomial.C (Real.sqrt 3 : ℂ)) := by rw [Polynomial.C_pow]; ring
  exact List.ofFn_inj.mp (hermitianEigenvalues₀_eq_of_charpoly_eq_prod _ Complex.I hv hcp)

/-- The `Complex.I`-spectrum of `directedTriangle` is `{√3, 0, -√3}`. -/
theorem alphaSpectrum_directedTriangle_I :
    directedTriangle.alphaSpectrum Complex.I = {Real.sqrt 3, 0, -Real.sqrt 3} :=
  (congrArg (fun f : Fin 3 → ℝ ↦ Multiset.map f (0 ::ₘ 1 ::ₘ {2}))
    hermitianEigenvalues₀_directedTriangle_I).trans (by simp)

/-- `(0 : ℝ)` belongs to `directedTriangle.alphaSpectrum Complex.I`. -/
theorem zero_mem_alphaSpectrum_directedTriangle_I :
    (0 : ℝ) ∈ directedTriangle.alphaSpectrum Complex.I := by
  rw [alphaSpectrum_directedTriangle_I]; simp

/-- At `Complex.I`, `directedTriangle` is not cospectral with its underlying simple graph. -/
theorem directedTriangle_alphaSpectrum_I_ne :
    directedTriangle.alphaSpectrum Complex.I ≠
      (ofSimpleGraph directedTriangle.underlyingGraph).alphaSpectrum Complex.I := by
  intro h
  have htop := h.trans (alphaSpectrum_congr Complex.I
    (congrArg ofSimpleGraph underlyingGraph_directedTriangle))
  exact zero_notMem_alphaSpectrum_ofSimpleGraph_top_fin_three Complex.I
    (htop ▸ zero_mem_alphaSpectrum_directedTriangle_I)

/-- `directedTriangle` is not `Complex.I`-monostore. -/
theorem not_isMonostore_directedTriangle_I : ¬ directedTriangle.IsMonostore Complex.I :=
  fun hm ↦ directedTriangle_alphaSpectrum_I_ne (hm.alphaSpectrum_eq_ofSimpleGraph Complex.norm_I)

/-- Characteristic polynomial of `mixedTriangle.hermitianAdjMatrix α`:
`X^3 - (1 + 2‖α‖^2) X - 2 Re(α^2)`. -/
theorem charpoly_hermitianAdjMatrix_mixedTriangle (α : ℂ) :
    (mixedTriangle.hermitianAdjMatrix α).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((1 + 2 * ‖α‖ ^ 2 : ℝ) : ℂ) * Polynomial.X -
        Polynomial.C ((2 * (α ^ 2).re : ℝ) : ℂ) := by
  have h1 : 1 + 2 * (α * star α) = ((1 + 2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have h2 : α ^ 2 + star α ^ 2 = ((2 * (α ^ 2).re : ℝ) : ℂ) := by
    rw [← star_pow, Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, hermitianAdjMatrix_diag,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    mixedTriangle.hermitianAdjMatrix_of_digon α (.inl ⟨rfl, rfl⟩),
    mixedTriangle.hermitianAdjMatrix_of_digon α (.inr ⟨rfl, rfl⟩),
    mixedTriangle.hermitianAdjMatrix_of_arc α (.inl ⟨rfl, rfl⟩),
    mixedTriangle.hermitianAdjMatrix_of_arc α (.inr ⟨rfl, rfl⟩),
    mixedTriangle.hermitianAdjMatrix_of_arc_symm α (.inl ⟨rfl, rfl⟩),
    mixedTriangle.hermitianAdjMatrix_of_arc_symm α (.inr ⟨rfl, rfl⟩),
    map_zero, sub_zero, map_one, ← h1, ← h2, map_add, map_mul, map_pow, map_ofNat]; ring

/-- Explicit unitary diagonal gauge conjugation `H_{-1}(C_3^mix) = Sᴴ A(K_3) S` for
`S = diagonal ![1, 1, -1]`. -/
theorem hermitianAdjMatrix_mixedTriangle_neg_one :
    mixedTriangle.hermitianAdjMatrix (-1) =
      (Matrix.diagonal (![1, 1, -1] : Fin 3 → ℂ))ᴴ * (⊤ : SimpleGraph (Fin 3)).adjMatrix ℂ *
        Matrix.diagonal (![1, 1, -1] : Fin 3 → ℂ) := by
  have hd : ∀ u v : Fin 3, mixedTriangle.digon.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := fun _ _ ↦ .rfl
  have ha : ∀ u v : Fin 3, mixedTriangle.arc u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := fun _ _ ↦ .rfl
  ext i j; rw [Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [hermitianAdjMatrix_apply, hd, ha]

/-- `mixedTriangle` is `(-1)`-monostore. -/
theorem mixedTriangle_isMonostore_neg_one : mixedTriangle.IsMonostore (-1) := by
  refine (mixedTriangle.isMonostore_iff_exists_unitary_diagonal_conj_adjMatrix
    (by simp : ‖(-1 : ℂ)‖ = 1)).mpr ⟨![1, 1, -1], fun i ↦ by fin_cases i <;> simp, ?_⟩
  rw [adjMatrix_eq_top_of_underlyingGraph_eq_top underlyingGraph_mixedTriangle]
  exact hermitianAdjMatrix_mixedTriangle_neg_one

/-- At `α = -1`, the sorted eigenvalues of `mixedTriangle` are `![2, -1, -1]`. -/
theorem hermitianEigenvalues₀_mixedTriangle_neg_one :
    mixedTriangle.hermitianEigenvalues₀ (-1) = ![2, -1, -1] := by
  refine (mixedTriangle_isMonostore_neg_one.hermitianEigenvalues₀_eq (by simp)).trans ?_
  exact (hermitianEigenvalues₀_congr _ (congrArg ofSimpleGraph underlyingGraph_mixedTriangle)
    ).trans (hermitianEigenvalues₀_ofSimpleGraph_top_fin_three _)

/-- At `α = -1`, `mixedTriangle` and `⊤ : SimpleGraph (Fin 3)` have equal spectra. -/
theorem mixedTriangle_alphaSpectrum_neg_one :
    mixedTriangle.alphaSpectrum (-1) =
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum (-1) :=
  (mixedTriangle_isMonostore_neg_one.alphaSpectrum_eq_ofSimpleGraph (by simp)).trans
    (alphaSpectrum_congr _ (congrArg ofSimpleGraph underlyingGraph_mixedTriangle))

/-- At `Complex.I`, the sorted eigenvalues of `mixedTriangle` are `![1, 1, -2]`. -/
theorem hermitianEigenvalues₀_mixedTriangle_I :
    mixedTriangle.hermitianEigenvalues₀ Complex.I = ![1, 1, -2] := by
  have hv : Antitone (![1, 1, -2] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hcp : (mixedTriangle.hermitianAdjMatrix Complex.I).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C ((![1, 1, -2] i : ℝ) : ℂ)) := by
    have hI2 : (Complex.I ^ 2).re = -1 := by norm_num
    rw [charpoly_hermitianAdjMatrix_mixedTriangle, Complex.norm_I, hI2, Fin.prod_univ_three]
    simp only [one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    norm_num; simp only [map_ofNat]; ring
  exact List.ofFn_inj.mp (hermitianEigenvalues₀_eq_of_charpoly_eq_prod _ Complex.I hv hcp)

/-- The `Complex.I`-spectrum of `mixedTriangle` is `{1, 1, -2}`. -/
theorem alphaSpectrum_mixedTriangle_I :
    mixedTriangle.alphaSpectrum Complex.I = {1, 1, -2} :=
  (congrArg (fun f : Fin 3 → ℝ ↦ Multiset.map f (0 ::ₘ 1 ::ₘ {2}))
    hermitianEigenvalues₀_mixedTriangle_I).trans (by simp)

/-- At `Complex.I`, `mixedTriangle` is not cospectral with `⊤ : SimpleGraph (Fin 3)`. -/
theorem mixedTriangle_alphaSpectrum_I_ne :
    mixedTriangle.alphaSpectrum Complex.I ≠
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum Complex.I := by
  intro h
  have hmem : (1 : ℝ) ∈ (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).alphaSpectrum Complex.I := by
    rw [← h, alphaSpectrum_mixedTriangle_I]; simp
  rw [alphaSpectrum_ofSimpleGraph_top_fin_three] at hmem
  norm_num at hmem

/-- `mixedTriangle` is not `Complex.I`-monostore. -/
theorem not_isMonostore_mixedTriangle_I : ¬ mixedTriangle.IsMonostore Complex.I := by
  intro hm
  have hspec := (hm.alphaSpectrum_eq_ofSimpleGraph Complex.norm_I).trans
    (alphaSpectrum_congr Complex.I (congrArg ofSimpleGraph underlyingGraph_mixedTriangle))
  exact mixedTriangle_alphaSpectrum_I_ne hspec

end ThreeVertexWitnesses

/-! ### 4. Connected Equality Characterization for the Maximum-Degree Bound -/

section EqualityCharacterization
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {X : MixedGraph V} {α : ℂ}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

private lemma eq_ofReal_of_re_eq_and_norm_eq {z : ℂ} {r : ℝ} (hre : z.re = r) (hnorm : ‖z‖ = r) :
    z = (r : ℂ) := by
  have hsq : r * r + z.im * z.im = r ^ 2 := by
    calc r * r + z.im * z.im = z.re * z.re + z.im * z.im := by rw [hre]
      _ = Complex.normSq z := (Complex.normSq_apply z).symm
      _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      _ = r ^ 2 := by rw [hnorm]
  have him2 : z.im * z.im = 0 := by linarith [sq r]
  exact Complex.ext hre (mul_self_eq_zero.mp him2)

/-- **Equality in the maximum-degree eigenvalue bound on connected mixed graphs**: for any finite
nonempty connected mixed graph `X` with maximum degree `Δ = max_u X.degree u` and any `α : ℂ` with
`‖α‖ = 1`, the largest eigenvalue `X.hermitianEigenvalues₀ α ⟨0, Fintype.card_pos⟩` equals `Δ` if
and only if `X.underlyingGraph` is `Δ`-regular and `X` is $\alpha$-monostore. -/
theorem hermitianEigenvalues₀_zero_eq_maxDegree_iff (hconn : X.underlyingGraph.Connected)
    (hα : ‖α‖ = 1) :
    X.hermitianEigenvalues₀ α ⟨0, Fintype.card_pos⟩ =
        ((Finset.univ.sup' Finset.univ_nonempty fun u ↦ X.degree u : ℕ) : ℝ) ↔
      X.underlyingGraph.IsRegularOfDegree
          (Finset.univ.sup' Finset.univ_nonempty fun u ↦ X.degree u) ∧
        X.IsMonostore α := by
  set Δ : ℕ := Finset.univ.sup' Finset.univ_nonempty fun u ↦ X.degree u with hΔ_def
  have hΔ_real : (Δ : ℝ) = Finset.univ.sup' Finset.univ_nonempty fun u ↦ (X.degree u : ℝ) :=
    le_antisymm
      (by obtain ⟨u, hu, hΔu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w ↦ X.degree w)
          rw [hΔ_def, hΔu]; exact Finset.le_sup' (fun w ↦ (X.degree w : ℝ)) hu)
      (Finset.sup'_le _ _ fun u hu ↦ Nat.cast_le.mpr (Finset.le_sup' (fun w ↦ X.degree w) hu))
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  refine ⟨fun heig ↦ ?_, fun ⟨hreg, hm⟩ ↦ ?_⟩
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hev : X.hermitianEigenvalues α (e i₀) = (Δ : ℝ) := by
      have h0 : X.hermitianEigenvalues₀ α i₀ = X.hermitianEigenvalues α (e i₀) := by
        simp [hermitianEigenvalues_def, hermitianEigenvalues₀_def, Matrix.IsHermitian.eigenvalues,
          e]
      exact h0.symm.trans heig
    let hH := X.isHermitian_hermitianAdjMatrix α
    let x : V → ℂ := ⇑(hH.eigenvectorBasis (e i₀))
    have hx_ne : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero (e i₀))
    have hHx : X.hermitianAdjMatrix α *ᵥ x = ((Δ : ℝ) : ℂ) • x := by
      have h1 : X.hermitianAdjMatrix α *ᵥ x = (X.hermitianEigenvalues α (e i₀)) • x := by
        simpa [hermitianEigenvalues_def, x] using hH.mulVec_eigenvectorBasis (e i₀)
      rw [h1, hev]; ext w; simp [Complex.real_smul]
    obtain ⟨u₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun w ↦ ‖x w‖)
      Finset.univ_nonempty
    set M : ℝ := ‖x u₀‖
    have hM_pos : 0 < M := by
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
      exact (norm_pos_iff.mpr hw).trans_le (hmax w (Finset.mem_univ w))
    have hrow_eq : ∀ u : V, ((Δ : ℝ) : ℂ) * x u =
        ∑ v ∈ X.underlyingGraph.neighborFinset u, X.hermitianAdjMatrix α u v * x v := fun u ↦ by
      have hr := congrFun hHx u
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← Finset.sum_subset
        (Finset.subset_univ (X.underlyingGraph.neighborFinset u)) fun v _ hv ↦ by
          rw [X.underlyingGraph.mem_neighborFinset] at hv
          rw [X.hermitianAdjMatrix_of_not_adj α hv, zero_mul]] at hr
      exact hr.symm
    have hstep : ∀ u : V, ‖x u‖ = M →
        X.degree u = Δ ∧ ∀ v : V, X.underlyingGraph.Adj u v → ‖x v‖ = M := by
      intro u hu
      have hc1 : (Δ : ℝ) * M ≤
          ∑ v ∈ X.underlyingGraph.neighborFinset u, ‖x v‖ := by
        calc (Δ : ℝ) * M = ‖((Δ : ℝ) : ℂ) * x u‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg Δ), hu]
          _ = ‖∑ v ∈ X.underlyingGraph.neighborFinset u, X.hermitianAdjMatrix α u v * x v‖ := by
              rw [hrow_eq u]
          _ ≤ ∑ v ∈ X.underlyingGraph.neighborFinset u, ‖X.hermitianAdjMatrix α u v * x v‖ :=
              norm_sum_le _ _
          _ = ∑ v ∈ X.underlyingGraph.neighborFinset u, ‖x v‖ :=
              Finset.sum_congr rfl fun v hv ↦ by
                rw [norm_mul, X.norm_hermitianAdjMatrix_apply_of_adj hα
                  ((X.underlyingGraph.mem_neighborFinset u v).mp hv), one_mul]
      have hc2 : ∑ v ∈ X.underlyingGraph.neighborFinset u, ‖x v‖ ≤ (X.degree u : ℝ) * M := by
        calc ∑ v ∈ X.underlyingGraph.neighborFinset u, ‖x v‖
            ≤ ∑ _v ∈ X.underlyingGraph.neighborFinset u, M :=
              Finset.sum_le_sum fun v _ ↦ hmax v (Finset.mem_univ v)
          _ = (X.degree u : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul, X.underlyingGraph.card_neighborFinset_eq_degree,
                ← degree_def]
      have hc3 : (X.degree u : ℝ) * M ≤ (Δ : ℝ) * M :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.le_sup' (fun w ↦ X.degree w) (Finset.mem_univ u))) hM_pos.le
      have hdeg_real : (X.degree u : ℝ) = (Δ : ℝ) := by nlinarith
      have hsum_diff : ∑ v ∈ X.underlyingGraph.neighborFinset u, (M - ‖x v‖) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          X.underlyingGraph.card_neighborFinset_eq_degree, ← degree_def]
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (hmax v (Finset.mem_univ v))).mp hsum_diff
      exact ⟨Nat.cast_injective hdeg_real, fun v huv ↦ by
        linarith [hall v ((X.underlyingGraph.mem_neighborFinset u v).mpr huv)]⟩
    have hnorm_all : ∀ u : V, ‖x u‖ = M := by
      have hwalk : ∀ {a b : V} (p : X.underlyingGraph.Walk a b), ‖x a‖ = M → ‖x b‖ = M := by
        intro a b p; induction p with
        | nil => exact id
        | cons hadj _ ih => exact fun ha ↦ ih ((hstep _ ha).2 _ hadj)
      exact fun u ↦ hwalk (hconn.preconnected u₀ u).some rfl
    have hreg : X.underlyingGraph.IsRegularOfDegree Δ := fun u ↦ (hstep u (hnorm_all u)).1
    refine ⟨hreg, ?_⟩
    have hz_eq : ∀ u v : V, X.underlyingGraph.Adj u v →
        star (x u) * X.hermitianAdjMatrix α u v * x v = ((M ^ 2 : ℝ) : ℂ) := by
      intro u v huv
      let z : V → ℂ := fun w ↦ star (x u) * X.hermitianAdjMatrix α u w * x w
      have hmul := congrArg (star (x u) * ·) (hrow_eq u)
      have hlhs : (star (x u) * (((Δ : ℝ) : ℂ) * x u)).re = (Δ : ℝ) * M ^ 2 := by
        have hxu : star (x u) * x u = ((M ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm_all u, Complex.ofReal_pow]
        calc (star (x u) * (((Δ : ℝ) : ℂ) * x u)).re
            = (((Δ : ℝ) : ℂ) * (star (x u) * x u)).re := by ring_nf
          _ = (((Δ : ℝ) * M ^ 2 : ℝ) : ℂ).re := by rw [hxu]; push_cast; rfl
          _ = (Δ : ℝ) * M ^ 2 := Complex.ofReal_re _
      have hrhs : (star (x u) *
          ∑ w ∈ X.underlyingGraph.neighborFinset u, X.hermitianAdjMatrix α u w * x w).re =
          ∑ w ∈ X.underlyingGraph.neighborFinset u, (z w).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by simp only [z, mul_assoc]
      have hznorm : ∀ w ∈ X.underlyingGraph.neighborFinset u, ‖z w‖ = M ^ 2 := fun w hw ↦ by
        simp only [z, norm_mul, norm_star, hnorm_all u, hnorm_all w,
          X.norm_hermitianAdjMatrix_apply_of_adj hα
            ((X.underlyingGraph.mem_neighborFinset u w).mp hw)]
        ring
      have hdiff : ∑ w ∈ X.underlyingGraph.neighborFinset u, (M ^ 2 - (z w).re) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          X.underlyingGraph.card_neighborFinset_eq_degree, hreg u]
        linarith [congrArg Complex.re hmul]
      have hall_re := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦ by
        linarith [Complex.re_le_norm (z w), hznorm w hw]).mp hdiff
      have hv_mem := (X.underlyingGraph.mem_neighborFinset u v).mpr huv
      exact eq_ofReal_of_re_eq_and_norm_eq (by linarith [hall_re v hv_mem]) (hznorm v hv_mem)
    let s : V → ℂ := fun v ↦ star (x v) / (M : ℂ)
    have hs : ∀ v : V, ‖s v‖ = 1 := fun v ↦ by
      simp [s, hnorm_all v, abs_of_pos hM_pos, div_self hM_pos.ne']
    refine (X.isMonostore_iff_exists_unitary_diagonal_conj_adjMatrix hα).mpr ⟨s, hs, ?_⟩
    ext u v
    rw [Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases hadj : X.underlyingGraph.Adj u v
    · simp only [hadj, ↓reduceIte, mul_one]
      have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      have hxu : x u * star (x u) = (M : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm_all u]
      have hxv : x v * star (x v) = (M : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm_all v]
      have hz := hz_eq u v hadj
      rw [Complex.ofReal_pow] at hz
      symm
      refine mul_left_cancel₀ (pow_ne_zero 4 hM0) ?_
      have hstarM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
      simp only [s, star_div₀, star_star, hstarM]
      calc (M : ℂ) ^ 4 * ((x u / ↑M) * (star (x v) / ↑M))
          = (M : ℂ) ^ 2 * x u * star (x v) := by field_simp
        _ = (star (x u) * X.hermitianAdjMatrix α u v * x v) * x u * star (x v) := by rw [hz]
        _ = (x u * star (x u)) * (x v * star (x v)) * X.hermitianAdjMatrix α u v := by ring
        _ = (M : ℂ) ^ 4 * X.hermitianAdjMatrix α u v := by rw [hxu, hxv]; ring
    · simp only [hadj, ↓reduceIte, X.hermitianAdjMatrix_of_not_adj α hadj, mul_zero, zero_mul]
  · have hle : X.hermitianEigenvalues₀ α i₀ ≤ (Δ : ℝ) := by
      rw [hΔ_real]
      exact (le_abs_self _).trans (X.abs_hermitianEigenvalues₀_le_maxDegree hα i₀)
    let ones : V → ℂ := fun _ ↦ 1
    have hones_ne : ones ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V))
    have hAones : (ofSimpleGraph X.underlyingGraph).hermitianAdjMatrix α *ᵥ ones =
        ((Δ : ℝ) : ℂ) • ones := by
      ext u
      rw [hermitianAdjMatrix_ofSimpleGraph, Matrix.mulVec, dotProduct, Pi.smul_apply]
      simp only [SimpleGraph.adjMatrix_apply, ones, mul_one, Finset.sum_boole, smul_eq_mul,
        Complex.ofReal_natCast]
      have hflt : Finset.univ.filter (X.underlyingGraph.Adj u) =
          X.underlyingGraph.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hflt, X.underlyingGraph.card_neighborFinset_eq_degree, hreg u]
    have hmem_spec : ((Δ : ℝ) : ℂ) ∈
        spectrum ℂ ((ofSimpleGraph X.underlyingGraph).hermitianAdjMatrix α) := by
      rw [spectrum.mem_iff]
      intro hu
      obtain ⟨B, hBA⟩ := hu.exists_left_inv
      have hzero : (algebraMap ℂ (Matrix V V ℂ) ((Δ : ℝ) : ℂ) -
          (ofSimpleGraph X.underlyingGraph).hermitianAdjMatrix α) *ᵥ ones = 0 := by
        rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, hAones, sub_self]
      have h1 : ones = 0 := by
        calc ones = (1 : Matrix V V ℂ) *ᵥ ones := (Matrix.one_mulVec ones).symm
          _ = B *ᵥ ((algebraMap ℂ (Matrix V V ℂ) ((Δ : ℝ) : ℂ) -
                (ofSimpleGraph X.underlyingGraph).hermitianAdjMatrix α) *ᵥ ones) := by
              rw [← hBA, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      exact hones_ne h1
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp
      (((ofSimpleGraph X.underlyingGraph).mem_alphaSpectrum_iff_mem_spectrum α).mpr hmem_spec)
    have hge : (Δ : ℝ) ≤ X.hermitianEigenvalues₀ α i₀ := by
      rw [hm.hermitianEigenvalues₀_eq hα, ← hj]
      exact ((ofSimpleGraph X.underlyingGraph).hermitianEigenvalues₀_antitone α) (Fin.zero_le j)
    exact le_antisymm hle hge

/-- At `Complex.I`, the minimum sorted eigenvalue of `mixedTriangle` equals `-2`. -/
theorem hermitianEigenvalues₀_mixedTriangle_I_two :
    mixedTriangle.hermitianEigenvalues₀ Complex.I ⟨2, by decide⟩ = -2 := by
  rw [hermitianEigenvalues₀_mixedTriangle_I]; rfl

/-- **Minimum-eigenvalue contrast witness**: `mixedTriangle` is connected, `2`-regular, and
non-bipartite, and at `Complex.I` (`‖Complex.I‖ = 1`) its minimum eigenvalue equals `-Δ = -2`
despite `mixedTriangle` failing to be `Complex.I`-monostore. -/
theorem mixedTriangle_min_eigenvalue_eq_neg_maxDegree_not_isMonostore :
    mixedTriangle.underlyingGraph.Connected ∧
      mixedTriangle.underlyingGraph.IsRegularOfDegree 2 ∧
      ¬ mixedTriangle.underlyingGraph.IsBipartite ∧
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ mixedTriangle.degree u) = 2 ∧
      mixedTriangle.hermitianEigenvalues₀ Complex.I ⟨2, by decide⟩ = -2 ∧
      ¬ mixedTriangle.IsMonostore Complex.I := by
  refine ⟨?_, ?_, ?_, by decide, hermitianEigenvalues₀_mixedTriangle_I_two,
    not_isMonostore_mixedTriangle_I⟩
  · rw [underlyingGraph_mixedTriangle]
    exact ⟨fun u v ↦ by by_cases h : u = v; exacts [h ▸ SimpleGraph.Reachable.refl u,
      SimpleGraph.Adj.reachable h]⟩
  · intro v; exact degree_mixedTriangle v
  · rw [underlyingGraph_mixedTriangle]
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide : (0 : Fin 3) ≠ 1)
    have h12 : c 1 ≠ c 2 := c.valid (by decide : (1 : Fin 3) ≠ 2)
    have h02 : c 0 ≠ c 2 := c.valid (by decide : (0 : Fin 3) ≠ 2)
    revert h01 h12 h02
    generalize c 0 = a; generalize c 1 = b; generalize c 2 = d
    revert a b d; decide

end EqualityCharacterization

end MixedGraph
