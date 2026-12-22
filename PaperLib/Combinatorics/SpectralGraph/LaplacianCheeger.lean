/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Generalized Laplacians, Combinatorial Cheeger Bounds, and Laplacian Gram Spectra

This module develops three foundational pillars of Laplacian spectral graph theory on finite simple
graphs `SimpleGraph V`, reusing `Matrix.IsSymm.minEigenvalue`
(`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`), `Matrix.perronVec`
(`PaperLib.LinearAlgebra.Matrix.SymmetricPerron`), `SimpleGraph.algebraicConnectivity`
(`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`), `SimpleGraph.edgeIsoperimetric`
(`PaperLib.Combinatorics.Digraph.Isoperimetry`), and `Matrix.secondSmallestEigenvalue`
(`PaperLib.LinearAlgebra.Matrix.ConsensusProjection`):

1. **Generalized graph Laplacians and Perron–Frobenius simplicity**:
   `SimpleGraph.IsGenLaplacian`, closure under diagonal shifts and positive scalar
   multiples, and the Biyikoglu–Leydold–Stadler Perron–Frobenius theorem establishing existence of a
   strictly positive $\ell^2$-unit eigenvector and simplicity of the smallest eigenvalue on any
   connected finite simple graph.
2. **Combinatorial Laplacian Cheeger inequality and connected bounds**:
   the two-sided discrete Cheeger inequality
   $i(G)^2 / (2 \Delta(G)) \le a(G) \le 2 i(G)$ (`G.edgeIsoperimetric`, `G.maxDegree`,
   `G.algebraicConnectivity`), together with the universal connected lower bounds
   $2 / |V| \le i(G)$ and $2 / |V|^3 < a(G)$ for $|V| \ge 2$.
3. **Invertible-factor Laplacian Gram spectra and diagonal scaling**:
   for any connected graph $G$ and invertible factorization $W Q = L(G)$, kernel simplicity
   $\ker(Q^\top Q) = \mathbb{R}\mathbf{1}$, positivity and variational zero-sum Rayleigh
   characterization of $\lambda_2(Q^\top Q)$, and the diagonal-scaled coercivity lower bound
   $c^2 a(G)^2 \le \lambda_2((\mathrm{diag}(w) L(G))^\top (\mathrm{diag}(w) L(G)))$.
4. **Concrete witnesses and sharpness**:
   a non-combinatorial generalized Laplacian on $K_2$ (`Fin 2`) with nonzero row sums and simple
   smallest eigenvalue $1$, disconnected failure of eigenspace simplicity on $\overline{K}_2$, and
   exact upper-Cheeger attainment on $K_2$.

## Main declarations

- **Generalized graph Laplacians and Perron–Frobenius**:
  `SimpleGraph.IsGenLaplacian`, `SimpleGraph.isGenLaplacian_def`,
  `SimpleGraph.IsGenLaplacian.isSymm`, `SimpleGraph.IsGenLaplacian.isHermitian`,
  `SimpleGraph.IsGenLaplacian.eq_zero_of_not_adj`,
  `SimpleGraph.IsGenLaplacian.neg_of_adj`,
  `SimpleGraph.isGenLaplacian_lapMatrix`,
  `SimpleGraph.IsGenLaplacian.add_diagonal`,
  `SimpleGraph.IsGenLaplacian.smul`,
  `SimpleGraph.Connected.exists_pos_unit_eigenvector_minEigenvalue`,
  `SimpleGraph.Connected.finrank_eigenspace_minEigenvalue`.
- **Combinatorial Laplacian Cheeger bounds**:
  `SimpleGraph.algebraicConnectivity_le_two_mul_isoperimetric`,
  `SimpleGraph.edgeIsoperimetric_sq_le_two_mul_maxDeg_mul_algConn`,
  `SimpleGraph.edgeIsoperimetric_sq_div_two_mul_maxDegree_le_algebraicConnectivity`,
  `SimpleGraph.Connected.two_div_card_verts_le_edgeIsoperimetric`,
  `SimpleGraph.Connected.two_div_card_pow_three_lt_algebraicConnectivity`.
- **Invertible-factor Laplacian Gram spectra**:
  `SimpleGraph.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix`,
  `SimpleGraph.Connected.transpose_mul_self_mulVec_eq_zero_iff_of_mul_eq_lapMatrix`,
  `SimpleGraph.Connected.finrank_ker_transpose_mul_self_of_mul_eq_lapMatrix`,
  `SimpleGraph.Connected.secondSmallestEigenvalue_transpose_mul_self_pos`,
  `SimpleGraph.Connected.secondSmallestEigenvalue_transpose_mul_self_mul_le`,
  `SimpleGraph.Connected.isLeast_secondSmallestEigenvalue_transpose_mul_self`,
  `SimpleGraph.Connected.secondSmallestEigenvalue_transpose_mul_self_eq_sInf`,
  `SimpleGraph.mul_algebraicConnectivity_sq_le_diagonal_lapMatrix_gram`,
  `SimpleGraph.Connected.mul_algebraicConnectivity_sq_le_secondSmallestEigenvalue_diag_lapMatrix`.
- **Witnesses and sharpness**:
  `SimpleGraph.genLaplacianWitnessFinTwo`,
  `SimpleGraph.isGenLaplacian_genLaplacianWitnessFinTwo`,
  `SimpleGraph.genLaplacianWitnessFinTwo_mulVec_one_ne_zero`,
  `SimpleGraph.minEigenvalue_genLaplacianWitnessFinTwo`,
  `SimpleGraph.isGenLaplacian_bot_zero_and_finrank_eq_two`,
  `SimpleGraph.edgeIsoperimetric_and_cheeger_top_fin_two`.

## References

* Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics II*, arXiv:2112.13348 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Generalized Graph Laplacians and Perron–Frobenius Simplicity -/

section GeneralizedLaplacian

variable {V : Type*}

/-- A real square matrix `M : Matrix V V ℝ` is a **generalized Laplacian** of a simple graph `G`
if `M` is symmetric, vanishes off-diagonally on non-edges, and is strictly negative on edges. -/
def IsGenLaplacian (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ (∀ ⦃x y : V⦄, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
    (∀ ⦃x y : V⦄, G.Adj x y → M x y < 0)

/-- Definitional unfolding of `SimpleGraph.IsGenLaplacian`. -/
theorem isGenLaplacian_def (G : SimpleGraph V) (M : Matrix V V ℝ) :
    G.IsGenLaplacian M ↔
      M.IsSymm ∧ (∀ ⦃x y : V⦄, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
        (∀ ⦃x y : V⦄, G.Adj x y → M x y < 0) :=
  Iff.rfl

/-- Every generalized Laplacian is symmetric. -/
theorem IsGenLaplacian.isSymm {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) : M.IsSymm :=
  hM.1

/-- Every generalized Laplacian is Hermitian over `ℝ`. -/
theorem IsGenLaplacian.isHermitian {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) : M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hM.1

/-- Off-diagonal entries of a generalized Laplacian vanish on non-adjacent vertex pairs. -/
theorem IsGenLaplacian.eq_zero_of_not_adj {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    M x y = 0 :=
  hM.2.1 hxy hnadj

/-- Off-diagonal entries of a generalized Laplacian are strictly negative on adjacent pairs. -/
theorem IsGenLaplacian.neg_of_adj {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) {x y : V} (hadj : G.Adj x y) :
    M x y < 0 :=
  hM.2.2 hadj

/-- The combinatorial Laplacian `G.lapMatrix ℝ` of any finite simple graph is a generalized
Laplacian of `G`. -/
theorem isGenLaplacian_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsGenLaplacian (G.lapMatrix ℝ) := by
  refine ⟨G.isSymm_lapMatrix ℝ, fun x y hxy hnadj ↦ ?_, fun x y hadj ↦ ?_⟩
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hxy, hnadj]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hadj.ne, hadj]

/-- Adding any real diagonal matrix preserves `SimpleGraph.IsGenLaplacian`. -/
theorem IsGenLaplacian.add_diagonal [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) (w : V → ℝ) :
    G.IsGenLaplacian (M + Matrix.diagonal w) := by
  refine ⟨hM.isSymm.add (Matrix.isSymm_diagonal w), fun x y hxy hnadj ↦ ?_, fun x y hadj ↦ ?_⟩
  · simp [Matrix.diagonal_apply_ne _ hxy, hM.eq_zero_of_not_adj hxy hnadj]
  · simp [Matrix.diagonal_apply_ne _ hadj.ne, hM.neg_of_adj hadj]

/-- Scaling by a strictly positive scalar preserves `SimpleGraph.IsGenLaplacian`. -/
theorem IsGenLaplacian.smul {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGenLaplacian M) {c : ℝ} (hc : 0 < c) :
    G.IsGenLaplacian (c • M) := by
  refine ⟨hM.isSymm.smul c, fun x y hxy hnadj ↦ ?_, fun x y hadj ↦ ?_⟩
  · simp [hM.eq_zero_of_not_adj hxy hnadj]
  · simpa using mul_neg_of_pos_of_neg hc (hM.neg_of_adj hadj)

private noncomputable def walkToQuiverPath {G : SimpleGraph V} {P : Matrix V V ℝ}
    (hP : ∀ ⦃x y : V⦄, G.Adj x y → 0 < P x y) :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V P.toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V P.toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := P.toQuiver
    (Quiver.Hom.toPath (PLift.up (hP hadj))).comp (walkToQuiverPath hP w)

private lemma walkToQuiverPath_length {G : SimpleGraph V} {P : Matrix V V ℝ}
    (hP : ∀ ⦃x y : V⦄, G.Adj x y → 0 < P x y) :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V P.toQuiver _ _ (walkToQuiverPath hP w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := P.toQuiver
    dsimp only [walkToQuiverPath]
    rw [@Quiver.Path.length_comp V P.toQuiver, @Quiver.Path.length_toPath V P.toQuiver,
      walkToQuiverPath_length hP w, Walk.length_cons, Nat.add_comm]

/-- **Perron–Frobenius theorem for generalized Laplacians** (Biyikoglu–Leydold–Stadler):
if `G` is a connected finite simple graph and `M` is a generalized Laplacian of `G`, then `M`
admits a strictly positive $\ell^2$-unit eigenvector `u` for its smallest eigenvalue
`hM.isSymm.minEigenvalue`, and every eigenvector for `hM.isSymm.minEigenvalue` is a scalar multiple
of `u`. -/
theorem Connected.exists_pos_unit_eigenvector_minEigenvalue [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGenLaplacian M) :
    ∃ u : V → ℝ, (∀ v : V, 0 < u v) ∧ u ⬝ᵥ u = 1 ∧ M *ᵥ u = hM.isSymm.minEigenvalue • u ∧
      ∀ w : V → ℝ, M *ᵥ w = hM.isSymm.minEigenvalue • w → ∃ a : ℝ, w = a • u := by
  classical
  have : Nonempty V := hG.nonempty
  set c : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty (fun v : V ↦ |M v v|)
  set P : Matrix V V ℝ := c • (1 : Matrix V V ℝ) - M
  have hPsym : P.IsSymm := (Matrix.isSymm_one.smul c).sub hM.isSymm
  have hPH : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hPsym
  have hPdiag : ∀ v : V, 0 < P v v := fun v ↦ by
    have hle : M v v ≤ |M v v| := le_abs_self (M v v)
    have hsup : |M v v| ≤ Finset.univ.sup' Finset.univ_nonempty (fun x : V ↦ |M x x|) :=
      Finset.le_sup' (fun x : V ↦ |M x x|) (Finset.mem_univ v)
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, c]
    linarith
  have hPadj : ∀ ⦃x y : V⦄, G.Adj x y → 0 < P x y := fun x y hadj ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hadj.ne, smul_eq_mul,
      mul_zero, zero_sub, Left.neg_pos_iff]
    exact hM.neg_of_adj hadj
  have hPIrr : P.IsIrreducible := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hxy : x = y
      · subst hxy; exact (hPdiag x).le
      · by_cases hadj : G.Adj x y
        · exact (hPadj hadj).le
        · simp [P, Matrix.one_apply_ne hxy, hM.eq_zero_of_not_adj hxy hadj]
    · by_cases hxy : x = y
      · subst hxy
        let _ : Quiver V := P.toQuiver
        exact ⟨Quiver.Hom.toPath (PLift.up (hPdiag x)),
          by rw [@Quiver.Path.length_toPath V P.toQuiver]; exact Nat.one_pos⟩
      · obtain ⟨w⟩ := hG x y
        have hw_pos : 0 < w.length :=
          Nat.pos_iff_ne_zero.mpr fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
        exact ⟨walkToQuiverPath hPadj w, by rwa [walkToQuiverPath_length hPadj w]⟩
  set u : V → ℝ := Matrix.perronVec P
  have hu_pos : ∀ v : V, 0 < u v := Matrix.perronVec_pos hPIrr
  have hu_unit : u ⬝ᵥ u = 1 := Matrix.perronVec_dotProduct_self hPIrr
  have hu_ne : u ≠ 0 := Matrix.perronVec_ne_zero hPIrr
  have hPu : P *ᵥ u = Matrix.perronRoot P • u := Matrix.mulVec_perronVec hPIrr
  have hP_mulVec : ∀ w : V → ℝ, P *ᵥ w = c • w - M *ᵥ w := fun w ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMu : M *ᵥ u = (c - Matrix.perronRoot P) • u := by
    have h1 := hPu; rw [hP_mulVec] at h1
    ext v; have hv := congrFun h1 v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢; linarith
  have hmin_eq : hM.isSymm.minEigenvalue = c - Matrix.perronRoot P := by
    refine le_antisymm ?_ ?_
    · exact (hM.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hMu).1
    · obtain ⟨v, hv_unit, hMv⟩ := hM.isSymm.exists_unit_eigenvector_minEigenvalue
      have hPv : P *ᵥ v = (c - hM.isSymm.minEigenvalue) • v := by
        rw [hP_mulVec, hMv, sub_smul]
      have hray := hPH.dotProduct_mulVec_le_perronRoot_mul_dotProduct v
      rw [hPv, dotProduct_smul, smul_eq_mul, hv_unit, mul_one, mul_one] at hray
      linarith
  refine ⟨u, hu_pos, hu_unit, hmin_eq ▸ hMu, fun w hw ↦ ?_⟩
  apply Matrix.eq_smul_perronVec_of_mulVec_eq hPIrr
  rw [hP_mulVec, hw, hmin_eq, sub_smul]
  abel

/-- Simplicity of the smallest eigenvalue of any generalized Laplacian on a connected finite simple
graph: `dim_ℝ ker(M - λ_min(M) I) = 1`. -/
theorem Connected.finrank_eigenspace_minEigenvalue [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGenLaplacian M) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (M - hM.isSymm.minEigenvalue • 1))) = 1 := by
  obtain ⟨u, _, hu_unit, hMu, huniq⟩ := hG.exists_pos_unit_eigenvector_minEigenvalue hM
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_unit
  have hker : LinearMap.ker (Matrix.toLin' (M - hM.isSymm.minEigenvalue • 1)) =
      Submodule.span ℝ {u} := by
    ext w
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, Submodule.mem_span_singleton]
    exact ⟨fun hw ↦ by obtain ⟨a, rfl⟩ := huniq w hw; exact ⟨a, rfl⟩,
      fun ⟨a, hw⟩ ↦ by subst hw; rw [Matrix.mulVec_smul, hMu, smul_comm]⟩
  rw [hker, finrank_span_singleton hu_ne]

end GeneralizedLaplacian

/-! ### 2. Combinatorial Laplacian Cheeger Inequality and Universal Connected Bounds -/

section CombinatorialCheeger

variable {V : Type*} [Fintype V]

private lemma algebraicConnectivity_mul_dotProduct_self_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * (u ⬝ᵥ u) ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  by_cases hn : 2 ≤ Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [G.algebraicConnectivity_of_two_le hn, lapEigenvalues_def]
    simpa [star_trivial, dotProduct_one] using
      (posSemidef_lapMatrix ℝ G).eigenvalues₀_mul_dotProduct_self_le_of_mulVec_eq_zero hn
        one_ne_zero (G.lapMatrix_mulVec_one_eq_zero (R := ℝ))
        (by simpa only [star_trivial, dotProduct_one] using hu)
  · rw [G.algebraicConnectivity_of_lt_two (by omega), zero_mul]
    simpa using (posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg u

private lemma edgeIsoperimetric_of_card_le_one (G : SimpleGraph V) (hcard : Fintype.card V ≤ 1) :
    G.edgeIsoperimetric = 0 := by
  have hempty : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
  rw [edgeIsoperimetric_def, hempty, Real.sInf_empty]

/-- **Upper combinatorial Cheeger inequality**: for every finite simple graph `G`,
`G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric`. -/
theorem algebraicConnectivity_le_two_mul_isoperimetric [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric := by
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨A, hpos, hhalf, hA⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
    have hn_eq_raw : (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = (Fintype.card V : ℝ) := by
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simp only [Finset.card_univ] at hcard_sdiff
      exact_mod_cast (add_comm _ _).trans hcard_sdiff
    have ha_pos_raw : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hpos
    have h2a_raw : 2 * (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hhalf
    have hn_pos_raw : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    set n : ℝ := (Fintype.card V : ℝ)
    set a : ℝ := (A.card : ℝ)
    set b : ℝ := ((Finset.univ \ A).card : ℝ)
    have hn_eq : a + b = n := hn_eq_raw
    have ha_pos : 0 < a := ha_pos_raw
    have hb_ge : n / 2 ≤ b := by linarith
    have hb_pos : 0 < b := by linarith
    let u : V → ℝ := fun x ↦ if x ∈ A then b else -a
    have hu_sum : ∑ x : V, u x = 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A) (f := u)]
      have h1 : ∑ x ∈ A, u x = a * b := by
        calc ∑ x ∈ A, u x = ∑ _x ∈ A, b := Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
          _ = a * b := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Finset.univ \ A, u x = -(b * a) := by
        calc ∑ x ∈ Finset.univ \ A, u x = ∑ _x ∈ Finset.univ \ A, (-a) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_sdiff.mp hx).2]
          _ = -(b * a) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hu_sq : ∑ x : V, u x ^ 2 = a * b * n := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A) (f := fun x ↦ u x ^ 2)]
      have h1 : ∑ x ∈ A, u x ^ 2 = a * b ^ 2 := by
        calc ∑ x ∈ A, u x ^ 2 = ∑ _x ∈ A, b ^ 2 := Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
          _ = a * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Finset.univ \ A, u x ^ 2 = b * a ^ 2 := by
        calc ∑ x ∈ Finset.univ \ A, u x ^ 2 = ∑ _x ∈ Finset.univ \ A, (-a) ^ 2 :=
              Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_sdiff.mp hx).2]
          _ = b * a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2, ← hn_eq]; ring
    have hquad : (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        n ^ 2 * (G.toDigraph.outCutArcCount A : ℝ) := by
      have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then (u x - u y) ^ 2 else 0) =
          2 * n ^ 2 * (G.toDigraph.outCutArcCount A : ℝ) := by
        let : DecidableRel G.toDigraph.Adj :=
          fun x y ↦ decidable_of_iff _ (G.toDigraph_adj x y).symm
        rw [Digraph.outCutArcCount_eq_card_filter,
          ← Fintype.sum_prod_type' fun x y : V ↦ if G.Adj x y then (u x - u y) ^ 2 else 0]
        set S₁ : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2
        set S₂ : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ∉ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2
        have hdisj : Disjoint S₁ S₂ :=
          Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
            (Finset.mem_filter.mp hp₂).2.1 (Finset.mem_filter.mp hp₁).2.1
        have hcard12 : S₂.card = S₁.card :=
          Finset.card_bij (fun p _ ↦ (p.2, p.1))
            (fun p hp ↦ by
              simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q hq ↦ ⟨(q.2, q.1), by
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩)
        have hsum_eq : ∑ p : V × V, (if G.Adj p.1 p.2 then (u p.1 - u p.2) ^ 2 else 0) =
            ∑ p ∈ S₁ ∪ S₂, n ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂))]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            rcases Finset.mem_union.mp hp with hp1 | hp2
            · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
              simp only [hp1.2.2, ↓reduceIte, u, hp1.1, hp1.2.1, ← hn_eq]; ring
            · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
              simp only [hp2.2.2, ↓reduceIte, u, hp2.1, hp2.2.1, ← hn_eq]; ring
          · intro p _ hp
            simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
              true_and, not_or] at hp
            by_cases hadj : G.Adj p.1 p.2
            · by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A
              · simp [hadj, u, h1, h2]
              · exact (hp.1 ⟨h1, h2, hadj⟩).elim
              · exact (hp.2 ⟨h1, h2, hadj⟩).elim
              · simp [hadj, u, h1, h2]
            · simp [hadj]
        rw [hsum_eq, Finset.sum_const, Finset.card_union_of_disjoint hdisj, hcard12, nsmul_eq_mul]
        simp only [SimpleGraph.toDigraph_adj]
        push_cast [S₁]
        ring
      linarith
    have hray : G.algebraicConnectivity * (∑ x : V, u x ^ 2) ≤
        (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) := by
      have h1 := algebraicConnectivity_mul_dotProduct_self_le G hu_sum
      have h2 : u ⬝ᵥ u = ∑ x : V, u x ^ 2 := by simp [dotProduct, sq]
      have h3 : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
          (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) := by
        rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
        ring
      rwa [h2, h3] at h1
    rw [hu_sq, hquad] at hray
    have hdiv : G.algebraicConnectivity ≤ n * (G.toDigraph.outCutArcCount A : ℝ) / (a * b) := by
      rw [le_div_iff₀ (mul_pos ha_pos hb_pos)]
      nlinarith
    calc G.algebraicConnectivity
        ≤ n * (G.toDigraph.outCutArcCount A : ℝ) / (a * b) := hdiv
      _ ≤ n * (G.toDigraph.outCutArcCount A : ℝ) / (a * (n / 2)) := by gcongr
      _ = 2 * ((G.toDigraph.outCutArcCount A : ℝ) / a) := by
          have hn_ne : n ≠ 0 := hn_pos_raw.ne'
          have ha_ne : a ≠ 0 := ha_pos.ne'
          field_simp
      _ = 2 * G.edgeIsoperimetric := by rw [hA]
  · rw [G.algebraicConnectivity_of_lt_two (by omega), edgeIsoperimetric_of_card_le_one G (by omega)]
    norm_num

private lemma exists_half_support_nonneg_rayleigh [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    ∃ g : V → ℝ, (∀ x : V, 0 ≤ g x) ∧ 0 < ∑ x : V, g x ^ 2 ∧
      2 * (Finset.univ.filter fun x : V ↦ 0 < g x).card ≤ Fintype.card V ∧
      (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (g x - g y) ^ 2 else 0) ≤
        G.algebraicConnectivity * ∑ x : V, g x ^ 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx_ne, hx_sum, hx_le⟩ :=
    (G.isHermitian_lapMatrix ℝ).exists_dotProduct_mulVec_le_eigenvalues₀_mul hcard 1
  simp only [star_trivial, dotProduct_one, RCLike.re_to_real] at hx_sum hx_le
  rw [← lapEigenvalues_def, ← G.algebraicConnectivity_of_two_le hcard] at hx_le
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
  let c : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹
  let u : V → ℝ := c • x
  have hc2 : c ^ 2 = (x ⬝ᵥ x)⁻¹ := by rw [inv_pow, Real.sq_sqrt hx_pos.le]
  have hu_sq : ∑ v : V, u v ^ 2 = 1 := by
    calc ∑ v : V, (c * x v) ^ 2
        = c ^ 2 * ∑ v : V, x v ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ x) := by simp [hc2, dotProduct, sq]
      _ = 1 := inv_mul_cancel₀ hx_pos.ne'
  have hu_sum : ∑ v : V, u v = 0 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum, mul_zero]
  have hu_ray : (1 / 2 : ℝ) * (∑ v : V, ∑ w : V, if G.Adj v w then (u v - u w) ^ 2 else 0) ≤
      G.algebraicConnectivity := by
    have hlin := G.lapMatrix_toLinearMap₂' ℝ u
    rw [Matrix.toLinearMap₂'_apply'] at hlin
    have hu_quad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) ≤ G.algebraicConnectivity := by
      calc u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)
          = c ^ 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
            simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            ring
        _ ≤ (x ⬝ᵥ x)⁻¹ * (G.algebraicConnectivity * (x ⬝ᵥ x)) := by
            rw [hc2]
            exact mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr hx_pos.le)
        _ = G.algebraicConnectivity := by
            rw [mul_comm G.algebraicConnectivity, ← mul_assoc, inv_mul_cancel₀ hx_pos.ne', one_mul]
    linarith
  let T : Finset ℝ := (Finset.univ.image u).filter fun t : ℝ ↦
    Fintype.card V ≤ 2 * (Finset.univ.filter fun x : V ↦ u x ≤ t).card
  have hT_ne : T.Nonempty := by
    let tmax : ℝ := Finset.univ.sup' Finset.univ_nonempty u
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, hx₀.symm⟩,
      ?_⟩⟩
    have hall : (Finset.univ.filter fun x : V ↦ u x ≤ tmax) = Finset.univ :=
      Finset.filter_true_of_mem fun x _ ↦ Finset.le_sup' u (Finset.mem_univ x)
    rw [hall, Finset.card_univ]; omega
  set m : ℝ := T.min' hT_ne
  have hm_mem : m ∈ T := T.min'_mem hT_ne
  have hm_ge : Fintype.card V ≤ 2 * (Finset.univ.filter fun x : V ↦ u x ≤ m).card :=
    (Finset.mem_filter.mp hm_mem).2
  have hpos_card : 2 * (Finset.univ.filter fun x : V ↦ m < u x).card ≤ Fintype.card V := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun x : V ↦ u x ≤ m)
    simp only [not_le, Finset.card_univ] at hcomp
    omega
  have hneg_card : 2 * (Finset.univ.filter fun x : V ↦ u x < m).card ≤ Fintype.card V := by
    by_contra hlt
    push Not at hlt
    let Sneg : Finset V := Finset.univ.filter fun x : V ↦ u x < m
    have hlt_Sneg : Fintype.card V < 2 * Sneg.card := hlt
    have hSneg_ne : Sneg.Nonempty := Finset.card_pos.mp (by omega)
    let t' : ℝ := Sneg.sup' hSneg_ne u
    obtain ⟨x₁, hx₁, ht'⟩ := Finset.exists_mem_eq_sup' hSneg_ne u
    have ht'_lt : t' < m := ht'.trans_lt (Finset.mem_filter.mp hx₁).2
    have hsub : Sneg ⊆ Finset.univ.filter fun x : V ↦ u x ≤ t' := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.le_sup' u hx⟩
    have hcard_le : Sneg.card ≤ (Finset.univ.filter fun x : V ↦ u x ≤ t').card :=
      Finset.card_le_card hsub
    have ht'_mem : t' ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x₁, Finset.mem_univ x₁, ht'.symm⟩, by omega⟩
    exact absurd (T.min'_le t' ht'_mem) (not_le.mpr ht'_lt)
  let w : V → ℝ := fun x ↦ u x - m
  let fp : V → ℝ := fun x ↦ max (w x) 0
  let fn : V → ℝ := fun x ↦ max (-w x) 0
  have hw_sq_ge : 1 ≤ ∑ x : V, w x ^ 2 := by
    have hexp : ∑ x : V, w x ^ 2 =
        (∑ x : V, u x ^ 2) - 2 * m * (∑ x : V, u x) + (Fintype.card V : ℝ) * m ^ 2 := by
      calc ∑ x : V, (u x - m) ^ 2
          = ∑ x : V, (u x ^ 2 - 2 * m * u x + m ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ x : V, u x ^ 2) - (∑ x : V, 2 * m * u x) + ∑ _x : V, m ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ x : V, u x ^ 2) - 2 * m * (∑ x : V, u x) + (Fintype.card V : ℝ) * m ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hu_sq, hu_sum, mul_zero, sub_zero]
    have hnn : 0 ≤ (Fintype.card V : ℝ) * m ^ 2 := by positivity
    linarith
  have hfp_fn_sq : ∀ x : V, fp x ^ 2 + fn x ^ 2 = w x ^ 2 := fun x ↦ by
    rcases le_total 0 (w x) with h | h
    · rw [show fp x = w x from max_eq_left h, show fn x = 0 from max_eq_right (by linarith)]; ring
    · rw [show fp x = 0 from max_eq_right h, show fn x = -w x from max_eq_left (by linarith)]; ring
  have hfp_fn_diff : ∀ x y : V,
      (fp x - fp y) ^ 2 + (fn x - fn y) ^ 2 ≤ (w x - w y) ^ 2 := fun x y ↦ by
    rcases le_total 0 (w x) with hx | hx <;> rcases le_total 0 (w y) with hy | hy
    · rw [show fp x = w x from max_eq_left hx, show fn x = 0 from max_eq_right (by linarith),
        show fp y = w y from max_eq_left hy, show fn y = 0 from max_eq_right (by linarith)]
      nlinarith
    · rw [show fp x = w x from max_eq_left hx, show fn x = 0 from max_eq_right (by linarith),
        show fp y = 0 from max_eq_right hy, show fn y = -w y from max_eq_left (by linarith)]
      nlinarith
    · rw [show fp x = 0 from max_eq_right hx, show fn x = -w x from max_eq_left (by linarith),
        show fp y = w y from max_eq_left hy, show fn y = 0 from max_eq_right (by linarith)]
      nlinarith
    · rw [show fp x = 0 from max_eq_right hx, show fn x = -w x from max_eq_left (by linarith),
        show fp y = 0 from max_eq_right hy, show fn y = -w y from max_eq_left (by linarith)]
      nlinarith
  let Qp : ℝ := (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (fp x - fp y) ^ 2 else 0
  let Qn : ℝ := (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (fn x - fn y) ^ 2 else 0
  let Sp : ℝ := ∑ x : V, fp x ^ 2
  let Sn : ℝ := ∑ x : V, fn x ^ 2
  have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSn_nn : 0 ≤ Sn := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQp_nn : 0 ≤ Qp := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hQn_nn : 0 ≤ Qn := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hSpn : 1 ≤ Sp + Sn := by
    have hsum : Sp + Sn = ∑ x : V, w x ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ hfp_fn_sq x
    linarith
  have hQpn : Qp + Qn ≤ G.algebraicConnectivity * (Sp + Sn) := by
    have hsum_le : Qp + Qn ≤
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (w x - w y) ^ 2 else 0 := by
      simp only [Qp, Qn, ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
        (by norm_num)
      split_ifs
      · exact hfp_fn_diff x y
      · norm_num
    have hw_eq_u : ∀ x y : V, w x - w y = u x - u y := fun _ _ ↦ by simp [w]
    simp only [hw_eq_u] at hsum_le
    exact hsum_le.trans (hu_ray.trans (le_mul_of_one_le_right G.algebraicConnectivity_nonneg hSpn))
  have hfp_supp : (Finset.univ.filter fun x : V ↦ 0 < fp x) =
      Finset.univ.filter fun x : V ↦ m < u x := by
    ext x; simp [fp, w, sub_pos]
  have hfn_supp : (Finset.univ.filter fun x : V ↦ 0 < fn x) =
      Finset.univ.filter fun x : V ↦ u x < m := by
    ext x; simp [fn, w]
  by_cases hp : 0 < Sp ∧ Qp ≤ G.algebraicConnectivity * Sp
  · exact ⟨fp, fun x ↦ le_max_right _ _, hp.1, hfp_supp ▸ hpos_card, hp.2⟩
  · refine ⟨fn, fun x ↦ le_max_right _ _, ?_, hfn_supp ▸ hneg_card, ?_⟩
    · rcases eq_or_lt_of_le hSp_nn with hSp0 | hSp_pos
      · linarith
      · have hQp_gt : G.algebraicConnectivity * Sp < Qp :=
          lt_of_not_ge fun hle ↦ hp ⟨hSp_pos, hle⟩
        have haSn : 0 < G.algebraicConnectivity * Sn := by linarith
        by_contra hSn0
        have hSn_eq : Sn = 0 := le_antisymm (not_lt.mp hSn0) hSn_nn
        rw [hSn_eq, mul_zero] at haSn
        exact lt_irrefl 0 haSn
    · change Qn ≤ G.algebraicConnectivity * Sn
      rcases eq_or_lt_of_le hSp_nn with hSp0 | hSp_pos
      · rw [← hSp0, zero_add] at hQpn
        linarith
      · have hQp_gt : G.algebraicConnectivity * Sp < Qp :=
          lt_of_not_ge fun hle ↦ hp ⟨hSp_pos, hle⟩
        rw [mul_add] at hQpn
        linarith

private lemma sum_Ico_sub_fin {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a.val ≤ b.val) :
    (∑ r : Fin (n - 1), if a.val ≤ r.val ∧ r.val < b.val then
      f ⟨r.val + 1, by omega⟩ - f ⟨r.val, by omega⟩ else 0) = f b - f a := by
  rw [← Finset.sum_filter]
  let g : ℕ → ℝ := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else 0
  have heq : ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ a.val ≤ r.val ∧ r.val < b.val),
      (f ⟨r.val + 1, by omega⟩ - f ⟨r.val, by omega⟩) =
      ∑ k ∈ Finset.Ico a.val b.val, (g (k + 1) - g k) := by
    refine Finset.sum_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
      (fun r₁ _ r₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Ico.mp hk).2; have := b.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
      (fun r _ ↦ by
        have hlt1 : r.val + 1 < n := by omega
        have hlt0 : r.val < n := by omega
        simp [g, hlt1, hlt0])
  rw [heq, Finset.sum_Ico_sub g hab]
  simp [g, a.isLt, b.isLt]

private lemma sweep_cut_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) {g : V → ℝ} (hgnn : ∀ x : V, 0 ≤ g x)
    (hsupp : 2 * (Finset.univ.filter fun x : V ↦ 0 < g x).card ≤ Fintype.card V) :
    2 * G.edgeIsoperimetric * (∑ x : V, g x ^ 2) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then |g x ^ 2 - g y ^ 2| else 0 := by
  classical
  set n : ℕ := Fintype.card V
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n ↦ g (e₀ i) ^ 2)
  let π : Fin n ≃ V := σ.trans e₀
  have hmono : Monotone (fun i : Fin n ↦ g (π i) ^ 2) :=
    Tuple.monotone_sort (fun i : Fin n ↦ g (e₀ i) ^ 2)
  have hg0 : g (π ⟨0, by omega⟩) ^ 2 = 0 := by
    have hlt : (Finset.univ.filter fun x : V ↦ 0 < g x).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx₀
    have hx₀_eq : g x₀ = 0 := le_antisymm hx₀ (hgnn x₀)
    have hle : g (π ⟨0, by omega⟩) ^ 2 ≤ g (π (π.symm x₀)) ^ 2 :=
      hmono (Fin.le_def.mpr (Nat.zero_le _))
    have hle0 : g (π ⟨0, by omega⟩) ^ 2 ≤ 0 := by
      simpa only [π.apply_symm_apply, hx₀_eq, zero_pow two_ne_zero] using hle
    exact le_antisymm hle0 (sq_nonneg _)
  let d : Fin (n - 1) → ℝ := fun r ↦
    g (π ⟨r.val + 1, by omega⟩) ^ 2 - g (π ⟨r.val, by omega⟩) ^ 2
  have hd_nn : ∀ r : Fin (n - 1), 0 ≤ d r := fun r ↦
    sub_nonneg.mpr (hmono (Fin.le_def.mpr (Nat.le_succ r.val)))
  let U : Fin (n - 1) → Finset V := fun r ↦
    (Finset.univ.filter fun s : Fin n ↦ r.val < s.val).map π.toEmbedding
  have hmem_U : ∀ (r : Fin (n - 1)) (x : V), x ∈ U r ↔ r.val < (π.symm x).val := fun r x ↦ by
    simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨s, hs, hsx⟩ ↦ by subst hsx; simpa using hs,
      fun hx ↦ ⟨π.symm x, hx, π.apply_symm_apply x⟩⟩
  have htele_vertex : ∀ x : V,
      (∑ r : Fin (n - 1), d r * (if x ∈ U r then (1 : ℝ) else 0)) = g x ^ 2 := fun x ↦ by
    have hcongr : (∑ r : Fin (n - 1), d r * (if x ∈ U r then (1 : ℝ) else 0)) =
        ∑ r : Fin (n - 1), if (⟨0, by omega⟩ : Fin n).val ≤ r.val ∧ r.val < (π.symm x).val then
          g (π ⟨r.val + 1, by omega⟩) ^ 2 - g (π ⟨r.val, by omega⟩) ^ 2 else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp only [hmem_U]
        by_cases hr : r.val < (π.symm x).val <;> simp [hr, d]
    rw [hcongr, sum_Ico_sub_fin (fun i : Fin n ↦ g (π i) ^ 2) (Nat.zero_le _),
      π.apply_symm_apply, hg0, sub_zero]
  have htele_edge : ∀ x y : V,
      (∑ r : Fin (n - 1), d r * (if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0)) =
        max (g x ^ 2 - g y ^ 2) 0 := fun x y ↦ by
    by_cases hle : (π.symm y).val ≤ (π.symm x).val
    · have hgyx : g y ^ 2 ≤ g x ^ 2 := by
        simpa only [π.apply_symm_apply] using hmono (Fin.le_def.mpr hle)
      have hcongr : (∑ r : Fin (n - 1), d r * (if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0)) =
          ∑ r : Fin (n - 1), if (π.symm y).val ≤ r.val ∧ r.val < (π.symm x).val then
            g (π ⟨r.val + 1, by omega⟩) ^ 2 - g (π ⟨r.val, by omega⟩) ^ 2 else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          simp only [hmem_U, not_lt]
          by_cases hr : (π.symm y).val ≤ r.val ∧ r.val < (π.symm x).val
          · simp [hr, d]
          · have hnot : ¬ (r.val < (π.symm x).val ∧ (π.symm y).val ≤ r.val) := by tauto
            simp [hr, hnot]
      rw [hcongr, sum_Ico_sub_fin (fun i : Fin n ↦ g (π i) ^ 2) hle,
        π.apply_symm_apply, π.apply_symm_apply, max_eq_left (sub_nonneg.mpr hgyx)]
    · push Not at hle
      have hgxy : g x ^ 2 ≤ g y ^ 2 := by
        simpa only [π.apply_symm_apply] using hmono (Fin.le_def.mpr hle.le)
      rw [max_eq_right (sub_nonpos.mpr hgxy)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [hmem_U]
      have hnot : ¬ (r.val < (π.symm x).val ∧ ¬ r.val < (π.symm y).val) := by omega
      simp only [hnot, ↓reduceIte, mul_zero]
  have hcut_r : ∀ r : Fin (n - 1),
      (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0) else 0) =
      (G.toDigraph.outCutArcCount (U r) : ℝ) := fun r ↦ by
    rw [Digraph.outCutArcCount_eq_card_filter,
      ← Fintype.sum_prod_type' fun x y : V ↦
        if G.Adj x y then if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0 else 0]
    have hite : ∀ p : V × V,
        (if G.Adj p.1 p.2 then if p.1 ∈ U r ∧ p.2 ∉ U r then (1 : ℝ) else 0 else 0) =
          if p.1 ∈ U r ∧ p.2 ∉ U r ∧ G.Adj p.1 p.2 then (1 : ℝ) else 0 := fun p ↦ by
      by_cases h1 : G.Adj p.1 p.2 <;> by_cases h2 : p.1 ∈ U r ∧ p.2 ∉ U r <;> simp [h1, h2]
    simp_rw [hite, Finset.sum_boole, SimpleGraph.toDigraph_adj]
  have hdr_cut_ge : ∀ r : Fin (n - 1),
      d r * G.edgeIsoperimetric * ((U r).card : ℝ) ≤
        d r * (G.toDigraph.outCutArcCount (U r) : ℝ) := fun r ↦ by
    rcases eq_or_lt_of_le (hd_nn r) with hdr0 | hdr_pos
    · rw [← hdr0]; simp
    · have hr_pos_val : 0 < g (π ⟨r.val + 1, by omega⟩) ^ 2 := by
        have := sq_nonneg (g (π ⟨r.val, by omega⟩))
        dsimp only [d] at hdr_pos; linarith
      have hU_sub : U r ⊆ Finset.univ.filter (fun x : V ↦ 0 < g x) := fun x hx ↦ by
        rw [hmem_U] at hx
        have hge : g (π ⟨r.val + 1, by omega⟩) ^ 2 ≤ g (π (π.symm x)) ^ 2 :=
          hmono (Fin.le_def.mpr hx)
        have hgx_ne : g x ≠ 0 := fun h0 ↦ by
          have hge0 : g (π ⟨r.val + 1, by omega⟩) ^ 2 ≤ 0 := by
            simpa only [π.apply_symm_apply, h0, zero_pow two_ne_zero] using hge
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_ne (hgnn x) hgx_ne.symm⟩
      have hU_pos : 0 < (U r).card := Finset.card_pos.mpr
        ⟨π ⟨r.val + 1, by omega⟩, (hmem_U r _).mpr (by simp)⟩
      have hU_half : 2 * (U r).card ≤ Fintype.card V := by
        have := Finset.card_le_card hU_sub; omega
      have hiso := G.edgeIsoperimetric_le_div hU_pos hU_half
      have hU_pos_real : (0 : ℝ) < (U r).card := Nat.cast_pos.mpr hU_pos
      have hiso' : G.edgeIsoperimetric * ((U r).card : ℝ) ≤
          (G.toDigraph.outCutArcCount (U r) : ℝ) := (le_div_iff₀ hU_pos_real).mp hiso
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hiso' hdr_pos.le
  have hsum_max : G.edgeIsoperimetric * (∑ x : V, g x ^ 2) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0 := by
    have hlhs : ∑ x : V, g x ^ 2 = ∑ r : Fin (n - 1), d r * ((U r).card : ℝ) := by
      calc ∑ x : V, g x ^ 2
          = ∑ x : V, ∑ r : Fin (n - 1), d r * (if x ∈ U r then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ (htele_vertex x).symm
        _ = ∑ r : Fin (n - 1), ∑ x : V, d r * (if x ∈ U r then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ r : Fin (n - 1), d r * ((U r).card : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
    have hrhs : (∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0) =
        ∑ r : Fin (n - 1), d r * (G.toDigraph.outCutArcCount (U r) : ℝ) := by
      calc (∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0)
          = ∑ x : V, ∑ y : V, ∑ r : Fin (n - 1),
              d r * (if G.Adj x y then if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0 else 0) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              split_ifs with hadj
              · exact (htele_edge x y).symm
              · simp
        _ = ∑ x : V, ∑ r : Fin (n - 1), ∑ y : V,
              d r * (if G.Adj x y then if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0 else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin (n - 1), ∑ x : V, ∑ y : V,
              d r * (if G.Adj x y then if x ∈ U r ∧ y ∉ U r then (1 : ℝ) else 0 else 0) :=
            Finset.sum_comm
        _ = ∑ r : Fin (n - 1), d r * (G.toDigraph.outCutArcCount (U r) : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ by
              simp_rw [← Finset.mul_sum]
              rw [hcut_r r]
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    calc G.edgeIsoperimetric * (d r * ((U r).card : ℝ))
        = d r * G.edgeIsoperimetric * ((U r).card : ℝ) := by ring
      _ ≤ d r * (G.toDigraph.outCutArcCount (U r) : ℝ) := hdr_cut_ge r
  have habs_eq : (∑ x : V, ∑ y : V, if G.Adj x y then |g x ^ 2 - g y ^ 2| else 0) =
      2 * ∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0 := by
    have hsym : (∑ x : V, ∑ y : V, if G.Adj x y then max (g y ^ 2 - g x ^ 2) 0 else 0) =
        ∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        simp [G.adj_comm]
    have hmax_abs : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := fun a b ↦ by
      rcases le_total b a with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
          max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
          max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
    calc (∑ x : V, ∑ y : V, if G.Adj x y then |g x ^ 2 - g y ^ 2| else 0)
        = (∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0) +
            ∑ x : V, ∑ y : V, if G.Adj x y then max (g y ^ 2 - g x ^ 2) 0 else 0 := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs
          · exact hmax_abs (g x ^ 2) (g y ^ 2)
          · simp
      _ = 2 * ∑ x : V, ∑ y : V, if G.Adj x y then max (g x ^ 2 - g y ^ 2) 0 else 0 := by
          rw [hsym]; ring
  linarith

/-- **Lower combinatorial Cheeger inequality** (product form): for every finite simple graph `G`,
`G.edgeIsoperimetric ^ 2 ≤ 2 * (G.maxDegree : ℝ) * G.algebraicConnectivity`. -/
theorem edgeIsoperimetric_sq_le_two_mul_maxDeg_mul_algConn [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeIsoperimetric ^ 2 ≤ 2 * (G.maxDegree : ℝ) * G.algebraicConnectivity := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · by_cases hdeg0 : G.maxDegree = 0
    · obtain ⟨A, _, _, hA⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
      have hcut0 : G.toDigraph.outCutArcCount A = 0 := by
        rw [Digraph.outCutArcCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨_, _, hadj⟩
        have hdeg_p : G.degree p.1 ≤ 0 := hdeg0 ▸ G.degree_le_maxDegree p.1
        have hpos_p : 0 < G.degree p.1 := Finset.card_pos.mpr
          ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr (by simpa using hadj)⟩
        omega
      rw [hA, hcut0, Nat.cast_zero, zero_div, hdeg0]
      simp
    · obtain ⟨g, hgnn, hg_pos, hsupp, hray⟩ := exists_half_support_nonneg_rayleigh G hcard
      have hsweep := sweep_cut_lower_bound G hcard hgnn hsupp
      let f₁ : V × V → ℝ := fun p ↦ if G.Adj p.1 p.2 then |g p.1 - g p.2| else 0
      let f₂ : V × V → ℝ := fun p ↦ if G.Adj p.1 p.2 then g p.1 + g p.2 else 0
      have hprod : (∑ p : V × V, f₁ p * f₂ p) =
          ∑ x : V, ∑ y : V, if G.Adj x y then |g x ^ 2 - g y ^ 2| else 0 := by
        rw [← Fintype.sum_prod_type' fun x y : V ↦
          if G.Adj x y then |g x ^ 2 - g y ^ 2| else 0]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [f₁, f₂]
        split_ifs with hadj
        · have hsum_nn : 0 ≤ g p.1 + g p.2 := add_nonneg (hgnn p.1) (hgnn p.2)
          calc |g p.1 - g p.2| * (g p.1 + g p.2)
              = |(g p.1 - g p.2) * (g p.1 + g p.2)| := by
                rw [abs_mul, abs_of_nonneg hsum_nn]
            _ = |g p.1 ^ 2 - g p.2 ^ 2| := by ring_nf
        · simp
      have hf₁_sq : (∑ p : V × V, f₁ p ^ 2) ≤
          2 * G.algebraicConnectivity * ∑ x : V, g x ^ 2 := by
        have heq : (∑ p : V × V, f₁ p ^ 2) =
            ∑ x : V, ∑ y : V, if G.Adj x y then (g x - g y) ^ 2 else 0 := by
          rw [← Fintype.sum_prod_type' fun x y : V ↦
            if G.Adj x y then (g x - g y) ^ 2 else 0]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [f₁]
          split_ifs <;> simp [sq_abs]
        linarith
      have hf₂_sq : (∑ p : V × V, f₂ p ^ 2) ≤
          4 * (G.maxDegree : ℝ) * ∑ x : V, g x ^ 2 := by
        have hle1 : (∑ p : V × V, f₂ p ^ 2) ≤
            ∑ x : V, ∑ y : V, if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0 := by
          rw [← Fintype.sum_prod_type' fun x y : V ↦
            if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp only [f₂]
          split_ifs
          · nlinarith [sq_nonneg (g p.1 - g p.2)]
          · norm_num
        have hdeg_sum : (∑ x : V, ∑ y : V, if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0) =
            4 * ∑ x : V, (G.degree x : ℝ) * g x ^ 2 := by
          have h1 : (∑ x : V, ∑ y : V, if G.Adj x y then g x ^ 2 else 0) =
              ∑ x : V, (G.degree x : ℝ) * g x ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← Finset.sum_filter,
                show (Finset.univ.filter fun y : V ↦ G.Adj x y) = G.neighborFinset x by
                  ext y; simp [G.mem_neighborFinset],
                Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
          have h2 : (∑ x : V, ∑ y : V, if G.Adj x y then g y ^ 2 else 0) =
              ∑ y : V, (G.degree y : ℝ) * g y ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ by
              simp_rw [G.adj_comm _ y]
              rw [← Finset.sum_filter,
                show (Finset.univ.filter fun x : V ↦ G.Adj y x) = G.neighborFinset y by
                  ext x; simp [G.mem_neighborFinset],
                Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
          have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0) =
              2 * (∑ x : V, ∑ y : V, if G.Adj x y then g x ^ 2 else 0) +
                2 * (∑ x : V, ∑ y : V, if G.Adj x y then g y ^ 2 else 0) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs <;> ring
          rw [hsplit, h1, h2]; ring
        have hdeg_le : (∑ x : V, (G.degree x : ℝ) * g x ^ 2) ≤
            (G.maxDegree : ℝ) * ∑ x : V, g x ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree x)) (sq_nonneg _)
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) f₁ f₂
      have hiso_nn : 0 ≤ G.edgeIsoperimetric := by
        obtain ⟨A, _, _, hA⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
        rw [hA]; positivity
      have hlhs_nn : 0 ≤ 2 * G.edgeIsoperimetric * ∑ x : V, g x ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hiso_nn) hg_pos.le
      have hsq_le : (2 * G.edgeIsoperimetric * ∑ x : V, g x ^ 2) ^ 2 ≤
          (2 * G.algebraicConnectivity * ∑ x : V, g x ^ 2) *
            (4 * (G.maxDegree : ℝ) * ∑ x : V, g x ^ 2) := by
        calc (2 * G.edgeIsoperimetric * ∑ x : V, g x ^ 2) ^ 2
            ≤ (∑ p : V × V, f₁ p * f₂ p) ^ 2 := by
              rw [hprod]
              exact pow_le_pow_left₀ hlhs_nn hsweep 2
          _ ≤ (∑ p : V × V, f₁ p ^ 2) * (∑ p : V × V, f₂ p ^ 2) := hcs
          _ ≤ (2 * G.algebraicConnectivity * ∑ x : V, g x ^ 2) *
                (4 * (G.maxDegree : ℝ) * ∑ x : V, g x ^ 2) :=
              mul_le_mul hf₁_sq hf₂_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) (algebraicConnectivity_nonneg G)) hg_pos.le)
      have hpos4 : 0 < 4 * (∑ x : V, g x ^ 2) ^ 2 := by positivity
      nlinarith
  · rw [edgeIsoperimetric_of_card_le_one G (by omega), zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (algebraicConnectivity_nonneg G)

/-- **Lower combinatorial Cheeger inequality** (quotient form): for every finite simple graph `G`,
`G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity`. -/
theorem edgeIsoperimetric_sq_div_two_mul_maxDegree_le_algebraicConnectivity [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity := by
  by_cases hdeg : G.maxDegree = 0
  · rw [hdeg, Nat.cast_zero, mul_zero, div_zero]
    exact algebraicConnectivity_nonneg G
  · have hpos : (0 : ℝ) < 2 * (G.maxDegree : ℝ) := by
      have : 0 < G.maxDegree := Nat.pos_of_ne_zero hdeg
      positivity
    rw [div_le_iff₀ hpos, mul_comm]
    exact G.edgeIsoperimetric_sq_le_two_mul_maxDeg_mul_algConn

/-- For any connected simple graph on `n = Fintype.card V ≥ 2` vertices,
`2 / n ≤ G.edgeIsoperimetric`. -/
theorem Connected.two_div_card_verts_le_edgeIsoperimetric {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    2 / (Fintype.card V : ℝ) ≤ G.edgeIsoperimetric := by
  classical
  obtain ⟨A, hpos, hhalf, hA⟩ := G.exists_finset_edgeIsoperimetric_eq hcard
  rw [hA]
  have hcompl_ne : (Finset.univ \ A).Nonempty := by
    have hlt : A.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    exact Finset.sdiff_nonempty.mpr fun hsub ↦
      not_le.mpr hlt (Finset.card_le_card hsub)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨v₀, hv₀⟩ := hcompl_ne
  have hv₀_not : v₀ ∉ A := (Finset.mem_sdiff.mp hv₀).2
  have hexists_arc : ∀ {x y : V}, G.Walk x y → x ∈ A → y ∉ A →
      ∃ a b : V, a ∈ A ∧ b ∉ A ∧ G.Adj a b := by
    intro x y w
    induction w with
    | nil => intro hx hy; exact (hy hx).elim
    | @cons x z y hadj w' ih =>
      intro hx hy
      by_cases hz : z ∈ A
      · exact ih hz hy
      · exact ⟨x, z, hx, hz, hadj⟩
  obtain ⟨w⟩ := hG u₀ v₀
  obtain ⟨a, b, ha, hb, hab⟩ := hexists_arc w hu₀ hv₀_not
  have hcut_pos : 1 ≤ G.toDigraph.outCutArcCount A := by
    rw [Digraph.outCutArcCount_eq_card_filter]
    exact Finset.card_pos.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hab⟩⟩
  have hcut_real : (1 : ℝ) ≤ (G.toDigraph.outCutArcCount A : ℝ) := by exact_mod_cast hcut_pos
  have ha_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hpos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2a : 2 * (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hhalf
  rw [div_le_div_iff₀ hn_pos ha_pos]
  nlinarith

/-- **Universal connected algebraic connectivity lower bound**: for any connected simple graph on
`n = Fintype.card V ≥ 2` vertices, `2 / n ^ 3 < G.algebraicConnectivity`. -/
theorem Connected.two_div_card_pow_three_lt_algebraicConnectivity [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 / (Fintype.card V : ℝ) ^ 3 < G.algebraicConnectivity := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG x₀ y₀
  have hdeg_pos : 0 < G.maxDegree := by
    cases w with
    | nil => exact (hxy₀ rfl).elim
    | @cons _ z _ hadj _ =>
      have hx₀ : 0 < G.degree x₀ := Finset.card_pos.mpr
        ⟨z, (G.mem_neighborFinset x₀ z).mpr hadj⟩
      exact lt_of_lt_of_le hx₀ (G.degree_le_maxDegree x₀)
  have hdeg_le : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le (Fintype.card V - 1) fun v ↦
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hdeg_lt : (G.maxDegree : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show G.maxDegree < Fintype.card V by omega)
  have hiso := hG.two_div_card_verts_le_edgeIsoperimetric hcard
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_div_pos : 0 < 2 / (Fintype.card V : ℝ) := div_pos zero_lt_two hn_pos
  have h2deg_pos : (0 : ℝ) < 2 * (G.maxDegree : ℝ) := by positivity
  have hsq : (2 / (Fintype.card V : ℝ)) ^ 2 ≤ G.edgeIsoperimetric ^ 2 :=
    pow_le_pow_left₀ h2_div_pos.le hiso 2
  calc 2 / (Fintype.card V : ℝ) ^ 3
      = (2 / (Fintype.card V : ℝ)) ^ 2 / (2 * (Fintype.card V : ℝ)) := by
        have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
    _ < (2 / (Fintype.card V : ℝ)) ^ 2 / (2 * (G.maxDegree : ℝ)) :=
        div_lt_div_of_pos_left (sq_pos_of_pos h2_div_pos) h2deg_pos (by linarith)
    _ ≤ G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) :=
        div_le_div_of_nonneg_right hsq h2deg_pos.le
    _ ≤ G.algebraicConnectivity :=
        G.edgeIsoperimetric_sq_div_two_mul_maxDegree_le_algebraicConnectivity

end CombinatorialCheeger

/-! ### 3. Invertible-Factor Laplacian Gram Spectra and Diagonal Scaling -/

section LaplacianGram

variable {V : Type*} [Fintype V]

private lemma posSemidef_transpose_mul_self (Q : Matrix V V ℝ) : (Qᵀ * Q).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self Q

variable [DecidableEq V]

private lemma mulVec_eq_zero_iff_lapMatrix_of_isUnit {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q W : Matrix V V ℝ} (hW : IsUnit W) (hWQ : W * Q = G.lapMatrix ℝ) (u : V → ℝ) :
    Q *ᵥ u = 0 ↔ G.lapMatrix ℝ *ᵥ u = 0 := by
  refine ⟨fun hu ↦ by rw [← hWQ, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero], fun hu ↦ ?_⟩
  obtain ⟨Wu, rfl⟩ := hW
  have h1 : (Wu : Matrix V V ℝ) *ᵥ (Q *ᵥ u) = 0 := by rwa [Matrix.mulVec_mulVec, hWQ]
  have h2 := congrArg ((↑Wu⁻¹ : Matrix V V ℝ) *ᵥ ·) h1
  simpa [Matrix.mulVec_mulVec] using h2

/-- If `W * Q = G.lapMatrix ℝ` with `W` invertible, then `(Qᵀ * Q) *ᵥ (fun _ ↦ c) = 0`. -/
theorem transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (c : ℝ) :
    (Qᵀ * Q) *ᵥ (fun _ : V ↦ c) = 0 := by
  have hL : G.lapMatrix ℝ *ᵥ (fun _ : V ↦ c) = 0 := by
    have h1 : (fun _ : V ↦ c) = c • (1 : V → ℝ) := by ext; simp
    rw [h1, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  have hQ : Q *ᵥ (fun _ : V ↦ c) = 0 :=
    (mulVec_eq_zero_iff_lapMatrix_of_isUnit hW hWQ _).mpr hL
  rw [← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_zero]

/-- On a connected graph `G`, if `W * Q = G.lapMatrix ℝ` with `W` invertible, then
`(Qᵀ * Q) *ᵥ u = 0` if and only if `u` is constant on `V`. -/
theorem Connected.transpose_mul_self_mulVec_eq_zero_iff_of_mul_eq_lapMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (u : V → ℝ) :
    (Qᵀ * Q) *ᵥ u = 0 ↔ ∀ x y : V, u x = u y := by
  constructor
  · intro h0
    have hdot : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = 0 := by
      calc (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
        _ = 0 := by rw [h0, dotProduct_zero]
    have hQu : Q *ᵥ u = 0 := dotProduct_self_eq_zero.mp hdot
    have hLu : G.lapMatrix ℝ *ᵥ u = 0 :=
      (mulVec_eq_zero_iff_lapMatrix_of_isUnit hW hWQ u).mp hQu
    exact fun x y ↦ (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G).mp hLu x y
      (hG x y)
  · intro hconst
    obtain ⟨x₀⟩ := hG.nonempty
    have hu_eq : u = fun _ : V ↦ u x₀ := funext fun x ↦ hconst x x₀
    rw [hu_eq]
    exact G.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix hW hWQ (u x₀)

/-- On a connected graph `G`, if `W * Q = G.lapMatrix ℝ` with `W` invertible, then
`dim_ℝ ker(Qᵀ * Q) = 1`. -/
theorem Connected.finrank_ker_transpose_mul_self_of_mul_eq_lapMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Qᵀ * Q))) = 1 := by
  obtain ⟨x₀⟩ := hG.nonempty
  let oneVec : V → ℝ := fun _ ↦ 1
  have hone_ne : oneVec ≠ 0 := fun h ↦ one_ne_zero (congrFun h x₀)
  have hker : LinearMap.ker (Matrix.toLin' (Qᵀ * Q)) = Submodule.span ℝ {oneVec} := by
    ext u
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      hG.transpose_mul_self_mulVec_eq_zero_iff_of_mul_eq_lapMatrix hW hWQ,
      Submodule.mem_span_singleton]
    refine ⟨fun hconst ↦ ⟨u x₀, funext fun x ↦ ?_⟩, fun ⟨a, hu⟩ x y ↦ ?_⟩
    · simp [oneVec, hconst x x₀]
    · subst hu; rfl
  rw [hker, finrank_span_singleton hone_ne]

/-- On a connected graph `G` with `2 ≤ Fintype.card V`, if `W * Q = G.lapMatrix ℝ` with `W`
invertible, then `0 < λ₂(Qᵀ * Q)`. -/
theorem Connected.secondSmallestEigenvalue_transpose_mul_self_pos {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (hcard : 2 ≤ Fintype.card V) :
    0 < Matrix.secondSmallestEigenvalue
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard := by
  have : Nonempty V := hG.nonempty
  exact Matrix.secondSmallestEigenvalue_pos
    (posSemidef_transpose_mul_self Q)
    (G.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix hW hWQ 1)
    (fun u hu ↦ (hG.transpose_mul_self_mulVec_eq_zero_iff_of_mul_eq_lapMatrix hW hWQ u).mp hu)
    hcard

/-- Zero-sum Rayleigh lower bound for `Qᵀ * Q` when `W * Q = G.lapMatrix ℝ` with `W` invertible:
for every `u : V → ℝ` with `∑ x, u x = 0`,
`λ₂(Qᵀ * Q) * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)`. -/
theorem Connected.secondSmallestEigenvalue_transpose_mul_self_mul_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (hcard : 2 ≤ Fintype.card V) {u : V → ℝ}
    (hu : ∑ x : V, u x = 0) :
    Matrix.secondSmallestEigenvalue
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard *
        (u ⬝ᵥ u) ≤
      u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis (ι := V)
  set S : Matrix V V ℝ := Qᵀ * Q
  have hS : S.PosSemidef := posSemidef_transpose_mul_self Q
  have hS1 : S *ᵥ (fun _ ↦ 1) = 0 :=
    G.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix hW hWQ 1
  have hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j := fun x hx ↦
    (hG.transpose_mul_self_mulVec_eq_zero_iff_of_mul_eq_lapMatrix hW hWQ x).mp hx
  have hproj : R *ᵥ (Rᵀ *ᵥ u) = u := by
    rw [hR.mulVec_transpose_mulVec]
    ext x
    rw [Matrix.consensusProjMatrix_mulVec_apply, hu, zero_div, sub_zero]
  have hsand := (Matrix.reducedMatrix_rayleigh_sandwich hS hS1 hker hcard hR (Rᵀ *ᵥ u)).1
  have hdot_u : (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u) = u ⬝ᵥ u := by
    calc (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u)
        = (R *ᵥ (Rᵀ *ᵥ u)) ⬝ᵥ (R *ᵥ (Rᵀ *ᵥ u)) := (hR.dotProduct_mulVec_self _).symm
      _ = u ⬝ᵥ u := by rw [hproj]
  have hquad_u : (Rᵀ *ᵥ u) ⬝ᵥ ((Rᵀ * S * R) *ᵥ (Rᵀ *ᵥ u)) = u ⬝ᵥ (S *ᵥ u) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hproj,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hproj]
  rwa [hdot_u, hquad_u] at hsand

/-- Variational characterization (`IsLeast`) of `λ₂(Qᵀ * Q)` over unit vectors orthogonal to `1`
when `W * Q = G.lapMatrix ℝ` with `W` invertible and `2 ≤ Fintype.card V`. -/
theorem Connected.isLeast_secondSmallestEigenvalue_transpose_mul_self {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (hcard : 2 ≤ Fintype.card V) :
    IsLeast {r : ℝ | ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)}
      (Matrix.secondSmallestEigenvalue
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard) := by
  have : Nonempty V := hG.nonempty
  set hSh := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)
  set lam₂ := Matrix.secondSmallestEigenvalue hSh hcard
  have hlam₂_pos : 0 < lam₂ :=
    hG.secondSmallestEigenvalue_transpose_mul_self_pos hW hWQ hcard
  refine ⟨?_, ?_⟩
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let k₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
    let u₂ : V → ℝ := ⇑(hSh.eigenvectorBasis (e k₂))
    have hu₂_unit : u₂ ⬝ᵥ u₂ = 1 := by
      have h : ‖hSh.eigenvectorBasis (e k₂)‖ ^ 2 = 1 := by
        rw [hSh.eigenvectorBasis.orthonormal.1 (e k₂), one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h
      simpa [u₂, dotProduct, sq] using h
    have hu₂_eig : (Qᵀ * Q) *ᵥ u₂ = lam₂ • u₂ := by
      have heq : hSh.eigenvalues (e k₂) = lam₂ := by
        simp [lam₂, Matrix.secondSmallestEigenvalue_def, Matrix.IsHermitian.eigenvalues, e, k₂]
      simpa [u₂, heq] using hSh.mulVec_eigenvectorBasis (e k₂)
    have hu₂_sum : ∑ x : V, u₂ x = 0 := by
      have hsym : (Qᵀ * Q).IsSymm := Matrix.isHermitian_iff_isSymm.mp hSh
      have hmul0 : lam₂ * (∑ x : V, u₂ x) = 0 := by
        calc lam₂ * (∑ x : V, u₂ x)
            = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (lam₂ • u₂) := by
              simp [dotProduct, ← Finset.mul_sum]
          _ = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ((Qᵀ * Q) *ᵥ u₂) := by rw [hu₂_eig]
          _ = ((Qᵀ * Q) *ᵥ (fun _ : V ↦ (1 : ℝ))) ⬝ᵥ u₂ := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
          _ = 0 := by
              rw [G.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix hW hWQ 1,
                zero_dotProduct]
      exact (mul_eq_zero.mp hmul0).resolve_left hlam₂_pos.ne'
    refine ⟨u₂, hu₂_unit, hu₂_sum, ?_⟩
    rw [hu₂_eig, dotProduct_smul, smul_eq_mul, hu₂_unit, mul_one]
  · rintro r ⟨u, hu_unit, hu_sum, rfl⟩
    have hle := hG.secondSmallestEigenvalue_transpose_mul_self_mul_le hW hWQ hcard hu_sum
    rwa [hu_unit, mul_one] at hle

/-- Infimum formula `λ₂(Qᵀ * Q) = sInf {uᵀ Qᵀ Q u : ‖u‖₂ = 1, ∑ u = 0}` when
`W * Q = G.lapMatrix ℝ` with `W` invertible and `2 ≤ Fintype.card V`. -/
theorem Connected.secondSmallestEigenvalue_transpose_mul_self_eq_sInf {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (hcard : 2 ≤ Fintype.card V) :
    Matrix.secondSmallestEigenvalue
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard =
      sInf {r : ℝ | ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)} :=
  (hG.isLeast_secondSmallestEigenvalue_transpose_mul_self hW hWQ hcard).csInf_eq.symm

/-- **Diagonal-scaled Laplacian Gram coercivity**: if `0 ≤ c` and `c ≤ |w v|` for all `v : V`,
then for `Q = Matrix.diagonal w * G.lapMatrix ℝ` and every zero-sum vector `u : V → ℝ`,
`c ^ 2 * G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)`. -/
theorem mul_algebraicConnectivity_sq_le_diagonal_lapMatrix_gram (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ v : V, c ≤ |w v|)
    {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    let Q := Matrix.diagonal w * G.lapMatrix ℝ
    c ^ 2 * G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) := by
  intro Q
  set z : V → ℝ := G.lapMatrix ℝ *ᵥ u
  have hray : G.algebraicConnectivity * (u ⬝ᵥ u) ≤ u ⬝ᵥ z :=
    algebraicConnectivity_mul_dotProduct_self_le G hu
  have hz_ge : G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ≤ z ⬝ᵥ z := by
    have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rcases eq_or_lt_of_le huu_nn with huu0 | huu_pos
    · rw [← huu0, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · have hcs : (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
      have hsq : (G.algebraicConnectivity * (u ⬝ᵥ u)) ^ 2 ≤ (u ⬝ᵥ z) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (algebraicConnectivity_nonneg G) huu_pos.le) hray 2
      have hcomb : G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
        nlinarith
      nlinarith
  have hQu_eq : u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) = ∑ v : V, (w v) ^ 2 * (z v) ^ 2 := by
    have h1 : u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) = (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
      have haux : ∀ A : Matrix V V ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := fun A ↦ by
        symm
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm]
      exact haux Q
    have h2 : Q *ᵥ u = fun v : V ↦ w v * z v := by
      dsimp only [Q, z]
      rw [← Matrix.mulVec_mulVec]
      ext v
      simp [Matrix.mulVec_diagonal]
    rw [h1, h2]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hQu_eq]
  calc c ^ 2 * G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u)
      ≤ c ^ 2 * (z ⬝ᵥ z) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hz_ge (sq_nonneg c)
    _ = ∑ v : V, c ^ 2 * (z v) ^ 2 := by
        simp [dotProduct, sq, Finset.mul_sum]
    _ ≤ ∑ v : V, (w v) ^ 2 * (z v) ^ 2 :=
        Finset.sum_le_sum fun v _ ↦ by
          have hwv : c ^ 2 ≤ (w v) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hc (hw v) 2
          exact mul_le_mul_of_nonneg_right hwv (sq_nonneg _)

/-- Eigenvalue lower bound `c ^ 2 * G.algebraicConnectivity ^ 2 ≤ λ₂(Qᵀ * Q)` for
`Q = Matrix.diagonal w * G.lapMatrix ℝ` on a connected graph `G` (`2 ≤ Fintype.card V`) when
`∀ v, w v ≠ 0` and `∀ v, c ≤ |w v|` (`0 ≤ c`). -/
theorem Connected.mul_algebraicConnectivity_sq_le_secondSmallestEigenvalue_diag_lapMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw_ne : ∀ v : V, w v ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ v : V, c ≤ |w v|) :
    let Q := Matrix.diagonal w * G.lapMatrix ℝ
    c ^ 2 * G.algebraicConnectivity ^ 2 ≤
      Matrix.secondSmallestEigenvalue
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard := by
  intro Q
  let W : Matrix V V ℝ := Matrix.diagonal fun v ↦ (w v)⁻¹
  have hW_unit : IsUnit W := by
    refine isUnit_iff_exists.mpr ⟨Matrix.diagonal w, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [W, inv_mul_cancel₀ (hw_ne i)]
      · simp [W, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [W, mul_inv_cancel₀ (hw_ne i)]
      · simp [W, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hWQ : W * Q = G.lapMatrix ℝ := by
    dsimp only [Q, W]
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag1 : (Matrix.diagonal fun v : V ↦ (w v)⁻¹ * w v) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hw_ne i)]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag1, Matrix.one_mul]
  obtain ⟨⟨u, hu_unit, hu_sum, hlam_eq⟩, _⟩ :=
    hG.isLeast_secondSmallestEigenvalue_transpose_mul_self hW_unit hWQ hcard
  have hgram := G.mul_algebraicConnectivity_sq_le_diagonal_lapMatrix_gram hc hw hu_sum
  rw [hu_unit, mul_one] at hgram
  exact hlam_eq ▸ hgram

end LaplacianGram

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Concrete non-combinatorial generalized Laplacian `M = Matrix.of (fun i j ↦ if i = j then 2
else -1)` on `K_2` (`Fin 2`). -/
def genLaplacianWitnessFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1

/-- Definitional unfolding of `SimpleGraph.genLaplacianWitnessFinTwo`. -/
theorem genLaplacianWitnessFinTwo_def :
    genLaplacianWitnessFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 :=
  rfl

/-- `genLaplacianWitnessFinTwo` is a generalized Laplacian of `K_2 = (⊤ : SimpleGraph (Fin 2))`. -/
theorem isGenLaplacian_genLaplacianWitnessFinTwo :
    (⊤ : SimpleGraph (Fin 2)).IsGenLaplacian genLaplacianWitnessFinTwo := by
  refine ⟨?_, fun x y hxy hnadj ↦ (hnadj (by rwa [SimpleGraph.top_adj])).elim, fun x y hadj ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [genLaplacianWitnessFinTwo]
  · have hxy : x ≠ y := by rwa [SimpleGraph.top_adj] at hadj
    fin_cases x <;> fin_cases y
    · exact (hxy rfl).elim
    · simp [genLaplacianWitnessFinTwo]
    · simp [genLaplacianWitnessFinTwo]
    · exact (hxy rfl).elim

/-- `genLaplacianWitnessFinTwo` has nonzero row sums (`M *ᵥ 1 ≠ 0`), witnessing that
`SimpleGraph.IsGenLaplacian` strictly generalizes combinatorial graph Laplacians. -/
theorem genLaplacianWitnessFinTwo_mulVec_one_ne_zero :
    genLaplacianWitnessFinTwo *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  simp [genLaplacianWitnessFinTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

/-- The smallest eigenvalue of `genLaplacianWitnessFinTwo` equals `1`. -/
theorem minEigenvalue_genLaplacianWitnessFinTwo :
    isGenLaplacian_genLaplacianWitnessFinTwo.isSymm.minEigenvalue = 1 := by
  let hMsym := isGenLaplacian_genLaplacianWitnessFinTwo.isSymm
  refine le_antisymm ?_ ?_
  · let u : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
    have hu_ne : u ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [u] at h0
    have hMu : genLaplacianWitnessFinTwo *ᵥ u = (1 : ℝ) • u := by
      ext i; fin_cases i <;>
        simp [genLaplacianWitnessFinTwo, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    exact (hMsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hMu).1
  · obtain ⟨v, hv_unit, hMv⟩ := hMsym.exists_unit_eigenvector_minEigenvalue
    have hquad : v ⬝ᵥ (genLaplacianWitnessFinTwo *ᵥ v) = hMsym.minEigenvalue := by
      rw [hMv, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
    have hv_sum : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hv_unit
    have hexp : v ⬝ᵥ (genLaplacianWitnessFinTwo *ᵥ v) =
        (v 0 ^ 2 + v 1 ^ 2) + (v 0 - v 1) ^ 2 := by
      simp [genLaplacianWitnessFinTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    nlinarith [sq_nonneg (v 0 - v 1)]

/-- **Connectedness sharpness**: on the disconnected edgeless graph `(⊥ : SimpleGraph (Fin 2))`,
the zero matrix is a generalized Laplacian whose `λ_min`-eigenspace has dimension `2 ≠ 1`. -/
theorem isGenLaplacian_bot_zero_and_finrank_eq_two :
    (⊥ : SimpleGraph (Fin 2)).IsGenLaplacian (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) -
          (Matrix.isSymm_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm).minEigenvalue •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 2 := by
  let h0sym : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.isSymm_zero
  refine ⟨⟨h0sym, fun _ _ _ _ ↦ rfl, fun _ _ hadj ↦ False.elim hadj⟩, ?_⟩
  have hmin0 : h0sym.minEigenvalue = 0 := by
    obtain ⟨v, hv_unit, h0v⟩ := h0sym.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := by rintro rfl; simp at hv_unit
    rw [Matrix.zero_mulVec] at h0v
    exact (smul_eq_zero.mp h0v.symm).resolve_right hv_ne
  rw [hmin0, zero_smul, sub_zero]
  have hker_top : LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) ℝ)) = ⊤ := by
    ext w; simp
  rw [hker_top, finrank_top, Module.finrank_fin_fun]

/-- **Upper-Cheeger equality witness on `K_2`**: on `(⊤ : SimpleGraph (Fin 2))`,
`edgeIsoperimetric = 1`, `maxDegree = 1`, and
`algebraicConnectivity = 2 = 2 * edgeIsoperimetric`. -/
theorem edgeIsoperimetric_and_cheeger_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity =
        2 * (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric := by
  have hiso : (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric = 1 := by
    obtain ⟨A, hpos, hhalf, hA⟩ :=
      (⊤ : SimpleGraph (Fin 2)).exists_finset_edgeIsoperimetric_eq (by simp)
    have hcardA : A.card = 1 := by simp at hhalf; omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcardA
    rw [hA, hcardA, Nat.cast_one, div_one]
    have hcut1 : (⊤ : SimpleGraph (Fin 2)).toDigraph.outCutArcCount {x} = 1 := by
      rw [outCutArcCount_toDigraph_eq_card_crossingEdges]
      fin_cases x <;> decide
    simp [hcut1]
  have hdeg : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  have halg : (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 := by
    have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
    have hsum := (⊤ : SimpleGraph (Fin 2)).sum_lapEigenvalues
    have hedges : ((⊤ : SimpleGraph (Fin 2)).edgeFinset).card = 1 := by decide
    have hzero : (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨1, by simp⟩ = 0 :=
      (⊤ : SimpleGraph (Fin 2)).lapEigenvalues_eq_zero_of_add_one_eq (by simp)
    rw [hedges, Nat.cast_one, mul_one] at hsum
    have hsum2 : (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨0, by simp⟩ +
        (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨1, by simp⟩ = 2 := by
      have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) =
          {⟨0, by simp⟩, ⟨1, by simp⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)] at hsum
      exact hsum
    rw [(⊤ : SimpleGraph (Fin 2)).algebraicConnectivity_of_two_le hcard]
    have hidx : (⟨Fintype.card (Fin 2) - 2, by omega⟩ : Fin (Fintype.card (Fin 2))) =
        ⟨0, by simp⟩ := by ext; simp
    rw [hidx]
    linarith
  refine ⟨hiso, hdeg, ?_⟩
  rw [halg, hiso]
  norm_num

end Witnesses

end SimpleGraph
