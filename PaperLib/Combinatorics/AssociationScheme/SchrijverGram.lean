module

public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Matrix.Order

/-!
# Gram-Matrix Maximum-Eigenvalue Characterization of Schrijver's $\vartheta'(G)$

This module establishes the entrywise-nonnegative orthonormal-representation Gram-matrix
characterization of Schrijver's $\vartheta'(G)$ on finite simple graphs under standard Lean axioms,
bridging `SimpleGraph.schrijverTheta`, `SimpleGraph.IsOrthonormalRep`, and
`Matrix.IsSymm.maxEigenvalue`:

1. **Representation Gram matrix (`SimpleGraph.repGramMatrix`)**: The real symmetric positive
   semidefinite matrix `(repGramMatrix u) i j = inner ℝ (u i) (u j)` associated with any
   map `u : V → EuclideanSpace ℝ (Fin d)`, together with its quadratic-form norm identity.
2. **Upper bound (`SimpleGraph.maxEigenvalue_repGramMatrix_le_schrijverTheta`)**: For every
   orthonormal representation `u` of `Gᶜ` with `0 ≤ inner ℝ (u i) (u j)` for all `i, j`,
   `(isSymm_repGramMatrix u).maxEigenvalue ≤ G.schrijverTheta`, proved by replacing a unit
   principal eigenvector `v` of `repGramMatrix u` by `|v|` via Rayleigh-quotient equality.
3. **Exact attainment and supremum characterizations**: Diagonalizing an optimal spectraplex matrix
   `B ∈ G.schrijverThetaSet` yields an entrywise-nonnegative orthonormal representation of `Gᶜ`
   whose Gram matrix attains `G.schrijverTheta` as its largest eigenvalue, giving both `IsGreatest`
   and `sSup` characterizations of `G.schrijverTheta`.
4. **Concrete witnesses on `Fin 2`**: Explicit evaluations and separation witnesses on `⊤` and `⊥`.

## Main declarations

* `SimpleGraph.repGramMatrix`, `SimpleGraph.repGramMatrix_def`,
  `SimpleGraph.repGramMatrix_apply`, `SimpleGraph.repGramMatrix_apply_self`,
  `SimpleGraph.isSymm_repGramMatrix`, `SimpleGraph.dotProduct_mulVec_repGramMatrix`,
  `SimpleGraph.dotProduct_mulVec_repGramMatrix_self`, `SimpleGraph.posSemidef_repGramMatrix`.
* `SimpleGraph.maxEigenvalue_repGramMatrix_le_schrijverTheta`.
* `SimpleGraph.exists_nonneg_isOrthonormalRep_maxEigenvalue_repGramMatrix_eq_schrijverTheta`.
* `SimpleGraph.isGreatest_repGramMatrix_maxEigenvalue_schrijverTheta`,
  `SimpleGraph.schrijverTheta_eq_sSup_maxEigenvalue_repGramMatrix`.
* `SimpleGraph.repGramMatrix_maxEigenvalue_top_fin_two`,
  `SimpleGraph.repGramMatrix_maxEigenvalue_bot_fin_two`.

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Representation Gram Matrix and Basic Spectral Properties -/

section RepGramMatrix

/-- The **representation Gram matrix** of a Euclidean map `u : V → EuclideanSpace ℝ (Fin d)`,
with `(i, j)` entry `inner ℝ (u i) (u j)`. -/
noncomputable def repGramMatrix {V : Type*} {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ inner ℝ (u i) (u j)

/-- Definitional unfolding of `SimpleGraph.repGramMatrix`. -/
theorem repGramMatrix_def {V : Type*} {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) :
    repGramMatrix u = Matrix.of fun i j ↦ inner ℝ (u i) (u j) := by
  rfl

/-- Entry formula for `SimpleGraph.repGramMatrix`: `(repGramMatrix u) i j = inner ℝ (u i) (u j)`. -/
@[simp, grind =]
theorem repGramMatrix_apply {V : Type*} {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) (i j : V) :
    repGramMatrix u i j = inner ℝ (u i) (u j) := by
  rfl

/-- Diagonal entry formula for `SimpleGraph.repGramMatrix`: `(repGramMatrix u) i i = ‖u i‖ ^ 2`. -/
theorem repGramMatrix_apply_self {V : Type*} {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    repGramMatrix u i i = ‖u i‖ ^ 2 := by
  rw [repGramMatrix_apply, real_inner_self_eq_norm_sq]

/-- Every representation Gram matrix `SimpleGraph.repGramMatrix u` is real symmetric. -/
theorem isSymm_repGramMatrix {V : Type*} {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) :
    (repGramMatrix u).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [real_inner_comm]

/-- Bilinear-form identity for `SimpleGraph.repGramMatrix`:
`x ⬝ᵥ (repGramMatrix u *ᵥ y) = inner ℝ (∑ i, x i • u i) (∑ j, y j • u j)`. -/
theorem dotProduct_mulVec_repGramMatrix {V : Type*} [Fintype V] {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) (x y : V → ℝ) :
    x ⬝ᵥ (repGramMatrix u *ᵥ y) = inner ℝ (∑ i : V, x i • u i) (∑ j : V, y j • u j) := by
  calc x ⬝ᵥ (repGramMatrix u *ᵥ y)
    _ = ∑ i : V, x i * ∑ j : V, inner ℝ (u i) (u j) * y j := by
      simp only [dotProduct, Matrix.mulVec, repGramMatrix_apply]
    _ = ∑ i : V, ∑ j : V, x i * (y j * inner ℝ (u i) (u j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = inner ℝ (∑ i : V, x i • u i) (∑ j : V, y j • u j) := by
      rw [Finset.sum_comm]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Quadratic-form norm identity for `SimpleGraph.repGramMatrix`:
`x ⬝ᵥ (repGramMatrix u *ᵥ x) = ‖∑ i, x i • u i‖ ^ 2`. -/
theorem dotProduct_mulVec_repGramMatrix_self {V : Type*} [Fintype V] {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) (x : V → ℝ) :
    x ⬝ᵥ (repGramMatrix u *ᵥ x) = ‖∑ i : V, x i • u i‖ ^ 2 := by
  rw [dotProduct_mulVec_repGramMatrix, real_inner_self_eq_norm_sq]

/-- On a finite vertex type, `SimpleGraph.repGramMatrix u` is positive semidefinite. -/
theorem posSemidef_repGramMatrix {V : Type*} [Finite V] {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) :
    (repGramMatrix u).PosSemidef := by
  cases nonempty_fintype V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_repGramMatrix u).isHermitian
    fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_repGramMatrix_self]
  exact sq_nonneg _

end RepGramMatrix

/-! ### 2. Maximum-Eigenvalue Characterization of Schrijver's $\vartheta'(G)$ -/

section SchrijverGramChar

private lemma posSemidef_apply_eq_zero_of_diag_eq_zero {V : Type*} [Finite V]
    {B : Matrix V V ℝ} (hB : B.PosSemidef) {i : V} (hii : B i i = 0) (j : V) :
    B i j = 0 ∧ B j i = 0 := by
  classical
  cases nonempty_fintype V
  let S : Matrix (Fin 2) (Fin 2) ℝ := B.submatrix ![i, j] ![i, j]
  have hS : S.PosSemidef := hB.submatrix ![i, j]
  let x : Fin 2 → ℝ := ![1, 0]
  have hx : star x ⬝ᵥ (S *ᵥ x) = 0 := by
    simp [S, x, Fin.sum_univ_two, dotProduct, Matrix.mulVec, hii]
  have hSx : S *ᵥ x = 0 := hS.dotProduct_mulVec_zero_iff.mp hx
  have hji : B j i = 0 := by
    simpa [S, x, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using congrFun hSx 1
  refine ⟨?_, hji⟩
  have hsymm := hB.isHermitian.apply i j
  simpa [star_trivial, hji] using hsymm.symm

/-- **Gram maximum-eigenvalue upper bound for Schrijver's $\vartheta'$**: for every finite
nonempty simple graph `G`, every real orthonormal representation `u` of `Gᶜ` with nonnegative
pairwise inner products satisfies `(isSymm_repGramMatrix u).maxEigenvalue ≤ G.schrijverTheta`. -/
theorem maxEigenvalue_repGramMatrix_le_schrijverTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)}
    (hu : Gᶜ.IsOrthonormalRep u) (hnn : ∀ i j : V, 0 ≤ inner ℝ (u i) (u j)) :
    (isSymm_repGramMatrix u).maxEigenvalue ≤ G.schrijverTheta := by
  let M : Matrix V V ℝ := repGramMatrix u
  have hM : M.IsSymm := isSymm_repGramMatrix u
  let lam : ℝ := hM.maxEigenvalue
  obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  let w : V → ℝ := fun i ↦ |v i|
  have hw1 : w ⬝ᵥ w = 1 := by
    simpa [w, dotProduct, ← sq, sq_abs] using hv1
  have hvMv : v ⬝ᵥ (M *ᵥ v) = lam := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hv_le_w : v ⬝ᵥ (M *ᵥ v) ≤ w ⬝ᵥ (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hMij : 0 ≤ M i j := hnn i j
    have habs : v i * (M i j * v j) ≤ |v i * (M i j * v j)| := le_abs_self _
    simpa [w, abs_mul, abs_of_nonneg hMij, mul_assoc] using habs
  have hw_le : w ⬝ᵥ (M *ᵥ w) ≤ lam := by
    simpa [hw1] using hM.dotProduct_mulVec_le_maxEigenvalue_mul w
  have hw_eq : w ⬝ᵥ (M *ᵥ w) = lam * (w ⬝ᵥ w) := by
    rw [hw1, mul_one]
    exact le_antisymm hw_le (hvMv ▸ hv_le_w)
  have heig_w : M *ᵥ w = lam • w := hM.mulVec_eq_maxEigenvalue_smul_of_dotProduct hw_eq
  let B : Matrix V V ℝ := Matrix.of fun i j ↦ w i * M i j * w j
  have hB_symm : B.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [B, Matrix.of_apply]
    rw [hM.apply j i]
    ring
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB_symm.isHermitian fun x ↦ ?_
    have hq : star x ⬝ᵥ (B *ᵥ x) =
        (fun i ↦ w i * x i) ⬝ᵥ (M *ᵥ fun i ↦ w i * x i) := by
      simp only [B, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hq]
    simpa only [star_trivial] using
      (posSemidef_repGramMatrix u).dotProduct_mulVec_nonneg (fun i ↦ w i * x i)
  have hB_tr : B.trace = 1 := by
    have hdiag : ∀ i : V, B i i = w i * w i := fun i ↦ by
      have hMii : M i i = 1 := by
        simp only [M, repGramMatrix_apply_self, hu.1 i, one_pow]
      simp [B, hMii]
    simpa [Matrix.trace, Matrix.diag_apply, hdiag, dotProduct] using hw1
  have hB_adj : ∀ i j : V, G.Adj i j → B i j = 0 := fun i j hadj ↦ by
    have hne : i ≠ j := G.ne_of_adj hadj
    have hnc : ¬ Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, hadj]
    have hMij : M i j = 0 := hu.2 i j hne hnc
    simp [B, hMij]
  have hB_nn : ∀ i j : V, 0 ≤ B i j := fun i j ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (hnn i j)) (abs_nonneg _)
  have hB_mem : B ∈ G.schrijverThetaSet :=
    mem_schrijverThetaSet_iff.mpr ⟨hB_psd, hB_tr, hB_adj, hB_nn⟩
  have hB_sum : (∑ i : V, ∑ j : V, B i j) = lam := by
    calc ∑ i : V, ∑ j : V, B i j
      _ = ∑ i : V, w i * ∑ j : V, M i j * w j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [B, mul_assoc]
      _ = w ⬝ᵥ (M *ᵥ w) := rfl
      _ = lam := by rw [heig_w, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  change lam ≤ G.schrijverTheta
  rw [← hB_sum]
  exact G.sum_le_schrijverTheta hB_mem

/-- **Attainment of the Gram maximum-eigenvalue characterization**: every nonempty finite simple
graph `G` admits a dimension `d : ℕ` and an entrywise-nonnegative real orthonormal representation
`u : V → EuclideanSpace ℝ (Fin d)` of `Gᶜ` such that
`(isSymm_repGramMatrix u).maxEigenvalue = G.schrijverTheta`. -/
theorem exists_nonneg_isOrthonormalRep_maxEigenvalue_repGramMatrix_eq_schrijverTheta
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)),
      Gᶜ.IsOrthonormalRep u ∧ (∀ i j : V, 0 ≤ inner ℝ (u i) (u j)) ∧
        (isSymm_repGramMatrix u).maxEigenvalue = G.schrijverTheta := by
  classical
  obtain ⟨B, hB_mem, hB_sum⟩ := G.exists_mem_schrijverThetaSet_eq_schrijverTheta
  rcases mem_schrijverThetaSet_iff.mp hB_mem with ⟨hB_psd, hB_tr, hB_adj, hB_nn⟩
  let hH : B.IsHermitian := hB_psd.isHermitian
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hB_eq : B = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hB_entry : ∀ i j : V,
      B i j = ∑ a : V, U i a * hH.eigenvalues a * U j a := fun i j ↦ by
    conv_lhs => rw [hB_eq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, star_trivial, mul_assoc]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let d : ℕ := Fintype.card V + Fintype.card V
  let vec : V → Fin (Fintype.card V) ⊕ Fin (Fintype.card V) → ℝ := fun i s ↦
    match s with
    | Sum.inl k =>
      if 0 < B i i then
        (Real.sqrt (B i i))⁻¹ * Real.sqrt (hH.eigenvalues (e k)) * U i (e k)
      else 0
    | Sum.inr l => if B i i = 0 ∧ e l = i then 1 else 0
  let u : V → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 (vec i ∘ finSumFinEquiv.symm)
  have hinner_split : ∀ i j : V,
      inner ℝ (u i) (u j) =
        (∑ k : Fin (Fintype.card V), vec i (Sum.inl k) * vec j (Sum.inl k)) +
          ∑ l : Fin (Fintype.card V), vec i (Sum.inr l) * vec j (Sum.inr l) := fun i j ↦ by
    rw [PiLp.inner_apply]
    simp only [u, Function.comp_apply, RCLike.inner_apply, conj_trivial]
    rw [Equiv.sum_comp finSumFinEquiv.symm (fun s ↦ vec j s * vec i s), Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hinner_pos : ∀ {i j : V}, 0 < B i i → 0 < B j j →
      inner ℝ (u i) (u j) = (Real.sqrt (B i i) * Real.sqrt (B j j))⁻¹ * B i j := by
    intro i j hi hj
    rw [hinner_split]
    have hright : (∑ l : Fin (Fintype.card V), vec i (Sum.inr l) * vec j (Sum.inr l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [vec, hi.ne']
    have hterm : ∀ k : Fin (Fintype.card V),
        vec i (Sum.inl k) * vec j (Sum.inl k) =
          (Real.sqrt (B i i) * Real.sqrt (B j j))⁻¹ *
            (U i (e k) * hH.eigenvalues (e k) * U j (e k)) := fun k ↦ by
      simp only [vec, hi, ↓reduceIte, hj]
      have hsq : Real.sqrt (hH.eigenvalues (e k)) * Real.sqrt (hH.eigenvalues (e k)) =
          hH.eigenvalues (e k) :=
        Real.mul_self_sqrt (hB_psd.eigenvalues_nonneg (e k))
      calc ((Real.sqrt (B i i))⁻¹ * Real.sqrt (hH.eigenvalues (e k)) * U i (e k)) *
            ((Real.sqrt (B j j))⁻¹ * Real.sqrt (hH.eigenvalues (e k)) * U j (e k))
        _ = ((Real.sqrt (B i i))⁻¹ * (Real.sqrt (B j j))⁻¹) *
            (U i (e k) * (Real.sqrt (hH.eigenvalues (e k)) *
              Real.sqrt (hH.eigenvalues (e k))) * U j (e k)) := by ring
        _ = (Real.sqrt (B i i) * Real.sqrt (B j j))⁻¹ *
            (U i (e k) * hH.eigenvalues (e k) * U j (e k)) := by
          rw [hsq, ← mul_inv]
    rw [hright, add_zero]
    simp_rw [hterm, ← Finset.mul_sum, e.sum_comp (fun a ↦ U i a * hH.eigenvalues a * U j a),
      ← hB_entry i j]
  have hinner_zero : ∀ {i j : V}, B i i = 0 ∨ B j j = 0 →
      inner ℝ (u i) (u j) = if i = j then 1 else 0 := by
    intro i j hzero
    rw [hinner_split]
    have hleft : (∑ k : Fin (Fintype.card V), vec i (Sum.inl k) * vec j (Sum.inl k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rcases hzero with hii | hjj
        · simp [vec, hii]
        · simp [vec, hjj]
    rw [hleft, zero_add]
    by_cases hij : i = j
    · subst hij
      have hii : B i i = 0 := hzero.elim id id
      simp only [vec, hii, true_and, ↓reduceIte]
      have hpt : ∀ l : Fin (Fintype.card V),
          ((if e l = i then (1 : ℝ) else 0) * if e l = i then (1 : ℝ) else 0) =
            if e l = i then 1 else 0 := fun l ↦ by split_ifs <;> norm_num
      simp_rw [hpt]
      rw [e.sum_comp (fun a ↦ if a = i then (1 : ℝ) else 0)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : e l = i
      · have hlj : e l ≠ j := hli ▸ hij
        simp [vec, hlj]
      · simp [vec, hli]
  have hu_norm : ∀ i : V, ‖u i‖ = 1 := fun i ↦ by
    have hinner_self : inner ℝ (u i) (u i) = 1 := by
      rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := i)) with hi | hi
      · rw [hinner_pos hi hi, Real.mul_self_sqrt hi.le, inv_mul_cancel₀ hi.ne']
      · rw [hinner_zero (Or.inl hi.symm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner_self]
    nlinarith [norm_nonneg (u i)]
  have hu_nn : ∀ i j : V, 0 ≤ inner ℝ (u i) (u j) := fun i j ↦ by
    rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := i)) with hi | hi
    · rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := j)) with hj | hj
      · rw [hinner_pos hi hj]
        exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (hB_nn i j)
      · rw [hinner_zero (Or.inr hj.symm)]
        split_ifs <;> norm_num
    · rw [hinner_zero (Or.inl hi.symm)]
      split_ifs <;> norm_num
  have hu_rep : Gᶜ.IsOrthonormalRep u := by
    refine ⟨hu_norm, fun i j hij hna ↦ ?_⟩
    have hadj : G.Adj i j := by simpa [SimpleGraph.compl_adj, hij] using hna
    have hBij : B i j = 0 := hB_adj i j hadj
    rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := i)) with hi | hi
    · rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := j)) with hj | hj
      · rw [hinner_pos hi hj, hBij, mul_zero]
      · rw [hinner_zero (Or.inr hj.symm), ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    · rw [hinner_zero (Or.inl hi.symm), ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  let v : V → ℝ := fun i ↦ Real.sqrt (B i i)
  have hv1 : v ⬝ᵥ v = 1 := by
    have hsq : ∀ i : V, v i * v i = B i i := fun i ↦ Real.mul_self_sqrt hB_psd.diag_nonneg
    simpa [dotProduct, hsq, Matrix.trace, Matrix.diag_apply] using hB_tr
  have hv_entry : ∀ i j : V, v i * repGramMatrix u i j * v j = B i j := fun i j ↦ by
    rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := i)) with hi | hi
    · rcases lt_or_eq_of_le (hB_psd.diag_nonneg (i := j)) with hj | hj
      · rw [repGramMatrix_apply, hinner_pos hi hj]
        have hsi : Real.sqrt (B i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
        have hsj : Real.sqrt (B j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
        dsimp only [v]
        field_simp [hsi, hsj]
      · have hjj : B j j = 0 := hj.symm
        have hBij : B i j = 0 := (posSemidef_apply_eq_zero_of_diag_eq_zero hB_psd hjj i).2
        simp [v, hjj, hBij]
    · have hii : B i i = 0 := hi.symm
      have hBij : B i j = 0 := (posSemidef_apply_eq_zero_of_diag_eq_zero hB_psd hii j).1
      simp [v, hii, hBij]
  have hray_eq : v ⬝ᵥ (repGramMatrix u *ᵥ v) = G.schrijverTheta := by
    rw [← hB_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, hv_entry i j]
  have hge : G.schrijverTheta ≤ (isSymm_repGramMatrix u).maxEigenvalue := by
    have hle := (isSymm_repGramMatrix u).dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [hray_eq, hv1, mul_one] at hle
  exact ⟨d, u, hu_rep, hu_nn,
    le_antisymm (G.maxEigenvalue_repGramMatrix_le_schrijverTheta hu_rep hu_nn) hge⟩

/-- **`IsGreatest` characterization of Schrijver's $\vartheta'(G)$**: `G.schrijverTheta` is the
greatest value of `(isSymm_repGramMatrix u).maxEigenvalue` over all finite-dimensional real
orthonormal representations `u` of `Gᶜ` with entrywise-nonnegative pairwise inner products. -/
theorem isGreatest_repGramMatrix_maxEigenvalue_schrijverTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    IsGreatest
      {lam : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)),
        Gᶜ.IsOrthonormalRep u ∧ (∀ i j : V, 0 ≤ inner ℝ (u i) (u j)) ∧
          (isSymm_repGramMatrix u).maxEigenvalue = lam}
      G.schrijverTheta := by
  refine ⟨G.exists_nonneg_isOrthonormalRep_maxEigenvalue_repGramMatrix_eq_schrijverTheta, ?_⟩
  rintro _ ⟨d, u, hu, hnn, rfl⟩
  exact G.maxEigenvalue_repGramMatrix_le_schrijverTheta hu hnn

/-- **Supremum characterization of Schrijver's $\vartheta'(G)$**: `G.schrijverTheta` equals the
supremum of `(isSymm_repGramMatrix u).maxEigenvalue` over all finite-dimensional real orthonormal
representations `u` of `Gᶜ` with entrywise-nonnegative pairwise inner products. -/
theorem schrijverTheta_eq_sSup_maxEigenvalue_repGramMatrix {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.schrijverTheta = sSup
      {lam : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)),
        Gᶜ.IsOrthonormalRep u ∧ (∀ i j : V, 0 ≤ inner ℝ (u i) (u j)) ∧
          (isSymm_repGramMatrix u).maxEigenvalue = lam} :=
  G.isGreatest_repGramMatrix_maxEigenvalue_schrijverTheta.csSup_eq.symm

end SchrijverGramChar

/-! ### 3. Concrete Evaluations and Separation Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Concrete attainment witness on `⊤ : SimpleGraph (Fin 2)`: the standard orthonormal basis
`u i = EuclideanSpace.single i 1` in `EuclideanSpace ℝ (Fin 2)` is an entrywise-nonnegative
orthonormal representation of `(⊤ : SimpleGraph (Fin 2))ᶜ = ⊥` with `repGramMatrix u = 1` and
maximum eigenvalue `1 = (⊤ : SimpleGraph (Fin 2)).schrijverTheta`. -/
theorem repGramMatrix_maxEigenvalue_top_fin_two :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)
    (⊤ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u ∧
      (∀ i j : Fin 2, 0 ≤ inner ℝ (u i) (u j)) ∧
      repGramMatrix u = 1 ∧
      (isSymm_repGramMatrix u).maxEigenvalue = (⊤ : SimpleGraph (Fin 2)).schrijverTheta ∧
      (⊤ : SimpleGraph (Fin 2)).schrijverTheta = 1 := by
  intro u
  have hgram : repGramMatrix u = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [u, repGramMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.one_apply] <;> norm_num
  have hu_nn : ∀ i j : Fin 2, 0 ≤ inner ℝ (u i) (u j) := fun i j ↦ by
    rw [← repGramMatrix_apply u i j, hgram]
    fin_cases i <;> fin_cases j <;> simp
  have hu_rep : (⊤ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u := by
    refine ⟨fun i ↦ ?_, fun i j hij _ ↦ ?_⟩
    · have hsq : ‖u i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, ← repGramMatrix_apply u i i, hgram, Matrix.one_apply_eq]
      nlinarith [norm_nonneg (u i)]
    · rw [← repGramMatrix_apply u i j, hgram, Matrix.one_apply_ne hij]
  have hmax : (isSymm_repGramMatrix u).maxEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · refine (isSymm_repGramMatrix u).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hquad : c ⬝ᵥ (repGramMatrix u *ᵥ c) = c ⬝ᵥ c := by
        rw [hgram, Matrix.one_mulVec]
      rw [hquad, one_mul]
    · let v : Fin 2 → ℝ := ![1, 0]
      have hv1 : v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_two]
      have hquad : v ⬝ᵥ (repGramMatrix u *ᵥ v) = 1 := by
        rw [hgram, Matrix.one_mulVec, hv1]
      have hray := (isSymm_repGramMatrix u).dotProduct_mulVec_le_maxEigenvalue_mul v
      rwa [hquad, hv1, mul_one] at hray
  exact ⟨hu_rep, hu_nn, hgram, hmax.trans schrijverTheta_top_fin_two.symm,
    schrijverTheta_top_fin_two⟩

/-- Concrete attainment and separation witness on `⊥ : SimpleGraph (Fin 2)`: the constant unit
vector map `u i = ![1]` in `EuclideanSpace ℝ (Fin 1)` is an entrywise-nonnegative orthonormal
representation of `(⊥ : SimpleGraph (Fin 2))ᶜ = ⊤` (but not of `(⊤ : SimpleGraph (Fin 2))ᶜ = ⊥`)
with all-ones Gram matrix and maximum eigenvalue `2 = (⊥ : SimpleGraph (Fin 2)).schrijverTheta`. -/
theorem repGramMatrix_maxEigenvalue_bot_fin_two :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    (⊥ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u ∧
      (∀ i j : Fin 2, 0 ≤ inner ℝ (u i) (u j)) ∧
      ¬ (⊤ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u ∧
      repGramMatrix u = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∧
      (isSymm_repGramMatrix u).maxEigenvalue = (⊥ : SimpleGraph (Fin 2)).schrijverTheta ∧
      (⊥ : SimpleGraph (Fin 2)).schrijverTheta = 2 := by
  intro u
  have hgram : repGramMatrix u = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j
    simp only [u, repGramMatrix_apply, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, Matrix.of_apply]
    norm_num
  have hu_nn : ∀ i j : Fin 2, 0 ≤ inner ℝ (u i) (u j) := fun i j ↦ by
    rw [← repGramMatrix_apply u i j, hgram, Matrix.of_apply]
    norm_num
  have hu_rep : (⊥ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u := by
    refine ⟨fun i ↦ ?_, fun i j hij hna ↦ False.elim (hna (by simp [hij]))⟩
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← repGramMatrix_apply u i i, hgram, Matrix.of_apply]
    nlinarith [norm_nonneg (u i)]
  have hu_not_top : ¬ (⊤ : SimpleGraph (Fin 2))ᶜ.IsOrthonormalRep u := by
    intro htop
    have h01 := htop.2 0 1 (by decide) (by simp)
    rw [← repGramMatrix_apply u 0 1, hgram, Matrix.of_apply] at h01
    norm_num at h01
  have hmax : (isSymm_repGramMatrix u).maxEigenvalue = 2 := by
    refine le_antisymm ?_ ?_
    · refine (isSymm_repGramMatrix u).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hquad : c ⬝ᵥ (repGramMatrix u *ᵥ c) = (c 0 + c 1) ^ 2 := by
        rw [hgram]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, one_mul]
        ring
      have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, sq]
      rw [hquad, hcc]
      nlinarith [sq_nonneg (c 0 - c 1)]
    · let v : Fin 2 → ℝ := ![1, 1]
      have hv2 : v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
      have hvMv : v ⬝ᵥ (repGramMatrix u *ᵥ v) = 4 := by
        rw [hgram]
        simp only [v, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two]
        norm_num
      have hray := (isSymm_repGramMatrix u).dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [hv2, hvMv] at hray
      linarith
  exact ⟨hu_rep, hu_nn, hu_not_top, hgram, hmax.trans schrijverTheta_bot_fin_two.symm,
    schrijverTheta_bot_fin_two⟩

end FinTwoWitnesses

end SimpleGraph
