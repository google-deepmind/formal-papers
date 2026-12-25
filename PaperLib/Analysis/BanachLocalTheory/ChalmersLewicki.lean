module

public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
public import PaperLib.Analysis.BanachLocalTheory.WeightedSeidel
public import PaperLib.Analysis.Matrix.KyFan

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Chalmers–Lewicki Trace Characterization for Maximal Relative Projection Constants

This module proves the Chalmers–Lewicki / Foucart–Skrzypek variational characterizations of maximal
relative projection constants (`NormedSpace.maxRelProjConst`, $\lambda(r, n)$) over $\mathbb{R}$
as the maxima of top-$r$ eigenvalue sums of weighted Seidel matrices
`SimpleGraph.weightedSeidelMatrix` and Gram absolute sums `Matrix.gramAbsSum` over
`Matrix.stiefelMatrixSet`, together with `r`-dimensional subspace attainment inside
`PiLp ∞ (fun _ : Fin n ↦ ℝ)`.

## Main declarations

- `NormedSpace.maxRelProjConst_eq_sSup_weightedSeidelMatrix`,
  `NormedSpace.maxRelProjConst_eq_sSup_gramAbsSum`,
  `NormedSpace.exists_submodule_piLp_top_attaining_maxRelProjConst`,
  `Matrix.exists_stiefel_feasibleWeight_attaining_maxRelProjConst`,
  `SimpleGraph.exists_graph_feasibleWeight_attaining_maxRelProjConst`,
  `Matrix.gramAbsSum_le_maxRelProjConst`,
  `SimpleGraph.sum_eigenvalues₀_weightedSeidelMatrix_le_maxRelProjConst`.

## References

* Hitesh Kumar, Bojan Mohar, Seyed Ahmad Mojallal, Shivaramakrishna Pragada, *Stability of
  maximal relative projection constants*, arXiv:2609.03200 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ENNReal NNReal Topology

section ChalmersLewicki

open scoped InnerProductSpace

private lemma piLp_top_norm_le_iff {n : ℕ} {x : PiLp ∞ (fun _ : Fin n ↦ ℝ)} {c : ℝ}
    (hc : 0 ≤ c) : ‖x‖ ≤ c ↔ ∀ i : Fin n, |x.ofLp i| ≤ c := by
  refine ⟨fun hx i ↦ (PiLp.norm_apply_le x i).trans hx, fun h ↦ ?_⟩
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin n) with hE | hN
  · simp [hc]
  · exact ciSup_le fun i ↦ h i

private lemma stiefel_mulVec_injective {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r)) : Function.Injective U.mulVec := by
  intro c₁ c₂ hc
  have hgram : Uᵀ * U = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  calc c₁ = (Uᵀ * U) *ᵥ c₁ := by rw [hgram, Matrix.one_mulVec]
    _ = Uᵀ *ᵥ (U *ᵥ c₁) := by rw [Matrix.mulVec_mulVec]
    _ = Uᵀ *ᵥ (U *ᵥ c₂) := by rw [hc]
    _ = (Uᵀ * U) *ᵥ c₂ := by rw [Matrix.mulVec_mulVec]
    _ = c₂ := by rw [hgram, Matrix.one_mulVec]

private def adjSignGraph {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∑ k : Fin r, U i k * U j k < 0
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

private lemma adjSignGraph_spec {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (i j : Fin n) :
    (adjSignGraph U).Adj i j ↔ i ≠ j ∧ ∑ k : Fin r, U i k * U j k < 0 :=
  Iff.rfl

private def subspaceOfMatrix {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
  LinearMap.range ((WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin)

private lemma mem_subspaceOfMatrix_iff {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {y : PiLp ∞ (fun _ : Fin n ↦ ℝ)} :
    y ∈ subspaceOfMatrix A ↔ ∃ c : Fin r → ℝ, WithLp.toLp ∞ (A *ᵥ c) = y :=
  Iff.rfl

private lemma finrank_subspaceOfMatrix {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec) :
    Module.finrank ℝ (subspaceOfMatrix A) = r := by
  let T_lin : (Fin r → ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin
  have hT_inj : Function.Injective T_lin :=
    (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).symm.injective.comp hA
  rw [show subspaceOfMatrix A = LinearMap.range T_lin from rfl,
    (LinearEquiv.ofInjective T_lin hT_inj).symm.finrank_eq, Module.finrank_fin_fun]

private lemma exists_stiefel_subspaceOfMatrix_eq {r n : ℕ}
    (Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))) (hY : Module.finrank ℝ Y = r) :
    ∃ A ∈ stiefelMatrixSet (Fin n) (Fin r), subspaceOfMatrix A = Y := by
  let e : PiLp ∞ (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let Y₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Y.map e.toLinearMap
  have hdim₂ : Module.finrank ℝ Y₂ = r := by
    rw [← hY]
    exact (e.submoduleMap Y).symm.finrank_eq
  let b := (stdOrthonormalBasis ℝ Y₂).reindex (finCongr hdim₂)
  let A : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ (Fin n)) i
  have hA : A ∈ stiefelMatrixSet (Fin n) (Fin r) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b'
    have h := (orthonormal_iff_ite.mp b.orthonormal) a b'
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  refine ⟨A, hA, ?_⟩
  ext y
  rw [mem_subspaceOfMatrix_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hc_mem : (∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin n))) ∈ Y₂ :=
      Submodule.sum_mem Y₂ fun k _ ↦ Submodule.smul_mem Y₂ _ (b k).property
    rcases hc_mem with ⟨z, hz, hz_eq⟩
    have hz_val : z = WithLp.toLp ∞ (A *ᵥ c) := by
      apply e.injective
      have hez : e z = ∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin n)) := hz_eq
      rw [hez]
      ext i
      change (∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin n))).ofLp i = (A *ᵥ c) i
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, A,
        Matrix.of_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rwa [← hz_val]
  · intro hy
    let y₂ : Y₂ := ⟨e y, Submodule.mem_map_of_mem hy⟩
    refine ⟨fun k ↦ b.repr y₂ k, ?_⟩
    apply e.injective
    have hsum : (∑ k : Fin r, b.repr y₂ k • (b k : EuclideanSpace ℝ (Fin n))) = e y := by
      have h0 := congrArg Subtype.val (b.sum_repr' y₂)
      simp only [Submodule.coe_sum, SetLike.val_smul, ← OrthonormalBasis.repr_apply_apply] at h0
      exact h0
    rw [← hsum]
    ext i
    change (A *ᵥ fun k ↦ b.repr y₂ k) i =
      (∑ k : Fin r, b.repr y₂ k • (b k : EuclideanSpace ℝ (Fin n))).ofLp i
    rw [WithLp.ofLp_sum, Matrix.mulVec, dotProduct]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
    rfl

private lemma retraction_opNorm_le_sup_rowAbs {n : ℕ} (hn : 1 ≤ n)
    {Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))} (P : Matrix (Fin n) (Fin n) ℝ)
    (P_op : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] Y)
    (hPop : ∀ x, (P_op x : PiLp ∞ (fun _ : Fin n ↦ ℝ)) = WithLp.toLp ∞ (P *ᵥ x.ofLp)) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    ‖P_op‖ ≤ Finset.univ.sup' hne fun i : Fin n ↦ ∑ j : Fin n, |P i j| := by
  intro hne
  have hsup_nn : 0 ≤ Finset.univ.sup' hne (fun i : Fin n ↦ ∑ j : Fin n, |P i j|) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hsup_nn fun x ↦ ?_
  rw [show ‖P_op x‖ = ‖(P_op x : PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ from rfl, hPop x,
    piLp_top_norm_le_iff (mul_nonneg hsup_nn (norm_nonneg x))]
  intro i
  calc |(P *ᵥ x.ofLp) i| = |∑ j : Fin n, P i j * x.ofLp j| := rfl
    _ ≤ ∑ j : Fin n, |P i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |P i j| * |x.ofLp j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, |P i j| * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
    _ = (∑ j : Fin n, |P i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (Finset.univ.sup' hne fun k : Fin n ↦ ∑ j : Fin n, |P k j|) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k : Fin n ↦ ∑ j : Fin n, |P k j|) (Finset.mem_univ i))
          (norm_nonneg x)

private lemma retraction_matrix_of_injective {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : Function.Injective A.mulVec)
    (P : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] subspaceOfMatrix A)
    (hP : ∀ y : subspaceOfMatrix A, P y = y) :
    ∃ B : Matrix (Fin n) (Fin r) ℝ,
      Bᵀ * A = 1 ∧ (∀ i : Fin n, ∑ j : Fin n, |(A * Bᵀ) i j| ≤ ‖P‖) := by
  let T_lin : (Fin r → ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin
  have hT_inj : Function.Injective T_lin :=
    (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)).symm.injective.comp hA
  let eY : (Fin r → ℝ) ≃ₗ[ℝ] subspaceOfMatrix A := LinearEquiv.ofInjective T_lin hT_inj
  let eVec : Fin n → PiLp ∞ (fun _ : Fin n ↦ ℝ) := fun j ↦ WithLp.toLp ∞ (Pi.single j 1)
  let B : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j k ↦ (eY.symm (P (eVec j))) k
  have heY_B (j : Fin n) : (eY (B.row j) : PiLp ∞ (fun _ : Fin n ↦ ℝ)) = P (eVec j) := by
    have hBrow : B.row j = eY.symm (P (eVec j)) := rfl
    rw [hBrow, eY.apply_symm_apply]
  have hP_entry (i j : Fin n) :
      ((P (eVec j) : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)).ofLp i = (A * Bᵀ) i j := by
    have hrow := congrArg (fun z : PiLp ∞ (fun _ : Fin n ↦ ℝ) ↦ z.ofLp i) (heY_B j)
    change (A *ᵥ B.row j) i = _ at hrow
    rw [← hrow]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row]
  refine ⟨B, ?_, fun i ↦ ?_⟩
  · ext k a
    have hc : ∀ c : Fin r → ℝ, ∑ j : Fin n, (A *ᵥ c) j • B.row j = c := by
      intro c
      have hec : (eY c : PiLp ∞ (fun _ : Fin n ↦ ℝ)) = ∑ j : Fin n, (A *ᵥ c) j • eVec j := by
        ext i
        change (A *ᵥ c) i = (∑ j : Fin n, (A *ᵥ c) j • eVec j).ofLp i
        rw [WithLp.ofLp_sum]
        simp [eVec, Finset.sum_apply, Pi.single_apply]
      calc ∑ j : Fin n, (A *ᵥ c) j • B.row j
          = ∑ j : Fin n, (A *ᵥ c) j • eY.symm (P (eVec j)) := rfl
        _ = eY.symm (P (∑ j : Fin n, (A *ᵥ c) j • eVec j)) := by
            simp only [map_sum, map_smul]
        _ = eY.symm (P (eY c)) := by rw [← hec]
        _ = c := by rw [hP (eY c), eY.symm_apply_apply]
    by_cases hka : k = a <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.row, hka, mul_comm] using
        congrFun (hc (Pi.single a 1)) k
  · let s : Fin n → ℝ := fun j ↦ if 0 ≤ (A * Bᵀ) i j then 1 else -1
    let v : PiLp ∞ (fun _ : Fin n ↦ ℝ) := WithLp.toLp ∞ s
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [piLp_top_norm_le_iff zero_le_one]
      intro j
      dsimp [v, s]
      split_ifs <;> norm_num
    have hv_sum : v = ∑ j : Fin n, s j • eVec j := by
      ext j
      change s j = (∑ k : Fin n, s k • eVec k).ofLp j
      rw [WithLp.ofLp_sum]
      simp [eVec, Finset.sum_apply, Pi.single_apply]
    have hPv_entry :
        ((P v : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)).ofLp i =
          ∑ j : Fin n, |(A * Bᵀ) i j| := by
      have h1 : ((P v : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)) =
          ∑ j : Fin n, s j • ((P (eVec j) : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)) := by
        rw [hv_sum, map_sum]
        simp only [map_smul, Submodule.coe_sum, SetLike.val_smul]
      have h2 : ((P v : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)).ofLp i =
          ∑ j : Fin n, s j * (A * Bᵀ) i j := by
        rw [congrArg (fun z : PiLp ∞ (fun _ : Fin n ↦ ℝ) ↦ z.ofLp i) h1, WithLp.ofLp_sum,
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hP_entry]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have hle_Pv :
        |((P v : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)).ofLp i| ≤ ‖P‖ := by
      calc |((P v : subspaceOfMatrix A) : PiLp ∞ (fun _ : Fin n ↦ ℝ)).ofLp i|
          = ‖(P v : PiLp ∞ (fun _ : Fin n ↦ ℝ)) i‖ := rfl
        _ ≤ ‖(P v : PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ := PiLp.norm_apply_le _ i
        _ = ‖P v‖ := rfl
        _ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
        _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg P)
        _ = ‖P‖ := mul_one _
    exact (le_abs_self _).trans (hPv_entry ▸ hle_Pv)

private lemma continuous_gramAbsSum (n r : ℕ) :
    Continuous fun p : Matrix (Fin n) (Fin r) ℝ × (Fin n → ℝ) ↦ Matrix.gramAbsSum p.1 p.2 := by
  simp_rw [Matrix.gramAbsSum_def]
  fun_prop

private lemma continuous_weightedSeidelMatrix_sum_eigenvalues₀ {n r : ℕ} (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) :
    Continuous fun w : Fin n → ℝ ↦
      ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) := by
  refine continuous_finsetSum Finset.univ fun k _ ↦ Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set M : ℝ := ‖w‖ + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := min 1 (ε / (2 * ((n : ℝ) + 1) * M))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun w' hw' ↦ ?_⟩
  rw [dist_eq_norm] at hw'
  rw [Real.dist_eq]
  have hdiff : ∀ i j : Fin n,
      ‖G.weightedSeidelMatrix w' i j - G.weightedSeidelMatrix w i j‖ ≤ (2 * M) * δ := by
    intro i j
    classical
    have hwi : |w i| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
    have hw'j : |w' j| ≤ M := by
      have hj1 : |w' j - w j| ≤ 1 :=
        (norm_le_pi_norm (w' - w) j).trans (hw'.le.trans (min_le_left _ _))
      have hj2 : |w j| ≤ ‖w‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
      have hj3 : |w' j| ≤ |w' j - w j| + |w j| := by
        simpa using abs_add_le (w' j - w j) (w j)
      linarith
    have hdi : |w' i - w i| < δ := (norm_le_pi_norm (w' - w) i).trans_lt hw'
    have hdj : |w' j - w j| < δ := (norm_le_pi_norm (w' - w) j).trans_lt hw'
    rw [G.weightedSeidelMatrix_apply, G.weightedSeidelMatrix_apply, ← sub_mul, Real.norm_eq_abs,
      abs_mul]
    have hsgn : |if i = j then (1 : ℝ) else if G.Adj i j then -1 else 1| ≤ 1 := by
      split_ifs <;> norm_num
    have hprod : |w' i * w' j - w i * w j| ≤ 2 * M * δ := by
      have heq : w' i * w' j - w i * w j = (w' i - w i) * w' j + w i * (w' j - w j) := by ring
      rw [heq]
      calc |(w' i - w i) * w' j + w i * (w' j - w j)|
          ≤ |(w' i - w i) * w' j| + |w i * (w' j - w j)| := abs_add_le _ _
        _ = |w' i - w i| * |w' j| + |w i| * |w' j - w j| := by rw [abs_mul, abs_mul]
        _ ≤ δ * M + M * δ := by
            gcongr
            exact hwi.trans (by linarith)
        _ = 2 * M * δ := by ring
    exact (mul_le_mul hprod hsgn (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hweyl := (G.isHermitian_weightedSeidelMatrix w').abs_eigenvalues₀_sub_le_of_entry_le
    (G.isHermitian_weightedSeidelMatrix w) hdiff
    (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) k)
  have hδ_le : δ ≤ ε / (2 * ((n : ℝ) + 1) * M) := min_le_right _ _
  calc |(G.isHermitian_weightedSeidelMatrix w').eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) k) -
        (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) k)|
      ≤ (Fintype.card (Fin n) : ℝ) * (2 * M * δ) := hweyl
    _ = (n : ℝ) * (2 * M * δ) := by simp
    _ < ((n : ℝ) + 1) * (2 * M * (ε / (2 * ((n : ℝ) + 1) * M))) := by
        nlinarith [mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 * M)]
    _ = ε := by field_simp

private lemma exists_max_gramAbsSum_aux {r n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) :
    ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ, IsFeasibleWeight w ∧
      ∀ U' ∈ stiefelMatrixSet (Fin n) (Fin r), ∀ w' : Fin n → ℝ, IsFeasibleWeight w' →
        gramAbsSum U' w' ≤ gramAbsSum U w := by
  let S : Set (Matrix (Fin n) (Fin r) ℝ × (Fin n → ℝ)) :=
    stiefelMatrixSet (Fin n) (Fin r) ×ˢ {w : Fin n → ℝ | IsFeasibleWeight w}
  have hS_comp : IsCompact S :=
    (isCompact_stiefelMatrixSet (Fin n) (Fin r)).prod (isCompact_isFeasibleWeight (Fin n))
  obtain ⟨U₀, hU₀_mem⟩ :=
    (stiefelMatrixSet_nonempty_iff (Fin n) (Fin r)).mpr (by simpa using hrn)
  have hS_ne : S.Nonempty :=
    ⟨(U₀, Pi.single (⟨0, hn⟩ : Fin n) 1), ⟨hU₀_mem, isFeasibleWeight_single (⟨0, hn⟩ : Fin n)⟩⟩
  obtain ⟨⟨U, w⟩, ⟨hU, hw⟩, hmax⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_gramAbsSum n r).continuousOn
  exact ⟨U, hU, w, hw, fun U' hU' w' hw' ↦ @hmax (U', w') ⟨hU', hw'⟩⟩

private lemma exists_max_weightedSeidel_aux {r n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (w : Fin n → ℝ), IsFeasibleWeight w ∧
      ∀ (G' : SimpleGraph (Fin n)) (w' : Fin n → ℝ), IsFeasibleWeight w' →
        (∑ i : Fin r, (G'.isHermitian_weightedSeidelMatrix w').eigenvalues₀
            (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)) ≤
          ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
            (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) := by
  classical
  let W : Set (Fin n → ℝ) := {w : Fin n → ℝ | IsFeasibleWeight w}
  have hW_comp : IsCompact W := isCompact_isFeasibleWeight (Fin n)
  have hW_ne : W.Nonempty := ⟨Pi.single (⟨0, hn⟩ : Fin n) 1, isFeasibleWeight_single _⟩
  have hperG : ∀ G : SimpleGraph (Fin n), ∃ wG ∈ W, ∀ w' ∈ W,
      (∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w').eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)) ≤
        ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix wG).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) := by
    intro G
    obtain ⟨wG, hwG, hmax⟩ := hW_comp.exists_isMaxOn hW_ne
      (continuous_weightedSeidelMatrix_sum_eigenvalues₀ hrn G).continuousOn
    exact ⟨wG, hwG, fun w' hw' ↦ @hmax w' hw'⟩
  choose wG hwG hwG_max using hperG
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun G₁ G₂ h ↦ by
      rw [SimpleGraph.ext_iff]; ext i j; exact iff_of_eq (congrFun (congrFun h i) j)
  let _ : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  let val : SimpleGraph (Fin n) → ℝ := fun G ↦
    ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix (wG G)).eigenvalues₀
      (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)
  obtain ⟨G₀, -, hG₀_max⟩ :=
    Finset.univ.exists_max_image val ⟨(⊥ : SimpleGraph (Fin n)), Finset.mem_univ _⟩
  exact ⟨G₀, wG G₀, hwG G₀,
    fun G' w' hw' ↦ (hwG_max G' w' hw').trans (hG₀_max G' (Finset.mem_univ _))⟩

private lemma max_gramAbsSum_eq_max_weightedSeidel {r n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) :
    sSup {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
        IsFeasibleWeight w ∧ c = gramAbsSum U w} =
      sSup {c : ℝ | ∃ (G : SimpleGraph (Fin n)) (w : Fin n → ℝ), IsFeasibleWeight w ∧
        c = ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)} := by
  obtain ⟨U₀, hU₀, w₀, hw₀, hU₀_max⟩ := exists_max_gramAbsSum_aux hn hrn
  obtain ⟨G₀, w₁, hw₁, hG₀_max⟩ := exists_max_weightedSeidel_aux hn hrn
  have hsup1 :
      sSup {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
        IsFeasibleWeight w ∧ c = gramAbsSum U w} = gramAbsSum U₀ w₀ := by
    refine le_antisymm (csSup_le ⟨_, U₀, hU₀, w₀, hw₀, rfl⟩ ?_)
      (le_csSup ⟨gramAbsSum U₀ w₀, ?_⟩ ⟨U₀, hU₀, w₀, hw₀, rfl⟩)
    · rintro _ ⟨U, hU, w, hw, rfl⟩; exact hU₀_max U hU w hw
    · rintro _ ⟨U, hU, w, hw, rfl⟩; exact hU₀_max U hU w hw
  have hsup2 :
      sSup {c : ℝ | ∃ (G : SimpleGraph (Fin n)) (w : Fin n → ℝ), IsFeasibleWeight w ∧
        c = ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)} =
        ∑ i : Fin r, (G₀.isHermitian_weightedSeidelMatrix w₁).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) := by
    set V₀ := ∑ i : Fin r, (G₀.isHermitian_weightedSeidelMatrix w₁).eigenvalues₀
      (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)
    refine le_antisymm (csSup_le ⟨V₀, G₀, w₁, hw₁, rfl⟩ ?_)
      (le_csSup ⟨V₀, ?_⟩ ⟨G₀, w₁, hw₁, rfl⟩)
    · rintro _ ⟨G, w, hw, rfl⟩; exact hG₀_max G w hw
    · rintro _ ⟨G, w, hw, rfl⟩; exact hG₀_max G w hw
  rw [hsup1, hsup2]
  refine le_antisymm ?_ ?_
  · have htr := gramAbsSum_eq_trace_of_adj_iff (adjSignGraph U₀) U₀ w₀ (adjSignGraph_spec U₀)
    have hky := (adjSignGraph U₀).isHermitian_weightedSeidelMatrix w₀
      |>.trace_transpose_mul_le_sum_eigenvalues₀ (by simpa only [Fintype.card_fin] using hrn) hU₀
    exact (htr ▸ hky).trans (hG₀_max (adjSignGraph U₀) w₀ hw₀)
  · obtain ⟨U₁, hU₁, htr⟩ := (G₀.isHermitian_weightedSeidelMatrix w₁)
      |>.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀
        (by simpa only [Fintype.card_fin] using hrn)
    have hle := trace_transpose_weightedSeidelMatrix_mul_le_gramAbsSum G₀ U₁ hw₁.nonneg
    exact (htr ▸ hle).trans (hU₀_max U₁ hU₁ w₁ hw₁)

private lemma weightedSeidelMatrix_sum_eigenvalues₀_le_maxRelProjConst_of_pos
    {r n : ℕ} (hrn : r ≤ n) (G : SimpleGraph (Fin n)) {w : Fin n → ℝ}
    (hw : IsFeasibleWeight w) (hw_pos : ∀ i : Fin n, 0 < w i) :
    ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) ≤
      NormedSpace.maxRelProjConst r n := by
  classical
  let M := G.weightedSeidelMatrix w
  have hM : M.IsHermitian := G.isHermitian_weightedSeidelMatrix w
  obtain ⟨U, hU, htr⟩ :=
    hM.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀
      (by simpa only [Fintype.card_fin] using hrn)
  set H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * M * U
  have hMU : M * U = U * H :=
    hM.mul_eq_mul_transpose_mul_of_trace_eq (by simpa only [Fintype.card_fin] using hrn) hU htr
  let winv : Fin n → ℝ := fun i ↦ (w i)⁻¹
  let A : Matrix (Fin n) (Fin r) ℝ := Matrix.diagonal winv * U
  have hDA : Matrix.diagonal w * A = U := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ w i * winv i) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [winv, (hw_pos i).ne']
      · simp [hij]
    rw [hdiag, Matrix.one_mul]
  have hA_inj : Function.Injective A.mulVec := by
    intro c₁ c₂ hc
    have hUc : U *ᵥ c₁ = U *ᵥ c₂ := by
      rw [← hDA, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec]
    exact stiefel_mulVec_injective hU hUc
  let Y := subspaceOfMatrix A
  have hdimY : Module.finrank ℝ Y = r := finrank_subspaceOfMatrix hA_inj
  have hH_le : ∀ P : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] Y,
      (∀ y : Y, P y = y) → H.trace ≤ ‖P‖ := by
    intro P hP
    obtain ⟨B, hBA, hrow_abs⟩ := retraction_matrix_of_injective hA_inj P hP
    have hinv_D : Matrix.diagonal winv * Matrix.diagonal w = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [winv, (hw_pos i).ne']
      · simp [hij]
    have hH_eq : H = Bᵀ * ((1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ)
      * Matrix.diagonal (fun i ↦ w i ^ 2) * A) := by
      have h1 : Matrix.diagonal winv * (M * U) =
          (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) * Matrix.diagonal (fun i ↦
            w i ^ 2) * A := by
        dsimp only [M]
        rw [G.weightedSeidelMatrix_def, ← hDA]
        calc Matrix.diagonal winv * (Matrix.diagonal w *
              (1 + PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ) *
              Matrix.diagonal w * (Matrix.diagonal w * A))
            = (Matrix.diagonal
              winv
              * Matrix.diagonal w) * (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) *
                (Matrix.diagonal w * Matrix.diagonal w) * A := by simp only [Matrix.mul_assoc]
          _ = (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) * Matrix.diagonal
            (fun i ↦ w i ^ 2) * A := by
              rw [hinv_D, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              simp only [sq]
      rw [hMU, ← Matrix.mul_assoc] at h1
      calc H = (Bᵀ * A) * H := by rw [hBA, Matrix.one_mul]
        _ = Bᵀ * (A * H) := Matrix.mul_assoc _ _ _
        _ = Bᵀ * ((1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) * Matrix.diagonal
          (fun i ↦ w i ^ 2) * A) := by
            rw [h1]
    have hH_tr : H.trace =
        ∑ j : Fin n, w j ^ 2 * ∑ i : Fin n, (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix
          G) ℝ) i j * (A * Bᵀ) j i := by
      rw [hH_eq,
        Matrix.trace_mul_comm
        Bᵀ, Matrix.mul_assoc ((1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) * _)]
      calc (((1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) * Matrix.diagonal fun i ↦
        w i ^ 2) * (A * Bᵀ)).trace
          = ∑ j : Fin n, ∑ i : Fin n,
              ((1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ)
                * Matrix.diagonal fun k ↦ w k ^ 2) j i * (A * Bᵀ) i j := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ =
          ∑ j
          : Fin n, w j ^ 2 * ∑ i : Fin n, (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G)
          ℝ) i j * (A * Bᵀ) j i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_diagonal]
            ring
    rw [hH_tr]
    calc ∑ j : Fin n, w j ^ 2 * ∑ i : Fin n, (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix
      G) ℝ) i j * (A * Bᵀ) j i
        ≤ ∑ j : Fin n, w j ^ 2 * ∑ i : Fin n, |(A * Bᵀ) j i| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
          have hsgn : |(1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) i j| = 1 := by
            by_cases hij : i = j <;> simp [hij]
            split_ifs <;> norm_num
          calc (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) i j * (A * Bᵀ) j i
              ≤ |(1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) i j * (A * Bᵀ) j i|
                := le_abs_self _
            _ = |(1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ) i j| * |(A * Bᵀ) j i|
              := abs_mul _ _
            _ = |(A * Bᵀ) j i| := by rw [hsgn, one_mul]
      _ ≤ ∑ j : Fin n, w j ^ 2 * ‖P‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hrow_abs j) (sq_nonneg _)
      _ = ‖P‖ := by rw [← Finset.sum_mul, hw.sum_sq, one_mul]
  have hH_rel : ENNReal.ofReal H.trace ≤ Y.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hH_le P hP)
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hH_real : H.trace ≤ Y.relativeProjectionConstant.toReal := by
    rcases le_or_gt H.trace 0 with hle0 | hgt0
    · exact hle0.trans ENNReal.toReal_nonneg
    · have h := ENNReal.toReal_mono hY_fin hH_rel
      rwa [ENNReal.toReal_ofReal hgt0.le] at h
  exact htr ▸ hH_real.trans (Y.relativeProjectionConstant_toReal_le_maxRelProjConst hdimY)

private lemma weightedSeidelMatrix_sum_eigenvalues₀_le_maxRelProjConst {r n : ℕ} (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} (hw : IsFeasibleWeight w) :
    ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) ≤
      NormedSpace.maxRelProjConst r n := by
  let u : ℕ → Fin n → ℝ := fun k i ↦ w i + 1 / ((k : ℝ) + 1)
  let nu : ℕ → ℝ := fun k ↦ √(u k ⬝ᵥ u k)
  let wk : ℕ → Fin n → ℝ := fun k i ↦ (nu k)⁻¹ * u k i
  have hnu_pos : ∀ k : ℕ, 0 < nu k := fun k ↦ by
    have hge1 : 1 ≤ u k ⬝ᵥ u k := by
      rw [← hw.dotProduct_self]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : 0 ≤ w i := hw.nonneg i
      have hinv : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      dsimp [u]
      nlinarith
    exact Real.sqrt_pos.mpr (zero_lt_one.trans_le hge1)
  have hwk_feas : ∀ k : ℕ, IsFeasibleWeight (wk k) := fun k ↦ by
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (hnu_pos k).le) ?_, ?_⟩
    · exact add_nonneg (hw.nonneg i) (by positivity)
    · simp only [wk, dotProduct]
      have hsq : ∑ i : Fin n, u k i * u k i = nu k * nu k := (Real.mul_self_sqrt
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)).symm
      have hmul : ∑ i : Fin n, (nu k)⁻¹ * u k i * ((nu k)⁻¹ * u k i) =
          (nu k)⁻¹ * (nu k)⁻¹ * ∑ i : Fin n, u k i * u k i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, hsq]
      have hne : nu k ≠ 0 := (hnu_pos k).ne'
      field_simp
  have hwk_pos : ∀ k : ℕ, ∀ i : Fin n, 0 < wk k i := fun k i ↦ by
    refine mul_pos (inv_pos.mpr (hnu_pos k)) ?_
    have hwi : 0 ≤ w i := hw.nonneg i
    have hinv : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hu_tend : Tendsto u atTop (𝓝 w) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa only [add_zero] using
      (tendsto_const_nhds (x := w i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnu_tend : Tendsto nu atTop (𝓝 1) := by
    have hdot_cont : Continuous fun v : Fin n → ℝ ↦ v ⬝ᵥ v := by
      simp only [dotProduct]
      fun_prop
    have hdot : Tendsto (fun k ↦ u k ⬝ᵥ u k) atTop (𝓝 (w ⬝ᵥ w)) :=
      hdot_cont.continuousAt.tendsto.comp hu_tend
    rw [hw.dotProduct_self] at hdot
    simpa only [nu, Real.sqrt_one] using hdot.sqrt
  have hwk_tend : Tendsto wk atTop (𝓝 w) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 := (hnu_tend.inv₀ one_ne_zero).mul (tendsto_pi_nhds.mp hu_tend i)
    simpa only [inv_one, one_mul] using h1
  have hcont : ContinuousAt (fun v : Fin n → ℝ ↦ ∑ i : Fin r,
      (G.isHermitian_weightedSeidelMatrix v).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)) w :=
    (continuous_weightedSeidelMatrix_sum_eigenvalues₀ hrn G).continuousAt
  exact le_of_tendsto (hcont.tendsto.comp hwk_tend) (Eventually.of_forall fun k ↦
    weightedSeidelMatrix_sum_eigenvalues₀_le_maxRelProjConst_of_pos hrn G
      (hwk_feas k) (hwk_pos k))

private lemma exists_cholesky_like_stiefel_of_posDef {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin r) ℝ} (hS : ((D * A)ᵀ * (D * A)).PosDef) :
    ∃ (U : Matrix (Fin n) (Fin r) ℝ) (R Rinv : Matrix (Fin r) (Fin r) ℝ),
      U ∈ stiefelMatrixSet (Fin n) (Fin r) ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧
      D * A = U * R ∧ U = D * A * Rinv := by
  let S : Matrix (Fin r) (Fin r) ℝ := (D * A)ᵀ * (D * A)
  let hH := hS.isHermitian
  let Q : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
  have hstar : (↑(star hH.eigenvectorUnitary) : Matrix (Fin r) (Fin r) ℝ) = Qᵀ := by
    simp [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hQ_mul : Q * Qᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ_tmul : Qᵀ * Q = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : S = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  have heig_pos : ∀ i : Fin r, 0 < Real.sqrt (hH.eigenvalues i) :=
    fun i ↦ Real.sqrt_pos.mpr (hS.eigenvalues_pos i)
  let R : Matrix (Fin r) (Fin r) ℝ :=
    Q * Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * Qᵀ
  let Rinv : Matrix (Fin r) (Fin r) ℝ :=
    Q * Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹) * Qᵀ
  have hRRinv : R * Rinv = 1 := by
    calc R * Rinv
        = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹)) * Qᵀ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i) *
            (Real.sqrt (hH.eigenvalues i))⁻¹)) * Qᵀ := by
            rw [hQ_tmul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = Q * 1 * Qᵀ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (heig_pos i).ne']
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQ_mul]
  have hRinvR : Rinv * R = 1 := by
    calc Rinv * R
        = Q * (Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i))) * Qᵀ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ *
            Real.sqrt (hH.eigenvalues i))) * Qᵀ := by
            rw [hQ_tmul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = Q * 1 * Qᵀ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ (heig_pos i).ne']
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQ_mul]
  have hRsq : R * R = S := by
    calc R * R
        = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i))) * Qᵀ := by
            simp only [R, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i) *
            Real.sqrt (hH.eigenvalues i))) * Qᵀ := by
            rw [hQ_tmul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = S := by
            rw [hspec]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
                Real.mul_self_sqrt (hS.eigenvalues_pos i).le]
            · simp [hij]
  have hRinvT : Rinvᵀ = Rinv := by
    simp only [Rinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  let U : Matrix (Fin n) (Fin r) ℝ := D * A * Rinv
  have hU : U ∈ stiefelMatrixSet (Fin n) (Fin r) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    calc Uᵀ * U = Rinvᵀ * S * Rinv := by simp only [U, S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rinv * (R * R) * Rinv := by rw [hRinvT, hRsq]
      _ = (Rinv * R) * (R * Rinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinvR, hRRinv, Matrix.one_mul]
  have hDA_eq : D * A = U * R := by
    calc D * A = (D * A) * 1 := (Matrix.mul_one _).symm
      _ = (D * A) * (Rinv * R) := by rw [hRinvR]
      _ = U * R := (Matrix.mul_assoc _ _ _).symm
  exact ⟨U, R, Rinv, hU, hRRinv, hRinvR, hDA_eq, rfl⟩

private lemma exists_positive_dual_factorization_of_retraction {n r : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : A ∈ stiefelMatrixSet (Fin n) (Fin r))
    {ε α : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hα : α < (1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal) :
    ∃ (p : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin r) (Fin r) ℝ),
      (∀ i : Fin n, ε / n ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
      (∀ i j : Fin n, |Q i j| ≤ p i) ∧ Qᵀ * A = A * H ∧ α ≤ H.trace := by
  have hB₀A : Aᵀ * A = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hA)
  let Sε : Set ((Fin n → ℝ) × (Fin n × Fin n → ℝ)) :=
    {pQ | (∀ i : Fin n, ε / n ≤ pQ.1 i) ∧ ∑ i : Fin n, pQ.1 i = 1 ∧
      ∀ i j : Fin n, |pQ.2 (i, j)| ≤ pQ.1 i}
  have hSε_comp : IsCompact Sε := by
    have hsub : Sε ⊆ Metric.closedBall (0 : (Fin n → ℝ) × (Fin n × Fin n → ℝ)) 1 := by
      rintro ⟨p, Q⟩ ⟨hp_ge, hp_sum, hQ_le⟩
      have hp_nn : ∀ i : Fin n, 0 ≤ p i :=
        fun i ↦ (div_nonneg hε_pos.le (by positivity)).trans (hp_ge i)
      have hp_le1 : ∀ i : Fin n, p i ≤ 1 := fun i ↦
        hp_sum ▸ Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_,
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ij ↦ ?_⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn i)]
        exact hp_le1 i
      · exact (hQ_le ij.1 ij.2).trans (hp_le1 ij.1)
    have hclosed : IsClosed Sε := by
      rw [show Sε = (⋂ i : Fin n, (fun pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ pQ.1 i) ⁻¹'
            Set.Ici (ε / n)) ∩
          ((fun pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ ∑ i : Fin n, pQ.1 i) ⁻¹' {1}) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, {pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ) |
            |pQ.2 (i, j)| ≤ pQ.1 i}) by
        ext ⟨p, Q⟩; simp [Sε, Set.mem_iInter, and_assoc]]
      refine ((isClosed_iInter fun i ↦ isClosed_Ici.preimage (by fun_prop)).inter
        (isClosed_singleton.preimage (by fun_prop))).inter ?_
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le (by fun_prop) (by fun_prop)
    exact isCompact_closedBall _ 1 |>.of_isClosed_subset hclosed hsub
  have hSε_conv : Convex ℝ Sε := by
    rintro ⟨p₁, Q₁⟩ ⟨h1p, h1s, h1q⟩ ⟨p₂, Q₂⟩ ⟨h2p, h2s, h2q⟩ a b ha hb hab
    refine ⟨fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
    · calc ε / n = a * (ε / n) + b * (ε / n) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * p₁ i + b * p₂ i := add_le_add (mul_le_mul_of_nonneg_left (h1p i) ha)
            (mul_le_mul_of_nonneg_left (h2p i) hb)
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s, mul_one, hab]
    · calc |a * Q₁ (i, j) + b * Q₂ (i, j)|
          ≤ |a * Q₁ (i, j)| + |b * Q₂ (i, j)| := abs_add_le _ _
        _ = a * |Q₁ (i, j)| + b * |Q₂ (i, j)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * p₁ i + b * p₂ i := add_le_add (mul_le_mul_of_nonneg_left (h1q i j) ha)
            (mul_le_mul_of_nonneg_left (h2q i j) hb)
  let matOf : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun q ↦ Matrix.of (Function.curry q)
  have matOf_add (q₁ q₂ : Fin n × Fin n → ℝ) : matOf (q₁ + q₂) = matOf q₁ + matOf q₂ := by
    ext i j; rfl
  have matOf_smul (c : ℝ) (q : Fin n × Fin n → ℝ) : matOf (c • q) = c • matOf q := by
    ext i j; rfl
  let fMap : ((Fin n → ℝ) × (Fin n × Fin n → ℝ)) →ₗ[ℝ] (Fin n × Fin r → ℝ) × ℝ :=
    { toFun := fun pQ ↦ (Function.uncurry ((matOf pQ.2)ᵀ * A), (Aᵀ * (matOf pQ.2)ᵀ * A).trace)
      map_add' := fun x y ↦ by
        ext p
        · change Function.uncurry ((matOf (x.2 + y.2))ᵀ * A) p =
            Function.uncurry ((matOf x.2)ᵀ * A) p + Function.uncurry ((matOf y.2)ᵀ * A) p
          rw [matOf_add, Matrix.transpose_add, Matrix.add_mul]
          rfl
        · change (Aᵀ * (matOf (x.2 + y.2))ᵀ * A).trace =
            (Aᵀ * (matOf x.2)ᵀ * A).trace + (Aᵀ * (matOf y.2)ᵀ * A).trace
          rw [matOf_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c x ↦ by
        ext p
        · change Function.uncurry ((matOf (c • x.2))ᵀ * A) p =
            c * Function.uncurry ((matOf x.2)ᵀ * A) p
          rw [matOf_smul, Matrix.transpose_smul, Matrix.smul_mul]
          rfl
        · change (Aᵀ * (matOf (c • x.2))ᵀ * A).trace = c * (Aᵀ * (matOf x.2)ᵀ * A).trace
          rw [matOf_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul] }
  let K : Set ((Fin n × Fin r → ℝ) × ℝ) := fMap '' Sε
  have hK_conv : Convex ℝ K := hSε_conv.linear_image fMap
  have hK_comp : IsCompact K := by
    have htr_eq (pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
        (Aᵀ * (matOf pQ.2)ᵀ * A).trace =
          ∑ k : Fin r, ∑ j : Fin n, ∑ i : Fin n, A i k * pQ.2 (j, i) * A j k := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matOf, Matrix.of_apply, Function.curry_apply, Finset.sum_mul]
    have hf_cont : Continuous fMap := by
      refine Continuous.prodMk ?_ ?_
      · rw [continuous_pi_iff]
        intro ⟨i, k⟩
        change Continuous fun pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
          ∑ j : Fin n, pQ.2 (j, i) * A j k
        fun_prop
      · change Continuous fun pQ : (Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
          (Aᵀ * (matOf pQ.2)ᵀ * A).trace
        simp_rw [htr_eq]
        fun_prop
    exact hSε_comp.image hf_cont
  let R_lin : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Fin n × Fin r → ℝ) :=
    { toFun := fun H ↦ Function.uncurry (A * H)
      map_add' := fun H₁ H₂ ↦ by ext ⟨i, k⟩; simp [Function.uncurry, Matrix.mul_add]
      map_smul' := fun c H ↦ by ext ⟨i, k⟩; simp [Function.uncurry, Matrix.mul_smul] }
  let R_sub : Submodule ℝ (Fin n × Fin r → ℝ) := LinearMap.range R_lin
  let C : Set ((Fin n × Fin r → ℝ) × ℝ) := (R_sub : Set _) ×ˢ Set.Ici α
  have hC_conv : Convex ℝ C := R_sub.convex.prod (convex_Ici α)
  have hC_closed : IsClosed C := R_sub.isClosed_of_finiteDimensional.prod isClosed_Ici
  have hp0_mem : ((fun _ : Fin n ↦ (n : ℝ)⁻¹), (0 : Fin n × Fin n → ℝ)) ∈ Sε := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun _ ↦ ?_, ?_, fun _ _ ↦ by simp [inv_nonneg.mpr hn_pos.le]⟩
    · rw [div_le_iff₀ hn_pos, inv_mul_cancel₀ hn_pos.ne']
      exact hε_lt.le
    · simp [hn_pos.ne']
  have hmat0 : matOf 0 = 0 := by ext i j; rfl
  have hzero_K : (0 : (Fin n × Fin r → ℝ) × ℝ) ∈ K := by
    refine ⟨_, hp0_mem, ?_⟩
    change (Function.uncurry ((matOf 0)ᵀ * A), (Aᵀ * (matOf 0)ᵀ * A).trace) = 0
    rw [hmat0]
    simp
    rfl
  have hKC_inter : (K ∩ C).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
    obtain ⟨φ, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed h_empty
    have h0_lt_v : 0 < v := by
      have h0 := hu 0 hzero_K
      rw [map_zero] at h0
      linarith
    let ψ : (Fin n × Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ φ (z, 0)
        map_add' := fun z₁ z₂ ↦ by
          rw [← φ.map_add]
          congr 1
          ext <;> simp
        map_smul' := fun c z ↦ by
          rw [← φ.map_smul]
          congr 1
          ext <;> simp }
    let c : ℝ := φ (0, 1)
    have hφ_eq (z : Fin n × Fin r → ℝ) (t : ℝ) : φ (z, t) = ψ z + c * t := by
      have hde : (z, t) = (z, 0) + t • (0, 1) := by ext <;> simp
      calc φ (z, t) = φ ((z, 0) + t • (0, 1)) := by rw [hde]
        _ = φ (z, 0) + t * φ (0, 1) := by rw [map_add, map_smul, smul_eq_mul]
        _ = ψ z + c * t := by dsimp [ψ, c]; ring
    have hc_pos : 0 < c := by
      have hmemC : (0, max α 1) ∈ C :=
        ⟨R_sub.zero_mem, Set.mem_Ici.mpr (le_max_left _ _)⟩
      have h1 := hv _ hmemC
      rw [hφ_eq, map_zero, zero_add] at h1
      have ht_pos : 0 < max α 1 := zero_lt_one.trans_le (le_max_right _ _)
      exact pos_of_mul_pos_left (h0_lt_v.trans h1) ht_pos.le
    have hψ_vanish : ∀ H : Matrix (Fin r) (Fin r) ℝ, ψ (Function.uncurry (A * H)) = 0 := by
      intro H
      by_contra hne
      let t : ℝ := (v - c * α - 1) / ψ (Function.uncurry (A * H))
      have hmem : (Function.uncurry (A * (t • H)), α) ∈ C :=
        ⟨⟨t • H, rfl⟩, Set.mem_Ici.mpr le_rfl⟩
      have h1 := hv _ hmem
      have hsmul_u : Function.uncurry (A * (t • H)) = t • Function.uncurry (A * H) := by
        rw [Matrix.mul_smul]
        ext ⟨i, k⟩
        rfl
      rw [hφ_eq, hsmul_u, map_smul, smul_eq_mul] at h1
      have hval : t * ψ (Function.uncurry (A * H)) = v - c * α - 1 := by
        dsimp [t]; field_simp [hne]
      linarith
    let M : Matrix (Fin n) (Fin r) ℝ :=
      Matrix.of fun i k ↦ c⁻¹ * ψ (Pi.single (i, k) 1)
    have hψ_repr (Z : Matrix (Fin n) (Fin r) ℝ) :
        c⁻¹ * ψ (Function.uncurry Z) = (Mᵀ * Z).trace := by
      have hZ : Function.uncurry Z =
          ∑ p : Fin n × Fin r, Z p.1 p.2 • (Pi.single p (1 : ℝ)) := by
        ext ⟨i, k⟩
        simp [Function.uncurry, Finset.sum_apply, Pi.single_apply]
      rw [hZ, map_sum, Finset.mul_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, M,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hMA : Mᵀ * A = 0 := by
      ext k l
      have h1 := hψ_repr (A * Matrix.single l k (1 : ℝ))
      have h2 : ψ (Function.uncurry (A * Matrix.single l k (1 : ℝ))) = 0 := hψ_vanish _
      rw [h2, mul_zero] at h1
      have htr : (Mᵀ * (A * Matrix.single l k (1 : ℝ))).trace = (Mᵀ * A) k l := by
        rw [← Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and]
        simp
      exact (h1.trans htr).symm
    let D_L : Matrix (Fin n) (Fin r) ℝ := M + A
    have hDLA : D_Lᵀ * A = 1 := by
      rw [Matrix.transpose_add, Matrix.add_mul, hMA, zero_add, hB₀A]
    let P_mat : Matrix (Fin n) (Fin n) ℝ := A * D_Lᵀ
    have hP_proj : P_mat * A = A := by
      rw [show P_mat * A = A * (D_Lᵀ * A) from Matrix.mul_assoc _ _ _, hDLA, Matrix.mul_one]
    let P_op : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] subspaceOfMatrix A :=
      { toFun := fun x ↦ ⟨WithLp.toLp ∞ (P_mat *ᵥ x.ofLp), by
          rw [mem_subspaceOfMatrix_iff]
          exact ⟨D_Lᵀ *ᵥ x.ofLp, by rw [Matrix.mulVec_mulVec]⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_add])
        map_smul' := fun r₁ x ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_smul])
        cont := continuous_induced_rng.mpr <|
          (PiLp.continuous_toLp ∞ (fun _ : Fin n ↦ ℝ)).comp <|
            continuous_pi fun i ↦ by
              change Continuous fun x : PiLp ∞ (fun _ : Fin n ↦ ℝ) ↦
                ∑ j : Fin n, P_mat i j * x.ofLp j
              exact continuous_finsetSum Finset.univ fun j _ ↦
                continuous_const.mul (PiLp.continuous_apply ∞ (fun _ : Fin n ↦ ℝ) j) }
    have hP_ret : ∀ y : subspaceOfMatrix A, P_op y = y := by
      intro ⟨y, hy⟩
      apply Subtype.ext
      rw [mem_subspaceOfMatrix_iff] at hy
      obtain ⟨c₀, rfl⟩ := hy
      change WithLp.toLp ∞ (P_mat *ᵥ (A *ᵥ c₀)) = WithLp.toLp ∞ (A *ᵥ c₀)
      rw [Matrix.mulVec_mulVec, hP_proj]
    let rowSum : Fin n → ℝ := fun i ↦ ∑ j : Fin n, |P_mat i j|
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.univ.exists_max_image rowSum ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hP_row : ‖P_op‖ ≤ rowSum i₀ := by
      have hsup := retraction_opNorm_le_sup_rowAbs hn P_mat P_op (fun _ ↦ rfl)
      exact hsup.trans (Finset.sup'_le _ _ fun i hi ↦ hi₀_max i hi)
    let p : Fin n → ℝ := fun i ↦ if i = i₀ then 1 - ε + ε / n else ε / n
    let Qfn : Fin n × Fin n → ℝ := fun ij ↦ if 0 ≤ P_mat ij.1 ij.2 then p ij.1 else -(p ij.1)
    let Q : Matrix (Fin n) (Fin n) ℝ := matOf Qfn
    have hpQ_mem : (p, Qfn) ∈ Sε := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hp_ge : ∀ i : Fin n, ε / n ≤ p i := fun i ↦ by
        dsimp [p]; split_ifs <;> linarith
      have hp_sum : ∑ i : Fin n, p i = 1 := by
        have hsplit : p = fun i ↦ (if i = i₀ then (1 - ε : ℝ) else 0) + ε / n := by
          ext i; dsimp [p]; split_ifs <;> ring
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hn_pos.ne']
        ring
      refine ⟨hp_ge, hp_sum, fun i j ↦ ?_⟩
      have hpi_nn : 0 ≤ p i := (div_nonneg hε_pos.le hn_pos.le).trans (hp_ge i)
      dsimp [Qfn]
      split_ifs <;> simp [abs_of_nonneg hpi_nn]
    have hupper : (D_Lᵀ * (Qᵀ * A)).trace < α := by
      have hK := hu _ ⟨(p, Qfn), hpQ_mem, rfl⟩
      dsimp [fMap] at hK
      have hK' : ψ (Function.uncurry (Qᵀ * A)) + c * (Aᵀ * Qᵀ * A).trace < u := by
        simpa only [Q, hφ_eq] using hK
      have htrace_eq : (D_Lᵀ * (Qᵀ * A)).trace =
          (Mᵀ * (Qᵀ * A)).trace + (Aᵀ * Qᵀ * A).trace := by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc Aᵀ]
      have h_lhs : c⁻¹ * (ψ (Function.uncurry (Qᵀ * A)) + c * (Aᵀ * Qᵀ * A).trace) =
          (D_Lᵀ * (Qᵀ * A)).trace := by
        rw [mul_add, hψ_repr (Qᵀ * A), ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul,
          htrace_eq]
      have hC_alpha : (0, α) ∈ C := ⟨R_sub.zero_mem, Set.mem_Ici.mpr le_rfl⟩
      have hv_alpha := hv _ hC_alpha
      rw [hφ_eq, map_zero, zero_add] at hv_alpha
      have hcα : u < c * α := huv.trans hv_alpha
      have hdiv : c⁻¹ * (ψ (Function.uncurry (Qᵀ * A)) + c * (Aᵀ * Qᵀ * A).trace) < c⁻¹ * u :=
        mul_lt_mul_of_pos_left hK' (inv_pos.mpr hc_pos)
      have hu_div : c⁻¹ * u < α := by
        calc c⁻¹ * u < c⁻¹ * (c * α) := mul_lt_mul_of_pos_left hcα (inv_pos.mpr hc_pos)
          _ = α := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      linarith
    have hlower : α < (D_Lᵀ * (Qᵀ * A)).trace := by
      have htr_P : (D_Lᵀ * (Qᵀ * A)).trace = ∑ i : Fin n, ∑ j : Fin n, Q i j * P_mat i j := by
        calc (D_Lᵀ * (Qᵀ * A)).trace = (Qᵀ * A * D_Lᵀ).trace := Matrix.trace_mul_comm _ _
          _ = (Qᵀ * P_mat).trace := by simp only [P_mat, Matrix.mul_assoc]
          _ = ∑ j : Fin n, ∑ i : Fin n, Q i j * P_mat i j := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          _ = ∑ i : Fin n, ∑ j : Fin n, Q i j * P_mat i j := Finset.sum_comm
      have hterm_nn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, Q i j * P_mat i j := fun i ↦ by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        have hpi_nn : 0 ≤ p i := (div_nonneg hε_pos.le (by positivity)).trans (hpQ_mem.1 i)
        dsimp [Q, matOf, Qfn]
        split_ifs with h
        · exact mul_nonneg hpi_nn h
        · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpi_nn) (not_le.mp h).le
      have hge_row : ∑ j : Fin n, Q i₀ j * P_mat i₀ j ≤ (D_Lᵀ * (Qᵀ * A)).trace := by
        rw [htr_P]
        exact Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
      have hrow_eq : ∑ j : Fin n, Q i₀ j * P_mat i₀ j = p i₀ * rowSum i₀ := by
        dsimp [rowSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [Q, matOf, Qfn]
        split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (not_le.mp h)]; ring
      have hrel_le : (subspaceOfMatrix A).relativeProjectionConstant.toReal ≤ ‖P_op‖ := by
        have h1 := Submodule.relativeProjectionConstant_le_of_retraction P_op hP_ret
        rw [← ofReal_norm] at h1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (norm_nonneg P_op)] at h2
      have hpi₀_ge : 1 - ε ≤ p i₀ := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [p, ↓reduceIte]
        linarith [div_nonneg hε_pos.le hn_pos.le]
      have hmul_le : (1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal ≤
          p i₀ * rowSum i₀ :=
        mul_le_mul hpi₀_ge (hrel_le.trans hP_row) ENNReal.toReal_nonneg
          (div_nonneg hε_pos.le (by positivity) |>.trans (hpQ_mem.1 i₀))
      linarith
    linarith
  obtain ⟨_, ⟨⟨p, Qfn⟩, hpQ, rfl⟩, ⟨⟨H, hH_eq⟩, hH_alpha⟩⟩ := hKC_inter
  refine ⟨p, matOf Qfn, H, hpQ.1, hpQ.2.1, hpQ.2.2, ?_, ?_⟩
  · ext i k
    exact congrFun hH_eq (i, k) |>.symm
  · have hQA : (matOf Qfn)ᵀ * A = A * H := by
      ext i k; exact congrFun hH_eq (i, k) |>.symm
    have htr : (Aᵀ * (matOf Qfn)ᵀ * A).trace = H.trace := by
      rw [Matrix.mul_assoc Aᵀ, hQA, ← Matrix.mul_assoc, hB₀A, Matrix.one_mul]
    exact htr ▸ hH_alpha

private lemma gramAbsSum_lower_of_factorization {n r : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : A ∈ stiefelMatrixSet (Fin n) (Fin r))
    {ε : ℝ} (hε_pos : 0 < ε) {p : Fin n → ℝ} (hp_ge : ∀ i : Fin n, ε / n ≤ p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_le : ∀ i j : Fin n, |Q i j| ≤ p i) {H : Matrix (Fin r) (Fin r) ℝ}
    (hQA : Qᵀ * A = A * H) :
    ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
      IsFeasibleWeight w ∧ H.trace ≤ gramAbsSum U w := by
  have hp_pos : ∀ i : Fin n, 0 < p i := fun i ↦
    lt_of_lt_of_le (div_pos hε_pos (by exact_mod_cast hn)) (hp_ge i)
  let w : Fin n → ℝ := fun i ↦ Real.sqrt (p i)
  have hw_feas : IsFeasibleWeight w := by
    refine ⟨fun i ↦ Real.sqrt_nonneg _, ?_⟩
    simp only [dotProduct, w]
    rw [Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (hp_pos i).le]
    exact hp_sum
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal w
  have hDA_inj : Function.Injective (D * A).mulVec := by
    intro c₁ c₂ hc
    apply stiefel_mulVec_injective hA
    ext i
    have hi := congrFun hc i
    simp only [D, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hp_pos i)).ne' hi
  have hS : ((D * A)ᵀ * (D * A)).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (D * A) hDA_inj
  obtain ⟨U, R, Rinv, hU_stiefel, _hRRinv, hRinvR, hDA_eq, rfl⟩ :=
    exists_cholesky_like_stiefel_of_posDef hS
  let Cmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Q i j / p i
  have hC_bound : ∀ i j : Fin n, |Cmat i j| ≤ 1 := fun i j ↦ by
    dsimp [Cmat]
    rw [abs_div, abs_of_pos (hp_pos i), div_le_one (hp_pos i)]
    exact hQ_le i j
  have hQ_eq : Q = D * D * Cmat := by
    ext i j
    simp only [D, Cmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, w]
    rw [Real.mul_self_sqrt (hp_pos i).le, mul_div_cancel₀ _ (hp_pos i).ne']
  have hQT : Qᵀ = Cmatᵀ * D * D := by
    have hDT : Dᵀ = D := Matrix.diagonal_transpose w
    rw [hQ_eq, Matrix.transpose_mul, Matrix.transpose_mul, hDT, Matrix.mul_assoc]
  have htrace_eq : H.trace = ((D * A * Rinv)ᵀ * (D * Cmatᵀ * D) * (D * A * Rinv)).trace := by
    have h1 : (R * H * Rinv).trace = H.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
    have h2 : (D * A * Rinv)ᵀ * (D * Cmatᵀ * D) * (D * A * Rinv) = R * H * Rinv := by
      have hmid : (D * Cmatᵀ * D) * (D * A * Rinv) = (D * A * Rinv) * (R * H * Rinv) := by
        calc (D * Cmatᵀ * D) * (D * A * Rinv)
            = D * (Cmatᵀ * D * D * A) * Rinv := by simp only [Matrix.mul_assoc]
          _ = D * (Qᵀ * A) * Rinv := by rw [← hQT]
          _ = D * A * H * Rinv := by rw [hQA]; simp only [Matrix.mul_assoc]
          _ = ((D * A * Rinv) * R) * H * Rinv := by rw [← hDA_eq]
          _ = (D * A * Rinv) * (R * H * Rinv) := by simp only [Matrix.mul_assoc]
      have hgram : (D * A * Rinv)ᵀ * (D * A * Rinv) = 1 :=
        isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU_stiefel)
      calc (D * A * Rinv)ᵀ * (D * Cmatᵀ * D) * (D * A * Rinv)
          = (D * A * Rinv)ᵀ * ((D * Cmatᵀ * D) * (D * A * Rinv)) := Matrix.mul_assoc _ _ _
        _ = (D * A * Rinv)ᵀ * ((D * A * Rinv) * (R * H * Rinv)) := by rw [hmid]
        _ = ((D * A * Rinv)ᵀ * (D * A * Rinv)) * (R * H * Rinv) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = R * H * Rinv := by rw [hgram, Matrix.one_mul]
    rw [← h1, ← h2]
  let U' : Matrix (Fin n) (Fin r) ℝ := D * A * Rinv
  refine ⟨U', hU_stiefel, w, hw_feas, ?_⟩
  rw [htrace_eq]
  have hDC_entry (i j : Fin n) : (D * Cmatᵀ * D) i j = w i * Cmat j i * w j := by
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have htr_re : (U'ᵀ * (D * Cmatᵀ * D) * U').trace =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * Cmat i j * ∑ x : Fin r, U' i x * U' j x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hDC_entry, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  change (U'ᵀ * (D * Cmatᵀ * D) * U').trace ≤ gramAbsSum U' w
  rw [htr_re, gramAbsSum_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hwnn : 0 ≤ w i * w j := mul_nonneg (hw_feas.nonneg i) (hw_feas.nonneg j)
  calc w i * w j * Cmat i j * ∑ x : Fin r, U' i x * U' j x
      = (w i * w j) * (Cmat i j * ∑ x : Fin r, U' i x * U' j x) := mul_assoc _ _ _
    _ ≤ (w i * w j) * |Cmat i j * ∑ x : Fin r, U' i x * U' j x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hwnn
    _ = (w i * w j) * (|Cmat i j| * |∑ x : Fin r, U' i x * U' j x|) := by rw [abs_mul]
    _ ≤ (w i * w j) * (1 * |∑ x : Fin r, U' i x * U' j x|) := by
        gcongr
        exact hC_bound i j
    _ = w i * w j * |∑ x : Fin r, U' i x * U' j x| := by rw [one_mul]

private lemma relativeProjectionConstant_toReal_le_max_gramAbsSum {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) {Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hY : Module.finrank ℝ Y = r) :
    Y.relativeProjectionConstant.toReal ≤
      sSup {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
        IsFeasibleWeight w ∧ c = gramAbsSum U w} := by
  have hn : 1 ≤ n := hr.trans hrn
  obtain ⟨A, hA_stiefel, rfl⟩ := exists_stiefel_subspaceOfMatrix_eq Y hY
  set M_star : ℝ := sSup {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
    IsFeasibleWeight w ∧ c = gramAbsSum U w}
  obtain ⟨U_max, hU_max, w_max, hw_max, hU_max_ge⟩ := exists_max_gramAbsSum_aux hn hrn
  have hbdd : BddAbove {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
      IsFeasibleWeight w ∧ c = gramAbsSum U w} := by
    refine ⟨gramAbsSum U_max w_max, ?_⟩
    rintro _ ⟨U, hU, w, hw, rfl⟩
    exact hU_max_ge U hU w hw
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ α : ℝ,
      α < (1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal → α ≤ M_star := by
    intro ε hε_pos hε_lt α hα
    obtain ⟨p, Q, H, hp_ge, hp_sum, hQ_le, hQA, hH_tr⟩ :=
      exists_positive_dual_factorization_of_retraction hn hA_stiefel hε_pos hε_lt hα
    obtain ⟨U, hU, w, hw, hH_gram⟩ :=
      gramAbsSum_lower_of_factorization hn hA_stiefel hε_pos hp_ge hp_sum hQ_le hQA
    exact hH_tr.trans (hH_gram.trans (le_csSup hbdd ⟨U, hU, w, hw, rfl⟩))
  by_contra hlt
  push Not at hlt
  have hY_pos : 0 < (subspaceOfMatrix A).relativeProjectionConstant.toReal := by
    have : Nontrivial (subspaceOfMatrix A) := Module.nontrivial_of_finrank_pos (hY.symm ▸ hr)
    have h1 := (subspaceOfMatrix A).one_le_relativeProjectionConstant
    have hfin : (subspaceOfMatrix A).relativeProjectionConstant ≠ ⊤ :=
      ((subspaceOfMatrix A).relativeProjectionConstant_le_sqrt_finrank.trans_lt
        ENNReal.ofReal_lt_top).ne
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_one] at h2
    linarith
  set ε : ℝ := min (1 / 2) (((subspaceOfMatrix A).relativeProjectionConstant.toReal - M_star) /
    (2 * (subspaceOfMatrix A).relativeProjectionConstant.toReal))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ ((subspaceOfMatrix A).relativeProjectionConstant.toReal - M_star) /
      (2 * (subspaceOfMatrix A).relativeProjectionConstant.toReal) := min_le_right _ _
  have hmul : ε * (subspaceOfMatrix A).relativeProjectionConstant.toReal ≤
      ((subspaceOfMatrix A).relativeProjectionConstant.toReal - M_star) / 2 := by
    calc ε * (subspaceOfMatrix A).relativeProjectionConstant.toReal
        ≤ (((subspaceOfMatrix A).relativeProjectionConstant.toReal - M_star) /
            (2 * (subspaceOfMatrix A).relativeProjectionConstant.toReal)) *
            (subspaceOfMatrix A).relativeProjectionConstant.toReal :=
            mul_le_mul_of_nonneg_right hε_le hY_pos.le
      _ = ((subspaceOfMatrix A).relativeProjectionConstant.toReal - M_star) / 2 := by
            field_simp [hY_pos.ne']
  have hlt_lhs : M_star < (1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal := by
    linarith
  set α : ℝ := ((1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal + M_star) / 2
  have hα_lt : α < (1 - ε) * (subspaceOfMatrix A).relativeProjectionConstant.toReal := by
    dsimp [α]; linarith
  have hα_le : α ≤ M_star := hstep ε hε0 hε1 α hα_lt
  dsimp [α] at hα_le
  linarith

/-- **Chalmers–Lewicki / Foucart–Skrzypek trace characterization (Seidel form).**
For integers `1 ≤ r ≤ n`, `NormedSpace.maxRelProjConst r n` equals the supremum (attained as a
maximum) of the sum of the top `r` eigenvalues of weighted Seidel matrices
`G.weightedSeidelMatrix w` over all simple graphs `G` on `Fin n` and feasible weights `w`. -/
theorem NormedSpace.maxRelProjConst_eq_sSup_weightedSeidelMatrix {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    maxRelProjConst r n =
      sSup {c : ℝ | ∃ (G : SimpleGraph (Fin n)) (w : Fin n → ℝ), IsFeasibleWeight w ∧
        c = ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i)} := by
  have hn : 1 ≤ n := hr.trans hrn
  rw [← max_gramAbsSum_eq_max_weightedSeidel hn hrn]
  refine le_antisymm ?_ ?_
  · rw [maxRelProjConst_def]
    obtain ⟨U₀, hU₀⟩ := (stiefelMatrixSet_nonempty_iff (Fin n) (Fin r)).mpr (by simpa using hrn)
    refine csSup_le ⟨(subspaceOfMatrix U₀).relativeProjectionConstant.toReal, subspaceOfMatrix U₀,
      finrank_subspaceOfMatrix (stiefel_mulVec_injective hU₀), rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact relativeProjectionConstant_toReal_le_max_gramAbsSum hr hrn hY
  · rw [max_gramAbsSum_eq_max_weightedSeidel hn hrn]
    obtain ⟨G₀, w₀, hw₀, _⟩ := exists_max_weightedSeidel_aux hn hrn
    refine csSup_le ⟨_, G₀, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨G, w, hw, rfl⟩
    exact weightedSeidelMatrix_sum_eigenvalues₀_le_maxRelProjConst hrn G hw

/-- **Chalmers–Lewicki / Foucart–Skrzypek trace characterization (Gram-sum form).**
For integers `1 ≤ r ≤ n`, `NormedSpace.maxRelProjConst r n` equals the supremum (attained as a
maximum) of `Matrix.gramAbsSum U w` over `U ∈ stiefelMatrixSet (Fin n) (Fin r)` and feasible
weights `w`. -/
theorem NormedSpace.maxRelProjConst_eq_sSup_gramAbsSum {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    maxRelProjConst r n =
      sSup {c : ℝ | ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
        IsFeasibleWeight w ∧ c = gramAbsSum U w} := by
  rw [maxRelProjConst_eq_sSup_weightedSeidelMatrix hr hrn,
    max_gramAbsSum_eq_max_weightedSeidel (hr.trans hrn) hrn]

/-- Upper bound `gramAbsSum U w ≤ maxRelProjConst r n` for every `U ∈ stiefelMatrixSet` and
feasible weight `w`. -/
theorem Matrix.gramAbsSum_le_maxRelProjConst {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    {w : Fin n → ℝ} (hw : IsFeasibleWeight w) :
    gramAbsSum U w ≤ NormedSpace.maxRelProjConst r n := by
  rw [NormedSpace.maxRelProjConst_eq_sSup_gramAbsSum hr hrn]
  obtain ⟨U₀, hU₀, w₀, hw₀, hmax⟩ := exists_max_gramAbsSum_aux (hr.trans hrn) hrn
  refine le_csSup ⟨gramAbsSum U₀ w₀, ?_⟩ ⟨U, hU, w, hw, rfl⟩
  rintro _ ⟨U', hU', w', hw', rfl⟩
  exact hmax U' hU' w' hw'

/-- Upper bound `∑ i < r, λ_i(G.weightedSeidelMatrix w) ≤ maxRelProjConst r n` for every simple
graph `G` and feasible weight `w`. -/
theorem SimpleGraph.sum_eigenvalues₀_weightedSeidelMatrix_le_maxRelProjConst {r n : ℕ}
    (hrn : r ≤ n) (G : SimpleGraph (Fin n)) {w : Fin n → ℝ} (hw : IsFeasibleWeight w) :
    ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) ≤
      NormedSpace.maxRelProjConst r n :=
  weightedSeidelMatrix_sum_eigenvalues₀_le_maxRelProjConst hrn G hw

/-- Attainment of `NormedSpace.maxRelProjConst r n` by a feasible Stiefel–weight pair `(U, w)`. -/
theorem Matrix.exists_stiefel_feasibleWeight_attaining_maxRelProjConst {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    ∃ U ∈ stiefelMatrixSet (Fin n) (Fin r), ∃ w : Fin n → ℝ,
      IsFeasibleWeight w ∧ gramAbsSum U w = NormedSpace.maxRelProjConst r n := by
  obtain ⟨U, hU, w, hw, hmax⟩ := exists_max_gramAbsSum_aux (hr.trans hrn) hrn
  refine ⟨U, hU, w, hw, le_antisymm (gramAbsSum_le_maxRelProjConst hr hrn hU hw) ?_⟩
  rw [NormedSpace.maxRelProjConst_eq_sSup_gramAbsSum hr hrn]
  refine csSup_le ⟨gramAbsSum U w, U, hU, w, hw, rfl⟩ ?_
  rintro _ ⟨U', hU', w', hw', rfl⟩
  exact hmax U' hU' w' hw'

/-- Attainment of `NormedSpace.maxRelProjConst r n` by a weighted Seidel matrix
`G.weightedSeidelMatrix w`. -/
theorem SimpleGraph.exists_graph_feasibleWeight_attaining_maxRelProjConst {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (w : Fin n → ℝ), IsFeasibleWeight w ∧
      ∑ i : Fin r, (G.isHermitian_weightedSeidelMatrix w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hrn) i) =
        NormedSpace.maxRelProjConst r n := by
  obtain ⟨G, w, hw, hmax⟩ := exists_max_weightedSeidel_aux (hr.trans hrn) hrn
  refine ⟨G, w, hw,
    le_antisymm (G.sum_eigenvalues₀_weightedSeidelMatrix_le_maxRelProjConst hrn hw) ?_⟩
  rw [NormedSpace.maxRelProjConst_eq_sSup_weightedSeidelMatrix hr hrn]
  refine csSup_le ⟨_, G, w, hw, rfl⟩ ?_
  rintro _ ⟨G', w', hw', rfl⟩
  exact hmax G' w' hw'

/-- **Subspace attainment of `maxRelProjConst r n`.** For `1 ≤ r ≤ n`, there exists an
`r`-dimensional subspace `Y ≤ PiLp ∞ (fun _ : Fin n ↦ ℝ)` attaining
`Y.relativeProjectionConstant.toReal = NormedSpace.maxRelProjConst r n`. -/
theorem NormedSpace.exists_submodule_piLp_top_attaining_maxRelProjConst {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    ∃ Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      Module.finrank ℝ Y = r ∧ Y.relativeProjectionConstant.toReal = maxRelProjConst r n := by
  let K : Set (Matrix (Fin n) (Fin r) ℝ) := stiefelMatrixSet (Fin n) (Fin r)
  have hK_comp : IsCompact K := isCompact_stiefelMatrixSet (Fin n) (Fin r)
  have hK_ne : K.Nonempty :=
    (stiefelMatrixSet_nonempty_iff (Fin n) (Fin r)).mpr (by simpa using hrn)
  let f : Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun X ↦ (subspaceOfMatrix X).relativeProjectionConstant.toReal
  have hseq : ∀ k : ℕ, ∃ X ∈ K, maxRelProjConst r n - 1 / ((k : ℝ) + 1) < f X := by
    intro k
    have hlt : maxRelProjConst r n - 1 / ((k : ℝ) + 1) < maxRelProjConst r n := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨U₀, hU₀⟩ := hK_ne
    have hne : ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
        Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = r}).Nonempty :=
      ⟨_, subspaceOfMatrix U₀, finrank_subspaceOfMatrix (stiefel_mulVec_injective hU₀), rfl⟩
    obtain ⟨c, ⟨Y, hY, rfl⟩, hc⟩ :=
      exists_lt_of_lt_csSup hne (by rw [← maxRelProjConst_def]; exact hlt)
    obtain ⟨X, hXK, rfl⟩ := exists_stiefel_subspaceOfMatrix_eq Y hY
    exact ⟨X, hXK, by simpa only [f] using hc⟩
  choose X hXK hXlt using hseq
  let toFun : Matrix (Fin n) (Fin r) ℝ → (Fin n × Fin r → ℝ) := Function.uncurry
  let ofFun : (Fin n × Fin r → ℝ) → Matrix (Fin n) (Fin r) ℝ :=
    fun q ↦ Matrix.of (Function.curry q)
  have hto_cont : Continuous toFun :=
    continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  have hof_cont : Continuous ofFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  have hK'_comp : IsCompact (toFun '' K) := hK_comp.image hto_cont
  obtain ⟨A', hA'K, φ, hφ, hA'_lim⟩ :=
    hK'_comp.tendsto_subseq fun k ↦ Set.mem_image_of_mem toFun (hXK k)
  rcases hA'K with ⟨A, hAK, rfl⟩
  have hA_lim : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 A) := by
    have hinv : (fun m ↦ ofFun (toFun (X (φ m)))) = fun m ↦ X (φ m) :=
      funext fun m ↦ by ext i j; rfl
    have hA_eq : ofFun (toFun A) = A := by ext i j; rfl
    rw [← hinv, ← hA_eq]
    exact (hof_cont.tendsto _).comp hA'_lim
  refine ⟨subspaceOfMatrix A, finrank_subspaceOfMatrix (stiefel_mulVec_injective hAK),
    le_antisymm ((subspaceOfMatrix A).relativeProjectionConstant_toReal_le_maxRelProjConst
      (finrank_subspaceOfMatrix (stiefel_mulVec_injective hAK))) ?_⟩
  by_contra hlt_A
  push Not at hlt_A
  set ε : ℝ := (maxRelProjConst r n - f A) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hYA_fin : (subspaceOfMatrix A).relativeProjectionConstant ≠ ⊤ :=
    ((subspaceOfMatrix A).relativeProjectionConstant_le_sqrt_finrank.trans_lt
      ENNReal.ofReal_lt_top).ne
  have hlt_rel : (subspaceOfMatrix A).relativeProjectionConstant <
      ENNReal.ofReal (f A + ε) := by
    have hfA_nn : 0 ≤ f A := ENNReal.toReal_nonneg
    calc (subspaceOfMatrix A).relativeProjectionConstant
        = ENNReal.ofReal (f A) := (ENNReal.ofReal_toReal hYA_fin).symm
      _ < ENNReal.ofReal (f A + ε) :=
          ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  obtain ⟨P₀, hP₀_ret, hP₀_norm⟩ := Submodule.relativeProjectionConstant_lt_iff.mp hlt_rel
  have hP₀_real : ‖P₀‖ < f A + ε := by
    have hnn : 0 ≤ f A := ENNReal.toReal_nonneg
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hP₀_norm
  obtain ⟨B₀, hB₀A, hB₀_row⟩ :=
    retraction_matrix_of_injective (stiefel_mulVec_injective hAK) P₀ hP₀_ret
  have hdet_cont : Continuous fun Z : Matrix (Fin n) (Fin r) ℝ ↦ (B₀ᵀ * Z).det :=
    (continuous_const.matrix_mul continuous_id).matrix_det
  have hdet_A : (B₀ᵀ * A).det = 1 := by rw [hB₀A, Matrix.det_one]
  have hdet_nhds : ∀ᶠ Z in 𝓝 A, (B₀ᵀ * Z).det ≠ 0 :=
    (hdet_cont.continuousAt.eventually_ne (by rw [hdet_A]; exact one_ne_zero))
  have hP_cont : ContinuousAt
      (fun Z : Matrix (Fin n) (Fin r) ℝ ↦
        Z * ((B₀ᵀ * Z).det⁻¹ • (B₀ᵀ * Z).adjugate) * B₀ᵀ) A := by
    have h_eq : (fun Z : Matrix (Fin n) (Fin r) ℝ ↦
          Z * ((B₀ᵀ * Z).det⁻¹ • (B₀ᵀ * Z).adjugate) * B₀ᵀ) =
        fun Z ↦ (B₀ᵀ * Z).det⁻¹ • (Z * (B₀ᵀ * Z).adjugate * B₀ᵀ) := by
      ext Z i j; simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [h_eq]
    have hpoly_cont : Continuous fun Z : Matrix (Fin n) (Fin r) ℝ ↦
        Z * (B₀ᵀ * Z).adjugate * B₀ᵀ :=
      (continuous_id.matrix_mul
        (continuous_const.matrix_mul continuous_id).matrix_adjugate).matrix_mul continuous_const
    exact (hdet_cont.continuousAt.inv₀ (by rw [hdet_A]; exact one_ne_zero)).smul
      hpoly_cont.continuousAt
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hr.trans hrn⟩, Finset.mem_univ _⟩
  have hnorm_row_cont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
      Finset.univ.sup' hne fun i : Fin n ↦ ∑ j : Fin n, |M i j| :=
    Continuous.finset_sup'_apply hne fun i _ ↦ by fun_prop
  have hnorm_lim : Tendsto
      (fun m ↦ Finset.univ.sup' hne
        fun i : Fin n ↦ ∑ j : Fin n,
          |(X (φ m) * ((B₀ᵀ * X (φ m)).det⁻¹ • (B₀ᵀ * X (φ m)).adjugate) * B₀ᵀ) i j|)
      atTop
      (𝓝 (Finset.univ.sup' hne
        fun i : Fin n ↦ ∑ j : Fin n, |(A * B₀ᵀ) i j|)) := by
    have hA_val : A * ((B₀ᵀ * A).det⁻¹ • (B₀ᵀ * A).adjugate) * B₀ᵀ = A * B₀ᵀ := by
      rw [hB₀A, Matrix.det_one, inv_one, one_smul, Matrix.adjugate_one, Matrix.mul_one]
    exact hA_val ▸ (hnorm_row_cont.continuousAt.comp hP_cont).tendsto.comp hA_lim
  have hA_row_le : Finset.univ.sup' hne
      (fun i : Fin n ↦ ∑ j : Fin n, |(A * B₀ᵀ) i j|) ≤ ‖P₀‖ :=
    Finset.sup'_le _ _ fun i _ ↦ hB₀_row i
  have hev_det : ∀ᶠ m in atTop, (B₀ᵀ * X (φ m)).det ≠ 0 := hA_lim.eventually hdet_nhds
  have hev_norm : ∀ᶠ m in atTop,
      Finset.univ.sup' hne
        (fun i : Fin n ↦ ∑ j : Fin n,
          |(X (φ m) * ((B₀ᵀ * X (φ m)).det⁻¹ • (B₀ᵀ * X (φ m)).adjugate) * B₀ᵀ) i j|) <
      f A + ε :=
    hnorm_lim.eventually (gt_mem_nhds (hA_row_le.trans_lt hP₀_real))
  have hev_eps : ∀ᶠ m in atTop, (1 : ℝ) / ((φ m : ℝ) + 1) < ε := by
    have ht : Tendsto (fun m ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact ht.eventually (gt_mem_nhds hε_pos)
  obtain ⟨m, hm_det, hm_norm, hm_eps⟩ := (hev_det.and (hev_norm.and hev_eps)).exists
  let Xm := X (φ m)
  let Pm : Matrix (Fin n) (Fin n) ℝ := Xm * (B₀ᵀ * Xm)⁻¹ * B₀ᵀ
  have hPm_eq : Pm = Xm * ((B₀ᵀ * Xm).det⁻¹ • (B₀ᵀ * Xm).adjugate) * B₀ᵀ := by
    simp only [Pm, Matrix.inv_def, Ring.inverse_eq_inv]
  have hPm_inv : (B₀ᵀ * Xm)⁻¹ * (B₀ᵀ * Xm) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm_det)
  have hPm_proj : Pm * Xm = Xm := by
    calc Pm * Xm = Xm * ((B₀ᵀ * Xm)⁻¹ * (B₀ᵀ * Xm)) := by simp only [Pm, Matrix.mul_assoc]
      _ = Xm := by rw [hPm_inv, Matrix.mul_one]
  let Ym := subspaceOfMatrix Xm
  let Pm_op : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] Ym :=
    { toFun := fun x ↦ ⟨WithLp.toLp ∞ (Pm *ᵥ x.ofLp), by
        rw [mem_subspaceOfMatrix_iff]
        exact ⟨((B₀ᵀ * Xm)⁻¹ * B₀ᵀ) *ᵥ x.ofLp,
          by simp only [Pm, Matrix.mul_assoc, Matrix.mulVec_mulVec]⟩⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_add])
      map_smul' := fun c x ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_smul])
      cont := continuous_induced_rng.mpr <|
        (PiLp.continuous_toLp ∞ (fun _ : Fin n ↦ ℝ)).comp <|
          continuous_pi fun i ↦ by
            change Continuous fun x : PiLp ∞ (fun _ : Fin n ↦ ℝ) ↦ ∑ j : Fin n, Pm i j * x.ofLp j
            exact continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul (PiLp.continuous_apply ∞ (fun _ : Fin n ↦ ℝ) j) }
  have hPm_ret : ∀ y : Ym, Pm_op y = y := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    rw [mem_subspaceOfMatrix_iff] at hy
    obtain ⟨c, rfl⟩ := hy
    change WithLp.toLp ∞ (Pm *ᵥ (Xm *ᵥ c)) = WithLp.toLp ∞ (Xm *ᵥ c)
    rw [Matrix.mulVec_mulVec, hPm_proj]
  have hfXm_lt : f Xm < f A + ε := by
    have hnorm_Pm : ‖Pm_op‖ < f A + ε :=
      (retraction_opNorm_le_sup_rowAbs (hr.trans hrn) Pm Pm_op (fun _ ↦ rfl)).trans_lt
        (hPm_eq ▸ hm_norm)
    have hrel := Submodule.relativeProjectionConstant_le_of_retraction Pm_op hPm_ret
    rw [← ofReal_norm] at hrel
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrel
    rw [ENNReal.toReal_ofReal (norm_nonneg Pm_op)] at hreal
    exact hreal.trans_lt hnorm_Pm
  have h1 := hXlt (φ m)
  dsimp [ε] at hm_eps hfXm_lt
  linarith

end ChalmersLewicki
