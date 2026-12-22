module

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.NonnegativeTensor.Inverse
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.Optimization.Complementarity.ColumnCompetent
public import PaperLib.Optimization.Complementarity.Tensor

import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

/-!
# Tensor Comparison Matrices, M-Tensors, H-Tensors, and Quasi-Strict Diagonal Dominance

Reusable theory for comparison tensors, tail diagonal scaling (`T W`), $M$-tensors,
nonsingular $M$-tensors, $H$-tensors, nonsingular $H$-tensors, and quasi-strictly diagonally
dominant tensors on `CubicTensor m n R`, connecting `StructuredTensor`, `NonnegativeTensor`,
`Matrix.HMatrix`, and `Complementarity.Tensor`.

## Main declarations

* Contraction & TCP bridges: `CubicTensor.vecContract_eq_hypermatrixContract`,
  `CubicTensor.vecContract_eq_tensorMulVec`, `CubicTensor.homogForm_eq_eval`,
  `CubicTensor.homogForm_eq_tensorForm`, `CubicTensor.isPTensor_iff_complementarity`,
  `CubicTensor.isZTensor_iff_hypermatrix`,
  `CubicTensor.IsPTensor.nonempty_and_isCompact_tcpSolutionSet`.
* Comparison tensors, off-diagonal norm sums & norm diagonal dominance:
  `CubicTensor.comparisonTensor`, `CubicTensor.comparisonTensor_isZTensor`,
  `CubicTensor.comparisonTensor_toMatrix`, `CubicTensor.comparisonTensor_eq_self_of_isZTensor`,
  `CubicTensor.offDiagRowNormSum`, `CubicTensor.offDiagRowNormSum_eq_offDiagRowAbsSum`,
  `CubicTensor.IsNormDiagDominant`, `CubicTensor.IsNormStrictlyDiagDominant`.
* Tail scaling `T W` (Shao product with diagonal matrices): `CubicTensor.scaleTail`,
  `CubicTensor.scaleTail_eq_shaoProd`, `CubicTensor.scaleTail_two_toMatrix`,
  `CubicTensor.vecContract_scaleTail`, `CubicTensor.isZTensor_scaleTail`,
  `CubicTensor.isPTensor_scaleTail_iff`.
* M-tensors, H-tensors & Ding–Qi–Wei equivalence (`m ≥ 2`): `Hypermatrix.IsMTensor`,
  `Hypermatrix.IsNonsingularMTensor`, `CubicTensor.isMTensor_iff_exists_nonneg_s`,
  `CubicTensor.isNonsingularMTensor_iff_exists_pos_s`, `CubicTensor.IsHTensor`,
  `CubicTensor.IsNonsingularHTensor`, `CubicTensor.IsQuasiStrictlyDiagDominant`,
  `CubicTensor.isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant`,
  `CubicTensor.isNonsingularHTensor_two_iff_isHMatrix`,
  `CubicTensor.IsNormStrictlyDiagDominant.isNonsingularHTensor`.
* Positivity & TCP solubility: `CubicTensor.IsNonsingularHTensor.isPTensor`,
  `CubicTensor.isNonsingularMTensor_isPTensor`,
  `CubicTensor.IsNonsingularHTensor.nonempty_and_isCompact_tcpSolutionSet`.
* Concrete separation & sharpness witnesses on `Fin 2`.

## References

* R. Deb, A. K. Das, *Complementarity Problem With Nekrasov $Z$ tensor*, arXiv:2212.13444 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace CubicTensor

/-! ### Private combinatorial, spectral, and scaling helpers -/

private lemma exists_ne_pair_of_ne_const {m n : ℕ} (hm : 0 < m) {idx : Fin m → Fin n}
    {i : Fin n} (h0 : idx ⟨0, hm⟩ = i) (hne : idx ≠ fun _ ↦ i) :
    ∃ j k : Fin m, idx j ≠ idx k := by
  by_contra hall; push Not at hall
  exact hne (funext fun k ↦ (hall k ⟨0, hm⟩).trans h0)

private lemma exists_coord_pos_of_mem_unitSphereNonneg {m n : ℕ} (hm : 0 < m)
    {x : Fin n → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg m (Fin n)) :
    ∃ j : Fin n, 0 < x j := by
  by_contra hall; push Not at hall
  have hx0 : ∀ j : Fin n, x j = 0 := fun j ↦ le_antisymm (hall j) (hx.1 j)
  have hsum := hx.2
  simp [hx0, zero_pow hm.ne'] at hsum

private lemma exists_seq_limit_perturbAllOnes_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {B : CubicTensor m n ℝ} (hB : Hypermatrix.IsNonneg B) :
    ∃ (xseq : ℕ → Fin n → ℝ) (μseq : ℕ → ℝ) (φ : ℕ → ℕ) (μ : ℝ) (x : Fin n → ℝ),
      (∀ k, xseq k ∈ Hypermatrix.unitSphereNonneg m (Fin n) ∧
        xseq k ∈ Hypermatrix.posOrthant (Fin n) ∧ 0 < μseq k ∧
        (Hypermatrix.perturbAllOnes B (((k : ℝ) + 1)⁻¹)).IsEigenvector (μseq k) (xseq k)) ∧
      StrictMono φ ∧ Tendsto (fun j ↦ μseq (φ j)) atTop (𝓝 μ) ∧
      Tendsto (fun j ↦ xseq (φ j)) atTop (𝓝 x) ∧ Hypermatrix.IsEigenvector B μ x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by positivity
  have heps_le : ∀ k : ℕ, eps k ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (by linarith)
  have hstep : ∀ k : ℕ, ∃ x ∈ Hypermatrix.unitSphereNonneg m (Fin n),
      x ∈ Hypermatrix.posOrthant (Fin n) ∧ ∃ μ : ℝ, 0 < μ ∧
      (Hypermatrix.perturbAllOnes B (eps k)).IsEigenvector μ x :=
    fun k ↦ Hypermatrix.exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos hm
      (Hypermatrix.perturbAllOnes_pos hB (heps_pos k))
  choose xseq hx_sph hx_pos μseq hμ_pos hx_eig using hstep
  let M : ℝ := ∑ α : Fin m → Fin n, (B α + 1)
  have hμ_le : ∀ k : ℕ, μseq k ≤ M := fun k ↦ by
    have hnorm := Hypermatrix.norm_le_sum_abs_of_isEigenvector_toComplex (by omega : 1 ≤ m)
      (hx_eig k).toComplex
    have hle : |μseq k| ≤ ∑ α : Fin m → Fin n, |Hypermatrix.perturbAllOnes B (eps k) α| := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    refine (le_abs_self (μseq k)).trans (hle.trans (Finset.sum_le_sum fun α _ ↦ ?_))
    rw [Hypermatrix.perturbAllOnes_apply, abs_of_nonneg (add_nonneg (hB α) (heps_pos k).le)]
    linarith [heps_le k]
  have hK : IsCompact ((Set.Icc 0 M) ×ˢ Hypermatrix.unitSphereNonneg m (Fin n)) :=
    isCompact_Icc.prod (Hypermatrix.isCompact_unitSphereNonneg (by omega) (Fin n))
  obtain ⟨⟨μ, x⟩, ⟨_, hx_mem⟩, φ, hφ_mono, hlim⟩ := hK.tendsto_subseq
    (x := fun k ↦ (μseq k, xseq k)) fun k ↦ ⟨⟨(hμ_pos k).le, hμ_le k⟩, hx_sph k⟩
  have hlim_μ : Tendsto (fun j ↦ μseq (φ j)) atTop (𝓝 μ) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim_x : Tendsto (fun j ↦ xseq (φ j)) atTop (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have heps_lim : Tendsto (fun j ↦ eps (φ j)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
  have heig : Hypermatrix.IsEigenvector B μ x := by
    refine ⟨Hypermatrix.ne_zero_of_mem_unitSphereNonneg (by omega) hx_mem, funext fun i ↦ ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hL : Tendsto
        (fun j ↦ Hypermatrix.contract (Hypermatrix.perturbAllOnes B (eps (φ j)))
          (xseq (φ j)) i) atTop (𝓝 (Hypermatrix.contract B x i)) := by
      simp only [Hypermatrix.contract_apply_succ, Hypermatrix.perturbAllOnes_apply]
      refine tendsto_finsetSum _ fun α _ ↦ ?_
      have hcoef : Tendsto (fun j ↦ B (Fin.cons i α) + eps (φ j))
          atTop (𝓝 (B (Fin.cons i α))) := by simpa using tendsto_const_nhds.add heps_lim
      exact hcoef.mul (tendsto_finsetProd _ fun s _ ↦
        (continuous_apply (α s)).continuousAt.tendsto.comp hlim_x)
    have hR : Tendsto (fun j ↦ μseq (φ j) * xseq (φ j) i ^ m') atTop (𝓝 (μ * x i ^ m')) :=
      hlim_μ.mul (((continuous_apply i).continuousAt.tendsto.comp hlim_x).pow m')
    have heq_seq :
        (fun j ↦ Hypermatrix.contract (Hypermatrix.perturbAllOnes B (eps (φ j)))
          (xseq (φ j)) i) = fun j ↦ μseq (φ j) * xseq (φ j) i ^ m' := funext fun j ↦ by
      simpa [Hypermatrix.contract_apply_succ, Pi.smul_apply, smul_eq_mul,
        Hypermatrix.powVec_apply] using congrFun (hx_eig (φ j)).2 i
    rw [heq_seq] at hL
    simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using tendsto_nhds_unique hL hR
  exact ⟨xseq, μseq, φ, μ, x, fun k ↦ ⟨hx_sph k, hx_pos k, hμ_pos k, hx_eig k⟩,
    hφ_mono, hlim_μ, hlim_x, heig⟩

/-! ### Section 1: Contraction and complementarity bridges -/

section Bridges
variable {m n : ℕ}

/-- `CubicTensor.vecContract` agrees identically with `Hypermatrix.contract` over any
`[CommSemiring R]` (generalizing the real case in `ColumnCompetent`). -/
theorem vecContract_eq_hypermatrixContract {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (x : Fin n → R) : A.vecContract x = Hypermatrix.contract A x := by
  by_cases hm : 0 < m
  · funext i; rw [vecContract_apply_of_pos hm, Hypermatrix.contract_apply_of_pos hm]
  · have hm0 : m = 0 := by omega
    subst hm0; funext i; rw [vecContract_apply, Hypermatrix.contract_zero_order]; simp

/-- `CubicTensor.homogForm` agrees identically with `Hypermatrix.eval`. -/
theorem homogForm_eq_eval {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (x : Fin n → R) : A.homogForm x = Hypermatrix.eval A x := rfl

/-- `CubicTensor.vecContract` agrees identically with `Complementarity.tensorMulVec`. -/
theorem vecContract_eq_tensorMulVec {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (x : Fin n → R) : A.vecContract x = Complementarity.tensorMulVec A x := by
  rw [vecContract_eq_hypermatrixContract]
  cases m with
  | zero =>
    rw [Hypermatrix.contract_zero_order, Complementarity.tensorMulVec_zero_order]
  | succ k =>
    funext i
    rw [Hypermatrix.contract_apply_succ, Complementarity.tensorMulVec_apply (Nat.succ_pos k)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp

/-- `CubicTensor.homogForm` agrees identically with `Complementarity.tensorForm` (`0 < m`). -/
theorem homogForm_eq_tensorForm {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (x : Fin n → R) : A.homogForm x = Complementarity.tensorForm A x := by
  rw [Complementarity.tensorForm_def, ← vecContract_eq_tensorMulVec, dotProduct_vecContract hm]

/-- `CubicTensor.IsPTensor` coincides with `Complementarity.IsPTensor`. -/
theorem isPTensor_iff_complementarity (A : CubicTensor m n ℝ) :
    A.IsPTensor ↔ Complementarity.IsPTensor A := by
  simp only [isPTensor_iff, Complementarity.isPTensor_iff, vecContract_eq_tensorMulVec]

/-- `CubicTensor.IsZTensor` coincides with `Hypermatrix.IsZTensor`. -/
theorem isZTensor_iff_hypermatrix (A : CubicTensor m n ℝ) :
    A.IsZTensor ↔ Hypermatrix.IsZTensor A := by
  simp only [CubicTensor.isZTensor_iff, Hypermatrix.isZTensor_iff]
  constructor
  · intro h idx hall
    obtain ⟨j, k, hjk⟩ : ∃ j k : Fin m, idx j ≠ idx k := by push Not at hall; exact hall
    exact h idx j k hjk
  · intro h idx j k hjk
    exact h idx fun hall ↦ hjk (hall j k)

/-- Every P-tensor of order `2 ≤ m` yields a nonempty compact TCP solution set for any `q`. -/
theorem IsPTensor.nonempty_and_isCompact_tcpSolutionSet (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsPTensor) (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) :=
  ((isPTensor_iff_complementarity A).mp hA).nonempty_and_isCompact_tcpSolutionSet hm q

end Bridges

/-! ### Section 2: Comparison tensors, off-diagonal norm sums, and tail scaling -/

section ComparisonTensorNorm
variable {m n : ℕ} {R : Type*} [Norm R]

/-- The **comparison tensor** `𝒞(A)` with diagonal entries `‖A (i, …, i)‖` and off-diagonal
entries `-‖A idx‖`. -/
noncomputable def comparisonTensor (A : CubicTensor m n R) : CubicTensor m n ℝ :=
  fun idx ↦ if ∃ j k : Fin m, idx j ≠ idx k then -‖A idx‖ else ‖A idx‖

/-- Definitional expansion of `CubicTensor.comparisonTensor`. -/
theorem comparisonTensor_def (A : CubicTensor m n R) :
    A.comparisonTensor =
      fun idx ↦ if ∃ j k : Fin m, idx j ≠ idx k then -‖A idx‖ else ‖A idx‖ := rfl

@[simp, grind =] theorem comparisonTensor_apply (A : CubicTensor m n R)
    (idx : Fin m → Fin n) :
    A.comparisonTensor idx =
      if ∃ j k : Fin m, idx j ≠ idx k then -‖A idx‖ else ‖A idx‖ := rfl

/-- Evaluation of `comparisonTensor` on a constant multi-index. -/
theorem comparisonTensor_apply_const (A : CubicTensor m n R) (i : Fin n) :
    A.comparisonTensor (fun _ ↦ i) = ‖A (fun _ ↦ i)‖ := by
  simp [comparisonTensor_apply]

/-- Evaluation of `comparisonTensor` on an off-diagonal multi-index. -/
theorem comparisonTensor_apply_of_ne (A : CubicTensor m n R) {idx : Fin m → Fin n}
    {j k : Fin m} (hjk : idx j ≠ idx k) : A.comparisonTensor idx = -‖A idx‖ := by
  simp only [comparisonTensor_apply]; split_ifs with hc
  · rfl
  · exact absurd ⟨j, k, hjk⟩ hc

/-- For order `m = 2`, `A.comparisonTensor.toMatrix` equals `A.toMatrix.comparisonMatrix`. -/
theorem comparisonTensor_toMatrix (A : CubicTensor 2 n R) :
    A.comparisonTensor.toMatrix = A.toMatrix.comparisonMatrix := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [toMatrix_apply, Matrix.comparisonMatrix_apply_self, comparisonTensor_apply]
  · rw [toMatrix_apply, Matrix.comparisonMatrix_apply_ne _ hij,
      comparisonTensor_apply_of_ne A (j := 0) (k := 1) (by simpa using hij)]; rfl

/-- The `i`-th off-diagonal `ℓ₁` norm row sum `Rᵢ(A)` (zero when `m = 0`). -/
noncomputable def offDiagRowNormSum (A : CubicTensor m n R) (i : Fin n) : ℝ :=
  if h : 0 < m then
    ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ fun _ ↦ i then ‖A idx‖ else 0
  else 0

/-- Definitional expansion of `CubicTensor.offDiagRowNormSum`. -/
theorem offDiagRowNormSum_def (A : CubicTensor m n R) (i : Fin n) :
    A.offDiagRowNormSum i = if h : 0 < m then
      ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ fun _ ↦ i then ‖A idx‖ else 0
    else 0 := rfl

/-- Explicit entry formula for `offDiagRowNormSum` when `0 < m`. -/
theorem offDiagRowNormSum_apply_of_pos (hm : 0 < m) (A : CubicTensor m n R) (i : Fin n) :
    A.offDiagRowNormSum i =
      ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then ‖A idx‖ else 0 := by
  simp only [offDiagRowNormSum_def, hm, ↓reduceDIte]

/-- For order `m = 2`, `A.offDiagRowNormSum i` equals `A.toMatrix.offDiagRowSum i`. -/
theorem offDiagRowNormSum_two_eq_offDiagRowSum (A : CubicTensor 2 n R) (i : Fin n) :
    A.offDiagRowNormSum i = A.toMatrix.offDiagRowSum i := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun idx ↦ (idx 0, idx 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [offDiagRowNormSum_apply_of_pos (by decide : 0 < 2), ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type]
  have he (a b : Fin n) : e.symm (a, b) = ![a, b] := rfl
  have hcond (a b : Fin n) : ((![a, b] : Fin 2 → Fin n) 0 = i ∧ ![a, b] ≠ fun _ ↦ i) ↔
      (a = i ∧ b ≠ i) := by
    constructor
    · rintro ⟨rfl, hne⟩; refine ⟨rfl, fun hb ↦ hne (funext fun k ↦ ?_)⟩
      fin_cases k
      · exact rfl
      · exact hb
    · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h ↦ hne (by simpa using congrFun h 1)⟩
  simp_rw [he, Fin.zero_eta, hcond]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ
      (fun b ↦ if i = i ∧ b ≠ i then ‖A ![i, b]‖ else 0) (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun b hb ↦ by
      simp [Finset.ne_of_mem_erase hb, toMatrix_apply]
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- A cubic tensor over a normed type is **norm diagonally dominant** if
`A.offDiagRowNormSum i ≤ ‖A (fun _ ↦ i)‖` for all `i`. -/
def IsNormDiagDominant (A : CubicTensor m n R) : Prop :=
  ∀ i : Fin n, A.offDiagRowNormSum i ≤ ‖A (fun _ ↦ i)‖

/-- Definitional expansion of `CubicTensor.IsNormDiagDominant`. -/
theorem isNormDiagDominant_def (A : CubicTensor m n R) :
    A.IsNormDiagDominant = (∀ i : Fin n, A.offDiagRowNormSum i ≤ ‖A (fun _ ↦ i)‖) := rfl

/-- Characterization of `CubicTensor.IsNormDiagDominant`. -/
@[simp, grind =] theorem isNormDiagDominant_iff (A : CubicTensor m n R) :
    A.IsNormDiagDominant ↔ ∀ i : Fin n, A.offDiagRowNormSum i ≤ ‖A (fun _ ↦ i)‖ := Iff.rfl

/-- A cubic tensor over a normed type is **norm strictly diagonally dominant** if
`A.offDiagRowNormSum i < ‖A (fun _ ↦ i)‖` for all `i`. -/
def IsNormStrictlyDiagDominant (A : CubicTensor m n R) : Prop :=
  ∀ i : Fin n, A.offDiagRowNormSum i < ‖A (fun _ ↦ i)‖

/-- Definitional expansion of `CubicTensor.IsNormStrictlyDiagDominant`. -/
theorem isNormStrictlyDiagDominant_def (A : CubicTensor m n R) :
    A.IsNormStrictlyDiagDominant =
      (∀ i : Fin n, A.offDiagRowNormSum i < ‖A (fun _ ↦ i)‖) := rfl

/-- Characterization of `CubicTensor.IsNormStrictlyDiagDominant`. -/
@[simp, grind =] theorem isNormStrictlyDiagDominant_iff (A : CubicTensor m n R) :
    A.IsNormStrictlyDiagDominant ↔ ∀ i : Fin n, A.offDiagRowNormSum i < ‖A (fun _ ↦ i)‖ :=
  Iff.rfl

/-- Every norm strictly diagonally dominant tensor is norm diagonally dominant. -/
theorem IsNormStrictlyDiagDominant.isNormDiagDominant {A : CubicTensor m n R}
    (hA : A.IsNormStrictlyDiagDominant) : A.IsNormDiagDominant := fun i ↦ (hA i).le

/-- For order `m = 2`, `IsNormDiagDominant` coincides with `Matrix.IsRowDiagDominant`. -/
theorem isNormDiagDominant_two_iff (A : CubicTensor 2 n R) :
    A.IsNormDiagDominant ↔ A.toMatrix.IsRowDiagDominant := by
  simp only [isNormDiagDominant_iff, Matrix.isRowDiagDominant_iff,
    offDiagRowNormSum_two_eq_offDiagRowSum]
  refine forall_congr' fun i ↦ ?_
  have hconst : (fun _ : Fin 2 ↦ i) = ![i, i] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hconst, toMatrix_apply]

/-- For order `m = 2`, `IsNormStrictlyDiagDominant` coincides with
`Matrix.IsStrictlyRowDiagDominant`. -/
theorem isNormStrictlyDiagDominant_two_iff (A : CubicTensor 2 n R) :
    A.IsNormStrictlyDiagDominant ↔ A.toMatrix.IsStrictlyRowDiagDominant := by
  simp only [isNormStrictlyDiagDominant_iff, Matrix.isStrictlyRowDiagDominant_iff,
    offDiagRowNormSum_two_eq_offDiagRowSum]
  refine forall_congr' fun i ↦ ?_
  have hconst : (fun _ : Fin 2 ↦ i) = ![i, i] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hconst, toMatrix_apply]

end ComparisonTensorNorm

section ComparisonTensorSeminormed
variable {m n : ℕ} {R : Type*} [SeminormedAddCommGroup R]

/-- Every comparison tensor is a Z-tensor (provided norms are nonnegative). -/
theorem comparisonTensor_isZTensor (A : CubicTensor m n R) :
    A.comparisonTensor.IsZTensor := by
  rw [isZTensor_iff]; intro idx j k hjk
  rw [comparisonTensor_apply_of_ne A hjk, neg_nonpos]; exact norm_nonneg _

/-- Every off-diagonal norm row sum is nonnegative when `[SeminormedAddCommGroup R]`. -/
theorem offDiagRowNormSum_nonneg (A : CubicTensor m n R) (i : Fin n) :
    0 ≤ A.offDiagRowNormSum i := by
  by_cases hm : 0 < m
  · rw [offDiagRowNormSum_apply_of_pos hm]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · simp [offDiagRowNormSum_def, hm]

/-- Diagonal entries of a norm strictly diagonally dominant tensor have positive norm. -/
theorem IsNormStrictlyDiagDominant.norm_diag_pos {A : CubicTensor m n R}
    (hA : A.IsNormStrictlyDiagDominant) (i : Fin n) :
    0 < ‖A (fun _ ↦ i)‖ :=
  (A.offDiagRowNormSum_nonneg i).trans_lt (hA i)

/-- Off-diagonal norm row sum of `A.comparisonTensor` equals `A.offDiagRowNormSum` when norms are
nonnegative. -/
theorem offDiagRowAbsSum_comparisonTensor (A : CubicTensor m n R)
    (i : Fin n) : A.comparisonTensor.offDiagRowAbsSum i = A.offDiagRowNormSum i := by
  by_cases hm : 0 < m
  · rw [offDiagRowAbsSum_apply_of_pos hm, offDiagRowNormSum_apply_of_pos hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h
    · obtain ⟨j, k, hjk⟩ := exists_ne_pair_of_ne_const hm h.1 h.2
      rw [comparisonTensor_apply_of_ne A hjk, abs_neg, abs_of_nonneg (norm_nonneg _)]
    · rfl
  · simp [offDiagRowAbsSum_def, offDiagRowNormSum_def, hm]

/-- `A.comparisonTensor.IsDiagDominant` coincides with `A.IsNormDiagDominant`. -/
theorem comparisonTensor_isDiagDominant_iff (A : CubicTensor m n R) :
    A.comparisonTensor.IsDiagDominant ↔ A.IsNormDiagDominant := by
  simp only [isDiagDominant_iff, isNormDiagDominant_iff, offDiagRowAbsSum_comparisonTensor,
    comparisonTensor_apply_const]

/-- `A.comparisonTensor.IsStrictlyDiagDominant` coincides with `A.IsNormStrictlyDiagDominant`. -/
theorem comparisonTensor_isStrictlyDiagDominant_iff (A : CubicTensor m n R) :
    A.comparisonTensor.IsStrictlyDiagDominant ↔ A.IsNormStrictlyDiagDominant := by
  simp only [isStrictlyDiagDominant_iff, isNormStrictlyDiagDominant_iff,
    offDiagRowAbsSum_comparisonTensor, comparisonTensor_apply_const]

end ComparisonTensorSeminormed

section ComparisonTensorReal
variable {m n : ℕ}

/-- A real Z-tensor of positive order with nonnegative diagonal equals its own comparison tensor.
-/
theorem comparisonTensor_eq_self_of_isZTensor (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) (hdiag : ∀ i, 0 ≤ A (fun _ ↦ i)) : A.comparisonTensor = A := by
  funext idx; by_cases hne : ∃ j k : Fin m, idx j ≠ idx k
  · simp only [comparisonTensor_apply, hne, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonpos (hZ idx hne), neg_neg]
  · have hne' : ¬ ∃ j k : Fin m, idx j ≠ idx k := hne
    push Not at hne
    have hconst : idx = fun _ ↦ idx ⟨0, hm⟩ := funext fun k ↦ hne k ⟨0, hm⟩
    have hdiag_idx : 0 ≤ A idx := by
      have h := hdiag (idx ⟨0, hm⟩)
      rwa [← hconst] at h
    rw [comparisonTensor_apply]
    split_ifs
    rw [Real.norm_eq_abs, abs_of_nonneg hdiag_idx]

/-- Over `ℝ`, `offDiagRowNormSum` agrees with `offDiagRowAbsSum`. -/
theorem offDiagRowNormSum_eq_offDiagRowAbsSum (A : CubicTensor m n ℝ) (i : Fin n) :
    A.offDiagRowNormSum i = A.offDiagRowAbsSum i := by
  by_cases hm : 0 < m
  · simp only [offDiagRowNormSum_apply_of_pos hm, offDiagRowAbsSum_apply_of_pos hm,
      Real.norm_eq_abs]
  · simp [offDiagRowNormSum_def, offDiagRowAbsSum_def, hm]

/-- When a real tensor has nonnegative diagonal entries, weak diagonal dominance agrees with norm
diagonal dominance. -/
theorem isDiagDominant_iff_isNormDiagDominant_of_diag_nonneg {A : CubicTensor m n ℝ}
    (hdiag : ∀ i, 0 ≤ A (fun _ ↦ i)) : A.IsDiagDominant ↔ A.IsNormDiagDominant := by
  simp only [isDiagDominant_iff, isNormDiagDominant_iff, offDiagRowNormSum_eq_offDiagRowAbsSum,
    Real.norm_eq_abs]
  exact forall_congr' fun i ↦ by rw [abs_of_nonneg (hdiag i)]

/-- When a real tensor has nonnegative diagonal entries, strict diagonal dominance agrees with
norm strict diagonal dominance. -/
theorem isStrictlyDiagDominant_iff_isNormStrictlyDiagDominant_of_diag_nonneg
    {A : CubicTensor m n ℝ} (hdiag : ∀ i, 0 ≤ A (fun _ ↦ i)) :
    A.IsStrictlyDiagDominant ↔ A.IsNormStrictlyDiagDominant := by
  simp only [isStrictlyDiagDominant_iff, isNormStrictlyDiagDominant_iff,
    offDiagRowNormSum_eq_offDiagRowAbsSum, Real.norm_eq_abs]
  exact forall_congr' fun i ↦ by rw [abs_of_nonneg (hdiag i)]

end ComparisonTensorReal

section ScaleTail
variable {m n : ℕ}

/-- Tail diagonal scaling `A W` multiplying modes `k ≠ 0` by `w (idx k)` (zero when `m = 0`). -/
def scaleTail {R : Type*} [CommSemiring R] (A : CubicTensor m n R) (w : Fin n → R) :
    CubicTensor m n R :=
  if hm : 0 < m then fun idx ↦ A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k) else 0

/-- Definitional expansion of `CubicTensor.scaleTail`. -/
theorem scaleTail_def {R : Type*} [CommSemiring R] (A : CubicTensor m n R) (w : Fin n → R) :
    A.scaleTail w =
      if hm : 0 < m then fun idx ↦ A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k)
      else 0 := rfl

@[simp, grind =] theorem scaleTail_apply {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (w : Fin n → R) (idx : Fin m → Fin n) :
    A.scaleTail w idx =
      if hm : 0 < m then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k) else 0 := by
  by_cases hm : 0 < m <;> simp [scaleTail_def, hm]

/-- Explicit entry formula for `scaleTail` when `0 < m`. -/
theorem scaleTail_apply_of_pos {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (w : Fin n → R) (idx : Fin m → Fin n) :
    A.scaleTail w idx = A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k) := by
  simp [scaleTail_apply, hm]

/-- Constant-index diagonal entry of `scaleTail` when `0 < m`. -/
theorem scaleTail_apply_const {R : Type*} [CommSemiring R] (hm : 0 < m) (A : CubicTensor m n R)
    (w : Fin n → R) (i : Fin n) : A.scaleTail w (fun _ ↦ i) = A (fun _ ↦ i) * w i ^ (m - 1) := by
  rw [scaleTail_apply_of_pos hm]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- For order `m = 2`, `(A.scaleTail w).toMatrix` equals `A.toMatrix * Matrix.diagonal w`. -/
theorem scaleTail_two_toMatrix {R : Type*} [CommSemiring R] (A : CubicTensor 2 n R)
    (w : Fin n → R) : (A.scaleTail w).toMatrix = A.toMatrix * Matrix.diagonal w := by
  ext i j
  rw [toMatrix_apply, scaleTail_apply_of_pos (by decide : 0 < 2), Matrix.mul_diagonal]
  simp [show Finset.univ.erase (0 : Fin 2) = {1} by decide, toMatrix_apply]

/-- Contraction identity `(A.scaleTail w).vecContract y = A.vecContract (fun i ↦ w i * y i)`. -/
theorem vecContract_scaleTail {R : Type*} [CommSemiring R] (A : CubicTensor m n R)
    (w y : Fin n → R) : (A.scaleTail w).vecContract y = A.vecContract (fun i ↦ w i * y i) := by
  funext i; by_cases hm : 0 < m
  · simp only [vecContract_apply_of_pos hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs
    · rw [scaleTail_apply_of_pos hm, mul_assoc, Finset.prod_mul_distrib]
    · rfl
  · simp [vecContract_apply, hm]

/-- Tail diagonal scaling with a nonnegative weight vector preserves Z-tensors. -/
theorem isZTensor_scaleTail {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : CubicTensor m n R} (hA : A.IsZTensor) {w : Fin n → R} (hw : ∀ i, 0 ≤ w i) :
    (A.scaleTail w).IsZTensor := by
  by_cases hm : 0 < m
  · rw [isZTensor_iff]; intro idx j k hjk
    rw [scaleTail_apply_of_pos hm]
    exact mul_nonpos_of_nonpos_of_nonneg (hA idx ⟨j, k, hjk⟩)
      (Finset.prod_nonneg fun s _ ↦ hw (idx s))
  · have hm0 : m = 0 := by omega
    subst hm0; intro idx ⟨j, _⟩; exact Fin.elim0 j

/-- Under `1 ≤ m`, `scaleTail` agrees with Shao's general product `Complementarity.shaoProd`
with `Matrix.diagonal w`. -/
theorem scaleTail_eq_shaoProd {R : Type*} [CommSemiring R] (hm : 1 ≤ m) (A : CubicTensor m n R)
    (w : Fin n → R) (idx : Fin m → Fin n) :
    Complementarity.shaoProd A (Complementarity.tensorOfMatrix (Matrix.diagonal w))
      (idx ∘ Fin.cast (by omega : (m - 1) * (2 - 1) + 1 = m)) = A.scaleTail w idx := by
  have hcast : (m - 1) * (2 - 1) + 1 = m := by omega
  let e1 : Fin (m - 1) ≃ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
    { toFun := fun j ↦ ⟨j.succ.cast (Nat.sub_add_cancel hm), Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero j.val), Finset.mem_univ _⟩⟩
      invFun := fun k ↦ (k.val.cast (Nat.sub_add_cancel hm).symm).pred fun h ↦
        (Finset.mem_erase.mp k.property).1 (Fin.ext (by simpa using congrArg Fin.val h))
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun k ↦ Subtype.ext (Fin.ext (by
        have hne : k.val.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp k.property).1
        simp)) }
  rw [Complementarity.shaoProd_apply hm (by decide : 1 ≤ 2),
    scaleTail_apply_of_pos (by omega : 0 < m)]
  let α : Fin ((m - 1) * (2 - 1) + 1) → Fin n := idx ∘ Fin.cast hcast
  let γ₀ : Fin (m - 1) → Fin n := fun j ↦ α (finProdFinEquiv (j, (0 : Fin (2 - 1)))).succ
  have hsucc_eq : ∀ j : Fin (m - 1), (finProdFinEquiv (j, (0 : Fin (2 - 1)))).succ =
      j.succ.cast (by omega : m - 1 + 1 = (m - 1) * (2 - 1) + 1) := fun j ↦ by
    ext; simp [finProdFinEquiv]
  rw [Finset.sum_eq_single γ₀]
  · have hcons : Fin.cons (α 0) γ₀ ∘ Fin.cast (Nat.sub_add_cancel hm).symm = idx := by
      funext k
      dsimp only [Function.comp_apply]
      rcases Fin.eq_zero_or_eq_succ (k.cast (Nat.sub_add_cancel hm).symm) with hk0 | ⟨j, hkj⟩
      · rw [hk0, Fin.cons_zero]
        have hk0' : k = ⟨0, hm⟩ := Fin.ext (by simpa using congrArg Fin.val hk0)
        rw [hk0']
        exact congrArg idx (Fin.ext rfl)
      · rw [hkj, Fin.cons_succ]
        have hidx_eq : Fin.cast hcast (finProdFinEquiv (j, (0 : Fin (2 - 1)))).succ = k := by
          ext; simpa [hsucc_eq j] using (congrArg Fin.val hkj).symm
        exact congrArg idx hidx_eq
    have hprod1 : ∏ j : Fin (m - 1),
        Complementarity.tensorOfMatrix (Matrix.diagonal w)
          (Fin.cons (γ₀ j) (fun l : Fin (2 - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
            Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2)).symm) =
        ∏ j : Fin (m - 1), w (γ₀ j) := Finset.prod_congr rfl fun j _ ↦ by
      rw [Complementarity.tensorOfMatrix_apply]; simp [γ₀]
    rw [hcons, hprod1]; congr 1
    rw [← (Finset.prod_coe_sort (Finset.univ.erase (⟨0, by omega⟩ : Fin m))
      (fun k ↦ w (idx k)))]
    refine Fintype.prod_equiv e1 _ _ fun j ↦ ?_
    simp only [γ₀, α, hsucc_eq j, e1, Function.comp_apply, Equiv.coe_fn_mk]
    exact congrArg (w ∘ idx) (Fin.ext (by simp))
  · intro γ _ hγne
    have ⟨j, hj⟩ : ∃ j : Fin (m - 1), γ j ≠ γ₀ j := by
      by_contra hall; push Not at hall; exact hγne (funext hall)
    have hzero : ∏ j : Fin (m - 1),
        Complementarity.tensorOfMatrix (Matrix.diagonal w)
          (Fin.cons (γ j) (fun l : Fin (2 - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
            Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2)).symm) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [Complementarity.tensorOfMatrix_apply]
      simp [γ₀, hj]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ γ₀) h

/-- Off-diagonal norm row sum of `A.scaleTail w` over a normed field. -/
theorem offDiagRowNormSum_scaleTail {𝕜 : Type*} [NormedField 𝕜] (hm : 0 < m)
    (A : CubicTensor m n 𝕜) (w : Fin n → 𝕜) (i : Fin n) :
    (A.scaleTail w).offDiagRowNormSum i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
        ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖w (idx k)‖
      else 0 := by
  rw [offDiagRowNormSum_apply_of_pos hm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs
  · rw [scaleTail_apply_of_pos hm, norm_mul, norm_prod]
  · rfl

/-- Over `ℝ`, tail diagonal scaling multiplies each off-diagonal summand by
`∏_{k ≠ 0} |w (idx k)|`. -/
theorem offDiagRowAbsSum_scaleTail (hm : 0 < m) (A : CubicTensor m n ℝ) (w : Fin n → ℝ)
    (i : Fin n) :
    (A.scaleTail w).offDiagRowAbsSum i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
        |A idx| * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |w (idx k)|
      else 0 := by
  rw [← offDiagRowNormSum_eq_offDiagRowAbsSum, offDiagRowNormSum_scaleTail hm]
  simp_rw [Real.norm_eq_abs]

/-- Tail scaling by a strictly positive vector preserves and reflects the P-tensor property. -/
theorem isPTensor_scaleTail_iff {A : CubicTensor m n ℝ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    (A.scaleTail w).IsPTensor ↔ A.IsPTensor := by
  constructor
  · intro hS x hx
    let y : Fin n → ℝ := fun j ↦ x j / w j
    have hy : y ≠ 0 := fun h0 ↦ hx (funext fun j ↦ by
      have hj := congrFun h0 j; exact (div_eq_zero_iff.mp hj).resolve_right (hw j).ne')
    obtain ⟨i, hi⟩ := hS y hy
    rw [vecContract_scaleTail] at hi
    have hwy : (fun j ↦ w j * y j) = x := funext fun j ↦ mul_div_cancel₀ (x j) (hw j).ne'
    rw [hwy] at hi
    have hmul : y i * A.vecContract x i = (w i)⁻¹ * (x i * A.vecContract x i) := by
      dsimp only [y]; ring
    rw [hmul] at hi
    exact ⟨i, pos_of_mul_pos_right hi (inv_pos.mpr (hw i)).le⟩
  · intro hA y hy
    let x : Fin n → ℝ := fun j ↦ w j * y j
    have hx : x ≠ 0 := fun h0 ↦ hy (funext fun j ↦
      (mul_eq_zero.mp (congrFun h0 j)).resolve_left (hw j).ne')
    obtain ⟨i, hi⟩ := hA x hx
    rw [vecContract_scaleTail]
    have hmul : y i * A.vecContract x i = (w i)⁻¹ * (x i * A.vecContract x i) := by
      dsimp only [x]; field_simp [(hw i).ne']
    exact ⟨i, by rw [hmul]; exact mul_pos (inv_pos.mpr (hw i)) hi⟩

end ScaleTail

/-! ### Section 3: M-tensors, H-tensors, and quasi-strict diagonal dominance -/

section HTensorDefs
variable {m n : ℕ}

/-- Characterization of `Hypermatrix.IsMTensor` on `CubicTensor m n ℝ` with explicit `0 ≤ s` and
`CubicTensor.identity m n`. -/
theorem isMTensor_iff_exists_nonneg_s (A : CubicTensor m n ℝ) :
    Hypermatrix.IsMTensor A ↔ ∃ (s : ℝ) (B : CubicTensor m n ℝ),
      0 ≤ s ∧ Hypermatrix.IsNonneg B ∧ Hypermatrix.spectralRadius B ≤ s ∧
        A = s • identity m n - B := by
  rw [Hypermatrix.isMTensor_iff]
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    exact ⟨s, B, (Hypermatrix.spectralRadius_nonneg B).trans hρ, hB, hρ, hEq⟩
  · rintro ⟨s, B, _, hB, hρ, hEq⟩
    exact ⟨s, B, hB, hρ, hEq⟩

/-- Characterization of `Hypermatrix.IsNonsingularMTensor` on `CubicTensor m n ℝ` with explicit
`0 < s` and `CubicTensor.identity m n`. -/
theorem isNonsingularMTensor_iff_exists_pos_s (A : CubicTensor m n ℝ) :
    Hypermatrix.IsNonsingularMTensor A ↔ ∃ (s : ℝ) (B : CubicTensor m n ℝ),
      0 < s ∧ Hypermatrix.IsNonneg B ∧ Hypermatrix.spectralRadius B < s ∧
        A = s • identity m n - B := by
  rw [Hypermatrix.isNonsingularMTensor_iff]
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    exact ⟨s, B, (Hypermatrix.spectralRadius_nonneg B).trans_lt hρ, hB, hρ, hEq⟩
  · rintro ⟨s, B, _, hB, hρ, hEq⟩
    exact ⟨s, B, hB, hρ, hEq⟩

/-- Every M-tensor (`Hypermatrix.IsMTensor`) is a `CubicTensor.IsZTensor`. -/
theorem isMTensor_isZTensor {A : CubicTensor m n ℝ} (hA : Hypermatrix.IsMTensor A) :
    A.IsZTensor :=
  (isZTensor_iff_hypermatrix A).mpr hA.isZTensor

/-- Every nonsingular M-tensor (`Hypermatrix.IsNonsingularMTensor`) is a
`CubicTensor.IsZTensor`. -/
theorem isNonsingularMTensor_isZTensor {A : CubicTensor m n ℝ}
    (hA : Hypermatrix.IsNonsingularMTensor A) : A.IsZTensor :=
  isMTensor_isZTensor hA.isMTensor

/-- Every M-tensor of order `2 ≤ m` has nonnegative diagonal entries. -/
theorem isMTensor_diag_nonneg (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hA : Hypermatrix.IsMTensor A)
    (i : Fin n) : 0 ≤ A (fun _ ↦ i) := by
  obtain ⟨s, B, _, hB, hρ, rfl⟩ := (isMTensor_iff_exists_nonneg_s A).mp hA
  have hpos : 0 < m := by omega
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, identity_apply_const hpos, mul_one, sub_nonneg]
  have hn : 0 < n := i.pos
  obtain ⟨xseq, μseq, φ, μ, x, hseq, _, hlim_μ, _, heig⟩ :=
    exists_seq_limit_perturbAllOnes_fin hm hn hB
  have hle_seq : ∀ k : ℕ, B (fun _ ↦ i) ≤ μseq k := fun k ↦ by
    obtain ⟨_, hx_pos, _, hx_eig⟩ := hseq k
    have hcon_eq := congrFun hx_eig.2 i
    rw [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcon_eq
    have hdiag_le : B (fun _ ↦ i) * xseq k i ^ (m - 1) ≤ Hypermatrix.contract B (xseq k) i := by
      rw [Hypermatrix.contract_apply_of_pos hpos]
      have hnonneg : ∀ idx : Fin m → Fin n, 0 ≤ if idx ⟨0, hpos⟩ = i then
          B idx * ∏ s ∈ Finset.univ.erase ⟨0, hpos⟩, xseq k (idx s) else 0 := fun idx ↦ by
        split_ifs
        · exact mul_nonneg (hB idx) (Finset.prod_nonneg fun s _ ↦ (hx_pos (idx s)).le)
        · exact le_rfl
      have hsingle := Finset.single_le_sum (fun idx _ ↦ hnonneg idx)
        (Finset.mem_univ (fun _ : Fin m ↦ i))
      simpa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        using hsingle
    have hmono : Hypermatrix.contract B (xseq k) i ≤
        Hypermatrix.contract (Hypermatrix.perturbAllOnes B (((k : ℝ) + 1)⁻¹)) (xseq k) i :=
      Hypermatrix.contract_mono (fun idx ↦ by
        rw [Hypermatrix.perturbAllOnes_apply]
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]) (fun j ↦ (hx_pos j).le) i
    have hpow_pos : 0 < xseq k i ^ (m - 1) := pow_pos (hx_pos i) _
    exact le_of_mul_le_mul_right ((hdiag_le.trans hmono).trans_eq hcon_eq) hpow_pos
  have hB_le_μ : B (fun _ ↦ i) ≤ μ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_μ fun j ↦ hle_seq (φ j)
  have hμ_le_ρ : μ ≤ Hypermatrix.spectralRadius B :=
    (le_abs_self μ).trans (Hypermatrix.abs_le_spectralRadius (by omega) heig.isEigenvalue)
  exact hB_le_μ.trans (hμ_le_ρ.trans hρ)

/-- A tensor `A : CubicTensor m n R` is an **H-tensor** if `A.comparisonTensor` is an M-tensor
(`Hypermatrix.IsMTensor`). -/
def IsHTensor {R : Type*} [Norm R] (A : CubicTensor m n R) : Prop :=
  Hypermatrix.IsMTensor A.comparisonTensor

/-- Definitional expansion of `CubicTensor.IsHTensor`. -/
theorem isHTensor_def {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsHTensor = Hypermatrix.IsMTensor A.comparisonTensor := rfl

/-- Characterization of `CubicTensor.IsHTensor`. -/
@[simp, grind =] theorem isHTensor_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsHTensor ↔ Hypermatrix.IsMTensor A.comparisonTensor := Iff.rfl

/-- A tensor `A : CubicTensor m n R` is a **nonsingular H-tensor** if `A.comparisonTensor` is a
nonsingular M-tensor (`Hypermatrix.IsNonsingularMTensor`). -/
def IsNonsingularHTensor {R : Type*} [Norm R] (A : CubicTensor m n R) : Prop :=
  Hypermatrix.IsNonsingularMTensor A.comparisonTensor

/-- Definitional expansion of `CubicTensor.IsNonsingularHTensor`. -/
theorem isNonsingularHTensor_def {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNonsingularHTensor = Hypermatrix.IsNonsingularMTensor A.comparisonTensor := rfl

/-- Characterization of `CubicTensor.IsNonsingularHTensor`. -/
@[simp, grind =] theorem isNonsingularHTensor_iff {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsNonsingularHTensor ↔ Hypermatrix.IsNonsingularMTensor A.comparisonTensor := Iff.rfl

/-- Every nonsingular H-tensor is an H-tensor. -/
theorem IsNonsingularHTensor.isHTensor {R : Type*} [Norm R] {A : CubicTensor m n R}
    (hA : A.IsNonsingularHTensor) : A.IsHTensor := hA.isMTensor

/-- Every M-tensor of order `2 ≤ m` is an H-tensor. -/
theorem isMTensor_isHTensor (hm : 2 ≤ m) {A : CubicTensor m n ℝ} (hA : Hypermatrix.IsMTensor A) :
    A.IsHTensor := by
  rw [isHTensor_iff, comparisonTensor_eq_self_of_isZTensor (by omega) (isMTensor_isZTensor hA)
    (isMTensor_diag_nonneg hm hA)]
  exact hA

/-- Every nonsingular M-tensor of order `2 ≤ m` is a nonsingular H-tensor. -/
theorem isNonsingularMTensor_isNonsingularHTensor (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : Hypermatrix.IsNonsingularMTensor A) : A.IsNonsingularHTensor := by
  rw [isNonsingularHTensor_iff, comparisonTensor_eq_self_of_isZTensor (by omega)
    (isNonsingularMTensor_isZTensor hA) (isMTensor_diag_nonneg hm hA.isMTensor)]
  exact hA

/-- A tensor `A : CubicTensor m n R` is **quasi-strictly diagonally dominant** if there exists a
strictly positive diagonal scaling vector `w : Fin n → ℝ` such that
`(A.comparisonTensor.scaleTail w).IsStrictlyDiagDominant`. -/
def IsQuasiStrictlyDiagDominant {R : Type*} [Norm R] (A : CubicTensor m n R) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (A.comparisonTensor.scaleTail w).IsStrictlyDiagDominant

/-- Definitional expansion of `CubicTensor.IsQuasiStrictlyDiagDominant`. -/
theorem isQuasiStrictlyDiagDominant_def {R : Type*} [Norm R] (A : CubicTensor m n R) :
    A.IsQuasiStrictlyDiagDominant =
      (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (A.comparisonTensor.scaleTail w).IsStrictlyDiagDominant) :=
  rfl

/-- Characterization of `CubicTensor.IsQuasiStrictlyDiagDominant`. -/
@[simp, grind =] theorem isQuasiStrictlyDiagDominant_iff {R : Type*} [Norm R]
    (A : CubicTensor m n R) :
    A.IsQuasiStrictlyDiagDominant ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (A.comparisonTensor.scaleTail w).IsStrictlyDiagDominant :=
  Iff.rfl

/-- Explicit sum characterization of `IsQuasiStrictlyDiagDominant` when `0 < m`. -/
theorem isQuasiStrictlyDiagDominant_iff_of_pos {R : Type*} [SeminormedAddCommGroup R]
    (hm : 0 < m) (A : CubicTensor m n R) :
    A.IsQuasiStrictlyDiagDominant ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ i : Fin n,
        (∑ idx : Fin m → Fin n,
          if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
            ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k)
          else 0) < ‖A (fun _ ↦ i)‖ * w i ^ (m - 1) := by
  rw [isQuasiStrictlyDiagDominant_iff]
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ ?_
  rw [isStrictlyDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [offDiagRowAbsSum_scaleTail hm, scaleTail_apply_const hm, comparisonTensor_apply_const]
  have hsum :
      (∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
          |A.comparisonTensor idx| * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, |w (idx k)|
        else 0) =
      ∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i then
          ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, w (idx k)
        else 0 := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h
    · obtain ⟨j, k, hjk⟩ := exists_ne_pair_of_ne_const hm h.1 h.2
      rw [comparisonTensor_apply_of_ne A hjk, abs_neg, abs_of_nonneg (norm_nonneg _)]
      congr 1
      exact Finset.prod_congr rfl fun s _ ↦ abs_of_pos (hw _)
    · rfl
  rw [hsum]

end HTensorDefs

section QuasiSDDEquivalence
variable {m n : ℕ}

private lemma scaleTail_comparisonTensor_diag_dom_iff {R : Type*} [SeminormedAddCommGroup R]
    (hm : 0 < m) (A : CubicTensor m n R) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    (A.comparisonTensor.scaleTail w).IsStrictlyDiagDominant ↔
      ∀ i : Fin n, 0 < Hypermatrix.contract A.comparisonTensor w i := by
  rw [isStrictlyDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  have hcontract_eq : Hypermatrix.contract A.comparisonTensor w i =
      (A.comparisonTensor.scaleTail w) (fun _ ↦ i) -
        (A.comparisonTensor.scaleTail w).offDiagRowAbsSum i := by
    rw [Hypermatrix.contract_apply_of_pos hm, scaleTail_apply_const hm,
      comparisonTensor_apply_const, offDiagRowAbsSum_scaleTail hm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
    simp only [↓reduceIte, comparisonTensor_apply_const,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, ne_eq, not_true_eq_false, and_false, neg_zero, zero_add]
    congr 1; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hne : idx ≠ fun _ ↦ i := Finset.ne_of_mem_erase hidx
    by_cases h0 : idx ⟨0, hm⟩ = i
    · obtain ⟨j, k, hjk⟩ := exists_ne_pair_of_ne_const hm h0 hne
      have hcond : idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i := ⟨h0, hne⟩
      have hprod : (∏ s ∈ Finset.univ.erase ⟨0, hm⟩, |w (idx s)|) =
          ∏ s ∈ Finset.univ.erase ⟨0, hm⟩, w (idx s) :=
        Finset.prod_congr rfl fun s _ ↦ abs_of_pos (hw _)
      split_ifs
      rw [comparisonTensor_apply_of_ne A hjk, abs_neg, abs_of_nonneg (norm_nonneg _), neg_mul,
        hprod]
    · simp [h0]
  rw [hcontract_eq, sub_pos]

/-- Explicit `isQuasiStrictlyDiagDominant_iff_of_pos` cleanly expressed via `contract`. -/
theorem isQuasiStrictlyDiagDominant_iff_contract_pos {R : Type*} [SeminormedAddCommGroup R]
    (hm : 0 < m) (A : CubicTensor m n R) :
    A.IsQuasiStrictlyDiagDominant ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < Hypermatrix.contract A.comparisonTensor w i := by
  rw [isQuasiStrictlyDiagDominant_iff]
  refine exists_congr fun w ↦ ⟨fun ⟨hw, hsdd⟩ ↦ ⟨hw,
    (scaleTail_comparisonTensor_diag_dom_iff hm A hw).mp hsdd⟩,
    fun ⟨hw, hcon⟩ ↦ ⟨hw, (scaleTail_comparisonTensor_diag_dom_iff hm A hw).mpr hcon⟩⟩

/-- Explicit `RCLike` formulation of `IsQuasiStrictlyDiagDominant` (`w` embeds as scalar
`fun i ↦ (w i : 𝕜)`). -/
theorem isQuasiStrictlyDiagDominant_iff_exists_scaleTail_rclike {𝕜 : Type*} [RCLike 𝕜]
    (hm : 0 < m) (A : CubicTensor m n 𝕜) :
    A.IsQuasiStrictlyDiagDominant ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
        (A.scaleTail fun i ↦ (w i : 𝕜)).IsNormStrictlyDiagDominant := by
  rw [isQuasiStrictlyDiagDominant_iff_of_pos hm]
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ forall_congr' fun i ↦ ?_
  rw [offDiagRowNormSum_scaleTail hm, scaleTail_apply_const hm, norm_mul, norm_pow]
  have hnorm : ∀ j, ‖(w j : 𝕜)‖ = w j := fun j ↦ RCLike.norm_of_nonneg (hw j).le
  simp only [hnorm]

/-- Every norm strictly diagonally dominant tensor of positive order is quasi-strictly diagonally
dominant. -/
theorem IsNormStrictlyDiagDominant.isQuasiStrictlyDiagDominant {R : Type*}
    [SeminormedAddCommGroup R] (hm : 0 < m) {A : CubicTensor m n R}
    (hA : A.IsNormStrictlyDiagDominant) : A.IsQuasiStrictlyDiagDominant := by
  rw [isQuasiStrictlyDiagDominant_iff_of_pos hm]
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
  simpa [offDiagRowNormSum_apply_of_pos hm] using hA i

private lemma contract_identity_apply {m n : ℕ} (hm : 0 < m) (w : Fin n → ℝ) (i : Fin n) :
    Hypermatrix.contract (identity m n : CubicTensor m n ℝ) w i = w i ^ (m - 1) := by
  rw [← vecContract_eq_contract, identity_def, vecContract_diagonal hm, one_mul]

/-- A cubic tensor of order `2 ≤ m` is a nonsingular H-tensor if and only if it is
quasi-strictly diagonally dominant (Ding–Qi–Wei 2013). -/
theorem isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant {R : Type*}
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) (A : CubicTensor m n R) :
    A.IsNonsingularHTensor ↔ A.IsQuasiStrictlyDiagDominant := by
  have hpos : 0 < m := by omega
  rw [isNonsingularHTensor_iff, isNonsingularMTensor_iff_exists_pos_s,
    isQuasiStrictlyDiagDominant_iff_contract_pos hpos]
  constructor
  · rintro ⟨s, B, hs, hB, hρ, hEq⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨finZeroElim, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨xseq, μseq, φ, μ, x, hseq, _, hlim_μ, _, heig⟩ :=
        exists_seq_limit_perturbAllOnes_fin hm hn hB
      have hμ_le_ρ : μ ≤ Hypermatrix.spectralRadius B :=
        (le_abs_self μ).trans (Hypermatrix.abs_le_spectralRadius (by omega) heig.isEigenvalue)
      have hμ_lt_s : μ < s := hμ_le_ρ.trans_lt hρ
      have hev : ∀ᶠ j in atTop, μseq (φ j) < s := hlim_μ.eventually (gt_mem_nhds hμ_lt_s)
      obtain ⟨j, hj⟩ := hev.exists
      let k : ℕ := φ j
      obtain ⟨_, hw_pos, _, hk_eig⟩ := hseq k
      refine ⟨xseq k, hw_pos, fun i ↦ ?_⟩
      have hcon_eq : Hypermatrix.contract A.comparisonTensor (xseq k) i =
          s * xseq k i ^ (m - 1) - Hypermatrix.contract B (xseq k) i := by
        rw [hEq, Hypermatrix.contract_sub, Hypermatrix.contract_smul_left]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [contract_identity_apply hpos]
      have hB_le : Hypermatrix.contract B (xseq k) i ≤
          Hypermatrix.contract (Hypermatrix.perturbAllOnes B (((k : ℝ) + 1)⁻¹)) (xseq k) i :=
        Hypermatrix.contract_mono (fun idx ↦ by
          rw [Hypermatrix.perturbAllOnes_apply]
          linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]) (fun r ↦ (hw_pos r).le) i
      have hk_row :
          Hypermatrix.contract (Hypermatrix.perturbAllOnes B (((k : ℝ) + 1)⁻¹)) (xseq k) i =
            μseq k * xseq k i ^ (m - 1) := by
        simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun hk_eig.2 i
      have hpow_pos : 0 < xseq k i ^ (m - 1) := pow_pos (hw_pos i) _
      rw [hcon_eq, sub_pos]
      exact (hB_le.trans_eq hk_row).trans_lt (mul_lt_mul_of_pos_right hj hpow_pos)
  · rintro ⟨w, hw_pos, hw_con⟩
    let s : ℝ := 1 + ∑ i : Fin n, ‖A (fun _ ↦ i)‖
    have hs_pos : 0 < s := by
      have hsum : 0 ≤ ∑ i : Fin n, ‖A (fun _ ↦ i)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
    have hs_gt : ∀ i : Fin n, A.comparisonTensor (fun _ ↦ i) < s := fun i ↦ by
      rw [comparisonTensor_apply_const]
      have hsingle : ‖A (fun _ ↦ i)‖ ≤ ∑ j : Fin n, ‖A (fun _ ↦ j)‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖A (fun _ ↦ j)‖) (fun j _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      linarith
    let B : CubicTensor m n ℝ := s • identity m n - A.comparisonTensor
    have hB_nonneg : Hypermatrix.IsNonneg B := fun idx ↦ by
      dsimp only [B]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
      by_cases hne : ∃ j k : Fin m, idx j ≠ idx k
      · rcases hne with ⟨j, k, hjk⟩
        rw [identity_apply_of_ne hjk, mul_zero]
        exact A.comparisonTensor_isZTensor idx ⟨j, k, hjk⟩
      · push Not at hne
        have hconst : idx = fun _ ↦ idx ⟨0, hpos⟩ := funext fun k ↦ hne k ⟨0, hpos⟩
        rw [hconst, identity_apply_const hpos, mul_one]; exact (hs_gt _).le
    have hEq : A.comparisonTensor = s • identity m n - B := by simp [B]
    refine ⟨s, B, hs_pos, hB_nonneg, ?_, hEq⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hspec :
          { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex B) μ ∧
            t = ‖μ‖ } = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro μ ⟨z, hz, _⟩ _; exact hz (funext fun i ↦ Fin.elim0 i)
      rw [Hypermatrix.spectralRadius_def, hspec, Real.sSup_empty]
      exact hs_pos
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨x, hx_sph, hx_eig⟩ :=
        Hypermatrix.exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hm hB_nonneg
      obtain ⟨i₀, -, himax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ x j / w j)
        Finset.univ_nonempty
      let c : ℝ := x i₀ / w i₀
      have hc_pos : 0 < c := by
        obtain ⟨j₀, hj₀⟩ := exists_coord_pos_of_mem_unitSphereNonneg hpos hx_sph
        exact lt_of_lt_of_le (div_pos hj₀ (hw_pos j₀)) (himax j₀ (Finset.mem_univ j₀))
      have hle_cw : ∀ j : Fin n, x j ≤ (c • w) j := fun j ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using
          (div_le_iff₀ (hw_pos j)).mp (himax j (Finset.mem_univ j))
      have hxi₀_eq : x i₀ = c * w i₀ := (div_mul_cancel₀ (x i₀) (hw_pos i₀).ne').symm
      have hx_le_cw_con : Hypermatrix.contract B x i₀ ≤ Hypermatrix.contract B (c • w) i₀ := by
        rw [Hypermatrix.contract_apply_of_pos hpos, Hypermatrix.contract_apply_of_pos hpos]
        refine Finset.sum_le_sum fun idx _ ↦ ?_; split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (hB_nonneg idx)
          exact Finset.prod_le_prod₀ (fun k _ ↦ hx_sph.1 (idx k)) fun k _ ↦ hle_cw (idx k)
        · exact le_rfl
      have hB_scale :
          Hypermatrix.contract B (c • w) i₀ = c ^ (m - 1) * Hypermatrix.contract B w i₀ := by
        rw [Hypermatrix.contract_smul_right (by omega : 1 ≤ m), Pi.smul_apply, smul_eq_mul]
      have hBw_lt : Hypermatrix.contract B w i₀ < s * w i₀ ^ (m - 1) := by
        have hcon_eq : Hypermatrix.contract A.comparisonTensor w i₀ =
            s * w i₀ ^ (m - 1) - Hypermatrix.contract B w i₀ := by
          rw [hEq, Hypermatrix.contract_sub, Hypermatrix.contract_smul_left]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [contract_identity_apply hpos]
        linarith [hw_con i₀]
      have hx_eig_i₀ : Hypermatrix.spectralRadius B * (c * w i₀) ^ (m - 1) =
          Hypermatrix.contract B x i₀ := by
        rw [← hxi₀_eq]
        simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using
          (congrFun hx_eig.2 i₀).symm
      have hpow_cw_pos : 0 < (c * w i₀) ^ (m - 1) := pow_pos (mul_pos hc_pos (hw_pos i₀)) _
      have hpow_c_pos : 0 < c ^ (m - 1) := pow_pos hc_pos _
      have hstrict :
          Hypermatrix.spectralRadius B * (c * w i₀) ^ (m - 1) < s * (c * w i₀) ^ (m - 1) := by
        calc Hypermatrix.spectralRadius B * (c * w i₀) ^ (m - 1)
            = Hypermatrix.contract B x i₀ := hx_eig_i₀
          _ ≤ Hypermatrix.contract B (c • w) i₀ := hx_le_cw_con
          _ = c ^ (m - 1) * Hypermatrix.contract B w i₀ := hB_scale
          _ < c ^ (m - 1) * (s * w i₀ ^ (m - 1)) := mul_lt_mul_of_pos_left hBw_lt hpow_c_pos
          _ = s * (c * w i₀) ^ (m - 1) := by rw [mul_pow]; ring
      exact lt_of_mul_lt_mul_right hstrict hpow_cw_pos.le

/-- Every norm strictly diagonally dominant tensor of order `2 ≤ m` is a nonsingular H-tensor. -/
theorem IsNormStrictlyDiagDominant.isNonsingularHTensor {R : Type*} [SeminormedAddCommGroup R]
    (hm : 2 ≤ m) {A : CubicTensor m n R} (hA : A.IsNormStrictlyDiagDominant) :
    A.IsNonsingularHTensor :=
  (isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm A).mpr
    (hA.isQuasiStrictlyDiagDominant (by omega))

/-- For real Z-tensors with nonnegative diagonal entries and order `2 ≤ m`, nonsingular M-tensor
coincides with quasi-strict diagonal dominance. -/
theorem IsZTensor.isNonsingularMTensor_iff_isQuasiStrictlyDiagDominant (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) (hdiag : ∀ i, 0 ≤ A (fun _ ↦ i)) :
    Hypermatrix.IsNonsingularMTensor A ↔ A.IsQuasiStrictlyDiagDominant := by
  rw [← isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm, isNonsingularHTensor_iff,
    comparisonTensor_eq_self_of_isZTensor (by omega) hZ hdiag]

/-- For order `m = 2`, `CubicTensor.IsNonsingularHTensor` coincides with `Matrix.IsHMatrix`. -/
theorem isNonsingularHTensor_two_iff_isHMatrix {R : Type*} [SeminormedAddCommGroup R]
    (A : CubicTensor 2 n R) : A.IsNonsingularHTensor ↔ A.toMatrix.IsHMatrix := by
  rw [isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant (le_refl 2),
    isQuasiStrictlyDiagDominant_iff_of_pos (by decide : 0 < 2),
    Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum :
      (∑ idx : Fin 2 → Fin n, if idx ⟨0, by decide⟩ = i ∧ idx ≠ fun _ ↦ i then
        ‖A idx‖ * ∏ k ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 2), w (idx k) else 0) =
      ∑ j ∈ Finset.univ.erase i, ‖A.toMatrix i j‖ * w j := by
    let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
      { toFun := fun idx ↦ (idx 0, idx 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have he (a b : Fin n) : e.symm (a, b) = ![a, b] := rfl
    have hcond (a b : Fin n) : ((![a, b] : Fin 2 → Fin n) 0 = i ∧ ![a, b] ≠ fun _ ↦ i) ↔
        (a = i ∧ b ≠ i) := by
      constructor
      · rintro ⟨rfl, hne⟩; refine ⟨rfl, fun hb ↦ hne (funext fun k ↦ ?_)⟩
        fin_cases k
        · exact rfl
        · exact hb
      · rintro ⟨rfl, hne⟩; exact ⟨rfl, fun h ↦ hne (by simpa using congrFun h 1)⟩
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    simp_rw [he, h0, hcond, herase, Finset.prod_singleton]
    rw [Finset.sum_eq_single i]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by
        simp [Finset.ne_of_mem_erase hb, toMatrix_apply]
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hconst : (fun _ : Fin 2 ↦ i) = ![i, i] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hsum, hconst, toMatrix_apply]; simp

end QuasiSDDEquivalence

/-! ### Section 4: Even-order positivity and TCP solubility -/

section PositivityAndTCP
variable {m n : ℕ}

/-- Every nonsingular H-tensor has strictly positive diagonal norms when `2 ≤ m`. -/
theorem IsNonsingularHTensor.norm_diag_pos {R : Type*} [SeminormedAddCommGroup R] (hm : 2 ≤ m)
    {A : CubicTensor m n R} (hA : A.IsNonsingularHTensor) (i : Fin n) :
    0 < ‖A (fun _ ↦ i)‖ := by
  obtain ⟨w, hw, hsdd⟩ := (isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm A).mp hA
  have hdiag : 0 < (A.comparisonTensor.scaleTail w) (fun _ ↦ i) := hsdd.diag_pos i
  rw [scaleTail_apply_const (by omega), comparisonTensor_apply_const] at hdiag
  exact pos_of_mul_pos_left hdiag (pow_nonneg (hw i).le _)

/-- Every nonsingular M-tensor of order `2 ≤ m` has strictly positive diagonal entries. -/
theorem isNonsingularMTensor_diag_pos (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : Hypermatrix.IsNonsingularMTensor A) (i : Fin n) : 0 < A (fun _ ↦ i) :=
  lt_of_le_of_ne (isMTensor_diag_nonneg hm hA.isMTensor i) fun h0 ↦ by
    have hpos := (isNonsingularMTensor_isNonsingularHTensor hm hA).norm_diag_pos hm i
    rw [← h0, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- Even-order (`2 ≤ m`) nonsingular H-tensors with strictly positive diagonal entries are
P-tensors (Ding–Qi–Wei 2018; Deb–Das 2022). -/
theorem IsNonsingularHTensor.isPTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNonsingularHTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i)) : A.IsPTensor := by
  have hpos : 0 < m := by omega
  obtain ⟨w, hw, hsdd⟩ := (isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant hm A).mp hA
  have hsdd_A : (A.scaleTail w).IsStrictlyDiagDominant := by
    rw [isStrictlyDiagDominant_iff]; intro i
    have hsi := hsdd i
    rw [offDiagRowAbsSum_scaleTail hpos, scaleTail_apply_const hpos,
      comparisonTensor_apply_const, Real.norm_eq_abs, abs_of_pos (hdiag i)] at hsi
    rw [offDiagRowAbsSum_scaleTail hpos, scaleTail_apply_const hpos]
    refine lt_of_eq_of_lt ?_ hsi
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h
    · obtain ⟨j, k, hjk⟩ := exists_ne_pair_of_ne_const hpos h.1 h.2
      rw [comparisonTensor_apply_of_ne A hjk, Real.norm_eq_abs, abs_neg, abs_abs]
    · rfl
  exact (isPTensor_scaleTail_iff hw).mp (hsdd_A.isPTensor he hpos)

/-- Every even-order (`2 ≤ m`) nonsingular M-tensor is a P-tensor. -/
theorem isNonsingularMTensor_isPTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : Hypermatrix.IsNonsingularMTensor A) : A.IsPTensor :=
  (isNonsingularMTensor_isNonsingularHTensor hm hA).isPTensor he hm
    (isNonsingularMTensor_diag_pos hm hA)

/-- Every even-order (`2 ≤ m`) nonsingular H-tensor with strictly positive diagonal entries yields a
nonempty compact solution set `Complementarity.tcpSolutionSet A q` for every `q : Fin n → ℝ`. -/
theorem IsNonsingularHTensor.nonempty_and_isCompact_tcpSolutionSet (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsNonsingularHTensor) (hdiag : ∀ i, 0 < A (fun _ ↦ i))
    (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) :=
  (hA.isPTensor he hm hdiag).nonempty_and_isCompact_tcpSolutionSet hm q

end PositivityAndTCP

/-! ### Section 5: Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Order-2 non-diagonally-dominant real tensor `[[2, 3], [-1, 2]]` on `Fin 2`: a nonsingular
H-tensor that is not diagonally dominant and not a Z-tensor. -/
def nonDiagDomHTensor2 : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![2, 3], ![-1, 2]])

/-- Definitional expansion of `CubicTensor.nonDiagDomHTensor2`. -/
theorem nonDiagDomHTensor2_def :
    nonDiagDomHTensor2 = ofMatrix (Matrix.of ![![2, 3], ![-1, 2]]) := rfl

@[simp, grind =] theorem nonDiagDomHTensor2_apply (idx : Fin 2 → Fin 2) :
    nonDiagDomHTensor2 idx = (![![(2 : ℝ), 3], ![-1, 2]]) (idx 0) (idx 1) := rfl

/-- `nonDiagDomHTensor2` is a nonsingular H-tensor, a P-tensor, not norm diagonally dominant, and
not a Z-tensor. -/
theorem nonDiagDomHTensor2_properties :
    nonDiagDomHTensor2.IsNonsingularHTensor ∧ nonDiagDomHTensor2.IsPTensor ∧
      ¬ nonDiagDomHTensor2.IsNormDiagDominant ∧ ¬ nonDiagDomHTensor2.IsZTensor := by
  have hH : nonDiagDomHTensor2.IsNonsingularHTensor := by
    rw [isNonsingularHTensor_two_iff_isHMatrix, Matrix.isHMatrix_finTwo_iff]
    norm_num [nonDiagDomHTensor2_def, toMatrix_ofMatrix]
  have hP : nonDiagDomHTensor2.IsPTensor :=
    hH.isPTensor (by decide) (le_refl 2) fun i ↦ by fin_cases i <;> norm_num
  have hnotDD : ¬ nonDiagDomHTensor2.IsNormDiagDominant := fun h ↦ by
    have h0 := (isNormDiagDominant_two_iff _).mp h 0
    rw [Matrix.offDiagRowSum_def,
      show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton] at h0
    norm_num [nonDiagDomHTensor2_def, toMatrix_ofMatrix] at h0
  have hnotZ : ¬ nonDiagDomHTensor2.IsZTensor := fun h ↦ by
    have h01 := h ![0, 1] ⟨0, 1, by decide⟩; norm_num at h01
  exact ⟨hH, hP, hnotDD, hnotZ⟩

/-- Order-4 non-symmetric nonsingular M-tensor on `Fin 2` with `T (0,0,0,0) = 1`,
`T (0,1,1,1) = -2`, `T (1,0,0,0) = -1/16`, `T (1,1,1,1) = 1` (witnessed by `w = ![2, 1]`). -/
noncomputable def nonDiagDomMTensor4 : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if ∀ k, idx k = 0 then 1
    else if ∀ k, idx k = 1 then 1
    else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then -2
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then -(1 / 16 : ℝ)
    else 0

/-- Definitional expansion of `CubicTensor.nonDiagDomMTensor4`. -/
theorem nonDiagDomMTensor4_def :
    nonDiagDomMTensor4 = fun idx : Fin 4 → Fin 2 ↦
      if ∀ k, idx k = 0 then 1
      else if ∀ k, idx k = 1 then 1
      else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then -2
      else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then -(1 / 16 : ℝ)
      else 0 := rfl

@[simp, grind =] theorem nonDiagDomMTensor4_apply (idx : Fin 4 → Fin 2) :
    nonDiagDomMTensor4 idx =
      if ∀ k, idx k = 0 then 1
      else if ∀ k, idx k = 1 then 1
      else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then -2
      else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then -(1 / 16 : ℝ)
      else 0 := rfl

/-- `nonDiagDomMTensor4` is a nonsingular M-tensor, nonsingular H-tensor, Z-tensor, and P-tensor,
yet is neither diagonally dominant nor symmetric. -/
theorem nonDiagDomMTensor4_properties :
    Hypermatrix.IsNonsingularMTensor nonDiagDomMTensor4 ∧
      nonDiagDomMTensor4.IsNonsingularHTensor ∧ nonDiagDomMTensor4.IsZTensor ∧
      nonDiagDomMTensor4.IsPTensor ∧ ¬ nonDiagDomMTensor4.IsDiagDominant ∧
      ¬ nonDiagDomMTensor4.IsSymmetric := by
  have hZ : nonDiagDomMTensor4.IsZTensor := by
    rw [isZTensor_iff]; intro idx j k hjk
    have hnot0 : ¬ ∀ l, idx l = 0 := fun h ↦ hjk ((h j).trans (h k).symm)
    have hnot1 : ¬ ∀ l, idx l = 1 := fun h ↦ hjk ((h j).trans (h k).symm)
    simp only [nonDiagDomMTensor4_apply, hnot0, hnot1, ↓reduceIte]
    split_ifs <;> norm_num
  have hdiag : ∀ i, 0 ≤ nonDiagDomMTensor4 (fun _ ↦ i) := fun i ↦ by
    fin_cases i <;> simp [nonDiagDomMTensor4_apply]
  have hq : nonDiagDomMTensor4.IsQuasiStrictlyDiagDominant := by
    rw [isQuasiStrictlyDiagDominant_iff_of_pos (by decide : 0 < 4)]
    refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    have hprod_fin4 (a b c d : Fin 2) :
        ∏ k ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 4),
            (![(2 : ℝ), 1] : Fin 2 → ℝ) ((![a, b, c, d] : Fin 4 → Fin 2) k) =
          ![(2 : ℝ), 1] b * ![(2 : ℝ), 1] c * ![(2 : ℝ), 1] d := by
      have herase : Finset.univ.erase (⟨0, by decide⟩ : Fin 4) = {1, 2, 3} := by decide
      rw [herase]; norm_num [Finset.prod_insert]; ring
    have heq0 :
        (∑ idx : Fin 4 → Fin 2,
          if idx ⟨0, by decide⟩ = i ∧ idx ≠ fun _ ↦ i then
            ‖nonDiagDomMTensor4 idx‖ *
              ∏ k ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 4),
                (![(2 : ℝ), 1] : Fin 2 → ℝ) (idx k)
          else 0) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          if a = i ∧ ![a, b, c, d] ≠ fun _ ↦ i then
            |nonDiagDomMTensor4 ![a, b, c, d]| *
              (![(2 : ℝ), 1] b * ![(2 : ℝ), 1] c * ![(2 : ℝ), 1] d)
          else 0 := by
      let e : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
        { toFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
          invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
          left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e.symm]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      change (if ![a, b, c, d] ⟨0, by decide⟩ = i ∧ ![a, b, c, d] ≠ fun _ ↦ i then
          ‖nonDiagDomMTensor4 ![a, b, c, d]‖ *
            ∏ k ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 4),
              (![(2 : ℝ), 1] : Fin 2 → ℝ) ((![a, b, c, d]) k)
        else 0) = _
      have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      simp_rw [hprod_fin4, Real.norm_eq_abs, h0]; rfl
    rw [heq0]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
    · simp only [Fin.sum_univ_two]
      norm_num [nonDiagDomMTensor4_apply, funext_iff, Fin.forall_fin_succ, h01, h10]
  have hM : Hypermatrix.IsNonsingularMTensor nonDiagDomMTensor4 :=
    (hZ.isNonsingularMTensor_iff_isQuasiStrictlyDiagDominant (by decide : 2 ≤ 4) hdiag).mpr hq
  have hH : nonDiagDomMTensor4.IsNonsingularHTensor :=
    isNonsingularMTensor_isNonsingularHTensor (by decide) hM
  have hP : nonDiagDomMTensor4.IsPTensor :=
    isNonsingularMTensor_isPTensor (by decide) (by decide) hM
  have hnotDD : ¬ nonDiagDomMTensor4.IsDiagDominant := fun h ↦ by
    have h0 := h 0
    have hsingle : |nonDiagDomMTensor4 ![0, 1, 1, 1]| ≤ nonDiagDomMTensor4.offDiagRowAbsSum 0 := by
      rw [offDiagRowAbsSum_apply_of_pos (by decide : 0 < 4)]
      refine Finset.single_le_sum (f := fun idx : Fin 4 → Fin 2 ↦
          if idx 0 = 0 ∧ idx ≠ fun _ ↦ 0 then |nonDiagDomMTensor4 idx| else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ![0, 1, 1, 1]) |>.trans_eq' ?_
      simp [show (![0, 1, 1, 1] : Fin 4 → Fin 2) ≠ fun _ ↦ 0 by
        intro h'; simpa using congrFun h' 1]
    have hdiag0 : nonDiagDomMTensor4 (fun _ ↦ 0) = 1 := by simp [nonDiagDomMTensor4_apply]
    have hoff0 : |nonDiagDomMTensor4 ![0, 1, 1, 1]| = 2 := by
      simp [nonDiagDomMTensor4_apply, Fin.forall_fin_succ]
    linarith
  have hnotSym : ¬ nonDiagDomMTensor4.IsSymmetric := fun h ↦ by
    have h01 := h (Equiv.swap (0 : Fin 4) 1) ![0, 1, 1, 1]
    have hcomp : (![0, 1, 1, 1] : Fin 4 → Fin 2) ∘ Equiv.swap (0 : Fin 4) 1 = ![1, 0, 1, 1] :=
      funext fun k ↦ by fin_cases k <;> rfl
    rw [hcomp] at h01
    simp [nonDiagDomMTensor4_apply, Fin.forall_fin_succ] at h01
  exact ⟨hM, hH, hZ, hP, hnotDD, hnotSym⟩

/-- Negative sharpness witness: `-identity 4 2` is an even-order nonsingular H-tensor, yet is
not a P-tensor because its diagonal entries are `-1 < 0`. -/
theorem not_isPTensor_neg_identity_four :
    (-identity 4 2 : CubicTensor 4 2 ℝ).IsNonsingularHTensor ∧
      ¬ (-identity 4 2 : CubicTensor 4 2 ℝ).IsPTensor := by
  have hDD : (-identity 4 2 : CubicTensor 4 2 ℝ).IsNormStrictlyDiagDominant := fun i ↦ by
    have hoff : (-identity 4 2 : CubicTensor 4 2 ℝ).offDiagRowNormSum i = 0 := by
      rw [offDiagRowNormSum_apply_of_pos (by decide : 0 < 4)]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      split_ifs with h
      · obtain ⟨j, k, hjk⟩ := exists_ne_pair_of_ne_const (by decide : 0 < 4) h.1 h.2
        rw [Pi.neg_apply, identity_apply_of_ne hjk, neg_zero, norm_zero]
      · rfl
    rw [hoff]; simp
  have hnotP : ¬ (-identity 4 2 : CubicTensor 4 2 ℝ).IsPTensor := fun hP ↦ by
    have h0 := hP.diag_pos (by decide : 0 < 4) 0
    simp at h0; linarith
  exact ⟨hDD.isNonsingularHTensor (by decide), hnotP⟩

end Witnesses

end CubicTensor
