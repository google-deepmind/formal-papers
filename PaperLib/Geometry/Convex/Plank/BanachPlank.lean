module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.Plank.TarskiBang
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Keith Ball's Real Banach Plank Theorems, Symmetric Convex Bodies, and Multiple Hahn–Banach

Matrix-scaling, real Banach-space plank covering, centrally symmetric convex body plank covering,
and multiple Hahn–Banach theorems following Keith Ball (1991).

## Main declarations

- `Matrix.sum_mul_diag_sq_div_le_trace`, `Matrix.sum_mul_diag_sq_le_card`: PSD diagonal-trace.
- `Matrix.exists_pos_weights_orthogonal_posSemidef_diag_eq`,
  `Matrix.exists_pos_weights_orthogonal_posSemidef_diag_one`: PSD diagonal scaling.
- `Matrix.exists_weighted_l2_le_abs_sub_ge`, `Matrix.exists_l1_le_one_abs_sub_ge`: matrix plank.
- `NormedSpace.exists_mem_closedBall_abs_sub_ge_of_finiteDimensional`,
  `NormedSpace.exists_mem_closedBall_abs_sub_gt_of_sum_lt_one`,
  `NormedSpace.one_le_sum_width_of_closedCovers_closedBall`,
  `NormedSpace.exists_mem_closedBall_abs_sub_gt_of_countable`,
  `NormedSpace.one_le_tsum_width_of_closedCovers_closedBall`: real Banach plank theorems.
- `Convex.IsCenteredSymmetricConvexBody.one_le_sum_div_width_of_closedCovers`,
  `ConvexBody.one_le_sum_relativeWidth_of_closedCovers_of_symmetric`: symmetric convex bodies.
- `StrongDual.exists_norm_le_one_abs_apply_sub_ge`: multiple Hahn–Banach theorem.
- `NormedSpace.coordDualL1FinTwo` and sharpness witnesses on $\ell_1^2$.

## References

* Oscar Ortega-Moreno, *The complex plank problem, revisited*, arXiv:2111.03961 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set Filter
open scoped Topology Pointwise Matrix RealInnerProductSpace

private lemma sq_sum_abs_le_sum_mul_sum_inv_sq {ι : Type*} (s : Finset ι) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsupp : ∀ i ∈ s, w i = 0 → a i = 0) :
    (∑ i ∈ s, |a i|) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ * a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(w i)) (fun i ↦ |a i| / √(w i))
  have hlhs : ∑ i ∈ s, √(w i) * (|a i| / √(w i)) = ∑ i ∈ s, |a i| :=
    Finset.sum_congr rfl fun i hi ↦ (hw i hi).eq_or_lt.elim
      (fun h0 ↦ by rw [hsupp i hi h0.symm]; simp)
      (fun hpos ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne')
  have hr2 : ∑ i ∈ s, (|a i| / √(w i)) ^ 2 = ∑ i ∈ s, (w i)⁻¹ * a i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [div_pow, sq_abs, Real.sq_sqrt (hw i hi), div_eq_inv_mul]
  rwa [hlhs, Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi), hr2] at h

/-! ### 1. PSD diagonal-trace inequality -/

section PSDTraceDiag

open scoped MatrixOrder Matrix.Norms.Frobenius

private lemma posSemidef_exists_symm_sq {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) : ∃ T : Matrix ι ι ℝ, Tᵀ = T ∧ T * T = H := by
  classical
  have hsym : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  exact ⟨CFC.sqrt H, hsym, by simpa only [hsym] using hH.sqrt_mul_transpose_sqrt⟩

/-- Ball's PSD diagonal-trace inequality: for real PSD `H` with positive diagonal entries and
orthogonal `U` (`Uᵀ * U = 1`), `∑ i, (H * U) i i ^ 2 / H i i ≤ H.trace`. -/
theorem Matrix.sum_mul_diag_sq_div_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℝ} (hH : H.PosSemidef) (hdiag : ∀ i, 0 < H i i) (hU : Uᵀ * U = 1) :
    ∑ i, (H * U) i i ^ 2 / H i i ≤ H.trace := by
  obtain ⟨T, hT_sym, hT_sq⟩ := posSemidef_exists_symm_sq hH
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (H * U) i i / H i i
  let S : ℝ := ∑ i, (H * U) i i ^ 2 / H i i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hdiag i).le
  have hinner : ⟪(D * T)ᵀ, T * U⟫ = S := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc T T U, hT_sq, ← Matrix.mul_assoc, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_assoc, D, Matrix.diagonal_mul]; ring
  have hnorm_l : ‖(D * T)ᵀ‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.transpose_mul, hT_sym, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc T T, hT_sq, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      field_simp [(hdiag i).ne']
  have hnorm_r : ‖T * U‖ ^ 2 = H.trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hT_sym, Matrix.mul_assoc,
      ← Matrix.mul_assoc T T U, hT_sq, Matrix.trace_mul_comm, Matrix.mul_assoc H U Uᵀ,
      mul_eq_one_comm.mp hU, Matrix.mul_one]
  have hcs : S ^ 2 ≤ S * H.trace := by
    have h2 := pow_le_pow_left₀ hS_nn (hinner ▸ real_inner_le_norm (D * T)ᵀ (T * U)) 2
    rwa [mul_pow, hnorm_l, hnorm_r] at h2
  rcases hS_nn.eq_or_lt with hS0 | _
  · exact show S ≤ H.trace from hS0 ▸ Finset.sum_nonneg fun i _ ↦ (hdiag i).le
  · nlinarith

/-- Unit-diagonal specialization of `Matrix.sum_mul_diag_sq_div_le_trace`: for real PSD `H` with
`H i i = 1` and orthogonal `U` (`Uᵀ * U = 1`), `∑ i, (H * U) i i ^ 2 ≤ Fintype.card ι`. -/
theorem Matrix.sum_mul_diag_sq_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℝ} (hH : H.PosSemidef) (hdiag : ∀ i, H i i = 1) (hU : Uᵀ * U = 1) :
    ∑ i, (H * U) i i ^ 2 ≤ Fintype.card ι := by
  simpa [hdiag, Matrix.trace] using
    Matrix.sum_mul_diag_sq_div_le_trace hH (fun i ↦ by rw [hdiag i]; norm_num) hU

end PSDTraceDiag

/-! ### 2. Matrix diagonal scaling to PSD with prescribed diagonal -/

section MatrixScaling

private noncomputable def matNuclear {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (Matrix.toEuclideanLin X)

private lemma matNuclear_mul_orthogonal {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) : matNuclear (B * U) = matNuclear B := by
  have hUmem : U ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU,
      by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        mul_eq_one_comm.mp hU⟩
  simp only [matNuclear, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    Matrix.singularValues_toEuclideanLin_mul_unitary B ⟨U, hUmem⟩]

private lemma exists_orthogonal_posSemidef_mul_trace_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧ (A * U).PosSemidef ∧ (A * U).trace = matNuclear A := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  have hunit : ∀ W : Matrix.unitaryGroup (Fin n) ℝ, W.val * W.valᵀ = 1 := fun W ↦ by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        W.property.2
  let σ : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
  have hmul : A * (V.valᵀ * U.valᵀ) = U.val * Matrix.diagonal σ * U.valᵀ := by
    rw [hA]; change (U.val * Matrix.diagonal σ * V.val) * (V.valᵀ * U.valᵀ) = _
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V.val, hunit V, Matrix.one_mul]
  refine ⟨V.valᵀ * U.valᵀ, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val, hunit V, Matrix.one_mul, hunit U]
  · rw [hmul]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal fun i : Fin n ↦
        (Matrix.toEuclideanLin A).singularValues_nonneg i).mul_mul_conjTranspose_same U.val
  · have hfin := (Matrix.toEuclideanLin A).sum_fin_singularValues id rfl; dsimp only [id] at hfin
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp (hunit U),
      Matrix.one_mul, Matrix.trace_diagonal, matNuclear,
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hfin]
    exact Finset.sum_equiv (finCongr finrank_euclideanSpace_fin.symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma abs_entry_le_matNuclear {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |X i j| ≤ matNuclear X := by
  have hop : ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ matNuclear X := by
    rw [matNuclear, ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
      ← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    exact TauCeti.UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply
      (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) 1 _
  calc |X i j| ≤ ‖Matrix.toEuclideanLin X (EuclideanSpace.single j (1 : ℝ))‖ := by
        simpa [Real.norm_eq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, EuclideanSpace.single, PiLp.single_apply] using
          PiLp.norm_apply_le (Matrix.toEuclideanLin X (EuclideanSpace.single j (1 : ℝ))) i
    _ ≤ ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ := by
        simpa [PiLp.norm_single] using
          (Matrix.toEuclideanLin X).toContinuousLinearMap.le_opNorm (EuclideanSpace.single j 1)
    _ ≤ matNuclear X := hop

private lemma continuous_matNuclear {n : ℕ} : Continuous (matNuclear (n := n)) := by
  open scoped Matrix.Norms.Frobenius in
  let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(n : ℝ), Real.sqrt_nonneg _⟩)
    fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have htri : ∀ A B, matNuclear A ≤ matNuclear (A - B) + matNuclear B := fun A B ↦ by
    simpa only [matNuclear, ← map_add, sub_add_cancel] using map_add_le_add N
      (Matrix.toEuclideanLin (A - B)) (Matrix.toEuclideanLin B)
  have hneg : matNuclear (Y - X) = matNuclear (X - Y) := by
    change N (Matrix.toEuclideanLin (Y - X)) = N (Matrix.toEuclideanLin (X - Y))
    rw [← neg_sub X Y, map_neg, map_neg_eq_map]
  have hfro : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin (X - Y)) = ‖X - Y‖ := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
      (LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := Matrix.toEuclideanLin (X - Y))
        (EuclideanSpace.basisFun (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ)).symm
  have hrank : √(Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (X - Y))) : ℝ) ≤
      √(n : ℝ) := Real.sqrt_le_sqrt <| Nat.cast_le.mpr <|
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hnuc : matNuclear (X - Y) ≤ √(n : ℝ) * ‖X - Y‖ :=
    (TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
      (Matrix.toEuclideanLin (X - Y))).trans
      (by rw [hfro]; exact mul_le_mul_of_nonneg_right hrank (norm_nonneg _))
  exact (abs_sub_le_iff.mpr ⟨by linarith [htri X Y], by linarith [htri Y X]⟩).trans hnuc

private lemma diag_pos_of_posSemidef_diagonal_mul_orthogonal {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} (hA : ∀ i, ∃ j, A i j ≠ 0)
    (hp : ∀ i, 0 < p i) (hU : Uᵀ * U = 1) (hH : (Matrix.diagonal p * A * U).PosSemidef)
    (i : Fin n) : 0 < (Matrix.diagonal p * A * U) i i := by
  set H := Matrix.diagonal p * A * U
  obtain ⟨T, hT_sym, hT_sq⟩ := posSemidef_exists_symm_sq hH
  have hdiag_eq : H i i = ∑ k : Fin n, T i k ^ 2 := by
    rw [← hT_sq, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show T k i = T i k from congrFun (congrFun hT_sym i) k, sq]
  refine (hdiag_eq ▸ Finset.sum_nonneg fun k _ ↦ sq_nonneg (T i k)).lt_of_ne' fun h0 ↦ ?_
  have hT0 : ∀ k, T i k = 0 := fun k ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (T i l)).mp
      (hdiag_eq.symm.trans h0) k (Finset.mem_univ k))
  obtain ⟨j, hj⟩ := hA i
  have hmul : p i * A i j = 0 := by
    rw [← show (H * Uᵀ) i j = p i * A i j by
      rw [show H * Uᵀ = Matrix.diagonal p * A by
        dsimp only [H]; rw [Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.mul_one],
        Matrix.diagonal_mul], Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← hT_sq, Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by rw [hT0 l, zero_mul], zero_mul]
  exact hj ((mul_eq_zero.mp hmul).resolve_left (hp i).ne')

private lemma exists_min_matNuclear_weight {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, ∃ j, A i j ≠ 0) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ (∏ i, p i ^ w i = 1) ∧
      ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → (∏ i, q i ^ w i = 1) →
        matNuclear (Matrix.diagonal p * A) ≤ matNuclear (Matrix.diagonal q * A) := by
  let f : (Fin n → ℝ) → ℝ := fun p ↦ matNuclear (Matrix.diagonal p * A)
  have hf_cont : Continuous f := continuous_matNuclear.comp <| continuous_pi fun i ↦ continuous_pi
    fun j ↦ by simp_rw [Matrix.diagonal_mul]; exact (continuous_apply i).mul continuous_const
  let c₀ : ℝ := f (fun _ ↦ 1)
  let S : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ (∏ i, p i ^ w i = 1) ∧ f p ≤ c₀}
  have hS_closed : IsClosed S :=
    (by simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i) :
      IsClosed {p : Fin n → ℝ | ∀ i, 0 ≤ p i}).inter
      ((isClosed_eq (continuous_finsetProd Finset.univ fun i _ ↦
          (continuous_apply i).rpow_const fun _ ↦ Or.inr (hw i).le) continuous_const).inter
        (isClosed_le hf_cont continuous_const))
  choose j₀ hj₀ using hA
  have hS_sub : S ⊆ Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) (c₀ / |A i (j₀ i)|) := fun p hp i _ ↦
    ⟨hp.1 i, (le_div_iff₀ (abs_pos.mpr (hj₀ i))).mpr (by
      have h := abs_entry_le_matNuclear (Matrix.diagonal p * A) i (j₀ i)
      rw [Matrix.diagonal_mul, abs_mul, abs_of_nonneg (hp.1 i)] at h; exact h.trans hp.2.2)⟩
  obtain ⟨p, hpS, hp_min⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub).exists_isMinOn
      ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, le_rfl⟩ hf_cont.continuousOn
  refine ⟨p, fun i ↦ (hpS.1 i).lt_of_ne' fun h0 ↦ ?_, hpS.2.1, fun q hq0 hq1 ↦
    (le_total (f q) c₀).elim (fun h ↦ hp_min ⟨hq0, hq1, h⟩) hpS.2.2.trans⟩
  have := Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k ↦ p k ^ w k)
    (by rw [h0, Real.zero_rpow (hw i).ne'])
  linarith [hpS.2.1]

private lemma exists_pos_weights_orthogonal_posSemidef_diag_eq_fin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∃ j, A i j ≠ 0)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (p : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, 0 < p i) ∧ Uᵀ * U = 1 ∧ (Matrix.diagonal p * A * U).PosSemidef ∧
        ∀ i, (Matrix.diagonal p * A * U) i i = w i := by
  rcases isEmpty_or_nonempty (Fin n) with hEmpty | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ ↦ 1, 1, fun i ↦ isEmptyElim i, by simp,
      ⟨by ext i; exact isEmptyElim i, fun x ↦ by simp [Subsingleton.elim x 0]⟩, isEmptyElim⟩
  obtain ⟨p, hp_pos, hp_prod, hp_min⟩ := exists_min_matNuclear_weight hA w hw
  obtain ⟨U, hU, hH, hH_tr⟩ := exists_orthogonal_posSemidef_mul_trace_eq (Matrix.diagonal p * A)
  set H := Matrix.diagonal p * A * U
  have hH_pos : ∀ i, 0 < H i i := diag_pos_of_posSemidef_diagonal_mul_orthogonal hA hp_pos hU hH
  let W : ℝ := ∑ i : Fin n, w i
  let α : Fin n → ℝ := fun i ↦ w i / W
  let z : Fin n → ℝ := fun i ↦ H i i / w i
  let g : ℝ := ∏ i : Fin n, z i ^ α i
  let γ : Fin n → ℝ := fun i ↦ √g * √(w i / H i i)
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw i) ⟨i₀, Finset.mem_univ i₀⟩
  have hα_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < α i := fun i _ ↦ div_pos (hw i) hW_pos
  have hα_sum : ∑ i : Fin n, α i = 1 := (Finset.sum_div ..).symm.trans (div_self hW_pos.ne')
  have hz_pos : ∀ i, 0 < z i := fun i ↦ div_pos (hH_pos i) (hw i)
  have hg_pos : 0 < g := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hz_pos i) _
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦
    mul_pos (Real.sqrt_pos.mpr hg_pos) (Real.sqrt_pos.mpr (div_pos (hw i) (hH_pos i)))
  have hγ_prod : ∏ i : Fin n, γ i ^ w i = 1 := by
    have hlog_g : Real.log g = (∑ i : Fin n, w i * Real.log (z i)) / W := by
      rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hz_pos i) _).ne', Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_rpow (hz_pos i)]; dsimp only [α]; ring
    have hlog_γ : ∀ i, Real.log (γ i) = (Real.log g - Real.log (z i)) / 2 := fun i ↦ by
      have h2 := congrArg Real.log (show γ i ^ 2 = g / z i by
        dsimp only [γ, z]; rw [mul_pow, Real.sq_sqrt hg_pos.le,
          Real.sq_sqrt (div_pos (hw i) (hH_pos i)).le, div_div_eq_mul_div, mul_div_assoc])
      rw [Real.log_pow, Real.log_div hg_pos.ne' (hz_pos i).ne'] at h2; push_cast at h2; linarith
    rw [show ∏ i : Fin n, γ i ^ w i = Real.exp (∑ i : Fin n, w i * Real.log (γ i)) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Real.rpow_def_of_pos (hγ_pos i), mul_comm]]
    convert Real.exp_zero
    simp_rw [hlog_γ, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [show (∑ i : Fin n, w i) * Real.log g = ∑ i : Fin n, w i * Real.log (z i) by
      rw [hlog_g, mul_div_cancel₀ _ hW_pos.ne'], sub_self, zero_div]
  obtain ⟨U', hU', _, hS_tr⟩ := exists_orthogonal_posSemidef_mul_trace_eq (Matrix.diagonal γ * H)
  have htr_le : H.trace ≤ √g * ∑ i : Fin n, |√(w i) * ((H * U') i i / √(H i i))| := calc
    H.trace = matNuclear (Matrix.diagonal p * A) := hH_tr
    _ ≤ matNuclear (Matrix.diagonal (fun i ↦ γ i * p i) * A) :=
        hp_min _ (fun i ↦ (mul_pos (hγ_pos i) (hp_pos i)).le) (by
          rw [Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow (hγ_pos i).le (hp_pos i).le,
            Finset.prod_mul_distrib, hγ_prod, hp_prod, one_mul])
    _ = (Matrix.diagonal γ * H * U').trace := by
        rw [hS_tr, ← matNuclear_mul_orthogonal _ hU,
          show Matrix.diagonal (fun i ↦ γ i * p i) * A * U = Matrix.diagonal γ * H by
            dsimp only [H]; rw [← Matrix.diagonal_mul_diagonal γ p]; simp only [Matrix.mul_assoc]]
    _ = √g * ∑ i : Fin n, √(w i) * ((H * U') i i / √(H i i)) := by
        rw [Matrix.mul_assoc, Matrix.trace, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.diag_apply, Matrix.diagonal_mul, γ]; rw [Real.sqrt_div (hw i).le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ le_abs_self _) (Real.sqrt_nonneg _)
  have htr_pos : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hH_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  have hcs := sq_sum_abs_le_sum_mul_sum_inv_sq Finset.univ (w := w)
    (a := fun i ↦ √(w i) * ((H * U') i i / √(H i i)))
    (fun i _ ↦ (hw i).le) (fun i _ h0 ↦ absurd h0 (hw i).ne')
  rw [show ∑ i : Fin n, (w i)⁻¹ * (√(w i) * ((H * U') i i / √(H i i))) ^ 2 =
      ∑ i : Fin n, (H * U') i i ^ 2 / H i i from Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_pow, div_pow, Real.sq_sqrt (hw i).le, Real.sq_sqrt (hH_pos i).le,
      inv_mul_cancel_left₀ (hw i).ne']] at hcs
  have htrace_sq : H.trace ^ 2 ≤ g * W * H.trace := calc
    H.trace ^ 2 ≤ (√g * ∑ i : Fin n, |√(w i) * ((H * U') i i / √(H i i))|) ^ 2 :=
        pow_le_pow_left₀ htr_pos.le htr_le 2
    _ ≤ g * (W * ∑ i : Fin n, (H * U') i i ^ 2 / H i i) := by
        rw [mul_pow, Real.sq_sqrt hg_pos.le]; exact mul_le_mul_of_nonneg_left hcs hg_pos.le
    _ ≤ g * (W * H.trace) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Matrix.sum_mul_diag_sq_div_le_trace hH hH_pos hU') hW_pos.le)
        hg_pos.le
    _ = g * W * H.trace := by ring
  have ham_le_gm : ∑ i : Fin n, α i * z i ≤ g := by
    rw [show ∑ i : Fin n, α i * z i = H.trace / W by
      rw [Matrix.trace, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [α, z, Matrix.diag_apply]; field_simp [(hw i).ne', hW_pos.ne'],
      div_le_iff₀ hW_pos]; nlinarith
  have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ α z hα_pos hα_sum
    (fun i _ ↦ (hz_pos i).le)).mp (le_antisymm (Real.geom_mean_le_arith_mean_weighted Finset.univ
      α z (fun i hi ↦ (hα_pos i hi).le) hα_sum (fun i _ ↦ (hz_pos i).le)) ham_le_gm)
  have hsc : Matrix.diagonal (fun i ↦ (z i₀)⁻¹ * p i) * A * U = (z i₀)⁻¹ • H := by
    ext i j; simp [H, Matrix.diagonal_mul, mul_assoc]
  refine ⟨fun i ↦ (z i₀)⁻¹ * p i, U, fun i ↦ mul_pos (inv_pos.mpr (hz_pos i₀)) (hp_pos i), hU,
    hsc ▸ hH.smul (inv_nonneg.mpr (hz_pos i₀).le), fun i ↦ ?_⟩
  have hHi : H i i = z i₀ * w i :=
    (div_eq_iff (hw i).ne').mp (hall_eq i (Finset.mem_univ i) i₀ (Finset.mem_univ i₀))
  rw [hsc, Matrix.smul_apply, smul_eq_mul, hHi, inv_mul_cancel_left₀ (hz_pos i₀).ne']

/-- Weighted Ball matrix scaling theorem: for any real square matrix `A` with no zero row and
positive weights `w`, there exist positive `p` and orthogonal `U` (`Uᵀ * U = 1`) such that
`Matrix.diagonal p * A * U` is positive semidefinite with diagonal `w`. -/
theorem Matrix.exists_pos_weights_orthogonal_posSemidef_diag_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i, ∃ j, A i j ≠ 0)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (p : ι → ℝ) (U : Matrix ι ι ℝ),
      (∀ i, 0 < p i) ∧ Uᵀ * U = 1 ∧ (Matrix.diagonal p * A * U).PosSemidef ∧
        ∀ i, (Matrix.diagonal p * A * U) i i = w i := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨pf, Uf, hpf, hUf, hHf, hdiagf⟩ := exists_pos_weights_orthogonal_posSemidef_diag_eq_fin
    (A := A.submatrix e.symm e.symm)
    (fun i ↦ let ⟨j, hj⟩ := hA (e.symm i); ⟨e j, by simpa using hj⟩) (w ∘ e.symm) (fun i ↦ hw _)
  have hprod : Matrix.diagonal (pf ∘ e) * A * Uf.submatrix e e =
      (Matrix.diagonal pf * A.submatrix e.symm e.symm * Uf).submatrix e e := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ by
      simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
  refine ⟨pf ∘ e, Uf.submatrix e e, fun i ↦ hpf (e i), ?_, hprod ▸ hHf.submatrix e, fun i ↦ ?_⟩
  · change Ufᵀ.submatrix e e * Uf.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv Ufᵀ Uf e e e, hUf, Matrix.submatrix_one_equiv]
  · rw [hprod]; simpa using hdiagf (e i)

/-- Ball's unit-diagonal PSD matrix scaling theorem (`lem Ball 2`): every real square matrix `A`
with no zero row admits positive row scalings `w` and orthogonal `U` (`Uᵀ * U = 1`) such that
`Matrix.diagonal w * A * U` is positive semidefinite with all diagonal entries equal to `1`. -/
theorem Matrix.exists_pos_weights_orthogonal_posSemidef_diag_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i, ∃ j, A i j ≠ 0) :
    ∃ (w : ι → ℝ) (U : Matrix ι ι ℝ),
      (∀ i, 0 < w i) ∧ Uᵀ * U = 1 ∧ (Matrix.diagonal w * A * U).PosSemidef ∧
        ∀ i, (Matrix.diagonal w * A * U) i i = 1 :=
  Matrix.exists_pos_weights_orthogonal_posSemidef_diag_eq hA (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

end MatrixScaling

/-! ### 3. Ball's Matrix Plank Theorems -/

section MatrixPlank

private lemma exists_weighted_l2_le_abs_sub_ge_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i = 1) (m w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ lam : ι → ℝ,
      ∑ i, (w i)⁻¹ * lam i ^ 2 ≤ ∑ i, w i ∧ ∀ i, w i ≤ |∑ j, A i j * lam j - m i| := by
  classical
  let B : Matrix ι ι ℝ := A * Matrix.diagonal (fun j ↦ √(w j))
  obtain ⟨p, U, hp_pos, hU, hH, hH_diag⟩ :=
    Matrix.exists_pos_weights_orthogonal_posSemidef_diag_eq (A := B) (fun i ↦ ⟨i, by
      simp only [B, Matrix.mul_diagonal, hdiag i, one_mul]; exact (Real.sqrt_pos.mpr (hw i)).ne'⟩)
      w hw
  set H := Matrix.diagonal p * B * U
  let invS : ι → ℝ := fun i ↦ (√(w i))⁻¹
  let H0 : Matrix ι ι ℝ := Matrix.diagonal invS * H * Matrix.diagonal invS
  have hH0_sym : H0.IsSymm := by
    change (Matrix.diagonal invS * H * Matrix.diagonal invS)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      show Hᵀ = H by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH.isHermitian.eq, ← Matrix.mul_assoc]
  have hH0_diag : ∀ i, H0 i i = 1 := fun i ↦ by
    simp only [H0, Matrix.diagonal_mul, Matrix.mul_diagonal, hH_diag i, invS]
    field_simp [(Real.sqrt_pos.mpr (hw i)).ne']; exact (Real.sq_sqrt (hw i).le).symm
  let u : ι → ℝ := fun i ↦ p i * √(w i)
  let m0 : ι → ℝ := fun i ↦ p i * m i / √(w i)
  obtain ⟨ε, hε⟩ := Matrix.exists_signs_abs_sub_ge hH0_sym hH0_diag m0 u
    (fun i ↦ mul_nonneg (hp_pos i).le (Real.sqrt_nonneg _))
  let s : ι → ℝ := fun j ↦ if ε j then (1 : ℝ) else -1
  let v : ι → ℝ := fun j ↦ s j * p j
  let μ : ι → ℝ := U *ᵥ v
  let lam : ι → ℝ := fun k ↦ √(w k) * μ k
  refine ⟨lam, ?_, fun i ↦ ?_⟩
  · have hsum_lam : ∑ k : ι, (w k)⁻¹ * lam k ^ 2 = μ ⬝ᵥ μ := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (hw k).le, inv_mul_cancel_left₀ (hw k).ne', sq]
    have hsum_μ : μ ⬝ᵥ μ = ∑ j : ι, p j ^ 2 := by
      rw [show μ ⬝ᵥ μ = v ⬝ᵥ ((Uᵀ * U) *ᵥ v) by
        dsimp only [μ]; rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul], hU, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have hs : s j ^ 2 = 1 := by dsimp only [s]; cases ε j <;> norm_num
        dsimp only [v]; linear_combination p j ^ 2 * hs
    have hp_sq : ∑ j : ι, p j ^ 2 = ∑ j : ι, (H * Uᵀ) j j ^ 2 / H j j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show (H * Uᵀ) j j = p j * √(w j) by
          rw [show H * Uᵀ = Matrix.diagonal p * B by
            dsimp only [H]; rw [Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.mul_one],
            Matrix.diagonal_mul]; simp [B, Matrix.mul_diagonal, hdiag j],
          hH_diag j, mul_pow, Real.sq_sqrt (hw j).le, mul_div_cancel_right₀ _ (hw j).ne']
    rw [hsum_lam, hsum_μ, hp_sq]
    exact (Matrix.sum_mul_diag_sq_div_le_trace hH (fun j ↦ hH_diag j ▸ hw j)
      (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hU)).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ hH_diag j)
  · have h1 : ∑ j : ι, H0 i j * s j * u j = (√(w i))⁻¹ * (H *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [H0, Matrix.diagonal_mul, Matrix.mul_diagonal, invS, u, v]
        field_simp [(Real.sqrt_pos.mpr (hw j)).ne']
    have h2 : (H *ᵥ v) i = p i * ∑ k : ι, A i k * lam k := by
      rw [show H *ᵥ v = Matrix.diagonal p *ᵥ (A *ᵥ lam) by
        simp only [H, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, B]
        congr 2; ext k; simp [lam, μ, Matrix.mulVec_diagonal], Matrix.mulVec_diagonal]; rfl
    have hrow : ∑ j : ι, H0 i j * s j * u j - m0 i =
        (p i / √(w i)) * (∑ k : ι, A i k * lam k - m i) := by rw [h1, h2]; dsimp only [m0]; ring
    have hi : u i ≤ |∑ j : ι, H0 i j * s j * u j - m0 i| := hε i
    rw [hrow, abs_mul, abs_of_pos (div_pos (hp_pos i) (Real.sqrt_pos.mpr (hw i))),
      div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (hw i))] at hi
    exact le_of_mul_le_mul_left
      (by simpa only [u, mul_assoc, Real.mul_self_sqrt (hw i).le] using hi) (hp_pos i)

/-- Ball's weighted $\ell^2$ matrix plank theorem (`lem infini`): for real `A` with `A i i = 1`,
shifts `m`, and nonnegative `w`, there exists `lam` supported on `{i | 0 < w i}` with
`∑ i, (w i)⁻¹ * lam i ^ 2 ≤ ∑ i, w i` and `w i ≤ |∑ j, A i j * lam j - m i|`. -/
theorem Matrix.exists_weighted_l2_le_abs_sub_ge {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i = 1) (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ lam : ι → ℝ, (∀ i, w i = 0 → lam i = 0) ∧
      ∑ i, (w i)⁻¹ * lam i ^ 2 ≤ ∑ i, w i ∧ ∀ i, w i ≤ |∑ j, A i j * lam j - m i| := by
  classical
  let Pos := {i : ι // 0 < w i}
  obtain ⟨lam', hl2', hsep'⟩ := exists_weighted_l2_le_abs_sub_ge_pos
    (A := A.submatrix Subtype.val Subtype.val)
    (fun i : Pos ↦ hdiag i.val) (fun i ↦ m i.val) (fun i ↦ w i.val) (fun i ↦ i.property)
  let lam : ι → ℝ := fun i ↦ if h : 0 < w i then lam' ⟨i, h⟩ else 0
  have hsum_pos : ∀ (f : ι → ℝ), (∀ i, ¬ 0 < w i → f i = 0) →
      ∑ i : ι, f i = ∑ i : Pos, f i.val := fun f hf ↦
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i (by simpa using hi)).symm.trans
      (Finset.sum_subtype (Finset.univ.filter (0 < w ·)) (fun _ ↦ by simp) f)
  refine ⟨lam, fun i hi ↦ by simp [lam, hi], ?_, fun i ↦ ?_⟩
  · rw [hsum_pos (fun i ↦ (w i)⁻¹ * lam i ^ 2) (fun i hi ↦ by simp [lam, hi]),
      hsum_pos w (fun i hi ↦ le_antisymm (le_of_not_gt hi) (hw i))]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [lam, i.property]).trans_le hl2'
  · by_cases hpos : 0 < w i
    · rw [hsum_pos (fun j ↦ A i j * lam j) (fun j hj ↦ by simp [lam, hj]),
        show ∑ j : Pos, A i j.val * lam j.val = ∑ j : Pos, A i j.val * lam' j from
          Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.property]]
      exact hsep' ⟨i, hpos⟩
    · rw [le_antisymm (le_of_not_gt hpos) (hw i)]; exact abs_nonneg _

/-- Ball's $\ell^1$ matrix plank theorem (`thm Ball V2`): for real `A` with `A i i = 1`, shifts `m`,
and nonnegative `w` with `∑ i, w i ≤ 1`, there exists `lam` with `∑ j, |lam j| ≤ 1` and
`w i ≤ |∑ j, A i j * lam j - m i|`. -/
theorem Matrix.exists_l1_le_one_abs_sub_ge {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i = 1) (m w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1) :
    ∃ lam : ι → ℝ, ∑ j, |lam j| ≤ 1 ∧ ∀ i, w i ≤ |∑ j, A i j * lam j - m i| := by
  obtain ⟨lam, hsupp, hl2, hsep⟩ := Matrix.exists_weighted_l2_le_abs_sub_ge hdiag m w hw
  have hW : 0 ≤ ∑ i : ι, w i := Finset.sum_nonneg fun i _ ↦ hw i
  exact ⟨lam, le_of_sq_le_sq (calc (∑ i : ι, |lam i|) ^ 2
      ≤ (∑ i : ι, w i) * ∑ i : ι, (w i)⁻¹ * lam i ^ 2 :=
        sq_sum_abs_le_sum_mul_sum_inv_sq Finset.univ (fun i _ ↦ hw i) (fun i _ ↦ hsupp i)
    _ ≤ (∑ i : ι, w i) * ∑ i : ι, w i := mul_le_mul_of_nonneg_left hl2 hW
    _ ≤ 1 * 1 := mul_le_mul hsum hsum hW zero_le_one
    _ = 1 ^ 2 := by ring) zero_le_one, hsep⟩

end MatrixPlank

/-! ### 4. Ball's Real Banach Plank Theorems -/

section BanachPlank

private lemma sum_eval_div_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (φ : StrongDual ℝ E) (x : ι → E) (lam : ι → ℝ) (m r : ℝ) :
    ∑ j : ι, (φ (x j) / r) * lam j - m / r = (φ (∑ j : ι, lam j • x j) - m) / r := by
  rw [map_sum, sub_div, Finset.sum_div]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_smul, smul_eq_mul]; ring

private lemma exists_mem_closedBall_of_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {φ : ι → StrongDual ℝ E} {x : ι → E}
    {m w : ι → ℝ} {r : ℝ} (hr : 0 < r) (hx_ball : ∀ i, x i ∈ Metric.closedBall (0 : E) 1)
    (hx_val : ∀ i, φ i (x i) = r) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ r) :
    ∃ z ∈ Metric.closedBall (0 : E) 1, ∀ i, w i ≤ |φ i z - m i| := by
  obtain ⟨lam, hl1, hsep⟩ := Matrix.exists_l1_le_one_abs_sub_ge
    (A := Matrix.of fun i j ↦ φ i (x j) / r) (fun i ↦ by simp [hx_val i, div_self hr.ne'])
    (fun i ↦ m i / r) (fun i ↦ w i / r) (fun i ↦ div_nonneg (hw i) hr.le)
    (by rw [← Finset.sum_div, div_le_one hr]; exact hsum)
  refine ⟨∑ j : ι, lam j • x j, mem_closedBall_zero_iff.mpr ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (mem_closedBall_zero_iff.mp (hx_ball j))).trans hl1)), fun i ↦ ?_⟩
  have hi := hsep i; simp only [Matrix.of_apply] at hi
  rwa [sum_eval_div_sub_eq, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr] at hi

private lemma exists_mem_closedBall_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, φ x = r := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    (by rw [φ.sSup_unitClosedBall_eq_norm, hφ]; exact hr1)
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  obtain ⟨u, hu1, hfu⟩ : ∃ u : E, ‖u‖ ≤ 1 ∧ r < φ u := (le_or_gt 0 (φ z)).elim
    (fun h ↦ ⟨z, hz1, by simpa [Real.norm_eq_abs, abs_of_nonneg h] using hy⟩)
    (fun h ↦ ⟨-z, by simpa using hz1, by simpa [Real.norm_eq_abs, abs_of_neg h] using hy⟩)
  have hfu_pos : 0 < φ u := hr0.trans hfu
  refine ⟨(r / φ u) • u, ?_, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu_pos.ne']⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hfu_pos.le)]
  exact (mul_le_of_le_one_right (div_nonneg hr0.le hfu_pos.le) hu1).trans
    ((div_le_one hfu_pos).mpr hfu.le)

/-- **Ball's Finite-Dimensional Real Banach Plank Theorem** (`thm Ball`): given finitely many unit
functionals `φ i` on finite-dimensional `E`, shifts `m`, and nonnegative `w` with `∑ i, w i ≤ 1`,
there exists `x ∈ closedBall 0 1` with `w i ≤ |φ i x - m i|` for every `i`. -/
theorem NormedSpace.exists_mem_closedBall_abs_sub_ge_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, ‖φ i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, ∀ i, w i ≤ |φ i x - m i| := by
  have hex : ∀ i, ∃ x ∈ Metric.closedBall (0 : E) 1, φ i x = 1 := fun i ↦ by
    have hcont : Continuous fun x : E ↦ ‖φ i x‖ := continuous_norm.comp (φ i).continuous
    obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
    have hsup : |φ i z| = 1 := by
      rw [← Real.norm_eq_abs, ← hφ i, ← (φ i).sSup_unitClosedBall_eq_norm]
      exact le_antisymm (le_csSup ((isCompact_closedBall 0 1).image hcont).bddAbove ⟨z, hz, rfl⟩)
        (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
          fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hzmax hy)
    exact ((abs_eq zero_le_one).mp hsup).elim (fun h1 ↦ ⟨z, hz, h1⟩)
      (fun h1 ↦ ⟨-z, by simpa [mem_closedBall_zero_iff] using hz, by simp [h1]⟩)
  choose x hx_ball hx_one using hex
  exact exists_mem_closedBall_of_apply_eq zero_lt_one hx_ball hx_one hw hsum

/-- Strict separation form of Ball's finite real Banach plank theorem in any real normed space:
whenever `∑ i, w i < 1`, there exists `x ∈ closedBall 0 1` with `w i < |φ i x - m i|`. -/
theorem NormedSpace.exists_mem_closedBall_abs_sub_gt_of_sum_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, ‖φ i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hlt : ∑ i, w i < 1) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, ∀ i, w i < |φ i x - m i| := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, isEmptyElim⟩
  let ε : ℝ := (1 - ∑ i, w i) / 2
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hlt)
  have h1ε_pos : 0 < 1 - ε := by
    dsimp only [ε]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hw i]
  let v : ι → ℝ := fun i ↦ w i + ε / (Fintype.card ι : ℝ)
  have hv_gt : ∀ i, w i < v i := fun i ↦ lt_add_of_pos_right _ (div_pos hε_pos hcard)
  have hv_sum : ∑ i, v i = 1 - ε := by
    simp only [v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']; dsimp only [ε]; ring
  choose x hx_ball hx_val using fun i ↦ exists_mem_closedBall_apply_eq (hφ i) h1ε_pos (by linarith)
  obtain ⟨z, hz, hsep⟩ := exists_mem_closedBall_of_apply_eq h1ε_pos hx_ball hx_val
    (fun i ↦ (hw i).trans (hv_gt i).le) hv_sum.le (m := m)
  exact ⟨z, hz, fun i ↦ (hv_gt i).trans_le (hsep i)⟩

/-- Finite covering form of Ball's real Banach plank theorem (`thmboth`, finite case): if finitely
many closed planks `{x | |φ i x - m i| ≤ w i}` (`‖φ i‖ = 1`) cover `closedBall 0 1`, then
`1 ≤ ∑ i, w i`. -/
theorem NormedSpace.one_le_sum_width_of_closedCovers_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, ‖φ i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : Metric.closedBall (0 : E) 1 ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    1 ≤ ∑ i, w i := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hgt⟩ := NormedSpace.exists_mem_closedBall_abs_sub_gt_of_sum_lt_one φ hφ m w hw hlt
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx); exact not_le_of_gt (hgt i) hi

private lemma exists_countable_l1_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℕ → StrongDual ℝ E} {x : ℕ → E} {m v : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hx_val : ∀ i, φ i (x i) = r) (hv_pos : ∀ i, 0 < v i) (hv_sum : Summable v)
    (hv_tsum : ∑' i, v i = r) :
    ∃ (Λ : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ (∀ j, Tendsto (fun k ↦ Λ (ψ k) j) atTop (𝓝 (lam j))) ∧
      (∀ (n : ℕ) (s : Finset ℕ), (∑ j ∈ s, |Λ n j|) ^ 2 ≤ (∑ j ∈ s, v j) * r⁻¹) ∧
      (∀ (n i : ℕ), i < n → v i ≤ |φ i (∑ j ∈ Finset.range n, Λ n j • x j) - m i|) ∧
      Summable (fun j ↦ |lam j|) ∧ (∑' j, |lam j| ≤ 1) := by
  have hfin : ∀ n : ℕ, ∃ lam : Fin n → ℝ, ∑ j : Fin n, (v j.val)⁻¹ * lam j ^ 2 ≤ r⁻¹ ∧
      ∀ i : Fin n, v i.val ≤ |φ i.val (∑ j : Fin n, lam j • x j.val) - m i.val| := fun n ↦ by
    obtain ⟨lam, _, hl2, hsep⟩ := Matrix.exists_weighted_l2_le_abs_sub_ge
      (A := Matrix.of fun i j : Fin n ↦ φ i.val (x j.val) / r)
      (fun i ↦ by simp [hx_val i.val, div_self hr.ne'])
      (fun i ↦ m i.val / r) (fun i ↦ v i.val / r) (fun i ↦ div_nonneg (hv_pos i.val).le hr.le)
    refine ⟨lam, ?_, fun i ↦ ?_⟩
    · have hsum_le : ∑ j : Fin n, v j.val / r ≤ 1 := by
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range, div_le_one hr, ← hv_tsum]
        exact hv_sum.sum_le_tsum (Finset.range n) fun k _ ↦ (hv_pos k).le
      have hl2' : r * ∑ j : Fin n, (v j.val)⁻¹ * lam j ^ 2 ≤ 1 :=
        ((show ∑ j : Fin n, (v j.val / r)⁻¹ * lam j ^ 2 =
            r * ∑ j : Fin n, (v j.val)⁻¹ * lam j ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [inv_div, div_eq_mul_inv]; ring) ▸ hl2).trans hsum_le
      rwa [mul_comm, ← le_div_iff₀ hr, one_div] at hl2'
    · have hi := hsep i; simp only [Matrix.of_apply] at hi
      rwa [sum_eval_div_sub_eq, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr] at hi
  choose lam_n hlam_l2 hlam_sep using hfin
  let Λ : ℕ → ℕ → ℝ := fun n j ↦ if h : j < n then lam_n n ⟨j, h⟩ else 0
  have hΛ_l2 : ∀ (n : ℕ) (s : Finset ℕ), ∑ j ∈ s, (v j)⁻¹ * Λ n j ^ 2 ≤ r⁻¹ := fun n s ↦ by
    rw [(Finset.sum_subset (Finset.inter_subset_left (s₂ := Finset.range n)) fun j hj hnot ↦ by
      simp [Λ, show ¬ j < n from fun hlt ↦
        hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hlt⟩)]).symm]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := s))
      fun j _ _ ↦ mul_nonneg (inv_nonneg.mpr (hv_pos j).le) (sq_nonneg _)).trans ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [Λ, j.isLt]).trans_le (hlam_l2 n)
  have hΛ_cs : ∀ (n : ℕ) (s : Finset ℕ), (∑ j ∈ s, |Λ n j|) ^ 2 ≤ (∑ j ∈ s, v j) * r⁻¹ :=
    fun n s ↦ (sq_sum_abs_le_sum_mul_sum_inv_sq s (fun j _ ↦ (hv_pos j).le)
      (fun j _ h0 ↦ absurd h0 (hv_pos j).ne')).trans
      (mul_le_mul_of_nonneg_left (hΛ_l2 n s) (Finset.sum_nonneg fun j _ ↦ (hv_pos j).le))
  obtain ⟨lam, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_univ_pi fun j ↦ isCompact_Icc (a := -√(v j * r⁻¹)) (b := √(v j * r⁻¹))).isSeqCompact
      (x := Λ) fun n j _ ↦ abs_le.mp <| le_of_sq_le_sq (by
        have := hΛ_cs n {j}; simp only [Finset.sum_singleton] at this
        rwa [Real.sq_sqrt (mul_nonneg (hv_pos j).le (inv_nonneg.mpr hr.le))]) (Real.sqrt_nonneg _)
  have hψ_pt : ∀ j, Tendsto (fun k ↦ Λ (ψ k) j) atTop (𝓝 (lam j)) := tendsto_pi_nhds.mp hψ_tend
  have hlam_le : ∀ s : Finset ℕ, ∑ j ∈ s, |lam j| ≤ 1 := fun s ↦
    le_of_tendsto (tendsto_finsetSum s fun j _ ↦ (hψ_pt j).abs) (Eventually.of_forall fun k ↦
      le_of_sq_le_sq (calc (∑ j ∈ s, |Λ (ψ k) j|) ^ 2
          ≤ (∑ j ∈ s, v j) * r⁻¹ := hΛ_cs (ψ k) s
        _ ≤ (∑' j, v j) * r⁻¹ := mul_le_mul_of_nonneg_right
            (hv_sum.sum_le_tsum s fun j _ ↦ (hv_pos j).le) (inv_nonneg.mpr hr.le)
        _ = 1 ^ 2 := by rw [hv_tsum, mul_inv_cancel₀ hr.ne', one_pow]) zero_le_one)
  have habs_sum : Summable fun j ↦ |lam j| := summable_of_sum_le (fun _ ↦ abs_nonneg _) hlam_le
  refine ⟨Λ, lam, ψ, hψ_mono, hψ_pt, hΛ_cs, fun n i hi ↦ ?_, habs_sum,
    habs_sum.tsum_le_of_sum_le hlam_le⟩
  rw [show ∑ j ∈ Finset.range n, Λ n j • x j = ∑ j : Fin n, lam_n n j • x j.val by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Λ, j.isLt]]
  exact hlam_sep n ⟨i, hi⟩

/-- **Ball's Countable Real Banach Plank Theorem** (`thm Ball infini`): in any real Banach space
`E`, given unit functionals `φ : ℕ → StrongDual ℝ E`, shifts `m`, and nonnegative summable `w`
with `∑' i, w i < 1`, there exists `x ∈ closedBall 0 1` with `w i < |φ i x - m i|` for all `i`. -/
theorem NormedSpace.exists_mem_closedBall_abs_sub_gt_of_countable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : ℕ → StrongDual ℝ E) (hφ : ∀ i, ‖φ i‖ = 1)
    (m w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : Summable w) (hlt : ∑' i, w i < 1) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, ∀ i, w i < |φ i x - m i| := by
  let ε : ℝ := (1 - ∑' i, w i) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hlt)
  have h1ε_pos : 0 < 1 - ε := by dsimp only [ε]; linarith [show 0 ≤ ∑' i, w i from tsum_nonneg hw]
  let v : ℕ → ℝ := fun i ↦ w i + ε / 2 / (2 : ℝ) ^ i
  have hv_gt : ∀ i, w i < v i := fun i ↦ lt_add_of_pos_right _ (by positivity)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ (hw i).trans_lt (hv_gt i)
  have hgeom : Summable fun i : ℕ ↦ ε / 2 / (2 : ℝ) ^ i := by
    simpa [one_div, inv_pow, div_eq_mul_inv] using summable_geometric_two.mul_left (ε / 2)
  have hv_sum : Summable v := hw_sum.add hgeom
  have hv_tsum : ∑' i, v i = 1 - ε := by
    rw [hw_sum.tsum_add hgeom, tsum_geometric_two' ε]; dsimp only [ε]; ring
  choose x hx_ball hx_val using fun i ↦ exists_mem_closedBall_apply_eq (hφ i) h1ε_pos (by linarith)
  obtain ⟨Λ, lam, ψ, hψ_mono, hψ_pt, hΛ_cs, hΛ_sep, habs_sum, habs_tsum⟩ :=
    exists_countable_l1_weights h1ε_pos hx_val hv_pos hv_sum hv_tsum
  have hsmul_le : ∀ (a : ℝ) (j : ℕ), ‖a • x j‖ ≤ |a| := fun a j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp (hx_ball j))
  have hnorm_sum : Summable fun j ↦ ‖lam j • x j‖ :=
    habs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hsmul_le _ j
  let y : E := ∑' j, lam j • x j
  have htail_lt : ∀ {f : ℕ → ℝ}, Summable f → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ M in atTop, ∑' j, f j - ∑ j ∈ Finset.range M, f j < δ := fun {f} hf {δ} hδ ↦ by
    have h := hf.hasSum.tendsto_sum_nat.const_sub (∑' j, f j)
    rw [sub_self] at h; exact h.eventually (gt_mem_nhds hδ)
  have hsum_norm : ∀ (s : Finset ℕ) (a : ℕ → ℝ), ‖∑ j ∈ s, a j • x j‖ ≤ ∑ j ∈ s, |a j| :=
    fun s a ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hsmul_le _ j)
  refine ⟨y, mem_closedBall_zero_iff.mpr ((norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum (fun j ↦ hsmul_le _ j) habs_sum).trans habs_tsum)),
    fun i ↦ (hv_gt i).trans_le (le_of_forall_pos_le_add fun η hη ↦ ?_)⟩
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨M, hM_lam, hM_v⟩ := ((htail_lt habs_sum hη3).and
    (htail_lt hv_sum (by positivity : 0 < (η / 3) ^ 2 * (1 - ε)))).exists
  have hdiff_tend : Tendsto (fun k ↦ ∑ j ∈ Finset.range M, |Λ (ψ k) j - lam j|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun j _ ↦ ((hψ_pt j).sub_const (lam j)).abs
  obtain ⟨k, hk_diff, hk_ge⟩ := ((hdiff_tend.eventually (gt_mem_nhds hη3)).and
    (hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop (max (i + 1) M)))).exists
  have hM_le : M ≤ ψ k := (le_max_right _ _).trans hk_ge
  let yk : E := ∑ j ∈ Finset.range (ψ k), Λ (ψ k) j • x j
  have hsep_k : v i ≤ |φ i yk - m i| :=
    hΛ_sep (ψ k) i (lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_left _ _).trans hk_ge))
  set t1 : E := ∑ j ∈ Finset.range M, (Λ (ψ k) j - lam j) • x j
  set t2 : E := ∑ j ∈ Finset.Ico M (ψ k), Λ (ψ k) j • x j
  set t3 : E := ∑' j, lam (j + M) • x (j + M)
  have hyk_sub : yk - y = t1 + t2 - t3 := by
    have ht1 : t1 = (∑ j ∈ Finset.range M, Λ (ψ k) j • x j) -
        ∑ j ∈ Finset.range M, lam j • x j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
    rw [show yk = (∑ j ∈ Finset.range M, Λ (ψ k) j • x j) + t2 from
      (Finset.sum_range_add_sum_Ico _ hM_le).symm,
      show y = (∑ j ∈ Finset.range M, lam j • x j) + t3 from
      (hnorm_sum.of_norm.sum_add_tsum_nat_add M).symm, ht1]; abel
  have ht1_le : ‖t1‖ ≤ η / 3 := (hsum_norm _ _).trans hk_diff.le
  have ht2_le : ‖t2‖ ≤ η / 3 := (hsum_norm _ _).trans <| le_of_sq_le_sq (by
    have hv_ico : ∑ j ∈ Finset.Ico M (ψ k), v j ≤ ∑' j, v j - ∑ j ∈ Finset.range M, v j := by
      linarith [Finset.sum_range_add_sum_Ico v hM_le,
        hv_sum.sum_le_tsum (Finset.range (ψ k)) fun j _ ↦ (hv_pos j).le]
    calc (∑ j ∈ Finset.Ico M (ψ k), |Λ (ψ k) j|) ^ 2
        ≤ (∑ j ∈ Finset.Ico M (ψ k), v j) * (1 - ε)⁻¹ := hΛ_cs (ψ k) _
      _ ≤ ((η / 3) ^ 2 * (1 - ε)) * (1 - ε)⁻¹ :=
          mul_le_mul_of_nonneg_right (hv_ico.trans hM_v.le) (inv_nonneg.mpr h1ε_pos.le)
      _ = (η / 3) ^ 2 := mul_inv_cancel_right₀ h1ε_pos.ne' _) hη3.le
  have ht3_le : ‖t3‖ ≤ η / 3 := by
    have htn := hnorm_sum.comp_injective (add_left_injective M)
    have h1 := (norm_tsum_le_tsum_norm htn).trans
      (htn.tsum_le_tsum (fun j ↦ hsmul_le _ _) (habs_sum.comp_injective (add_left_injective M)))
    linarith [eq_sub_of_add_eq' (habs_sum.sum_add_tsum_nat_add M)]
  have hφ_diff : |φ i yk - φ i y| ≤ η := by
    rw [← map_sub, ← Real.norm_eq_abs]
    have h1 := ((φ i).le_opNorm (yk - y)).trans (by rw [hφ i, one_mul])
    linarith [hyk_sub ▸ norm_sub_le (t1 + t2) t3, norm_add_le t1 t2]
  linarith [abs_sub_le (φ i yk) (φ i y) (m i)]

/-- Countable covering form of Ball's real Banach plank theorem (`thmboth`): if countably many
closed planks `{x | |φ i x - m i| ≤ w i}` (`‖φ i‖ = 1`, `Summable w`) cover `closedBall 0 1` in a
real Banach space `E`, then `1 ≤ ∑' i, w i`. -/
theorem NormedSpace.one_le_tsum_width_of_closedCovers_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : ℕ → StrongDual ℝ E) (hφ : ∀ i, ‖φ i‖ = 1)
    (m w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hcov : Metric.closedBall (0 : E) 1 ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    1 ≤ ∑' i, w i := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, hgt⟩ :=
    NormedSpace.exists_mem_closedBall_abs_sub_gt_of_countable φ hφ m w hw hw_sum hlt
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx); exact not_le_of_gt (hgt i) hi

end BanachPlank

/-! ### 5. Centrally Symmetric Convex Bodies and Multiple Hahn–Banach -/

section SymmetricBodyAndMultipleHB

private lemma opNorm_comp_minkowski_eq_sSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex.IsCenteredSymmetricConvexBody K) (φ : StrongDual ℝ E) :
    ‖φ.comp (Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK).toContinuousLinearMap‖ =
      sSup (φ '' K) := by
  let ψ : StrongDual ℝ (Convex.MinkowskiNormedSpace K hK) :=
    φ.comp (Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK).toContinuousLinearMap
  have hbdd : BddAbove (φ '' K) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
    exact ⟨‖φ‖ * max R 0, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ ((le_abs_self _).trans (φ.le_opNorm x)).trans
      (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
        (norm_nonneg φ))⟩
  have habs_le : ∀ b ∈ (fun x ↦ |φ x|) '' K, b ≤ sSup (φ '' K) := fun _ ⟨x, hx, hy⟩ ↦ hy ▸
    abs_le.mpr ⟨by have := le_csSup hbdd ⟨-x, hK.neg_mem hx, rfl⟩; rw [map_neg] at this; linarith,
      le_csSup hbdd ⟨x, hx, rfl⟩⟩
  have himg : (fun u ↦ ‖ψ u‖) '' Metric.closedBall 0 1 = (fun x ↦ |φ x|) '' K := by
    ext r; exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u.ofMinkowski,
        Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp hu, h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨Convex.MinkowskiNormedSpace.toMinkowski K hK x,
        Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hx, h⟩⟩
  rw [← ψ.sSup_unitClosedBall_eq_norm, himg]
  exact le_antisymm (csSup_le (hK.nonempty.image _) habs_le)
    (csSup_le (hK.nonempty.image _) fun _ ⟨x, hx, hy⟩ ↦
      hy ▸ (le_abs_self _).trans (le_csSup ⟨sSup (φ '' K), habs_le⟩ ⟨x, hx, rfl⟩))

/-- **Ball's Plank Theorem for Centrally Symmetric Convex Bodies**: if a centered symmetric convex
body `K` in `E` is covered by finitely many planks `{x | |φ i x - m i| ≤ w i}` (`φ i ≠ 0`,
`0 ≤ w i`), then `1 ≤ ∑ i, w i / sSup (φ i '' K)`. -/
theorem Convex.IsCenteredSymmetricConvexBody.one_le_sum_div_width_of_closedCovers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex.IsCenteredSymmetricConvexBody K)
    {ι : Type*} [Fintype ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, φ i ≠ 0)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : K ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    1 ≤ ∑ i, w i / sSup (φ i '' K) := by
  let e := Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK
  let ψ : ι → StrongDual ℝ (Convex.MinkowskiNormedSpace K hK) :=
    fun i ↦ (φ i).comp e.toContinuousLinearMap
  have hψ_norm : ∀ i, ‖ψ i‖ = sSup (φ i '' K) := fun i ↦ opNorm_comp_minkowski_eq_sSup hK (φ i)
  have hψ_pos : ∀ i, 0 < ‖ψ i‖ := fun i ↦ norm_pos_iff.mpr fun h0 ↦ hφ i <| by
    ext x; have := congrArg (fun f ↦ f (e.symm x)) h0; simpa [ψ, e] using this
  let ψ0 : ι → StrongDual ℝ (Convex.MinkowskiNormedSpace K hK) := fun i ↦ (‖ψ i‖)⁻¹ • ψ i
  have hψ0_norm : ∀ i, ‖ψ0 i‖ = 1 := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hψ_pos i).le),
      inv_mul_cancel₀ (hψ_pos i).ne']
  have hcov' : Metric.closedBall (0 : Convex.MinkowskiNormedSpace K hK) 1 ⊆
      ⋃ i, {u | |ψ0 i u - m i / ‖ψ i‖| ≤ w i / ‖ψ i‖} := fun u hu ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (hcov (Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp hu))
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [Set.mem_ofPred_eq, show ψ0 i u - m i / ‖ψ i‖ = (φ i u.ofMinkowski - m i) / ‖ψ i‖ by
      simp only [ψ0, ψ, e, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Convex.MinkowskiNormedSpace.continuousLinearEquiv_apply,
        smul_eq_mul, div_eq_inv_mul]; ring,
      abs_div, abs_of_pos (hψ_pos i), div_le_div_iff_of_pos_right (hψ_pos i)]
    exact hi
  simpa only [hψ_norm] using NormedSpace.one_le_sum_width_of_closedCovers_closedBall ψ0 hψ0_norm
    (fun i ↦ m i / ‖ψ i‖) (fun i ↦ w i / ‖ψ i‖) (fun i ↦ div_nonneg (hw i) (hψ_pos i).le) hcov'

/-- **Ball's solution to Bang's affine plank conjecture for centrally symmetric convex bodies**:
if centered symmetric `C : ConvexBody E` is closed-covered by a finite plank collection `P`, then
`1 ≤ ∑ p ∈ P, Convex.Plank.relativeWidth C p`. -/
theorem ConvexBody.one_le_sum_relativeWidth_of_closedCovers_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : ConvexBody E} (hC : Convex.IsCenteredSymmetricConvexBody (C : Set E))
    {P : Finset (Convex.Plank E)} (hP : Convex.Plank.ClosedCovers P (C : Set E)) :
    1 ≤ ∑ p ∈ P, Convex.Plank.relativeWidth C p := by
  let φ : P → StrongDual ℝ E := fun p ↦ InnerProductSpace.toDual ℝ E p.val.unitNormal
  have hφ : ∀ p : P, φ p ≠ 0 := fun p h0 ↦ by
    have := congrArg norm h0; simp [φ, p.val.norm_unitNormal] at this
  have hcov : (C : Set E) ⊆ ⋃ p : P, {x : E | |φ p x - p.val.shift| ≤ p.val.width / 2} :=
      fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := (Convex.Plank.closedCovers_iff P (C : Set E)).mp hP x hx
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    rw [Set.mem_ofPred_eq, show φ ⟨p, hp⟩ x = ⟪x, p.unitNormal⟫ by
      simp [φ, InnerProductSpace.toDual_apply_apply, real_inner_comm]]
    exact (Convex.Plank.mem_closedSet_iff p x).mp hxp
  have hsym_sup : ∀ p : P, C.supportFun (-φ p) = C.supportFun (φ p) := fun p ↦ by
    simp only [ConvexBody.supportFun_def]; congr 1; ext y; constructor <;>
      · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hC.neg_mem hx, by simp⟩
  refine (hC.one_le_sum_div_width_of_closedCovers φ hφ (fun p ↦ p.val.shift)
    (fun p ↦ p.val.width / 2) (fun p ↦ div_nonneg p.val.width_nonneg zero_le_two) hcov).trans_eq ?_
  rw [← Finset.sum_coe_sort P (fun p ↦ Convex.Plank.relativeWidth C p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Convex.Plank.relativeWidth_def, ConvexBody.width_def, hsym_sup p, ← two_mul,
    ← ConvexBody.supportFun_def]
  exact (div_div _ _ _).trans (by rw [mul_comm])

private lemma exists_norm_le_one_abs_apply_sub_ge_fin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1) :
    ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ ∀ i, w i ≤ |φ (x i) - m i| := by
  have hex : ∀ i, ∃ ψ : StrongDual ℝ E, ‖ψ‖ = 1 ∧ ψ (x i) = 1 := fun i ↦ by
    obtain ⟨ψ, hψn, hψx⟩ := exists_dual_vector ℝ (x i) (by rw [← norm_ne_zero_iff, hx i]; norm_num)
    exact ⟨ψ, hψn, by simpa [hx i] using hψx⟩
  choose ψ hψ_norm hψ_one using hex
  let A : Matrix ι ι ℝ := Matrix.of fun i j ↦ ψ j (x i)
  obtain ⟨lam, hl1, hsep⟩ :=
    Matrix.exists_l1_le_one_abs_sub_ge (A := A) (fun i ↦ by simp [A, hψ_one i]) m w hw hsum
  refine ⟨∑ j : ι, lam j • ψ j, (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, hψ_norm j, mul_one]).trans hl1), fun i ↦ ?_⟩
  simpa only [sum_apply, smul_apply, smul_eq_mul, A, Matrix.of_apply, mul_comm (lam _)] using hsep i

/-- **Multiple Hahn–Banach Theorem** (`cor:ball`): for any real normed space `E`, unit vectors
`x : ι → E`, shifts `m`, and summable nonnegative `w` with `∑' i, w i ≤ 1`, there exists
`φ : StrongDual ℝ E` with `‖φ‖ ≤ 1` and `w i ≤ |φ (x i) - m i|` for every `i`. -/
theorem StrongDual.exists_norm_le_one_abs_apply_sub_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : Summable w) (hsum : ∑' i, w i ≤ 1) :
    ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ ∀ i, w i ≤ |φ (x i) - m i| := by
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  let F : ι → Set (WeakDual ℝ E) := fun i ↦ {φ | w i ≤ |φ (x i) - m i|}
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
    isClosed_le continuous_const
      ((WeakDual.continuous_eval continuous_id (x i)).sub continuous_const).abs
  have hfip : ∀ s : Finset ι, (K ∩ ⋂ i ∈ s, F i).Nonempty := fun s ↦ by
    obtain ⟨φ, hφ_norm, hφ_sep⟩ := exists_norm_le_one_abs_apply_sub_ge_fin
      (fun i : s ↦ x i.val) (fun i ↦ hx i.val) (fun i ↦ m i.val) (fun i ↦ w i.val)
          (fun i ↦ hw i.val)
      (((Finset.sum_coe_sort s w).trans_le (hw_sum.sum_le_tsum s fun i _ ↦ hw i)).trans hsum)
    exact ⟨StrongDual.toWeakDual φ, mem_closedBall_zero_iff.mpr hφ_norm,
      Set.mem_iInter₂.mpr fun i hi ↦ hφ_sep ⟨i, hi⟩⟩
  obtain ⟨φ, hφK, hφF⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).inter_iInter_nonempty F hF_closed hfip
  exact ⟨WeakDual.toStrongDual φ, mem_closedBall_zero_iff.mp hφK, fun i ↦ Set.mem_iInter.mp hφF i⟩

end SymmetricBodyAndMultipleHB

/-! ### 6. Sharpness and non-vacuity witnesses on $\ell_1^2$ -/

section Witnesses

/-- The `i`-th coordinate functional on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
noncomputable def NormedSpace.coordDualL1FinTwo (i : Fin 2) :
    StrongDual ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) i

@[simp]
lemma NormedSpace.coordDualL1FinTwo_apply (i : Fin 2) (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    NormedSpace.coordDualL1FinTwo i x = x i := rfl

/-- Each coordinate functional on $\ell_1^2$ has operator norm `1`. -/
theorem NormedSpace.norm_coordDualL1FinTwo (i : Fin 2) :
    ‖NormedSpace.coordDualL1FinTwo i‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, NormedSpace.coordDualL1FinTwo_apply]; exact PiLp.norm_apply_le x i) (by
    simpa [NormedSpace.coordDualL1FinTwo_apply, PiLp.norm_single, PiLp.single_apply] using
      (NormedSpace.coordDualL1FinTwo i).le_opNorm (PiLp.single 1 i (1 : ℝ)))

private lemma l1FinTwo_abs_add_le_one {x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)}
    (hx : x ∈ Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1) : |x 0| + |x 1| ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp hx
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs] using h

/-- Sharpness covering witness on $\ell_1^2$: the planks `{x | |x i| ≤ 1/2}` cover the unit ball. -/
theorem NormedSpace.closedCovers_closedBall_coordDualL1FinTwo_half :
    Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 ⊆
      ⋃ i : Fin 2, {x | |NormedSpace.coordDualL1FinTwo i x - 0| ≤ (1 / 2 : ℝ)} := fun x hx ↦ by
  have := l1FinTwo_abs_add_le_one hx
  exact (le_or_gt |x 0| (1 / 2)).elim (fun h0 ↦ Set.mem_iUnion.mpr ⟨0, by simpa using h0⟩)
    fun h0 ↦ Set.mem_iUnion.mpr ⟨1, by simp; linarith⟩

/-- Non-vacuity witness on $\ell_1^2$: `(1/2, 1/2)` attains `1/2 ≤ |x i|` for both coordinates. -/
theorem NormedSpace.exists_mem_closedBall_coordDualL1FinTwo_half :
    ∃ x ∈ Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1,
      ∀ i : Fin 2, (1 / 2 : ℝ) ≤ |NormedSpace.coordDualL1FinTwo i x - 0| :=
  ⟨WithLp.toLp 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)), by
    rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num,
    fun i ↦ by simp [NormedSpace.coordDualL1FinTwo_apply]⟩

/-- Sharpness refutation on $\ell_1^2$: no point of the unit ball satisfies `c ≤ |x i|` for
both `i : Fin 2` when `c > 1/2`. -/
theorem NormedSpace.not_exists_mem_closedBall_coordDualL1FinTwo_of_gt_half {c : ℝ}
    (hc : 1 / 2 < c) :
    ¬ ∃ x ∈ Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1,
        ∀ i : Fin 2, c ≤ |NormedSpace.coordDualL1FinTwo i x - 0| := fun ⟨x, hx, hge⟩ ↦ by
  linarith [l1FinTwo_abs_add_le_one hx, show c ≤ |x 0| by simpa using hge 0,
    show c ≤ |x 1| by simpa using hge 1]

end Witnesses
