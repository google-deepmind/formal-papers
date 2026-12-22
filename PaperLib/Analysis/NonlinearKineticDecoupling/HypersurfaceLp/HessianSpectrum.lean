module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.ModelQuadratic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Diagonalization of Nondegenerate Symmetric Hessians

Establishes quantitative symmetric Hessian diagonalization in `ℝ^m` both for general
nondegenerate symmetric matrices with operator-norm and determinant bounds and for small
perturbations of the model quadratic involution `J_s`.

## Main declarations

* `matMulLp`: action of a real `m × m` matrix on `EuclideanSpace ℝ (Fin m)`.
* `symmetric_diagonalize_of_det_bound`: spectral diagonalization of a symmetric matrix `H` with
  `‖H u‖ ≤ M_H * ‖u‖` and `|det H| ≥ K⁻¹` to `modelQuadInvolution m s` with `‖T‖ ≤ √(K * M_H^(m-1))`
  and `‖T⁻¹‖ ≤ √M_H`.
* `perturbed_involution_diagonalize`: signature-preserving diagonalization of any symmetric `H`
  within bilinear distance `1/4` of `modelQuadInvolution m s`, with `‖T‖, ‖T⁻¹‖ ≤ 2`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

section SymmetricDiagonalization

/-- Action of a real `m × m` matrix `H` on `EuclideanSpace ℝ (Fin m)`. -/
def matMulLp {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Matrix.mulVec H v.ofLp)

/-- Coordinate evaluation of `matMulLp H v` as the matrix-vector product `H *ᵥ v`. -/
@[simp]
lemma matMulLp_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    matMulLp H v i = Matrix.mulVec H v.ofLp i := rfl

/-- Additivity of `matMulLp H` in its vector argument. -/
@[simp]
lemma matMulLp_add {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    matMulLp H (u + v) = matMulLp H u + matMulLp H v := by
  ext i; simp [matMulLp, Matrix.mulVec_add]

/-- Homogeneity of `matMulLp H` with respect to real scalar multiplication. -/
@[simp]
lemma matMulLp_smul {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulLp H (c • v) = c • matMulLp H v := by
  ext i; simp [matMulLp, Matrix.mulVec_smul]

/-- `matMulLp H` preserves vector differences. -/
@[simp]
lemma matMulLp_sub {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    matMulLp H (u - v) = matMulLp H u - matMulLp H v := by
  ext i; simp [matMulLp, Matrix.mulVec_sub]

/-- `matMulLp H` maps the zero vector to zero. -/
@[simp]
lemma matMulLp_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    matMulLp H 0 = 0 := by
  ext i; simp [matMulLp]

/-- `matMulLp H` commutes with finite sums of vectors. -/
lemma matMulLp_sum {ι : Type*} {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin m)) :
    matMulLp H (∑ i ∈ s, v i) = ∑ i ∈ s, matMulLp H (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, matMulLp_add, ih]

/-- Core spectral diagonalization of a symmetric matrix `H` whose eigenvalues satisfy
`lamMin ≤ |λ_k| ≤ lamMax` (`0 < lamMin`, `0 ≤ lamMax`): produces a `ContinuousLinearEquiv` `T`
mapping the quadratic form of `H` to `modelQuadInvolution m s` where `s` is the number of
positive eigenvalues of `H`. -/
private lemma symmetric_diagonalize_core {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) {lamMin lamMax : ℝ} (hmin_pos : 0 < lamMin) (hmax_nn : 0 ≤ lamMax)
    (hspec : ∀ k : Fin m,
      lamMin ≤ |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues k| ∧
      |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues k| ≤ lamMax) :
    (Finset.univ.filter fun k : Fin m ↦
      0 < (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues k).card ≤ m ∧
    ∃ T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ u v, ⟪T u, matMulLp H (T v)⟫ =
        ⟪modelQuadInvolution m (Finset.univ.filter fun k : Fin m ↦
          0 < (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues k).card u, v⟫) ∧
      (∀ u, ‖T u‖ ≤ (Real.sqrt lamMin)⁻¹ * ‖u‖) ∧
      (∀ v, ‖T.symm v‖ ≤ Real.sqrt lamMax * ‖v‖) := by
  classical
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  let lam : Fin m → ℝ := hHerm.eigenvalues
  let w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := hHerm.eigenvectorBasis
  let P_pos : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 0 < lam k
  let s : ℕ := P_pos.card
  have hs_le : s ≤ m := by
    calc s = P_pos.card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m
  have hP_compl_card : (P_posᶜ : Finset (Fin m)).card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin]
  -- Build a bijection `σ : Fin m ≃ Fin m` sending `{i | i.1 < s}` onto `P_pos`.
  let e_pos : Fin s ≃ {k : Fin m // k ∈ P_pos} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let e_neg : Fin (m - s) ≃ {k : Fin m // k ∉ P_pos} :=
    (Fintype.equivFinOfCardEq (by
      have hc : Fintype.card {k : Fin m // k ∉ P_pos} = (P_posᶜ : Finset (Fin m)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mpr hx⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mp hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hc, hP_compl_card])).symm
  let e_cast : Fin m ≃ Fin (s + (m - s)) := finCongr (by omega)
  let σ : Fin m ≃ Fin m :=
    e_cast.trans (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr e_pos e_neg).trans (Equiv.sumCompl (· ∈ P_pos))))
  have hσ_pos_iff : ∀ i : Fin m, 0 < lam (σ i) ↔ i.val < s := fun i ↦ by
    have hmem : σ i ∈ P_pos ↔ i.val < s := by
      dsimp [σ, e_cast]
      by_cases hlt : i.val < s
      · have hsum : finSumFinEquiv.symm (finCongr (by omega : m = s + (m - s)) i) =
            Sum.inl ⟨i.val, hlt⟩ := by
          apply finSumFinEquiv.injective
          ext; simp [finSumFinEquiv_apply_left]
        rw [hsum]
        simp [hlt, (e_pos ⟨i.val, hlt⟩).property]
      · have hge : s ≤ i.val := Nat.le_of_not_lt hlt
        have hsum : finSumFinEquiv.symm (finCongr (by omega : m = s + (m - s)) i) =
            Sum.inr ⟨i.val - s, by omega⟩ := by
          apply finSumFinEquiv.injective
          ext; simp [finSumFinEquiv_apply_right]; omega
        rw [hsum]
        simp [hlt, (e_neg ⟨i.val - s, by omega⟩).property]
    simpa [P_pos] using hmem
  have hlam_ne : ∀ k : Fin m, lam k ≠ 0 := fun k hk ↦ by
    have h1 : lamMin ≤ |lam k| := (hspec k).1
    rw [hk, abs_zero] at h1
    linarith
  have hsqrt_pos : ∀ k : Fin m, 0 < Real.sqrt |lam k| :=
    fun k ↦ Real.sqrt_pos.mpr (abs_pos.mpr (hlam_ne k))
  have hw_mul : ∀ k : Fin m, matMulLp H (w k) = lam k • w k := fun k ↦ by
    ext j
    have hmul := congrFun (hHerm.mulVec_eigenvectorBasis k) j
    simpa [matMulLp_apply, w, lam] using hmul
  -- Construct `T` sending `e_i ↦ (√|lam (σ i)|)⁻¹ • w (σ i)`.
  let T_le : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun u ↦ ∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i)
      invFun := fun v ↦ WithLp.toLp 2 fun i : Fin m ↦ Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring
      left_inv := fun u ↦ by
        ext j
        simp only [inner_sum, inner_smul_right, w.inner_eq_ite]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one, ← mul_assoc,
            mul_inv_cancel₀ (hsqrt_pos (σ j)).ne', one_mul]
        · intro i _ hij
          have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      right_inv := fun v ↦ by
        have h1 : ∀ i : Fin m,
            ((Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫)) • w (σ i) =
              ⟪w (σ i), v⟫ • w (σ i) := fun i ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ (hsqrt_pos (σ i)).ne', one_mul]
        simp_rw [h1]
        rw [Equiv.sum_comp σ (fun k ↦ ⟪w k, v⟫ • w k)]
        simpa [OrthonormalBasis.repr_apply_apply] using w.sum_repr v }
  let T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    T_le.toContinuousLinearEquiv
  refine ⟨hs_le, T, ?_, ?_, ?_⟩
  · -- Quadratic form identity `⟪T u, matMulLp H (T v)⟫ = ⟪modelQuadInvolution m s u, v⟫`.
    intro u v
    have hHTv : matMulLp H (T v) =
        ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j) := by
      change matMulLp H (∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j) • w (σ j)) = _
      rw [matMulLp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [matMulLp_smul, hw_mul, smul_smul]
    rw [hHTv]
    change ⟪∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
        ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j)⟫ = _
    rw [sum_inner]
    have hterm : ∀ i : Fin m,
        ⟪((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
            ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * v j * lam (σ j)) • w (σ j)⟫ =
          (if i.val < s then (1 : ℝ) else -1) * u i * v i := fun i ↦ by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, w.inner_eq_one, RCLike.conj_to_real, mul_one]
        have hsq : (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ = |lam (σ i)|⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
        have hsign : |lam (σ i)|⁻¹ * lam (σ i) = if i.val < s then (1 : ℝ) else -1 := by
          by_cases hlt : i.val < s
          · have hpos : 0 < lam (σ i) := (hσ_pos_iff i).mpr hlt
            rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
            simp [hlt]
          · have hle : lam (σ i) ≤ 0 := not_lt.mp (fun hp ↦ hlt ((hσ_pos_iff i).mp hp))
            have hneg : lam (σ i) < 0 := lt_of_le_of_ne hle (hlam_ne (σ i))
            rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
            simp [hlt]
        calc (Real.sqrt |lam (σ i)|)⁻¹ * u i * ((Real.sqrt |lam (σ i)|)⁻¹ * v i * lam (σ i))
            = (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ * lam (σ i) * u i * v i := by
              ring
          _ = |lam (σ i)|⁻¹ * lam (σ i) * u i * v i := by rw [hsq]
          _ = (if i.val < s then (1 : ℝ) else -1) * u i * v i := by rw [hsign]
      · intro j _ hji
        have hne : σ i ≠ σ j := fun h ↦ hji (σ.injective h).symm
        rw [inner_smul_left, inner_smul_right, w.inner_eq_zero hne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hterm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_trivial, modelQuadInvolution_apply, modelQuadSign_def]
    split_ifs <;> ring
  · -- Operator norm bound `‖T u‖ ≤ (√lamMin)⁻¹ * ‖u‖`.
    intro u
    have hsq : ‖T u‖ ^ 2 ≤ ((Real.sqrt lamMin)⁻¹ * ‖u‖) ^ 2 := by
      have hT_norm : ‖T u‖ ^ 2 = ∑ i : Fin m, |lam (σ i)|⁻¹ * (u i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ i : Fin m, ((Real.sqrt |lam (σ i)|)⁻¹ * u i) • w (σ i),
            ∑ j : Fin m, ((Real.sqrt |lam (σ j)|)⁻¹ * u j) • w (σ j)⟫ = _
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, w.inner_eq_one, RCLike.conj_to_real, mul_one]
          have hsq' : (Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹ = |lam (σ i)|⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
          calc (Real.sqrt |lam (σ i)|)⁻¹ * u i * ((Real.sqrt |lam (σ i)|)⁻¹ * u i)
              = ((Real.sqrt |lam (σ i)|)⁻¹ * (Real.sqrt |lam (σ i)|)⁻¹) * (u i) ^ 2 := by ring
            _ = |lam (σ i)|⁻¹ * (u i) ^ 2 := by rw [hsq']
        · intro j _ hji
          have hne : σ i ≠ σ j := fun h ↦ hji (σ.injective h).symm
          rw [inner_smul_left, inner_smul_right, w.inner_eq_zero hne, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hT_norm, mul_pow, inv_pow, Real.sq_sqrt hmin_pos.le, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos (hspec (σ i)).1) (sq_nonneg _)
    have hnn : 0 ≤ (Real.sqrt lamMin)⁻¹ * ‖u‖ := by positivity
    nlinarith [norm_nonneg (T u)]
  · -- Inverse operator norm bound `‖T.symm v‖ ≤ √lamMax * ‖v‖`.
    intro v
    have hsq : ‖T.symm v‖ ^ 2 ≤ (Real.sqrt lamMax * ‖v‖) ^ 2 := by
      have hTs_norm : ‖T.symm v‖ ^ 2 = ∑ i : Fin m, |lam (σ i)| * ⟪w (σ i), v⟫ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (Real.sqrt |lam (σ i)| * ⟪w (σ i), v⟫) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      have hparseval : ∑ i : Fin m, ⟪w (σ i), v⟫ ^ 2 = ‖v‖ ^ 2 := by
        rw [Equiv.sum_comp σ (fun k ↦ ⟪w k, v⟫ ^ 2)]
        have hrepr := EuclideanSpace.real_norm_sq_eq (w.repr v)
        rw [w.repr.norm_map] at hrepr
        simpa [OrthonormalBasis.repr_apply_apply] using hrepr.symm
      rw [hTs_norm, mul_pow, Real.sq_sqrt hmax_nn, ← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hspec (σ i)).2 (sq_nonneg _)
    have hnn : 0 ≤ Real.sqrt lamMax * ‖v‖ := by positivity
    nlinarith [norm_nonneg (T.symm v)]

/-- Quantitative spectral diagonalization of any symmetric `m × m` matrix `H` (`m ≥ 1`) with
operator bound `‖H u‖ ≤ M_H * ‖u‖` and determinant lower bound `K⁻¹ ≤ |det H|`. -/
theorem symmetric_diagonalize_of_det_bound {m : ℕ} (_hm : 1 ≤ m)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    {K M_H : ℝ} (hK : 1 ≤ K) (hMH : 1 ≤ M_H)
    (hbound : ∀ u, ‖matMulLp H u‖ ≤ M_H * ‖u‖) (hdet : K⁻¹ ≤ |H.det|) :
    ∃ s : ℕ, s ≤ m ∧ ∃ T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ u v, ⟪T u, matMulLp H (T v)⟫ = ⟪modelQuadInvolution m s u, v⟫) ∧
      (∀ u, ‖T u‖ ≤ Real.sqrt (K * M_H ^ (m - 1)) * ‖u‖) ∧
      (∀ v, ‖T.symm v‖ ≤ Real.sqrt M_H * ‖v‖) := by
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  let lam := hHerm.eigenvalues
  let w := hHerm.eigenvectorBasis
  have hK_pos : 0 < K := by linarith
  have hMH_pos : 0 < M_H := by linarith
  have hlam_up : ∀ k : Fin m, |lam k| ≤ M_H := fun k ↦ by
    have hmul : matMulLp H (w k) = lam k • w k := by
      ext j
      simpa [matMulLp_apply, w, lam] using congrFun (hHerm.mulVec_eigenvectorBasis k) j
    have h1 := hbound (w k)
    rw [hmul, norm_smul, Real.norm_eq_abs, w.norm_eq_one, mul_one, mul_one] at h1
    exact h1
  let lamMin : ℝ := (K * M_H ^ (m - 1))⁻¹
  have hmin_pos : 0 < lamMin := by dsimp [lamMin]; positivity
  have hlam_low : ∀ k : Fin m, lamMin ≤ |lam k| := fun k ↦ by
    have hdet_eq : |H.det| = ∏ j : Fin m, |lam j| := by
      simpa [lam] using (congrArg abs hHerm.det_eq_prod_eigenvalues).trans (Finset.abs_prod _ _)
    have hprod_split : ∏ j : Fin m, |lam j| = |lam k| * ∏ j ∈ Finset.univ.erase k, |lam j| :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ |lam j|) (Finset.mem_univ k)).symm
    have hrest_le : ∏ j ∈ Finset.univ.erase k, |lam j| ≤ M_H ^ (m - 1) := by
      calc ∏ j ∈ Finset.univ.erase k, |lam j|
          ≤ ∏ _j ∈ Finset.univ.erase k, M_H :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hlam_up j)
        _ = M_H ^ (Finset.univ.erase k).card := Finset.prod_const M_H
        _ = M_H ^ (m - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have h1 : K⁻¹ ≤ |lam k| * M_H ^ (m - 1) := by
      calc K⁻¹ ≤ |H.det| := hdet
        _ = |lam k| * ∏ j ∈ Finset.univ.erase k, |lam j| := by rw [hdet_eq, hprod_split]
        _ ≤ |lam k| * M_H ^ (m - 1) := mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hMH_pos.le (m - 1)))
    rw [mul_assoc, mul_inv_cancel₀ (pow_pos hMH_pos (m - 1)).ne', mul_one, ← mul_inv] at hmul
    simpa [lamMin, mul_comm] using hmul
  obtain ⟨hs, T, hform, hT, hTs⟩ :=
    symmetric_diagonalize_core hH hmin_pos hMH_pos.le (fun k ↦ ⟨hlam_low k, hlam_up k⟩)
  refine ⟨_, hs, T, hform, fun u ↦ ?_, hTs⟩
  have hsq_eq : (Real.sqrt lamMin)⁻¹ = Real.sqrt (K * M_H ^ (m - 1)) := by
    dsimp [lamMin]
    rw [Real.sqrt_inv, inv_inv]
  rw [← hsq_eq]
  exact hT u

/-- Signature-preserving diagonalization of a symmetric matrix `H` within bilinear distance `1/4`
of `modelQuadInvolution m s`: produces `T : ℝ^m ≃L[ℝ] ℝ^m` with `Tᵀ H T = J_s` and
`‖T‖, ‖T⁻¹‖ ≤ 2`. -/
theorem perturbed_involution_diagonalize {m s : ℕ} (hs : s ≤ m)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    (hclose : ∀ u v, |⟪u, matMulLp H v⟫ - ⟪modelQuadInvolution m s u, v⟫| ≤
      (1 / 4 : ℝ) * ‖u‖ * ‖v‖) :
    ∃ T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ u v, ⟪T u, matMulLp H (T v)⟫ = ⟪modelQuadInvolution m s u, v⟫) ∧
      (∀ u, ‖T u‖ ≤ 2 * ‖u‖) ∧ (∀ v, ‖T.symm v‖ ≤ 2 * ‖v‖) := by
  classical
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  let lam := hHerm.eigenvalues
  let w := hHerm.eigenvectorBasis
  have hw_mul : ∀ k : Fin m, matMulLp H (w k) = lam k • w k := fun k ↦ by
    ext j; simpa [matMulLp_apply, w, lam] using congrFun (hHerm.mulVec_eigenvectorBasis k) j
  -- Every eigenvalue satisfies `3/4 ≤ |lam k| ≤ 5/4`.
  have hspec : ∀ k : Fin m, (3 / 4 : ℝ) ≤ |lam k| ∧ |lam k| ≤ (5 / 4 : ℝ) := fun k ↦ by
    let d : EuclideanSpace ℝ (Fin m) := matMulLp H (w k) - modelQuadInvolution m s (w k)
    have hd_le : ‖d‖ ≤ 1 / 4 := by
      have h1 := hclose d (w k)
      have hcomm : ⟪modelQuadInvolution m s d, w k⟫ = ⟪d, modelQuadInvolution m s (w k)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_trivial, modelQuadInvolution_apply]
        ring
      have hd_sq : ⟪d, matMulLp H (w k)⟫ - ⟪modelQuadInvolution m s d, w k⟫ = ‖d‖ ^ 2 := by
        rw [hcomm, ← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hd_sq, abs_of_nonneg (sq_nonneg ‖d‖), w.norm_eq_one, mul_one] at h1
      nlinarith [norm_nonneg d]
    have hJw_norm : ‖modelQuadInvolution m s (w k)‖ = 1 := by
      have hsq : ‖modelQuadInvolution m s (w k)‖ ^ 2 = ‖w k‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [modelQuadInvolution_apply, modelQuadSign_def]
        split_ifs <;> ring
      rw [w.norm_eq_one, one_pow] at hsq
      nlinarith [norm_nonneg (modelQuadInvolution m s (w k))]
    have hHw_norm : ‖matMulLp H (w k)‖ = |lam k| := by
      rw [hw_mul, norm_smul, Real.norm_eq_abs, w.norm_eq_one, mul_one]
    have hlow : ‖modelQuadInvolution m s (w k)‖ ≤ ‖matMulLp H (w k)‖ + ‖d‖ := by
      have heq : modelQuadInvolution m s (w k) = matMulLp H (w k) - d := by dsimp [d]; abel
      rw [heq]; exact norm_sub_le _ _
    have hup : ‖matMulLp H (w k)‖ ≤ ‖modelQuadInvolution m s (w k)‖ + ‖d‖ := by
      have heq : matMulLp H (w k) = modelQuadInvolution m s (w k) + d := by dsimp [d]; abel
      rw [heq]; exact norm_add_le _ _
    rw [hJw_norm, hHw_norm] at hlow hup
    exact ⟨by linarith, by linarith⟩
  -- Prove signature invariance: `(Finset.univ.filter fun k ↦ 0 < lam k).card = s`.
  let P_pos : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 0 < lam k
  let P_neg : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ lam k < 0
  have hpart : P_pos.card + P_neg.card = m := by
    have hdisj : Disjoint P_pos P_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hunion : P_pos ∪ P_neg = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P_pos,
        P_neg]
      have hne : lam k ≠ 0 := fun h0 ↦ by
        have := (hspec k).1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hH_expand : ∀ u : EuclideanSpace ℝ (Fin m),
      ⟪u, matMulLp H u⟫ = ∑ k : Fin m, lam k * ⟪w k, u⟫ ^ 2 := fun u ↦ by
    have hu_eq : u = ∑ k : Fin m, ⟪w k, u⟫ • w k := by
      simpa [OrthonormalBasis.repr_apply_apply] using (w.sum_repr u).symm
    have hHu : matMulLp H u = ∑ k : Fin m, (⟪w k, u⟫ * lam k) • w k := by
      conv_lhs => rw [hu_eq]
      rw [matMulLp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [matMulLp_smul, hw_mul, smul_smul]
    rw [hHu, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, real_inner_comm]; ring
  let V_pos : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range fun i : {i : Fin m // i.val < s} ↦ EuclideanSpace.single i.val
        (1 : ℝ))
  let V_neg : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range fun i : {i : Fin m // s ≤
        i.val} ↦ EuclideanSpace.single i.val (1 : ℝ))
  let W_pos : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range fun k : {k : Fin m // 0 < lam k} ↦ w k.val)
  let W_neg : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range fun k : {k : Fin m // lam k < 0} ↦ w k.val)
  have hfin_Vpos : Module.finrank ℝ V_pos = s := by
    have hli : LinearIndependent ℝ (fun i : {i : Fin m // i.val < s} ↦
        EuclideanSpace.single i.val (1 : ℝ)) :=
      EuclideanSpace.orthonormal_single.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {i : Fin m // i.val < s} =
        (Finset.univ.filter fun i : Fin m ↦ i.val < s).card := Fintype.card_subtype _
    rw [hcard]
    have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < s).card = s := by
      have heq : (Finset.univ.filter fun i : Fin m ↦ i.val < s) =
          (Finset.univ : Finset (Fin s)).map
            ⟨fun j : Fin s ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hbij
  have hfin_Vneg : Module.finrank ℝ V_neg = m - s := by
    have hli : LinearIndependent ℝ (fun i : {i : Fin m // s ≤ i.val} ↦
        EuclideanSpace.single i.val (1 : ℝ)) :=
      EuclideanSpace.orthonormal_single.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ i.val < s)
        (Finset.univ.filter fun i : Fin m ↦ s ≤ i.val) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hun : (Finset.univ.filter fun i : Fin m ↦ i.val < s) ∪
        (Finset.univ.filter fun i : Fin m ↦ s ≤ i.val) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have htot : (Finset.univ.filter fun i : Fin m ↦ i.val < s).card +
        (Finset.univ.filter fun i : Fin m ↦ s ≤ i.val).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have h1 : (Finset.univ.filter fun i : Fin m ↦ i.val < s).card = s := by
      have hli0 : LinearIndependent ℝ (fun i : {i : Fin m // i.val < s} ↦
          EuclideanSpace.single i.val (1 : ℝ)) :=
        EuclideanSpace.orthonormal_single.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [← Fintype.card_subtype, ← finrank_span_eq_card hli0]
      exact hfin_Vpos
    omega
  have hfin_Wpos : Module.finrank ℝ W_pos = P_pos.card := by
    have hli : LinearIndependent ℝ (fun k : {k : Fin m // 0 < lam k} ↦ w k.val) :=
      w.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
  have hfin_Wneg : Module.finrank ℝ W_neg = P_neg.card := by
    have hli : LinearIndependent ℝ (fun k : {k : Fin m // lam k < 0} ↦ w k.val) :=
      w.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
  have hVpos_J : ∀ u ∈ V_pos, modelQuadInvolution m s u = u := fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2])
      (fun c _ _ h1 ↦ by rw [map_smul, h1]) hu
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    ext j
    simp only [modelQuadInvolution_apply, EuclideanSpace.single]
    by_cases hji : j = i
    · subst hji; simp [modelQuadSign_def, hi]
    · simp [hji]
  have hVneg_J : ∀ u ∈ V_neg, modelQuadInvolution m s u = -u := fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, neg_add])
      (fun c _ _ h1 ↦ by rw [map_smul, h1, smul_neg]) hu
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    ext j
    simp only [modelQuadInvolution_apply, PiLp.neg_apply, EuclideanSpace.single]
    by_cases hji : j = i
    · have hnot : ¬ i.val < s := by omega
      subst hji; simp [modelQuadSign_def, hnot]
    · simp [hji]
  have hWneg_orth : ∀ u ∈ W_neg, ∀ k : Fin m, 0 < lam k → ⟪w k, u⟫ = 0 := fun u hu k hk ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hu
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact w.inner_eq_zero (fun hkj ↦ by rw [hkj] at hk; linarith)
  have hWpos_orth : ∀ u ∈ W_pos, ∀ k : Fin m, lam k < 0 → ⟪w k, u⟫ = 0 := fun u hu k hk ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hu
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact w.inner_eq_zero (fun hkj ↦ by rw [hkj] at hk; linarith)
  have hinf1 : V_pos ⊓ W_neg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u ⟨huV, huW⟩
    have hlow : (3 / 4 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, matMulLp H u⟫ := by
      have h1 := (abs_le.mp (hclose u u)).1
      rw [hVpos_J u huV, real_inner_self_eq_norm_sq] at h1
      linarith
    have hup : ⟪u, matMulLp H u⟫ ≤ 0 := by
      rw [hH_expand u]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hk : 0 < lam k
      · rw [hWneg_orth u huW k hk]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hk) (sq_nonneg _)
    have hnorm0 : ‖u‖ = 0 := by nlinarith [sq_nonneg ‖u‖, norm_nonneg u]
    exact norm_eq_zero.mp hnorm0
  have hinf2 : V_neg ⊓ W_pos = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u ⟨huV, huW⟩
    have hup : ⟪u, matMulLp H u⟫ ≤ -(3 / 4 : ℝ) * ‖u‖ ^ 2 := by
      have h1 := (abs_le.mp (hclose u u)).2
      rw [hVneg_J u huV, inner_neg_left, real_inner_self_eq_norm_sq] at h1
      linarith
    have hlow : 0 ≤ ⟪u, matMulLp H u⟫ := by
      rw [hH_expand u]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      by_cases hk : lam k < 0
      · rw [hWpos_orth u huW k hk]; simp
      · exact mul_nonneg (not_lt.mp hk) (sq_nonneg _)
    have hnorm0 : ‖u‖ = 0 := by nlinarith [sq_nonneg ‖u‖, norm_nonneg u]
    exact norm_eq_zero.mp hnorm0
  have hs_le_pos : s ≤ P_pos.card := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V_pos W_neg
    rw [hinf1, finrank_bot, add_zero, hfin_Vpos, hfin_Wneg] at h1
    have hle : Module.finrank ℝ ↥(V_pos ⊔ W_neg) ≤ m := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (V_pos ⊔ W_neg)
    omega
  have hpos_le_s : P_pos.card ≤ s := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V_neg W_pos
    rw [hinf2, finrank_bot, add_zero, hfin_Vneg, hfin_Wpos] at h1
    have hle : Module.finrank ℝ ↥(V_neg ⊔ W_pos) ≤ m := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (V_neg ⊔ W_pos)
    omega
  have hs_eq : P_pos.card = s := le_antisymm hpos_le_s hs_le_pos
  obtain ⟨_, T, hform, hT, hTs⟩ :=
    symmetric_diagonalize_core hH (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) ≤ 5 / 4) hspec
  rw [show (Finset.univ.filter fun k : Fin m ↦ 0 < hHerm.eigenvalues k).card = s from hs_eq]
    at hform
  refine ⟨T, hform, fun u ↦ (hT u).trans ?_, fun v ↦ (hTs v).trans ?_⟩
  · have h1 : (Real.sqrt (3 / 4 : ℝ))⁻¹ ≤ 2 := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4 : ℝ) := by
        have : ((1 / 2 : ℝ) ^ 2) ≤ 3 / 4 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt this
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
      rw [one_div, inv_inv] at hinv; exact hinv
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
  · have h2 : Real.sqrt (5 / 4 : ℝ) ≤ 2 := by
      have : (5 / 4 : ℝ) ≤ 2 ^ 2 := by norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg v)

end SymmetricDiagonalization

end MeasureTheory
