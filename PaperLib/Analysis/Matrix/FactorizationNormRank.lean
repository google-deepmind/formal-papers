module

public import PaperLib.Analysis.Matrix.FactorizationNorm
public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.GrothendieckFactorization
import PaperLib.Geometry.Convex.NonSymmetricJohn
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Low-Rank Factorization ($\gamma_2$) and Hadamard Operator Norm Bounds

This module proves the low-rank bound on the matrix factorization ($\gamma_2$) norm via symmetric
John's ellipsoid (`Convex.exists_affineEquiv_isAffineJohnPosition`) and derives the resulting
low-rank Hadamard / Schur-multiplier spectral norm inequality:

1. **Low-rank $\gamma_2$ bound (`Matrix.gammaTwoNorm_le_sqrt_rank_mul_max_abs`)**: for any
   finite real matrix $A \in \mathbb{R}^{m \times n}$ with $\mathrm{rank}(A) \le k$ and
   $|A_{ij}| \le M$ ($M \ge 0$), $\gamma_2(A) \le \sqrt{k}\,M$.
2. **Low-rank Hadamard operator-norm bound (`Matrix.l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs`)**:
   combining `Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul`,
   `Matrix.schurMultiplierNorm_le_gammaTwoNorm`, and `Matrix.gammaTwoNorm_le_sqrt_rank_mul_max_abs`
   yields $\|A \odot B\| \le \sqrt{k}\,M\,\|B\|$.
3. **Sharpness and rank-one witnesses**: tightness on the $2 \times 2$ Hadamard matrix
   `Matrix.hadamardTwoMatrix ℝ` (`Matrix.gammaTwoNorm_le_sqrt_rank_mul_max_abs_sharp_hadamardTwo`)
   and a rank-one `Fin 2 × Fin 2` witness (`Matrix.gammaTwoNorm_rank_one_fin_two_witness`).

## Main declarations

* `Matrix.gammaTwoNorm_le_sqrt_rank_mul_max_abs`
* `Matrix.l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs`
* `Matrix.gammaTwoNorm_le_sqrt_rank_mul_max_abs_sharp_hadamardTwo`
* `Matrix.gammaTwoNorm_rank_one_fin_two_witness`

## References

* Tianming Wang, Ke Wei, *Leave-One-Out Analysis for Nonconvex Robust Matrix Completion with
  General Thresholding Functions*, arXiv:2407.19446 (2025) (source licensed under CC BY 4.0).
-/

public section
open scoped Pointwise

noncomputable section

open Finset NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace

namespace Matrix

section GammaTwoRank

private lemma isAffineJohnPosition_symm_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK_symm : -K = K)
    (hK_conv : Convex ℝ K) (e : E ≃ᵃ[ℝ] E) (he : Convex.IsAffineJohnPosition (e '' K)) :
    let L : E ≃L[ℝ] E := e.linear.toContinuousLinearEquiv
    Convex.IsAffineJohnPosition (L '' K) ∧ -(L '' K) = L '' K := by
  intro L
  let b : E := e 0
  have he_eq (x : E) : e x = L x + b := by
    have h := e.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  have hball : Metric.closedBall (0 : E) 1 ⊆ L '' K := by
    intro w hw
    have hw_neg : -w ∈ Metric.closedBall (0 : E) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hw
    obtain ⟨u₁, hu₁, he₁⟩ := he.closedBall_subset hw
    obtain ⟨u₂, hu₂, he₂⟩ := he.closedBall_subset hw_neg
    have hmem : (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • (-u₂) ∈ K :=
      hK_conv hu₁ (hK_symm ▸ (Set.neg_mem_neg.mpr hu₂)) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • (-u₂), hmem, ?_⟩
    rw [he_eq u₁] at he₁
    rw [he_eq u₂] at he₂
    calc L ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • (-u₂))
        = (2⁻¹ : ℝ) • ((L u₁ + b) - (L u₂ + b)) := by
          simp only [map_add, map_smul, map_neg, smul_add, smul_sub, smul_neg]
          abel
      _ = (2⁻¹ : ℝ) • (w - (-w)) := by rw [he₁, he₂]
      _ = w := by rw [sub_neg_eq_add, ← two_smul ℝ w, smul_smul]; norm_num
  have hdet : ∀ (S : E →L[ℝ] E) (v : E),
      MapsTo (fun x ↦ S x + v) (Metric.closedBall (0 : E) 1) (L '' K) → |S.det| ≤ 1 := by
    intro S v hmaps
    refine he.abs_det_le_one (S := S) (v := v + b) fun x hx ↦ ?_
    obtain ⟨u, huK, hu_eq⟩ := hmaps hx
    refine ⟨u, huK, ?_⟩
    rw [he_eq u]
    dsimp only at hu_eq ⊢
    rw [← add_assoc, hu_eq]
  have hsymm : -(L '' K) = L '' K := by
    ext y
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨u, huK, hu_eq⟩
      refine ⟨-u, hK_symm ▸ (Set.neg_mem_neg.mpr huK), ?_⟩
      rw [map_neg, hu_eq, neg_neg]
    · rintro ⟨u, huK, rfl⟩
      refine ⟨-u, hK_symm ▸ (Set.neg_mem_neg.mpr huK), ?_⟩
      simp
  exact ⟨⟨hball, hdet⟩, hsymm⟩

private lemma isAffineJohnPosition_symm_subset_closedBall_sqrt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_symm : -C = C) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    (hC : Convex.IsAffineJohnPosition C) :
    C ⊆ Metric.closedBall (0 : E) (Real.sqrt (Module.finrank ℝ E)) := by
  obtain ⟨m, u, c, hu, hc, hcsum, hid, -⟩ :=
    hC.exists_sum_rankOne_eq_id_and_sum_eq_zero hC_conv hC_comp
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz_neg : -z ∈ C := hC_symm ▸ Set.neg_mem_neg.mpr hz
  have hinner_sq (i : Fin m) : ⟪z, u i⟫_ℝ ^ 2 ≤ 1 := by
    have h1 : ⟪z, u i⟫_ℝ ≤ 1 := (hu i).2 z hz
    have h2 : -⟪z, u i⟫_ℝ ≤ 1 := by
      simpa only [inner_neg_left] using (hu i).2 (-z) hz_neg
    have habs : |⟪z, u i⟫_ℝ| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
    nlinarith [abs_nonneg ⟪z, u i⟫_ℝ, sq_abs ⟪z, u i⟫_ℝ]
  have hnorm_sq : ‖z‖ ^ 2 ≤ Module.finrank ℝ E := by
    have hid_z := congrArg (fun A : E →L[ℝ] E ↦ ⟪z, A z⟫_ℝ) hid
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sum, inner_smul_right,
      real_inner_self_eq_norm_sq] at hid_z
    calc ‖z‖ ^ 2
        = ∑ i : Fin m, c i * ⟪z, u i⟫_ℝ ^ 2 := by
          rw [← hid_z]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (u i) z, sq]
      _ ≤ ∑ i : Fin m, c i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinner_sq i) (hc i).le
      _ = Module.finrank ℝ E := by simpa only [mul_one] using hcsum
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-- **Low-rank bound on the factorization ($\gamma_2$) norm via John's ellipsoid**: for any
`A : Matrix m n ℝ` with `A.rank ≤ k` and `∀ i j, |A i j| ≤ M` (`0 ≤ M`),
`A.gammaTwoNorm ≤ Real.sqrt k * M`. -/
theorem gammaTwoNorm_le_sqrt_rank_mul_max_abs {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {k : ℕ} (hrank : A.rank ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    A.gammaTwoNorm ≤ Real.sqrt k * M := by
  classical
  rcases hM.eq_or_lt with rfl | hMpos
  · have hA0 : A = 0 := by ext i j; exact abs_nonpos_iff.mp (hA i j)
    rw [hA0, gammaTwoNorm_zero, mul_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨X, Y, hXY⟩ := A.exists_eq_mul_of_rank_le hrank
    have hA0 : A = 0 := by rw [hXY]; ext i j; simp [Matrix.mul_apply]
    rw [hA0, gammaTwoNorm_zero]; positivity
  obtain ⟨X, Y, hXY⟩ := A.exists_eq_mul_of_rank_le hrank
  let F := EuclideanSpace ℝ (Fin k)
  let x : m → F := fun i ↦ WithLp.toLp 2 fun r ↦ X i r
  let y : n → F := fun j ↦ WithLp.toLp 2 fun r ↦ Y r j
  have hinner_F (i : m) (j : n) : A i j = ⟪x i, y j⟫_ℝ := by
    rw [hXY, Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [x, y, mul_comm]
  let E : Submodule ℝ F := Submodule.span ℝ (Set.range y)
  have hfin_dim : Module.finrank ℝ E ≤ k :=
    (Submodule.finrank_le E).trans_eq finrank_euclideanSpace_fin
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hy0 (j : n) : y j = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩ : E) 0)
    have hA0 : A = 0 := by ext i j; rw [hinner_F i j, hy0 j, inner_zero_right]; rfl
    rw [hA0, gammaTwoNorm_zero]; positivity
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let yE : n → E := fun j ↦ ⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩
  let K : Set E := { u : E | ∀ j : n, |⟪u, yE j⟫_ℝ| ≤ M }
  have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab j ↦ by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    calc |a * ⟪u, yE j⟫_ℝ + b * ⟪v, yE j⟫_ℝ|
        ≤ |a * ⟪u, yE j⟫_ℝ| + |b * ⟪v, yE j⟫_ℝ| := abs_add_le _ _
      _ = a * |⟪u, yE j⟫_ℝ| + b * |⟪v, yE j⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hu j) ha) (mul_le_mul_of_nonneg_left (hv j) hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  have hK_symm : -K = K := by
    ext u; simp only [Set.mem_neg, mem_ofPred_eq, inner_neg_left, abs_neg, K]
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ j : n, { u : E | |⟪u, yE j⟫_ℝ| ≤ M } by ext u; simp [K]]
    exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const
  have hK_int : (interior K).Nonempty := by
    let R₀ : ℝ := ∑ j : n, ‖yE j‖ + 1
    have hR₀ : 0 < R₀ := by positivity
    have hball_sub : Metric.ball (0 : E) (M / R₀) ⊆ K := fun u hu j ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hyR : ‖yE j‖ ≤ R₀ := (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (by linarith [show 0 ≤ (1 : ℝ) by norm_num])
      calc |⟪u, yE j⟫_ℝ|
          ≤ ‖u‖ * ‖yE j‖ := abs_real_inner_le_norm u (yE j)
        _ ≤ (M / R₀) * R₀ := mul_le_mul hu.le hyR (norm_nonneg _) (by positivity)
        _ = M := div_mul_cancel₀ M hR₀.ne'
    exact ⟨0, interior_mono hball_sub
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (div_pos hMpos hR₀))⟩
  have hK_comp : IsCompact K := by
    let φ : E → ℝ := fun u ↦ ∑ j : n, |⟪u, yE j⟫_ℝ|
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_pos : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < φ u := fun u hu ↦ by
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hne : φ u ≠ 0 := fun h0 ↦ by
        have hzero : ∀ j : n, ⟪(u : F), y j⟫_ℝ = 0 := fun j ↦
          abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ abs_nonneg ⟪u, yE j⟫_ℝ)).mp h0 j (Finset.mem_univ j))
        have hortho : (u : F) ∈ Eᗮ := by
          rw [Submodule.mem_orthogonal]; intro v hv
          refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
          obtain ⟨j, rfl⟩ := hz; rw [real_inner_comm]; exact hzero j
        have hself : ⟪(u : F), (u : F)⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal E (u : F)).mp hortho u u.property
        have hu0 : u = 0 := Subtype.ext (inner_self_eq_zero.mp hself)
        rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
      exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hne)
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (let ⟨w, hw⟩ := exists_norm_eq (E := E) zero_le_one
       ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩)
      hφ_cont.continuousOn
    set m₀ : ℝ := φ u₀
    have hm₀ : 0 < m₀ := hφ_pos u₀ hu₀
    have hK_bdd : K ⊆ Metric.closedBall (0 : E) ((Fintype.card n : ℝ) * M / m₀) := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hu0 : u = 0
      · rw [hu0, norm_zero]; positivity
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let w : E := ‖u‖⁻¹ • u
        have hw_sph : w ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
        have hφw : φ w = ‖u‖⁻¹ * φ u := by
          simp only [φ, w, inner_smul_left, RCLike.conj_to_real, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), ← Finset.mul_sum]
        have hφu : φ u ≤ (Fintype.card n : ℝ) * M := by
          calc φ u = ∑ j : n, |⟪u, yE j⟫_ℝ| := rfl
            _ ≤ ∑ _j : n, M := Finset.sum_le_sum fun j _ ↦ hu j
            _ = (Fintype.card n : ℝ) * M := by simp
        have hm_le : m₀ ≤ ‖u‖⁻¹ * ((Fintype.card n : ℝ) * M) :=
          (hmin hw_sph).trans (hφw ▸ mul_le_mul_of_nonneg_left hφu (inv_nonneg.mpr hnorm_pos.le))
        exact (le_div_iff₀ hm₀).mpr (by
          have := mul_le_mul_of_nonneg_left hm_le hnorm_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this)
    exact (isCompact_closedBall (0 : E) ((Fintype.card n : ℝ) * M / m₀)).of_isClosed_subset
      hK_closed hK_bdd
  obtain ⟨e, he⟩ := Convex.exists_affineEquiv_isAffineJohnPosition hK_comp hK_int
  let L : E ≃L[ℝ] E := e.linear.toContinuousLinearEquiv
  obtain ⟨hL_john, hL_symm⟩ := isAffineJohnPosition_symm_linear hK_symm hK_conv e he
  have hLK_conv : Convex ℝ (L '' K) := hK_conv.linear_image (L : E →ₗ[ℝ] E)
  have hLK_comp : IsCompact (L '' K) := hK_comp.image L.continuous
  have hLK_outer :=
    isAffineJohnPosition_symm_subset_closedBall_sqrt hL_symm hLK_conv hLK_comp hL_john
  let xE : m → E := fun i ↦ E.orthogonalProjectionOnto (x i)
  have hxE_mem (i : m) : xE i ∈ K := fun j ↦ by
    have hinner : ⟪xE i, yE j⟫_ℝ = A i j := by
      rw [hinner_F i j]
      exact E.inner_orthogonalProjectionOnto_eq_of_mem_right (yE j) (x i)
    rw [hinner]
    exact hA i j
  let u : m → E := fun i ↦ L (xE i)
  let v : n → E := fun j ↦ (L.symm : E →L[ℝ] E).adjoint (yE j)
  have hinner_E (i : m) (j : n) : A i j = ⟪u i, v j⟫_ℝ := by
    rw [hinner_F i j]
    change _ = ⟪L (xE i), (L.symm : E →L[ℝ] E).adjoint (yE j)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪L.symm (L (xE i)), yE j⟫_ℝ
    rw [L.symm_apply_apply]
    exact (E.inner_orthogonalProjectionOnto_eq_of_mem_right (yE j) (x i)).symm
  have hu_le (i : m) : ‖u i‖ ≤ Real.sqrt k := by
    have hball : u i ∈ Metric.closedBall (0 : E) (Real.sqrt (Module.finrank ℝ E)) :=
      hLK_outer ⟨xE i, hxE_mem i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact hball.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hfin_dim))
  have hv_le (j : n) : ‖v j‖ ≤ M := by
    by_cases hv0 : v j = 0
    · rw [hv0, norm_zero]; exact hM
    · have hnorm_pos : 0 < ‖v j‖ := norm_pos_iff.mpr hv0
      let w : E := ‖v j‖⁻¹ • v j
      have hw_ball : w ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨z, hzK, hz_eq⟩ := hL_john.closedBall_subset hw_ball
      have hLsymm_w : L.symm w ∈ K := by rwa [← hz_eq, L.symm_apply_apply]
      have hwv : ‖v j‖ = ⟪w, v j⟫_ℝ := by
        simp only [w, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
        field_simp [hnorm_pos.ne']
      have hleM : ⟪w, v j⟫_ℝ ≤ M := by
        change ⟪w, (L.symm : E →L[ℝ] E).adjoint (yE j)⟫_ℝ ≤ M
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact (le_abs_self _).trans (hLsymm_w j)
      exact hwv ▸ hleM
  exact Matrix.gammaTwoNorm_le_of_inner_eq (Real.sqrt_nonneg k) hM hinner_E hu_le hv_le

/-- **Deterministic low-rank Schur-multiplier bound**: for any matrices `A B : Matrix m n ℝ` with
`A.rank ≤ k` and `∀ i j, |A i j| ≤ M` (`0 ≤ M`), `‖A ⊙ B‖ ≤ Real.sqrt k * M * ‖B‖`. -/
theorem l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℝ) {k : ℕ} (hrank : A.rank ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    ‖A ⊙ B‖ ≤ Real.sqrt k * M * ‖B‖ := by
  calc ‖A ⊙ B‖
      ≤ A.schurMultiplierNorm * ‖B‖ := l2_opNorm_hadamard_le_schurMultiplierNorm_mul A B
    _ ≤ A.gammaTwoNorm * ‖B‖ :=
        mul_le_mul_of_nonneg_right (schurMultiplierNorm_le_gammaTwoNorm A) (norm_nonneg B)
    _ ≤ Real.sqrt k * M * ‖B‖ :=
        mul_le_mul_of_nonneg_right (gammaTwoNorm_le_sqrt_rank_mul_max_abs A hrank hM hA)
          (norm_nonneg B)

/-- **Sharpness of `gammaTwoNorm_le_sqrt_rank_mul_max_abs`**: `hadamardTwoMatrix ℝ` has rank `2`,
entrywise bound `1`, and `gammaTwoNorm` strictly attaining `Real.sqrt (2 : ℕ) * 1`. -/
theorem gammaTwoNorm_le_sqrt_rank_mul_max_abs_sharp_hadamardTwo :
    let H : Matrix (Fin 2) (Fin 2) ℝ := hadamardTwoMatrix ℝ
    H.rank = 2 ∧ (∀ i j, |H i j| ≤ 1) ∧ H.gammaTwoNorm = Real.sqrt (2 : ℕ) * 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := hadamardTwoMatrix ℝ
  have hrank : H.rank = 2 := by
    have hdet : H.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [H, hadamardTwoMatrix_apply]; norm_num
    simpa [Fintype.card_fin] using H.rank_of_det_ne_zero hdet
  have hspec := gammaTwoNorm_hadamardTwoMatrix ℝ
  exact ⟨hrank, fun i j ↦ (hspec.1 i j).le, by simpa using hspec.2.1⟩

/-- **Non-degenerate rank-one witness** for `gammaTwoNorm_le_sqrt_rank_mul_max_abs` and
`l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs` on the `2 × 2` all-ones matrix. -/
theorem gammaTwoNorm_rank_one_fin_two_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of 1
    J.rank ≤ 1 ∧ (∀ i j, |J i j| ≤ 1) ∧ J.gammaTwoNorm ≤ Real.sqrt (1 : ℕ) * 1 ∧
      ‖J ⊙ (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
        Real.sqrt (1 : ℕ) * 1 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of 1
  have hrank : J.rank ≤ 1 := by
    let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of 1
    let v : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of 1
    rw [show J = u * v from by ext i j; simp [J, u, v, Matrix.mul_apply]]
    exact (Matrix.rank_mul_le_right u v).trans (Matrix.rank_le_height v)
  have hJ : ∀ i j, |J i j| ≤ 1 := fun _ _ ↦ by simp [J]
  exact ⟨hrank, hJ, gammaTwoNorm_le_sqrt_rank_mul_max_abs J hrank zero_le_one hJ,
    l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs J 1 hrank zero_le_one hJ⟩

end GammaTwoRank

end Matrix

end
