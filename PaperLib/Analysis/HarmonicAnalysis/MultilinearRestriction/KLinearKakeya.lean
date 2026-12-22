module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MultilinearKakeya

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# $k$-Linear Loomis–Whitney and Multilinear Kakeya Inequalities

Proves the $k$-linear Loomis–Whitney inequality and Guth's $L$-cube scale-induction proof of the
$\sigma$-transverse $k$-linear Kakeya inequality in `EuclideanSpace ℝ (Fin d)` ($2 \le k \le d$)
with explicit polynomial $\sigma^{-\kappa}$ dependence.

## Main declarations

- `PaperLib.MeasureTheory.kParallelepipedVol`,
  `PaperLib.MeasureTheory.exists_continuousLinearEquiv_of_kParallelepipedVol`
- `PaperLib.MeasureTheory.kLinearLoomisWhitney_axis`,
  `PaperLib.MeasureTheory.kLinearKakeya_axis`
- `PaperLib.MeasureTheory.kLinearKakeya_euclid`,
  `PaperLib.MeasureTheory.kLinearKakeya_euclid_radius`,
  `PaperLib.MeasureTheory.kLinearKakeya_unitBall_rpow`

## References

- Jonathan Bennett, Anthony Carbery, and Terence Tao, *On the multilinear restriction and
  Kakeya conjectures*, Acta Math. **196** (2006), no. 2, 261–302,
  DOI:10.1007/s11511-006-0006-4.
- Larry Guth, *The endpoint case of the Bennett–Carbery–Tao multilinear Kakeya conjecture*,
  Acta Math. **205** (2010), no. 2, 263–286, DOI:10.1007/s11511-010-0055-6.
- Ciprian Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge Studies in
  Advanced Mathematics, Cambridge University Press, 2019, DOI:10.1017/9781108584401.
- Loukas Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **250**,
  Springer, 2014, DOI:10.1007/978-1-4939-1230-8.
* Ron Ofir, Michael Margaliot, *Multiplicative and additive compounds via Kronecker products and
  Kronecker sums*, arXiv:2401.02100 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

open scoped ENNReal BigOperators InnerProductSpace Matrix

private lemma one_div_sub_one_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  positivity

private lemma abs_apply_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

section GramVolumeAndExtension

/-- The $k$-dimensional volume of the parallelepiped spanned by `v 0, ..., v (k - 1)` in
`EuclideanSpace ℝ (Fin d)`, defined as $\sqrt{\det(\langle v_i, v_j \rangle)_{i, j}}$. -/
noncomputable def kParallelepipedVol {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((Matrix.of fun i j : Fin k ↦ ⟪v i, v j⟫_ℝ).det)

lemma kParallelepipedVol_def {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    kParallelepipedVol v = Real.sqrt ((Matrix.of fun i j : Fin k ↦ ⟪v i, v j⟫_ℝ).det) := by
  unfold kParallelepipedVol; rfl

lemma kParallelepipedVol_nonneg {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    0 ≤ kParallelepipedVol v := Real.sqrt_nonneg _

/-- The Gram $k$-volume of an orthonormal $k$-tuple is $1$. -/
lemma kParallelepipedVol_orthonormal {d k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin d)}
    (hv : Orthonormal ℝ v) : kParallelepipedVol v = 1 := by
  rw [kParallelepipedVol_def, show (Matrix.of fun i j : Fin k ↦ ⟪v i, v j⟫_ℝ) = 1 by
    ext i j; simp [Matrix.one_apply, orthonormal_iff_ite.mp hv i j], Matrix.det_one, Real.sqrt_one]

/-- When $k = d$, the Gram $d$-volume equals `|(dirMatrix v).det|`. -/
lemma kParallelepipedVol_eq_abs_det {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    kParallelepipedVol v = |(dirMatrix v).det| := by
  rw [kParallelepipedVol_def,
    show (Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ) = (dirMatrix v)ᵀ * dirMatrix v by
      ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        dirMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- Non-vacuity witness: $(e_0, e_1)$ in $\mathbb{R}^3$ has Gram $2$-volume equal to $1$. -/
private lemma kParallelepipedVol_witness_pos :
    kParallelepipedVol (fun j : Fin 2 ↦ EuclideanSpace.single (Fin.castLE (by omega) j : Fin 3)
      (1 : ℝ)) = 1 :=
  kParallelepipedVol_orthonormal <| orthonormal_iff_ite.mpr fun i j ↦ by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Degeneracy witness: $(e_0, e_0)$ in $\mathbb{R}^3$ has Gram $2$-volume equal to $0$. -/
private lemma kParallelepipedVol_witness_zero :
    kParallelepipedVol (fun _ : Fin 2 ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  rw [kParallelepipedVol_def, show (Matrix.of fun _ _ : Fin 2 ↦
      ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ).det = 0 by
    rw [Matrix.det_fin_two]; simp, Real.sqrt_zero]

private lemma abs_det_le_factorial {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (d.factorial : ℝ) := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_card_nsmul Finset.univ _ 1 fun σ _ ↦ ?_).trans_eq
      (by simp [Fintype.card_perm])
  rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod,
    show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
  have hprod : ∀ t : Finset (Fin d), ∏ i ∈ t, |A (σ i) i| ≤ 1 := fun t ↦
    Finset.induction_on t (by simp) fun a t ha ih ↦ by
      rw [Finset.prod_insert ha]
      exact (mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        zero_le_one).trans_eq (mul_one 1)
  exact hprod Finset.univ

private lemma kParallelepipedVol_le_factorial {d k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, ‖v j‖ = 1) : kParallelepipedVol v ≤ (k.factorial : ℝ) := by
  rw [kParallelepipedVol_def]
  set detG := (Matrix.of fun i j : Fin k ↦ ⟪v i, v j⟫_ℝ).det
  have hG : |detG| ≤ (k.factorial : ℝ) := abs_det_le_factorial _ fun i j ↦
    (abs_real_inner_le_norm (v i) (v j)).trans_eq (by rw [hv i, hv j, mul_one])
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hle : detG ≤ (k.factorial : ℝ) ^ 2 := by nlinarith [le_abs_self detG]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

private lemma norm_inv_mulVec_le {d : ℕ} {u : Fin d → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hσ : 0 < σ) (hu : ∀ j, ‖u j‖ = 1) (hdet : σ ≤ |(dirMatrix u).det|)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 ((dirMatrix u)⁻¹.mulVec x.ofLp)‖ ≤
      ((d : ℝ) ^ 2 * (d.factorial : ℝ) / σ) * ‖x‖ := by
  have hentry : ∀ i j : Fin d, |(dirMatrix u)⁻¹ i j| ≤ (d.factorial : ℝ) / σ := fun i j ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv,
      Matrix.adjugate_apply, div_eq_inv_mul]
    refine mul_le_mul (inv_anti₀ hσ hdet) (abs_det_le_factorial _ fun r s ↦ ?_) (abs_nonneg _)
      (inv_nonneg.mpr hσ.le)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self, Pi.single_apply]; split_ifs <;> norm_num
    · simp only [Matrix.updateRow_ne hr, dirMatrix_apply]
      linarith [abs_apply_le_norm (u s) r, hu s]
  set B := ((d : ℝ) * (d.factorial : ℝ) / σ) * ‖x‖
  have hcoord : ∀ r : Fin d, |((dirMatrix u)⁻¹.mulVec x.ofLp) r| ≤ B := fun r ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_card_nsmul Finset.univ _ (((d.factorial : ℝ) / σ) * ‖x‖) fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hentry r j) (abs_apply_le_norm x j) (abs_nonneg _)
          (by positivity)).trans_eq (by simp [B]; ring)
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  refine (Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) fun r _ ↦ by
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [hcoord r, abs_nonneg ((dirMatrix u)⁻¹.mulVec x.ofLp r)])
      (hcoord r)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
  exact (mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)).trans_eq (by dsimp only [B]; ring)

private lemma abs_det_block_extend {k m : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin (k + m))} {w : Fin m → EuclideanSpace ℝ (Fin (k + m))}
    (hw : Orthonormal ℝ w) (hvw : ∀ j r, ⟪v j, w r⟫_ℝ = 0) :
    |(dirMatrix (fun i : Fin (k + m) ↦ (finSumFinEquiv.symm i).elim v w)).det| =
      kParallelepipedVol v := by
  set u := fun i : Fin (k + m) ↦ (finSumFinEquiv.symm i).elim v w
  set M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := dirMatrix u
  set G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
  have hdot : ∀ a b : EuclideanSpace ℝ (Fin (k + m)), ∑ t, a t * b t = ⟪a, b⟫_ℝ := fun a b ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hblock : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Mᵀ * M) =
      Matrix.fromBlocks G 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.mul_apply,
        Matrix.transpose_apply, M, dirMatrix_apply, u, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, hdot,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, G, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
    · exact hvw i j
    · rw [real_inner_comm]; exact hvw j i
    · exact orthonormal_iff_ite.mp hw i j
  have h2 := congrArg Matrix.det hblock
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_mul, Matrix.det_transpose, ← sq] at h2
  rw [kParallelepipedVol_def, ← h2, Real.sqrt_sq_eq_abs]

private lemma linearIndependent_of_kParallelepipedVol_pos {d k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (hvol : 0 < kParallelepipedVol v) :
    LinearIndependent ℝ v := by
  set G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
  have hG_pos : 0 < G.det := by
    by_contra hle; push Not at hle
    have h0 : kParallelepipedVol v = 0 := by
      rw [kParallelepipedVol_def, Real.sqrt_eq_zero_of_nonpos hle]
    linarith
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hGc : G.mulVec c = 0 := by
    ext i; simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [show ∑ j : Fin k, ⟪v i, v j⟫_ℝ * c j = ⟪v i, ∑ j : Fin k, c j • v j⟫_ℝ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm],
      hc, inner_zero_right]
  have hc0 : c = 0 := by
    rw [← Matrix.one_mulVec c, ← Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_pos.ne'),
      ← Matrix.mulVec_mulVec, hGc, Matrix.mulVec_zero]
  exact fun j ↦ congr_fun hc0 j

/-- **Linear-map extension lemma**: given unit vectors $v_0, \dots, v_{k-1} \in \mathbb{R}^d$
($k \le d$) with Gram $k$-volume $\ge \sigma > 0$, there exists $A : \mathbb{R}^d \simeq_L
\mathbb{R}^d$ sending each $v_j$ to $e_j$ and $(\mathrm{span}\{v_j\})^\perp$ isometrically onto
$\mathrm{span}\{e_m : m \ge k\}$, with $|\det A|$ equal to the reciprocal of
`kParallelepipedVol v` (hence $\le \sigma^{-1}$), $\|A\| \le d^2 d! / \sigma$, and
$\|A^{-1}\| \le d$. -/
theorem exists_continuousLinearEquiv_of_kParallelepipedVol {d k : ℕ} (hkd : k ≤ d)
    {v : Fin k → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (hv : ∀ j, ‖v j‖ = 1) (hvol : σ ≤ kParallelepipedVol v) :
    ∃ A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ j : Fin k, A (v j) = EuclideanSpace.single (Fin.castLE hkd j) 1) ∧
      (∀ x ∈ (Submodule.span ℝ (Set.range v))ᗮ, ‖A x‖ = ‖x‖) ∧
      Submodule.map A.toLinearMap (Submodule.span ℝ (Set.range v))ᗮ =
        Submodule.span ℝ
          (Set.range fun m : {m : Fin d // k ≤ m.val} ↦ EuclideanSpace.single m.val (1 : ℝ)) ∧
      |LinearMap.det A.toLinearMap| = (kParallelepipedVol v)⁻¹ ∧
      |LinearMap.det A.toLinearMap| ≤ σ⁻¹ ∧
      ‖(A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
        (d : ℝ) ^ 2 * (d.factorial : ℝ) / σ ∧
      ‖(A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ (d : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
  have hv_lin := linearIndependent_of_kParallelepipedVol_pos (lt_of_lt_of_le hσ hvol)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + m))) := Submodule.span ℝ (Set.range v)
  have hW_orth_rank : Module.finrank ℝ Wᗮ = m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, Fintype.card_fin, finrank_span_eq_card hv_lin, Fintype.card_fin]
      at hsum; omega
  let bW := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth_rank)
  let w : Fin m → EuclideanSpace ℝ (Fin (k + m)) := fun r ↦ (bW r : EuclideanSpace ℝ (Fin (k + m)))
  have hw_orth : Orthonormal ℝ w :=
    orthonormal_iff_ite.mpr fun r s ↦ by simpa [w] using orthonormal_iff_ite.mp bW.orthonormal r s
  have hvw_orth : ∀ j r, ⟪v j, w r⟫_ℝ = 0 := fun j r ↦
    (Submodule.mem_orthogonal W (w r)).mp (bW r).property (v j) (Submodule.subset_span ⟨j, rfl⟩)
  let u : Fin (k + m) → EuclideanSpace ℝ (Fin (k + m)) :=
    fun i ↦ (finSumFinEquiv.symm i).elim v w
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    rcases finSumFinEquiv.surjective i with ⟨j | r, rfl⟩
    · simpa [u] using hv j
    · simpa [u] using hw_orth.1 r
  set M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := dirMatrix u
  have hM_det_abs : |M.det| = kParallelepipedVol v := abs_det_block_extend hw_orth hvw_orth
  have hM_det_ge : σ ≤ |M.det| := hM_det_abs.symm ▸ hvol
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, abs_zero] at hM_det_ge; linarith
  let eM : (Fin (k + m) → ℝ) ≃ₗ[ℝ] (Fin (k + m) → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun x ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit])
      (LinearMap.ext fun x ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit])
  let eLp : (Fin (k + m) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (k + m) → ℝ)).symm
  let B : EuclideanSpace ℝ (Fin (k + m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    eLp.symm.trans (eM.trans eLp)
  let A : EuclideanSpace ℝ (Fin (k + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    B.symm.toContinuousLinearEquiv
  have hB_single : ∀ i, B (EuclideanSpace.single i 1) = u i := fun i ↦ by
    ext r; change (M.mulVec (EuclideanSpace.single i (1 : ℝ)).ofLp) r = u i r
    simp only [Matrix.mulVec, dotProduct, M, dirMatrix_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have hAB_id : A.toLinearMap.comp B.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ B.symm_apply_apply x
  set eTail : Fin m → EuclideanSpace ℝ (Fin (k + m)) :=
    fun r ↦ EuclideanSpace.single (Fin.natAdd k r) (1 : ℝ)
  have hA_map : Submodule.map A.toLinearMap Wᗮ = Submodule.span ℝ
      (Set.range fun r : {r : Fin (k + m) // k ≤ r.val} ↦ EuclideanSpace.single r.val (1 : ℝ)) := by
    have hB_map : Submodule.map B.toLinearMap (Submodule.span ℝ
        (Set.range fun r : {r : Fin (k + m) // k ≤ r.val} ↦ EuclideanSpace.single r.val (1 : ℝ))) =
        Wᗮ := by
      rw [show (Set.range fun r : {r : Fin (k + m) // k ≤ r.val} ↦
            EuclideanSpace.single r.val (1 : ℝ)) = Set.range eTail by
          ext z; constructor
          · rintro ⟨⟨r, hr⟩, rfl⟩; have := r.isLt
            exact ⟨⟨r.val - k, by omega⟩, congrArg (fun i ↦ EuclideanSpace.single i (1 : ℝ))
              (Fin.ext (by dsimp [Fin.natAdd]; omega))⟩
          · rintro ⟨r, rfl⟩; exact ⟨⟨Fin.natAdd k r, by dsimp [Fin.natAdd]; omega⟩, rfl⟩,
        Submodule.map_span, ← Set.range_comp,
        show Set.range (B.toLinearMap ∘ eTail) = Set.range w by
          congr 1; funext r; change B (eTail r) = _; rw [hB_single]; simp [u],
        show Submodule.span ℝ (Set.range w) = Submodule.map Wᗮ.subtype ⊤ by
          rw [← bW.toBasis.span_eq, Submodule.map_span, ← Set.range_comp]; rfl,
        Submodule.map_top, Submodule.range_subtype]
    rw [← hB_map, ← Submodule.map_comp, hAB_id, Submodule.map_id]
  have hA_iso : ∀ x ∈ Wᗮ, ‖A x‖ = ‖x‖ := fun x hx ↦ by
    set c : EuclideanSpace ℝ (Fin m) := bW.repr ⟨x, hx⟩
    set emb := ∑ r : Fin m, c r • eTail r
    have hB_emb : B emb = x := by
      rw [map_sum, ← (by simpa [w, c] using congrArg Subtype.val (bW.sum_repr ⟨x, hx⟩) :
        (∑ r : Fin m, c r • w r) = x)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hB_single]; simp [u]
    have horth_e : Orthonormal ℝ eTail := orthonormal_iff_ite.mpr fun r s ↦ by
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : Fin.natAdd k r ≠ Fin.natAdd k s := fun h ↦
          hrs (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp [hrs, hne]
    rw [show A x = emb by rw [← hB_emb]; exact B.symm_apply_apply emb,
      show ‖x‖ = ‖c‖ from (bW.repr.norm_map ⟨x, hx⟩).symm,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    simp only [emb, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp horth_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq, abs_mul_abs_self]
  have hdet_A_abs : |LinearMap.det A.toLinearMap| = (kParallelepipedVol v)⁻¹ := by
    have hmul := congrArg LinearMap.det hAB_id
    rw [LinearMap.det_comp, LinearMap.det_id,
      show LinearMap.det B.toLinearMap = M.det by
        rw [show B.toLinearMap = eLp.toLinearMap.comp (eM.toLinearMap.comp eLp.symm.toLinearMap)
          from rfl, LinearMap.det_conj]; exact Matrix.det_mulVecLin M] at hmul
    rw [eq_inv_of_mul_eq_one_left hmul, abs_inv, hM_det_abs]
  refine ⟨A, fun j ↦ ?_, hA_iso, hA_map, hdet_A_abs, hdet_A_abs ▸ inv_anti₀ hσ hvol,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
      norm_inv_mulVec_le hσ hu_norm hM_det_ge x,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  · rw [show Fin.castLE hkd j = Fin.castAdd m j by ext; rfl,
      show v j = u (Fin.castAdd m j) by simp [u], ← hB_single]
    exact B.symm_apply_apply _
  · have hBy : A.symm y = ∑ i : Fin (k + m), y i • u i := by
      ext r; change (M.mulVec y.ofLp) r = _
      simp only [Matrix.mulVec, dotProduct, M, dirMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ‖A.symm y‖ ≤ _; rw [hBy]
    refine (norm_sum_le _ _).trans <|
      (Finset.sum_le_card_nsmul Finset.univ _ ‖y‖ fun i _ ↦ by
        rw [norm_smul, hu_norm i, mul_one]; exact PiLp.norm_apply_le y i).trans_eq (by simp)

end GramVolumeAndExtension

section KLinearLoomisWhitney

private noncomputable def axisProd {d k : ℕ} (hkd : k ≤ d) {ι : Type*}
    (s : Fin k → Finset ι) (a v : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞)
    (r : ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin k,
    (∑ i ∈ s j, c j i * (axisTube d (Fin.castLE hkd j) (a j i) (v j i) r).indicator 1 x) ^
      (1 / ((k : ℝ) - 1))

private noncomputable def weightProd {k : ℕ} {ι : Type*}
    (s : Fin k → Finset ι) (c : Fin k → ι → ℝ≥0∞) : ℝ≥0∞ :=
  ∏ j : Fin k, (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1))

private lemma rpow_add_of_pos (a : ℝ≥0∞) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    a ^ (p + q) = a ^ p * a ^ q := by
  by_cases h0 : a = 0
  · simp [h0, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos hq,
      ENNReal.zero_rpow_of_pos (add_pos hp hq)]
  · by_cases ht : a = ⊤
    · simp [ht, ENNReal.top_rpow_of_pos hp, ENNReal.top_rpow_of_pos hq,
        ENNReal.top_rpow_of_pos (add_pos hp hq)]
    · exact ENNReal.rpow_add _ _ h0 ht

private lemma lintegral_sum_indicator_pi_Icc {m : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ≥0∞) (ctr : ι → Fin m → ℝ) (r : ℝ) :
    ∫⁻ u : Fin m → ℝ, (∑ i ∈ s, w i *
        (Set.univ.pi fun l : Fin m ↦ Set.Icc (ctr i l - r) (ctr i l + r)).indicator 1 u) ∂volume =
      (2 * ENNReal.ofReal r) ^ m * ∑ i ∈ s, w i := by
  let B : ι → Set (Fin m → ℝ) := fun i ↦ Set.univ.pi fun l ↦ Set.Icc (ctr i l - r) (ctr i l + r)
  have hm : ∀ i, MeasurableSet (B i) := fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  change ∫⁻ u : Fin m → ℝ, ∑ i ∈ s, w i * (B i).indicator 1 u ∂volume = _
  rw [lintegral_finsetSum s (f := fun i u ↦ w i * (B i).indicator 1 u)
    (fun i _ ↦ measurable_const.mul (measurable_const.indicator (hm i))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul _ (f := (B i).indicator 1) (measurable_const.indicator (hm i)),
    lintegral_indicator_one (hm i), volume_pi_pi, mul_comm]
  simp only [Real.volume_Icc, add_sub_sub_cancel, show r + r = 2 * r by ring,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma kLinearLoomisWhitney_boxTube {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (r : ℝ) {ι : Type*} (t : Fin k → Finset ι)
    (a : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞) :
    ∫⁻ x : Fin d → ℝ, axisProd hkd t a 0 c r x ∂volume ≤
      (2 * ENNReal.ofReal r) ^ d * weightProd t c := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = n + 2 + m := ⟨d - (n + 2), by omega⟩
  have hcast : (((n + 2 : ℕ) : ℝ) - 1) = (n : ℝ) + 1 := by push_cast; ring
  dsimp only [axisProd, weightProd, Pi.zero_apply]; simp_rw [hcast]
  set w : ℝ≥0∞ := 2 * ENNReal.ofReal r
  let eSplit : ((Fin (n + 2) → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (n + 2 + m) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 2) ⊕ Fin m ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2 + m) ↦ ℝ) finSumFinEquiv)
  have hmp : MeasurePreserving eSplit volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 2 + m) ↦ ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (n + 2) ⊕ Fin m ↦ ℝ))
  have heL : ∀ x' y j, eSplit (x', y) (Fin.castAdd m j) = x' j := fun x' y j ↦ by
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, ← finSumFinEquiv_apply_left,
      Equiv.piCongrLeft_apply_apply]; rfl
  have heR : ∀ x' y s, eSplit (x', y) (Fin.natAdd (n + 2) s) = y s := fun x' y s ↦ by
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, ← finSumFinEquiv_apply_right,
      Equiv.piCongrLeft_apply_apply]; rfl
  let P : Fin (n + 2) → ι → Set (Fin (n + 1) → ℝ) := fun j i ↦ Set.univ.pi fun u ↦
    Set.Icc (a j i (Fin.castAdd m (j.succAbove u)) - r) (a j i (Fin.castAdd m (j.succAbove u)) + r)
  let Q : Fin (n + 2) → ι → Set (Fin m → ℝ) := fun j i ↦ Set.univ.pi fun s ↦
    Set.Icc (a j i (Fin.natAdd (n + 2) s) - r) (a j i (Fin.natAdd (n + 2) s) + r)
  have hPm : ∀ j i, MeasurableSet (P j i) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQm : ∀ j i, MeasurableSet (Q j i) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let F : (Fin m → ℝ) → Fin (n + 2) → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun y j u ↦
    ∑ i ∈ t j, (c j i * (Q j i).indicator 1 y) * (P j i).indicator 1 u
  let H : Fin (n + 2) → (Fin m → ℝ) → ℝ≥0∞ := fun j y ↦
    w ^ (n + 1) * ∑ i ∈ t j, c j i * (Q j i).indicator 1 y
  let M : Fin (n + 2) → ℝ≥0∞ := fun j ↦ w ^ (n + 1) * ∑ i ∈ t j, c j i
  have hFm : ∀ y j, Measurable (F y j) := fun y j ↦ Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_const.indicator (hPm j i))
  have hHm : ∀ j, Measurable (H j) := fun j ↦ measurable_const.mul <|
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.indicator (hQm j i))
  have hF_int : ∀ y j, ∫⁻ u : Fin (n + 1) → ℝ, F y j u ∂volume = H j y := fun y j ↦
    lintegral_sum_indicator_pi_Icc (t j) (fun i ↦ c j i * (Q j i).indicator 1 y)
      (fun i u ↦ a j i (Fin.castAdd m (j.succAbove u))) r
  have hH_int : ∀ j, ∫⁻ y : Fin m → ℝ, H j y ∂volume = w ^ m * M j := fun j ↦ by
    dsimp only [H, M]
    rw [lintegral_const_mul _ (f := fun y ↦ ∑ i ∈ t j, c j i * (Q j i).indicator 1 y)
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (measurable_const.indicator (hQm j i))),
      lintegral_sum_indicator_pi_Icc (t j) (c j) (fun i s ↦ a j i (Fin.natAdd (n + 2) s)) r,
      mul_left_comm (w ^ m)]
  have hpt : ∀ p : (Fin (n + 2) → ℝ) × (Fin m → ℝ),
      ∏ j : Fin (n + 2), (∑ i ∈ t j, c j i *
          (axisTube (n + 2 + m) (Fin.castLE hkd j) (a j i) 0 r).indicator 1 (eSplit p)) ^
          (1 / ((n : ℝ) + 1)) ≤
      ∏ j : Fin (n + 2), (F p.2 j (Fin.removeNth j p.1)) ^ (1 / ((n : ℝ) + 1)) := fun ⟨x', y⟩ ↦
    Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ by
      by_cases hmem : eSplit (x', y) ∈ axisTube (n + 2 + m) (Fin.castLE hkd j) (a j i) 0 r
      · have hmem' := mem_axisTube_iff.mp hmem
        have hP : Fin.removeNth j x' ∈ P j i := fun u _ ↦ by
          have h1 := hmem' (Fin.castAdd m (j.succAbove u)) fun h ↦
            Fin.succAbove_ne j u (Fin.ext (by simpa using congrArg Fin.val h))
          simp only [heL, Pi.zero_apply, mul_zero, add_zero, abs_le] at h1
          exact ⟨by dsimp [Fin.removeNth]; linarith [h1.1],
            by dsimp [Fin.removeNth]; linarith [h1.2]⟩
        have hQ : y ∈ Q j i := fun s _ ↦ by
          have h1 := hmem' (Fin.natAdd (n + 2) s) fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [heR, Pi.zero_apply, mul_zero, add_zero, abs_le] at h1
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        simp [hmem, hP, hQ]
      · simp [hmem]) (by positivity)
  have hF_jm : Measurable (fun p : (Fin (n + 2) → ℝ) × (Fin m → ℝ) ↦
      ∏ j : Fin (n + 2), (F p.2 j (Fin.removeNth j p.1)) ^ (1 / ((n : ℝ) + 1))) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (Finset.measurable_sum _ fun i _ ↦
        (measurable_const.mul ((measurable_const.indicator (hQm j i)).comp measurable_snd)).mul
          ((measurable_const.indicator (hPm j i)).comp
            ((Measurable.of_eval fun u ↦ measurable_pi_apply (j.succAbove u)).comp
              measurable_fst))).pow_const _
  have hexp : (1 : ℝ) / ((n : ℝ) + 1) =
      1 / ((n : ℝ) + 2) + 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by field_simp; ring
  set C_M : ℝ≥0∞ := ∏ j : Fin (n + 2), (M j) ^ (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)))
  calc ∫⁻ x : Fin (n + 2 + m) → ℝ, _ ∂volume
      = ∫⁻ p : (Fin (n + 2) → ℝ) × (Fin m → ℝ), _ ∂volume :=
        (hmp.lintegral_comp_emb eSplit.measurableEmbedding _).symm
    _ ≤ ∫⁻ p : (Fin (n + 2) → ℝ) × (Fin m → ℝ),
          ∏ j : Fin (n + 2), (F p.2 j (Fin.removeNth j p.1)) ^ (1 / ((n : ℝ) + 1)) ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ y : Fin m → ℝ, ∫⁻ x' : Fin (n + 2) → ℝ,
          ∏ j : Fin (n + 2), (F y j (Fin.removeNth j x')) ^ (1 / ((n : ℝ) + 1))
            ∂volume ∂volume := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF_jm.aemeasurable]
    _ ≤ ∫⁻ y : Fin m → ℝ, C_M * ∏ j : Fin (n + 2), (H j y) ^ (1 / ((n : ℝ) + 2)) ∂volume :=
        lintegral_mono fun y ↦ by
          have hlw : ∫⁻ x' : Fin (n + 2) → ℝ,
              ∏ j : Fin (n + 2), (F y j (Fin.removeNth j x')) ^ (1 / ((n : ℝ) + 1)) ∂volume ≤
              ∏ j : Fin (n + 2), (H j y) ^ (1 / ((n : ℝ) + 1)) := by
            simpa only [hF_int y] using loomisWhitney_pi n (F y) (hFm y)
          refine hlw.trans ?_
          dsimp only [C_M]; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod fun j _ ↦ ?_
          rw [hexp, rpow_add_of_pos _ (by positivity) (by positivity), mul_comm]
          gcongr; dsimp only [H, M]; gcongr with i _; by_cases hy : y ∈ Q j i <;> simp [hy]
    _ = C_M * ∫⁻ y : Fin m → ℝ, ∏ j : Fin (n + 2), (H j y) ^ (1 / ((n : ℝ) + 2)) ∂volume :=
        lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun j _ ↦ (hHm j).pow_const _)
    _ ≤ C_M * ∏ j : Fin (n + 2), (∫⁻ y : Fin m → ℝ, H j y ∂volume) ^ (1 / ((n : ℝ) + 2)) := by
        gcongr
        simpa only [show (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 by push_cast; ring] using
          lintegral_fin_prod_rpow_le (volume : Measure (Fin m → ℝ)) (n + 1) H hHm
    _ = w ^ (n + 2 + m) * ∏ j : Fin (n + 2), (∑ i ∈ t j, c j i) ^ (1 / ((n : ℝ) + 1)) := by
        dsimp only [C_M]; simp_rw [hH_int]; rw [← Finset.prod_mul_distrib]
        have hterm : ∀ j, (M j) ^ (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) *
              (w ^ m * M j) ^ (1 / ((n : ℝ) + 2)) =
            (w ^ m) ^ (1 / ((n : ℝ) + 2)) * (w ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) *
              (∑ i ∈ t j, c j i) ^ (1 / ((n : ℝ) + 1)) := fun j ↦ by
          rw [ENNReal.mul_rpow_of_nonneg (w ^ m) (M j) (by positivity), ← mul_assoc,
            mul_comm ((M j) ^ _), mul_assoc,
            ← rpow_add_of_pos (M j) (by positivity) (by positivity),
            add_comm (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))), ← hexp]
          dsimp only [M]; rw [ENNReal.mul_rpow_of_nonneg (w ^ (n + 1)) _ (by positivity), mul_assoc]
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1
        rw [show ((w ^ m) ^ (1 / ((n : ℝ) + 2))) ^ (n + 2) = w ^ m by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
              show (1 / ((n : ℝ) + 2)) * ((n + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp,
              ENNReal.rpow_one],
          show ((w ^ (n + 1)) ^ (1 / ((n : ℝ) + 1))) ^ (n + 2) = w ^ (n + 2) by
            rw [← ENNReal.rpow_natCast w (n + 1), ← ENNReal.rpow_mul,
              show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp,
              ENNReal.rpow_one], mul_comm, ← pow_add]

/-- **Axis-aligned $k$-linear Loomis–Whitney inequality** in `EuclideanSpace ℝ (Fin d)`
($2 \le k \le d$) for unit-radius Euclidean tubes along $e_0, \dots, e_{k-1}$ (constant $2^d$). -/
theorem kLinearLoomisWhitney_axis {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    {ι : Type*} (s : Fin k → Finset ι)
    (a : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ∏ j : Fin k,
          (∑ i ∈ s j, c j i *
            (euclidTube (a j i) (EuclideanSpace.single (Fin.castLE hkd j) 1) 1).indicator 1 x) ^
            (1 / ((k : ℝ) - 1)) ∂volume ≤
      (2 : ℝ≥0∞) ^ d *
        ∏ j : Fin k, (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1)) := by
  have hvol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← hvol.symm.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hpt : ∀ x : Fin d → ℝ,
      ∏ j : Fin k, (∑ i ∈ s j, c j i *
          (euclidTube (a j i) (EuclideanSpace.single (Fin.castLE hkd j) 1) 1).indicator 1
            (WithLp.toLp 2 x)) ^ (1 / ((k : ℝ) - 1)) ≤
      axisProd hkd s (fun j i ↦ (a j i).ofLp) 0 c 1 x := fun x ↦
    Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ by
      by_cases ht : WithLp.toLp 2 x ∈
          euclidTube (a j i) (EuclideanSpace.single (Fin.castLE hkd j) 1) 1
      · have hax : x ∈ axisTube d (Fin.castLE hkd j) (a j i).ofLp 0 1 := by
          rw [mem_axisTube_iff]; intro l hlj
          set z := (WithLp.toLp 2 x - a j i) -
            ⟪WithLp.toLp 2 x - a j i, EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ)⟫_ℝ •
              EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ)
          simpa [z, hlj] using (abs_apply_le_norm z l).trans (mem_euclidTube_iff.mp ht)
        simp [ht, hax]
      · simp [ht]) (one_div_sub_one_pos hk).le
  exact (lintegral_mono hpt).trans <|
    (kLinearLoomisWhitney_boxTube hk hkd 1 s (fun j i ↦ (a j i).ofLp) c).trans_eq
      (by simp only [ENNReal.ofReal_one, mul_one, weightProd])

end KLinearLoomisWhitney

section KAxisKakeya

private lemma axisBox_eq_univ_pi (d : ℕ) (b : Fin d → ℝ) (S : ℝ) :
    axisBox d b S = Set.univ.pi fun l ↦ Set.Icc (b l) (b l + S) := by
  ext x; simp only [mem_axisBox_iff, Set.mem_univ_pi, Set.mem_Icc]

private lemma measurableSet_axisBox_k (d : ℕ) (b : Fin d → ℝ) (S : ℝ) :
    MeasurableSet (axisBox d b S) := by
  rw [axisBox_eq_univ_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma setLIntegral_axisBox_tile_k (d : ℕ) (b : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (M : ℕ) (f : (Fin d → ℝ) → ℝ≥0∞) :
    ∑ q : Fin d → Fin M,
        ∫⁻ x in axisBox d (fun l ↦ b l + (q l : ℝ) * L) L, f x ∂volume =
      ∫⁻ x in axisBox d b ((M : ℝ) * L), f x ∂volume := by
  let hbox : (Fin d → Fin M) → Set (Fin d → ℝ) := fun q ↦
    Set.univ.pi fun l ↦ Set.Ico (b l + (q l : ℝ) * L) (b l + ((q l : ℝ) + 1) * L)
  let bigHbox : Set (Fin d → ℝ) := Set.univ.pi fun l ↦ Set.Ico (b l) (b l + (M : ℝ) * L)
  have hae_sub : ∀ q, axisBox d (fun l ↦ b l + (q l : ℝ) * L) L =ᵐ[volume] hbox q := fun q ↦ by
    rw [axisBox_eq_univ_pi, show (Set.univ.pi fun l ↦ Set.Icc (b l + (q l : ℝ) * L)
        (b l + (q l : ℝ) * L + L)) = Set.univ.pi fun l ↦
        Set.Icc (b l + (q l : ℝ) * L) (b l + ((q l : ℝ) + 1) * L) by
      congr 1; funext l; rw [show b l + (q l : ℝ) * L + L = b l + ((q l : ℝ) + 1) * L by ring]]
    exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Icc.symm
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (hbox q₁) (hbox q₂) := fun q₁ q₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext l
    have h1 := hx₁ l trivial; have h2 := hx₂ l trivial; by_contra hl
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · nlinarith [h1.2, h2.1, show ((q₁ l : ℕ) : ℝ) + 1 ≤ (q₂ l : ℝ) by exact_mod_cast hlt]
    · nlinarith [h2.2, h1.1, show ((q₂ l : ℕ) : ℝ) + 1 ≤ (q₁ l : ℝ) by exact_mod_cast hgt]
  have hunion : ⋃ q : Fin d → Fin M, hbox q = bigHbox := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ_pi, hbox, bigHbox, Set.mem_Ico]; constructor
    · rintro ⟨q, hq⟩ l; have hql := hq l
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (q l : ℕ)],
        by nlinarith [show ((q l : ℕ) : ℝ) + 1 ≤ (M : ℝ) by exact_mod_cast (q l).isLt]⟩
    · intro hx
      refine ⟨fun l ↦ ⟨Nat.floor ((x l - b l) / L),
          (Nat.floor_lt (div_nonneg (by linarith [(hx l).1]) hL.le)).mpr
            ((div_lt_iff₀ hL).mpr (by linarith [(hx l).2]))⟩, fun l ↦ ?_⟩
      have hnn : 0 ≤ (x l - b l) / L := div_nonneg (by linarith [(hx l).1]) hL.le
      exact ⟨by linarith [(le_div_iff₀ hL).mp (Nat.floor_le hnn)],
        by linarith [(div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((x l - b l) / L))]⟩
  calc _ = ∑ q, ∫⁻ x in hbox q, f x ∂volume :=
        Finset.sum_congr rfl fun q _ ↦ setLIntegral_congr (hae_sub q)
    _ = ∫⁻ x in ⋃ q, hbox q, f x ∂volume := by
        rw [lintegral_iUnion (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) hdisj,
          tsum_fintype]
    _ = ∫⁻ x in axisBox d b ((M : ℝ) * L), f x ∂volume := by
        have hae_big : bigHbox =ᵐ[volume] axisBox d b ((M : ℝ) * L) := by
          rw [axisBox_eq_univ_pi]; exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Icc
        rw [hunion]; exact setLIntegral_congr hae_big

private lemma kAxisKakeya_single_box {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    {K S : ℝ} (hK : 1 ≤ K) (hS : S ≤ 4 * K) (b : Fin d → ℝ)
    {ι : Type*} (s t : Fin k → Finset ι)
    (a v : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞)
    (hv : ∀ j, ∀ i ∈ s j, ∀ l, l ≠ Fin.castLE hkd j → |v j i l| ≤ 1 / (4 * K))
    (ht : ∀ j, ∀ i ∈ s j,
      (axisTube d (Fin.castLE hkd j) (a j i) (v j i) 1 ∩ axisBox d b S).Nonempty → i ∈ t j) :
    ∫⁻ x in axisBox d b S, axisProd hkd s a v c 1 x ∂volume ≤
      (4 : ℝ≥0∞) ^ d * weightProd t c := by
  classical
  let mid : Fin d → ℝ := fun l ↦ b l + S / 2
  let a' : Fin k → ι → Fin d → ℝ := fun j i l ↦
    a j i l + (mid (Fin.castLE hkd j) - a j i (Fin.castLE hkd j)) * v j i l
  have hpt : ∀ x ∈ axisBox d b S, axisProd hkd s a v c 1 x ≤ axisProd hkd t a' 0 c 2 x := by
    intro x hx; have hx' := mem_axisBox_iff.mp hx
    refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (one_div_sub_one_pos hk).le
    set jj := Fin.castLE hkd j
    set T := fun i ↦ axisTube d jj (a j i) (v j i) 1
    set T' := fun i ↦ axisTube d jj (a' j i) 0 2
    calc ∑ i ∈ s j, c j i * (T i).indicator 1 x
        = ∑ i ∈ (s j).filter (fun i ↦ x ∈ T i), c j i * (T i).indicator 1 x := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp [h]
      _ ≤ ∑ i ∈ (s j).filter (fun i ↦ x ∈ T i), c j i * (T' i).indicator 1 x :=
          Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨his, hxt⟩ := Finset.mem_filter.mp hi
            have hmem2 : x ∈ T' i := mem_axisTube_iff.mpr fun l hlj ↦ by
              have h1 := mem_axisTube_iff.mp hxt l hlj; have hxj := hx' jj
              have h2 : |x jj - mid jj| ≤ 2 * K :=
                abs_le.mpr ⟨by dsimp only [mid]; linarith [hxj.1, hS],
                  by dsimp only [mid]; linarith [hxj.2, hS]⟩
              have h4 : |(x jj - mid jj) * v j i l| ≤ 1 / 2 := by
                rw [abs_mul]
                exact (mul_le_mul h2 (hv j i his l hlj) (abs_nonneg _) (by positivity)).trans_eq
                  (by field_simp; ring)
              rw [show x l - (a' j i l + (x jj - a' j i jj) * (0 : Fin d → ℝ) l) =
                  (x l - (a j i l + (x jj - a j i jj) * v j i l)) + (x jj - mid jj) * v j i l by
                dsimp only [a', jj]; simp only [Pi.zero_apply, mul_zero, add_zero]; ring]
              linarith [abs_add_le (x l - (a j i l + (x jj - a j i jj) * v j i l))
                ((x jj - mid jj) * v j i l)]
            simp [hxt, hmem2]
      _ ≤ ∑ i ∈ t j, c j i * (T' i).indicator 1 x := Finset.sum_le_sum_of_subset fun i hi ↦
          ht j i (Finset.mem_filter.mp hi).1 ⟨x, (Finset.mem_filter.mp hi).2, hx⟩
  exact ((setLIntegral_mono_ae' (measurableSet_axisBox_k d b S)
    (Filter.Eventually.of_forall hpt)).trans (setLIntegral_le_lintegral _ _)).trans <|
    (kLinearLoomisWhitney_boxTube hk hkd 2 t a' c).trans_eq (by rw [ENNReal.ofReal_ofNat]; norm_num)

private lemma kAxisKakeya_rescale {d k : ℕ} (hkd : k ≤ d) (b : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (M : ℕ) {ι : Type*} (s : Fin k → Finset ι)
    (a v : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞) :
    ∫⁻ y in axisBox d b ((M : ℝ) * L), axisProd hkd s a v c (2 * L) y ∂volume =
      ENNReal.ofReal ((2 * L) ^ d) *
        ∫⁻ z in axisBox d ((2 * L)⁻¹ • b) ((M : ℝ) / 2),
          axisProd hkd s (fun j i ↦ (2 * L)⁻¹ • a j i) v c 1 z ∂volume := by
  have h2L : 0 < 2 * L := by positivity
  rw [← lintegral_indicator (measurableSet_axisBox_k d b ((M : ℝ) * L)),
    ← lintegral_indicator (measurableSet_axisBox_k d ((2 * L)⁻¹ • b) ((M : ℝ) / 2)),
    lintegral_comp_smul_pos h2L]
  simp only [Module.finrank_fin_fun]
  congr 1; refine lintegral_congr fun z ↦ ?_
  have hbox : (2 * L) • z ∈ axisBox d b ((M : ℝ) * L) ↔
      z ∈ axisBox d ((2 * L)⁻¹ • b) ((M : ℝ) / 2) := by
    simp only [mem_axisBox_iff, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    refine forall_congr' fun l ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · refine ⟨(inv_mul_cancel_left₀ h2L.ne' (z l)) ▸
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2L.le), ?_⟩
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2L.le)
      rw [inv_mul_cancel_left₀ h2L.ne'] at this; exact this.trans_eq (by field_simp)
    · exact ⟨(mul_inv_cancel_left₀ h2L.ne' (b l)) ▸ mul_le_mul_of_nonneg_left h1 h2L.le,
        (mul_le_mul_of_nonneg_left h2 h2L.le).trans_eq (by field_simp)⟩
  have htube : ∀ j i, (2 * L) • z ∈ axisTube d (Fin.castLE hkd j) (a j i) (v j i) (2 * L) ↔
      z ∈ axisTube d (Fin.castLE hkd j) ((2 * L)⁻¹ • a j i) (v j i) 1 := fun j i ↦ by
    simp only [mem_axisTube_iff, Pi.smul_apply, smul_eq_mul]; set jj := Fin.castLE hkd j
    refine forall_congr' fun l ↦ forall_congr' fun _ ↦ ?_
    rw [show (2 * L) * z l - (a j i l + ((2 * L) * z jj - a j i jj) * v j i l) =
        (2 * L) * (z l - ((2 * L)⁻¹ * a j i l + (z jj - (2 * L)⁻¹ * a j i jj) * v j i l))
        by field_simp, abs_mul, abs_of_pos h2L]
    exact ⟨(mul_le_iff_le_one_right h2L).mp, (mul_le_iff_le_one_right h2L).mpr⟩
  by_cases hz : z ∈ axisBox d ((2 * L)⁻¹ • b) ((M : ℝ) / 2)
  · rw [Set.indicator_of_mem (hbox.mpr hz), Set.indicator_of_mem hz]
    refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ _) <| Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ht : z ∈ axisTube d (Fin.castLE hkd j) ((2 * L)⁻¹ • a j i) (v j i) 1
    · rw [Set.indicator_of_mem ((htube j i).mpr ht), Set.indicator_of_mem ht]; rfl
    · rw [Set.indicator_of_notMem (mt (htube j i).mp ht), Set.indicator_of_notMem ht]
  · rw [Set.indicator_of_notMem (mt hbox.mp hz), Set.indicator_of_notMem hz]

private lemma kAxisKakeya_iter {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∀ (m : ℕ) (S : ℝ) (b : Fin d → ℝ) {ι : Type*} (s : Fin k → Finset ι)
      (a v : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞),
      0 < S → S ≤ 4 * K * (2 * K) ^ m →
      (∀ j, ∀ i ∈ s j, ∀ l, l ≠ Fin.castLE hkd j → |v j i l| ≤ 1 / (4 * K)) →
      ∫⁻ x in axisBox d b S, axisProd hkd s a v c 1 x ∂volume ≤
        (4 : ℝ≥0∞) ^ d * ((8 : ℝ≥0∞) ^ d) ^ m * weightProd s c
  | 0, S, b, _, s, a, v, c, _, hS, hv => by
    simp only [pow_zero, mul_one] at hS ⊢
    exact kAxisKakeya_single_box hk hkd hK hS b s s a v c hv fun _ _ hi _ ↦ hi
  | m + 1, S, b, ι, s, a, v, c, hS0, hS, hv => by
    by_cases hsmall : S ≤ 4 * K
    · refine (kAxisKakeya_single_box hk hkd hK hsmall b s s a v c hv fun _ _ hi _ ↦ hi).trans ?_
      have h1 : (1 : ℝ≥0∞) ≤ ((8 : ℝ≥0∞) ^ d) ^ (m + 1) := one_le_pow₀ (one_le_pow₀ (by norm_num))
      calc (4 : ℝ≥0∞) ^ d * weightProd s c = (4 : ℝ≥0∞) ^ d * 1 * weightProd s c := by rw [mul_one]
        _ ≤ (4 : ℝ≥0∞) ^ d * ((8 : ℝ≥0∞) ^ d) ^ (m + 1) * weightProd s c := by gcongr
    · push Not at hsmall
      set L : ℝ := 2 * K; have hL : 0 < L := by positivity
      set M : ℕ := Nat.ceil (S / L)
      have hML_ge : S ≤ (M : ℝ) * L := (div_le_iff₀ hL).mp (Nat.le_ceil (S / L))
      have hS'_le : (M : ℝ) / 2 ≤ 4 * K * (2 * K) ^ m := by
        have := Nat.ceil_lt_add_one (div_nonneg hS0.le hL.le)
        have : 2 < S / L := (lt_div_iff₀ hL).mpr (by linarith)
        exact (by linarith : (M : ℝ) / 2 ≤ S / L).trans
          ((div_le_iff₀ hL).mpr (by dsimp only [L]; nlinarith [show 4 * K * (2 * K) ^ (m + 1) =
            (4 * K * (2 * K) ^ m) * (2 * K) by ring]))
      have hL_pos : ENNReal.ofReal (L ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hL _)).ne'
      have hQ_bound : ∀ q : Fin d → Fin M,
          ∫⁻ x in axisBox d (fun l ↦ b l + (q l : ℝ) * L) L, axisProd hkd s a v c 1 x ∂volume ≤
            (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (L ^ d))⁻¹ *
              ∫⁻ y in axisBox d (fun l ↦ b l + (q l : ℝ) * L) L,
                axisProd hkd s a v c (2 * L) y ∂volume := by
        classical
        intro q; set bq : Fin d → ℝ := fun l ↦ b l + (q l : ℝ) * L
        let tq : Fin k → Finset ι := fun j ↦ (s j).filter (fun i ↦
          (axisTube d (Fin.castLE hkd j) (a j i) (v j i) 1 ∩ axisBox d bq L).Nonempty)
        have hlw := kAxisKakeya_single_box hk hkd hK (by dsimp only [L]; linarith) bq s tq a v c hv
          (fun j i hi hne ↦ Finset.mem_filter.mpr ⟨hi, hne⟩)
        have hthick : ∀ y ∈ axisBox d bq L, weightProd tq c ≤ axisProd hkd s a v c (2 * L) y := by
          intro y hy; have hy' := mem_axisBox_iff.mp hy
          refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (one_div_sub_one_pos hk).le
          set jj := Fin.castLE hkd j
          refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          obtain ⟨his, x, hxt, hxb⟩ := Finset.mem_filter.mp hi
          have hxb' := mem_axisBox_iff.mp hxb
          have hy_mem : y ∈ axisTube d jj (a j i) (v j i) (2 * L) :=
            mem_axisTube_iff.mpr fun l hlj ↦ by
              have h1 := mem_axisTube_iff.mp hxt l hlj
              have hdl : |y l - x l| ≤ L := abs_le.mpr
                ⟨by linarith [(hy' l).1, (hxb' l).2], by linarith [(hy' l).2, (hxb' l).1]⟩
              have hdj : |y jj - x jj| ≤ L := abs_le.mpr
                ⟨by linarith [(hy' jj).1, (hxb' jj).2], by linarith [(hy' jj).2, (hxb' jj).1]⟩
              have hmul : |(y jj - x jj) * v j i l| ≤ 1 / 2 := by
                rw [abs_mul]
                exact (mul_le_mul hdj (hv j i his l hlj) (abs_nonneg _) hL.le).trans_eq
                  (by dsimp only [L]; field_simp; ring)
              set dx := x l - (a j i l + (x jj - a j i jj) * v j i l)
              rw [show y l - (a j i l + (y jj - a j i jj) * v j i l) =
                  (y l - x l) + dx - (y jj - x jj) * v j i l by dsimp only [dx]; ring]
              have htri1 := abs_sub ((y l - x l) + dx) ((y jj - x jj) * v j i l)
              have htri2 := abs_add_le (y l - x l) dx
              dsimp only [L] at hdl ⊢; linarith
          simp [hy_mem]
        have hle := setLIntegral_mono_ae' (μ := volume) (measurableSet_axisBox_k d bq L)
          (Filter.Eventually.of_forall hthick)
        rw [setLIntegral_const, show volume (axisBox d bq L) = ENNReal.ofReal (L ^ d) by
          rw [axisBox_eq_univ_pi, volume_pi_pi]; simp [Real.volume_Icc, ENNReal.ofReal_pow hL.le]]
          at hle
        have hci : weightProd tq c ≤ (ENNReal.ofReal (L ^ d))⁻¹ *
            ∫⁻ y in axisBox d bq L, axisProd hkd s a v c (2 * L) y ∂volume := by
          calc _ = (ENNReal.ofReal (L ^ d))⁻¹ * (weightProd tq c * ENNReal.ofReal (L ^ d)) := by
                rw [mul_comm _ (ENNReal.ofReal _), ← mul_assoc,
                  ENNReal.inv_mul_cancel hL_pos ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := by gcongr
        exact hlw.trans ((mul_le_mul_of_nonneg_left hci bot_le).trans_eq (mul_assoc _ _ _).symm)
      have hfactor : (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (L ^ d))⁻¹ *
            ENNReal.ofReal ((2 * L) ^ d) = (8 : ℝ≥0∞) ^ d := by
        rw [mul_pow 2 L d, ENNReal.ofReal_mul (by positivity),
          show ENNReal.ofReal ((2 : ℝ) ^ d) = (2 : ℝ≥0∞) ^ d by
            rw [ENNReal.ofReal_pow (by positivity)]; norm_num]
        calc _ = ((4 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d) *
                ((ENNReal.ofReal (L ^ d))⁻¹ * ENNReal.ofReal (L ^ d)) := by ring
          _ = (8 : ℝ≥0∞) ^ d := by
              rw [ENNReal.inv_mul_cancel hL_pos ENNReal.ofReal_ne_top, mul_one, ← mul_pow]; norm_num
      have hih := kAxisKakeya_iter hk hkd hK m ((M : ℝ) / 2) ((2 * L)⁻¹ • b) s
        (fun j i ↦ (2 * L)⁻¹ • a j i) v c (by positivity) hS'_le hv
      calc _ ≤ ∫⁻ x in axisBox d b ((M : ℝ) * L), axisProd hkd s a v c 1 x ∂volume :=
            lintegral_mono_set fun x hx ↦ mem_axisBox_iff.mpr fun l ↦
              ⟨(mem_axisBox_iff.mp hx l).1, (mem_axisBox_iff.mp hx l).2.trans (by linarith)⟩
        _ = ∑ q : Fin d → Fin M, ∫⁻ x in axisBox d (fun l ↦ b l + (q l : ℝ) * L) L,
              axisProd hkd s a v c 1 x ∂volume := (setLIntegral_axisBox_tile_k d b hL M _).symm
        _ ≤ ∑ q : Fin d → Fin M, (4 : ℝ≥0∞) ^ d * (ENNReal.ofReal (L ^ d))⁻¹ *
              ∫⁻ y in axisBox d (fun l ↦ b l + (q l : ℝ) * L) L,
                axisProd hkd s a v c (2 * L) y ∂volume := Finset.sum_le_sum fun q _ ↦ hQ_bound q
        _ = (8 : ℝ≥0∞) ^ d * ∫⁻ z in axisBox d ((2 * L)⁻¹ • b) ((M : ℝ) / 2),
              axisProd hkd s (fun j i ↦ (2 * L)⁻¹ • a j i) v c 1 z ∂volume := by
            rw [← Finset.mul_sum, setLIntegral_axisBox_tile_k d b hL M _,
              kAxisKakeya_rescale hkd b hL M s a v c, ← mul_assoc, hfactor]
        _ ≤ (8 : ℝ≥0∞) ^ d * ((4 : ℝ≥0∞) ^ d * ((8 : ℝ≥0∞) ^ d) ^ m * weightProd s c) := by gcongr
        _ = (4 : ℝ≥0∞) ^ d * ((8 : ℝ≥0∞) ^ d) ^ (m + 1) * weightProd s c := by rw [pow_succ]; ring

private lemma kAxisKakeya_box {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ (S : ℝ), 1 ≤ S →
      ∀ (b : Fin d → ℝ) {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → Fin d → ℝ) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ∀ l, l ≠ Fin.castLE hkd j → |v j i l| ≤ 1 / (4 * K)) →
        ∫⁻ x in axisBox d b S, axisProd hkd s a v c 1 x ∂volume ≤
          ENNReal.ofReal (C * S ^ ε) * weightProd s c := by
  let K : ℝ := max 1 ((8 : ℝ) ^ ((d : ℝ) / ε))
  have hK : 1 ≤ K := le_max_left _ _
  have h8_le : (8 : ℝ) ^ d ≤ (2 * K) ^ ε := by
    have hpow := Real.rpow_le_rpow (by positivity) (show (8 : ℝ) ^ ((d : ℝ) / ε) ≤ 2 * K by
      linarith [le_max_right 1 ((8 : ℝ) ^ ((d : ℝ) / ε))]) hε.le
    rwa [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hε.ne', Real.rpow_natCast] at hpow
  refine ⟨K, hK, (4 : ℝ) ^ d * (8 : ℝ) ^ d, by positivity, fun S hS b ι s a v c hv ↦ ?_⟩
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  let m : ℕ := Nat.ceil (Real.log S / Real.log (2 * K))
  have hlog2K : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  have hS_le : S ≤ 4 * K * (2 * K) ^ m := by
    have hm_ge := (div_le_iff₀ hlog2K).mp (Nat.le_ceil (Real.log S / Real.log (2 * K)))
    have hexp : S ≤ (2 * K) ^ m := by
      rw [← Real.exp_log hS0, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 * K by positivity) m]
  refine (kAxisKakeya_iter hk hkd hK m S b s a v c hS0 hS_le hv).trans ?_
  gcongr
  have hrnn : 0 ≤ Real.log S / Real.log (2 * K) := div_nonneg (Real.log_nonneg hS) hlog2K.le
  have h8m : ((8 : ℝ) ^ d) ^ m ≤ (8 : ℝ) ^ d * S ^ ε := by
    rw [← Real.rpow_natCast ((8 : ℝ) ^ d) m]
    calc ((8 : ℝ) ^ d) ^ (m : ℝ)
        ≤ ((8 : ℝ) ^ d) ^ (Real.log S / Real.log (2 * K) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (Nat.ceil_lt_add_one hrnn).le
      _ = ((8 : ℝ) ^ d) ^ (Real.log S / Real.log (2 * K)) * (8 : ℝ) ^ d := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ ((2 * K) ^ ε) ^ (Real.log S / Real.log (2 * K)) * (8 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h8_le hrnn) (by positivity)
      _ = (8 : ℝ) ^ d * S ^ ε := by
          rw [mul_comm]; congr 1
          rw [← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity),
            Real.rpow_def_of_pos hS0]; congr 1; field_simp
  rw [show (4 : ℝ≥0∞) ^ d * ((8 : ℝ≥0∞) ^ d) ^ m =
        ENNReal.ofReal ((4 : ℝ) ^ d * ((8 : ℝ) ^ d) ^ m) by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]; norm_num]
  exact ENNReal.ofReal_le_ofReal (by
    calc (4 : ℝ) ^ d * ((8 : ℝ) ^ d) ^ m ≤ (4 : ℝ) ^ d * ((8 : ℝ) ^ d * S ^ ε) := by gcongr
      _ = (4 : ℝ) ^ d * (8 : ℝ) ^ d * S ^ ε := by ring)

end KAxisKakeya

section GeneralKLinearKakeya

private noncomputable def euclidProd {d k : ℕ} {ι : Type*}
    (s : Fin k → Finset ι) (a v : Fin k → ι → EuclideanSpace ℝ (Fin d))
    (c : Fin k → ι → ℝ≥0∞) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∏ j : Fin k,
    (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) r).indicator 1 x) ^ (1 / ((k : ℝ) - 1))

private lemma measurableSet_euclidTube {d : ℕ} (a v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (euclidTube a v r) := by
  rw [show euclidTube a v r = {x | ‖(x - a) - ⟪x - a, v⟫_ℝ • v‖ ≤ r} by
    ext x; exact mem_euclidTube_iff]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma lintegral_euclidProd_eq_zero {d k : ℕ} (hk : 2 ≤ k) {ι : Type*}
    (A : Set (EuclideanSpace ℝ (Fin d))) (s : Fin k → Finset ι)
    (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞) (r : ℝ)
    {j₀ : Fin k} (hj₀ : s j₀ = ∅) : ∫⁻ x in A, euclidProd s a v c r x ∂volume = 0 := by
  rw [lintegral_congr fun x ↦ show euclidProd s a v c r x = 0 from
    Finset.prod_eq_zero (Finset.mem_univ j₀) <| by
      rw [hj₀, Finset.sum_empty, ENNReal.zero_rpow_of_pos (one_div_sub_one_pos hk)],
    lintegral_zero]

private lemma rpow_finset_sum_le_sum_rpow_k {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add_right ih _)

private lemma exists_sphere_grid (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    let M := max 1 (Nat.ceil (2 * Real.sqrt (d : ℝ) / β))
    ∃ cell : EuclideanSpace ℝ (Fin d) → (Fin d → Fin (M + 1)),
      ∀ u w : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ‖w‖ = 1 → cell u = cell w → ‖u - w‖ ≤ β := by
  intro M
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge : 2 * Real.sqrt (d : ℝ) / β ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨fun u l ↦ ⟨min M (Nat.floor (((u l + 1) / 2) * (M : ℝ))), by omega⟩,
    fun u w hu hw hcw ↦ ?_⟩
  have hcoord : ∀ l, |u l - w l| ≤ 2 / (M : ℝ) := fun l ↦ by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ((z l + 1) / 2) * (M : ℝ)
    have hfl : ∀ z, ‖z‖ = 1 → Nat.floor (f z) ≤ M ∧ 0 ≤ f z := fun z hz ↦
      have hb := abs_le.mp (hz ▸ abs_apply_le_norm z l)
      ⟨Nat.floor_le_of_le (by dsimp only [f]; nlinarith), by dsimp only [f]; nlinarith⟩
    have hl : Nat.floor (f u) = Nat.floor (f w) := by
      have h0 := congrArg Fin.val (congr_fun hcw l); dsimp only at h0
      rwa [min_eq_right (hfl u hu).1, min_eq_right (hfl w hw).1] at h0
    have h1 := Nat.floor_le (hfl u hu).2; have h2 := (Nat.lt_floor_add_one (f u)).le
    have h3 := Nat.floor_le (hfl w hw).2; have h4 := (Nat.lt_floor_add_one (f w)).le
    rw [← hl] at h3 h4
    have hdiff : |f u - f w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show f u - f w = (u l - w l) * ((M : ℝ) / 2) by dsimp only [f]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < (M : ℝ) / 2)] at hdiff
    exact (by field_simp : |u l - w l| = (|u l - w l| * ((M : ℝ) / 2)) * (2 / (M : ℝ))).trans_le
      ((mul_le_mul_of_nonneg_right hdiff (by positivity)).trans_eq (one_mul _))
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt <| (Finset.sum_le_card_nsmul Finset.univ _ ((2 / (M : ℝ)) ^ 2)
    fun l _ ↦ by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact sq_le_sq'
        (by linarith [hcoord l, abs_nonneg (u l - w l)]) (hcoord l)).trans ?_).trans_eq
    (Real.sqrt_sq hβ.le)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 2 * Real.sqrt (d : ℝ) / (M : ℝ) ≤ β :=
    (div_le_iff₀ hM_r).mpr (by linarith [(div_le_iff₀ hβ).mp hM_ge])
  have h2 := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) / (M : ℝ) by positivity])
    h1
  have h3 : (2 * Real.sqrt (d : ℝ) / (M : ℝ)) ^ 2 = (d : ℝ) * (2 / (M : ℝ)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

private lemma cluster_tube_incl {d : ℕ} (j : Fin d)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hA_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (l : Fin d), |A u l| ≤ L₀ * ‖u‖)
    {a v : EuclideanSpace ℝ (Fin d)} (huj : (A v).ofLp j ≠ 0)
    (hv'_le : ∀ l, l ≠ j → |((A v).ofLp j)⁻¹ * (A v).ofLp l| ≤ 1)
    (z : Fin d → ℝ) (hz : A.symm (WithLp.toLp 2 ((2 * L₀) • z)) ∈ euclidTube a v 1) :
    z ∈ axisTube d j ((2 * L₀)⁻¹ • (A a).ofLp) (((A v).ofLp j)⁻¹ • (A v).ofLp) 1 := by
  set R₀ : ℝ := 2 * L₀; have hR₀ : 0 < R₀ := by positivity
  rw [mem_axisTube_iff]; intro l hlj
  set x := A.symm (WithLp.toLp 2 (R₀ • z)); set t := ⟪x - a, v⟫_ℝ; set r := (x - a) - t • v
  have hr : ‖r‖ ≤ 1 := mem_euclidTube_iff.mp hz
  have hAy : WithLp.toLp 2 (R₀ • z) - A a = t • A v + A r := by
    rw [← show A (x - a) = WithLp.toLp 2 (R₀ • z) - A a by rw [map_sub, A.apply_symm_apply],
      show x - a = t • v + r by dsimp only [r]; abel, map_add, map_smul]
  have hd : ∀ m, R₀ * z m - A a m = t * (A v).ofLp m + A r m := fun m ↦ by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w m) hAy
  set sv : ℝ := ((A v).ofLp j)⁻¹ * (A v).ofLp l
  set err : ℝ := z l - (R₀⁻¹ * A a l + (z j - R₀⁻¹ * A a j) * sv)
  have hrel : R₀ * err = A r l - A r j * sv := by
    calc R₀ * err = (R₀ * z l - R₀ * (R₀⁻¹ * A a l)) - (R₀ * z j - R₀ * (R₀⁻¹ * A a j)) * sv := by
          dsimp only [err]; ring
      _ = (t * (A v).ofLp l + A r l) - (t * (A v).ofLp j + A r j) * sv := by
          rw [mul_inv_cancel_left₀ hR₀.ne', mul_inv_cancel_left₀ hR₀.ne', hd l, hd j]
      _ = A r l - A r j * sv := by dsimp only [sv]; field_simp; ring
  change |err| ≤ 1; refine (mul_le_iff_le_one_right hR₀).mp ?_
  rw [show R₀ * |err| = |R₀ * err| by rw [abs_mul, abs_of_pos hR₀], hrel]
  have htri := abs_sub (A r l) (A r j * sv); rw [abs_mul] at htri
  have hprod := mul_le_mul ((hA_coord r j).trans (by nlinarith))
    (hv'_le l hlj) (abs_nonneg _) hL₀.le
  have hrl : |A r l| ≤ L₀ := (hA_coord r l).trans (by nlinarith)
  dsimp only [R₀]; linarith

private lemma kLinearKakeya_cluster {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ (σ S : ℝ), 0 < σ → 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (v₀ : Fin k → EuclideanSpace ℝ (Fin d))
        {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ‖v₀ j‖ = 1) → σ ≤ kParallelepipedVol v₀ →
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1 ∧
          ‖v j i - v₀ j‖ ≤ σ / (8 * K * (d : ℝ) ^ 2 * (d.factorial : ℝ))) →
        ∫⁻ x in Metric.closedBall x₀ S, euclidProd s a v c 1 x ∂volume ≤
          ENNReal.ofReal (C₁ * σ ^ (-(d : ℝ)) * S ^ ε) * weightProd s c := by
  obtain ⟨K, hK, C₀, hC₀, haxis⟩ := kAxisKakeya_box hk hkd hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set M₀ : ℝ := (d : ℝ) ^ 2 * (d.factorial : ℝ)
  set C₁ : ℝ := (d.factorial : ℝ) * (2 * M₀) ^ d * C₀
  refine ⟨K, hK, C₁, by positivity, fun σ S hσ hS x₀ v₀ ι s a v c hv₀ hvol hv ↦ ?_⟩
  obtain ⟨A, hA_vj, _, _, hdet_A, _, hA_norm, _⟩ :=
    exists_continuousLinearEquiv_of_kParallelepipedVol hkd hσ hv₀ hvol
  set L₀ : ℝ := M₀ / σ; have hL₀ : 0 < L₀ := by positivity
  set R₀ : ℝ := 2 * L₀; have hR₀ : 0 < R₀ := by positivity
  have hA_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (l : Fin d), |A u l| ≤ L₀ * ‖u‖ := fun u l ↦
    (abs_apply_le_norm (A u) l).trans <| (ContinuousLinearMap.le_opNorm
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) u).trans
      (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg u))
  let uvec : Fin k → ι → Fin d → ℝ := fun j i ↦ (A (v j i)).ofLp
  let v' : Fin k → ι → Fin d → ℝ := fun j i ↦ (uvec j i (Fin.castLE hkd j))⁻¹ • uvec j i
  let a' : Fin k → ι → Fin d → ℝ := fun j i ↦ R₀⁻¹ • (A (a j i)).ofLp
  have hu_coord : ∀ j, ∀ i ∈ s j, ∀ l,
      |uvec j i l - (Pi.single (Fin.castLE hkd j) (1 : ℝ) : Fin d → ℝ) l| ≤ 1 / (8 * K) := by
    intro j i hi l
    rw [show uvec j i l - (Pi.single (Fin.castLE hkd j) (1 : ℝ) : Fin d → ℝ) l = A (v j i - v₀ j) l
      by rw [map_sub, hA_vj j]; simp [uvec, Pi.single_apply]]
    exact ((hA_coord _ l).trans (mul_le_mul_of_nonneg_left
      (by simpa only [M₀, mul_assoc] using (hv j i hi).2) hL₀.le)).trans_eq
      (by dsimp only [L₀, M₀]; field_simp)
  have huj_ge : ∀ j, ∀ i ∈ s j, 1 / 2 ≤ uvec j i (Fin.castLE hkd j) := fun j i hi ↦ by
    have h := abs_le.mp (hu_coord j i hi (Fin.castLE hkd j)); simp only [Pi.single_eq_same] at h
    have : 1 / (8 * K) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith [h.1]
  have hv'_slope : ∀ j, ∀ i ∈ s j, ∀ l, l ≠ Fin.castLE hkd j → |v' j i l| ≤ 1 / (4 * K) := by
    intro j i hi l hlj; have huj := huj_ge j i hi
    have hul : |uvec j i l| ≤ 1 / (8 * K) := by
      simpa [Pi.single_eq_of_ne hlj] using hu_coord j i hi l
    simp only [v', Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos (by linarith : 0 < uvec j i (Fin.castLE hkd j))]
    exact (mul_le_mul ((inv_le_comm₀ (by linarith : (0 : ℝ) < uvec j i (Fin.castLE hkd j))
        (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
      hul (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let b : Fin d → ℝ := fun l ↦ R₀⁻¹ * A x₀ l - S / 2
  have hbox_incl : ∀ z : Fin d → ℝ,
      A.symm (WithLp.toLp 2 (R₀ • z)) ∈ Metric.closedBall x₀ S → z ∈ axisBox d b S := by
    intro z hz; rw [mem_axisBox_iff]; intro l; rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 : |R₀ * z l - A x₀ l| ≤ L₀ * S :=
      (show R₀ * z l - A x₀ l = A (A.symm (WithLp.toLp 2 (R₀ • z)) - x₀) l by
        rw [map_sub, A.apply_symm_apply]; rfl) ▸
      (hA_coord _ l).trans (mul_le_mul_of_nonneg_left hz hL₀.le)
    rw [show R₀ * z l - A x₀ l = R₀ * (z l - R₀⁻¹ * A x₀ l) by field_simp, abs_mul,
      abs_of_pos hR₀] at h2
    have hdiv := abs_le.mp (show |z l - R₀⁻¹ * A x₀ l| ≤ S / 2 by dsimp only [R₀] at h2; nlinarith)
    exact ⟨by dsimp only [b]; linarith [hdiv.1], by dsimp only [b]; linarith [hdiv.2]⟩
  have hdet_symm_le : |LinearMap.det A.symm.toLinearEquiv.toLinearMap| ≤ (d.factorial : ℝ) := by
    have hmul := congrArg LinearMap.det (LinearMap.ext fun x ↦ A.apply_symm_apply x :
      A.toLinearMap.comp A.symm.toLinearEquiv.toLinearMap = LinearMap.id)
    rw [LinearMap.det_comp, LinearMap.det_id] at hmul
    rw [show |LinearMap.det A.symm.toLinearEquiv.toLinearMap| = kParallelepipedVol v₀ by
      rw [← one_mul |LinearMap.det A.symm.toLinearEquiv.toLinearMap|,
        ← mul_inv_cancel₀ (lt_of_lt_of_le hσ hvol).ne', mul_assoc, ← hdet_A, ← abs_mul, hmul,
        abs_one, mul_one]]
    exact (kParallelepipedVol_le_factorial hv₀).trans (by exact_mod_cast Nat.factorial_le hkd)
  have hvol_equiv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← lintegral_indicator measurableSet_closedBall,
    lintegral_comp_linearEquiv A.symm.toLinearEquiv,
    ← hvol_equiv.symm.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding,
    lintegral_comp_smul_pos hR₀]
  simp only [Module.finrank_fin_fun]
  have hle_axis : ∫⁻ z : Fin d → ℝ, (Metric.closedBall x₀ S).indicator (euclidProd s a v c 1)
        (A.symm (WithLp.toLp 2 (R₀ • z))) ∂volume ≤
      ∫⁻ z in axisBox d b S, axisProd hkd s a' v' c 1 z ∂volume := by
    rw [← lintegral_indicator (measurableSet_axisBox_k d b S)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : A.symm (WithLp.toLp 2 (R₀ • z)) ∈ Metric.closedBall x₀ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hbox_incl z hz)]
      refine Finset.prod_le_prod fun j _ ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ ?_) (one_div_sub_one_pos hk).le
      by_cases ht : A.symm (WithLp.toLp 2 (R₀ • z)) ∈ euclidTube (a j i) (v j i) 1
      · have hinc := cluster_tube_incl (Fin.castLE hkd j) A hL₀ hA_coord
          (by linarith [huj_ge j i hi])
          (fun l hlj ↦ (hv'_slope j i hi l hlj).trans
            ((div_le_one (by positivity)).mpr (by linarith))) z ht
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hinc]; rfl
      · rw [Set.indicator_of_notMem ht]; simp
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  calc ENNReal.ofReal |LinearMap.det A.symm.toLinearEquiv.toLinearMap| *
        (ENNReal.ofReal (R₀ ^ d) * ∫⁻ z, (Metric.closedBall x₀ S).indicator (euclidProd s a v c 1)
            (A.symm (WithLp.toLp 2 (R₀ • z))) ∂volume)
      ≤ ENNReal.ofReal (d.factorial : ℝ) * (ENNReal.ofReal (R₀ ^ d) *
          (ENNReal.ofReal (C₀ * S ^ ε) * weightProd s c)) := by
        gcongr; exact hle_axis.trans (haxis S hS b s a' v' c hv'_slope)
    _ = ENNReal.ofReal (C₁ * σ ^ (-(d : ℝ)) * S ^ ε) * weightProd s c := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show R₀ ^ d = (2 * M₀) ^ d * σ ^ (-(d : ℝ)) by
          rw [show R₀ = (2 * M₀) / σ by dsimp only [R₀, L₀]; ring, div_pow,
            Real.rpow_neg hσ.le, Real.rpow_natCast, div_eq_mul_inv]]
        dsimp only [C₁]; ring

/-- **Axis-aligned small-angle $k$-linear Kakeya inequality** on `Metric.closedBall x₀ S` in
`EuclideanSpace ℝ (Fin d)` ($2 \le k \le d$) with $S^\varepsilon$ loss. -/
theorem kLinearKakeya_axis {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (S : ℝ), 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1 ∧
          ‖v j i - EuclideanSpace.single (Fin.castLE hkd j) 1‖ ≤ β) →
        ∫⁻ x in Metric.closedBall x₀ S,
            ∏ j : Fin k,
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((k : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (C * S ^ ε) *
            ∏ j : Fin k, (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1)) := by
  obtain ⟨K, hK, C₁, hC₁, hcl⟩ := kLinearKakeya_cluster hk hkd hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨1 / (8 * K * (d : ℝ) ^ 2 * (d.factorial : ℝ)), by positivity, C₁, hC₁,
    fun S hS x₀ ι s a v c hv ↦ ?_⟩
  let v₀ : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single (Fin.castLE hkd j) 1
  have hv₀_orth : Orthonormal ℝ v₀ := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show Fin.castLE hkd i ≠ Fin.castLE hkd j from
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))]
  simpa only [euclidProd, weightProd, Real.one_rpow, mul_one] using
    hcl 1 S zero_lt_one hS x₀ v₀ s a v c hv₀_orth.1
      (by rw [kParallelepipedVol_orthonormal hv₀_orth]) hv

/-- **General $\sigma$-transverse $k$-linear Kakeya inequality** on `EuclideanSpace ℝ (Fin d)`
($2 \le k \le d$) for unit-radius tubes on `Metric.closedBall x₀ S`, with explicit polynomial
$\sigma^{-\kappa}$ dependence and constant `C > 0` independent of `σ`, `S`, and `x₀`. -/
theorem kLinearKakeya_euclid {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (σ S : ℝ), 0 < σ → 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin k → ι, (∀ j, f j ∈ s j) →
          σ ≤ kParallelepipedVol (fun j ↦ v j (f j))) →
        ∫⁻ x in Metric.closedBall x₀ S,
            ∏ j : Fin k,
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((k : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (C * σ ^ (-κ) * S ^ ε) *
            ∏ j : Fin k, (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1)) := by
  classical
  obtain ⟨K, hK, C₁, hC₁, hcl⟩ := kLinearKakeya_cluster hk hkd hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hk1_pos := one_div_sub_one_pos hk
  have hk1_le1 : 1 / ((k : ℝ) - 1) ≤ 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  set M₀ : ℝ := (d : ℝ) ^ 2 * (d.factorial : ℝ)
  set C₂ : ℝ := 16 * K * M₀ * Real.sqrt (d : ℝ) + 2 * (d.factorial : ℝ)
  set κ : ℝ := (((k + 1) * d : ℕ) : ℝ)
  have hκ : 0 < κ := by dsimp only [κ]; exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (by omega)
  refine ⟨C₂ ^ (k * d) * C₁, by positivity, κ, hκ, fun σ S hσ hS x₀ ι s a v c hv hvol ↦ ?_⟩
  change ∫⁻ x in Metric.closedBall x₀ S, euclidProd s a v c 1 x ∂volume ≤
    ENNReal.ofReal (C₂ ^ (k * d) * C₁ * σ ^ (-κ) * S ^ ε) * weightProd s c
  by_cases hall : ∀ j : Fin k, (s j).Nonempty
  · choose f₀ hf₀ using hall
    have hσ_le : σ ≤ (d.factorial : ℝ) := (hvol f₀ hf₀).trans <|
      (kParallelepipedVol_le_factorial fun j ↦ hv j (f₀ j) (hf₀ j)).trans
        (by exact_mod_cast Nat.factorial_le hkd)
    set β : ℝ := σ / (8 * K * M₀); have hβ : 0 < β := by positivity
    set M : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (d : ℝ) / β))
    obtain ⟨cell, hcell_dist⟩ := exists_sphere_grid d hβ
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ C₂ / σ := by
      have hmax : (M : ℝ) ≤ 2 * Real.sqrt (d : ℝ) / β + 1 := by
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (by linarith [show (0 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) / β by positivity])
          (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ (d.factorial : ℝ) / σ := (one_le_div hσ).mpr hσ_le
      have hrew : 2 * Real.sqrt (d : ℝ) / β = 16 * K * M₀ * Real.sqrt (d : ℝ) / σ := by
        dsimp only [β]; field_simp; ring
      have hC2 : C₂ / σ = 16 * K * M₀ * Real.sqrt (d : ℝ) / σ + 2 * ((d.factorial : ℝ) / σ) := by
        dsimp only [C₂]; ring
      rw [Nat.cast_add, Nat.cast_one, hC2]; linarith
    let G := Fin d → Fin (M + 1)
    let sub : Fin k → G → Finset ι := fun j ω ↦ (s j).filter (fun i ↦ cell (v j i) = ω)
    have hpt : ∀ x, euclidProd s a v c 1 x ≤
        ∑ Ω : Fin k → G, euclidProd (fun j ↦ sub j (Ω j)) a v c 1 x := fun x ↦ by
      calc euclidProd s a v c 1 x
          ≤ ∏ j : Fin k, ∑ ω : G,
              (∑ i ∈ sub j ω, c j i * (euclidTube (a j i) (v j i) 1).indicator 1 x) ^
                (1 / ((k : ℝ) - 1)) := Finset.prod_le_prod fun j _ ↦ by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ cell (v j i))
              (fun _ _ ↦ Finset.mem_univ _)]
            exact rpow_finset_sum_le_sum_rpow_k Finset.univ _ hk1_pos hk1_le1
        _ = ∑ Ω : Fin k → G, euclidProd (fun j ↦ sub j (Ω j)) a v c 1 x := Fintype.prod_sum _
    have hterm : ∀ Ω : Fin k → G,
        ∫⁻ x in Metric.closedBall x₀ S, euclidProd (fun j ↦ sub j (Ω j)) a v c 1 x ∂volume ≤
        ENNReal.ofReal (C₁ * σ ^ (-(d : ℝ)) * S ^ ε) * weightProd s c := fun Ω ↦ by
      by_cases hne : ∀ j, (sub j (Ω j)).Nonempty
      · choose f hf using hne
        refine (hcl σ S hσ hS x₀ (fun j ↦ v j (f j)) (fun j ↦ sub j (Ω j)) a v c
          (fun j ↦ hv j (f j) (Finset.mem_filter.mp (hf j)).1)
          (hvol f fun j ↦ (Finset.mem_filter.mp (hf j)).1) fun j i hi ↦ by
            have hi' := Finset.mem_filter.mp hi; have hfj := Finset.mem_filter.mp (hf j)
            refine ⟨hv j i hi'.1, ?_⟩
            simpa only [β, M₀, mul_assoc] using
              hcell_dist _ _ (hv j i hi'.1) (hv j (f j) hfj.1) (hi'.2.trans hfj.2.symm)).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hk1_pos.le) bot_le
      · push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
        rw [lintegral_euclidProd_eq_zero hk _ _ _ _ _ _ hj₀]; exact bot_le
    have hcard_le : (Fintype.card (Fin k → G) : ℝ) ≤ C₂ ^ (k * d) * σ ^ (-((k * d : ℕ) : ℝ)) := by
      rw [show (Fintype.card (Fin k → G) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ (k * d) by
        simp only [G, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ,
          Nat.cast_pow, ← pow_mul, mul_comm d k]]
      exact (pow_le_pow_left₀ (by positivity) hM1_le _).trans_eq
        (by rw [div_pow, Real.rpow_neg hσ.le, Real.rpow_natCast, div_eq_mul_inv])
    calc _ ≤ ∑ Ω : Fin k → G, ∫⁻ x in Metric.closedBall x₀ S,
              euclidProd (fun j ↦ sub j (Ω j)) a v c 1 x ∂volume :=
            (lintegral_mono hpt).trans_eq <| lintegral_finsetSum _ fun Ω _ ↦
              Finset.measurable_prod Finset.univ fun j _ ↦ (Finset.measurable_sum _ fun i _ ↦
                measurable_const.mul (measurable_const.indicator
                  (measurableSet_euclidTube _ _ _))).pow_const _
      _ ≤ ENNReal.ofReal ((Fintype.card (Fin k → G) : ℝ) * (C₁ * σ ^ (-(d : ℝ)) * S ^ ε)) *
            weightProd s c :=
          (Finset.sum_le_card_nsmul Finset.univ _ _ fun Ω _ ↦ hterm Ω).trans_eq <| by
            rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C₂ ^ (k * d) * C₁ * σ ^ (-κ) * S ^ ε) * weightProd s c := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          have hκ_eq : σ ^ (-((k * d : ℕ) : ℝ)) * σ ^ (-(d : ℝ)) = σ ^ (-κ) := by
            rw [← Real.rpow_add hσ]; congr 1; dsimp only [κ]; push_cast; ring
          exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq
            (by rw [← hκ_eq]; ring)
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    rw [lintegral_euclidProd_eq_zero hk _ _ _ _ _ _ hj₀]; exact bot_le

/-- **Rescaled $\sigma$-transverse $k$-linear Kakeya inequality** for tubes of uniform radius
$r > 0$ inside `Metric.closedBall x₀ (r * S)` ($2 \le k \le d$). -/
theorem kLinearKakeya_euclid_radius {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (σ r S : ℝ), 0 < σ → 0 < r → 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin k → ι, (∀ j, f j ∈ s j) →
          σ ≤ kParallelepipedVol (fun j ↦ v j (f j))) →
        ∫⁻ x in Metric.closedBall x₀ (r * S),
            ∏ j : Fin k,
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) r).indicator 1 x) ^
                (1 / ((k : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (r ^ d * C * σ ^ (-κ) * S ^ ε) *
            ∏ j : Fin k, (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1)) := by
  obtain ⟨C, hC, κ, hκ, hmk⟩ := kLinearKakeya_euclid hk hkd hε
  refine ⟨C, hC, κ, hκ, fun σ r S hσ hr hS x₀ ι s a v c hv hvol ↦ ?_⟩
  rw [← lintegral_indicator measurableSet_closedBall, lintegral_comp_smul_pos hr]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hcongr :
      ∫⁻ y, (Metric.closedBall x₀ (r * S)).indicator (euclidProd s a v c r) (r • y) ∂volume =
      ∫⁻ y in Metric.closedBall (r⁻¹ • x₀) S,
        euclidProd s (fun j i ↦ r⁻¹ • a j i) v c 1 y ∂volume := by
    rw [← lintegral_indicator measurableSet_closedBall]; refine lintegral_congr fun y ↦ ?_
    have hball : r • y ∈ Metric.closedBall x₀ (r * S) ↔ y ∈ Metric.closedBall (r⁻¹ • x₀) S := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      rw [show r • y - x₀ = r • (y - r⁻¹ • x₀) by rw [smul_sub, smul_inv_smul₀ hr.ne'],
        norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_mul_iff_right₀ hr
    have htube : ∀ j i, r • y ∈ euclidTube (a j i) (v j i) r ↔
        y ∈ euclidTube (r⁻¹ • a j i) (v j i) 1 := fun j i ↦ by
      simp only [mem_euclidTube_iff]
      rw [show (r • y - a j i) - ⟪r • y - a j i, v j i⟫_ℝ • v j i =
          r • ((y - r⁻¹ • a j i) - ⟪y - r⁻¹ • a j i, v j i⟫_ℝ • v j i) by
          rw [show r • y - a j i = r • (y - r⁻¹ • a j i) by rw [smul_sub, smul_inv_smul₀ hr.ne'],
            real_inner_smul_left, mul_smul, ← smul_sub], norm_smul, Real.norm_of_nonneg hr.le]
      exact ⟨(mul_le_iff_le_one_right hr).mp, (mul_le_iff_le_one_right hr).mpr⟩
    by_cases hy : y ∈ Metric.closedBall (r⁻¹ • x₀) S
    · rw [Set.indicator_of_mem (hball.mpr hy), Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ _) <| Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases ht : y ∈ euclidTube (r⁻¹ • a j i) (v j i) 1
      · rw [Set.indicator_of_mem ((htube j i).mpr ht), Set.indicator_of_mem ht]; rfl
      · rw [Set.indicator_of_notMem (mt (htube j i).mp ht), Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem (mt hball.mp hy), Set.indicator_of_notMem hy]
  change ENNReal.ofReal (r ^ d) * ∫⁻ y,
    (Metric.closedBall x₀ (r * S)).indicator (euclidProd s a v c r) (r • y) ∂volume ≤ _
  rw [hcongr]
  refine (mul_le_mul_of_nonneg_left
    (hmk σ S hσ hS (r⁻¹ • x₀) s (fun j i ↦ r⁻¹ • a j i) v c hv hvol) bot_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- **Unit-ball tube-volume $k$-linear Kakeya inequality** ($2 \le k \le d$): for $R \ge 1$ and
$\sigma$-transverse tubes of radius $r = R^{-1/2}$ inside `Metric.closedBall x₀ 1`, factoring
$r^{d-1}$ into each weight yields $R^{(d - k) / (2 (k - 1))} R^\varepsilon \sigma^{-\kappa}$. -/
theorem kLinearKakeya_unitBall_rpow {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (σ R : ℝ), 0 < σ → 1 ≤ R →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ι : Type*} (s : Fin k → Finset ι)
        (a v : Fin k → ι → EuclideanSpace ℝ (Fin d)) (c : Fin k → ι → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin k → ι, (∀ j, f j ∈ s j) →
          σ ≤ kParallelepipedVol (fun j ↦ v j (f j))) →
        ∫⁻ x in Metric.closedBall x₀ 1,
            ∏ j : Fin k,
              (∑ i ∈ s j, c j i *
                (euclidTube (a j i) (v j i) (R ^ (-(1 / 2 : ℝ)))).indicator 1 x) ^
                (1 / ((k : ℝ) - 1)) ∂volume ≤
          ENNReal.ofReal (C * σ ^ (-κ) * R ^ ε *
              R ^ (((d : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1)))) *
            ∏ j : Fin k,
              (∑ i ∈ s j, c j i * ENNReal.ofReal ((R ^ (-(1 / 2 : ℝ))) ^ (d - 1))) ^
                (1 / ((k : ℝ) - 1)) := by
  obtain ⟨C, hC, κ, hκ, hrad⟩ := kLinearKakeya_euclid_radius hk hkd (show 0 < 2 * ε by linarith)
  refine ⟨C, hC, κ, hκ, fun σ R hσ hR x₀ ι s a v c hv hvol ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set r : ℝ := R ^ (-(1 / 2 : ℝ)); set S : ℝ := R ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hR0 _
  have hbound := hrad σ r S hσ hr_pos (Real.one_le_rpow hR (by norm_num)) x₀ s a v c hv hvol
  rw [show r * S = 1 by dsimp only [r, S]; rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero],
    show S ^ (2 * ε) = R ^ ε by
      dsimp only [S]; rw [← Real.rpow_mul hR0.le]; congr 1; ring] at hbound
  refine hbound.trans_eq ?_
  have hfactor :
      ∏ j : Fin k, (∑ i ∈ s j, c j i * ENNReal.ofReal (r ^ (d - 1))) ^ (1 / ((k : ℝ) - 1)) =
        ENNReal.ofReal (((r ^ (d - 1)) ^ (1 / ((k : ℝ) - 1))) ^ k) * weightProd s c := by
    have hterm : ∀ j, (∑ i ∈ s j, c j i * ENNReal.ofReal (r ^ (d - 1))) ^ (1 / ((k : ℝ) - 1)) =
        ENNReal.ofReal ((r ^ (d - 1)) ^ (1 / ((k : ℝ) - 1))) *
          (∑ i ∈ s j, c j i) ^ (1 / ((k : ℝ) - 1)) := fun j ↦ by
      rw [← Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ (one_div_sub_one_pos hk).le, mul_comm,
        ENNReal.ofReal_rpow_of_pos (pow_pos hr_pos _)]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (Real.rpow_nonneg (pow_nonneg hr_pos.le _) _)]; rfl
  rw [hfactor, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hr_id : R ^ (((d : ℝ) - (k : ℝ)) / (2 * ((k : ℝ) - 1))) *
      ((r ^ (d - 1)) ^ (1 / ((k : ℝ) - 1))) ^ k = r ^ d := by
    dsimp only [r]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) (d - 1), ← Real.rpow_mul hR0.le,
      ← Real.rpow_mul hR0.le, ← Real.rpow_natCast _ k, ← Real.rpow_mul hR0.le,
      ← Real.rpow_add hR0, ← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul hR0.le, hd1]
    congr 1; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ((k : ℝ) - 1) ≠ 0 := by linarith
    field_simp; ring
  rw [← hr_id]; ring

end GeneralKLinearKakeya

end PaperLib.MeasureTheory
