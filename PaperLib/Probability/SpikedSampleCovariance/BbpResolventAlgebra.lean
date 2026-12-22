module

public import PaperLib.Probability.SpikedSampleCovariance.QuadraticMoment
public import PaperLib.Probability.SpikedSampleCovariance.ResolventConcentration

import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Deterministic Resolvent Algebra, Ward Identities, and Silverstein Master Identity

This module collects the deterministic linear-algebraic identities used in both bulk
Marchenko–Pastur convergence and the Bai–Silverstein spectral-edge bootstrap for real sample
matrices `Y : Matrix (Fin p) (Fin n) ℝ` and positive-semidefinite population covariance matrices
`B : Matrix (Fin p) (Fin p) ℝ`:

1. **Leave-one-column-out Sherman–Morrison and push-through identities**: `gramRes`, `compRes`,
   `looQuad`, `looBeta`, rank-one resolvent updates, `D *ᵥ y_j = β_j • (D_(j) *ᵥ y_j)`,
   `compRes Y z = -z⁻¹ • 1 + z⁻¹ • (Yᴴ * D * Y)`, and `compRes Y z j j = -β_j / z`.
2. **Upper-half-plane positivity, Ward identity, and Bai–Silverstein Lemma 2.6**:
   `Im (vᴴ R v) = Im z * ‖R v‖₂²`, `‖tr((D - D_(j)) * W)‖ ≤ ‖W‖ / Im z`,
   `0 ≤ Im (z * vᴴ R v)` for PSD matrices, and `‖β_j‖ ≤ ‖z‖ / Im z`.
3. **Frobenius–Ward bounds, eigenvalue counting, and Cauchy interlacing**:
   `frobeniusSqC R = Im (tr R) / Im z`, `Im tr(R * B) ≤ ‖B‖ * Im z * frobeniusSqC R`,
   outside-support Frobenius bounds for `R` and `R²`, and `eigCountGt (S_(j)) a ≤ eigCountGt S a`.
4. **Silverstein approximate inverse and exact master identity**:
   `silversteinApproxInv B z m = (-z • (1 + m • Bℂ))⁻¹`, operator-norm bounds, and the exact
   decomposition of `1 + z m_n - (p/n) m ∫ t / (1 + t m) dH_B`.
5. **Exact rank-one bilinear leave-one-out factorization** for `Wᵀ * compRes Y z * W`.
-/

public section

noncomputable section

open Matrix Complex Set MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators ComplexConjugate

namespace ProbabilityTheory

section CoreDefs

/-- Zero out column `j` of a real `p × n` matrix `Y`. -/
def zeroCol {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    Matrix (Fin p) (Fin n) ℝ :=
  fun i l ↦ if l = j then 0 else Y i l

theorem zeroCol_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    zeroCol Y j = fun i l ↦ if l = j then 0 else Y i l := by rfl

@[simp]
theorem zeroCol_apply_same {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    zeroCol Y j i j = 0 := by simp [zeroCol_def]

@[simp]
theorem zeroCol_apply_ne {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) {j l : Fin n}
    (h : l ≠ j) : zeroCol Y j i l = Y i l := by simp [zeroCol_def, h]

@[simp]
theorem zeroCol_zero {p n : ℕ} (j : Fin n) : zeroCol (0 : Matrix (Fin p) (Fin n) ℝ) j = 0 := by
  ext i l; by_cases h : l = j <;> simp [zeroCol_def]

/-- Zero out row `j` of a real `n × r` matrix `W`. -/
def zeroRow {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) :
    Matrix (Fin n) (Fin r) ℝ :=
  fun l s ↦ if l = j then 0 else W l s

theorem zeroRow_def {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) :
    zeroRow W j = fun l s ↦ if l = j then 0 else W l s := by rfl

@[simp]
theorem zeroRow_apply_same {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) (s : Fin r) :
    zeroRow W j j s = 0 := by simp [zeroRow_def]

@[simp]
theorem zeroRow_apply_ne {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) {j l : Fin n} (s : Fin r)
    (h : l ≠ j) : zeroRow W j l s = W l s := by simp [zeroRow_def, h]

@[simp]
theorem zeroRow_zero {n r : ℕ} (j : Fin n) : zeroRow (0 : Matrix (Fin n) (Fin r) ℝ) j = 0 := by
  ext l s; by_cases h : l = j <;> simp [zeroRow_def]

/-- Column `j` of a real `p × n` matrix `Y`, viewed as a vector in `ℂ^p`. -/
def colVecC {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Fin p → ℂ :=
  fun i ↦ (Y i j : ℂ)

theorem colVecC_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    colVecC Y j = fun i ↦ (Y i j : ℂ) := by rfl

@[simp]
theorem colVecC_apply {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (i : Fin p) :
    colVecC Y j i = (Y i j : ℂ) := by rfl

@[simp]
theorem star_colVecC {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    star (colVecC Y j) = colVecC Y j := by ext i; simp [colVecC_def]

/-- Gram resolvent `(Yℂ * Yℂᴴ - z • 1)⁻¹` of a real `p × n` matrix `Y`. -/
def gramRes {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹

theorem gramRes_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    gramRes Y z =
      (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ -
        z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ := by rfl

/-- Companion resolvent `(Yℂᴴ * Yℂ - z • 1)⁻¹` of a real `p × n` matrix `Y`. -/
def compRes {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Y.map Complex.ofReal)ᴴ * Y.map Complex.ofReal - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

theorem compRes_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    compRes Y z =
      ((Y.map Complex.ofReal)ᴴ * Y.map Complex.ofReal -
        z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by rfl

/-- Leave-one-out quadratic form `y_jᴴ * D_(j) * y_j`. -/
def looQuad {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) : ℂ :=
  star (colVecC Y j) ⬝ᵥ (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)

theorem looQuad_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) :
    looQuad Y j z = star (colVecC Y j) ⬝ᵥ (gramRes (zeroCol Y j) z *ᵥ colVecC Y j) := by rfl

@[simp]
theorem looQuad_zero {p n : ℕ} (j : Fin n) (z : ℂ) :
    looQuad (0 : Matrix (Fin p) (Fin n) ℝ) j z = 0 := by
  simp [looQuad_def, colVecC_def, dotProduct, Matrix.mulVec]

/-- Leave-one-out Sherman–Morrison scalar `β_j = (1 + y_jᴴ * D_(j) * y_j)⁻¹`. -/
def looBeta {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) : ℂ :=
  (1 + looQuad Y j z)⁻¹

theorem looBeta_def {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (z : ℂ) :
    looBeta Y j z = (1 + looQuad Y j z)⁻¹ := by rfl

@[simp]
theorem looBeta_zero {p n : ℕ} (j : Fin n) (z : ℂ) :
    looBeta (0 : Matrix (Fin p) (Fin n) ℝ) j z = 1 := by simp [looBeta_def]

/-- Number of eigenvalues of a real Hermitian matrix strictly exceeding `a`. -/
def eigCountGt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ a < hA.eigenvalues i).card

theorem eigCountGt_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (a : ℝ) :
    eigCountGt hA a = (Finset.univ.filter fun i : Fin p ↦ a < hA.eigenvalues i).card := by rfl

/-- Silverstein deterministic approximate inverse `R₀ = (-z • (1 + m • Bℂ))⁻¹`. -/
def silversteinApproxInv {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (z m : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))⁻¹

theorem silversteinApproxInv_def {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (z m : ℂ) :
    silversteinApproxInv B z m =
      (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))⁻¹ := by rfl

end CoreDefs

/-! ### Private real-to-complex matrix helpers -/

section PrivateHelpers

private lemma conjTranspose_map_ofReal {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) :
    (Y.map Complex.ofReal)ᴴ = (Y.map Complex.ofReal)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
  ext i j
  rfl

private lemma posSemidef_mul_conjTranspose_self_C {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℂ) :
    (Y * Yᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self Yᴴ

private lemma posSemidef_mul_transpose_self_R {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) :
    (Y * Yᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.posSemidef_conjTranspose_mul_self Yᵀ

private lemma mul_conjTranspose_map_ofReal_transpose {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) :
    (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)ᵀ =
      Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ := by
  rw [conjTranspose_map_ofReal, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma conjTranspose_mul_map_ofReal_transpose {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) :
    ((Y.map Complex.ofReal)ᴴ * Y.map Complex.ofReal)ᵀ =
      (Y.map Complex.ofReal)ᴴ * Y.map Complex.ofReal := by
  rw [conjTranspose_map_ofReal, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma real_map_ofReal_eq_unitary_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    ∃ U : unitaryGroup (Fin p) ℂ,
      A.map Complex.ofReal =
        (U : Matrix (Fin p) (Fin p) ℂ) *
          Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          (U : Matrix (Fin p) (Fin p) ℂ)ᴴ := by
  let U₀ : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  let Uℂ : Matrix (Fin p) (Fin p) ℂ := U₀.map Complex.ofReal
  have hU_mem : Uℂ ∈ unitaryGroup (Fin p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : U₀ᵀ * U₀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
    rw [Matrix.star_eq_conjTranspose]
    dsimp only [Uℂ]
    rw [conjTranspose_map_ofReal, ← map_ofReal_transpose, ← map_ofReal_mul, h1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  refine ⟨⟨Uℂ, hU_mem⟩, ?_⟩
  have hspec : A = U₀ * Matrix.diagonal hA.eigenvalues * U₀ᵀ := by
    simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hdiag : (Matrix.diagonal hA.eigenvalues).map Complex.ofReal =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc A.map Complex.ofReal
      = (U₀ * Matrix.diagonal hA.eigenvalues * U₀ᵀ).map Complex.ofReal :=
        congrArg (Matrix.map · Complex.ofReal) hspec
    _ = Uℂ * (Matrix.diagonal hA.eigenvalues).map Complex.ofReal *
          U₀ᵀ.map Complex.ofReal := by
        rw [map_ofReal_mul, map_ofReal_mul]
    _ = Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uℂᴴ := by
        rw [hdiag, conjTranspose_map_ofReal, map_ofReal_transpose]

private lemma unitary_conj_diag_inv {p : ℕ} (U : unitaryGroup (Fin p) ℂ) {d : Fin p → ℂ}
    (hd : ∀ i, d i ≠ 0) :
    let Uℂ : Matrix (Fin p) (Fin p) ℂ := U.val
    IsUnit (Uℂ * Matrix.diagonal d * Uℂᴴ) ∧
      (Uℂ * Matrix.diagonal d * Uℂᴴ)⁻¹ = Uℂ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uℂᴴ := by
  intro Uℂ
  have hU1 : Uℂ * Uℂᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hU2 : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hmul (f g : Fin p → ℂ) (hfg : ∀ i, f i * g i = 1) :
      (Uℂ * Matrix.diagonal f * Uℂᴴ) * (Uℂ * Matrix.diagonal g * Uℂᴴ) = 1 := by
    calc (Uℂ * Matrix.diagonal f * Uℂᴴ) * (Uℂ * Matrix.diagonal g * Uℂᴴ)
        = Uℂ * Matrix.diagonal f * (Uℂᴴ * Uℂ) * Matrix.diagonal g * Uℂᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Uℂ * (Matrix.diagonal f * Matrix.diagonal g) * Uℂᴴ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uℂ * 1 * Uℂᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij; simp [hfg i]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hr := hmul d (fun i ↦ (d i)⁻¹) fun i ↦ mul_inv_cancel₀ (hd i)
  have hl := hmul (fun i ↦ (d i)⁻¹) d fun i ↦ inv_mul_cancel₀ (hd i)
  exact ⟨⟨⟨_, _, hr, hl⟩, rfl⟩, Matrix.inv_eq_right_inv hr⟩

private lemma real_inv_sub_smul_one_diag {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ∃ U : unitaryGroup (Fin p) ℂ,
      (A.map Complex.ofReal - z • 1)⁻¹ =
        (U : Matrix (Fin p) (Fin p) ℂ) *
          Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) *
          (U : Matrix (Fin p) (Fin p) ℂ)ᴴ := by
  obtain ⟨U, hU⟩ := real_map_ofReal_eq_unitary_diagonal hA
  have hU1 : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hne (i : Fin p) : (hA.eigenvalues i : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hsub : A.map Complex.ofReal - z • 1 =
      U.val * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * U.valᴴ := by
    rw [hU]
    calc U.val * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * U.valᴴ - z • 1
        = U.val * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) - z • 1) * U.valᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hU1]
      _ = U.val * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * U.valᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨U, by rw [hsub]; exact (unitary_conj_diag_inv U hne).2⟩

private lemma l2_opNorm_map_ofReal_herm {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) : ‖B.map Complex.ofReal‖ = ‖B‖ := by
  obtain ⟨U, hU⟩ := real_map_ofReal_eq_unitary_diagonal hB
  rw [hU, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
  simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  have hreal : ‖B‖ = ‖fun i : Fin p ↦ hB.eigenvalues i‖ := by
    conv_lhs => rw [hB.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal, RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [hreal, Pi.norm_def, Pi.norm_def]
  congr 1
  exact Finset.sup_congr rfl fun i _ ↦ by simp

end PrivateHelpers

/-! ### Section 1: Rank-one Sherman–Morrison and push-through identities -/

section RankOneAndPushThrough

/-- The Gram resolvent of a real matrix is complex-symmetric (`Dᵀ = D`). -/
theorem gramRes_transpose {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    (gramRes Y z)ᵀ = gramRes Y z := by
  rw [gramRes_def, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
    mul_conjTranspose_map_ofReal_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- The companion resolvent of a real matrix is complex-symmetric. -/
theorem compRes_transpose {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    (compRes Y z)ᵀ = compRes Y z := by
  rw [compRes_def, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
    conjTranspose_mul_map_ofReal_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- Operator norm bound `‖gramRes Y z‖ ≤ |z.im|⁻¹` off the real axis. -/
theorem l2_opNorm_gramRes_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : ‖gramRes Y z‖ ≤ |z.im|⁻¹ := by
  rw [gramRes_def]
  simpa only [RCLike.im_to_complex] using
    (Matrix.isHermitian_mul_conjTranspose_self (Y.map Complex.ofReal)).l2_opNorm_inv_sub_smul_one_le
      hz

/-- Operator norm bound `‖compRes Y z‖ ≤ |z.im|⁻¹` off the real axis. -/
theorem l2_opNorm_compRes_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) : ‖compRes Y z‖ ≤ |z.im|⁻¹ := by
  rw [compRes_def]
  simpa only [RCLike.im_to_complex] using
    (Matrix.isHermitian_conjTranspose_mul_self (Y.map Complex.ofReal)).l2_opNorm_inv_sub_smul_one_le
      hz

/-- Left inverse identity for `gramRes`. -/
theorem gramRes_mul_sub_smul_one {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    gramRes Y z *
      (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) =
        1 := by
  rw [gramRes_def]
  have hu :=
    (Matrix.isHermitian_mul_conjTranspose_self
      (Y.map Complex.ofReal)).isUnit_sub_smul_one_of_im_ne_zero hz
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Right inverse identity for `gramRes`. -/
theorem sub_smul_one_mul_gramRes {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) *
      gramRes Y z = 1 := by
  rw [gramRes_def]
  have hu :=
    (Matrix.isHermitian_mul_conjTranspose_self
      (Y.map Complex.ofReal)).isUnit_sub_smul_one_of_im_ne_zero hz
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Rank-one column decomposition of `Yℂ * Yℂᴴ`. -/
theorem mul_conjTranspose_eq_zeroCol_add {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ =
      (zeroCol Y j).map Complex.ofReal * ((zeroCol Y j).map Complex.ofReal)ᴴ +
        vecMulVec (colVecC Y j) (star (colVecC Y j)) := by
  ext i k
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
    vecMulVec_apply, colVecC_apply, star_colVecC, Complex.star_def, Complex.conj_ofReal]
  have hsum :
      ∑ l : Fin n, ((zeroCol Y j i l : ℂ) * (zeroCol Y j k l : ℂ)) =
        ∑ l ∈ Finset.univ.erase j, ((Y i l : ℂ) * (Y k l : ℂ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [zeroCol_apply_same, Complex.ofReal_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp [zeroCol_apply_ne Y _ (Finset.ne_of_mem_erase hl)]
  rw [hsum, add_comm]
  exact (Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ (Y i l : ℂ) * (Y k l : ℂ))
    (Finset.mem_univ j)).symm

/-- The Sherman–Morrison denominator `1 + looQuad Y j z` is nonzero for nonreal `z`. -/
theorem one_add_looQuad_ne_zero {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) : 1 + looQuad Y j z ≠ 0 := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self ((zeroCol Y j).map Complex.ofReal)
  have h := hA.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (1 : ℝ) (colVecC Y j) hz
  rw [looQuad_def, gramRes_def]
  simpa using h

/-- Sherman–Morrison leave-one-column-out update for `gramRes`. -/
theorem gramRes_eq_loo_sub {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) :
    gramRes Y z = gramRes (zeroCol Y j) z -
      looBeta Y j z •
        vecMulVec (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
          (star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z) := by
  have hA := Matrix.isHermitian_mul_conjTranspose_self ((zeroCol Y j).map Complex.ofReal)
  have h := hA.inv_add_smul_vecMulVec_sub_smul_one (1 : ℝ) (colVecC Y j) hz
  rw [gramRes_def, mul_conjTranspose_eq_zeroCol_add Y j, looBeta_def, looQuad_def, gramRes_def]
  simpa [one_div] using h

/-- Exact Sherman–Morrison identity `D *ᵥ y_j = β_j • (D_(j) *ᵥ y_j)`. -/
theorem gramRes_mulVec_colVecC {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) :
    gramRes Y z *ᵥ colVecC Y j = looBeta Y j z • (gramRes (zeroCol Y j) z *ᵥ colVecC Y j) := by
  rw [gramRes_eq_loo_sub Y j hz, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hv :
      vecMulVec (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
          (star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z) *ᵥ colVecC Y j =
        looQuad Y j z • (gramRes (zeroCol Y j) z *ᵥ colVecC Y j) := by
    ext i
    simp only [Matrix.mulVec, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Matrix.vecMul, looQuad_def]
    calc ∑ k : Fin p,
            ((∑ l : Fin p, gramRes (zeroCol Y j) z i l * colVecC Y j l) *
              (∑ m : Fin p, star (colVecC Y j) m * gramRes (zeroCol Y j) z m k)) *
              colVecC Y j k
        = (∑ l : Fin p, gramRes (zeroCol Y j) z i l * colVecC Y j l) *
            ∑ k : Fin p, (∑ m : Fin p, star (colVecC Y j) m * gramRes (zeroCol Y j) z m k) *
              colVecC Y j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ m : Fin p, star (colVecC Y j) m *
              ∑ k : Fin p, gramRes (zeroCol Y j) z m k * colVecC Y j k) *
            ∑ l : Fin p, gramRes (zeroCol Y j) z i l * colVecC Y j l := by
          rw [mul_comm]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
  rw [hv, smul_smul]
  have h1 : (1 : ℂ) - looBeta Y j z * looQuad Y j z = looBeta Y j z := by
    have hne := one_add_looQuad_ne_zero Y j hz
    rw [looBeta_def]
    field_simp [hne]
    ring
  set v := gramRes (zeroCol Y j) z *ᵥ colVecC Y j
  calc v - (looBeta Y j z * looQuad Y j z) • v
      = (1 : ℂ) • v - (looBeta Y j z * looQuad Y j z) • v := by rw [one_smul]
    _ = ((1 : ℂ) - looBeta Y j z * looQuad Y j z) • v := (sub_smul _ _ _).symm
    _ = looBeta Y j z • v := by rw [h1]

/-- Trace of a rank-one update times an arbitrary complex matrix `W`. -/
theorem trace_gramRes_sub_loo_mul {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) (W : Matrix (Fin p) (Fin p) ℂ) :
    ((gramRes Y z - gramRes (zeroCol Y j) z) * W).trace =
      -looBeta Y j z *
        (star (colVecC Y j) ⬝ᵥ
          ((gramRes (zeroCol Y j) z * W * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j)) := by
  have hdiff : gramRes Y z - gramRes (zeroCol Y j) z =
      (-looBeta Y j z) •
        vecMulVec (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
          (star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z) := by
    rw [gramRes_eq_loo_sub Y j hz, sub_sub_cancel_left, neg_smul]
  have hmul :
      vecMulVec (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
          (star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z) * W =
        vecMulVec (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
          ((star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z) ᵥ* W) := by
    ext i k
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.vecMul, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdiff, Matrix.smul_mul, hmul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec,
    dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Push-through identity expressing the companion resolvent in terms of the Gram resolvent. -/
theorem compRes_eq_neg_inv_add {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    compRes Y z =
      (-z⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        z⁻¹ • ((Y.map Complex.ofReal)ᴴ * gramRes Y z * Y.map Complex.ofReal) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  set Yℂ := Y.map Complex.ofReal
  set A := Yℂᴴ * Yℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  set M := (-z⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) + z⁻¹ • (Yℂᴴ * gramRes Y z * Yℂ)
  have hprod : M * A = 1 := by
    have hD : gramRes Y z * (Yℂ * Yℂᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) = 1 :=
      gramRes_mul_sub_smul_one Y hz
    have hcomm : Yℂ * A = (Yℂ * Yℂᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) * Yℂ := by
      simp [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h2 : (Yℂᴴ * gramRes Y z * Yℂ) * A = Yℂᴴ * Yℂ := by
      calc (Yℂᴴ * gramRes Y z * Yℂ) * A
          = Yℂᴴ * (gramRes Y z * (Yℂ * A)) := by simp only [Matrix.mul_assoc]
        _ = Yℂᴴ * (gramRes Y z *
              ((Yℂ * Yℂᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)) * Yℂ)) := by rw [hcomm]
        _ = Yℂᴴ * ((gramRes Y z *
              (Yℂ * Yℂᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))) * Yℂ) := by
            simp only [Matrix.mul_assoc]
        _ = Yℂᴴ * Yℂ := by rw [hD, Matrix.one_mul]
    have hinv : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
    calc M * A
        = (-z⁻¹) • A + z⁻¹ • ((Yℂᴴ * gramRes Y z * Yℂ) * A) := by
            simp [M, Matrix.add_mul]
      _ = (-z⁻¹) • (Yℂᴴ * Yℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) + z⁻¹ • (Yℂᴴ * Yℂ) := by
            rw [h2]
      _ = -(z⁻¹ • (Yℂᴴ * Yℂ)) + (z⁻¹ * z) • (1 : Matrix (Fin n) (Fin n) ℂ) +
            z⁻¹ • (Yℂᴴ * Yℂ) := by
            rw [smul_sub, neg_smul, neg_smul, smul_smul, sub_neg_eq_add]
      _ = 1 := by
            rw [hinv, one_smul]
            abel
  have hcomp_mul : A * compRes Y z = 1 := by
    rw [compRes_def]
    have hu := (Matrix.isHermitian_conjTranspose_mul_self Yℂ).isUnit_sub_smul_one_of_im_ne_zero hz
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc compRes Y z = 1 * compRes Y z := (Matrix.one_mul _).symm
    _ = (M * A) * compRes Y z := by rw [hprod]
    _ = M * (A * compRes Y z) := Matrix.mul_assoc _ _ _
    _ = M := by rw [hcomp_mul, Matrix.mul_one]

/-- Exact diagonal identity `compRes Y z j j = -looBeta Y j z / z`. -/
theorem compRes_apply_self {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) : compRes Y z j j = -looBeta Y j z / z := by
  rw [compRes_eq_neg_inv_add Y hz]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hmid :
      ((Y.map Complex.ofReal)ᴴ * gramRes Y z * Y.map Complex.ofReal) j j =
        star (colVecC Y j) ⬝ᵥ (gramRes Y z *ᵥ colVecC Y j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      dotProduct, Matrix.mulVec, colVecC_apply, star_colVecC, Complex.star_def,
      Complex.conj_ofReal]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hmid, gramRes_mulVec_colVecC Y j hz, dotProduct_smul, smul_eq_mul, ← looQuad_def]
  have hne := one_add_looQuad_ne_zero Y j hz
  rw [looBeta_def]
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  field_simp [hne, hz0]
  ring

/-- Trace of the companion resolvent as `-z⁻¹ * ∑ j, looBeta Y j z`. -/
theorem trace_compRes_eq_neg_inv_sum_looBeta {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (compRes Y z).trace = -z⁻¹ * ∑ j : Fin n, looBeta Y j z := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, compRes_apply_self Y _ hz, div_eq_mul_inv, neg_mul,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  ring

end RankOneAndPushThrough

/-! ### Section 2: Upper-half-plane positivity, Ward identity, and Bai–Silverstein Lemma 2.6 -/

section WardAndPositivity

/-- Quadratic Ward identity: for any Hermitian `A` and vector `v`,
`Im (vᴴ (A - z • 1)⁻¹ v) = Im z * ∑ i, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2`. -/
theorem im_dotProduct_inv_sub_smul_one {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) (v : Fin p → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    (star v ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ v)).im =
      z.im * ∑ i : Fin p, ‖((A - z • 1)⁻¹ *ᵥ v) i‖ ^ 2 := by
  set R := (A - z • 1)⁻¹
  have hzc : RCLike.im (star z) ≠ 0 := by simpa using hz
  have hres : R - Rᴴ = (z - star z) • (Rᴴ * R) := by
    have h1 := hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (z := z) (w := star z) hz hzc
    have h2 : Rᴴ * R = R * Rᴴ := by
      rw [hA.conjTranspose_inv_sub_smul_one]
      have hcomm : (A - star z • 1) * (A - z • 1) = (A - z • 1) * (A - star z • 1) := by
        ext i j; simp [Matrix.mul_sub, Matrix.sub_mul]; ring
      calc (A - star z • 1)⁻¹ * (A - z • 1)⁻¹
          = ((A - z • 1) * (A - star z • 1))⁻¹ := (Matrix.mul_inv_rev _ _).symm
        _ = ((A - star z • 1) * (A - z • 1))⁻¹ := by rw [hcomm]
        _ = (A - z • 1)⁻¹ * (A - star z • 1)⁻¹ := Matrix.mul_inv_rev _ _
    rw [h2, hA.conjTranspose_inv_sub_smul_one]
    exact h1
  have hq : star v ⬝ᵥ ((R - Rᴴ) *ᵥ v) =
      star v ⬝ᵥ (R *ᵥ v) - star (star v ⬝ᵥ (R *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : star v ⬝ᵥ (((z - star z) • (Rᴴ * R)) *ᵥ v) =
      (z - star z) * ∑ i : Fin p, ((‖(R *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : star v ᵥ* Rᴴ = star (R *ᵥ v) := by
      ext i
      simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
        Matrix.mulVec, Complex.star_def, map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hvec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heq : star v ⬝ᵥ (R *ᵥ v) - star (star v ⬝ᵥ (R *ᵥ v)) =
      (z - star z) * ∑ i : Fin p, ((‖(R *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hq, hres, hrhs]
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, ← Complex.ofReal_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero] at him
  linarith

/-- Imaginary part of `looQuad` via the Ward identity. -/
theorem im_looQuad_eq {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : z.im ≠ 0) :
    (looQuad Y j z).im =
      z.im * ∑ i : Fin p, ‖(gramRes (zeroCol Y j) z *ᵥ colVecC Y j) i‖ ^ 2 := by
  rw [looQuad_def, gramRes_def]
  exact im_dotProduct_inv_sub_smul_one
    (Matrix.isHermitian_mul_conjTranspose_self ((zeroCol Y j).map Complex.ofReal))
    (colVecC Y j) hz

/-- For `z ∈ ℂ⁺`, `0 ≤ (looQuad Y j z).im`. -/
theorem im_looQuad_nonneg {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : 0 < z.im) : 0 ≤ (looQuad Y j z).im := by
  rw [im_looQuad_eq Y j hz.ne']
  exact mul_nonneg hz.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Bai–Silverstein Lemma 2.6**: removing one column changes `tr(D * W)` by at most
`‖W‖ / Im z`, uniformly in the matrix dimensions and the removed column. -/
theorem norm_trace_gramRes_sub_loo_mul_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n)
    {z : ℂ} (hz : 0 < z.im) (W : Matrix (Fin p) (Fin p) ℂ) :
    ‖((gramRes Y z - gramRes (zeroCol Y j) z) * W).trace‖ ≤ ‖W‖ / z.im := by
  rw [trace_gramRes_sub_loo_mul Y j hz.ne' W, norm_mul, norm_neg]
  set u : Fin p → ℂ := gramRes (zeroCol Y j) z *ᵥ colVecC Y j
  have hquad_eq :
      star (colVecC Y j) ⬝ᵥ
        ((gramRes (zeroCol Y j) z * W * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j) =
          u ⬝ᵥ (W *ᵥ u) := by
    have hleft : star (colVecC Y j) ᵥ* gramRes (zeroCol Y j) z = u := by
      ext i
      simp only [u, Matrix.vecMul, Matrix.mulVec, dotProduct, star_colVecC]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym := congrFun (congrFun (gramRes_transpose (zeroCol Y j) z) i) k
      simp only [Matrix.transpose_apply] at hsym
      rw [hsym, mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hleft]
  rw [hquad_eq]
  have hnorm_u_sq : ∑ i : Fin p, ‖u i‖ ^ 2 = (looQuad Y j z).im / z.im := by
    rw [im_looQuad_eq Y j hz.ne', mul_div_cancel_left₀ _ hz.ne']
  have hcs : ‖u ⬝ᵥ (W *ᵥ u)‖ ≤ ‖W‖ * ∑ i : Fin p, ‖u i‖ ^ 2 := by
    let eu : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
    let ew : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (W *ᵥ u)
    have hdot : ‖u ⬝ᵥ (W *ᵥ u)‖ ≤ ‖eu‖ * ‖ew‖ := by
      have htri : ‖u ⬝ᵥ (W *ᵥ u)‖ ≤ ∑ i : Fin p, ‖u i‖ * ‖(W *ᵥ u) i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
      refine htri.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i : Fin p ↦ ‖u i‖) (fun i : Fin p ↦ ‖(W *ᵥ u) i‖)).trans_eq ?_)
      rw [EuclideanSpace.norm_eq eu, EuclideanSpace.norm_eq ew]
    calc ‖u ⬝ᵥ (W *ᵥ u)‖ ≤ ‖eu‖ * ‖ew‖ := hdot
      _ ≤ ‖eu‖ * (‖W‖ * ‖eu‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec W eu) (norm_nonneg _)
      _ = ‖W‖ * ‖eu‖ ^ 2 := by ring
      _ = ‖W‖ * ∑ i : Fin p, ‖u i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq eu]
  have hbeta_im : ‖looBeta Y j z‖ * (looQuad Y j z).im ≤ 1 := by
    rw [looBeta_def, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (one_add_looQuad_ne_zero Y j hz.ne')), mul_one]
    have him_eq : (looQuad Y j z).im = (1 + looQuad Y j z).im := by simp
    rw [him_eq]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  calc ‖looBeta Y j z‖ * ‖u ⬝ᵥ (W *ᵥ u)‖
      ≤ ‖looBeta Y j z‖ * (‖W‖ * ((looQuad Y j z).im / z.im)) := by
        rw [← hnorm_u_sq]
        exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    _ = ‖W‖ * (‖looBeta Y j z‖ * (looQuad Y j z).im) / z.im := by ring
    _ ≤ ‖W‖ * 1 / z.im :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbeta_im (norm_nonneg _)) hz.le
    _ = ‖W‖ / z.im := by rw [mul_one]

/-- Positive-semidefinite upper-half-plane positivity: for PSD `A` and `z ∈ ℂ⁺`,
`0 ≤ Im (z * vᴴ (A - z • 1)⁻¹ v)`. -/
theorem bbp_im_mul_dot_inv_sub_smul_nonneg {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.PosSemidef) (v : Fin p → ℂ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * (star v ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ v))).im := by
  have hH := hA.isHermitian
  rw [hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hH.notMem_spectrum_of_im_ne_zero hz.ne'),
    Unitary.conjStarAlgAut_apply]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  set U : Matrix (Fin p) (Fin p) ℂ := ↑hH.eigenvectorUnitary
  set w : Fin p → ℂ := Uᴴ *ᵥ v
  have hstar_vU : star v ᵥ* U = star w := by
    ext k
    simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.star_apply, Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hquad :
      star v ⬝ᵥ ((U * Matrix.diagonal (fun k ↦ ((hH.eigenvalues k : ℂ) - z)⁻¹) * star U) *ᵥ v) =
        ∑ k : Fin p, ((‖w k‖ ^ 2 : ℝ) : ℂ) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar_vU,
      ← Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc starRingEnd ℂ (w k) * (((hH.eigenvalues k : ℂ) - z)⁻¹ * w k)
        = (w k * starRingEnd ℂ (w k)) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by ring
      _ = ((‖w k‖ ^ 2 : ℝ) : ℂ) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hquad, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hterm :
      (z * (((‖w k‖ ^ 2 : ℝ) : ℂ) * ((hH.eigenvalues k : ℂ) - z)⁻¹)).im =
        ‖w k‖ ^ 2 * (z * ((hH.eigenvalues k : ℂ) - z)⁻¹).im := by
    rw [← mul_assoc, mul_comm z, mul_assoc, Complex.im_ofReal_mul]
  rw [hterm]
  refine mul_nonneg (sq_nonneg _) ?_
  have him_div :
      (z * ((hH.eigenvalues k : ℂ) - z)⁻¹).im =
        hH.eigenvalues k * z.im / Complex.normSq ((hH.eigenvalues k : ℂ) - z) := by
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
      neg_neg]
    ring
  rw [him_div]
  exact div_nonneg (mul_nonneg (hA.eigenvalues_nonneg k) hz.le) (Complex.normSq_nonneg _)

/-- For `z ∈ ℂ⁺`, `Im z ≤ Im (z * (1 + looQuad Y j z))`. -/
theorem im_mul_one_add_looQuad_ge {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : 0 < z.im) : z.im ≤ (z * (1 + looQuad Y j z)).im := by
  have hpsd := posSemidef_mul_conjTranspose_self_C ((zeroCol Y j).map Complex.ofReal)
  have h0 := bbp_im_mul_dot_inv_sub_smul_nonneg hpsd (colVecC Y j) hz
  rw [mul_add, mul_one, Complex.add_im, looQuad_def, gramRes_def]
  linarith [h0]

/-- Uniform upper bound `‖looBeta Y j z‖ ≤ ‖z‖ / Im z` for `z ∈ ℂ⁺`. -/
theorem norm_looBeta_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) {z : ℂ}
    (hz : 0 < z.im) : ‖looBeta Y j z‖ ≤ ‖z‖ / z.im := by
  have hge := im_mul_one_add_looQuad_ge Y j hz
  have hnorm : z.im ≤ ‖z‖ * ‖1 + looQuad Y j z‖ := by
    calc z.im ≤ (z * (1 + looQuad Y j z)).im := hge
      _ ≤ |(z * (1 + looQuad Y j z)).im| := le_abs_self _
      _ ≤ ‖z * (1 + looQuad Y j z)‖ := Complex.abs_im_le_norm _
      _ = ‖z‖ * ‖1 + looQuad Y j z‖ := norm_mul _ _
  have h1q_pos : 0 < ‖1 + looQuad Y j z‖ :=
    norm_pos_iff.mpr (one_add_looQuad_ne_zero Y j hz.ne')
  rw [looBeta_def, norm_inv, inv_eq_one_div, div_le_div_iff₀ h1q_pos hz, one_mul]
  simpa [mul_comm] using hnorm

/-- For real PSD `B` and `z ∈ ℂ⁺`, `0 ≤ Im (z * tr(gramRes Y z * Bℂ))`. -/
theorem im_mul_trace_gramRes_mul_posSemidef_nonneg {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * (gramRes Y z * B.map Complex.ofReal).trace).im := by
  set T := CFC.sqrt B
  have hT_psd : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hTT : T * T = B := CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)
  set Tℂ := T.map Complex.ofReal
  have hTℂ_sq : Tℂ * Tℂ = B.map Complex.ofReal := by rw [← map_ofReal_mul, hTT]
  have hTℂ_herm : Tℂᴴ = Tℂ := (Matrix.bbpHerm_map_ofReal hT_psd.isHermitian).eq
  have htr :
      (gramRes Y z * B.map Complex.ofReal).trace =
        ∑ k : Fin p, star (fun i ↦ Tℂ i k) ⬝ᵥ (gramRes Y z *ᵥ fun i ↦ Tℂ i k) := by
    have h1 : (gramRes Y z * B.map Complex.ofReal).trace = (Tℂᴴ * (gramRes Y z * Tℂ)).trace := by
      rw [← hTℂ_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hTℂ_herm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [htr, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [gramRes_def]
  exact bbp_im_mul_dot_inv_sub_smul_nonneg
    (posSemidef_mul_conjTranspose_self_C (Y.map Complex.ofReal)) _ hz

/-- For `z ∈ ℂ⁺`, `0 ≤ Im (z * tr(compRes Y z))`. -/
theorem im_mul_trace_compRes_nonneg {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : 0 < z.im) : 0 ≤ (z * (compRes Y z).trace).im := by
  have htr :
      (compRes Y z).trace =
        ∑ k : Fin n, star (Pi.single k (1 : ℂ)) ⬝ᵥ (compRes Y z *ᵥ Pi.single k 1) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.diag_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [htr, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [compRes_def]
  exact bbp_im_mul_dot_inv_sub_smul_nonneg
    (Matrix.posSemidef_conjTranspose_mul_self (Y.map Complex.ofReal)) _ hz

end WardAndPositivity

/-! ### Section 3: Frobenius–Ward bounds, eigenvalue counting, and Cauchy interlacing -/

section FrobeniusAndCounting

/-- `frobeniusSqC M = Re (tr (M * Mᴴ))`. -/
theorem frobeniusSqC_eq_trace_mul_conjTranspose {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC M = ((M * Mᴴ).trace).re := by
  rw [Matrix.frobeniusSqC_def, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `frobeniusSqC` is invariant under conjugate transpose. -/
theorem frobeniusSqC_conjTranspose {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC Mᴴ = Matrix.frobeniusSqC M := by
  rw [Matrix.frobeniusSqC_def, Matrix.frobeniusSqC_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

/-- Left operator-norm submultiplicativity of `frobeniusSqC`. -/
theorem frobeniusSqC_mul_le_left {p : ℕ} (W M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC (W * M) ≤ ‖W‖ ^ 2 * Matrix.frobeniusSqC M := by
  rw [Matrix.frobeniusSqC_def, Matrix.frobeniusSqC_def, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let ej : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (fun i ↦ M i j)
  have hej : ‖ej‖ ^ 2 = ∑ i : Fin p, ‖M i j‖ ^ 2 := EuclideanSpace.norm_sq_eq ej
  have hcol : ‖WithLp.toLp 2 (fun i ↦ (W * M) i j)‖ ^ 2 = ∑ i : Fin p, ‖(W * M) i j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hmv : (fun i ↦ (W * M) i j) = W *ᵥ (fun i ↦ M i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hle : ‖WithLp.toLp 2 (fun i ↦ (W * M) i j)‖ ≤ ‖W‖ * ‖ej‖ := by
    rw [hmv]; exact Matrix.l2_opNorm_mulVec W ej
  rw [← hcol, ← hej, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Right operator-norm submultiplicativity of `frobeniusSqC`. -/
theorem frobeniusSqC_mul_le_right {p : ℕ} (M W : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC (M * W) ≤ ‖W‖ ^ 2 * Matrix.frobeniusSqC M := by
  have h1 := frobeniusSqC_mul_le_left Wᴴ Mᴴ
  rw [← Matrix.conjTranspose_mul, frobeniusSqC_conjTranspose, frobeniusSqC_conjTranspose] at h1
  simpa [Matrix.l2_opNorm_conjTranspose] using h1

/-- Unitary conjugation preserves `frobeniusSqC`. -/
theorem frobeniusSqC_unitary_conj {p : ℕ} (U : unitaryGroup (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.frobeniusSqC ((U : Matrix (Fin p) (Fin p) ℂ) * M *
      (U : Matrix (Fin p) (Fin p) ℂ)ᴴ) = Matrix.frobeniusSqC M := by
  have hU1 : (U : Matrix (Fin p) (Fin p) ℂ)ᴴ * (U : Matrix (Fin p) (Fin p) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  rw [frobeniusSqC_eq_trace_mul_conjTranspose, frobeniusSqC_eq_trace_mul_conjTranspose]
  congr 1
  calc ((U : Matrix (Fin p) (Fin p) ℂ) * M * (U : Matrix (Fin p) (Fin p) ℂ)ᴴ *
          ((U : Matrix (Fin p) (Fin p) ℂ) * M * (U : Matrix (Fin p) (Fin p) ℂ)ᴴ)ᴴ).trace
      = ((U : Matrix (Fin p) (Fin p) ℂ) * M *
          ((U : Matrix (Fin p) (Fin p) ℂ)ᴴ * (U : Matrix (Fin p) (Fin p) ℂ)) * Mᴴ *
          (U : Matrix (Fin p) (Fin p) ℂ)ᴴ).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((U : Matrix (Fin p) (Fin p) ℂ) * M * Mᴴ * (U : Matrix (Fin p) (Fin p) ℂ)ᴴ).trace := by
          rw [hU1, Matrix.mul_one]
    _ = ((U : Matrix (Fin p) (Fin p) ℂ)ᴴ * (U : Matrix (Fin p) (Fin p) ℂ) * (M * Mᴴ)).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (M * Mᴴ).trace := by rw [hU1, Matrix.one_mul]

/-- Ward Frobenius identity: `frobeniusSqC ((A - z • 1)⁻¹) = Im (tr (A - z • 1)⁻¹) / Im z`. -/
theorem frobeniusSqC_inv_sub_smul_one_eq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    Matrix.frobeniusSqC ((A - z • 1)⁻¹) = ((A - z • 1)⁻¹.trace).im / z.im := by
  rw [Matrix.frobeniusSqC_def, Matrix.trace, Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [RCLike.im_to_complex, Matrix.diag_apply] using
    hA.sum_norm_inv_sub_smul_one_apply_sq hz i

/-- Ward Frobenius identity specialized to `gramRes`. -/
theorem frobeniusSqC_gramRes_eq {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    Matrix.frobeniusSqC (gramRes Y z) = ((gramRes Y z).trace).im / z.im := by
  rw [gramRes_def]
  exact frobeniusSqC_inv_sub_smul_one_eq
    (Matrix.isHermitian_mul_conjTranspose_self (Y.map Complex.ofReal)) hz

/-- Sharp Ward bound for `Im tr((A - z • 1)⁻¹ * Bℂ)` with real PSD `B`. -/
theorem im_trace_inv_sub_smul_one_mul_posSemidef_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z : ℂ}
    (hz : 0 < z.im) :
    (((A - z • 1)⁻¹ * B.map Complex.ofReal).trace).im ≤
      ‖B‖ * z.im * Matrix.frobeniusSqC ((A - z • 1)⁻¹) := by
  set T := CFC.sqrt B
  have hT_psd : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hTT : T * T = B := CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)
  set Tℂ := T.map Complex.ofReal
  have hTℂ_sq : Tℂ * Tℂ = B.map Complex.ofReal := by rw [← map_ofReal_mul, hTT]
  have hTℂ_herm : Tℂᴴ = Tℂ := (Matrix.bbpHerm_map_ofReal hT_psd.isHermitian).eq
  have him_eq :
      (((A - z • 1)⁻¹ * B.map Complex.ofReal).trace).im =
        z.im * Matrix.frobeniusSqC ((A - z • 1)⁻¹ * Tℂ) := by
    have htr :
        ((A - z • 1)⁻¹ * B.map Complex.ofReal).trace =
          ∑ k : Fin p, star (fun i ↦ Tℂ i k) ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ fun i ↦ Tℂ i k) := by
      have h1 : ((A - z • 1)⁻¹ * B.map Complex.ofReal).trace =
          (Tℂᴴ * ((A - z • 1)⁻¹ * Tℂ)).trace := by
        rw [← hTℂ_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hTℂ_herm]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [htr, Complex.im_sum]
    simp_rw [im_dotProduct_inv_sub_smul_one hA _ hz.ne']
    rw [← Finset.mul_sum, Matrix.frobeniusSqC_def, Finset.sum_comm]
    congr 1
  have hnorm_Tℂ_sq : ‖Tℂ‖ ^ 2 = ‖B‖ := by
    have h1 : ‖Tℂ‖ ^ 2 = ‖Tℂᴴ * Tℂ‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose]
    rw [h1, hTℂ_herm, hTℂ_sq]
    exact l2_opNorm_map_ofReal_herm hB.isHermitian
  rw [him_eq]
  calc z.im * Matrix.frobeniusSqC ((A - z • 1)⁻¹ * Tℂ)
      ≤ z.im * (‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC ((A - z • 1)⁻¹)) :=
        mul_le_mul_of_nonneg_left (frobeniusSqC_mul_le_right _ _) hz.le
    _ = ‖B‖ * z.im * Matrix.frobeniusSqC ((A - z • 1)⁻¹) := by rw [hnorm_Tℂ_sq]; ring

/-- Unified eigenvalue-splitting bound for `∑ i, ‖(λ_i - z)⁻¹‖ ^ m`. -/
private lemma sum_inv_sub_pow_le_of_eigCountGt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {a δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) (hre : a + δ ≤ z.re)
    (m : ℕ) :
    ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤
      (p : ℝ) / δ ^ m + (eigCountGt hA a : ℝ) / z.im ^ m := by
  set S := Finset.univ.filter fun i : Fin p ↦ a < hA.eigenvalues i
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ a < hA.eigenvalues i)]
  have h1 : ∑ i ∈ S, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤ (S.card : ℝ) / z.im ^ m := by
    calc ∑ i ∈ S, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m
        ≤ ∑ _ ∈ S, (1 / z.im ^ m) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_inv, inv_pow, one_div]
          refine inv_anti₀ (pow_pos hz m) (pow_le_pow_left₀ hz.le ?_ m)
          have := Complex.abs_im_le_norm ((hA.eigenvalues i : ℂ) - z)
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
          exact this
      _ = (S.card : ℝ) / z.im ^ m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have h2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬a < hA.eigenvalues i),
          ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤ (p : ℝ) / δ ^ m := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬a < hA.eigenvalues i),
            ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m
        ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin p ↦ ¬a < hA.eigenvalues i), (1 / δ ^ m) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hle : hA.eigenvalues i ≤ a := not_lt.mp (Finset.mem_filter.mp hi).2
          rw [norm_inv, inv_pow, one_div]
          refine inv_anti₀ (pow_pos hδ m) (pow_le_pow_left₀ hδ.le ?_ m)
          have := Complex.abs_re_le_norm ((hA.eigenvalues i : ℂ) - z)
          simp only [Complex.sub_re, Complex.ofReal_re] at this
          rw [abs_of_neg (by linarith)] at this; linarith
      _ ≤ (p : ℝ) / δ ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin p)
  rw [eigCountGt_def]; linarith

/-- Outside-support Frobenius bound for `(Aℂ - z • 1)⁻¹` in terms of `eigCountGt hA a`. -/
theorem frobeniusSqC_inv_sub_smul_one_le_of_eigCountGt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {a δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) (hre : a + δ ≤ z.re) :
    Matrix.frobeniusSqC ((A.map Complex.ofReal - z • 1)⁻¹) ≤
      (p : ℝ) / δ ^ 2 + (eigCountGt hA a : ℝ) / z.im ^ 2 := by
  obtain ⟨U, hR⟩ := real_inv_sub_smul_one_diag hA hz
  rw [hR, frobeniusSqC_unitary_conj U, Matrix.frobeniusSqC_def]
  have hdiag_sum :
      ∑ i : Fin p, ∑ j : Fin p,
        ‖Matrix.diagonal (fun k ↦ ((hA.eigenvalues k : ℂ) - z)⁻¹) i j‖ ^ 2 =
        ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag_sum]
  exact sum_inv_sub_pow_le_of_eigCountGt hA hδ hz hre 2

/-- Outside-support Frobenius bound for the squared resolvent `((Aℂ - z • 1)⁻¹)²`. -/
theorem frobeniusSqC_inv_sub_smul_one_sq_le_of_eigCountGt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {a δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) (hre : a + δ ≤ z.re) :
    Matrix.frobeniusSqC
        ((A.map Complex.ofReal - z • 1)⁻¹ * (A.map Complex.ofReal - z • 1)⁻¹) ≤
      (p : ℝ) / δ ^ 4 + (eigCountGt hA a : ℝ) / z.im ^ 4 := by
  obtain ⟨U, hR⟩ := real_inv_sub_smul_one_diag hA hz
  set Uℂ : Matrix (Fin p) (Fin p) ℂ := U.val
  have hU2 : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hR2 : (A.map Complex.ofReal - z • 1)⁻¹ * (A.map Complex.ofReal - z • 1)⁻¹ =
      Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹ ^ 2) * Uℂᴴ := by
    rw [hR]
    calc Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ *
            (Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ)
        = Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) *
            (Uℂᴴ * Uℂ) * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹ ^ 2) * Uℂᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.mul_assoc Uℂ, Matrix.diagonal_mul_diagonal]
            simp_rw [sq]
  rw [hR2, frobeniusSqC_unitary_conj U, Matrix.frobeniusSqC_def]
  have hdiag_sum :
      ∑ i : Fin p, ∑ j : Fin p,
        ‖Matrix.diagonal (fun k ↦ ((hA.eigenvalues k : ℂ) - z)⁻¹ ^ 2) i j‖ ^ 2 =
        ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ 4 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [norm_pow]; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag_sum]
  exact sum_inv_sub_pow_le_of_eigCountGt hA hδ hz hre 4

/-- Monotonicity of eigenvalue counts under positive-semidefinite addition:
removing one column of `Y` never increases `eigCountGt (Y * Yᵀ) a`. -/
theorem eigCountGt_zeroCol_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (a : ℝ)
    (hSj : (zeroCol Y j * (zeroCol Y j)ᵀ).IsHermitian) (hS : (Y * Yᵀ).IsHermitian) :
    eigCountGt hSj a ≤ eigCountGt hS a := by
  by_cases hp : p = 0
  · subst hp; exact le_rfl
  have hp_pos : 0 < Fintype.card (Fin p) := by simpa using Nat.pos_of_ne_zero hp
  set S := Y * Yᵀ
  set Sj := zeroCol Y j * (zeroCol Y j)ᵀ
  have hS_psd : S.PosSemidef := posSemidef_mul_transpose_self_R Y
  have hSj_psd : Sj.PosSemidef := posSemidef_mul_transpose_self_R (zeroCol Y j)
  set v : Fin p → ℝ := fun i ↦ Y i j
  set R : Matrix (Fin p) (Fin p) ℝ := vecMulVec v v
  have hR_psd : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i k; simp [R, vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (R *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      simp only [R, dotProduct, Matrix.mulVec, vecMulVec_apply, star_trivial, sq]
      calc ∑ i : Fin p, x i * ∑ k : Fin p, v i * v k * x k
          = ∑ i : Fin p, (v i * x i) * ∑ k : Fin p, v k * x k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ i : Fin p, v i * x i) * ∑ k : Fin p, v k * x k := (Finset.sum_mul _ _ _).symm
    rw [hq]; exact sq_nonneg _
  have hdecomp : Sj + R = S := by
    ext i k
    simp only [S, Sj, R, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      vecMulVec_apply, v]
    have hsum :
        ∑ l : Fin n, zeroCol Y j i l * zeroCol Y j k l =
          ∑ l ∈ Finset.univ.erase j, Y i l * Y k l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [zeroCol_apply_same, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [zeroCol_apply_ne Y _ (Finset.ne_of_mem_erase hl)]
    rw [hsum, add_comm]
    exact Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ Y i l * Y k l) (Finset.mem_univ j)
  have heig_le (k : Fin (Fintype.card (Fin p))) : hSj.eigenvalues₀ k ≤ hS.eigenvalues₀ k := by
    let last : Fin (Fintype.card (Fin p)) := ⟨Fintype.card (Fin p) - 1, by omega⟩
    have hweyl := hSj.le_eigenvalues₀_add hR_psd.isHermitian
      (i := k) (j := last) (k := k) (by dsimp [last]; omega)
    have hlast : 0 ≤ hR_psd.isHermitian.eigenvalues₀ last := hR_psd.eigenvalues₀_nonneg last
    have hcongr : (hSj.add hR_psd.isHermitian).eigenvalues₀ k = hS.eigenvalues₀ k := by congr 1
    linarith
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  have hcard_eq (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsHermitian) :
      eigCountGt hM a = (Finset.univ.filter fun k : Fin (Fintype.card (Fin p)) ↦
        a < hM.eigenvalues₀ k).card := by
    rw [eigCountGt_def]
    refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := by
        simpa [e] using hM.eigenvalues_apply_equivOfCardEq (e.symm i)
      rwa [← heq]
    · intro k hk
      refine ⟨e k, ?_, e.symm_apply_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa [e] using hk
  rw [hcard_eq Sj hSj, hcard_eq S hS]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans_le (heig_le k)

/-- Removing one column of `Y` does not increase `‖Y * Yᵀ‖`. -/
theorem l2_opNorm_mul_transpose_zeroCol_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    ‖zeroCol Y j * (zeroCol Y j)ᵀ‖ ≤ ‖Y * Yᵀ‖ := by
  cases p with
  | zero =>
    have h0 : zeroCol Y j * (zeroCol Y j)ᵀ = 0 := by ext i; exact i.elim0
    rw [h0, norm_zero]; exact norm_nonneg _
  | succ p =>
    have hSj := posSemidef_mul_transpose_self_R (zeroCol Y j)
    have hS := posSemidef_mul_transpose_self_R Y
    rw [hSj.l2_opNorm_eq_nthEigenvalue_zero, hS.l2_opNorm_eq_nthEigenvalue_zero]
    by_contra! hgt
    have hcnt := eigCountGt_zeroCol_le Y j (hS.isHermitian.nthEigenvalue 0)
      hSj.isHermitian hS.isHermitian
    have hS0 : eigCountGt hS.isHermitian (hS.isHermitian.nthEigenvalue 0) = 0 := by
      rw [eigCountGt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [not_lt, hS.isHermitian.nthEigenvalue_of_lt Fintype.card_pos]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p + 1))))
      have heq : hS.isHermitian.eigenvalues i = hS.isHermitian.eigenvalues₀ (e.symm i) := by
        simpa [e] using hS.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
      rw [heq]
      exact hS.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
    have hSj_pos : 0 < eigCountGt hSj.isHermitian (hS.isHermitian.nthEigenvalue 0) := by
      rw [eigCountGt_def, Finset.card_pos]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p + 1))))
      refine ⟨e ⟨0, Fintype.card_pos⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hSj.isHermitian.nthEigenvalue_of_lt Fintype.card_pos] at hgt
      simpa [e] using hgt
    omega

end FrobeniusAndCounting

/-! ### Section 4: Silverstein approximate inverse and exact master identity -/

section SilversteinMaster

/-- Spectral diagonalization of `-z • (1 + m • Bℂ)` for real PSD `B`. -/
private lemma silversteinApprox_diag {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (z m : ℂ) :
    ∃ U : unitaryGroup (Fin p) ℂ,
      -z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal) =
        (U : Matrix (Fin p) (Fin p) ℂ) *
          Matrix.diagonal (fun i ↦ -z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ))) *
          (U : Matrix (Fin p) (Fin p) ℂ)ᴴ := by
  obtain ⟨U, hU⟩ := real_map_ofReal_eq_unitary_diagonal hB.isHermitian
  set Uℂ : Matrix (Fin p) (Fin p) ℂ := U.val
  have hU1 : Uℂ * Uℂᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  refine ⟨U, ?_⟩
  rw [hU]
  calc -z • ((1 : Matrix (Fin p) (Fin p) ℂ) +
          m • (Uℂ * Matrix.diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : ℂ)) * Uℂᴴ))
      = Uℂ * (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) +
          m • Matrix.diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : ℂ)))) * Uℂᴴ := by
        simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, hU1]
    _ = Uℂ * Matrix.diagonal (fun i ↦ -z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ))) *
          Uℂᴴ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Invertibility and operator-norm bound `‖R₀‖ ≤ M⁻¹` whenever every eigenvalue satisfies
`M ≤ ‖-z * (1 + m * λ_i)‖`. -/
theorem isUnit_and_l2_opNorm_silversteinApproxInv {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) {z m : ℂ} {M : ℝ} (hM : 0 < M)
    (hlb : ∀ i : Fin p, M ≤ ‖-z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ))‖) :
    IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) ∧
      ‖silversteinApproxInv B z m‖ ≤ M⁻¹ := by
  obtain ⟨U, hU⟩ := silversteinApprox_diag hB z m
  have hne (i : Fin p) : -z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ)) ≠ 0 := fun h ↦ by
    have := hlb i; rw [h, norm_zero] at this; linarith
  obtain ⟨hunit, hinv⟩ := unitary_conj_diag_inv U hne
  refine ⟨by rwa [hU], ?_⟩
  rw [silversteinApproxInv_def, hU, hinv, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
  simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hM.le)).2 fun i ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hM (hlb i)

/-- Universal upper-half-plane bound: if `0 < z.im` and `0 ≤ (z * m).im`, then `-z(1 + m B)` is
invertible and `‖silversteinApproxInv B z m‖ ≤ z.im⁻¹`. -/
theorem isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z m : ℂ} (hz : 0 < z.im)
    (hzm : 0 ≤ (z * m).im) :
    IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) ∧
      ‖silversteinApproxInv B z m‖ ≤ z.im⁻¹ := by
  refine isUnit_and_l2_opNorm_silversteinApproxInv hB hz fun i ↦ ?_
  have hlam : 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg i
  have him : (-z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ))).im =
      -(z.im + (z * m).im * hB.isHermitian.eigenvalues i) := by
    have hmul : -z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ)) =
        -(z + (z * m) * (hB.isHermitian.eigenvalues i : ℂ)) := by ring
    rw [hmul, Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
  have hge : z.im ≤ |(-z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ))).im| := by
    rw [him, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
  exact hge.trans (Complex.abs_im_le_norm _)

/-- Outside-support gap bound: if `gap ≤ ‖1 + t * m‖` for all `t ∈ [0, ‖B‖]` and `z ≠ 0`, then
`-z(1 + m B)` is invertible and `‖silversteinApproxInv B z m‖ ≤ (‖z‖ * gap)⁻¹`. -/
theorem isUnit_and_l2_opNorm_silversteinApproxInv_of_gap {p : ℕ} [Nonempty (Fin p)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z m : ℂ} (hz : z ≠ 0) {gap : ℝ}
    (hgap : 0 < gap) (hlb : ∀ t ∈ Icc (0 : ℝ) ‖B‖, gap ≤ ‖1 + (t : ℂ) * m‖) :
    IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) ∧
      ‖silversteinApproxInv B z m‖ ≤ (‖z‖ * gap)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine isUnit_and_l2_opNorm_silversteinApproxInv hB (mul_pos hz_pos hgap) fun i ↦ ?_
  have hmem : hB.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) ‖B‖ := by
    refine ⟨hB.eigenvalues_nonneg i, ?_⟩
    rw [hB.l2_opNorm_eq_nthEigenvalue_zero, hB.isHermitian.nthEigenvalue_of_lt Fintype.card_pos]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    have heq : hB.isHermitian.eigenvalues i = hB.isHermitian.eigenvalues₀ (e.symm i) := by
      simpa [e] using hB.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [heq]; exact hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  rw [norm_mul, norm_neg, mul_comm m]
  exact mul_le_mul_of_nonneg_left (hlb _ hmem) hz_pos.le

/-- **Exact Silverstein master identity**: relates the empirical companion Stieltjes transform
`m_n = n⁻¹ tr(compRes Y z)` and an arbitrary scalar `m` to the trace `(R₀ - D).trace`, and
expands `(R₀ - D).trace` into the leave-one-out sum plus `(z * m) * tr(D * Bℂ * R₀)`. -/
theorem silverstein_master_identity {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (Y : Matrix (Fin p) (Fin n) ℝ)
    {z m : ℂ} (hz : z.im ≠ 0)
    (hinv : IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))) :
    let R₀ := silversteinApproxInv B z m
    let D := gramRes Y z
    let mn := ((n : ℂ)⁻¹) * (compRes Y z).trace
    1 + z * mn - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * m *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
      -(z / (n : ℂ)) * (R₀ - D).trace ∧
    (R₀ - D).trace =
      (∑ j : Fin n, looBeta Y j z *
        (star (colVecC Y j) ⬝ᵥ ((R₀ * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j))) +
      (z * m) * (D * B.map Complex.ofReal * R₀).trace := by
  intro R₀ D mn
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hn0 : (n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simpa using (Fintype.card_pos (α := Fin n)).ne')
  have hp0 : (p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simpa using (Fintype.card_pos (α := Fin p)).ne')
  obtain ⟨U, hU⟩ := silversteinApprox_diag hB z m
  set Uℂ : Matrix (Fin p) (Fin p) ℂ := U.val
  have hU2 : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hne_eig (i : Fin p) : 1 + (hB.isHermitian.eigenvalues i : ℂ) * m ≠ 0 := fun h0 ↦ by
    have hdet : (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)).det = 0 := by
      rw [hU, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hp0' : ∏ k : Fin p, (-z * (1 + m * (hB.isHermitian.eigenvalues k : ℂ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_comm m, h0, mul_zero])
      rw [hp0', mul_zero, zero_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hinv).ne_zero hdet
  have hne_d (i : Fin p) : -z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hz0) (by simpa [mul_comm] using hne_eig i)
  have hR₀_eq : R₀ = Uℂ *
      Matrix.diagonal (fun i ↦ (-z * (1 + m * (hB.isHermitian.eigenvalues i : ℂ)))⁻¹) * Uℂᴴ := by
    rw [show R₀ = (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))⁻¹ from rfl,
      hU]
    exact (unitary_conj_diag_inv U hne_d).2
  have hR₀_tr : R₀.trace =
      -z⁻¹ * ∑ i : Fin p, (1 + (hB.isHermitian.eigenvalues i : ℂ) * m)⁻¹ := by
    rw [hR₀_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_inv, inv_neg, mul_comm m]
  have hint_B :
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
        ((p : ℂ)⁻¹) * ∑ i : Fin p,
          (hB.isHermitian.eigenvalues i : ℂ) /
            (1 + (hB.isHermitian.eigenvalues i : ℂ) * m) := by
    rw [Matrix.integral_spectralMeasure B hB.isHermitian, Fintype.card_fin,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hpart1 :
      1 + z * mn - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * m *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
        -(z / (n : ℂ)) * (R₀ - D).trace := by
    have htr_diff :=
      Matrix.trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self (Y.map Complex.ofReal) hz
    change (compRes Y z).trace - D.trace = ((p : ℂ) - (n : ℂ)) / z at htr_diff
    have h1zm : 1 + z * mn = (p : ℂ) / (n : ℂ) + (z / (n : ℂ)) * D.trace := by
      have hsub : z * ((compRes Y z).trace - D.trace) = (p : ℂ) - (n : ℂ) :=
        (eq_div_iff hz0).mp htr_diff |> fun h ↦ by simpa [mul_comm] using h
      dsimp only [mn]; field_simp [hn0]; linear_combination hsub
    have hR₀_comb :
        (p : ℂ) / (n : ℂ) + (z / (n : ℂ)) * R₀.trace =
          (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * m *
            ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
              ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) := by
      rw [hR₀_tr, hint_B, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      have hsum :
          (p : ℂ) - ∑ i : Fin p, (1 + (hB.isHermitian.eigenvalues i : ℂ) * m)⁻¹ =
            m * ∑ i : Fin p,
              (hB.isHermitian.eigenvalues i : ℂ) /
                (1 + (hB.isHermitian.eigenvalues i : ℂ) * m) := by
        rw [Finset.mul_sum, show (p : ℂ) = ∑ _ : Fin p, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hne_eig i; field_simp [hi]; ring
      have hlhs :
          (p : ℂ) / (n : ℂ) + (z / (n : ℂ)) *
              (-z⁻¹ * ∑ i : Fin p, (1 + (hB.isHermitian.eigenvalues i : ℂ) * m)⁻¹) =
            (n : ℂ)⁻¹ *
              ((p : ℂ) - ∑ i : Fin p, (1 + (hB.isHermitian.eigenvalues i : ℂ) * m)⁻¹) := by
        set s := ∑ i : Fin p, (1 + (hB.isHermitian.eigenvalues i : ℂ) * m)⁻¹
        field_simp [hn0, hz0]; ring
      rw [hlhs, hsum]; field_simp [hn0, hp0]
    rw [Matrix.trace_sub]; linear_combination h1zm - hR₀_comb.symm
  have hpart2 :
      (R₀ - D).trace =
        (∑ j : Fin n, looBeta Y j z *
          (star (colVecC Y j) ⬝ᵥ ((R₀ * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j))) +
        (z * m) * (D * B.map Complex.ofReal * R₀).trace := by
    have hD_left : D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) = 1 :=
      gramRes_mul_sub_smul_one Y hz
    have hR₀_right : (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) * R₀ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv)
    have hR₀_sub_D :
        R₀ - D = D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ +
            (z * m) • (D * B.map Complex.ofReal * R₀) := by
      have hdiff_inv :
          (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) -
            (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) =
            Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ + (z * m) • B.map Complex.ofReal := by
        rw [smul_add, smul_smul, neg_smul, neg_mul, neg_smul]; abel
      calc R₀ - D
          = (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1)) * R₀ -
              D * ((-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) * R₀) := by
              rw [hD_left, Matrix.one_mul, hR₀_right, Matrix.mul_one]
        _ = D * ((Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) -
              (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))) * R₀ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ +
              (z * m) • (D * B.map Complex.ofReal * R₀) := by
              rw [hdiff_inv]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hS_sum :
        Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ =
          ∑ j : Fin n, vecMulVec (colVecC Y j) (star (colVecC Y j)) := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, colVecC_apply,
        star_colVecC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
    have htr_S :
        (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀).trace =
          ∑ j : Fin n, looBeta Y j z *
            (star (colVecC Y j) ⬝ᵥ ((R₀ * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j)) := by
      rw [Matrix.trace_mul_comm (D * _) R₀, ← Matrix.mul_assoc, hS_sum, Matrix.mul_sum,
        Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmv : (R₀ * D) * vecMulVec (colVecC Y j) (star (colVecC Y j)) =
          vecMulVec ((R₀ * D) *ᵥ colVecC Y j) (star (colVecC Y j)) := by
        ext i k; simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmv, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.mulVec_mulVec,
        gramRes_mulVec_colVecC Y j hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        Matrix.mulVec_mulVec]
    rw [hR₀_sub_D, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr_S]
  exact ⟨hpart1, hpart2⟩

end SilversteinMaster

/-! ### Section 5: Bilinear leave-one-out factorization and column expansion -/

section BilinearLeaveOneOut

private lemma bilinear_compRes_pushThrough {p n r : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) {z : ℂ} (hz : z.im ≠ 0) (s t : Fin r) :
    ((W.map Complex.ofReal)ᵀ * compRes Y z * W.map Complex.ofReal) s t =
      -z⁻¹ * (((W.map Complex.ofReal)ᵀ * W.map Complex.ofReal) s t) +
        z⁻¹ * ((fun i ↦ (Y.map Complex.ofReal * W.map Complex.ofReal) i s) ⬝ᵥ
          (gramRes Y z *ᵥ fun i ↦ (Y.map Complex.ofReal * W.map Complex.ofReal) i t)) := by
  rw [compRes_eq_neg_inv_add Y hz]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  rw [conjTranspose_map_ofReal]
  have hassoc :
      (W.map Complex.ofReal)ᵀ * ((Y.map Complex.ofReal)ᵀ * gramRes Y z * Y.map Complex.ofReal) *
          W.map Complex.ofReal =
        (Y.map Complex.ofReal * W.map Complex.ofReal)ᵀ * gramRes Y z *
          (Y.map Complex.ofReal * W.map Complex.ofReal) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hassoc]
  set P := Y.map Complex.ofReal * W.map Complex.ofReal
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma col_mul_eq_zeroCol_add {p n r : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) (u : Fin r) :
    (fun i ↦ (Y.map Complex.ofReal * W.map Complex.ofReal) i u) =
      (fun i ↦ ((zeroCol Y j).map Complex.ofReal * (zeroRow W j).map Complex.ofReal) i u) +
        (W j u : ℂ) • colVecC Y j := by
  ext i
  simp only [Matrix.mul_apply, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    colVecC_apply]
  have hsum :
      ∑ l : Fin n, (zeroCol Y j i l : ℂ) * (zeroRow W j l u : ℂ) =
        ∑ l ∈ Finset.univ.erase j, (Y i l : ℂ) * (W l u : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [zeroCol_apply_same, zeroRow_apply_same, Complex.ofReal_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≠ j := Finset.ne_of_mem_erase hl
    simp [zeroCol_apply_ne Y _ hln, zeroRow_apply_ne W _ hln]
  rw [hsum, add_comm, mul_comm (W j u : ℂ)]
  exact (Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ (Y i l : ℂ) * (W l u : ℂ))
    (Finset.mem_univ j)).symm

/-- **Exact rank-one bilinear leave-one-out factorization**: removing column `j` of `Y` and row `j`
of `W` changes `Wᵀ * compRes Y z * W` by an exact rank-one matrix
`-(β_j / z) * (w_j - a_j) (w_j - a_j)ᵀ`. -/
theorem bilinear_compRes_sub_loo {p n r : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) (s t : Fin r) :
    let Wℂ := W.map Complex.ofReal
    let Yjℂ := (zeroCol Y j).map Complex.ofReal
    let Wjℂ := (zeroRow W j).map Complex.ofReal
    let aj : Fin r → ℂ := (Yjℂ * Wjℂ)ᵀ *ᵥ (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
    (Wℂᵀ * compRes Y z * Wℂ) s t - (Wjℂᵀ * compRes (zeroCol Y j) z * Wjℂ) s t =
      -(looBeta Y j z / z) * ((W j s : ℂ) - aj s) * ((W j t : ℂ) - aj t) := by
  intro Wℂ Yjℂ Wjℂ aj
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hne := one_add_looQuad_ne_zero Y j hz
  set D := gramRes Y z; set Dj := gramRes (zeroCol Y j) z
  set y := colVecC Y j; set P := Yjℂ * Wjℂ
  set ps : Fin p → ℂ := fun i ↦ P i s; set pt : Fin p → ℂ := fun i ↦ P i t
  have hWW_sub : (Wℂᵀ * Wℂ) s t - (Wjℂᵀ * Wjℂ) s t = (W j s : ℂ) * (W j t : ℂ) := by
    simp only [Wℂ, Wjℂ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    have hsum : ∑ l : Fin n, (zeroRow W j l s : ℂ) * (zeroRow W j l t : ℂ) =
        ∑ l ∈ Finset.univ.erase j, (W l s : ℂ) * (W l t : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [zeroRow_apply_same, Complex.ofReal_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [zeroRow_apply_ne W _ (Finset.ne_of_mem_erase hl)]
    rw [hsum, ← Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ (W l s : ℂ) * (W l t : ℂ))
      (Finset.mem_univ j)]
    ring
  have ha_eq (u : Fin r) : (fun i ↦ P i u) ⬝ᵥ (Dj *ᵥ y) = aj u := by
    change (fun i ↦ P i u) ⬝ᵥ (Dj *ᵥ y) = (Pᵀ *ᵥ (Dj *ᵥ y)) u
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hsym_dot (M : Matrix (Fin p) (Fin p) ℂ) (hM : Mᵀ = M) (u v : Fin p → ℂ) :
      u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    conv_lhs => rw [← hM]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hy_Dj (u : Fin r) : y ⬝ᵥ (Dj *ᵥ fun i ↦ P i u) = aj u := by
    rw [hsym_dot Dj (gramRes_transpose (zeroCol Y j) z), ha_eq u]
  have hP_diff : ps ⬝ᵥ (D *ᵥ pt) - ps ⬝ᵥ (Dj *ᵥ pt) = -looBeta Y j z * aj s * aj t := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    have hdiff : D - Dj = (-looBeta Y j z) • vecMulVec (Dj *ᵥ y) (star y ᵥ* Dj) := by
      dsimp only [D, Dj, y]; rw [gramRes_eq_loo_sub Y j hz, sub_sub_cancel_left, neg_smul]
    rw [hdiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hvec : vecMulVec (Dj *ᵥ y) (star y ᵥ* Dj) *ᵥ pt = (aj t) • (Dj *ᵥ y) := by
      ext i; simp only [Matrix.mulVec, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
      calc ∑ k : Fin p, ((Dj *ᵥ y) i * (star y ᵥ* Dj) k) * pt k
          = ((star y ᵥ* Dj) ⬝ᵥ pt) * (Dj *ᵥ y) i := by
            rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = aj t * (Dj *ᵥ y) i := by rw [← Matrix.dotProduct_mulVec, star_colVecC, hy_Dj t]
    rw [hvec, dotProduct_smul, smul_eq_mul, ha_eq s]; ring
  have hDy : D *ᵥ y = looBeta Y j z • (Dj *ᵥ y) := gramRes_mulVec_colVecC Y j hz
  have hyDp : y ⬝ᵥ (D *ᵥ pt) = looBeta Y j z * aj t := by
    rw [hsym_dot D (gramRes_transpose Y z), hDy, dotProduct_smul, smul_eq_mul, ha_eq t]
  have hpDy : ps ⬝ᵥ (D *ᵥ y) = looBeta Y j z * aj s := by
    rw [hDy, dotProduct_smul, smul_eq_mul, ha_eq s]
  have hyDy : y ⬝ᵥ (D *ᵥ y) = 1 - looBeta Y j z := by
    rw [hDy, dotProduct_smul, smul_eq_mul, show y ⬝ᵥ (Dj *ᵥ y) = looQuad Y j z by
      rw [looQuad_def, star_colVecC], looBeta_def]
    field_simp [hne]; ring
  rw [bilinear_compRes_pushThrough Y W hz s t,
    bilinear_compRes_pushThrough (zeroCol Y j) (zeroRow W j) hz s t]
  change (-z⁻¹ * (Wℂᵀ * Wℂ) s t + z⁻¹ * ((fun i ↦ (Y.map Complex.ofReal * Wℂ) i s) ⬝ᵥ
        (D *ᵥ fun i ↦ (Y.map Complex.ofReal * Wℂ) i t))) -
      (-z⁻¹ * (Wjℂᵀ * Wjℂ) s t + z⁻¹ * (ps ⬝ᵥ (Dj *ᵥ pt))) = _
  rw [col_mul_eq_zeroCol_add Y W j s, col_mul_eq_zeroCol_add Y W j t, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hpDy, hyDp, hyDy]
  have hlin :
      (-z⁻¹ * (Wℂᵀ * Wℂ) s t + z⁻¹ * (ps ⬝ᵥ (D *ᵥ pt) + (W j t : ℂ) * (looBeta Y j z * aj s) +
          ((W j s : ℂ) * (looBeta Y j z * aj t) +
            (W j s : ℂ) * ((W j t : ℂ) * (1 - looBeta Y j z))))) -
      (-z⁻¹ * (Wjℂᵀ * Wjℂ) s t + z⁻¹ * (ps ⬝ᵥ (Dj *ᵥ pt))) =
      -z⁻¹ * ((Wℂᵀ * Wℂ) s t - (Wjℂᵀ * Wjℂ) s t) +
        z⁻¹ * (ps ⬝ᵥ (D *ᵥ pt) - ps ⬝ᵥ (Dj *ᵥ pt) +
          (W j t : ℂ) * (looBeta Y j z * aj s) + (W j s : ℂ) * (looBeta Y j z * aj t) +
          (W j s : ℂ) * ((W j t : ℂ) * (1 - looBeta Y j z))) := by ring
  rw [hlin, hWW_sub, hP_diff]; field_simp [hz0]; ring

/-- **Exact column-sum leave-one-out expansion of `Wᵀ * compRes Y z * W`**:
separates the diagonal `-(β_j / z) W_{j,s} W_{j,t}` sum from the leave-one-out cross sum
`z⁻¹ ∑_j β_j W_{j,s} a_{j,t}` (whose expectation vanishes when `E[W_j y_jᵀ] = 0`). -/
theorem bilinear_compRes_eq_sum_loo {p n r : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) {z : ℂ} (hz : z.im ≠ 0) (s t : Fin r) :
    let Wℂ := W.map Complex.ofReal
    let aj (j : Fin n) : Fin r → ℂ :=
      ((zeroCol Y j).map Complex.ofReal * (zeroRow W j).map Complex.ofReal)ᵀ *ᵥ
        (gramRes (zeroCol Y j) z *ᵥ colVecC Y j)
    (Wℂᵀ * compRes Y z * Wℂ) s t =
      (∑ j : Fin n, -(looBeta Y j z / z) * (W j s : ℂ) * (W j t : ℂ)) +
      z⁻¹ * ∑ j : Fin n, looBeta Y j z * (W j s : ℂ) * aj j t := by
  intro Wℂ aj
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [bilinear_compRes_pushThrough Y W hz s t]
  have hWW : (Wℂᵀ * Wℂ) s t = ∑ j : Fin n, (W j s : ℂ) * (W j t : ℂ) := by
    simp [Wℂ, Matrix.mul_apply, Matrix.transpose_apply]
  have hYW_s : (fun i ↦ (Y.map Complex.ofReal * Wℂ) i s) =
      ∑ j : Fin n, (W j s : ℂ) • colVecC Y j := by
    ext i
    simp [Wℂ, Matrix.mul_apply, Finset.sum_apply, colVecC_apply, mul_comm]
  have hquad :
      (fun i ↦ (Y.map Complex.ofReal * Wℂ) i s) ⬝ᵥ
          (gramRes Y z *ᵥ fun i ↦ (Y.map Complex.ofReal * Wℂ) i t) =
        ∑ j : Fin n, (W j s : ℂ) *
          (looBeta Y j z * aj j t + (W j t : ℂ) * (1 - looBeta Y j z)) := by
    have hsum_dot :
        (∑ j : Fin n, (W j s : ℂ) • colVecC Y j) ⬝ᵥ
            (gramRes Y z *ᵥ fun i ↦ (Y.map Complex.ofReal * Wℂ) i t) =
          ∑ j : Fin n, (W j s : ℂ) *
            (colVecC Y j ⬝ᵥ (gramRes Y z *ᵥ fun i ↦ (Y.map Complex.ofReal * Wℂ) i t)) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hYW_s, hsum_dot]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hsym : colVecC Y j ⬝ᵥ (gramRes Y z *ᵥ fun i ↦ (Y.map Complex.ofReal * Wℂ) i t) =
        (fun i ↦ (Y.map Complex.ofReal * Wℂ) i t) ⬝ᵥ (gramRes Y z *ᵥ colVecC Y j) := by
      have hT := gramRes_transpose Y z
      conv_lhs => rw [← hT]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsym, gramRes_mulVec_colVecC Y j hz, dotProduct_smul, smul_eq_mul,
      col_mul_eq_zeroCol_add Y W j t, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have ha : (fun i ↦ ((zeroCol Y j).map Complex.ofReal * (zeroRow W j).map Complex.ofReal) i t) ⬝ᵥ
        (gramRes (zeroCol Y j) z *ᵥ colVecC Y j) = aj j t := by
      dsimp only [aj]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hq : colVecC Y j ⬝ᵥ (gramRes (zeroCol Y j) z *ᵥ colVecC Y j) = looQuad Y j z := by
      rw [looQuad_def, star_colVecC]
    rw [ha, hq]
    have hne := one_add_looQuad_ne_zero Y j hz
    have hbq : looBeta Y j z * looQuad Y j z = 1 - looBeta Y j z := by
      rw [looBeta_def]; field_simp [hne]; ring
    linear_combination (W j t : ℂ) * hbq
  rw [hWW, hquad, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hz0]; ring

end BilinearLeaveOneOut

end ProbabilityTheory
