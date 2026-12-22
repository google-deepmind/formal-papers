module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Proper Orthogonal Decomposition (POD), Spectral Truncation, and Optimality

Finite-dimensional $M$-weighted Proper Orthogonal Decomposition (POD) theory on
`Matrix.WeightedEuclidean M` for a real symmetric positive-definite weight matrix `M`:

* **Eigenpair predicate and truncated basis**: `Matrix.IsWeightedPodEigenpair`,
  `Matrix.isWeightedPodEigenpair_iff`, `Matrix.weightedPodTruncMatrix`, and
  `Matrix.weightedPodTruncMatrix_apply`.
* **Spectral existence and Parseval truncation identity**:
  `Matrix.exists_ordered_weightedPodEigenbasis`, `Matrix.isQOrthonormal_weightedPodTruncMatrix`, and
  `Matrix.norm_sub_qOrthProj_weightedPodTruncMatrix_sq`.
* **Ky Fan / Hilbert--Schmidt optimality**: `Matrix.weightedPod_kyFan_optimal`
.
* **Weighted snapshot POD via SVD of $M^{1/2} U$**: `Matrix.weightedSnapshotPod_of_compactSVD`
  and `Matrix.exists_weightedSnapshotPod_svd`.

## References

* Dingcheng Luo, Thomas O'Leary-Roseberry, Peng Chen, Omar Ghattas, *Efficient PDE-Constrained
  optimization under high-dimensional uncertainty using derivative-informed neural operators*,
  arXiv:2305.20053 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Matrix Square-Root Helpers and Weighted POD Eigenpair Predicate -/

private lemma sqrt_transpose_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma sqrt_mul_sqrt_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    CFC.sqrt M * CFC.sqrt M = M := by
  have h := hM.posSemidef.sqrt_mul_transpose_sqrt
  rwa [sqrt_transpose_eq M] at h

private lemma invSqrt_mul_symm_cov {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    C * M * hM.invSqrt = hM.invSqrt * (CFC.sqrt M * C * CFC.sqrt M) := by
  calc C * M * hM.invSqrt
      = C * (CFC.sqrt M * CFC.sqrt M) * hM.invSqrt := by rw [sqrt_mul_sqrt_eq hM]
    _ = C * CFC.sqrt M * (CFC.sqrt M * hM.invSqrt) := by simp only [Matrix.mul_assoc]
    _ = C * CFC.sqrt M := by rw [hM.sqrt_mul_invSqrt, Matrix.mul_one]
    _ = (hM.invSqrt * CFC.sqrt M) * (C * CFC.sqrt M) := by
        rw [hM.invSqrt_mul_sqrt, Matrix.one_mul]
    _ = hM.invSqrt * (CFC.sqrt M * C * CFC.sqrt M) := by simp only [Matrix.mul_assoc]

private lemma euclidean_inner_eq_dot {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Predicate asserting that `(ϕ, lam)` solves the `M`-weighted POD eigenvalue problem
`(C * M) *ᵥ ϕ_i = lam i • ϕ_i` for an `M`-orthonormal basis `ϕ` of `Matrix.WeightedEuclidean M`. -/
def IsWeightedPodEigenpair {d : ℕ} (M C : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (lam : Fin d → ℝ) : Prop :=
  ∀ i : Fin d,
    (C * M) *ᵥ Matrix.ofWeightedEuclidean (ϕ i) = lam i • Matrix.ofWeightedEuclidean (ϕ i)

/-- Characterization of `Matrix.IsWeightedPodEigenpair`. -/
@[simp, grind =] theorem isWeightedPodEigenpair_iff {d : ℕ}
    (M C : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (lam : Fin d → ℝ) :
    IsWeightedPodEigenpair M C ϕ lam ↔
      ∀ i : Fin d,
        (C * M) *ᵥ Matrix.ofWeightedEuclidean (ϕ i) = lam i • Matrix.ofWeightedEuclidean (ϕ i) :=
  Iff.rfl

/-! ### 2. Spectral Existence of an Ordered $M$-Orthonormal POD Eigenbasis -/

private noncomputable def invSqrtLinearIsometryEquiv {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] Matrix.WeightedEuclidean M where
  toFun x := Matrix.toWeightedEuclidean ((Fact.out : M.PosDef).invSqrt *ᵥ x.ofLp)
  map_add' x y := by rw [WithLp.ofLp_add, Matrix.mulVec_add, map_add]
  map_smul' c x := by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, map_smul]; rfl
  invFun v := WithLp.toLp 2 (CFC.sqrt M *ᵥ Matrix.ofWeightedEuclidean v)
  left_inv x := by
    apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
    change CFC.sqrt M *ᵥ Matrix.ofWeightedEuclidean (Matrix.toWeightedEuclidean _) = x.ofLp
    rw [Matrix.ofWeightedEuclidean_toWeightedEuclidean, Matrix.mulVec_mulVec,
      (Fact.out : M.PosDef).sqrt_mul_invSqrt, Matrix.one_mulVec]
  right_inv v := by
    apply Matrix.ofWeightedEuclidean.injective
    rw [Matrix.ofWeightedEuclidean_toWeightedEuclidean, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, (Fact.out : M.PosDef).invSqrt_mul_sqrt, Matrix.one_mulVec]
  norm_map' x := by
    let hM : M.PosDef := Fact.out
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Matrix.norm_sq_weightedEuclidean_apply,
      ← real_inner_self_eq_norm_sq, euclidean_inner_eq_dot]
    change Matrix.ofWeightedEuclidean (Matrix.toWeightedEuclidean (hM.invSqrt *ᵥ x.ofLp)) ⬝ᵥ
      (M *ᵥ Matrix.ofWeightedEuclidean (Matrix.toWeightedEuclidean (hM.invSqrt *ᵥ x.ofLp))) = _
    rw [Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    calc (hM.invSqrt *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (hM.invSqrt *ᵥ x.ofLp))
        = ((M *ᵥ (hM.invSqrt *ᵥ x.ofLp)) ᵥ* hM.invSqrt) ⬝ᵥ x.ofLp := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      _ = ((hM.invSqrtᵀ * M * hM.invSqrt) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by
            rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
      _ = x.ofLp ⬝ᵥ x.ofLp := by
            rw [hM.isSymm_invSqrt.eq, hM.invSqrt_mul_self_mul_invSqrt, Matrix.one_mulVec]

/-- Spectral existence of an `M`-orthonormal POD eigenbasis with nonincreasing nonnegative
eigenvalues for any positive-semidefinite matrix `C`. -/
theorem exists_ordered_weightedPodEigenbasis {d : ℕ}
    (M C : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (hC : C.PosSemidef) :
    ∃ (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (lam : Fin d → ℝ),
      Antitone lam ∧ (∀ i : Fin d, 0 ≤ lam i) ∧ IsWeightedPodEigenpair M C ϕ lam := by
  let hM : M.PosDef := Fact.out
  let S := CFC.sqrt M
  let W := S * C * S
  have hW_psd : W.PosSemidef := by
    have h := hC.mul_mul_conjTranspose_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_transpose_eq M] at h
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW_psd.isHermitian
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hdim
  let lam := hT.eigenvalues hdim
  have heig : ∀ i : Fin d, W *ᵥ (b i).ofLp = lam i • (b i).ofLp := fun i ↦ by
    have h' := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hdim i)
    change (Matrix.toLpLin 2 2 W (b i)).ofLp = (lam i • b i).ofLp at h'
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using h'
  refine ⟨b.map (invSqrtLinearIsometryEquiv M), lam, hT.eigenvalues_antitone hdim,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hnonneg : 0 ≤ (b i).ofLp ⬝ᵥ (W *ᵥ (b i).ofLp) := by
      simpa only [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW_psd).2 (b i).ofLp
    have hnorm : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      rw [← euclidean_inner_eq_dot, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    rw [heig i, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hnonneg
    exact hnonneg
  · have hϕi : Matrix.ofWeightedEuclidean ((b.map (invSqrtLinearIsometryEquiv M)) i) =
        hM.invSqrt *ᵥ (b i).ofLp := by
      rw [OrthonormalBasis.map_apply]
      exact Matrix.ofWeightedEuclidean_toWeightedEuclidean _
    rw [hϕi, Matrix.mulVec_mulVec, invSqrt_mul_symm_cov hM C, ← Matrix.mulVec_mulVec, heig i,
      Matrix.mulVec_smul]

/-! ### 3. Truncated $M$-Orthonormal POD Basis and Parseval Truncation Error -/

/-- Rank-`r` truncated POD basis matrix formed from the leading `r` modes of `ϕ`. -/
noncomputable def weightedPodTruncMatrix {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (hr : r ≤ d) :
    Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Matrix.ofWeightedEuclidean (ϕ (Fin.castLE hr j)) i

/-- Entry formula for `Matrix.weightedPodTruncMatrix`. -/
@[simp, grind =] theorem weightedPodTruncMatrix_apply {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (hr : r ≤ d)
    (i : Fin d) (j : Fin r) :
    weightedPodTruncMatrix M ϕ hr i j = Matrix.ofWeightedEuclidean (ϕ (Fin.castLE hr j)) i := by
  rfl

/-- The truncated POD basis matrix `weightedPodTruncMatrix M ϕ hr` has `M`-orthonormal columns. -/
theorem isQOrthonormal_weightedPodTruncMatrix {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (hr : r ≤ d) :
    Matrix.IsQOrthonormal M (weightedPodTruncMatrix M ϕ hr) := by
  rw [isQOrthonormal_def]
  ext j k
  have hentry : ((weightedPodTruncMatrix M ϕ hr)ᵀ * M * weightedPodTruncMatrix M ϕ hr) j k =
      ⟪ϕ (Fin.castLE hr j), ϕ (Fin.castLE hr k)⟫_ℝ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.inner_weightedEuclidean_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, weightedPodTruncMatrix_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
    rfl
  rw [hentry, ϕ.inner_eq_ite, Matrix.one_apply]
  simp [(Fin.castLE_injective hr).eq_iff]

private noncomputable def basisColVec {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (Ψ : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    Matrix.WeightedEuclidean M :=
  Matrix.toWeightedEuclidean fun i ↦ Ψ i j

private lemma inner_basisColVec {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (Ψ : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) (w : Matrix.WeightedEuclidean M) :
    ⟪basisColVec M Ψ j, w⟫_ℝ = ((Ψᵀ * M) *ᵥ Matrix.ofWeightedEuclidean w) j := by
  rw [Matrix.inner_weightedEuclidean_apply, basisColVec,
    Matrix.ofWeightedEuclidean_toWeightedEuclidean, ← Matrix.mulVec_mulVec, Matrix.mulVec,
    dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]

private lemma qOrthProj_mulVec_eq_sum {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (Ψ : Matrix (Fin d) (Fin r) ℝ) (w : Matrix.WeightedEuclidean M) :
    Matrix.toWeightedEuclidean (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w) =
      ∑ j : Fin r, ⟪basisColVec M Ψ j, w⟫_ℝ • basisColVec M Ψ j := by
  rw [Matrix.weightedEuclidean_ext_iff, Matrix.ofWeightedEuclidean_toWeightedEuclidean, map_sum]
  ext i
  rw [Finset.sum_apply, qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, inner_basisColVec, basisColVec,
    Matrix.ofWeightedEuclidean_toWeightedEuclidean]

/-- Pointwise Parseval identity for squared `M`-orthogonal projection error onto
`weightedPodTruncMatrix M ϕ hr`. -/
theorem norm_sub_qOrthProj_weightedPodTruncMatrix_sq {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (hr : r ≤ d)
    (w : Matrix.WeightedEuclidean M) :
    ‖w - Matrix.toWeightedEuclidean
        (Matrix.qOrthProj M (weightedPodTruncMatrix M ϕ hr) *ᵥ
          Matrix.ofWeightedEuclidean w)‖ ^ 2 =
      ∑ i : Fin d with r ≤ i.val, ⟪ϕ i, w⟫_ℝ ^ 2 := by
  have hcol : ∀ j : Fin r,
      basisColVec M (weightedPodTruncMatrix M ϕ hr) j = ϕ (Fin.castLE hr j) := fun j ↦ by
    rw [Matrix.weightedEuclidean_ext_iff, basisColVec,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    rfl
  have hproj :
      Matrix.toWeightedEuclidean
          (Matrix.qOrthProj M (weightedPodTruncMatrix M ϕ hr) *ᵥ
            Matrix.ofWeightedEuclidean w) =
        ∑ j : Fin r, ⟪ϕ (Fin.castLE hr j), w⟫_ℝ • ϕ (Fin.castLE hr j) := by
    rw [qOrthProj_mulVec_eq_sum]
    simp_rw [hcol]
  rw [hproj, ← ϕ.sum_sq_inner_right]
  have hterm : ∀ i : Fin d,
      ⟪ϕ i, w - ∑ j : Fin r, ⟪ϕ (Fin.castLE hr j), w⟫_ℝ • ϕ (Fin.castLE hr j)⟫_ℝ ^ 2 =
        if r ≤ i.val then ⟪ϕ i, w⟫_ℝ ^ 2 else 0 := fun i ↦ by
    rw [inner_sub_right, inner_sum]
    by_cases hi : r ≤ i.val
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_zero fun j _ ↦ by
        have hne : i ≠ Fin.castLE hr j := fun h ↦ by
          have hlt : (Fin.castLE hr j).val < r := j.isLt
          rw [← h] at hlt
          omega
        rw [inner_smul_right, ϕ.inner_eq_ite]
        simp only [hne, ↓reduceIte, mul_zero], sub_zero]
    · simp only [hi, ↓reduceIte]
      let j₀ : Fin r := ⟨i.val, Nat.lt_of_not_ge hi⟩
      have hj₀ : Fin.castLE hr j₀ = i := Fin.ext rfl
      rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ by
        have hne : i ≠ Fin.castLE hr j := by
          rw [← hj₀]
          exact fun h ↦ hjne (Fin.castLE_injective hr h.symm)
        rw [inner_smul_right, ϕ.inner_eq_ite]
        simp only [hne, ↓reduceIte, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), hj₀, inner_smul_right, ϕ.inner_eq_ite]
      simp only [↓reduceIte, mul_one, sub_self, sq, mul_zero]
  simp_rw [hterm, Finset.sum_filter]

/-! ### 4. Ky Fan / Hilbert--Schmidt POD Optimality Theorem -/

private lemma inner_weightedEuclidean_eq_mulVec_dot {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (v y : Matrix.WeightedEuclidean M) :
    ⟪v, y⟫_ℝ = (M *ᵥ Matrix.ofWeightedEuclidean v) ⬝ᵥ Matrix.ofWeightedEuclidean y := by
  have hM : Mᵀ = M := by
    have hpos : M.PosDef := Fact.out
    simpa using hpos.isHermitian.eq
  rw [Matrix.inner_weightedEuclidean_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hM]

private lemma inner_mul_inner_eq_sum {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (v w y : Matrix.WeightedEuclidean M) :
    ⟪v, y⟫_ℝ * ⟪w, y⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d,
      ((M *ᵥ Matrix.ofWeightedEuclidean v) i * (M *ᵥ Matrix.ofWeightedEuclidean w) j) *
        (Matrix.ofWeightedEuclidean y i * Matrix.ofWeightedEuclidean y j) := by
  rw [inner_weightedEuclidean_eq_mulVec_dot, inner_weightedEuclidean_eq_mulVec_dot,
    dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_inner_mul_inner {X : Type*} [MeasurableSpace X] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (ν : Measure X)
    (u : X → Matrix.WeightedEuclidean M) (uBar : Matrix.WeightedEuclidean M)
    (hint : ∀ i j : Fin d,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u x - uBar) i *
        Matrix.ofWeightedEuclidean (u x - uBar) j) ν)
    (v w : Matrix.WeightedEuclidean M) :
    Integrable (fun x ↦ ⟪v, u x - uBar⟫_ℝ * ⟪w, u x - uBar⟫_ℝ) ν := by
  simp_rw [inner_mul_inner_eq_sum M v w]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _

private lemma integral_inner_mul_inner_eq_cov {X : Type*} [MeasurableSpace X] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (ν : Measure X)
    (u : X → Matrix.WeightedEuclidean M) (uBar : Matrix.WeightedEuclidean M)
    (hint : ∀ i j : Fin d,
      Integrable (fun x ↦ Matrix.ofWeightedEuclidean (u x - uBar) i *
        Matrix.ofWeightedEuclidean (u x - uBar) j) ν)
    (v w : Matrix.WeightedEuclidean M) :
    ∫ x, ⟪v, u x - uBar⟫_ℝ * ⟪w, u x - uBar⟫_ℝ ∂ν =
      Matrix.ofWeightedEuclidean v ⬝ᵥ
        ((M * (Matrix.of fun i j ↦ ∫ x, Matrix.ofWeightedEuclidean (u x - uBar) i *
          Matrix.ofWeightedEuclidean (u x - uBar) j ∂ν) * M) *ᵥ
          Matrix.ofWeightedEuclidean w) := by
  let C : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∫ x, Matrix.ofWeightedEuclidean (u x - uBar) i *
      Matrix.ofWeightedEuclidean (u x - uBar) j ∂ν
  set a := M *ᵥ Matrix.ofWeightedEuclidean v
  set b := M *ᵥ Matrix.ofWeightedEuclidean w
  have hM : Mᵀ = M := by
    have hpos : M.PosDef := Fact.out
    simpa using hpos.isHermitian.eq
  simp_rw [inner_mul_inner_eq_sum M v w]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (a i * b j)]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _, integral_const_mul]
  have hcov : ∑ i : Fin d, ∑ j : Fin d,
      (a i * b j) * (∫ x, Matrix.ofWeightedEuclidean (u x - uBar) i *
        Matrix.ofWeightedEuclidean (u x - uBar) j ∂ν) =
      a ⬝ᵥ (C *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcov]
  calc a ⬝ᵥ (C *ᵥ b)
      = ((C *ᵥ b) ᵥ* M) ⬝ᵥ Matrix.ofWeightedEuclidean v := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    _ = (M *ᵥ (C *ᵥ b)) ⬝ᵥ Matrix.ofWeightedEuclidean v := by
          rw [← Matrix.mulVec_transpose, hM]
    _ = Matrix.ofWeightedEuclidean v ⬝ᵥ ((M * C * M) *ᵥ Matrix.ofWeightedEuclidean w) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma norm_sub_qOrthProj_sq_of_isQOrthonormal {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef]
    {Ψ : Matrix (Fin d) (Fin r) ℝ} (hΨ : Matrix.IsQOrthonormal M Ψ)
    (w : Matrix.WeightedEuclidean M) :
    ‖w - Matrix.toWeightedEuclidean (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w)‖ ^ 2 =
      ‖w‖ ^ 2 - ∑ j : Fin r, ⟪basisColVec M Ψ j, w⟫_ℝ ^ 2 := by
  have hMsymm : M.IsSymm := by
    have hpos : M.PosDef := Fact.out
    change Mᵀ = M
    simpa using hpos.isHermitian.eq
  have hpyth := hΨ.qNormSq_pythagorean hMsymm (Matrix.ofWeightedEuclidean w) 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  have hproj_norm : qNormSq M (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w) =
      ∑ j : Fin r, ⟪basisColVec M Ψ j, w⟫_ℝ ^ 2 := by
    rw [qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      hΨ.qNormSq_mulVec ((Ψᵀ * M) *ᵥ Matrix.ofWeightedEuclidean w), dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← sq, inner_basisColVec]
  have hlhs : ‖w - Matrix.toWeightedEuclidean
      (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w)‖ ^ 2 =
      qNormSq M (Matrix.ofWeightedEuclidean w -
        Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w) := by
    rw [Matrix.norm_sq_weightedEuclidean_apply, map_sub,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean, qNormSq_def, qInner_def]
  have hw : ‖w‖ ^ 2 = qNormSq M (Matrix.ofWeightedEuclidean w) := by
    rw [Matrix.norm_sq_weightedEuclidean_apply, qNormSq_def, qInner_def]
  linarith

private lemma sum_tail_le_sum_mul_of_antitone {d r : ℕ} (lam α : Fin d → ℝ)
    (hanti : Antitone lam) (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (hr : r ≤ d)
    (hsum : ∑ i : Fin d, α i = (d : ℝ) - (r : ℝ)) :
    ∑ i : Fin d with r ≤ i.val, lam i ≤ ∑ i : Fin d, lam i * α i := by
  by_cases hlt : r < d
  · set t := lam ⟨r, hlt⟩
    let w : Fin d → ℝ := fun i ↦ if r ≤ i.val then 1 else 0
    have hcard : ((Finset.univ.filter fun i : Fin d ↦ r ≤ i.val).card : ℝ) =
        (d : ℝ) - (r : ℝ) := by
      have hcomp : (Finset.univ.filter fun i : Fin d ↦ i.val < r).card = r := by
        have heq : (Finset.univ.filter fun i : Fin d ↦ i.val < r) =
            Finset.univ.image (Fin.castLE hr) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
          rw [← hj]
          exact j.isLt
        rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin d ↦ r ≤ i.val)
      simp only [not_le, Finset.card_fin] at htot
      rw [show (Finset.univ.filter fun i : Fin d ↦ r ≤ i.val).card = d - r by omega,
        Nat.cast_sub hr]
    have hw_sum : ∑ i : Fin d, w i = (d : ℝ) - (r : ℝ) := by
      simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hlhs : ∑ i : Fin d with r ≤ i.val, lam i = ∑ i : Fin d, lam i * w i := by
      simp only [w, mul_ite, mul_one, mul_zero, Finset.sum_filter]
    have hdiff : 0 ≤ ∑ i : Fin d, (lam i - t) * (α i - w i) := Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : r ≤ i.val
      · simp only [w, hi, ↓reduceIte]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hanti (show (⟨r, hlt⟩ : Fin d) ≤ i from hi)))
          (sub_nonpos.mpr (h1 i))
      · simp only [w, hi, ↓reduceIte, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr
          (hanti (show i ≤ (⟨r, hlt⟩ : Fin d) from Nat.le_of_lt (Nat.lt_of_not_ge hi)))) (h0 i)
    have hexp : ∑ i : Fin d, (lam i - t) * (α i - w i) =
        (∑ i : Fin d, lam i * α i - ∑ i : Fin d, lam i * w i) -
          t * (∑ i : Fin d, α i - ∑ i : Fin d, w i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, hsum, hw_sum, sub_self, mul_zero, sub_zero] at hdiff
    rw [hlhs]
    linarith
  · have heq : r = d := Nat.le_antisymm hr (Nat.le_of_not_lt hlt)
    have hα0 : ∀ i : Fin d, α i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h0 j).mp (by rw [hsum, heq, sub_self]) i
        (Finset.mem_univ i)
    have hempty : (Finset.univ.filter fun i : Fin d ↦ r ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      rw [heq]
      exact i.isLt
    simp [hempty, hα0]

/-- Ky Fan / Hilbert--Schmidt optimality of weighted POD: for any `M`-orthonormal rank-`r` basis
`Ψ`, the expected squared `M`-orthogonal projection residual is at least the trailing POD
eigenvalue sum `∑_{r ≤ i} lam i`. -/
theorem weightedPod_kyFan_optimal {X : Type*} [MeasurableSpace X] {d r : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) [Fact M.PosDef] (ν : MeasureTheory.Measure X)
    (u : X → Matrix.WeightedEuclidean M) (uBar : Matrix.WeightedEuclidean M)
    (ϕ : OrthonormalBasis (Fin d) ℝ (Matrix.WeightedEuclidean M)) (lam : Fin d → ℝ)
    (hr : r ≤ d)
    (hint : ∀ i j : Fin d, MeasureTheory.Integrable
      (fun x ↦ Matrix.ofWeightedEuclidean (u x - uBar) i *
        Matrix.ofWeightedEuclidean (u x - uBar) j) ν)
    (heig : IsWeightedPodEigenpair M
      (Matrix.of fun i j ↦ ∫ x, Matrix.ofWeightedEuclidean (u x - uBar) i *
        Matrix.ofWeightedEuclidean (u x - uBar) j ∂ν) ϕ lam)
    (hanti : Antitone lam)
    {Ψ : Matrix (Fin d) (Fin r) ℝ} (hΨ : Matrix.IsQOrthonormal M Ψ) :
    ∑ i : Fin d with r ≤ i.val, lam i ≤
      ∫ x, ‖(u x - uBar) - Matrix.toWeightedEuclidean
        (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean (u x - uBar))‖ ^ 2 ∂ν := by
  let Q : Matrix.WeightedEuclidean M →ₗ[ℝ] Matrix.WeightedEuclidean M :=
    LinearMap.id - (Matrix.toWeightedEuclidean.toLinearMap.comp
      ((Matrix.mulVecLin (Matrix.qOrthProj M Ψ)).comp Matrix.ofWeightedEuclidean.toLinearMap))
  have hQ_apply : ∀ w, Q w = w -
      Matrix.toWeightedEuclidean (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w) :=
    fun _ ↦ rfl
  have hexpand : ∀ w : Matrix.WeightedEuclidean M,
      ‖w - Matrix.toWeightedEuclidean (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean w)‖ ^ 2 =
        ∑ i : Fin d, ∑ k : Fin d,
          (⟪ϕ i, w⟫_ℝ * ⟪ϕ k, w⟫_ℝ) * ⟪Q (ϕ i), Q (ϕ k)⟫_ℝ := fun w ↦ by
    have hQw : Q w = ∑ i : Fin d, ⟪ϕ i, w⟫_ℝ • Q (ϕ i) := by
      conv_lhs => rw [← ϕ.sum_repr' w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul Q _ _
    rw [← hQ_apply, ← real_inner_self_eq_norm_sq, hQw, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hint_err :
      ∫ x, ‖(u x - uBar) - Matrix.toWeightedEuclidean
          (Matrix.qOrthProj M Ψ *ᵥ Matrix.ofWeightedEuclidean (u x - uBar))‖ ^ 2 ∂ν =
        ∑ i : Fin d, lam i * ‖Q (ϕ i)‖ ^ 2 := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_inner_mul_inner M ν u uBar hint (ϕ i) (ϕ k)).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_inner_mul_inner M ν u uBar hint (ϕ i) (ϕ k)).mul_const _]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [integral_mul_const, integral_inner_mul_inner_eq_cov M ν u uBar hint (ϕ i) (ϕ k),
        Matrix.mul_assoc M, ← Matrix.mulVec_mulVec, heig k, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul, ← Matrix.inner_weightedEuclidean_apply, ϕ.orthonormal.2 hki.symm, mul_zero,
        zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
    rw [integral_mul_const, real_inner_self_eq_norm_sq,
      integral_inner_mul_inner_eq_cov M ν u uBar hint (ϕ i) (ϕ i),
      Matrix.mul_assoc M, ← Matrix.mulVec_mulVec, heig i, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, ← Matrix.inner_weightedEuclidean_apply, real_inner_self_eq_norm_sq,
      ϕ.orthonormal.1 i, one_pow, mul_one]
  have hcol_norm : ∀ j : Fin r, ‖basisColVec M Ψ j‖ ^ 2 = 1 := fun j ↦ by
    rw [Matrix.norm_sq_weightedEuclidean_apply, basisColVec,
      Matrix.ofWeightedEuclidean_toWeightedEuclidean]
    have hgram := congrFun (congrFun ((isQOrthonormal_def M Ψ).mp hΨ) j) j
    rw [Matrix.mul_assoc] at hgram
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      ↓reduceIte, dotProduct, Matrix.mulVec] using hgram
  have hsum_proj : ∑ i : Fin d, ∑ j : Fin r, ⟪basisColVec M Ψ j, ϕ i⟫_ℝ ^ 2 = (r : ℝ) := by
    have hcomm : ∀ i j, ⟪basisColVec M Ψ j, ϕ i⟫_ℝ ^ 2 = ⟪ϕ i, basisColVec M Ψ j⟫_ℝ ^ 2 :=
      fun i j ↦ by rw [real_inner_comm]
    simp_rw [hcomm]
    rw [Finset.sum_comm]
    simp_rw [ϕ.sum_sq_inner_right, hcol_norm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hint_err]
  refine sum_tail_le_sum_mul_of_antitone lam (fun i ↦ ‖Q (ϕ i)‖ ^ 2) hanti
    (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hr ?_
  · rw [hQ_apply, norm_sub_qOrthProj_sq_of_isQOrthonormal M hΨ (ϕ i), ϕ.orthonormal.1 i, one_pow]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ⟪basisColVec M Ψ j, ϕ i⟫_ℝ]
  · have hstep : ∀ i : Fin d,
        ‖Q (ϕ i)‖ ^ 2 = 1 - ∑ j : Fin r, ⟪basisColVec M Ψ j, ϕ i⟫_ℝ ^ 2 := fun i ↦ by
      rw [hQ_apply, norm_sub_qOrthProj_sq_of_isQOrthonormal M hΨ (ϕ i), ϕ.orthonormal.1 i, one_pow]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hsum_proj]

/-! ### 5. Weighted Snapshot POD via Singular Value Decomposition of $M^{1/2} U$ -/

/-- Any compact SVD `D` of the weighted snapshot matrix `CFC.sqrt M * U` yields an
`M`-orthonormal matrix `hM.invSqrt * D.U` whose columns are eigenvectors of `U * Uᵀ * M` with
eigenvalues `D.s j ^ 2`. -/
theorem weightedSnapshotPod_of_compactSVD {d N r : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {U : Matrix (Fin d) (Fin N) ℝ} {D : CompactSVD d N r}
    (hD : D.IsCompactSVD (CFC.sqrt M * U)) :
    IsQOrthonormal M (hM.invSqrt * D.U) ∧
      ∀ j : Fin r,
        (U * Uᵀ * M) *ᵥ (fun i ↦ (hM.invSqrt * D.U) i j) =
          (D.s j ^ 2) • (fun i ↦ (hM.invSqrt * D.U) i j) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [isQOrthonormal_def, Matrix.transpose_mul, hM.isSymm_invSqrt.eq]
    calc D.Uᵀ * hM.invSqrt * M * (hM.invSqrt * D.U)
        = D.Uᵀ * (hM.invSqrt * M * hM.invSqrt) * D.U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hM.invSqrt_mul_self_mul_invSqrt, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hD.1]
  · have hcol : (fun i ↦ (hM.invSqrt * D.U) i j) = hM.invSqrt *ᵥ (fun i ↦ D.U i j) := by
      ext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hmat : (U * Uᵀ * M) * hM.invSqrt =
        hM.invSqrt * ((CFC.sqrt M * U) * (CFC.sqrt M * U)ᵀ) := by
      rw [invSqrt_mul_symm_cov hM (U * Uᵀ), Matrix.transpose_mul, sqrt_transpose_eq M]
      simp only [Matrix.mul_assoc]
    rw [hcol, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
      hD.mul_transpose_mulVec_col_U j, Matrix.mulVec_smul]

/-- Existence of an ordered `M`-orthonormal snapshot POD basis `Φ` and nonincreasing nonnegative
singular values `σ` from the canonical thin SVD of `CFC.sqrt M * U`. -/
theorem exists_weightedSnapshotPod_svd {d N : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (U : Matrix (Fin d) (Fin N) ℝ) :
    ∃ (Φ : Matrix (Fin d) (Fin (min d N)) ℝ) (σ : Fin (min d N) → ℝ),
      Antitone σ ∧ (∀ j, 0 ≤ σ j) ∧ IsQOrthonormal M Φ ∧
        ∀ j : Fin (min d N),
          (U * Uᵀ * M) *ᵥ (fun i ↦ Φ i j) = (σ j ^ 2) • (fun i ↦ Φ i j) := by
  let D := Matrix.canonicalThinSVD (CFC.sqrt M * U)
  have hD : D.IsOrderedThinSVD (CFC.sqrt M * U) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD (CFC.sqrt M * U)
  obtain ⟨hΦ, heig⟩ := weightedSnapshotPod_of_compactSVD hM hD.1
  exact ⟨hM.invSqrt * D.U, D.s, hD.2, hD.1.2.2.1, hΦ, heig⟩

end Matrix
