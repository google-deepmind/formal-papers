module

public import PaperLib.Statistics.Whitening.Procedures

/-!
# Compression Majorization Optimality of PCA and PCA-cor Whitening

Prefix-sum compression majorization optimality of PCA whitening via cross-covariance squared row
sums $h_1(Q_1) = \mathrm{diag}(Q_1 \Sigma Q_1^T)$, scale-invariant compression optimality of
PCA-cor whitening via cross-correlation squared row sums $h_2(Q_2) = \mathrm{diag}(Q_2 P Q_2^T)$,
uniqueness of the sorted eigenvalue profile, and sign-diagonal uniqueness characterizations under
strictly decreasing eigenvalues.

## Main declarations

- `Matrix.pcaCompVec` and `Matrix.pcaCorrCompVec`: row-sum compression profiles
  $h_1(Q_1)_i = (Q_1 \Sigma Q_1^T)_{ii} = \sum_j \Phi_{ij}^2$ and
  $h_2(Q_2)_i = (Q_2 P Q_2^T)_{ii} = \sum_j \Psi_{ij}^2$, with trace-conservation laws
  $\sum_i h_1(Q_1)_i = \mathrm{tr}(\Sigma)$ and $\sum_i h_2(Q_2)_i = d$.
- `Matrix.IsSortedEigenDecomp.pcaCompVec_prefix_sum_le`,
  `Matrix.IsSortedEigenDecomp.lam_unique`, and
  `Matrix.PosDef.pcaWhiten_compression_optimal`: $W^{\mathrm{PCA}}$ achieves the unique antitone
  eigenvalue profile $\lambda$, simultaneously maximizing every Ky Fan prefix sum
  $\sum_{i < k} h_1(Q_1)_i \le \sum_{i < k} \lambda_i$ ($k \le d$) and $\max_i h_1(Q_1)_i \le
  \lambda_0$.
- `Matrix.PosDef.pcaCorrWhiten_compression_optimal`: $W^{\mathrm{PCA\text{-}cor}}$ achieves the
  antitone correlation eigenvalue profile $\theta$, maximizing all prefix sums
  $\sum_{i < k} h_2(Q_2)_i \le \sum_{i < k} \theta_i$ and $\max_i h_2(Q_2)_i \le \theta_0$.
- `Matrix.IsSortedEigenDecomp.pcaCompVec_eq_iff_exists_sign_diag` and
  `Matrix.PosDef.pcaCorrCompVec_eq_iff_exists_sign_diag`: `StrictAnti` uniqueness up to row signs
  $Q_1 = \mathrm{diag}(\pm 1) U^T$ ($Q_2 = \mathrm{diag}(\pm 1) G^T$).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Matrix

section CompressionVectors

/-- Cross-covariance row-sum compression vector `h₁(Q₁) = diag(Q₁ * S * Q₁ᵀ)`. -/
def pcaCompVec {ι : Type*} [Fintype ι] (S Q₁ : Matrix ι ι ℝ) : ι → ℝ :=
  (Q₁ * S * Q₁ᵀ).diag

theorem pcaCompVec_def {ι : Type*} [Fintype ι] (S Q₁ : Matrix ι ι ℝ) :
    pcaCompVec S Q₁ = (Q₁ * S * Q₁ᵀ).diag :=
  rfl

@[simp, grind =]
theorem pcaCompVec_apply {ι : Type*} [Fintype ι] (S Q₁ : Matrix ι ι ℝ) (i : ι) :
    pcaCompVec S Q₁ i = (Q₁ * S * Q₁ᵀ) i i :=
  rfl

/-- Identity `(Φ * Φᵀ)_{ii} = ∑_j Φ_{ij}^2 = pcaCompVec S (whitenRotCov S W) i`. -/
theorem PosDef.pcaCompVec_whitenRotCov {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (W : Matrix ι ι ℝ) (i : ι) :
    pcaCompVec S (whitenRotCov S W) i = ∑ j, (whitenCrossCov S W i j) ^ 2 := by
  have hΦΦt : whitenCrossCov S W * (whitenCrossCov S W)ᵀ =
      whitenRotCov S W * S * (whitenRotCov S W)ᵀ := by
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt W]
    have hsym : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
    calc (whitenRotCov S W * covSqrt S) * (whitenRotCov S W * covSqrt S)ᵀ
      _ = whitenRotCov S W * (covSqrt S * covSqrt S) * (whitenRotCov S W)ᵀ := by
        simp [transpose_mul, hsym, Matrix.mul_assoc]
      _ = whitenRotCov S W * S * (whitenRotCov S W)ᵀ := by rw [hS.posSemidef.covSqrt_mul_self]
  have hdiag := congrArg (fun M ↦ M i i) hΦΦt.symm
  simpa [pcaCompVec, Matrix.mul_apply, transpose_apply, sq] using hdiag

/-- Total compression sum conservation `∑ i, pcaCompVec S Q₁ i = tr(S)` for orthogonal `Q₁`. -/
theorem sum_pcaCompVec_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₁ : Matrix ι ι ℝ} (hQ₁ : Q₁ ∈ orthogonalGroup ι ℝ) :
    ∑ i, pcaCompVec S Q₁ i = S.trace := by
  have hQtQ : Q₁ᵀ * Q₁ = 1 := by rwa [mem_orthogonalGroup_iff'] at hQ₁
  calc ∑ i, (Q₁ * S * Q₁ᵀ) i i
    _ = (Q₁ * S * Q₁ᵀ).trace := rfl
    _ = ((Q₁ᵀ * Q₁) * S).trace := by
      rw [Matrix.trace_mul_comm (Q₁ * S) Q₁ᵀ, Matrix.mul_assoc]
    _ = S.trace := by rw [hQtQ, one_mul]

/-- Cross-correlation row-sum compression vector `h₂(Q₂) = diag(Q₂ * P * Q₂ᵀ)`. -/
noncomputable def pcaCorrCompVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q₂ : Matrix ι ι ℝ) : ι → ℝ :=
  pcaCompVec (covToCorr S) Q₂

theorem pcaCorrCompVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q₂ : Matrix ι ι ℝ) :
    pcaCorrCompVec S Q₂ = pcaCompVec (covToCorr S) Q₂ :=
  rfl

@[simp, grind =]
theorem pcaCorrCompVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Q₂ : Matrix ι ι ℝ) (i : ι) :
    pcaCorrCompVec S Q₂ i = (Q₂ * covToCorr S * Q₂ᵀ) i i :=
  rfl

/-- Identity `(Ψ * Ψᵀ)_{ii} = ∑_j Ψ_{ij}^2 = pcaCorrCompVec S (whitenRotCorr S W) i`. -/
theorem PosDef.pcaCorrCompVec_whitenRotCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (W : Matrix ι ι ℝ) (i : ι) :
    pcaCorrCompVec S (whitenRotCorr S W) i = ∑ j, (whitenCrossCorr S W i j) ^ 2 := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  have hΨΨt : whitenCrossCorr S W * (whitenCrossCorr S W)ᵀ =
      whitenRotCorr S W * covToCorr S * (whitenRotCorr S W)ᵀ := by
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr W]
    have hsym : (covSqrt (covToCorr S))ᵀ = covSqrt (covToCorr S) := isSymm_covSqrt _
    calc (whitenRotCorr S W * covSqrt (covToCorr S)) *
          (whitenRotCorr S W * covSqrt (covToCorr S))ᵀ
      _ = whitenRotCorr S W * (covSqrt (covToCorr S) * covSqrt (covToCorr S)) *
          (whitenRotCorr S W)ᵀ := by simp [transpose_mul, hsym, Matrix.mul_assoc]
      _ = whitenRotCorr S W * covToCorr S * (whitenRotCorr S W)ᵀ := by
        rw [hP.posSemidef.covSqrt_mul_self]
  have hdiag := congrArg (fun M ↦ M i i) hΨΨt.symm
  simpa [pcaCorrCompVec, pcaCompVec, Matrix.mul_apply, transpose_apply, sq] using hdiag

/-- Total sum of correlation compression components equals `Fintype.card ι`. -/
theorem PosDef.sum_pcaCorrCompVec_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Q₂ : Matrix ι ι ℝ} (hS : S.PosDef) (hQ₂ : Q₂ ∈ orthogonalGroup ι ℝ) :
    ∑ i, pcaCorrCompVec S Q₂ i = Fintype.card ι := by
  rw [pcaCorrCompVec, sum_pcaCompVec_eq_trace hQ₂]
  simp only [Matrix.trace, Matrix.diag_apply, hS.covToCorr_apply_same, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Expansion `h₁(Q₁)_i = ∑_j λ_j D_{ij}^2` where `D = Q₁ * U`. -/
theorem pcaCompVec_eq_sum_eigenvalues_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S U Q₁ : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (i : ι) :
    pcaCompVec S Q₁ i = ∑ j, lam j * ((Q₁ * U) i j) ^ 2 := by
  have hmat : Q₁ * S * Q₁ᵀ = (Q₁ * U) * Matrix.diagonal lam * (Q₁ * U)ᵀ := by
    rw [hdecomp]
    simp [transpose_mul, Matrix.mul_assoc]
  rw [pcaCompVec_apply, hmat, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `pcaCompVec S` at the transposed eigenmatrix `Uᵀ` recovers `lam`. -/
theorem IsSortedEigenDecomp.pcaCompVec_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {S U : Matrix ι ι ℝ} {lam : ι → ℝ} (heig : IsSortedEigenDecomp S lam U) :
    pcaCompVec S Uᵀ = lam := by
  ext i
  have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [mem_orthogonalGroup_iff'] at h
  rw [pcaCompVec_eq_sum_eigenvalues_mul_sq heig.2.2 i, hUtU]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end CompressionVectors

section MajorizationOptimality

/-- **Ky Fan / Schur prefix-sum majorization**: for any sorted eigendecomposition
`IsSortedEigenDecomp S lam U` on `Fin d`, any `Q₁ ∈ orthogonalGroup (Fin d) ℝ`, and any `k ≤ d`,
the cumulative compression in the first `k` coordinates is bounded by `∑_{i < k} lam i`. -/
theorem IsSortedEigenDecomp.pcaCompVec_prefix_sum_le {d : ℕ}
    {S U Q₁ : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hQ₁ : Q₁ ∈ orthogonalGroup (Fin d) ℝ)
    {k : ℕ} (hk : k ≤ d) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), pcaCompVec S Q₁ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), lam i := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  let Fk : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.val < k)
  let idx : Fin d := ⟨k - 1, by omega⟩
  let c : ℝ := lam idx
  let D : Matrix (Fin d) (Fin d) ℝ := Q₁ * U
  have hD : D ∈ orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hQ₁ heig.1
  have hDrow : ∀ i, ∑ j, (D i j) ^ 2 = 1 := fun i ↦ by
    have hDDt : D * Dᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hD
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M i i) hDDt
  have hDcol : ∀ j, ∑ i, (D i j) ^ 2 = 1 := fun j ↦ by
    have hDtD : Dᵀ * D = 1 := by rwa [mem_orthogonalGroup_iff'] at hD
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M j j) hDtD
  have hshift_lhs : (∑ i ∈ Fk, pcaCompVec S Q₁ i) - (Fk.card : ℝ) * c =
      ∑ j, (lam j - c) * (∑ i ∈ Fk, (D i j) ^ 2) := by
    have hcard : (Fk.card : ℝ) * c = ∑ i ∈ Fk, ∑ j, c * (D i j) ^ 2 := by
      have h1 : ∀ i ∈ Fk, ∑ j, c * (D i j) ^ 2 = c := fun i _ ↦ by
        rw [← Finset.mul_sum, hDrow i, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ Fk, (pcaCompVec S Q₁ i - ∑ j, c * (D i j) ^ 2) =
        ∑ i ∈ Fk, ∑ j, (lam j - c) * (D i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pcaCompVec_eq_sum_eigenvalues_mul_sq heig.2.2 i, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Fk _ _).symm
  have hterm_le : ∀ j : Fin d,
      (lam j - c) * (∑ i ∈ Fk, (D i j) ^ 2) ≤ if j ∈ Fk then lam j - c else 0 := by
    intro j
    have hsub_nn : 0 ≤ ∑ i ∈ Fk, (D i j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsub_le1 : ∑ i ∈ Fk, (D i j) ^ 2 ≤ 1 := by
      rw [← hDcol j]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    by_cases hj : j ∈ Fk
    · simp only [hj, ↓reduceIte]
      have hjlt : j.val < k := (Finset.mem_filter.mp hj).2
      have hjle : j ≤ idx := Fin.mk_le_mk.mpr (by omega)
      have hdiff_nn : 0 ≤ lam j - c := sub_nonneg.mpr (heig.2.1 hjle)
      nlinarith
    · simp only [hj, ↓reduceIte]
      have hjge : ¬ j.val < k := fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hidx_le : idx ≤ j := Fin.mk_le_mk.mpr (by omega)
      have hdiff_np : lam j - c ≤ 0 := sub_nonpos.mpr (heig.2.1 hidx_le)
      exact mul_nonpos_of_nonpos_of_nonneg hdiff_np hsub_nn
  have hsum_le : ∑ j, (lam j - c) * (∑ i ∈ Fk, (D i j) ^ 2) ≤
      (∑ j ∈ Fk, lam j) - (Fk.card : ℝ) * c := by
    calc ∑ j, (lam j - c) * (∑ i ∈ Fk, (D i j) ^ 2)
      _ ≤ ∑ j, (if j ∈ Fk then lam j - c else 0) := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ∑ j ∈ Fk, (lam j - c) := by simp
      _ = (∑ j ∈ Fk, lam j) - (Fk.card : ℝ) * c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Uniqueness of the sorted eigenvalue profile: any two sorted orthogonal eigendecompositions of
the same matrix `S : Matrix (Fin d) (Fin d) ℝ` have identical eigenvalue vectors `lam₁ = lam₂`. -/
theorem IsSortedEigenDecomp.lam_unique {d : ℕ} {S U₁ U₂ : Matrix (Fin d) (Fin d) ℝ}
    {lam₁ lam₂ : Fin d → ℝ}
    (heig₁ : IsSortedEigenDecomp S lam₁ U₁) (heig₂ : IsSortedEigenDecomp S lam₂ U₂) :
    lam₁ = lam₂ := by
  have hU₁t : U₁ᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    have hUtU : U₁ᵀ * U₁ = 1 := by have h := heig₁.1; rwa [mem_orthogonalGroup_iff'] at h
    rwa [mem_orthogonalGroup_iff, transpose_transpose]
  have hU₂t : U₂ᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    have hUtU : U₂ᵀ * U₂ = 1 := by have h := heig₂.1; rwa [mem_orthogonalGroup_iff'] at h
    rwa [mem_orthogonalGroup_iff, transpose_transpose]
  have hpref : ∀ k ≤ d,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), lam₁ i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), lam₂ i := by
    intro k hk
    have h12 := heig₂.pcaCompVec_prefix_sum_le hU₁t hk
    have h21 := heig₁.pcaCompVec_prefix_sum_le hU₂t hk
    rw [heig₁.pcaCompVec_transpose] at h12
    rw [heig₂.pcaCompVec_transpose] at h21
    linarith
  ext ⟨m, hm⟩
  have hm0 := hpref m (by omega)
  have hsplit : ∀ f : Fin d → ℝ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1), f i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), f i) + f ⟨m, hm⟩ := by
    intro f
    have hset : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
        insert (⟨m, hm⟩ : Fin d) (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m, hm⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by simp
    rw [hset, Finset.sum_insert hnotmem, add_comm]
  have eq1 := hpref (m + 1) (by omega)
  rw [hsplit lam₁, hsplit lam₂, hm0] at eq1
  linarith

/-- Single-component maximum compression bound: for every `Q₁ ∈ O(d)` and `i : Fin d`,
`pcaCompVec S Q₁ i ≤ lam ⟨0, hd⟩`. -/
theorem IsSortedEigenDecomp.pcaCompVec_le_first {d : ℕ} (hd : 0 < d)
    {S U Q₁ : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hQ₁ : Q₁ ∈ orthogonalGroup (Fin d) ℝ) (i : Fin d) :
    pcaCompVec S Q₁ i ≤ lam ⟨0, hd⟩ := by
  let D := Q₁ * U
  have hD : D ∈ orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hQ₁ heig.1
  have hDrow : ∑ j, (D i j) ^ 2 = 1 := by
    have hDDt : D * Dᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hD
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M i i) hDDt
  rw [pcaCompVec_eq_sum_eigenvalues_mul_sq heig.2.2 i]
  calc ∑ j, lam j * (D i j) ^ 2
    _ ≤ ∑ j, lam ⟨0, hd⟩ * (D i j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (heig.2.1 (Fin.mk_le_mk.mpr (Nat.zero_le j.val)))
          (sq_nonneg _)
    _ = lam ⟨0, hd⟩ := by rw [← Finset.mul_sum, hDrow, mul_one]

/-- PCA whitening compression optimality: for positive-definite `S` with sorted
eigendecomposition `IsSortedEigenDecomp S lam U`, `W^{PCA} = pcaWhiten lam U` produces the
monotonically decreasing compression profile `lam` and dominates every whitening matrix `W` of `S`
in all Ky Fan prefix sums `∑_{i < k} ∑_j Φ_{ij}^2`. -/
theorem PosDef.pcaWhiten_compression_optimal {d : ℕ}
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) :
    IsWhiteningMatrix S (pcaWhiten lam U) ∧
    pcaCompVec S (whitenRotCov S (pcaWhiten lam U)) = lam ∧
    Antitone (pcaCompVec S (whitenRotCov S (pcaWhiten lam U))) ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ, IsWhiteningMatrix S W → ∀ k ≤ d,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), pcaCompVec S (whitenRotCov S W) i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          pcaCompVec S (whitenRotCov S (pcaWhiten lam U)) i := by
  let Wpca := pcaWhiten lam U
  have htab := hS.pcaWhiten_spec heig
  have hvec : pcaCompVec S (whitenRotCov S Wpca) = lam := by
    rw [htab.2.2.2.2.1, heig.pcaCompVec_transpose]
  refine ⟨htab.1, hvec, hvec.symm ▸ heig.2.1, fun W hW k hk ↦ ?_⟩
  rw [hvec]
  exact heig.pcaCompVec_prefix_sum_le (hS.whitenRotCov_mem_orthogonalGroup hW) hk

/-- PCA-cor whitening scale-invariant compression optimality: for
positive-definite `S` with sorted correlation eigendecomposition
`IsSortedEigenDecomp (covToCorr S) theta G`, `W^{PCA-cor} = pcaCorrWhiten S theta G` produces the
monotonically decreasing compression profile `theta` and dominates every whitening matrix `W` of `S`
in all Ky Fan prefix sums `∑_{i < k} ∑_j Ψ_{ij}^2`. -/
theorem PosDef.pcaCorrWhiten_compression_optimal {d : ℕ}
    {S G : Matrix (Fin d) (Fin d) ℝ} {theta : Fin d → ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp (covToCorr S) theta G) :
    IsWhiteningMatrix S (pcaCorrWhiten S theta G) ∧
    pcaCorrCompVec S (whitenRotCorr S (pcaCorrWhiten S theta G)) = theta ∧
    Antitone (pcaCorrCompVec S (whitenRotCorr S (pcaCorrWhiten S theta G))) ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ, IsWhiteningMatrix S W → ∀ k ≤ d,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          pcaCorrCompVec S (whitenRotCorr S W) i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
          pcaCorrCompVec S (whitenRotCorr S (pcaCorrWhiten S theta G)) i := by
  let Wpcacor := pcaCorrWhiten S theta G
  have htab := hS.pcaCorrWhiten_spec heig
  have hvec : pcaCorrCompVec S (whitenRotCorr S Wpcacor) = theta := by
    rw [pcaCorrCompVec, htab.2.2.2.2.2, heig.pcaCompVec_transpose]
  refine ⟨htab.1, hvec, hvec.symm ▸ heig.2.1, fun W hW k hk ↦ ?_⟩
  rw [hvec, pcaCorrCompVec]
  exact heig.pcaCompVec_prefix_sum_le (hS.whitenRotCorr_mem_orthogonalGroup hW) hk

end MajorizationOptimality

section SignDiagonalUniqueness

private lemma orthogonal_isDiag_of_strictAnti_weighted_sq_eq {d : ℕ}
    {D : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hD : D ∈ orthogonalGroup (Fin d) ℝ) (hstrict : StrictAnti lam)
    (heq : ∀ i : Fin d, ∑ j, lam j * (D i j) ^ 2 = lam i) :
    (∀ i j : Fin d, i ≠ j → D i j = 0) ∧ (∀ i : Fin d, D i i = 1 ∨ D i i = -1) := by
  have hDrow : ∀ i, ∑ j, (D i j) ^ 2 = 1 := fun i ↦ by
    have hDDt : D * Dᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hD
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M i i) hDDt
  have hDcol : ∀ j, ∑ i, (D i j) ^ 2 = 1 := fun j ↦ by
    have hDtD : Dᵀ * D = 1 := by rwa [mem_orthogonalGroup_iff'] at hD
    simpa [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun M ↦ M j j) hDtD
  have hrc : ∀ m : ℕ, ∀ hm : m < d,
      (∀ j : Fin d, j ≠ ⟨m, hm⟩ → D ⟨m, hm⟩ j = 0) ∧
      (∀ k : Fin d, k ≠ ⟨m, hm⟩ → D k ⟨m, hm⟩ = 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      let i : Fin d := ⟨m, hm⟩
      have hprev : ∀ j : Fin d, j.val < m → D i j = 0 := fun j hjm ↦
        (ih j.val hjm j.isLt).2 i (by intro h; exact hjm.ne (congrArg Fin.val h).symm)
      have hsum0 : ∑ j, (lam i - lam j) * (D i j) ^ 2 = 0 := by
        have h1 : ∑ j, (lam i - lam j) * (D i j) ^ 2 =
            lam i * (∑ j, (D i j) ^ 2) - ∑ j, lam j * (D i j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, hDrow i, mul_one, heq i, sub_self]
      have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ (lam i - lam j) * (D i j) ^ 2 := by
        intro j _
        rcases lt_trichotomy j.val m with hlt | heqm | hgt
        · rw [hprev j hlt]; simp
        · have hij : j = i := Fin.ext heqm
          rw [hij]; simp
        · have hij : i < j := Fin.mk_lt_mk.mpr hgt
          exact mul_nonneg (sub_nonneg.mpr (hstrict hij).le) (sq_nonneg _)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
      have hrow0 : ∀ j : Fin d, j ≠ i → D i j = 0 := by
        intro j hji
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · exact hprev j hlt
        · have hij : i < j := Fin.mk_lt_mk.mpr hgt
          have h0 := hall0 j (Finset.mem_univ j)
          have hpos : 0 < lam i - lam j := sub_pos.mpr (hstrict hij)
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact absurd h1 hpos.ne'
          · exact sq_eq_zero_iff.mp h2
      have hdii_sq : (D i i) ^ 2 = 1 := by
        have h := hDrow i
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hrow0 j hji, zero_pow two_ne_zero])
          (by simp)] at h
        exact h
      have hcol0 : ∀ k : Fin d, k ≠ i → D k i = 0 := by
        intro k hki
        have hsplit := Finset.add_sum_erase Finset.univ (fun r ↦ (D r i) ^ 2) (Finset.mem_univ i)
        rw [hDcol i, hdii_sq] at hsplit
        have herase : ∑ r ∈ Finset.univ.erase i, (D r i) ^ 2 = 0 := by linarith
        have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        exact sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase k hk_mem)
      exact ⟨hrow0, hcol0⟩
  refine ⟨fun i j hij ↦ (hrc i.val i.isLt).1 j hij.symm, fun i ↦ ?_⟩
  have h := hDrow i
  rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [(hrc i.val i.isLt).1 j hji, zero_pow two_ne_zero])
    (by simp)] at h
  exact sq_eq_one_iff.mp h

/-- Sharp `StrictAnti` compression uniqueness for PCA whitening: under
`StrictAnti lam`,
an orthogonal matrix `Q₁ ∈ O(d)` achieves `pcaCompVec S Q₁ = lam` (equivalently attains all Ky Fan
prefix sums) if and only if `Q₁ = diag(s) * Uᵀ` for a sign vector `s` with `s i ∈ {1, -1}`. -/
theorem IsSortedEigenDecomp.pcaCompVec_eq_iff_exists_sign_diag {d : ℕ}
    {S U Q₁ : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hstrict : StrictAnti lam)
    (hQ₁ : Q₁ ∈ orthogonalGroup (Fin d) ℝ) :
    pcaCompVec S Q₁ = lam ↔
      ∃ s : Fin d → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Q₁ = Matrix.diagonal s * Uᵀ := by
  constructor
  · intro heq
    let D := Q₁ * U
    have hD : D ∈ orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hQ₁ heig.1
    have hsum : ∀ i, ∑ j, lam j * (D i j) ^ 2 = lam i := fun i ↦ by
      rw [← pcaCompVec_eq_sum_eigenvalues_mul_sq heig.2.2 i, heq]
    rcases orthogonal_isDiag_of_strictAnti_weighted_sq_eq hD hstrict hsum with ⟨hoff, hdiag⟩
    have hDeq : D = Matrix.diagonal D.diag := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hoff i j hij]
    have hUUt : U * Uᵀ = 1 := by have h := heig.1; rwa [mem_orthogonalGroup_iff] at h
    refine ⟨D.diag, hdiag, ?_⟩
    calc Q₁
      _ = Q₁ * (U * Uᵀ) := by rw [hUUt, mul_one]
      _ = D * Uᵀ := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal D.diag * Uᵀ := congrArg (· * Uᵀ) hDeq
  · rintro ⟨s, hs, rfl⟩
    ext i
    have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [mem_orthogonalGroup_iff'] at h
    have hs2 : (s i) ^ 2 = 1 := by rcases hs i with h | h <;> simp [h]
    rw [pcaCompVec_eq_sum_eigenvalues_mul_sq heig.2.2 i, Matrix.mul_assoc, hUtU, mul_one]
    rw [Finset.sum_eq_single i]
    · simp [hs2]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp

/-- Sharp `StrictAnti` compression uniqueness for PCA-cor whitening: when
`StrictAnti theta`, `Q₂ ∈ O(d)` achieves `pcaCorrCompVec S Q₂ = theta` if and only if
`Q₂ = diag(s) * Gᵀ` for a sign vector `s` with `s i ∈ {1, -1}`. -/
theorem PosDef.pcaCorrCompVec_eq_iff_exists_sign_diag {d : ℕ}
    {S G Q₂ : Matrix (Fin d) (Fin d) ℝ} {theta : Fin d → ℝ}
    (heig : IsSortedEigenDecomp (covToCorr S) theta G) (hstrict : StrictAnti theta)
    (hQ₂ : Q₂ ∈ orthogonalGroup (Fin d) ℝ) :
    pcaCorrCompVec S Q₂ = theta ↔
      ∃ s : Fin d → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Q₂ = Matrix.diagonal s * Gᵀ :=
  heig.pcaCompVec_eq_iff_exists_sign_diag hstrict hQ₂

end SignDiagonalUniqueness

end Matrix
