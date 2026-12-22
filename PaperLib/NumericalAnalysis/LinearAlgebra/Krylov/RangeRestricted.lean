module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Range-Restricted Krylov Subspaces, Successive QR Shifting, and Spectral Regularization

Algebraic and Euclidean foundations for range-restricted (shifted) Krylov subspace methods,
successive QR shifting of rectangular Arnoldi and bi-Lanczos decompositions, QR singular-value
invariance, SVD inverted-noise / TSVD bias–variance splitting, and Morozov's discrepancy principle:

1. **Shifted Krylov subspaces (`Module.End`)**: equivariance
   `(f.krylovSubspace v m).map (f ^ l) = f.krylovSubspace ((f ^ l) v) m`, range containment,
   nesting in `f.krylovSubspace v (m + l)`, shift composition, and polynomial characterization.
2. **Prefix restriction of rectangular upper-Hessenberg relations (`Matrix`)**: leading-column and
   leading-block prefix matrices `Matrix.prefixCols` and `Matrix.rectPrefix`, prefix restriction for
   any rectangular upper-Hessenberg Krylov relation `A * V.firstCols = V * M`, and specializations
   to `Matrix.IsRectArnoldi` and `Matrix.IsBiLanczosDecomp`.
3. **Successive thin/full QR shifting (`Matrix.IsSuccessiveQRChain`, `Matrix.shiftedBasis`)**:
   unconditional existence via `Matrix.exists_thin_qr_factorization` and
   `Matrix.exists_qr_factorization`, shifted recurrence `A * W^{(s)} = W^{(s+1)} * R^{(s+1)}`,
   inductive power identity `A ^ s * V_{[m]} = W^{(s)} * P_s`, inverse-factor recurrence and
   column-space identification `range(W^{(l)}) = krylovSubspace A (A^l b) m`, and unitary-column
   preservation under Arnoldi.
4. **Reduced least-squares equivalence and QR singular-value invariance**: exact residual
   factorization `A * W^{(l)} y - b = V * Q_full * (R_full y - β Q_fullᴴ e₀)`, exact Euclidean
   least-squares reduction for range-restricted GMRES, exact `qmrPseudoNorm` reduction and
   two-sided Euclidean spectral-norm sandwich for range-restricted QMR, and QR singular-value
   invariance `(toEuclideanLin (Q * R)).singularValues = (toEuclideanLin R).singularValues`.
5. **SVD inverted-noise expansion, TSVD bias–variance splitting, and discrepancy principle**:
   exact SVD formula for `A⁻¹ b = A⁻¹ b_exact + A⁻¹ e`, two-sided inverted-noise amplification
   bounds, rank-`k` TSVD orthogonal bias–variance error decomposition `Matrix.tsvdApprox`, and
   Morozov discrepancy principle bounds (`Matrix.IsDiscrepancyAdmissible`), together with
   concrete `Fin 2` separation witnesses.

## Main declarations

- `Module.End.map_pow_krylovSubspace`, `Module.End.map_krylovSubspace`,
  `Module.End.krylovSubspace_pow_le_range_pow`, `Module.End.krylovSubspace_pow_le_add`,
  `Module.End.map_pow_krylovSubspace_pow`, `Module.End.mem_krylovSubspace_pow_iff_exists_degreeLT`.
- `Matrix.prefixCols`, `Matrix.rectPrefix`, `Matrix.IsRectUpperHessenberg.mul_prefixCols_eq`,
  `Matrix.IsRectArnoldi.prefix`, `Matrix.IsBiLanczosDecomp.prefix`.
- `Matrix.IsSuccessiveQRChain`, `Matrix.shiftedBasis`, `Matrix.shiftedBasis_self`,
  `Matrix.exists_isSuccessiveQRChain`,
  `Matrix.IsSuccessiveQRChain.mul_shiftedBasis`, `Matrix.IsSuccessiveQRChain.pow_mul_prefixCols`,
  `Matrix.IsSuccessiveQRChain.shiftedBasis_succ_eq_mul_inv`,
  `Matrix.IsSuccessiveQRChain.range_toEuclideanLin_shiftedBasis`,
  `Matrix.IsSuccessiveQRChain.range_toEuclideanLin_shiftedBasis_eq_krylovSubspace`,
  `Matrix.IsSuccessiveQRChain.isUnitaryCols_shiftedBasis`.
- `Matrix.shiftedResidual_eq`, `Matrix.norm_shiftedResidual_eq_of_isUnitaryCols`,
  `Matrix.forall_norm_shiftedResidual_le_iff_isLeastSquaresSol`,
  `Matrix.qmrPseudoNorm_shiftedResidual_eq_of_isBiorthogonalPair`,
  `Matrix.forall_qmrPseudoNorm_shiftedResidual_le_iff_isLeastSquaresSol`,
  `Matrix.norm_shiftedResidual_sandwich_of_isBiorthogonalPair`,
  `Matrix.singularValues_mul_of_isUnitaryCols`.
- `Matrix.tsvdApprox`, `Matrix.svd_inv_toEuclideanLin_add`, `Matrix.norm_sq_svd_inv_toEuclideanLin`,
  `Matrix.norm_svd_inv_toEuclideanLin_sandwich`, `Matrix.norm_sq_sub_tsvdApprox`,
  `Matrix.IsDiscrepancyAdmissible`,
  `Matrix.IsDiscrepancyAdmissible.of_toEuclideanLin_eq`,
  `Matrix.IsDiscrepancyAdmissible.norm_toEuclideanLin_sub_exact_le`.

## References

* Moshen Hu, Lucas Onisk, *On the Choice of Subspace for the Quasi-minimal Residual Method for
  Linear Inverse Problems*, arXiv:2508.05793 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

/-! ### 1. Shifted (range-restricted) Krylov subspaces -/

namespace Module.End

section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Image equivariance of Krylov subspaces under endomorphism powers:
$f^\ell(\mathcal{K}_m(f, v)) = \mathcal{K}_m(f, f^\ell(v))$. -/
@[simp, grind =]
theorem map_pow_krylovSubspace (f : End R M) (v : M) (m l : ℕ) :
    (f.krylovSubspace v m).map (f ^ l) = f.krylovSubspace ((f ^ l) v) m := by
  rw [krylovSubspace_def, krylovSubspace_def, Submodule.map_span]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(f ^ j) v, ⟨j, hj, rfl⟩, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]

/-- Single-step image equivariance: $f(\mathcal{K}_m(f, v)) = \mathcal{K}_m(f, f(v))$. -/
@[simp, grind =]
theorem map_krylovSubspace (f : End R M) (v : M) (m : ℕ) :
    (f.krylovSubspace v m).map f = f.krylovSubspace (f v) m := by
  simpa using f.map_pow_krylovSubspace v m 1

/-- Range containment: $\mathcal{K}_m(f, f^\ell(v)) \le \mathrm{range}(f^\ell)$. -/
theorem krylovSubspace_pow_le_range_pow (f : End R M) (v : M) (m l : ℕ) :
    f.krylovSubspace ((f ^ l) v) m ≤ LinearMap.range (f ^ l) := by
  rw [← f.map_pow_krylovSubspace v m l]
  rintro x ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

/-- Nesting of shifted Krylov subspaces:
$\mathcal{K}_m(f, f^\ell(v)) \le \mathcal{K}_{m + \ell}(f, v)$. -/
theorem krylovSubspace_pow_le_add (f : End R M) (v : M) (m l : ℕ) :
    f.krylovSubspace ((f ^ l) v) m ≤ f.krylovSubspace v (m + l) := by
  rw [krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  change (f ^ j) ((f ^ l) v) ∈ f.krylovSubspace v (m + l)
  rw [← mul_apply_eq_comp, ← pow_add]
  exact f.pow_apply_mem_krylovSubspace v (Nat.add_lt_add_right hj l)

/-- Shift composition:
$f^{\ell_1}(\mathcal{K}_m(f, f^{\ell_2}(v))) = \mathcal{K}_m(f, f^{\ell_1 + \ell_2}(v))$. -/
theorem map_pow_krylovSubspace_pow (f : End R M) (v : M) (m l₁ l₂ : ℕ) :
    (f.krylovSubspace ((f ^ l₂) v) m).map (f ^ l₁) =
      f.krylovSubspace ((f ^ (l₁ + l₂)) v) m := by
  rw [map_pow_krylovSubspace, ← mul_apply_eq_comp, ← pow_add]

end Semiring

section CommSemiring
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Polynomial characterization of shifted Krylov subspaces over a commutative semiring:
$x \in \mathcal{K}_m(f, f^\ell(v))$ iff $x = (X^\ell q)(f)(v)$ for some $\deg(q) < m$. -/
theorem mem_krylovSubspace_pow_iff_exists_degreeLT {f : End R M} {v x : M} {m l : ℕ} :
    x ∈ f.krylovSubspace ((f ^ l) v) m ↔
      ∃ q ∈ Polynomial.degreeLT R m, aeval f (X ^ l * q) v = x := by
  rw [mem_krylovSubspace_iff_exists_degreeLT]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [map_mul, map_pow, aeval_X, mul_apply_eq_comp]
  have hcomm : Commute (f ^ l) (aeval f q) := by
    simpa [map_pow, aeval_X] using (Commute.all (X ^ l : R[X]) q).map (aeval f)
  have hact : (aeval f q) ((f ^ l) v) = (f ^ l) ((aeval f q) v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm.eq]
  rw [hact]

end CommSemiring

end Module.End

/-! ### 2. Prefix restriction of rectangular upper-Hessenberg relations -/

namespace Matrix

open scoped Matrix InnerProductSpace ComplexOrder

section PrefixBlocks
variable {I R : Type*}

/-- Leading `k`-column prefix of a matrix `V : Matrix I (Fin N) R` for `k ≤ N`. -/
def prefixCols {N k : ℕ} (hk : k ≤ N) (V : Matrix I (Fin N) R) : Matrix I (Fin k) R :=
  Matrix.of fun i j ↦ V i (Fin.castLE hk j)

/-- Definitional expansion of `Matrix.prefixCols`. -/
theorem prefixCols_def {N k : ℕ} (hk : k ≤ N) (V : Matrix I (Fin N) R) :
    V.prefixCols hk = Matrix.of fun i j ↦ V i (Fin.castLE hk j) := rfl

@[simp, grind =]
theorem prefixCols_apply {N k : ℕ} (hk : k ≤ N) (V : Matrix I (Fin N) R) (i : I) (j : Fin k) :
    V.prefixCols hk i j = V i (Fin.castLE hk j) := rfl

/-- Taking all `N` columns of `V : Matrix I (Fin N) R` recovers `V`. -/
@[simp, grind =]
theorem prefixCols_self {N : ℕ} (V : Matrix I (Fin N) R) :
    V.prefixCols (le_refl N) = V := by
  ext i j; simp

/-- Leading `k`-column prefix of `V : Matrix I (Fin (k + 1)) R` equals `V.firstCols`. -/
@[simp, grind =]
theorem prefixCols_eq_firstCols {k : ℕ} (V : Matrix I (Fin (k + 1)) R) :
    V.prefixCols (Nat.le_succ k) = V.firstCols := by
  ext i j
  rw [prefixCols_apply, firstCols_apply]
  congr 1

/-- Nested prefix restriction collapses to the shorter prefix. -/
@[simp, grind =]
theorem prefixCols_prefixCols {N k j : ℕ} (hjk : j ≤ k) (hk : k ≤ N)
    (V : Matrix I (Fin N) R) :
    (V.prefixCols hk).prefixCols hjk = V.prefixCols (hjk.trans hk) := by
  ext i c; simp

/-- Left multiplication commutes with `Matrix.prefixCols`. -/
theorem mul_prefixCols {J : Type*} [Fintype J] [NonUnitalNonAssocSemiring R] {N k : ℕ}
    (hk : k ≤ N) (A : Matrix I J R) (V : Matrix J (Fin N) R) :
    A * V.prefixCols hk = (A * V).prefixCols hk := by
  ext i j; simp [Matrix.mul_apply]

/-- Leading `(k + 1) × k` block prefix of `M : Matrix (Fin (N + 1)) (Fin N) R` for `k ≤ N`. -/
def rectPrefix {N k : ℕ} (hk : k ≤ N) (M : Matrix (Fin (N + 1)) (Fin N) R) :
    Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun r c ↦ M (Fin.castLE (Nat.succ_le_succ hk) r) (Fin.castLE hk c)

/-- Definitional expansion of `Matrix.rectPrefix`. -/
theorem rectPrefix_def {N k : ℕ} (hk : k ≤ N) (M : Matrix (Fin (N + 1)) (Fin N) R) :
    M.rectPrefix hk =
      Matrix.of fun r c ↦ M (Fin.castLE (Nat.succ_le_succ hk) r) (Fin.castLE hk c) := rfl

@[simp, grind =]
theorem rectPrefix_apply {N k : ℕ} (hk : k ≤ N) (M : Matrix (Fin (N + 1)) (Fin N) R)
    (r : Fin (k + 1)) (c : Fin k) :
    M.rectPrefix hk r c = M (Fin.castLE (Nat.succ_le_succ hk) r) (Fin.castLE hk c) := rfl

/-- Full-size `rectPrefix` recovers `M`. -/
@[simp, grind =]
theorem rectPrefix_self {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin N) R) :
    M.rectPrefix (le_refl N) = M := by
  ext r c; simp

end PrefixBlocks

section PrefixHessenberg
variable {I R : Type*} [Fintype I]

/-- Every leading `(k + 1) × k` prefix of a rectangular upper-Hessenberg matrix is rectangular
upper Hessenberg. -/
theorem IsRectUpperHessenberg.rectPrefix [Zero R] {N k : ℕ} (hk : k ≤ N)
    {M : Matrix (Fin (N + 1)) (Fin N) R} (hM : M.IsRectUpperHessenberg) :
    (M.rectPrefix hk).IsRectUpperHessenberg :=
  isRectUpperHessenberg_iff.mpr fun r c hrc ↦
    isRectUpperHessenberg_iff.mp hM (Fin.castLE (Nat.succ_le_succ hk) r) (Fin.castLE hk c)
      (by simpa using hrc)

/-- Every leading `(k + 1) × k` prefix of a rectangular tridiagonal matrix is rectangular
tridiagonal. -/
theorem IsRectTridiagonal.rectPrefix [Zero R] {N k : ℕ} (hk : k ≤ N)
    {T : Matrix (Fin (N + 1)) (Fin N) R} (hT : T.IsRectTridiagonal) :
    (T.rectPrefix hk).IsRectTridiagonal :=
  isRectTridiagonal_iff.mpr fun r c hrc ↦
    isRectTridiagonal_iff.mp hT (Fin.castLE (Nat.succ_le_succ hk) r) (Fin.castLE hk c)
      (by simpa using hrc)

/-- **Prefix restriction for rectangular upper-Hessenberg Krylov relations**: if
`A * V.firstCols = V * M` with `M.IsRectUpperHessenberg`, then every leading `k ≤ N` satisfies
`A * V_{[k]} = V_{[k+1]} * M_{[k+1, k]}`. -/
theorem IsRectUpperHessenberg.mul_prefixCols_eq [Semiring R] {N k : ℕ} (hk : k ≤ N)
    {A : Matrix I I R} {V : Matrix I (Fin (N + 1)) R}
    {M : Matrix (Fin (N + 1)) (Fin N) R}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M) :
    A * V.prefixCols (hk.trans (Nat.le_succ N)) =
      V.prefixCols (Nat.succ_le_succ hk) * M.rectPrefix hk := by
  ext i c
  have hcol := congr_fun (congr_fun hAV i) (Fin.castLE hk c)
  rw [Matrix.mul_apply, Matrix.mul_apply] at hcol ⊢
  have hleft : ∑ x : I, A i x * V.prefixCols (hk.trans (Nat.le_succ N)) x c =
      ∑ x : I, A i x * V.firstCols x (Fin.castLE hk c) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [prefixCols_apply, firstCols_apply]
    congr 1
  rw [hleft, hcol]
  symm
  have hsub : Finset.univ.image (Fin.castLE (Nat.succ_le_succ hk)) ⊆
      (Finset.univ : Finset (Fin (N + 1))) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective (Nat.succ_le_succ hk) hab]
    exact Finset.sum_congr rfl fun r _ ↦ by simp
  · intro r _ hr
    have hr_gt : k < (r : ℕ) := by
      by_contra hle
      exact hr (Finset.mem_image.mpr
        ⟨⟨r, Nat.lt_succ_of_le (Nat.le_of_not_lt hle)⟩, Finset.mem_univ _, rfl⟩)
    have hM0 : M r (Fin.castLE hk c) = 0 :=
      isRectUpperHessenberg_iff.mp hM r (Fin.castLE hk c) (by simp; omega)
    rw [hM0, mul_zero]

/-- Prefix restriction preserves unitary columns. -/
theorem IsUnitaryCols.prefixCols [Semiring R] [StarRing R] {N k : ℕ} (hk : k ≤ N)
    {V : Matrix I (Fin N) R} (hV : V.IsUnitaryCols) : (V.prefixCols hk).IsUnitaryCols := by
  rw [isUnitaryCols_iff] at hV ⊢
  ext r c
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congr_fun (congr_fun hV (Fin.castLE hk r)) (Fin.castLE hk c)

/-- Prefix restriction preserves biorthogonal pairs. -/
theorem IsBiorthogonalPair.prefixCols [Semiring R] [StarRing R] {N k : ℕ} (hk : k ≤ N)
    {V W : Matrix I (Fin N) R} (hVW : IsBiorthogonalPair V W) :
    IsBiorthogonalPair (V.prefixCols hk) (W.prefixCols hk) := by
  rw [isBiorthogonalPair_iff] at hVW ⊢
  ext r c
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congr_fun (congr_fun hVW (Fin.castLE hk r)) (Fin.castLE hk c)

/-- Prefix restriction of a rectangular Arnoldi decomposition. -/
theorem IsRectArnoldi.prefix [Semiring R] [StarRing R] {N k : ℕ} (hk : k ≤ N)
    {A : Matrix I I R} {V : Matrix I (Fin (N + 1)) R}
    {H : Matrix (Fin (N + 1)) (Fin N) R} (h : A.IsRectArnoldi V H) :
    A.IsRectArnoldi (V.prefixCols (Nat.succ_le_succ hk)) (H.rectPrefix hk) := by
  rcases isRectArnoldi_iff.mp h with ⟨hV, hH, hAV⟩
  refine isRectArnoldi_iff.mpr ⟨hV.prefixCols (Nat.succ_le_succ hk), hH.rectPrefix hk, ?_⟩
  rw [← prefixCols_eq_firstCols, prefixCols_prefixCols]
  exact hH.mul_prefixCols_eq hk hAV

/-- Prefix restriction of a bi-Lanczos decomposition. -/
theorem IsBiLanczosDecomp.prefix [Semiring R] [StarRing R] {N k : ℕ} (hk : k ≤ N)
    {A : Matrix I I R} {V W : Matrix I (Fin (N + 1)) R}
    {T : Matrix (Fin (N + 1)) (Fin N) R} (h : A.IsBiLanczosDecomp V W T) :
    A.IsBiLanczosDecomp (V.prefixCols (Nat.succ_le_succ hk))
      (W.prefixCols (Nat.succ_le_succ hk)) (T.rectPrefix hk) := by
  rcases isBiLanczosDecomp_iff.mp h with ⟨hVW, hT, hAV⟩
  refine isBiLanczosDecomp_iff.mpr
    ⟨hVW.prefixCols (Nat.succ_le_succ hk), hT.rectPrefix hk, ?_⟩
  rw [← prefixCols_eq_firstCols, prefixCols_prefixCols]
  exact hT.isRectUpperHessenberg.mul_prefixCols_eq hk hAV

end PrefixHessenberg

/-! ### 3. Successive QR shifting chain and shifted Krylov basis -/

section SuccessiveQRDefs
variable {𝕜 : Type*} [RCLike 𝕜]

/-- A depth-`l` *successive thin QR shifting chain* for a rectangular matrix
`M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜`: a family of unitary-column matrices
`Q s hs : Matrix (Fin (m + s)) (Fin m) 𝕜` (`s ≤ l`) and upper-triangular matrices
`R s : Matrix (Fin m) (Fin m) 𝕜` (`s : Fin l`) with `Q 0 (Nat.zero_le l) = 1` and
`M_{[m + s + 1, m + s]} * Q s = Q (s + 1) * R s` for all `s < l`. -/
def IsSuccessiveQRChain {m l : ℕ} (M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜)
    (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜)
    (R : Fin l → Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  Q 0 (Nat.zero_le l) = 1 ∧
  (∀ (s : ℕ) (hs : s ≤ l), (Q s hs).IsUnitaryCols) ∧
  (∀ s : Fin l, (R s).IsUpperTriangular) ∧
  ∀ s : Fin l,
    M.rectPrefix (Nat.add_le_add_left (Nat.le_of_lt s.isLt) m) * Q s.val (Nat.le_of_lt s.isLt) =
      Q (s.val + 1) s.isLt * R s

/-- Definitional expansion of `Matrix.IsSuccessiveQRChain`. -/
theorem isSuccessiveQRChain_def {m l : ℕ} (M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜)
    (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜)
    (R : Fin l → Matrix (Fin m) (Fin m) 𝕜) :
    M.IsSuccessiveQRChain Q R ↔
      Q 0 (Nat.zero_le l) = 1 ∧
      (∀ (s : ℕ) (hs : s ≤ l), (Q s hs).IsUnitaryCols) ∧
      (∀ s : Fin l, (R s).IsUpperTriangular) ∧
      ∀ s : Fin l,
        M.rectPrefix (Nat.add_le_add_left (Nat.le_of_lt s.isLt) m) * Q s.val (Nat.le_of_lt s.isLt) =
          Q (s.val + 1) s.isLt * R s := Iff.rfl

/-- The `s`-shifted basis matrix `W^{(s)} = V_{[m + s]} * Q s hs` associated to a Krylov basis
`V : Matrix I (Fin (m + l + 1)) 𝕜` and orthogonal factor `Q s hs`. -/
def shiftedBasis {I : Type*} {m l : ℕ} (V : Matrix I (Fin (m + l + 1)) 𝕜)
    (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜) (s : ℕ) (hs : s ≤ l) :
    Matrix I (Fin m) 𝕜 :=
  V.prefixCols (by omega : m + s ≤ m + l + 1) * Q s hs

/-- Definitional expansion of `Matrix.shiftedBasis`. -/
theorem shiftedBasis_def {I : Type*} {m l : ℕ} (V : Matrix I (Fin (m + l + 1)) 𝕜)
    (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜) (s : ℕ) (hs : s ≤ l) :
    shiftedBasis V Q s hs = V.prefixCols (by omega : m + s ≤ m + l + 1) * Q s hs := rfl

/-- At shift `0`, if `Q 0 (Nat.zero_le l) = 1`, then `shiftedBasis V Q 0 = V_{[m]}`. -/
@[simp, grind =]
theorem shiftedBasis_zero {I : Type*} {m l : ℕ} (V : Matrix I (Fin (m + l + 1)) 𝕜)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜} (hQ0 : Q 0 (Nat.zero_le l) = 1) :
    shiftedBasis V Q 0 (Nat.zero_le l) = V.prefixCols (by omega : m ≤ m + l + 1) := by
  rw [shiftedBasis_def, hQ0, Matrix.mul_one]

/-- At full shift `l`, `shiftedBasis V Q l (le_refl l)` equals `V.firstCols * Q l (le_refl l)`. -/
@[simp, grind =]
theorem shiftedBasis_self {I : Type*} {m l : ℕ} (V : Matrix I (Fin (m + l + 1)) 𝕜)
    (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜) :
    shiftedBasis V Q l (le_refl l) = V.firstCols * Q l (le_refl l) := by
  rw [shiftedBasis_def, prefixCols_eq_firstCols]

/-- Cumulative right triangular factor `P_s = R_{s-1} * ... * R_0` of a successive QR chain. -/
def successiveQRProd {m l : ℕ} (R : Fin l → Matrix (Fin m) (Fin m) 𝕜) :
    ∀ s : ℕ, s ≤ l → Matrix (Fin m) (Fin m) 𝕜
  | 0, _ => 1
  | s + 1, hs => R ⟨s, hs⟩ * successiveQRProd R s (Nat.le_of_succ_le hs)

/-- Definitional expansion of `Matrix.successiveQRProd` at `0`. -/
@[simp, grind =]
theorem successiveQRProd_zero {m l : ℕ} (R : Fin l → Matrix (Fin m) (Fin m) 𝕜) :
    successiveQRProd R 0 (Nat.zero_le l) = 1 := rfl

/-- Definitional expansion of `Matrix.successiveQRProd` at `s + 1`. -/
@[simp, grind =]
theorem successiveQRProd_succ {m l : ℕ} (R : Fin l → Matrix (Fin m) (Fin m) 𝕜)
    {s : ℕ} (hs : s + 1 ≤ l) :
    successiveQRProd R (s + 1) hs = R ⟨s, hs⟩ * successiveQRProd R s (Nat.le_of_succ_le hs) := rfl

/-- The cumulative factor `successiveQRProd R s hs` is upper triangular if every `R j` is. -/
theorem isUpperTriangular_successiveQRProd {m l : ℕ} {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hR : ∀ j : Fin l, (R j).IsUpperTriangular) (s : ℕ) (hs : s ≤ l) :
    (successiveQRProd R s hs).IsUpperTriangular := by
  induction s with
  | zero => exact blockTriangular_one
  | succ s ih => exact (hR ⟨s, hs⟩).mul (ih (Nat.le_of_succ_le hs))

/-- The cumulative factor `successiveQRProd R s hs` is a unit if every `R j` is. -/
theorem isUnit_successiveQRProd {m l : ℕ} {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hR : ∀ j : Fin l, IsUnit (R j)) (s : ℕ) (hs : s ≤ l) :
    IsUnit (successiveQRProd R s hs) := by
  induction s with
  | zero => exact isUnit_one
  | succ s ih => exact (hR ⟨s, hs⟩).mul (ih (Nat.le_of_succ_le hs))

/-- **Unconditional existence of successive thin QR shifting chains and final full QR
factorization**: every `M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜` admits a depth-`l`
successive thin QR shifting chain `(Q, R)` together with a full QR factorization
`M * Q l (le_refl l) = Q_full * R_full`. -/
theorem exists_isSuccessiveQRChain {m l : ℕ}
    (M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜) :
    ∃ (Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜)
      (R : Fin l → Matrix (Fin m) (Fin m) 𝕜)
      (Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜)
      (R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜),
      M.IsSuccessiveQRChain Q R ∧
      Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜 ∧
      R_full.IsUpperTrapezoidal ∧
      (∀ i : Fin (m + l + 1), ∀ j : Fin m, (i : ℕ) = (j : ℕ) → 0 ≤ R_full i j) ∧
      M * Q l (le_refl l) = Q_full * R_full := by
  suffices hchain : ∀ (d : ℕ) (M' : Matrix (Fin (m + d + 1)) (Fin (m + d)) 𝕜),
      ∃ (Q : ∀ (s : ℕ), s ≤ d → Matrix (Fin (m + s)) (Fin m) 𝕜)
        (R : Fin d → Matrix (Fin m) (Fin m) 𝕜),
        M'.IsSuccessiveQRChain Q R by
    obtain ⟨Q, R, hQR⟩ := hchain l M
    obtain ⟨Q_full, hQ_full, R_full, hR_trap, hR_diag, hfac⟩ :=
      exists_qr_factorization (M * Q l (le_refl l))
    exact ⟨Q, R, Q_full, R_full, hQR, hQ_full, hR_trap, hR_diag, hfac⟩
  intro d
  induction d with
  | zero =>
    intro M'
    refine ⟨fun s hs ↦ ?_, fun s ↦ Fin.elim0 s, ?_, ?_, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    · have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0; exact 1
    · rfl
    · intro s hs
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0; exact isUnitaryCols_one
  | succ d ih =>
    intro M'
    let M_prev : Matrix (Fin (m + d + 1)) (Fin (m + d)) 𝕜 :=
      M'.rectPrefix (by omega : m + d ≤ m + (d + 1))
    obtain ⟨Q_prev, R_prev, hQ0, hQu, hRt, hstep⟩ := ih M_prev
    let A_last : Matrix (Fin (m + d + 1)) (Fin m) 𝕜 := M_prev * Q_prev d (le_refl d)
    obtain ⟨Q_last, R_last, hQl_u, hRl_t, _, hQl_eq, _⟩ :=
      exists_thin_qr_factorization (by omega : m ≤ m + d + 1) A_last
    let Q_ext : ∀ (s : ℕ), s ≤ d + 1 → Matrix (Fin (m + s)) (Fin m) 𝕜 :=
      fun s hs ↦ if h : s ≤ d then Q_prev s h
        else (show m + (d + 1) = m + s by omega) ▸ Q_last
    let R_ext : Fin (d + 1) → Matrix (Fin m) (Fin m) 𝕜 :=
      fun s ↦ if h : s.val < d then R_prev ⟨s.val, h⟩ else R_last
    have hQ_ext_le : ∀ (s : ℕ) (hs : s ≤ d + 1) (h : s ≤ d),
        Q_ext s hs = Q_prev s h := fun s hs h ↦ by simp [Q_ext, h]
    have hQ_ext_last : Q_ext (d + 1) (le_refl (d + 1)) = Q_last := by
      simp [Q_ext]
    refine ⟨Q_ext, R_ext, ?_, ?_, ?_, ?_⟩
    · rw [hQ_ext_le 0 (Nat.zero_le _) (Nat.zero_le d)]; exact hQ0
    · intro s hs
      by_cases h : s ≤ d
      · rw [hQ_ext_le s hs h]; exact hQu s h
      · have hslast : s = d + 1 := by omega
        subst hslast; rw [hQ_ext_last]; exact hQl_u
    · intro s
      by_cases hs : s.val < d
      · simp [R_ext, hs, hRt ⟨s.val, hs⟩]
      · simp [R_ext, hs, hRl_t]
    · rintro ⟨sv, hsv⟩
      by_cases hs : sv < d
      · have hcast : Q_ext sv (Nat.le_of_lt hsv) = Q_prev sv (Nat.le_of_lt hs) :=
          hQ_ext_le sv (Nat.le_of_lt hsv) (Nat.le_of_lt hs)
        have hsucc : Q_ext (sv + 1) hsv = Q_prev (sv + 1) hs :=
          hQ_ext_le (sv + 1) hsv hs
        have hR : R_ext ⟨sv, hsv⟩ = R_prev ⟨sv, hs⟩ := by simp [R_ext, hs]
        have hM_eq : M'.rectPrefix (Nat.add_le_add_left (Nat.le_of_lt hsv) m) =
            M_prev.rectPrefix (Nat.add_le_add_left (Nat.le_of_lt hs) m) := by
          ext r c; simp [M_prev]
        rw [hcast, hsucc, hR, hM_eq]
        exact hstep ⟨sv, hs⟩
      · have hs_eq : sv = d := by omega
        subst hs_eq
        have hcast : Q_ext sv (Nat.le_of_lt hsv) = Q_prev sv (le_refl sv) :=
          hQ_ext_le sv (Nat.le_of_lt hsv) (le_refl sv)
        have hsucc : Q_ext (sv + 1) hsv = Q_last := hQ_ext_last
        have hR : R_ext ⟨sv, hsv⟩ = R_last := by simp [R_ext]
        rw [hcast, hsucc, hR]
        exact hQl_eq

end SuccessiveQRDefs

section SuccessiveQRAlgebra
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]

/-- **Shifted recurrence**: for any rectangular upper-Hessenberg Krylov relation
`A * V.firstCols = V * M` and successive thin QR chain `(Q, R)` for `M`,
`A * W^{(s)} = W^{(s+1)} * R^{(s+1)}` for every `s : Fin l`. -/
theorem IsSuccessiveQRChain.mul_shiftedBasis {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (s : Fin l) :
    A * shiftedBasis V Q s.val (Nat.le_of_lt s.isLt) =
        shiftedBasis V Q (s.val + 1) s.isLt * R s := by
  have hk : m + s.val ≤ m + l := Nat.add_le_add_left (Nat.le_of_lt s.isLt) m
  have hpref := hM.mul_prefixCols_eq hk hAV
  calc A * shiftedBasis V Q s.val (Nat.le_of_lt s.isLt)
      = (A * V.prefixCols (by omega : m + s.val ≤ m + l + 1)) * Q s.val (Nat.le_of_lt s.isLt) := by
          rw [shiftedBasis_def, Matrix.mul_assoc]
    _ = (V.prefixCols (by omega : m + s.val + 1 ≤ m + l + 1) * M.rectPrefix hk) *
          Q s.val (Nat.le_of_lt s.isLt) := by rw [hpref]
    _ = V.prefixCols (by omega : m + s.val + 1 ≤ m + l + 1) *
          (M.rectPrefix hk * Q s.val (Nat.le_of_lt s.isLt)) := by rw [Matrix.mul_assoc]
    _ = V.prefixCols (by omega : m + s.val + 1 ≤ m + l + 1) * (Q (s.val + 1) s.isLt * R s) := by
          rw [hQR.2.2.2 s]
    _ = shiftedBasis V Q (s.val + 1) s.isLt * R s := by
          rw [shiftedBasis_def, Matrix.mul_assoc]

/-- **Inductive power identity**: for every `s ≤ l`,
`A ^ s * V_{[m]} = W^{(s)} * successiveQRProd R s hs`. -/
theorem IsSuccessiveQRChain.pow_mul_prefixCols [DecidableEq I] {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (s : ℕ) (hs : s ≤ l) :
    A ^ s * V.prefixCols (by omega : m ≤ m + l + 1) =
      shiftedBasis V Q s hs * successiveQRProd R s hs := by
  induction s with
  | zero =>
    rw [pow_zero, Matrix.one_mul, successiveQRProd_zero, Matrix.mul_one]
    exact (shiftedBasis_zero V hQR.1).symm
  | succ s ih =>
    have hstep := hQR.mul_shiftedBasis hM hAV ⟨s, hs⟩
    calc A ^ (s + 1) * V.prefixCols (by omega : m ≤ m + l + 1)
        = A * (A ^ s * V.prefixCols (by omega : m ≤ m + l + 1)) := by
            rw [pow_succ', Matrix.mul_assoc]
      _ = A * (shiftedBasis V Q s (Nat.le_of_succ_le hs) *
            successiveQRProd R s (Nat.le_of_succ_le hs)) := by rw [ih (Nat.le_of_succ_le hs)]
      _ = (A * shiftedBasis V Q s (Nat.le_of_succ_le hs)) *
            successiveQRProd R s (Nat.le_of_succ_le hs) := by rw [← Matrix.mul_assoc]
      _ = (shiftedBasis V Q (s + 1) hs * R ⟨s, hs⟩) *
            successiveQRProd R s (Nat.le_of_succ_le hs) := by rw [hstep]
      _ = shiftedBasis V Q (s + 1) hs * successiveQRProd R (s + 1) hs := by
            rw [Matrix.mul_assoc, successiveQRProd_succ]

/-- **Inverse-factor shifted basis recurrence**: when `IsUnit (R s)`,
`W^{(s+1)} = A * W^{(s)} * (R s)⁻¹`. -/
theorem IsSuccessiveQRChain.shiftedBasis_succ_eq_mul_inv {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (s : Fin l) (hRs : IsUnit (R s)) :
    shiftedBasis V Q (s.val + 1) s.isLt =
      A * shiftedBasis V Q s.val (Nat.le_of_lt s.isLt) * (R s)⁻¹ := by
  have hdet : IsUnit (R s).det := (isUnit_iff_isUnit_det _).mp hRs
  rw [hQR.mul_shiftedBasis hM hAV s, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Under Arnoldi (`V.IsUnitaryCols`), every shifted basis matrix `W^{(s)}` has unitary columns. -/
theorem IsSuccessiveQRChain.isUnitaryCols_shiftedBasis {m l : ℕ}
    {V : Matrix I (Fin (m + l + 1)) 𝕜} (hV : V.IsUnitaryCols)
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (s : ℕ) (hs : s ≤ l) :
    (shiftedBasis V Q s hs).IsUnitaryCols :=
  (hV.prefixCols (by omega : m + s ≤ m + l + 1)).mul (hQR.2.1 s hs)

private lemma toEuclideanLin_pow_eq [DecidableEq I] (A : Matrix I I 𝕜) (s : ℕ) :
    (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s = (A ^ s).toEuclideanLin := by
  induction s with
  | zero => ext; simp
  | succ s ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih, toEuclideanLin, toLpLin_mul_same]

/-- **Shifted column space equals `A ^ s` applied to the column space of `V_{[m]}`** whenever
all triangular factors `R j` are units. -/
theorem IsSuccessiveQRChain.range_toEuclideanLin_shiftedBasis [DecidableEq I] {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (hR_unit : ∀ j : Fin l, IsUnit (R j))
    (s : ℕ) (hs : s ≤ l) :
    LinearMap.range (shiftedBasis V Q s hs).toEuclideanLin =
      (LinearMap.range (V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin).map
        ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ s) := by
  have hP_unit : IsUnit (successiveQRProd R s hs) := isUnit_successiveQRProd hR_unit s hs
  have hP_det : IsUnit (successiveQRProd R s hs).det := (isUnit_iff_isUnit_det _).mp hP_unit
  have hpow := hQR.pow_mul_prefixCols hM hAV s hs
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨y, rfl⟩
    let z : EuclideanSpace 𝕜 (Fin m) := (successiveQRProd R s hs)⁻¹.toEuclideanLin y
    refine ⟨(V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin z, ⟨z, rfl⟩, ?_⟩
    rw [toEuclideanLin_pow_eq]
    calc (A ^ s).toEuclideanLin ((V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin z)
        = (A ^ s * V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin z := by
            simp [toEuclideanLin, toLpLin_mul_same]
      _ = (shiftedBasis V Q s hs * successiveQRProd R s hs).toEuclideanLin z := by rw [hpow]
      _ = (shiftedBasis V Q s hs * (successiveQRProd R s hs *
            (successiveQRProd R s hs)⁻¹)).toEuclideanLin y := by
            simp [z, toEuclideanLin, toLpLin_mul_same]
      _ = (shiftedBasis V Q s hs).toEuclideanLin y := by
            rw [mul_nonsing_inv _ hP_det, Matrix.mul_one]
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(successiveQRProd R s hs).toEuclideanLin z, ?_⟩
    rw [toEuclideanLin_pow_eq]
    calc (shiftedBasis V Q s hs).toEuclideanLin ((successiveQRProd R s hs).toEuclideanLin z)
        = (shiftedBasis V Q s hs * successiveQRProd R s hs).toEuclideanLin z := by
            simp [toEuclideanLin, toLpLin_mul_same]
      _ = (A ^ s * V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin z := by rw [← hpow]
      _ = (A ^ s).toEuclideanLin ((V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin z) := by
            simp [toEuclideanLin, toLpLin_mul_same]

/-- **Shifted Krylov column-space identification**: if `V_{[m]}` spans `K_m(A, b)` and every `R j`
is invertible, then the columns of `W^{(l)}` span the range-restricted Krylov subspace
`K_m(A, A^l b)`. -/
theorem IsSuccessiveQRChain.range_toEuclideanLin_shiftedBasis_eq_krylovSubspace [DecidableEq I]
    {m l : ℕ} {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hM : M.IsRectUpperHessenberg) (hAV : A * V.firstCols = V * M)
    {Q : ∀ (s : ℕ), s ≤ l → Matrix (Fin (m + s)) (Fin m) 𝕜}
    {R : Fin l → Matrix (Fin m) (Fin m) 𝕜}
    (hQR : M.IsSuccessiveQRChain Q R) (hR_unit : ∀ j : Fin l, IsUnit (R j))
    {b : EuclideanSpace 𝕜 I}
    (hspan : LinearMap.range (V.prefixCols (by omega : m ≤ m + l + 1)).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin b m) :
    LinearMap.range (shiftedBasis V Q l (le_refl l)).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin ((A ^ l).toEuclideanLin b) m := by
  rw [hQR.range_toEuclideanLin_shiftedBasis hM hAV hR_unit l (le_refl l), hspan,
    Module.End.map_pow_krylovSubspace, toEuclideanLin_pow_eq]

end SuccessiveQRAlgebra

/-! ### 4. Reduced least-squares equivalence and QR singular-value invariance -/

section ReducedLeastSquares
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Exact shifted residual factorization**: given `A * V.firstCols = V * M`,
`M * Q_l = Q_full * R_full` with `Q_full ∈ unitaryGroup`, and `b = β • V e₀`, for every `y`,
`A (V.firstCols * Q_l) y - b = V * Q_full * (R_full y - β Q_fullᴴ e₀)`. -/
theorem shiftedResidual_eq {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b =
      (V * Q_full).toEuclideanLin
        (R_full.toEuclideanLin y -
          β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)) := by
  have h1 : A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) =
      (V * Q_full).toEuclideanLin (R_full.toEuclideanLin y) := by
    have hmat : A * (V.firstCols * Q_l) = (V * Q_full) * R_full := by
      rw [← Matrix.mul_assoc, hAV, Matrix.mul_assoc, hQR_full, Matrix.mul_assoc]
    calc A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y)
        = (A * (V.firstCols * Q_l)).toEuclideanLin y := by
            simp [toEuclideanLin, toLpLin_mul_same]
      _ = ((V * Q_full) * R_full).toEuclideanLin y := by rw [hmat]
      _ = (V * Q_full).toEuclideanLin (R_full.toEuclideanLin y) := by
            simp [toEuclideanLin, toLpLin_mul_same]
  have hQQ : Q_full * Q_fullᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hQ_full
  have h2 : (V * Q_full).toEuclideanLin
      (β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)) = b := by
    rw [map_smul, hb]
    congr 1
    calc (V * Q_full).toEuclideanLin (Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1))
        = (V * Q_full * Q_fullᴴ).toEuclideanLin (EuclideanSpace.single 0 1) := by
            simp [toEuclideanLin, toLpLin_mul_same]
      _ = (V * (Q_full * Q_fullᴴ)).toEuclideanLin (EuclideanSpace.single 0 1) := by
            rw [Matrix.mul_assoc]
      _ = V.toEuclideanLin (EuclideanSpace.single 0 1) := by rw [hQQ, Matrix.mul_one]
  rw [map_sub, h1, h2]

/-- **Range-restricted GMRES exact Euclidean residual norm reduction**: when `V` has unitary
columns, `‖A (V.firstCols * Q_l) y - b‖ = ‖R_full y - β Q_fullᴴ e₀‖`. -/
theorem norm_shiftedResidual_eq_of_isUnitaryCols {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hV : V.IsUnitaryCols) (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    ‖A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b‖ =
      ‖R_full.toEuclideanLin y - β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)‖ := by
  rw [shiftedResidual_eq hAV hQ_full hQR_full hb y]
  exact (hV.mul (IsUnitaryCols.of_mem_unitaryGroup hQ_full)).norm_toEuclideanLin _

/-- **Range-restricted GMRES reduced least-squares equivalence**: minimizing
`‖A (V.firstCols * Q_l) y - b‖` over `y` is equivalent to solving the upper-trapezoidal
least-squares problem `R_full.IsLeastSquaresSol (β • Q_fullᴴ e₀) y`. -/
theorem forall_norm_shiftedResidual_le_iff_isLeastSquaresSol {m l : ℕ}
    {A : Matrix I I 𝕜} {V : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hV : V.IsUnitaryCols) (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    (∀ z : EuclideanSpace 𝕜 (Fin m),
      ‖A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b‖ ≤
        ‖A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin z) - b‖) ↔
      R_full.IsLeastSquaresSol (β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)) y := by
  simp only [norm_shiftedResidual_eq_of_isUnitaryCols hV hAV hQ_full hQR_full hb,
    isLeastSquaresSol_iff]

/-- **Range-restricted QMR exact pseudonorm reduction**: for a biorthogonal pair `(V, W_bi)`,
`qmrPseudoNorm W_bi (A (V.firstCols * Q_l) y - b) = ‖R_full y - β Q_fullᴴ e₀‖`. -/
theorem qmrPseudoNorm_shiftedResidual_eq_of_isBiorthogonalPair {m l : ℕ}
    {A : Matrix I I 𝕜} {V W_bi : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hVW : IsBiorthogonalPair V W_bi) (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    qmrPseudoNorm W_bi (A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b) =
      ‖R_full.toEuclideanLin y - β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)‖ := by
  rw [shiftedResidual_eq hAV hQ_full hQR_full hb y, toEuclideanLin, toLpLin_mul_same,
    LinearMap.comp_apply]
  change qmrPseudoNorm W_bi (V.toEuclideanLin (Q_full.toEuclideanLin _)) = _
  rw [hVW.qmrPseudoNorm_toEuclideanLin]
  exact (IsUnitaryCols.of_mem_unitaryGroup hQ_full).norm_toEuclideanLin _

/-- **Range-restricted QMR reduced least-squares equivalence**: minimizing the biorthogonal
pseudonorm `qmrPseudoNorm W_bi` of the shifted residual is equivalent to solving the reduced
upper-trapezoidal least-squares problem for `(R_full, β Q_fullᴴ e₀)`. -/
theorem forall_qmrPseudoNorm_shiftedResidual_le_iff_isLeastSquaresSol {m l : ℕ}
    {A : Matrix I I 𝕜} {V W_bi : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hVW : IsBiorthogonalPair V W_bi) (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    (∀ z : EuclideanSpace 𝕜 (Fin m),
      qmrPseudoNorm W_bi (A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b) ≤
        qmrPseudoNorm W_bi (A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin z) - b)) ↔
      R_full.IsLeastSquaresSol (β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)) y := by
  simp only [qmrPseudoNorm_shiftedResidual_eq_of_isBiorthogonalPair hVW hAV hQ_full hQR_full hb,
    isLeastSquaresSol_iff]

/-- **Two-sided Euclidean residual sandwich for range-restricted QMR**: for a biorthogonal pair
`(V, W_bi)`, the reduced residual `‖R_full y - β Q_fullᴴ e₀‖` controls the true Euclidean residual
up to `‖W_biᴴ‖` and `‖V‖`. -/
theorem norm_shiftedResidual_sandwich_of_isBiorthogonalPair {m l : ℕ}
    {A : Matrix I I 𝕜} {V W_bi : Matrix I (Fin (m + l + 1)) 𝕜}
    {M : Matrix (Fin (m + l + 1)) (Fin (m + l)) 𝕜}
    (hVW : IsBiorthogonalPair V W_bi) (hAV : A * V.firstCols = V * M)
    {Q_l : Matrix (Fin (m + l)) (Fin m) 𝕜}
    {Q_full : Matrix (Fin (m + l + 1)) (Fin (m + l + 1)) 𝕜}
    {R_full : Matrix (Fin (m + l + 1)) (Fin m) 𝕜}
    (hQ_full : Q_full ∈ unitaryGroup (Fin (m + l + 1)) 𝕜)
    (hQR_full : M * Q_l = Q_full * R_full)
    {b : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hb : b = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    open scoped Matrix.Norms.L2Operator in
    ‖R_full.toEuclideanLin y - β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)‖ ≤
        ‖W_biᴴ‖ * ‖A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b‖ ∧
      ‖A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b‖ ≤
        ‖V‖ * ‖R_full.toEuclideanLin y -
          β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)‖ := by
  open scoped Matrix.Norms.L2Operator in
  let r_true := A.toEuclideanLin ((V.firstCols * Q_l).toEuclideanLin y) - b
  let r_red := R_full.toEuclideanLin y - β • Q_fullᴴ.toEuclideanLin (EuclideanSpace.single 0 1)
  have h1 : ‖r_red‖ ≤ ‖W_biᴴ‖ * ‖r_true‖ := by
    rw [← qmrPseudoNorm_shiftedResidual_eq_of_isBiorthogonalPair hVW hAV hQ_full hQR_full hb y,
      qmrPseudoNorm_def]
    exact W_biᴴ.toEuclideanLin.toContinuousLinearMap.le_opNorm r_true
  have h2 : ‖r_true‖ ≤ ‖V‖ * ‖r_red‖ := by
    have hfac : r_true = (V * Q_full).toEuclideanLin r_red :=
      shiftedResidual_eq hAV hQ_full hQR_full hb y
    have hcomp :
        (V * Q_full).toEuclideanLin r_red = V.toEuclideanLin (Q_full.toEuclideanLin r_red) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hfac, hcomp]
    have hq : ‖Q_full.toEuclideanLin r_red‖ = ‖r_red‖ :=
      (IsUnitaryCols.of_mem_unitaryGroup hQ_full).norm_toEuclideanLin r_red
    have hle : ‖V.toEuclideanLin (Q_full.toEuclideanLin r_red)‖ ≤
        ‖V‖ * ‖Q_full.toEuclideanLin r_red‖ :=
      V.toEuclideanLin.toContinuousLinearMap.le_opNorm (Q_full.toEuclideanLin r_red)
    rwa [hq] at hle
  exact ⟨h1, h2⟩

private lemma eigenvalues_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T₁ T₂ : Module.End 𝕜 E} (hT₁ : T₁.IsSymmetric)
    (hT₂ : T₂.IsSymmetric) (h : T₁ = T₂) :
    hT₁.eigenvalues rfl = hT₂.eigenvalues rfl := by
  subst h; rfl

/-- **QR singular-value invariance**: left-multiplying any rectangular matrix `R` by a matrix `Q`
with unitary columns (`Qᴴ * Q = 1`) preserves all singular values:
`(toEuclideanLin (Q * R)).singularValues = (toEuclideanLin R).singularValues`. -/
theorem singularValues_mul_of_isUnitaryCols {p r q : Type*} [Fintype p] [Fintype r] [Fintype q]
    [DecidableEq r] [DecidableEq q]
    {Q : Matrix p r 𝕜} {R : Matrix r q 𝕜} (hQ : Q.IsUnitaryCols) :
    (toEuclideanLin (Q * R)).singularValues = (toEuclideanLin R).singularValues := by
  classical
  have hgram : LinearMap.adjoint (toEuclideanLin (Q * R)) ∘ₗ toEuclideanLin (Q * R) =
      LinearMap.adjoint (toEuclideanLin R) ∘ₗ toEuclideanLin R := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
      toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, ← toLpLin_mul_same,
      hQ.conjTranspose_mul_self_mul]
  ext i
  by_cases hi : i < Module.finrank 𝕜 (EuclideanSpace 𝕜 q)
  · rw [(toEuclideanLin (Q * R)).singularValues_of_lt rfl hi,
      (toEuclideanLin R).singularValues_of_lt rfl hi]
    congr 1
    exact congr_fun (eigenvalues_eq_of_eq
      (toEuclideanLin (Q * R)).isSymmetric_adjoint_comp_self
      (toEuclideanLin R).isSymmetric_adjoint_comp_self hgram) ⟨i, hi⟩
  · rw [(toEuclideanLin (Q * R)).singularValues_of_finrank_le (Nat.le_of_not_lt hi),
      (toEuclideanLin R).singularValues_of_finrank_le (Nat.le_of_not_lt hi)]

end ReducedLeastSquares

/-! ### 5. SVD inverted-noise expansion, TSVD bias–variance splitting, and discrepancy principle -/

section SVDNoiseAndDiscrepancy
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Rank-`k` truncated SVD reconstruction
$x_k^{\mathrm{TSVD}} = \sum_{i < k} \frac{\langle u_i, b \rangle}{\sigma_i} v_i$
from unitary singular vector matrices `U, V : Matrix (Fin n) (Fin n) 𝕜` and singular values
`σ : Fin n → ℝ`. -/
noncomputable def tsvdApprox {n : ℕ} (U V : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin n → ℝ)
    (b : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) : EuclideanSpace 𝕜 (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
    (((Uᴴ.toEuclideanLin b).ofLp i) / (σ i : 𝕜)) •
      V.toEuclideanLin (EuclideanSpace.single i 1)

/-- Definitional expansion of `Matrix.tsvdApprox`. -/
theorem tsvdApprox_def {n : ℕ} (U V : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin n → ℝ)
    (b : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    tsvdApprox U V σ b k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
        (((Uᴴ.toEuclideanLin b).ofLp i) / (σ i : 𝕜)) •
          V.toEuclideanLin (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem tsvdApprox_zero {n : ℕ} (U V : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin n → ℝ)
    (b : EuclideanSpace 𝕜 (Fin n)) : tsvdApprox U V σ b 0 = 0 := by
  simp [tsvdApprox_def]

@[simp, grind =]
theorem tsvdApprox_zero_vec {n : ℕ} (U V : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin n → ℝ) (k : ℕ) :
    tsvdApprox U V σ 0 k = 0 := by
  simp [tsvdApprox_def]

private lemma inv_eq_of_svd {n : ℕ} {A U V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i)
    (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ) :
    A⁻¹ = V * diagonal (fun i ↦ ((σ i : 𝕜)⁻¹)) * Uᴴ := by
  have hDD : diagonal (fun i : Fin n ↦ (σ i : 𝕜)) * diagonal (fun i : Fin n ↦ (σ i : 𝕜)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := 𝕜) with i
    exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')
  have hUU : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hU
  have hVV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  refine Matrix.inv_eq_right_inv ?_
  calc A * (V * diagonal (fun i ↦ (σ i : 𝕜)⁻¹) * Uᴴ)
      = U * diagonal (fun i ↦ (σ i : 𝕜)) * (Vᴴ * V) *
          diagonal (fun i ↦ (σ i : 𝕜)⁻¹) * Uᴴ := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ (σ i : 𝕜)) * diagonal (fun i ↦ (σ i : 𝕜)⁻¹)) * Uᴴ := by
          rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDD, Matrix.mul_one, hUU]

private lemma svd_inv_toEuclideanLin_eq_sum {n : ℕ} {A U V : Matrix (Fin n) (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i) (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (w : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin w =
      ∑ i : Fin n,
        (((Uᴴ.toEuclideanLin w).ofLp i) / (σ i : 𝕜)) •
          V.toEuclideanLin (EuclideanSpace.single i 1) := by
  rw [inv_eq_of_svd hU hV hσ hA]
  let c : EuclideanSpace 𝕜 (Fin n) :=
    (diagonal (fun i : Fin n ↦ (σ i : 𝕜)⁻¹)).toEuclideanLin (Uᴴ.toEuclideanLin w)
  have hc_sum : c = ∑ i : Fin n, (c.ofLp i) • EuclideanSpace.single i (1 : 𝕜) := by
    ext j
    simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]
  have hc_entry : ∀ i : Fin n, c.ofLp i = ((Uᴴ.toEuclideanLin w).ofLp i) / (σ i : 𝕜) := fun i ↦ by
    change (diagonal (fun j : Fin n ↦ (σ j : 𝕜)⁻¹) *ᵥ (Uᴴ.toEuclideanLin w).ofLp) i = _
    rw [mulVec_diagonal, div_eq_inv_mul]
  calc (V * diagonal (fun i ↦ (σ i : 𝕜)⁻¹) * Uᴴ).toEuclideanLin w
      = V.toEuclideanLin c := by
          simp [c, toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    _ = ∑ i : Fin n, (c.ofLp i) • V.toEuclideanLin (EuclideanSpace.single i 1) := by
          conv_lhs => rw [hc_sum]
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    _ = ∑ i : Fin n, (((Uᴴ.toEuclideanLin w).ofLp i) / (σ i : 𝕜)) •
          V.toEuclideanLin (EuclideanSpace.single i 1) := by
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_entry i]

/-- **Exact SVD solution and inverted-noise expansion**: for nonsingular `A = U * diag(σ) * Vᴴ`
and noisy data `b = b_exact + e`,
`A⁻¹ (b_exact + e) = ∑ i, ((Uᴴ b_exact)_i / σ_i) v_i + ∑ i, ((Uᴴ e)_i / σ_i) v_i`. -/
theorem svd_inv_toEuclideanLin_add {n : ℕ} {A U V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i) (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (b_exact e : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (b_exact + e) =
      (∑ i : Fin n, (((Uᴴ.toEuclideanLin b_exact).ofLp i) / (σ i : 𝕜)) •
        V.toEuclideanLin (EuclideanSpace.single i 1)) +
      (∑ i : Fin n, (((Uᴴ.toEuclideanLin e).ofLp i) / (σ i : 𝕜)) •
        V.toEuclideanLin (EuclideanSpace.single i 1)) := by
  rw [map_add, svd_inv_toEuclideanLin_eq_sum hU hV hσ hA b_exact,
    svd_inv_toEuclideanLin_eq_sum hU hV hσ hA e]

/-- **Exact squared norm of inverted noise**:
`‖A⁻¹ e‖² = ∑ i, ‖(Uᴴ e)_i‖² / σ_i²`. -/
theorem norm_sq_svd_inv_toEuclideanLin {n : ℕ} {A U V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i) (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (e : EuclideanSpace 𝕜 (Fin n)) :
    ‖A⁻¹.toEuclideanLin e‖ ^ 2 =
      ∑ i : Fin n, ‖(Uᴴ.toEuclideanLin e).ofLp i‖ ^ 2 / (σ i) ^ 2 := by
  rw [inv_eq_of_svd hU hV hσ hA]
  have hnorm : ‖(V * diagonal (fun i ↦ (σ i : 𝕜)⁻¹) * Uᴴ).toEuclideanLin e‖ =
      ‖(diagonal (fun i ↦ (σ i : 𝕜)⁻¹)).toEuclideanLin (Uᴴ.toEuclideanLin e)‖ := by
    have hcomp : (V * diagonal (fun i ↦ (σ i : 𝕜)⁻¹) * Uᴴ).toEuclideanLin e =
        V.toEuclideanLin
          ((diagonal (fun i ↦ (σ i : 𝕜)⁻¹)).toEuclideanLin (Uᴴ.toEuclideanLin e)) := by
      simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    rw [hcomp]
    exact (IsUnitaryCols.of_mem_unitaryGroup hV).norm_toEuclideanLin _
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(diagonal (fun j : Fin n ↦ (σ j : 𝕜)⁻¹) *ᵥ (Uᴴ.toEuclideanLin e).ofLp) i‖ ^ 2 = _
  rw [mulVec_diagonal, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hσ i), mul_pow, inv_pow,
    div_eq_inv_mul]

/-- **Two-sided inverted-noise amplification sandwich**: when `σ` is antitone positive on `Fin n`
(`[NeZero n]`), `(σ 0)⁻¹ * ‖e‖ ≤ ‖A⁻¹ e‖ ≤ (σ ⟨n - 1, _⟩)⁻¹ * ‖e‖`. -/
theorem norm_svd_inv_toEuclideanLin_sandwich {n : ℕ} [NeZero n]
    {A U V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i) (hanti : Antitone σ)
    (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (e : EuclideanSpace 𝕜 (Fin n)) :
    (σ 0)⁻¹ * ‖e‖ ≤ ‖A⁻¹.toEuclideanLin e‖ ∧
      ‖A⁻¹.toEuclideanLin e‖ ≤ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)⁻¹ * ‖e‖ := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hσ0 : 0 < σ 0 := hσ 0
  have hσlast : 0 < σ i_last := hσ i_last
  have hUe_sq : ∑ i : Fin n, ‖(Uᴴ.toEuclideanLin e).ofLp i‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    have hUh : Uᴴ ∈ unitaryGroup (Fin n) 𝕜 := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
    rw [(IsUnitaryCols.of_mem_unitaryGroup hUh).norm_toEuclideanLin]
  constructor
  · refine (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hσ0.le) (norm_nonneg e)) (norm_nonneg _)).mp ?_
    rw [mul_pow, inv_pow, norm_sq_svd_inv_toEuclideanLin hU hV hσ hA e, ← hUe_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos (hσ i))
        (pow_le_pow_left₀ (hσ i).le (hanti (Fin.zero_le i)) 2)) (sq_nonneg _)
  · refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hσlast.le) (norm_nonneg e))).mp ?_
    rw [mul_pow, inv_pow, norm_sq_svd_inv_toEuclideanLin hU hV hσ hA e, ← hUe_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_eq_inv_mul]
    have hle : i ≤ i_last := Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hσlast)
        (pow_le_pow_left₀ hσlast.le (hanti hle) 2)) (sq_nonneg _)

/-- **TSVD orthogonal bias–variance error splitting**: for `b = A x_true + e` with
`A = U * diag(σ) * Vᴴ`, the squared error of the rank-`k` TSVD approximation splits orthogonally
into inverted noise on modes `< k` plus truncation bias on modes `≥ k`:
`‖x_true - tsvdApprox U V σ (A x_true + e) k‖² =`
`(∑ i < k, ‖(Uᴴ e)_i‖² / σ_i²) + (∑ i ≥ k, ‖(Vᴴ x_true)_i‖²)`. -/
theorem norm_sq_sub_tsvdApprox {n : ℕ} {A U V : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hσ : ∀ i : Fin n, 0 < σ i) (hA : A = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (x_true e : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    ‖x_true - tsvdApprox U V σ (A.toEuclideanLin x_true + e) k‖ ^ 2 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
        ‖(Uᴴ.toEuclideanLin e).ofLp i‖ ^ 2 / (σ i) ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
        ‖(Vᴴ.toEuclideanLin x_true).ofLp i‖ ^ 2) := by
  have hUh_U : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU
  have hVh_V : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  have hUhA : Uᴴ * A = diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUh_U, Matrix.one_mul]
  have hmode : ∀ i : Fin n,
      (Uᴴ.toEuclideanLin (A.toEuclideanLin x_true)).ofLp i =
        (σ i : 𝕜) * (Vᴴ.toEuclideanLin x_true).ofLp i := fun i ↦ by
    have hcomp : Uᴴ.toEuclideanLin (A.toEuclideanLin x_true) =
        (diagonal (fun j ↦ (σ j : 𝕜))).toEuclideanLin (Vᴴ.toEuclideanLin x_true) := by
      have : (Uᴴ * A).toEuclideanLin x_true =
          (diagonal (fun j ↦ (σ j : 𝕜)) * Vᴴ).toEuclideanLin x_true := by rw [hUhA]
      simpa [toEuclideanLin, toLpLin_mul_same] using this
    rw [hcomp]
    change (diagonal (fun j : Fin n ↦ (σ j : 𝕜)) *ᵥ (Vᴴ.toEuclideanLin x_true).ofLp) i = _
    rw [mulVec_diagonal]
  have hVh_tsvd : ∀ i : Fin n,
      (Vᴴ.toEuclideanLin (tsvdApprox U V σ (A.toEuclideanLin x_true + e) k)).ofLp i =
        if (i : ℕ) < k then
          (Vᴴ.toEuclideanLin x_true).ofLp i + ((Uᴴ.toEuclideanLin e).ofLp i) / (σ i : 𝕜)
        else 0 := fun i ↦ by
    rw [tsvdApprox_def, map_sum]
    have hterm : ∀ j : Fin n,
        Vᴴ.toEuclideanLin ((((Uᴴ.toEuclideanLin (A.toEuclideanLin x_true + e)).ofLp j) /
            (σ j : 𝕜)) • V.toEuclideanLin (EuclideanSpace.single j 1)) =
          (((Uᴴ.toEuclideanLin (A.toEuclideanLin x_true + e)).ofLp j) / (σ j : 𝕜)) •
            EuclideanSpace.single j 1 := fun j ↦ by
      rw [map_smul]
      congr 1
      calc Vᴴ.toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single j 1))
          = (Vᴴ * V).toEuclideanLin (EuclideanSpace.single j 1) := by
              simp [toEuclideanLin, toLpLin_mul_same]
        _ = EuclideanSpace.single j 1 := by rw [hVh_V, toEuclideanLin, toLpLin_one]; rfl
    simp_rw [hterm]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · rw [map_add, PiLp.add_apply, add_div, hmode i,
        mul_div_cancel_left₀ _ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')]
    · rfl
  have hVh_norm : ‖x_true - tsvdApprox U V σ (A.toEuclideanLin x_true + e) k‖ =
      ‖Vᴴ.toEuclideanLin (x_true - tsvdApprox U V σ (A.toEuclideanLin x_true + e) k)‖ := by
    have hVh_mem : Vᴴ ∈ unitaryGroup (Fin n) 𝕜 := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
    exact ((IsUnitaryCols.of_mem_unitaryGroup hVh_mem).norm_toEuclideanLin _).symm
  rw [hVh_norm, EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < k)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    rw [map_sub, PiLp.sub_apply, hVh_tsvd i, ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
      sub_add_cancel_left, norm_neg, norm_div, RCLike.norm_ofReal, abs_of_pos (hσ i), div_pow]
  · refine Finset.sum_congr (by ext i; simp [not_lt]) fun i hi ↦ ?_
    have hik : ¬ (i : ℕ) < k := not_lt.mpr (Finset.mem_filter.mp hi).2
    rw [map_sub, PiLp.sub_apply, hVh_tsvd i, ite_eq_right_iff.mpr (fun h ↦ absurd h hik), sub_zero]

/-- **Morozov's discrepancy principle**: an approximate solution `x` is discrepancy-admissible for
`A x ≈ b` with noise bound `ε` and safety factor `η` if `‖A x - b‖ ≤ η * ε`. -/
def IsDiscrepancyAdmissible {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (b : EuclideanSpace 𝕜 I) (ε η : ℝ) (x : EuclideanSpace 𝕜 J) : Prop :=
  ‖A.toEuclideanLin x - b‖ ≤ η * ε

/-- Definitional expansion of `Matrix.IsDiscrepancyAdmissible`. -/
theorem isDiscrepancyAdmissible_def {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J 𝕜) (b : EuclideanSpace 𝕜 I) (ε η : ℝ) (x : EuclideanSpace 𝕜 J) :
    A.IsDiscrepancyAdmissible b ε η x ↔ ‖A.toEuclideanLin x - b‖ ≤ η * ε := Iff.rfl

@[simp, grind =]
theorem isDiscrepancyAdmissible_iff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J 𝕜} {b : EuclideanSpace 𝕜 I} {ε η : ℝ} {x : EuclideanSpace 𝕜 J} :
    A.IsDiscrepancyAdmissible b ε η x ↔ ‖A.toEuclideanLin x - b‖ ≤ η * ε := Iff.rfl

/-- An exact solution `A x_true = b_exact` is discrepancy-admissible for `b_exact + e` whenever
`‖e‖ ≤ ε` and `1 ≤ η`. -/
theorem IsDiscrepancyAdmissible.of_toEuclideanLin_eq {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {A : Matrix I J 𝕜} {b_exact e : EuclideanSpace 𝕜 I}
    {x_true : EuclideanSpace 𝕜 J} {ε η : ℝ}
    (hx : A.toEuclideanLin x_true = b_exact) (he : ‖e‖ ≤ ε) (hη : 1 ≤ η) :
    A.IsDiscrepancyAdmissible (b_exact + e) ε η x_true := by
  rw [isDiscrepancyAdmissible_iff, hx, sub_add_cancel_left, norm_neg]
  have hε : 0 ≤ ε := (norm_nonneg e).trans he
  calc ‖e‖ ≤ 1 * ε := by simpa using he
    _ ≤ η * ε := mul_le_mul_of_nonneg_right hη hε

/-- Any iterate satisfying Morozov's discrepancy principle for `b = b_exact + e` with `‖e‖ ≤ ε`
has exact-data residual bounded by `(η + 1) * ε`. -/
theorem IsDiscrepancyAdmissible.norm_toEuclideanLin_sub_exact_le {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] {A : Matrix I J 𝕜} {b_exact e : EuclideanSpace 𝕜 I}
    {x : EuclideanSpace 𝕜 J} {ε η : ℝ}
    (hdp : A.IsDiscrepancyAdmissible (b_exact + e) ε η x) (he : ‖e‖ ≤ ε) :
    ‖A.toEuclideanLin x - b_exact‖ ≤ (η + 1) * ε := by
  have hsplit : A.toEuclideanLin x - b_exact = (A.toEuclideanLin x - (b_exact + e)) + e := by abel
  calc ‖A.toEuclideanLin x - b_exact‖
      ≤ ‖A.toEuclideanLin x - (b_exact + e)‖ + ‖e‖ := hsplit ▸ norm_add_le _ _
    _ ≤ η * ε + ε := add_le_add (isDiscrepancyAdmissible_iff.mp hdp) he
    _ = (η + 1) * ε := by ring

end SVDNoiseAndDiscrepancy

/-! ### 6. Concrete separation witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` witnesses for shifted Krylov range restriction and successive QR shifting. -/
theorem exists_shifted_krylov_and_qr_chain_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    Module.End.krylovSubspace A.toEuclideanLin (A.toEuclideanLin b) 1 ≠
      Module.End.krylovSubspace A.toEuclideanLin b 1 ∧
      ∃ (Q : ∀ (s : ℕ), s ≤ 1 → Matrix (Fin (1 + s)) (Fin 1) ℝ)
        (R : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
        M.IsSuccessiveQRChain Q R := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  constructor
  · intro h
    have hmem : b ∈ Module.End.krylovSubspace A.toEuclideanLin (A.toEuclideanLin b) 1 := by
      rw [h]; exact Module.End.mem_krylovSubspace_self le_rfl
    rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    simp [A, b, toLpLin_apply, EuclideanSpace.single] at h0
  · obtain ⟨Q, R, _, _, hQR, _, _, _, _⟩ := exists_isSuccessiveQRChain (m := 1) (l := 1) M
    exact ⟨Q, R, hQR⟩

end Witnesses

end Matrix
