module

public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.Analysis.Matrix.UnitaryOrbit.Polar
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Positive Semidefinite Trace-Power Inequalities and Weyl Additive Singular-Value Bounds

For finite matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module develops isometric
and block-diagonal trace/power invariance, Loewner monotonicity of positive real trace powers
`re Tr(A ^ p)` (`p > 0`), Peierls–Bogoliubov concavity of `A ↦ re Tr(A ^ s)` (`0 < s ≤ 1`),
superadditivity of `(re Tr(A ^ s)) ^ (1 / s)` for `0 < s ≤ 1` and subadditivity for `1 ≤ s`,
Weyl's additive singular-value inequalities for rectangular matrix sums, and `2 × 2` sharpness and
non-commuting positive semidefinite witnesses.

## Main declarations

- **Isometric & block-diagonal trace/power helpers**: `Matrix.trace_isometry_conj`,
  `Matrix.PosSemidef.trace_rpow_isometry_conj`, `Matrix.PosSemidef.re_trace_rpow_isometry_conj`,
  `Matrix.PosSemidef.schattenNorm_isometry_conj`, `Matrix.PosSemidef.blockDiagonal'_rpow`,
  `Matrix.PosSemidef.re_trace_blockDiagonal'_rpow`.
- **Loewner monotonicity of PSD trace powers**: `Matrix.PosSemidef.re_trace_rpow_mono`.
- **PSD trace-power concavity, superadditivity, and subadditivity**:
  `Matrix.concaveOn_posSemidef_re_trace_rpow`, `Matrix.PosSemidef.re_trace_rpow_one_div_add_ge`,
  `Matrix.PosSemidef.sum_re_trace_rpow_one_div_le`,
  `Matrix.PosSemidef.re_trace_rpow_one_div_add_le`,
  `Matrix.PosSemidef.re_trace_sum_rpow_one_div_le`.
- **Weyl additive singular-value inequalities**: `Matrix.singularValues_add_le`,
  `Matrix.singularValues_sum_le`.
- **Sharpness & non-commuting witnesses**: `Matrix.re_trace_rpow_sharpness_fin_two`,
  `Matrix.posSemidef_noncomm_re_trace_rpow_witness_fin_two`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*,
  arXiv:2011.13261 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder NNReal

namespace Matrix

/-! ### 1. Isometric and Block-Diagonal Trace and Power Helpers -/

section IsometryTrace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves the matrix trace. -/
theorem trace_isometry_conj {B : Matrix n n 𝕜} {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) :
    (U * B * Uᴴ).trace = B.trace := by
  rw [trace_mul_cycle, hU, Matrix.one_mul]

section DecidableM

variable [DecidableEq m]

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves `(B ^ p).trace` for positive
semidefinite `B` and `0 < p`. -/
theorem PosSemidef.trace_rpow_isometry_conj {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {p : ℝ} (hp : 0 < p) :
    ((U * B * Uᴴ) ^ p).trace = (B ^ p).trace := by
  rw [hB.rpow_isometry_conj hU hp, trace_isometry_conj hU]

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves `re ((B ^ p).trace)` for positive
semidefinite `B` and `0 < p`. -/
theorem PosSemidef.re_trace_rpow_isometry_conj {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {p : ℝ} (hp : 0 < p) :
    RCLike.re ((U * B * Uᴴ) ^ p).trace = RCLike.re (B ^ p).trace := by
  rw [hB.trace_rpow_isometry_conj hU hp]

/-- Isometric conjugation `U * B * Uᴴ` (`Uᴴ * U = 1`) preserves `Matrix.schattenNorm p` for
positive semidefinite `B` and `0 < p`. -/
theorem PosSemidef.schattenNorm_isometry_conj {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (U * B * Uᴴ) = schattenNorm p B := by
  have hUBU : (U * B * Uᴴ).PosSemidef := hB.mul_mul_conjTranspose_same U
  rw [schattenNorm_eq_re_trace_matrixAbs_rpow hp, schattenNorm_eq_re_trace_matrixAbs_rpow hp,
    hUBU.matrixAbs_eq, hB.matrixAbs_eq, hB.re_trace_rpow_isometry_conj hU hp]

end DecidableM

end IsometryTrace

section BlockDiagonalRpow

private lemma posSemidef_rpow_eq_cfc {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : M.PosSemidef) {p : ℝ} (hp : 0 < p) :
    M ^ p = cfc (fun t : ℝ ↦ t ^ p) M := by
  let q : ℝ≥0 := ⟨p, hp.le⟩
  have hq : 0 < q := hp
  change M ^ (q : ℝ) = _
  rw [← CFC.nnrpow_eq_rpow hq, CFC.nnrpow_eq_cfcₙ_real M q hM.nonneg,
    cfcₙ_eq_cfc (f := fun x : ℝ ↦ x ^ (q : ℝ)) (hf0 := Real.zero_rpow hp.ne')]
  rfl

variable {𝕜 α : Type*} {β : α → Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Positive real powers `CFC.rpow` (`0 < p`) commute with `Matrix.blockDiagonal'` on families of
positive semidefinite blocks. -/
theorem PosSemidef.blockDiagonal'_rpow {B : ∀ i, Matrix (β i) (β i) 𝕜}
    (hB : ∀ i, (B i).PosSemidef) {p : ℝ} (hp : 0 < p) :
    (blockDiagonal' B) ^ p = blockDiagonal' fun i ↦ (B i) ^ p := by
  have hBD : (blockDiagonal' B).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_blockDiagonal'_iff.mpr fun i ↦ (hB i).isHermitian) fun v ↦ ?_
    have hquad : star v ⬝ᵥ (blockDiagonal' B *ᵥ v) =
        ∑ i : α, star (fun j ↦ v ⟨i, j⟩) ⬝ᵥ (B i *ᵥ fun j ↦ v ⟨i, j⟩) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [blockDiagonal'_apply_eq]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [blockDiagonal'_apply_ne B j k hi'.symm, zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg (fun j ↦ v ⟨i, j⟩)
  let S : ∀ i : α, Matrix (Σ j : α, β j) (β i) 𝕜 := fun i ↦
    (1 : Matrix (Σ j : α, β j) (Σ j : α, β j) 𝕜).submatrix id (Sigma.mk i)
  have hmul_S (M : Matrix (Σ j : α, β j) (Σ j : α, β j) 𝕜) (i : α)
      (r : Σ j : α, β j) (c : β i) : (M * S i) r c = M r ⟨i, c⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, c⟩]
    · simp [S, Matrix.one_apply]
    · intro s _ hs
      dsimp only [S]
      rw [submatrix_apply, id_eq, Matrix.one_apply_ne hs, mul_zero]
    · intro hc; exact False.elim (hc (Finset.mem_univ _))
  have hinter_family (C : ∀ j, Matrix (β j) (β j) 𝕜) (i : α) :
      blockDiagonal' C * S i = S i * C i := by
    refine Matrix.ext fun ⟨k, r⟩ c ↦ ?_
    rw [hmul_S]
    rcases eq_or_ne k i with rfl | hne
    · rw [blockDiagonal'_apply_eq, Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [S, Matrix.one_apply]
      · intro x _ hxr
        have hne_sig : (⟨k, r⟩ : Σ j, β j) ≠ ⟨k, x⟩ := fun h ↦ hxr (sigma_mk_injective h).symm
        dsimp only [S]
        rw [submatrix_apply, id_eq, Matrix.one_apply_ne hne_sig, zero_mul]
      · intro hr; exact False.elim (hr (Finset.mem_univ _))
    · rw [blockDiagonal'_apply_ne C r c hne, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne_sig : (⟨k, r⟩ : Σ j, β j) ≠ ⟨i, x⟩ := fun h ↦ hne (congrArg Sigma.fst h)
      dsimp only [S]
      rw [submatrix_apply, id_eq, Matrix.one_apply_ne hne_sig, zero_mul]
  have hinter_rpow (i : α) : ((blockDiagonal' B) ^ p) * S i = S i * ((B i) ^ p) := by
    rw [posSemidef_rpow_eq_cfc hBD hp, posSemidef_rpow_eq_cfc (hB i) hp]
    exact hBD.isHermitian.cfc_mul_eq_mul_cfc (hB i).isHermitian (hinter_family B i) _
  refine Matrix.ext fun r ⟨i, c⟩ ↦ ?_
  rw [← hmul_S ((blockDiagonal' B) ^ p) i r c, hinter_rpow i,
    ← hinter_family (fun j ↦ (B j) ^ p) i, hmul_S]

/-- The real trace of `(blockDiagonal' B) ^ p` (`0 < p`) for positive semidefinite blocks `B i`
splits as the sum `∑ i, re Tr((B i) ^ p)`. -/
theorem PosSemidef.re_trace_blockDiagonal'_rpow {B : ∀ i, Matrix (β i) (β i) 𝕜}
    (hB : ∀ i, (B i).PosSemidef) {p : ℝ} (hp : 0 < p) :
    RCLike.re ((blockDiagonal' B) ^ p).trace = ∑ i, RCLike.re ((B i) ^ p).trace := by
  rw [PosSemidef.blockDiagonal'_rpow hB hp, trace_blockDiagonal', map_sum]

end BlockDiagonalRpow

/-! ### 2. Loewner Monotonicity of Positive Semidefinite Trace Powers -/

section LoewnerMonotonicity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma re_trace_rpow_eq_sum_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    RCLike.re (A ^ p).trace =
      ∑ k : Fin (Fintype.card n), (hA.isHermitian.eigenvalues₀ k) ^ p := by
  have habs := re_trace_matrixAbs_rpow hp A
  rw [hA.matrixAbs_eq] at habs
  rw [habs, ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
  refine Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ ?_
  have hi : (i : ℕ) = ((finCongr finrank_euclideanSpace i : Fin (Fintype.card n)) : ℕ) := rfl
  rw [hi, singularValues_toEuclideanLin_of_posSemidef hA]

/-- **Loewner monotonicity of positive semidefinite trace powers.** If `A` is positive semidefinite,
`A ≤ B`, and `0 < p`, then `re Tr(A ^ p) ≤ re Tr(B ^ p)`. -/
theorem PosSemidef.re_trace_rpow_mono {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hAB : A ≤ B) {p : ℝ} (hp : 0 < p) :
    RCLike.re (A ^ p).trace ≤ RCLike.re (B ^ p).trace := by
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hAB)
  rw [re_trace_rpow_eq_sum_eigenvalues₀ hA hp, re_trace_rpow_eq_sum_eigenvalues₀ hB hp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hquad (x : EuclideanSpace 𝕜 n) :
      RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := by
    have hdiff : (B - A).PosSemidef := le_iff.mp hAB
    have hpos : 0 ≤ RCLike.re ⟪(B - A).toEuclideanLin x, x⟫_𝕜 :=
      (isPositive_toEuclideanLin_iff.mpr hdiff).re_inner_nonneg_left x
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub] at hpos
    linarith
  have heig : hA.isHermitian.eigenvalues₀ k ≤ hB.isHermitian.eigenvalues₀ k :=
    LinearMap.IsSymmetric.eigenvalue_mono
      (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian)
      (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian)
      finrank_euclideanSpace hquad k
  exact Real.rpow_le_rpow (hA.eigenvalues₀_nonneg k) heig hp.le

end LoewnerMonotonicity

/-! ### 3. PSD Trace-Power Concavity, Superadditivity (`0 < s ≤ 1`), and Subadditivity (`1 ≤ s`) -/

section TracePowerMinkowski

private lemma posSemidef_sum_finset {𝕜 n ι : Type*} [RCLike 𝕜] (t : Finset ι)
    {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).PosSemidef) :
    (∑ k ∈ t, X k).PosSemidef := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert a t' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a t')).add
      (ih fun k hk ↦ hX k (Finset.mem_insert_of_mem hk))

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma re_trace_cfc_eq_sum_orthonormalBasis {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    (f : ℝ → ℝ) (u : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    RCLike.re (cfc f M).trace =
      ∑ i : n, RCLike.re ⟪(cfc f M).toEuclideanLin (u i), u i⟫_𝕜 := by
  simp_rw [re_inner_toEuclideanLin_cfc_eq_sum hM f]
  rw [Finset.sum_comm, hM.trace_cfc f, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, RCLike.ofReal_re]
  have hparseval : ∑ i : n, ‖⟪hM.eigenvectorBasis j, u i⟫_𝕜‖ ^ 2 = 1 := by
    simp_rw [norm_inner_symm]
    rw [u.sum_sq_norm_inner_right, hM.eigenvectorBasis.orthonormal.1 j, one_pow]
  rw [hparseval, mul_one]

private lemma re_inner_rpow_le_rpow_re_inner {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    RCLike.re ⟪(M ^ s).toEuclideanLin x, x⟫_𝕜 ≤
      (RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜) ^ s := by
  have hid : cfc (fun t : ℝ ↦ t) M = M := cfc_id' ℝ M hM.isHermitian.isSelfAdjoint
  have hM_re : RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 =
      ∑ j : n, ‖⟪hM.isHermitian.eigenvectorBasis j, x⟫_𝕜‖ ^ 2 *
        hM.isHermitian.eigenvalues j := by
    conv_lhs => rw [← hid]
    rw [re_inner_toEuclideanLin_cfc_eq_sum hM.isHermitian]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMs_re : RCLike.re ⟪(M ^ s).toEuclideanLin x, x⟫_𝕜 =
      ∑ j : n, ‖⟪hM.isHermitian.eigenvectorBasis j, x⟫_𝕜‖ ^ 2 *
        (hM.isHermitian.eigenvalues j) ^ s := by
    rw [CFC.rpow_eq_cfc_real hM.nonneg, re_inner_toEuclideanLin_cfc_eq_sum hM.isHermitian]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hMs_re, hM_re]
  have hw_sum : ∑ j : n, ‖⟪hM.isHermitian.eigenvectorBasis j, x⟫_𝕜‖ ^ 2 = 1 := by
    rw [hM.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right x, hx, one_pow]
  simpa only [smul_eq_mul] using (Real.concaveOn_rpow hs0.le hs1).le_map_sum
    (fun j _ ↦ sq_nonneg _) hw_sum (fun j _ ↦ hM.eigenvalues_nonneg j)

/-- **Peierls–Bogoliubov concavity of positive semidefinite trace powers.** For `0 < s ≤ 1`,
the functional `A ↦ re Tr(A ^ s)` is concave on `{A : Matrix n n 𝕜 | A.PosSemidef}`. -/
theorem concaveOn_posSemidef_re_trace_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosSemidef} (fun A ↦ RCLike.re (A ^ s).trace) := by
  refine ⟨fun X hX Y hY a b ha hb _ ↦ (hX.smul ha).add (hY.smul hb), ?_⟩
  intro X hX Y hY a b ha hb hab
  dsimp only
  simp only [smul_eq_mul]
  let Z : Matrix n n 𝕜 := a • X + b • Y
  have hZ : Z.PosSemidef := (hX.smul ha).add (hY.smul hb)
  let u := hZ.isHermitian.eigenvectorBasis
  have htrace (M : Matrix n n 𝕜) (hM : M.PosSemidef) :
      RCLike.re (M ^ s).trace = ∑ i : n, RCLike.re ⟪(M ^ s).toEuclideanLin (u i), u i⟫_𝕜 := by
    rw [CFC.rpow_eq_cfc_real hM.nonneg]
    exact re_trace_cfc_eq_sum_orthonormalBasis hM.isHermitian _ u
  change a * RCLike.re (X ^ s).trace + b * RCLike.re (Y ^ s).trace ≤ RCLike.re (Z ^ s).trace
  rw [htrace X hX, htrace Y hY, htrace Z hZ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu_norm : ‖u i‖ = 1 := u.orthonormal.1 i
  have hX_le := re_inner_rpow_le_rpow_re_inner hX hs0 hs1 hu_norm
  have hY_le := re_inner_rpow_le_rpow_re_inner hY hs0 hs1 hu_norm
  have hX_nn : 0 ≤ RCLike.re ⟪X.toEuclideanLin (u i), u i⟫_𝕜 :=
    (isPositive_toEuclideanLin_iff.mpr hX).re_inner_nonneg_left (u i)
  have hY_nn : 0 ≤ RCLike.re ⟪Y.toEuclideanLin (u i), u i⟫_𝕜 :=
    (isPositive_toEuclideanLin_iff.mpr hY).re_inner_nonneg_left (u i)
  have hZ_lin : RCLike.re ⟪Z.toEuclideanLin (u i), u i⟫_𝕜 =
      a * RCLike.re ⟪X.toEuclideanLin (u i), u i⟫_𝕜 +
        b * RCLike.re ⟪Y.toEuclideanLin (u i), u i⟫_𝕜 := by
    dsimp only [Z]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) a X, RCLike.real_smul_eq_coe_smul (K := 𝕜) b Y,
      map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_ofReal,
      map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  have hZ_eq : RCLike.re ⟪(Z ^ s).toEuclideanLin (u i), u i⟫_𝕜 =
      (RCLike.re ⟪Z.toEuclideanLin (u i), u i⟫_𝕜) ^ s := by
    have h1 : RCLike.re ⟪(Z ^ s).toEuclideanLin (u i), u i⟫_𝕜 =
        (hZ.isHermitian.eigenvalues i) ^ s := by
      rw [CFC.rpow_eq_cfc_real hZ.nonneg, re_inner_toEuclideanLin_cfc_eq_sum hZ.isHermitian]
      rw [Finset.sum_eq_single i]
      · simp [u, hu_norm]
      · intro j _ hji
        rw [orthonormal_iff_ite.mp u.orthonormal j i]
        simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h2 : RCLike.re ⟪Z.toEuclideanLin (u i), u i⟫_𝕜 = hZ.isHermitian.eigenvalues i := by
      conv_lhs => rw [← cfc_id' ℝ Z hZ.isHermitian.isSelfAdjoint]
      rw [re_inner_toEuclideanLin_cfc_eq_sum hZ.isHermitian]
      rw [Finset.sum_eq_single i]
      · simp [u, hu_norm]
      · intro j _ hji
        rw [orthonormal_iff_ite.mp u.orthonormal j i]
        simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [h1, h2]
  calc a * RCLike.re ⟪(X ^ s).toEuclideanLin (u i), u i⟫_𝕜 +
          b * RCLike.re ⟪(Y ^ s).toEuclideanLin (u i), u i⟫_𝕜
      ≤ a * (RCLike.re ⟪X.toEuclideanLin (u i), u i⟫_𝕜) ^ s +
          b * (RCLike.re ⟪Y.toEuclideanLin (u i), u i⟫_𝕜) ^ s :=
        add_le_add (mul_le_mul_of_nonneg_left hX_le ha) (mul_le_mul_of_nonneg_left hY_le hb)
    _ ≤ (a * RCLike.re ⟪X.toEuclideanLin (u i), u i⟫_𝕜 +
          b * RCLike.re ⟪Y.toEuclideanLin (u i), u i⟫_𝕜) ^ s := by
        simpa only [smul_eq_mul] using
          (Real.concaveOn_rpow hs0.le hs1).2 hX_nn hY_nn ha hb hab
    _ = RCLike.re ⟪(Z ^ s).toEuclideanLin (u i), u i⟫_𝕜 := by rw [← hZ_lin, hZ_eq]

private lemma re_trace_rpow_one_div_eq_schattenNorm {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {s : ℝ} (hs : 0 < s) :
    (RCLike.re (M ^ s).trace) ^ (1 / s) = schattenNorm s M := by
  have h := schattenNorm_eq_re_trace_matrixAbs_rpow hs M
  rw [hM.matrixAbs_eq] at h
  exact h.symm

private lemma re_trace_rpow_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) {s : ℝ} (hs : 0 < s) :
    0 ≤ RCLike.re (M ^ s).trace := by
  have h := re_trace_matrixAbs_rpow hs M
  rw [hM.matrixAbs_eq] at h
  rw [h]
  exact Finsupp.sum_nonneg fun i _ ↦ Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg i) s

private lemma re_trace_smul_rpow {M : Matrix n n 𝕜} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    {s : ℝ} (hs : 0 < s) :
    RCLike.re ((c • M) ^ s).trace = c ^ s * RCLike.re (M ^ s).trace := by
  have hcM : (c • M).PosSemidef := hM.smul hc
  have hnorm_eq (X : Matrix n n 𝕜) (hX : X.PosSemidef) :
      RCLike.re (X ^ s).trace = schattenNorm s X ^ s := by
    rw [← re_trace_rpow_one_div_eq_schattenNorm hX hs,
      ← Real.rpow_mul (re_trace_rpow_nonneg hX hs), one_div_mul_cancel hs.ne', Real.rpow_one]
  rw [hnorm_eq (c • M) hcM, hnorm_eq M hM, RCLike.real_smul_eq_coe_smul (K := 𝕜) c M,
    schattenNorm_smul hs, RCLike.norm_ofReal, abs_of_nonneg hc,
    Real.mul_rpow hc (schattenNorm_nonneg s M)]

/-- **Superadditivity of `(re Tr(A ^ s)) ^ (1 / s)` for `0 < s ≤ 1`.** For positive semidefinite
matrices `A, B : Matrix n n 𝕜` and `0 < s ≤ 1`,
`(re Tr(A ^ s)) ^ (1 / s) + (re Tr(B ^ s)) ^ (1 / s) ≤ (re Tr((A + B) ^ s)) ^ (1 / s)`. -/
theorem PosSemidef.re_trace_rpow_one_div_add_ge {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (RCLike.re (A ^ s).trace) ^ (1 / s) + (RCLike.re (B ^ s).trace) ^ (1 / s) ≤
      (RCLike.re ((A + B) ^ s).trace) ^ (1 / s) := by
  set TA := (RCLike.re (A ^ s).trace) ^ (1 / s)
  set TB := (RCLike.re (B ^ s).trace) ^ (1 / s)
  have hTA_nn : 0 ≤ TA := Real.rpow_nonneg (re_trace_rpow_nonneg hA hs0) _
  have hTB_nn : 0 ≤ TB := Real.rpow_nonneg (re_trace_rpow_nonneg hB hs0) _
  rcases eq_or_lt_of_le hTA_nn with hTA0 | hTA_pos
  · rw [← hTA0, zero_add]
    have hle : B ≤ A + B := le_iff.mpr (by simpa using hA)
    exact Real.rpow_le_rpow (re_trace_rpow_nonneg hB hs0)
      (hB.re_trace_rpow_mono hle hs0) (one_div_pos.mpr hs0).le
  · rcases eq_or_lt_of_le hTB_nn with hTB0 | hTB_pos
    · rw [← hTB0, add_zero]
      have hle : A ≤ A + B := le_iff.mpr (by simpa using hB)
      exact Real.rpow_le_rpow (re_trace_rpow_nonneg hA hs0)
        (hA.re_trace_rpow_mono hle hs0) (one_div_pos.mpr hs0).le
    · set S := TA + TB
      have hS_pos : 0 < S := add_pos hTA_pos hTB_pos
      set θ := TA / S
      have hθ0 : 0 ≤ θ := div_nonneg hTA_pos.le hS_pos.le
      have hθ1 : 0 ≤ 1 - θ := by
        have h1 : 1 - θ = TB / S := by
          dsimp only [θ, S]; field_simp [hS_pos.ne']; ring
        rw [h1]; exact div_nonneg hTB_pos.le hS_pos.le
      have hX : (TA⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr hTA_pos.le)
      have hY : (TB⁻¹ • B).PosSemidef := hB.smul (inv_nonneg.mpr hTB_pos.le)
      have hcomb : θ • (TA⁻¹ • A) + (1 - θ) • (TB⁻¹ • B) = S⁻¹ • (A + B) := by
        have h1 : θ * TA⁻¹ = S⁻¹ := by
          dsimp only [θ]; field_simp [hTA_pos.ne', hS_pos.ne']
        have h2 : (1 - θ) * TB⁻¹ = S⁻¹ := by
          have hsub : 1 - θ = TB / S := by
            dsimp only [θ, S]; field_simp [hS_pos.ne']; ring
          rw [hsub]; field_simp [hTB_pos.ne', hS_pos.ne']
        rw [smul_smul, smul_smul, h1, h2, smul_add]
      have hconc := (concaveOn_posSemidef_re_trace_rpow hs0 hs1).2 hX hY hθ0 hθ1
        (add_sub_cancel θ 1)
      dsimp only at hconc
      simp only [smul_eq_mul] at hconc
      rw [hcomb, re_trace_smul_rpow (hA.add hB) (inv_nonneg.mpr hS_pos.le) hs0,
        re_trace_smul_rpow hA (inv_nonneg.mpr hTA_pos.le) hs0,
        re_trace_smul_rpow hB (inv_nonneg.mpr hTB_pos.le) hs0] at hconc
      have hTA_pow : RCLike.re (A ^ s).trace = TA ^ s := by
        dsimp only [TA]
        rw [← Real.rpow_mul (re_trace_rpow_nonneg hA hs0), one_div_mul_cancel hs0.ne',
          Real.rpow_one]
      have hTB_pow : RCLike.re (B ^ s).trace = TB ^ s := by
        dsimp only [TB]
        rw [← Real.rpow_mul (re_trace_rpow_nonneg hB hs0), one_div_mul_cancel hs0.ne',
          Real.rpow_one]
      have hunitA : TA⁻¹ ^ s * RCLike.re (A ^ s).trace = 1 := by
        rw [hTA_pow, ← Real.mul_rpow (inv_nonneg.mpr hTA_pos.le) hTA_pos.le,
          inv_mul_cancel₀ hTA_pos.ne', Real.one_rpow]
      have hunitB : TB⁻¹ ^ s * RCLike.re (B ^ s).trace = 1 := by
        rw [hTB_pow, ← Real.mul_rpow (inv_nonneg.mpr hTB_pos.le) hTB_pos.le,
          inv_mul_cancel₀ hTB_pos.ne', Real.one_rpow]
      rw [hunitA, hunitB, mul_one, mul_one, add_sub_cancel, Real.inv_rpow hS_pos.le] at hconc
      have hSs_pos : 0 < S ^ s := Real.rpow_pos_of_pos hS_pos s
      have hSs_le : S ^ s ≤ RCLike.re ((A + B) ^ s).trace := by
        have hmul := mul_le_mul_of_nonneg_left hconc hSs_pos.le
        rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hSs_pos.ne', one_mul] at hmul
      calc S = (S ^ s) ^ (1 / s) := by
            rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
        _ ≤ (RCLike.re ((A + B) ^ s).trace) ^ (1 / s) :=
            Real.rpow_le_rpow hSs_pos.le hSs_le (one_div_pos.mpr hs0).le

/-- **Finite-sum superadditivity of `(re Tr(X k ^ s)) ^ (1 / s)` for `0 < s ≤ 1`.** -/
theorem PosSemidef.sum_re_trace_rpow_one_div_le {ι : Type*} (t : Finset ι)
    {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).PosSemidef) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∑ k ∈ t, (RCLike.re (X k ^ s).trace) ^ (1 / s) ≤
      (RCLike.re ((∑ k ∈ t, X k) ^ s).trace) ^ (1 / s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Real.rpow_nonneg (re_trace_rpow_nonneg PosSemidef.zero hs0) _
  | insert a t' ha ih =>
    have hXa : (X a).PosSemidef := hX a (Finset.mem_insert_self a t')
    have hXt' : ∀ k ∈ t', (X k).PosSemidef := fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih hXt')).trans
      (hXa.re_trace_rpow_one_div_add_ge (posSemidef_sum_finset t' hXt') hs0 hs1)

/-- **Subadditivity of `(re Tr(A ^ s)) ^ (1 / s)` for `1 ≤ s`.** For positive semidefinite
matrices `A, B : Matrix n n 𝕜` and `1 ≤ s`,
`(re Tr((A + B) ^ s)) ^ (1 / s) ≤ (re Tr(A ^ s)) ^ (1 / s) + (re Tr(B ^ s)) ^ (1 / s)`. -/
theorem PosSemidef.re_trace_rpow_one_div_add_le {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ} (hs : 1 ≤ s) :
    (RCLike.re ((A + B) ^ s).trace) ^ (1 / s) ≤
      (RCLike.re (A ^ s).trace) ^ (1 / s) + (RCLike.re (B ^ s).trace) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [re_trace_rpow_one_div_eq_schattenNorm (hA.add hB) hs0,
    re_trace_rpow_one_div_eq_schattenNorm hA hs0,
    re_trace_rpow_one_div_eq_schattenNorm hB hs0]
  exact schattenNorm_add_le hs A B

/-- **Finite-sum subadditivity of `(re Tr(X k ^ s)) ^ (1 / s)` for `1 ≤ s`.** -/
theorem PosSemidef.re_trace_sum_rpow_one_div_le {ι : Type*} (t : Finset ι)
    {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).PosSemidef) {s : ℝ} (hs : 1 ≤ s) :
    (RCLike.re ((∑ k ∈ t, X k) ^ s).trace) ^ (1 / s) ≤
      ∑ k ∈ t, (RCLike.re (X k ^ s).trace) ^ (1 / s) := by
  classical
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      re_trace_rpow_one_div_eq_schattenNorm PosSemidef.zero hs0, schattenNorm_zero hs0]
  | insert a t' ha ih =>
    have hXa : (X a).PosSemidef := hX a (Finset.mem_insert_self a t')
    have hXt' : ∀ k ∈ t', (X k).PosSemidef := fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hXa.re_trace_rpow_one_div_add_le (posSemidef_sum_finset t' hXt') hs).trans
      (add_le_add le_rfl (ih hXt'))

end TracePowerMinkowski

/-! ### 4. Weyl Additive Singular-Value Inequalities -/

section WeylSingularValues

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Weyl's additive singular-value inequality for two rectangular matrices.** For any
`A, B : Matrix m n 𝕜` and indices `j, k : ℕ`,
`σ_{j + k}(A + B) ≤ σ_j(A) + σ_k(B)`. -/
theorem singularValues_add_le (A B : Matrix m n 𝕜) (j k : ℕ) :
    (A + B).toEuclideanLin.singularValues (j + k) ≤
      A.toEuclideanLin.singularValues j + B.toEuclideanLin.singularValues k := by
  let S : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  let T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
    LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hST : S + T = LinearMap.toContinuousLinearMap (A + B).toEuclideanLin := by
    ext x; simp [S, T]
  have hle : ((S + T).singularValue (j + k) : ℝ) ≤
      (S.singularValue j : ℝ) + (T.singularValue k : ℝ) := by
    exact_mod_cast S.singularValue_add_index_le T j k
  rw [hST, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hle
  simpa only [S, T, LinearMap.coe_toContinuousLinearMap] using hle

/-- **Weyl's additive singular-value inequality for finite sums of rectangular matrices.** For any
`t : Finset ι`, `A : ι → Matrix m n 𝕜`, and `j : ι → ℕ`,
`σ_{∑ i ∈ t, j i}(∑ i ∈ t, A i) ≤ ∑ i ∈ t, σ_{j i}(A i)`. -/
theorem singularValues_sum_le {ι : Type*} (t : Finset ι) (A : ι → Matrix m n 𝕜) (j : ι → ℕ) :
    (∑ i ∈ t, A i).toEuclideanLin.singularValues (∑ i ∈ t, j i) ≤
      ∑ i ∈ t, (A i).toEuclideanLin.singularValues (j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t' hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (singularValues_add_le (A i) (∑ x ∈ t', A x) (j i) (∑ x ∈ t', j x)).trans
      (add_le_add le_rfl ih)

end WeylSingularValues

/-! ### 5. Exponent-Sharpness and Non-Commuting Positive Semidefinite Witnesses -/

section Witnesses

private lemma diagonal_zero_one_rpow_fin_two {d : Fin 2 → ℝ}
    (hd : ∀ i, d i = 0 ∨ d i = 1) {s : ℝ} (hs : 0 < s) :
    (diagonal d) ^ s = diagonal d := by
  have hpsd : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by
    rcases hd i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [CFC.rpow_eq_cfc_real hpsd.nonneg]
  have hcongr : cfc (fun t : ℝ ↦ t ^ s) (diagonal d) = cfc (fun t : ℝ ↦ t) (diagonal d) := by
    refine cfc_congr fun t ht ↦ ?_
    rw [spectrum_diagonal] at ht
    rcases ht with ⟨i, rfl⟩
    rcases hd i with h0 | h1
    · rw [h0, Real.zero_rpow hs.ne']
    · rw [h1, Real.one_rpow]
  rw [hcongr, cfc_id' ℝ (diagonal d) hpsd.isHermitian.isSelfAdjoint]

/-- **Exponent-sharpness witness on `Fin 2`.** For `A = diag(1, 0)` and `B = diag(0, 1)`,
superadditivity strictly fails at `s = 2` (`√2 < 2`) and subadditivity strictly fails at
`s = 1 / 2` (`2 < 4`), confirming that `s ≤ 1` in `PosSemidef.re_trace_rpow_one_div_add_ge` and
`1 ≤ s` in `PosSemidef.re_trace_rpow_one_div_add_le` are sharp. -/
theorem re_trace_rpow_sharpness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    A.PosSemidef ∧ B.PosSemidef ∧
      (RCLike.re ((A + B) ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) <
        (RCLike.re (A ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) +
          (RCLike.re (B ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) ∧
      (RCLike.re (A ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) +
          (RCLike.re (B ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) <
        (RCLike.re ((A + B) ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hA_01 : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 0 ∨ (![1, 0] : Fin 2 → ℝ) i = 1 := by
    intro i; fin_cases i <;> simp
  have hB_01 : ∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i = 0 ∨ (![0, 1] : Fin 2 → ℝ) i = 1 := by
    intro i; fin_cases i <;> simp
  have hA_psd : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB_psd : B.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAB : A + B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have htrA : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_two]
  have htrB : B.trace = 1 := by simp [B, Matrix.trace, Fin.sum_univ_two]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
  refine ⟨hA_psd, hB_psd, ?_, ?_⟩
  · rw [hAB, CFC.one_rpow, diagonal_zero_one_rpow_fin_two hA_01 two_pos,
      diagonal_zero_one_rpow_fin_two hB_01 two_pos, htr1, htrA, htrB]
    simp only [RCLike.re_to_real, Real.one_rpow]
    have hlt_sq : ((2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 < (1 + 1 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq
  · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    rw [hAB, CFC.one_rpow, diagonal_zero_one_rpow_fin_two hA_01 hhalf,
      diagonal_zero_one_rpow_fin_two hB_01 hhalf, htr1, htrA, htrB]
    simp only [RCLike.re_to_real, Real.one_rpow]
    norm_num

/-- **Non-commuting `Fin 2` complex positive semidefinite witness** satisfying both
`PosSemidef.re_trace_rpow_one_div_add_ge` (`s = 1 / 2`) and
`PosSemidef.re_trace_rpow_one_div_add_le` (`s = 2`) with `A * B ≠ B * A`. -/
theorem posSemidef_noncomm_re_trace_rpow_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
        (RCLike.re (A ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) +
            (RCLike.re (B ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) ≤
          (RCLike.re ((A + B) ^ (1 / 2 : ℝ)).trace) ^ (1 / (1 / 2 : ℝ)) ∧
        (RCLike.re ((A + B) ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) ≤
          (RCLike.re (A ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) +
            (RCLike.re (B ^ (2 : ℝ)).trace) ^ (1 / (2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then ![1, Complex.I] j else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C
  have hA : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self C
  have hne : A * B ≠ B * A := by
    intro hcomm
    have h01 := congr_fun₂ hcomm 0 1
    simp only [A, B, C, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply,
      of_apply] at h01
    simp at h01
  exact ⟨A, B, hA, hB, hne,
    hA.re_trace_rpow_one_div_add_ge hB (by norm_num) (by norm_num),
    hA.re_trace_rpow_one_div_add_le hB (by norm_num)⟩

end Witnesses

end Matrix
