module

public import PaperLib.Analysis.Matrix.SchattenLipschitz.ProductBounds
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.Analysis.Matrix.SchattenDuhamel
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Schatten–Hölder Trace Inequalities and the Peierls–Bogoliubov Inequality

For finite-dimensional matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module
establishes:
1. **Matrix Schatten–Hölder trace inequalities**: conjugate-exponent trace bounds
   `‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B` (`Real.HolderConjugate p q` and
   `1 / p + 1 / q = 1`), and the `(1, ∞)` / `(∞, 1)` operator-norm boundary cases
   `‖(A * B).trace‖ ≤ schattenNorm 1 A * ‖B‖` and `‖(A * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B`,
   extending `PaperLib.Analysis.Matrix.SchattenLipschitz.ProductBounds`.
2. **Peierls–Bogoliubov inequality and equality characterization**: for any density matrix `ρ` and
   Hermitian `X`,
   `Real.exp (RCLike.re (ρ * X).trace) ≤ RCLike.re (ρ * NormedSpace.exp X).trace`, with equality
   if and only if `ρ * X = ((RCLike.re (ρ * X).trace : ℝ) : 𝕜) • ρ` (equivalently, `X` acts as
   a scalar on the support projection of `ρ`).
3. **Concrete `Fin 2` witnesses**: active equality and strict-inequality witnesses for the
   Peierls–Bogoliubov inequality.

## Main declarations

- `Matrix.norm_trace_mul_le_schattenNorm_of_holderConjugate`,
  `Matrix.norm_trace_mul_le_schattenNorm_one_mul_l2_opNorm`,
  `Matrix.norm_trace_mul_le_l2_opNorm_mul_schattenNorm_one`.
- `Matrix.IsDensityMatrix.exp_re_trace_mul_le_re_trace_exp`,
  `Matrix.IsDensityMatrix.re_trace_mul_le_log_re_trace_exp`,
  `Matrix.IsDensityMatrix.exp_re_trace_mul_eq_re_trace_exp_iff`,
  `Matrix.IsDensityMatrix.supportProj_mul_eq_smul_iff`.
- `Matrix.exists_peierlsBogoliubov_strict_and_eq_fin_two`.

## References

* Atirat Meunson, Tanapat Deesuwan, *Cumulant-based quantum relative Rényi functional*,
  arXiv:2606.31205 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open InnerProductSpace NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Matrix Schatten–Hölder Trace Inequalities -/

section SchattenHolder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Matrix Schatten–Hölder trace inequality** (`Real.HolderConjugate p q` form):
`‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B`. -/
theorem norm_trace_mul_le_schattenNorm_of_holderConjugate {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B :=
  (norm_trace_le_schattenNorm_one (A * B)).trans
    (schattenNorm_mul_le hpq.pos hpq.symm.pos zero_lt_one
      (by simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_one.symm) A B)

/-- Boundary Schatten–Hölder trace inequality (`p = 1, q = ∞`):
`‖(A * B).trace‖ ≤ schattenNorm 1 A * ‖B‖`. -/
theorem norm_trace_mul_le_schattenNorm_one_mul_l2_opNorm (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ schattenNorm 1 A * ‖B‖ :=
  (norm_trace_le_schattenNorm_one (A * B)).trans (schattenNorm_mul_le_mul_l2_opNorm zero_lt_one A B)

/-- Boundary Schatten–Hölder trace inequality (`p = ∞, q = 1`):
`‖(A * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_schattenNorm_one (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B :=
  (norm_trace_le_schattenNorm_one (A * B)).trans (schattenNorm_mul_le_l2_opNorm_mul zero_lt_one A B)

end SchattenHolder

/-! ### 2. Peierls–Bogoliubov Inequality and Equality Characterization -/

section PeierlsBogoliubov

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma scalar_exp_sub_tangent_nonneg (m x : ℝ) :
    0 ≤ Real.exp x - Real.exp m - Real.exp m * (x - m) := by
  have h := Real.add_one_le_exp (x - m)
  have hexp : Real.exp x = Real.exp m * Real.exp (x - m) := by
    rw [← Real.exp_add, add_sub_cancel]
  nlinarith [Real.exp_pos m]

private lemma scalar_exp_sub_tangent_eq_zero_iff (m x : ℝ) :
    Real.exp x - Real.exp m - Real.exp m * (x - m) = 0 ↔ x = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have hexp : Real.exp x = Real.exp m * Real.exp (x - m) := by
    rw [← Real.exp_add, add_sub_cancel]
  rw [hexp] at h
  have hmul : Real.exp m * (Real.exp (x - m) - ((x - m) + 1)) = 0 := by linarith
  have heq : Real.exp (x - m) = (x - m) + 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero m))
  by_contra hne
  exact (Real.add_one_lt_exp (sub_ne_zero.mpr hne)).ne' heq

private lemma re_trace_exp_sub_exp_re_trace_mul_eq_sum {ρ X : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hX : X.IsHermitian) :
    RCLike.re (ρ * NormedSpace.exp X).trace - Real.exp (RCLike.re (ρ * X).trace) =
      ∑ i, ∑ j,
        (hρ.isHermitian.eigenvalues i *
          ‖⟪hρ.isHermitian.eigenvectorBasis i, hX.eigenvectorBasis j⟫_𝕜‖ ^ 2) *
          (Real.exp (hX.eigenvalues j) - Real.exp (RCLike.re (ρ * X).trace) -
            Real.exp (RCLike.re (ρ * X).trace) *
              (hX.eigenvalues j - RCLike.re (ρ * X).trace)) := by
  let hρH := hρ.isHermitian
  set m : ℝ := RCLike.re (ρ * X).trace
  let u := hρH.eigenvectorBasis
  let v := hX.eigenvectorBasis
  let w : n → n → ℝ := fun i j ↦ hρH.eigenvalues i * ‖⟪u i, v j⟫_𝕜‖ ^ 2
  have hw_sum : ∑ i, ∑ j, w i j = 1 := by
    have htr := hρH.re_trace_cfc_mul_cfc hX (fun x ↦ x) (fun _ ↦ 1)
    rw [cfc_const_one ℝ X hX.isSelfAdjoint, mul_one, cfc_id' ℝ ρ hρH.isSelfAdjoint,
      hρ.re_trace] at htr
    simpa only [w, u, v, mul_one] using htr.symm
  have hm_sum : ∑ i, ∑ j, w i j * hX.eigenvalues j = m := by
    have htr := hρH.re_trace_cfc_mul_cfc hX (fun x ↦ x) (fun x ↦ x)
    rw [cfc_id' ℝ ρ hρH.isSelfAdjoint, cfc_id' ℝ X hX.isSelfAdjoint] at htr
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans htr.symm
    dsimp only [w, u, v]; ring
  have hexp_sum : RCLike.re (ρ * NormedSpace.exp X).trace =
      ∑ i, ∑ j, w i j * Real.exp (hX.eigenvalues j) := by
    have htr := hρH.re_trace_cfc_mul_cfc hX (fun x ↦ x) Real.exp
    rw [cfc_id' ℝ ρ hρH.isSelfAdjoint, hX.cfc_exp] at htr
    refine htr.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [w, u, v]; ring
  have hlin : (∑ i, ∑ j, w i j * (Real.exp (hX.eigenvalues j) - Real.exp m -
      Real.exp m * (hX.eigenvalues j - m))) =
      (∑ i, ∑ j, w i j * Real.exp (hX.eigenvalues j)) - Real.exp m * (∑ i, ∑ j, w i j) -
        Real.exp m * ((∑ i, ∑ j, w i j * hX.eigenvalues j) - m * (∑ i, ∑ j, w i j)) := by
    have hterm : ∀ i j,
        w i j * (Real.exp (hX.eigenvalues j) - Real.exp m - Real.exp m * (hX.eigenvalues j - m)) =
          w i j * Real.exp (hX.eigenvalues j) - Real.exp m * w i j -
            Real.exp m * (w i j * hX.eigenvalues j) + (Real.exp m * m) * w i j := fun i j ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  change RCLike.re (ρ * NormedSpace.exp X).trace - Real.exp m =
    ∑ i, ∑ j, w i j * (Real.exp (hX.eigenvalues j) - Real.exp m -
      Real.exp m * (hX.eigenvalues j - m))
  rw [hlin, hw_sum, hm_sum, ← hexp_sum]
  ring

/-- **Peierls–Bogoliubov inequality**: for any density matrix `ρ` and Hermitian `X`,
`Real.exp (RCLike.re (ρ * X).trace) ≤ RCLike.re (ρ * NormedSpace.exp X).trace`. -/
theorem IsDensityMatrix.exp_re_trace_mul_le_re_trace_exp {ρ X : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hX : X.IsHermitian) :
    Real.exp (RCLike.re (ρ * X).trace) ≤ RCLike.re (ρ * NormedSpace.exp X).trace := by
  have hnonneg :
      0 ≤ RCLike.re (ρ * NormedSpace.exp X).trace - Real.exp (RCLike.re (ρ * X).trace) := by
    rw [re_trace_exp_sub_exp_re_trace_mul_eq_sum hρ hX]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hρ.posSemidef.eigenvalues_nonneg i) (sq_nonneg _))
        (scalar_exp_sub_tangent_nonneg _ (hX.eigenvalues j))
  linarith

/-- Logarithmic Peierls–Bogoliubov inequality:
`RCLike.re (ρ * X).trace ≤ Real.log (RCLike.re (ρ * NormedSpace.exp X).trace)`. -/
theorem IsDensityMatrix.re_trace_mul_le_log_re_trace_exp {ρ X : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hX : X.IsHermitian) :
    RCLike.re (ρ * X).trace ≤ Real.log (RCLike.re (ρ * NormedSpace.exp X).trace) := by
  have hexp := hρ.exp_re_trace_mul_le_re_trace_exp hX
  have hpos : 0 < RCLike.re (ρ * NormedSpace.exp X).trace :=
    (Real.exp_pos _).trans_le hexp
  rw [← Real.exp_le_exp, Real.exp_log hpos]
  exact hexp

private lemma mul_pow_eq_smul_of_mul_eq_smul {ρ X : Matrix n n 𝕜} {c : 𝕜}
    (h : ρ * X = c • ρ) (k : ℕ) : ρ * X ^ k = c ^ k • ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, h, smul_smul, pow_succ, mul_comm]

private lemma mul_exp_eq_exp_smul_of_mul_eq_smul {ρ X : Matrix n n 𝕜} {m : ℝ}
    (h : ρ * X = ((m : ℝ) : 𝕜) • ρ) :
    ρ * NormedSpace.exp X = ((Real.exp m : ℝ) : 𝕜) • ρ := by
  have hcontL : Continuous (fun M : Matrix n n 𝕜 ↦ ρ * M) := continuous_const.mul continuous_id
  have hhasSumL : HasSum (fun k : ℕ ↦ ρ * (((k.factorial : 𝕜)⁻¹) • X ^ k))
      (ρ * NormedSpace.exp X) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) X).map
      (LinearMap.mul 𝕜 (Matrix n n 𝕜) ρ).toContinuousLinearMap hcontL
  have hReal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * m ^ k) (Real.exp m) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) m
  have hK : HasSum (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ * ((m : ℝ) : 𝕜) ^ k)
      ((Real.exp m : ℝ) : 𝕜) := by
    simpa only [Function.comp_def, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_mul,
      RCLike.ofReal_inv, RCLike.ofReal_natCast, RCLike.ofReal_pow] using
      hReal.map (algebraMap ℝ 𝕜) RCLike.continuous_ofReal
  refine hhasSumL.unique ((hK.smul_const ρ).congr_fun fun k ↦ ?_)
  rw [Matrix.mul_smul, mul_pow_eq_smul_of_mul_eq_smul h k, smul_smul]

/-- **Peierls–Bogoliubov equality characterization**: for a density matrix `ρ` and Hermitian `X`,
`Real.exp (RCLike.re (ρ * X).trace) = RCLike.re (ρ * NormedSpace.exp X).trace` holds if and only
if `ρ * X = ((RCLike.re (ρ * X).trace : ℝ) : 𝕜) • ρ`. -/
theorem IsDensityMatrix.exp_re_trace_mul_eq_re_trace_exp_iff {ρ X : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hX : X.IsHermitian) :
    Real.exp (RCLike.re (ρ * X).trace) = RCLike.re (ρ * NormedSpace.exp X).trace ↔
      ρ * X = ((RCLike.re (ρ * X).trace : ℝ) : 𝕜) • ρ := by
  refine ⟨fun heq ↦ ?_, fun hmul ↦ ?_⟩
  · let hρH := hρ.isHermitian
    set m : ℝ := RCLike.re (ρ * X).trace
    let u := hρH.eigenvectorBasis
    let v := hX.eigenvectorBasis
    let w : n → n → ℝ := fun i j ↦ hρH.eigenvalues i * ‖⟪u i, v j⟫_𝕜‖ ^ 2
    have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦
      mul_nonneg (hρ.posSemidef.eigenvalues_nonneg i) (sq_nonneg _)
    have hsum_zero : ∑ i, ∑ j, w i j *
        (Real.exp (hX.eigenvalues j) - Real.exp m - Real.exp m * (hX.eigenvalues j - m)) = 0 := by
      rw [← re_trace_exp_sub_exp_re_trace_mul_eq_sum hρ hX, ← heq, sub_self]
    have hterm_zero (i j : n) : w i j *
        (Real.exp (hX.eigenvalues j) - Real.exp m - Real.exp m * (hX.eigenvalues j - m)) = 0 := by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (hw_nn i' j') (scalar_exp_sub_tangent_nonneg m (hX.eigenvalues j'))).mp
        hsum_zero i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (hw_nn i j') (scalar_exp_sub_tangent_nonneg m (hX.eigenvalues j'))).mp
        hrow j (Finset.mem_univ j)
    have hlin : (ρ * X).toEuclideanLin = (((m : ℝ) : 𝕜) • ρ).toEuclideanLin := by
      refine v.toBasis.ext fun j ↦ u.repr.injective <| PiLp.ext fun i ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      rw [show (ρ * X).toEuclideanLin = ρ.toEuclideanLin ∘ₗ X.toEuclideanLin from
        toLpLin_mul_same (p := 2) ρ X, LinearMap.comp_apply,
        ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hρH.eq, map_smul]
      have hu_eig : ρ.toEuclideanLin (u i) = (hρH.eigenvalues i : 𝕜) • u i :=
        WithLp.ofLp_injective 2 (by
          simpa only [u, toLpLin_apply, WithLp.ofLp_smul,
            RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hρH.mulVec_eigenvectorBasis i)
      have hv_eig : X.toEuclideanLin (v j) = (hX.eigenvalues j : 𝕜) • v j :=
        WithLp.ofLp_injective 2 (by
          simpa only [v, toLpLin_apply, WithLp.ofLp_smul,
            RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hX.mulVec_eigenvectorBasis j)
      rw [hu_eig, hv_eig, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        LinearMap.smul_apply, inner_smul_right, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hρH.eq, hu_eig, inner_smul_left,
        RCLike.conj_ofReal]
      rcases (hρ.posSemidef.eigenvalues_nonneg i).eq_or_lt with hlam0 | hlam_pos
      · simp [← hlam0]
      · by_cases hij : ⟪u i, v j⟫_𝕜 = 0
        · simp [hij]
        · have hw_pos : 0 < w i j := mul_pos hlam_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hij))
          have hgap := (mul_eq_zero.mp (hterm_zero i j)).resolve_left hw_pos.ne'
          rw [(scalar_exp_sub_tangent_eq_zero_iff m (hX.eigenvalues j)).mp hgap]
          ring
    exact toEuclideanLin.injective hlin
  · rw [mul_exp_eq_exp_smul_of_mul_eq_smul hmul, trace_smul, smul_eq_mul, hρ.trace, mul_one,
      RCLike.ofReal_re]

/-- Support-projection equivalence for Peierls–Bogoliubov equality:
`(W * Wᴴ) * X = c • (W * Wᴴ)` if and only if `ρ * X = c • ρ`, where
`W = supportIsometry hρ.posSemidef`. -/
theorem IsDensityMatrix.supportProj_mul_eq_smul_iff {ρ X : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (c : 𝕜) :
    (supportIsometry hρ.posSemidef * (supportIsometry hρ.posSemidef)ᴴ) * X =
        c • (supportIsometry hρ.posSemidef * (supportIsometry hρ.posSemidef)ᴴ) ↔
      ρ * X = c • ρ := by
  let W := supportIsometry hρ.posSemidef
  let ρhat := supportState hρ.posSemidef
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hρ.posSemidef
  have hρeq : ρ = W * ρhat * Wᴴ := (supportIsometry_conj_supportState hρ.posSemidef).symm
  have hρhat_pd : ρhat.PosDef := posDef_supportState hρ.posSemidef
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Wᴴ * ((W * Wᴴ) * X) = Wᴴ * (c • (W * Wᴴ)) := congrArg (Wᴴ * ·) h
    simp only [← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_smul] at h1
    calc ρ * X = (W * ρhat * Wᴴ) * X := congrArg (· * X) hρeq
      _ = W * ρhat * (Wᴴ * X) := by simp only [Matrix.mul_assoc]
      _ = W * ρhat * (c • Wᴴ) := by rw [h1]
      _ = c • (W * ρhat * Wᴴ) := by simp only [Matrix.mul_smul]
      _ = c • ρ := congrArg (c • ·) hρeq.symm
  · have h1 : Wᴴ * (ρ * X) = Wᴴ * (c • ρ) := congrArg (Wᴴ * ·) h
    have hWρ : Wᴴ * ρ = ρhat * Wᴴ := by
      calc Wᴴ * ρ = Wᴴ * (W * ρhat * Wᴴ) := congrArg (Wᴴ * ·) hρeq
        _ = (Wᴴ * W) * ρhat * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = ρhat * Wᴴ := by rw [hW, Matrix.one_mul]
    rw [← Matrix.mul_assoc, hWρ, Matrix.mul_smul, hWρ, Matrix.mul_assoc] at h1
    obtain ⟨ρhat_inv, hinv⟩ := hρhat_pd.isUnit.exists_left_inv
    have h2 : ρhat_inv * (ρhat * (Wᴴ * X)) = ρhat_inv * (c • (ρhat * Wᴴ)) :=
      congrArg (ρhat_inv * ·) h1
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hinv,
      Matrix.one_mul] at h2
    change (W * Wᴴ) * X = c • (W * Wᴴ)
    calc (W * Wᴴ) * X = W * (Wᴴ * X) := Matrix.mul_assoc W Wᴴ X
      _ = W * (c • Wᴴ) := by rw [h2]
      _ = c • (W * Wᴴ) := Matrix.mul_smul W c Wᴴ

end PeierlsBogoliubov

/-! ### 3. Concrete `Fin 2` Active Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Active `Fin 2` equality and strict-inequality witnesses for the Peierls–Bogoliubov
inequality. -/
theorem exists_peierlsBogoliubov_strict_and_eq_fin_two :
    (∃ ρ X : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ X.IsHermitian ∧
        Real.exp (RCLike.re (ρ * X).trace) = RCLike.re (ρ * NormedSpace.exp X).trace) ∧
    (∃ ρ X : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ X.IsHermitian ∧
        Real.exp (RCLike.re (ρ * X).trace) < RCLike.re (ρ * NormedSpace.exp X).trace) := by
  let ρ0 : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hρ0 : ρ0.IsDensityMatrix := by
    simpa [ρ0] using (isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := 𝕜))
  let X0 : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have hX0 : X0.IsHermitian := isHermitian_one
  have heq : Real.exp (RCLike.re (ρ0 * X0).trace) =
      RCLike.re (ρ0 * NormedSpace.exp X0).trace :=
    (hρ0.exp_re_trace_mul_eq_re_trace_exp_iff hX0).mpr (by
      rw [Matrix.mul_one, hρ0.re_trace, RCLike.ofReal_one, one_smul])
  let X1 : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, -1]]
  have hX1 : X1.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X1, conjTranspose_apply]
  have hne : ρ0 * X1 ≠ ((RCLike.re (ρ0 * X1).trace : ℝ) : 𝕜) • ρ0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 0)) h
    simp [ρ0, X1, trace, diag, Fin.sum_univ_two, Matrix.mul_apply,
      RCLike.real_smul_eq_coe_mul] at h00
  exact ⟨⟨ρ0, X0, hρ0, hX0, heq⟩, ⟨ρ0, X1, hρ0, hX1, lt_of_le_of_ne
    (hρ0.exp_re_trace_mul_le_re_trace_exp hX1)
    ((hρ0.exp_re_trace_mul_eq_re_trace_exp_iff hX1).not.mpr hne)⟩⟩

end Witnesses

end Matrix
