module

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Modulus, Courant–Fischer Singular Values, Schatten Quasinorms, and p-Numerical Radius

This module develops finite-dimensional matrix Schatten `p`-quasinorms (`p > 0`), the matrix
`p`-numerical radius, and the supporting functional calculus, Courant–Fischer max–min, and
operator-concavity infrastructure over `RCLike` fields `𝕜` and over `ℂ`.

All singular values reuse Mathlib's `LinearMap.singularValues` via `Matrix.toEuclideanLin`,
operator moduli and powers reuse `CFC.abs` and `CFC.rpow`, classical numerical radii reuse
`Matrix.numericalRadius`, and for `1 ≤ p < ∞` the Schatten quasinorm agrees with
`TauCeti.UnitarilyInvariantSeminorm.schatten`.

## Main declarations

- **Modulus, real powers, and Kittaneh mixed Cauchy–Schwarz**: `Matrix.posSemidef_abs`,
  `Matrix.isHermitian_abs`, `Matrix.abs_mul_self`, `Matrix.abs_of_posSemidef`,
  `Matrix.norm_toEuclideanLin_abs`, `Matrix.singularValues_toEuclideanLin_of_posSemidef`,
  `Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs`, `Matrix.norm_abs`,
  `Matrix.posSemidef_cfc_of_nonneg`, `Matrix.posSemidef_rpow`, `Matrix.norm_rpow_of_pos`,
  `Matrix.re_inner_toEuclideanLin_cfc_eq_sum`,
  `Matrix.norm_inner_toEuclideanLin_sq_le_re_inner_cfc`.
- **Courant–Fischer for singular values**:
  `Matrix.singularValues_toEuclideanLin_eq_sSup_sInf_sphere`,
  `Matrix.singularValues_toEuclideanLin_le_of_norm_sq_le_re_inner`.
- **Matrix Schatten `p`-quasinorm (`p > 0`)**: `Matrix.schattenNorm` (`_def`, `_nonneg`, `_zero`,
  `_eq_zero_iff`, `_smul`, `_conjTranspose`, `_unitary_mul`, `_mul_unitary`, `_eq_tauCeti_schatten`,
  `_add_le`, `_eq_re_trace_rpow`, `_one`, `_two_sq`, `_two_sq_eq_re_trace_conjTranspose_mul`,
  `_anti_left`, `l2_opNorm_le_schattenNorm`, `_le_card_rpow_mul_l2_opNorm`,
  `tendsto_schattenNorm_atTop`).
- **Matrix `p`-numerical radius & Yamazaki's formula**:
  `Matrix.coe_realPart_eq_half_add_conjTranspose`, `Matrix.pNumericalRadius` (`_def`,
  `_eq_sSup_realPart`, `_nonneg`, `_zero`, `_le_iff`, `schattenNorm_realPart_le_pNumericalRadius`,
  `numericalRadius_eq_sSup_l2_opNorm_realPart`, `numericalRadius_le_pNumericalRadius`,
  `_le_card_rpow_mul_numericalRadius`, `tendsto_pNumericalRadius_atTop`).
- **Operator concavity power-mean bound & `Fin 2` witnesses**:
  `Matrix.PosSemidef.l2_opNorm_half_rpow_add_rpow_le`, `Matrix.schattenNorm_one_fin_two`,
  `Matrix.pNumericalRadius_one_fin_two`, `Matrix.schattenNorm_single_zero_one_fin_two`,
  `Matrix.pNumericalRadius_single_zero_one_fin_two`,
  `Matrix.exists_numericalRadius_lt_pNumericalRadius_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder ComplexStarModule
open scoped ENNReal

namespace Matrix

private lemma tendsto_card_rpow_one_div_mul (n : Type*) [Fintype n] [Nonempty n] (a : ℝ) :
    Tendsto (fun p : ℝ ↦ (Fintype.card n : ℝ) ^ (1 / p) * a) atTop (𝓝 a) := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : Tendsto (fun p : ℝ ↦ (Fintype.card n : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
    have hcomp : Tendsto ((fun x : ℝ ↦ (Fintype.card n : ℝ) ^ x) ∘ fun p : ℝ ↦ 1 / p)
        atTop (𝓝 ((Fintype.card n : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hcard.ne').tendsto.comp
        (tendsto_inv_atTop_zero.congr fun p ↦ (one_div p).symm)
    simpa only [Function.comp_def, Real.rpow_zero] using hcomp
  simpa only [one_mul] using h1.mul tendsto_const_nhds

/-! ### Matrix Modulus, Real Powers, and Mixed Cauchy–Schwarz -/

section ModulusAndRpow

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

section AbsBasic

attribute [local instance] Classical.decEq

/-- The matrix modulus `CFC.abs A = √(Aᴴ * A)` is positive semidefinite. -/
theorem posSemidef_abs (A : Matrix n n 𝕜) : (CFC.abs A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)

/-- The matrix modulus `CFC.abs A` is Hermitian. -/
theorem isHermitian_abs (A : Matrix n n 𝕜) : (CFC.abs A).IsHermitian :=
  (posSemidef_abs A).isHermitian

/-- The square of the matrix modulus is the source Gram matrix: `|A| * |A| = Aᴴ * A`. -/
theorem abs_mul_self (A : Matrix n n 𝕜) : CFC.abs A * CFC.abs A = Aᴴ * A := by
  simpa [star_eq_conjTranspose] using CFC.abs_mul_abs A

/-- A positive semidefinite matrix equals its own modulus: `|A| = A`. -/
theorem abs_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) : CFC.abs A = A :=
  CFC.abs_of_nonneg A hA.nonneg

end AbsBasic

variable [DecidableEq n]

/-- The matrix modulus preserves Euclidean vector norms pointwise: `‖|A| x‖ = ‖A x‖`. -/
theorem norm_toEuclideanLin_abs (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(CFC.abs A).toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
  have hinner (B : Matrix n n 𝕜) :
      ((‖B.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) =
        ⟪x, (Bᴴ * B).toEuclideanLin x⟫_𝕜 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      B.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x
  have hsq : ‖(CFC.abs A).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
    exact_mod_cast (show ((‖(CFC.abs A).toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) =
        ((‖A.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) by
      rw [hinner (CFC.abs A), hinner A, (isHermitian_abs A).eq, abs_mul_self])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a positive semidefinite matrix `A`, the decreasing singular values of `A.toEuclideanLin`
coincide with `hA.isHermitian.eigenvalues₀`. -/
theorem singularValues_toEuclideanLin_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (k : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues k = hA.isHermitian.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b i) =
        ((hA.isHermitian.eigenvalues₀ i ^ 2 : ℝ) : 𝕜) • b i := by
    have h1 : A.toEuclideanLin (b i) = (hA.isHermitian.eigenvalues₀ i : 𝕜) • b i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq, h1, smul_smul, ← RCLike.ofReal_mul, sq]
  have hanti : Antitone fun i : Fin (Fintype.card n) ↦ hA.isHermitian.eigenvalues₀ i ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hA.eigenvalues₀_nonneg _)
      (hA.isHermitian.eigenvalues₀_antitone hij) 2
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb k
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (hA.eigenvalues₀_nonneg k)).mp hsq

/-- The singular values of `A.toEuclideanLin` coincide with the eigenvalues of `CFC.abs A`. -/
theorem singularValues_toEuclideanLin_eq_eigenvalues₀_abs (A : Matrix n n 𝕜)
    (k : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues k = (isHermitian_abs A).eigenvalues₀ k := by
  rw [← LinearMap.singularValues_eq_of_norm_apply_eq (norm_toEuclideanLin_abs A)]
  exact singularValues_toEuclideanLin_of_posSemidef (posSemidef_abs A) k

/-- The matrix modulus has the same Euclidean operator norm as `A`: `‖CFC.abs A‖ = ‖A‖`. -/
@[simp]
theorem norm_abs (A : Matrix n n 𝕜) : ‖CFC.abs A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self (CFC.abs A), (isHermitian_abs A).eq,
    abs_mul_self, l2_opNorm_conjTranspose_mul_self A]

/-- If `f` is nonnegative on `spectrum ℝ A`, then `cfc f A` is positive semidefinite. -/
theorem posSemidef_cfc_of_nonneg {A : Matrix n n 𝕜} {f : ℝ → ℝ}
    (hf : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) : (cfc f A).PosSemidef :=
  nonneg_iff_posSemidef.mp (cfc_nonneg (a := A) (f := f) hf)

/-- Every real power `A ^ r` defined via the continuous functional calculus is positive
semidefinite. -/
theorem posSemidef_rpow (A : Matrix n n 𝕜) (r : ℝ) : (A ^ r).PosSemidef :=
  nonneg_iff_posSemidef.mp CFC.rpow_nonneg

/-- For a positive semidefinite matrix `A` and `r > 0`, `‖A ^ r‖ = ‖A‖ ^ r`. -/
theorem norm_rpow_of_pos {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ} (hr : 0 < r) :
    ‖A ^ r‖ = ‖A‖ ^ r := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, Subsingleton.elim ((0 : Matrix n n 𝕜) ^ r) 0, norm_zero,
      Real.zero_rpow hr.ne']
  · rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
      hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    set v : n → 𝕜 := RCLike.ofReal ∘ (fun x : ℝ ↦ x ^ r) ∘ hA.isHermitian.eigenvalues
    have hvi (i : n) : ‖v i‖ = hA.isHermitian.eigenvalues i ^ r := by
      simp [v, abs_of_nonneg (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)).mpr fun i ↦ ?_
      rw [hvi]
      exact Real.rpow_le_rpow (hA.eigenvalues_nonneg i)
        (by simpa [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)] using
          norm_le_pi_norm hA.isHermitian.eigenvalues i) hr.le
    · have hle : ‖hA.isHermitian.eigenvalues‖ ≤ ‖v‖ ^ (1 / r) := by
        refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).mpr fun i ↦ ?_
        rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
        calc hA.isHermitian.eigenvalues i
            = (hA.isHermitian.eigenvalues i ^ r) ^ (1 / r) := by
              rw [← Real.rpow_mul (hA.eigenvalues_nonneg i), mul_one_div_cancel hr.ne',
                Real.rpow_one]
          _ ≤ ‖v‖ ^ (1 / r) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)
                (hvi i ▸ norm_le_pi_norm v i) (one_div_pos.mpr hr).le
      calc ‖hA.isHermitian.eigenvalues‖ ^ r
          ≤ (‖v‖ ^ (1 / r)) ^ r := Real.rpow_le_rpow (norm_nonneg _) hle hr.le
        _ = ‖v‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Spectral expansion of `re ⟪cfc f A x, x⟫` in the eigenbasis of a Hermitian matrix `A`. -/
theorem re_inner_toEuclideanLin_cfc_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪(cfc f A).toEuclideanLin x, x⟫_𝕜 =
      ∑ i : n, f (hA.eigenvalues i) * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let w := hA.eigenvectorBasis.reindex e.symm
  have hw (k : Fin (Fintype.card n)) :
      (cfc f A).toEuclideanLin (w k) = (f (hA.eigenvalues (e k)) : 𝕜) • w k := by
    refine hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (WithLp.ofLp_injective 2 ?_)
    simpa only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm, toLpLin_apply,
      WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
      hA.mulVec_eigenvectorBasis (e k)
  rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (cfc f A).toEuclideanLin w hw x]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  simp only [w, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.reindex_apply, Equiv.symm_symm]

/-- **Matrix Kittaneh mixed Cauchy–Schwarz inequality.** For any square matrix `A` over `𝕜`
and real functions `f, g` with `f t * g t = t` for `t ≥ 0`,
`‖⟪A x, y⟫‖² ≤ re ⟪(f²)(|A|) x, x⟫ * re ⟪(g²)(|Aᴴ|) y, y⟫`. -/
theorem norm_inner_toEuclideanLin_sq_le_re_inner_cfc (A : Matrix n n 𝕜) {f g : ℝ → ℝ}
    (hfg : ∀ t, 0 ≤ t → f t * g t = t) (x y : EuclideanSpace 𝕜 n) :
    ‖⟪A.toEuclideanLin x, y⟫_𝕜‖ ^ 2 ≤
      RCLike.re ⟪(cfc (fun t ↦ f t ^ 2) (CFC.abs A)).toEuclideanLin x, x⟫_𝕜 *
        RCLike.re ⟪(cfc (fun t ↦ g t ^ 2) (CFC.abs Aᴴ)).toEuclideanLin y, y⟫_𝕜 := by
  let T := A.toEuclideanLin; let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  let v := T.rightSingularBasis
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hTv (i : Fin d) : T (v i) = ((T.singularValues i : ℝ) : 𝕜) • w i := by
    rw [T.apply_rightSingularBasis i]
    rcases eq_or_ne (T.singularValues i) 0 with hσ | hσ
    · simp [hσ]
    · rw [hw i i rfl hσ]
  have hAAw (i : Fin d) :
      (A * Aᴴ).toEuclideanLin (w i) = ((T.singularValues i ^ 2 : ℝ) : 𝕜) • w i := by
    have hcomp : (A * Aᴴ).toEuclideanLin = T ∘ₗ LinearMap.adjoint T := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) A Aᴴ
    rw [hcomp]
    rcases eq_or_ne (T.singularValues i) 0 with hσ | hσ
    · have hker : LinearMap.adjoint T (w i) = 0 := by
        apply ext_inner_left 𝕜; intro z
        rw [LinearMap.adjoint_inner_right, inner_zero_right, T.apply_eq_sum_singularValues_smul z,
          sum_inner]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases eq_or_ne (T.singularValues j) 0 with hσj | hσj
        · simp [hσj]
        · have hij : j ≠ i := fun h ↦ hσj (h ▸ hσ)
          rw [← hw j j rfl hσj, inner_smul_left, inner_smul_left,
            orthonormal_iff_ite.mp w.orthonormal j i]; simp [hij]
      simp [hσ, hker]
    · rw [hw i i rfl hσ]; exact T.self_comp_adjoint_leftSingularVector i
  have habs_apply (B : Matrix n n 𝕜) (u : EuclideanSpace 𝕜 n) {σ : ℝ} (hσ : 0 ≤ σ)
      (hgram : (Bᴴ * B).toEuclideanLin u = ((σ ^ 2 : ℝ) : 𝕜) • u) :
      (CFC.abs B).toEuclideanLin u = (σ : 𝕜) • u := by
    have hG := posSemidef_conjTranspose_mul_self B
    have habs_eq : CFC.abs B = cfc Real.sqrt (Bᴴ * B) := by
      rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hG.nonneg, cfcₙ_eq_cfc]
    rw [habs_eq, hG.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt hgram,
      Real.sqrt_sq hσ]
  have hv_abs (i : Fin d) :
      (cfc (fun t ↦ f t ^ 2) (CFC.abs A)).toEuclideanLin (v i) =
        ((f (T.singularValues i) ^ 2 : ℝ) : 𝕜) • v i := by
    refine (isHermitian_abs A).toEuclideanLin_cfc_apply_of_apply_eq_smul _
      (habs_apply A (v i) (T.singularValues_nonneg i) ?_)
    have hcomp : (Aᴴ * A).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Aᴴ A
    rw [hcomp]; exact T.adjoint_comp_self_rightSingularBasis i
  have hw_abs (i : Fin d) :
      (cfc (fun t ↦ g t ^ 2) (CFC.abs Aᴴ)).toEuclideanLin (w i) =
        ((g (T.singularValues i) ^ 2 : ℝ) : 𝕜) • w i :=
    (isHermitian_abs Aᴴ).toEuclideanLin_cfc_apply_of_apply_eq_smul _
      (habs_apply Aᴴ (w i) (T.singularValues_nonneg i) (by simpa using hAAw i))
  have hre_x : RCLike.re ⟪(cfc (fun t ↦ f t ^ 2) (CFC.abs A)).toEuclideanLin x, x⟫_𝕜 =
      ∑ i : Fin d, (|f (T.singularValues i)| * ‖v.repr x i‖) ^ 2 := by
    rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ v hv_abs x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs]
  have hre_y : RCLike.re ⟪(cfc (fun t ↦ g t ^ 2) (CFC.abs Aᴴ)).toEuclideanLin y, y⟫_𝕜 =
      ∑ i : Fin d, (|g (T.singularValues i)| * ‖w.repr y i‖) ^ 2 := by
    rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ w hw_abs y]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs]
  have hinner : ⟪T x, y⟫_𝕜 =
      ∑ i : Fin d, ((T.singularValues i : ℝ) : 𝕜) * star (v.repr x i) * w.repr y i := by
    conv_lhs => rw [← v.sum_repr' x]
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hTv i, inner_smul_left, inner_smul_left, RCLike.conj_ofReal, ← RCLike.star_def,
      v.repr_apply_apply, w.repr_apply_apply]; ring
  have hbound : ‖⟪T x, y⟫_𝕜‖ ≤ ∑ i : Fin d,
      (|f (T.singularValues i)| * ‖v.repr x i‖) *
        (|g (T.singularValues i)| * ‖w.repr y i‖) := by
    rw [hinner]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hσ := T.singularValues_nonneg i
    have hprod : T.singularValues i = |f (T.singularValues i)| * |g (T.singularValues i)| := by
      rw [← abs_mul, hfg _ hσ, abs_of_nonneg hσ]
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hσ, norm_star]
    conv_lhs => rw [hprod]
    exact le_of_eq (by ring)
  rw [hre_x, hre_y]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end ModulusAndRpow

/-! ### Courant–Fischer Max–Min Theorem for Matrix Singular Values -/

section CourantFischerSingularValues

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Courant–Fischer max–min characterization of matrix singular values.** For any rectangular
matrix `A : Matrix m n 𝕜` and `k : Fin (Fintype.card n)`, the `k`-th decreasing singular value
equals `sup_{dim M = k + 1} inf_{x ∈ M, ‖x‖ = 1} ‖A x‖`. -/
theorem singularValues_toEuclideanLin_eq_sSup_sInf_sphere (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues k =
      sSup { sInf { ‖A.toEuclideanLin x‖ |
          (x : EuclideanSpace 𝕜 n) (_ : x ∈ M) (_ : ‖x‖ = 1) } |
        (M : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (_ : Module.finrank 𝕜 M = k.val + 1) } := by
  let T := A.toEuclideanLin; let hG := T.isSymmetric_adjoint_comp_self
  have hnorm_sq (x : EuclideanSpace 𝕜 n) :
      RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫_𝕜 = ‖T x‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have hσ_sq : T.singularValues k ^ 2 = hG.eigenvalues finrank_euclideanSpace k :=
    T.sq_singularValues_fin finrank_euclideanSpace k
  have hupper (M : Submodule 𝕜 (EuclideanSpace 𝕜 n))
      (hM : Module.finrank 𝕜 M = k.val + 1) :
      sInf { ‖T x‖ | (x : EuclideanSpace 𝕜 n) (_ : x ∈ M) (_ : ‖x‖ = 1) } ≤
        T.singularValues k := by
    obtain ⟨x, hxM, hx1, hxle⟩ :=
      hG.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k M hM
    rw [hnorm_sq x, ← hσ_sq] at hxle
    have hbdd :
        BddBelow { ‖T y‖ | (y : EuclideanSpace 𝕜 n) (_ : y ∈ M) (_ : ‖y‖ = 1) } :=
      ⟨0, by rintro _ ⟨y, -, -, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd ⟨x, hxM, hx1, rfl⟩).trans
      ((sq_le_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp hxle)
  obtain ⟨M₀, hM₀, hM₀_low⟩ :=
    hG.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  have houter_bdd :
      BddAbove { sInf { ‖T x‖ | (x : EuclideanSpace 𝕜 n) (_ : x ∈ M) (_ : ‖x‖ = 1) } |
        (M : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (_ : Module.finrank 𝕜 M = k.val + 1) } :=
    ⟨T.singularValues k, by rintro _ ⟨M, hM, rfl⟩; exact hupper M hM⟩
  refine le_antisymm ?_
    (csSup_le ⟨_, M₀, hM₀, rfl⟩ (by rintro _ ⟨M, hM, rfl⟩; exact hupper M hM))
  obtain ⟨x₀, hx₀M, hx₀1, -⟩ :=
    hG.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k M₀ hM₀
  have hM₀_inf : T.singularValues k ≤
      sInf { ‖T x‖ | (x : EuclideanSpace 𝕜 n) (_ : x ∈ M₀) (_ : ‖x‖ = 1) } := by
    refine le_csInf ⟨‖T x₀‖, x₀, hx₀M, hx₀1, rfl⟩ ?_
    rintro _ ⟨x, hxM, hx1, rfl⟩
    have hxge := hM₀_low x hxM hx1
    rw [hnorm_sq x, ← hσ_sq] at hxge
    exact (sq_le_sq₀ (T.singularValues_nonneg _) (norm_nonneg _)).mp hxge
  exact hM₀_inf.trans (le_csSup houter_bdd ⟨M₀, hM₀, rfl⟩)

/-- **Quadratic-form domination of singular values.** If `0 ≤ c`, `B` is positive semidefinite,
and `‖A x‖² ≤ c * re ⟪B x, x⟫` for all `x`, then `σₖ(A) ≤ √c * √(σₖ(B))`. -/
theorem singularValues_toEuclideanLin_le_of_norm_sq_le_re_inner
    {A : Matrix m n 𝕜} {B : Matrix n n 𝕜} {c : ℝ} (hc : 0 ≤ c) (hB : B.PosSemidef)
    (h : ∀ x : EuclideanSpace 𝕜 n,
      ‖A.toEuclideanLin x‖ ^ 2 ≤ c * RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜) (k : ℕ) :
    A.toEuclideanLin.singularValues k ≤ √c * √(B.toEuclideanLin.singularValues k) := by
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · let k' : Fin (Fintype.card n) := ⟨k, hk⟩
    have hG := A.toEuclideanLin.isSymmetric_adjoint_comp_self
    have hBs := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    obtain ⟨V, hV, hAV⟩ :=
      hG.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k'
    obtain ⟨x, hxV, hx1, hBx⟩ :=
      hBs.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k' V hV
    have hAx := hAV x hxV hx1
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq] at hAx
    have hsq : A.toEuclideanLin.singularValues k ^ 2 ≤
        (√c * √(B.toEuclideanLin.singularValues k)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (B.toEuclideanLin.singularValues_nonneg k),
        A.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace hk,
        singularValues_toEuclideanLin_of_posSemidef hB k']
      calc hG.eigenvalues finrank_euclideanSpace k' ≤ ‖A.toEuclideanLin x‖ ^ 2 := hAx
        _ ≤ c * RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := h x
        _ ≤ c * hBs.eigenvalues finrank_euclideanSpace k' := mul_le_mul_of_nonneg_left hBx hc
    exact (sq_le_sq₀ (A.toEuclideanLin.singularValues_nonneg k) (by positivity)).mp hsq
  · rw [A.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace])]
    positivity

end CourantFischerSingularValues

/-! ### Matrix Schatten `p`-Quasinorm (`p > 0`) -/

section SchattenNorm

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **matrix Schatten `p`-quasinorm** `(∑ᵢ σᵢ(A)^p)^(1 / p)` for any real exponent `p`
(meaningful for `p > 0`, and a unitarily invariant norm agreeing with
`TauCeti.UnitarilyInvariantSeminorm.schatten` for `1 ≤ p`). -/
def schattenNorm (p : ℝ) (A : Matrix m n 𝕜) : ℝ :=
  (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)

/-- Definitional expansion of `Matrix.schattenNorm`. -/
theorem schattenNorm_def (p : ℝ) (A : Matrix m n 𝕜) :
    schattenNorm p A =
      (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) := rfl

private lemma sum_singularValues_rpow_nonneg (p : ℝ) (A : Matrix m n 𝕜) :
    0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p :=
  Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
    Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p

/-- The Schatten `p`-quasinorm is nonnegative for every exponent `p : ℝ`. -/
theorem schattenNorm_nonneg (p : ℝ) (A : Matrix m n 𝕜) : 0 ≤ schattenNorm p A :=
  Real.rpow_nonneg (sum_singularValues_rpow_nonneg p A) _

/-- The Schatten `p`-quasinorm of the zero matrix is `0` for `p > 0`. -/
@[simp]
theorem schattenNorm_zero {p : ℝ} (hp : 0 < p) : schattenNorm p (0 : Matrix m n 𝕜) = 0 := by
  simp [schattenNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Definiteness of `Matrix.schattenNorm`: for `p > 0`, `schattenNorm p A = 0 ↔ A = 0`. -/
@[simp]
theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜} :
    schattenNorm p A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schattenNorm_zero hp⟩
  have hsum_zero : ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p = 0 :=
    (Real.rpow_eq_zero (sum_singularValues_rpow_nonneg p A) (one_div_pos.mpr hp).ne').mp h
  have hall (i : Fin (Fintype.card n)) : A.toEuclideanLin.singularValues i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg j) p).mp hsum_zero i
      (Finset.mem_univ i)
    exact (Real.rpow_eq_zero (A.toEuclideanLin.singularValues_nonneg i) hp.ne').mp hi
  have hsing : A.toEuclideanLin.singularValues = 0 := by
    ext i
    rcases lt_or_ge i (Fintype.card n) with hi | hi
    · exact hall ⟨i, hi⟩
    · exact A.toEuclideanLin.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace])
  exact toEuclideanLin.map_eq_zero_iff.mp (A.toEuclideanLin.singularValues_eq_zero_iff.mp hsing)

/-- Positive homogeneity: `‖c • A‖_p = ‖c‖ * ‖A‖_p` for `p > 0`. -/
theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (A : Matrix m n 𝕜) :
    schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  rw [schattenNorm_def, schattenNorm_def]
  have hterm :
      ∑ i : Fin (Fintype.card n), ((c • A).toEuclideanLin.singularValues i) ^ p =
        ‖c‖ ^ p * ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.singularValues_smul, smul_apply, smul_eq_mul,
      Real.mul_rpow (norm_nonneg c) (A.toEuclideanLin.singularValues_nonneg i)]
  rw [hterm, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (sum_singularValues_rpow_nonneg p A),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma sum_fin_card_singularValues {M : Type*} [AddCommMonoid M] (A : Matrix m n 𝕜)
    (f : ℝ → M) (hf : f 0 = 0) :
    ∑ i : Fin (Fintype.card n), f (A.toEuclideanLin.singularValues i) =
      A.toEuclideanLin.singularValues.sum fun _ s ↦ f s := by
  rw [← A.toEuclideanLin.sum_fin_singularValues f hf]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by simp

/-- Invariance under conjugate transposition: `‖Aᴴ‖_p = ‖A‖_p` for `p > 0`. -/
@[simp]
theorem schattenNorm_conjTranspose [DecidableEq m] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  rw [schattenNorm_def, schattenNorm_def]; congr 1
  have hf0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  rw [sum_fin_card_singularValues Aᴴ (fun s ↦ s ^ p) hf0,
    sum_fin_card_singularValues A (fun s ↦ s ^ p) hf0,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Left multiplication by a unitary matrix preserves `Matrix.schattenNorm`. -/
theorem schattenNorm_unitary_mul [DecidableEq m] (p : ℝ)
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    schattenNorm p ((U : Matrix m m 𝕜) * A) = schattenNorm p A := by
  simp only [schattenNorm_def, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.schattenNorm`. -/
theorem schattenNorm_mul_unitary (p : ℝ) (A : Matrix m n 𝕜) (U : unitaryGroup n 𝕜) :
    schattenNorm p (A * (U : Matrix n n 𝕜)) = schattenNorm p A := by
  simp only [schattenNorm_def, singularValues_toEuclideanLin_mul_unitary]

/-- **Bridge to TauCeti's Schatten seminorms.** For `1 ≤ p < ∞`, `schattenNorm p.toReal A`
agrees with `TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
theorem schattenNorm_eq_tauCeti_schatten {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : Matrix m n 𝕜) :
    schattenNorm p.toReal A =
      TauCeti.UnitarilyInvariantSeminorm.schatten
        𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) p A.toEuclideanLin := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp, schattenNorm_def]; congr 1
  exact sum_fin_card_singularValues A (fun s ↦ s ^ p.toReal) (Real.zero_rpow hp0.ne')

/-- Triangle inequality for `Matrix.schattenNorm` in the norm regime `1 ≤ p`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n 𝕜) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have h (X : Matrix m n 𝕜) :=
    htoReal ▸ schattenNorm_eq_tauCeti_schatten (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top X
  rw [h (A + B), h A, h B, map_add]; exact map_add_le_add _ _ _

/-- Trace-power formula for square matrices: `‖A‖_p = (re Tr(|A|^p))^(1 / p)`. -/
theorem schattenNorm_eq_re_trace_rpow (p : ℝ) (A : Matrix n n 𝕜) :
    schattenNorm p A = (RCLike.re (((CFC.abs A) ^ p).trace)) ^ (1 / p) := by
  rw [schattenNorm_def]; congr 1
  rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg A), (isHermitian_abs A).trace_cfc, map_sum]
  refine Fintype.sum_equiv
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _ fun k ↦ ?_
  rw [RCLike.ofReal_re, (isHermitian_abs A).eigenvalues_apply_equivOfCardEq,
    singularValues_toEuclideanLin_eq_eigenvalues₀_abs]

/-- At `p = 1`, the Schatten norm equals the sum of the singular values (nuclear norm). -/
theorem schattenNorm_one (A : Matrix m n 𝕜) :
    schattenNorm 1 A = ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i := by
  simp [schattenNorm_def]

/-- At `p = 2`, the squared Schatten norm equals the sum of squared singular values. -/
theorem schattenNorm_two_sq (A : Matrix m n 𝕜) :
    schattenNorm 2 A ^ 2 = ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2 := by
  rw [schattenNorm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (sum_singularValues_rpow_nonneg 2 A)]; norm_num

/-- At `p = 2`, the squared Schatten norm equals `re Tr(Aᴴ * A)` (the squared Frobenius norm). -/
theorem schattenNorm_two_sq_eq_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    schattenNorm 2 A ^ 2 = RCLike.re (Aᴴ * A).trace := by
  classical
  rw [schattenNorm_two_sq]
  have htr : (Aᴴ * A).trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n)
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,
      show toEuclideanLin Aᴴ ∘ₗ toEuclideanLin A = toEuclideanLin (Aᴴ * A) from
        (toLpLin_mul_same (p := 2) Aᴴ A).symm, toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (Aᴴ * A) (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  rw [htr, LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq _
    A.toEuclideanLin.rightSingularBasis, RCLike.ofReal_re]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by
    simp [LinearMap.norm_apply_rightSingularBasis]

/-- **Monotonicity in the exponent `p`.** For `0 < p ≤ q`, `‖A‖_q ≤ ‖A‖_p`. -/
theorem schattenNorm_anti_left {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (A : Matrix m n 𝕜) :
    schattenNorm q A ≤ schattenNorm p A := by
  have hq : 0 < q := hp.trans_le hpq
  rcases eq_or_ne A 0 with rfl | hA
  · simp [hp, hq]
  set s := schattenNorm p A
  have hs_pos : 0 < s :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm ((schattenNorm_eq_zero_iff hp).not.mpr hA))
  have hs_pow : ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p = s ^ p := by
    simp only [s, schattenNorm_def, ← Real.rpow_mul (sum_singularValues_rpow_nonneg p A),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hle_s (i : Fin (Fintype.card n)) : A.toEuclideanLin.singularValues i ≤ s := by
    have h1 : (A.toEuclideanLin.singularValues i) ^ p ≤ s ^ p := hs_pow ▸
      Finset.single_le_sum (fun (j : Fin (Fintype.card n)) _ ↦
        Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg j) p) (Finset.mem_univ i)
    exact (Real.rpow_le_rpow_iff (A.toEuclideanLin.singularValues_nonneg i) hs_pos.le hp).mp h1
  have hdiv_sum :
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i / s) ^ q ≤ 1 := by
    calc ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i / s) ^ q
        ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i / s) ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases eq_or_lt_of_le (A.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
          · rw [← h0, zero_div, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge
              (div_pos hpos hs_pos) ((div_le_one hs_pos).mpr (hle_s i)) hpq
      _ = (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) / s ^ p := by
          simp_rw [Real.div_rpow (A.toEuclideanLin.singularValues_nonneg _) hs_pos.le,
            ← Finset.sum_div]
      _ = 1 := by rw [hs_pow, div_self (Real.rpow_pos_of_pos hs_pos p).ne']
  have hsum_q :
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ q ≤ s ^ q := by
    rw [← div_le_one (Real.rpow_pos_of_pos hs_pos q), Finset.sum_div]
    simpa only [← Real.div_rpow (A.toEuclideanLin.singularValues_nonneg _) hs_pos.le]
      using hdiv_sum
  rw [schattenNorm_def]
  calc (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ q) ^ (1 / q)
      ≤ (s ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (sum_singularValues_rpow_nonneg q A) hsum_q (one_div_pos.mpr hq).le
    _ = s := by rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- The Schatten `p`-quasinorm dominates the Euclidean operator norm for `p > 0`. -/
theorem l2_opNorm_le_schattenNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    ‖A‖ ≤ schattenNorm p A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, norm_zero]; exact schattenNorm_nonneg p 0
  · have hle :
        ‖A‖ ^ p ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p := by
      rw [l2_opNorm_eq_singularValues_zero]
      exact Finset.single_le_sum (fun (i : Fin (Fintype.card n)) _ ↦
        Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
        (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)))
    rw [schattenNorm_def]
    calc ‖A‖ = (‖A‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg A), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg A) p) hle (one_div_pos.mpr hp).le

/-- Upper norm comparison: `‖A‖_p ≤ (Fintype.card n)^(1 / p) * ‖A‖` for `p > 0`. -/
theorem schattenNorm_le_card_rpow_mul_l2_opNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNorm p A ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖A‖ := by
  have hsum : ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p ≤
      (Fintype.card n : ℝ) * ‖A‖ ^ p := by
    calc ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p
        ≤ ∑ _i : Fin (Fintype.card n), ‖A‖ ^ p :=
          Finset.sum_le_sum fun i _ ↦ l2_opNorm_eq_singularValues_zero A ▸
            Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i)
              (A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)) hp.le
      _ = (Fintype.card n : ℝ) * ‖A‖ ^ p := by simp
  rw [schattenNorm_def]
  calc (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)
      ≤ ((Fintype.card n : ℝ) * ‖A‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_singularValues_rpow_nonneg p A) hsum (one_div_pos.mpr hp).le
    _ = (Fintype.card n : ℝ) ^ (1 / p) * ‖A‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg A) p),
          ← Real.rpow_mul (norm_nonneg A), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- As `p → ∞`, `schattenNorm p A` converges to the Euclidean operator norm `‖A‖`. -/
theorem tendsto_schattenNorm_atTop (A : Matrix m n 𝕜) :
    Tendsto (fun p : ℝ ↦ schattenNorm p A) atTop (𝓝 ‖A‖) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, norm_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using (schattenNorm_zero hp).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_card_rpow_one_div_mul n ‖A‖) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using l2_opNorm_le_schattenNorm hp A
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using
        schattenNorm_le_card_rpow_mul_l2_opNorm hp A

end SchattenNorm

/-! ### Matrix `p`-Numerical Radius and Yamazaki's Formula -/

section PNumericalRadius

/-- The Hermitian (real) part `ℜ A` of a complex matrix equals `(1 / 2) • (A + Aᴴ)`. -/
theorem coe_realPart_eq_half_add_conjTranspose {n : Type*} (A : Matrix n n ℂ) :
    (ℜ A : Matrix n n ℂ) = (1 / 2 : ℂ) • (A + Aᴴ) := by
  rw [realPart_apply_coe, star_eq_conjTranspose]; ext i j; simp [Complex.real_smul, mul_add]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **matrix `p`-numerical radius** `w_p(A) = sup_{|c| = 1} ‖ℜ(c • A)‖_p` (`p > 0`). -/
def pNumericalRadius (p : ℝ) (A : Matrix n n ℂ) : ℝ :=
  sSup { schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) | (c : ℂ) (_ : ‖c‖ = 1) }

/-- Definitional expansion of `Matrix.pNumericalRadius`. -/
theorem pNumericalRadius_def (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) |
        (c : ℂ) (_ : ‖c‖ = 1) } := rfl

/-- Formulation of `Matrix.pNumericalRadius` via the star-module real part `ℜ (c • A)`. -/
theorem pNumericalRadius_eq_sSup_realPart (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  simp only [pNumericalRadius_def, coe_realPart_eq_half_add_conjTranspose]

private lemma isHermitian_half_add_conjTranspose {m : Type*} (A : Matrix m m ℂ) :
    ((1 / 2 : ℂ) • (A + Aᴴ)).IsHermitian := by
  rw [← coe_realPart_eq_half_add_conjTranspose]; exact (ℜ A).property

private lemma norm_half_add_conjTranspose_le (A : Matrix n n ℂ) :
    ‖(1 / 2 : ℂ) • (A + Aᴴ)‖ ≤ ‖A‖ := by
  have h1 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  calc ‖(1 / 2 : ℂ) • (A + Aᴴ)‖ = (1 / 2 : ℝ) * ‖A + Aᴴ‖ := by rw [norm_smul, h1]
    _ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᴴ‖) := by gcongr; exact norm_add_le A Aᴴ
    _ = ‖A‖ := by rw [l2_opNorm_conjTranspose]; ring

private lemma bddAbove_schattenNorm_realPart_set {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ) :
    BddAbove { schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) |
      (c : ℂ) (_ : ‖c‖ = 1) } := by
  refine ⟨(Fintype.card n : ℝ) ^ (1 / p) * ‖A‖, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  calc schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ))
      ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖(1 / 2 : ℂ) • (c • A + (c • A)ᴴ)‖ :=
        schattenNorm_le_card_rpow_mul_l2_opNorm hp _
    _ ≤ (Fintype.card n : ℝ) ^ (1 / p) * ‖c • A‖ :=
        mul_le_mul_of_nonneg_left (norm_half_add_conjTranspose_le (c • A))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Fintype.card n : ℝ) ^ (1 / p) * ‖A‖ := by rw [norm_smul, hc, one_mul]

/-- The `p`-numerical radius is nonnegative for every `p : ℝ`. -/
theorem pNumericalRadius_nonneg (p : ℝ) (A : Matrix n n ℂ) : 0 ≤ pNumericalRadius p A :=
  Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact schattenNorm_nonneg p _)

/-- Every rotated Hermitian part `ℜ (c • A)` (`‖c‖ = 1`) has Schatten norm at most
`pNumericalRadius p A`. -/
theorem schattenNorm_realPart_le_pNumericalRadius {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) ≤ pNumericalRadius p A :=
  le_csSup (bddAbove_schattenNorm_realPart_set hp A) ⟨c, hc, rfl⟩

/-- Upper-bound characterization of `Matrix.pNumericalRadius` for `p > 0`. -/
theorem pNumericalRadius_le_iff {p : ℝ} (hp : 0 < p) {A : Matrix n n ℂ} {r : ℝ} :
    pNumericalRadius p A ≤ r ↔
      ∀ c : ℂ, ‖c‖ = 1 →
        schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) ≤ r :=
  ⟨fun h c hc ↦ (schattenNorm_realPart_le_pNumericalRadius hp A hc).trans h,
   fun h ↦ csSup_le ⟨_, 1, norm_one, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)⟩

/-- The `p`-numerical radius of the zero matrix is `0` for `p > 0`. -/
@[simp]
theorem pNumericalRadius_zero {p : ℝ} (hp : 0 < p) :
    pNumericalRadius p (0 : Matrix n n ℂ) = 0 :=
  le_antisymm ((pNumericalRadius_le_iff hp).mpr fun c _ ↦ by simp [hp])
    (pNumericalRadius_nonneg p 0)

/-- **Yamazaki's formula** for the numerical radius: `w(A) = sup_{|c| = 1} ‖ℜ(c • A)‖`. -/
theorem numericalRadius_eq_sSup_l2_opNorm_realPart (A : Matrix n n ℂ) :
    A.numericalRadius =
      sSup { ‖(1 / 2 : ℂ) • (c • A + (c • A)ᴴ)‖ | (c : ℂ) (_ : ‖c‖ = 1) } := by
  let S := { ‖(1 / 2 : ℂ) • (c • A + (c • A)ᴴ)‖ | (c : ℂ) (_ : ‖c‖ = 1) }
  have hinner_re (B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
      ⟪x, ((1 / 2 : ℂ) • (B + Bᴴ)).toEuclideanLin x⟫_ℂ =
        ((⟪x, B.toEuclideanLin x⟫_ℂ).re : ℂ) := by
    have him : (⟪x, ((1 / 2 : ℂ) • (B + Bᴴ)).toEuclideanLin x⟫_ℂ).im = 0 := by
      have hadj : ⟪x, ((1 / 2 : ℂ) • (B + Bᴴ)).toEuclideanLin x⟫_ℂ =
          star ⟪x, ((1 / 2 : ℂ) • (B + Bᴴ)).toEuclideanLin x⟫_ℂ := by
        conv_lhs => rw [← (isHermitian_half_add_conjTranspose B).eq]
        rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          Complex.star_def, inner_conj_symm]
      exact Complex.conj_eq_iff_im.mp hadj.symm
    exact Complex.ext
      (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
        (B.re_inner_hermitianPart x).symm)
      (by rw [Complex.ofReal_im]; exact him)
  have hle (c : ℂ) (hc : ‖c‖ = 1) :
      ‖(1 / 2 : ℂ) • (c • A + (c • A)ᴴ)‖ ≤ A.numericalRadius := by
    rw [← (isHermitian_half_add_conjTranspose (c • A)).numericalRadius_eq_l2_opNorm]
    refine (numericalRadius_le_iff A.numericalRadius_nonneg).mpr fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [hinner_re (c • A) x, Complex.norm_real, Real.norm_eq_abs, map_smul, LinearMap.smul_apply,
      inner_smul_right]
    calc |(c * ⟪x, A.toEuclideanLin x⟫_ℂ).re|
        ≤ ‖c * ⟪x, A.toEuclideanLin x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖⟪x, A.toEuclideanLin x⟫_ℂ‖ := by rw [norm_mul, hc, one_mul]
      _ ≤ A.numericalRadius :=
          norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
  have hbdd : BddAbove S := ⟨A.numericalRadius, by rintro _ ⟨c, hc, rfl⟩; exact hle c hc⟩
  have hsSup_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _)
  refine le_antisymm ?_
    (csSup_le ⟨_, 1, norm_one, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hle c hc))
  refine (numericalRadius_le_iff hsSup_nonneg).mpr fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  set w : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  rcases eq_or_ne w 0 with hw | hw
  · simpa [hw] using hsSup_nonneg
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set c : ℂ := star w / (‖w‖ : ℂ)
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_real, div_self hw_pos.ne']
  have hcw : c * w = (‖w‖ : ℂ) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
  let H := (1 / 2 : ℂ) • (c • A + (c • A)ᴴ)
  have hre_cw : ⟪x, H.toEuclideanLin x⟫_ℂ = (‖w‖ : ℂ) := by
    rw [hinner_re (c • A) x, map_smul, LinearMap.smul_apply, inner_smul_right, hcw,
      Complex.ofReal_re]
  calc ‖w‖ = ‖((‖w‖ : ℂ))‖ := by simp [Complex.norm_real]
    _ = ‖⟪x, H.toEuclideanLin x⟫_ℂ‖ := by rw [hre_cw]
    _ ≤ H.numericalRadius :=
        norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
    _ = ‖H‖ := (isHermitian_half_add_conjTranspose (c • A)).numericalRadius_eq_l2_opNorm
    _ ≤ sSup S := le_csSup hbdd ⟨c, hc, rfl⟩

/-- The `p`-numerical radius dominates the classical numerical radius for `p > 0`. -/
theorem numericalRadius_le_pNumericalRadius {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ) :
    A.numericalRadius ≤ pNumericalRadius p A := by
  rw [numericalRadius_eq_sSup_l2_opNorm_realPart]
  refine csSup_le ⟨_, 1, norm_one, rfl⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  exact (l2_opNorm_le_schattenNorm hp _).trans (schattenNorm_realPart_le_pNumericalRadius hp A hc)

/-- Upper comparison: `w_p(A) ≤ (Fintype.card n)^(1 / p) * w(A)` for `p > 0`. -/
theorem pNumericalRadius_le_card_rpow_mul_numericalRadius {p : ℝ} (hp : 0 < p)
    (A : Matrix n n ℂ) :
    pNumericalRadius p A ≤ (Fintype.card n : ℝ) ^ (1 / p) * A.numericalRadius := by
  refine (pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_
  have hle : ‖(1 / 2 : ℂ) • (c • A + (c • A)ᴴ)‖ ≤ A.numericalRadius := by
    rw [numericalRadius_eq_sSup_l2_opNorm_realPart]
    refine le_csSup ⟨‖A‖, ?_⟩ ⟨c, hc, rfl⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (norm_half_add_conjTranspose_le (d • A)).trans_eq (by rw [norm_smul, hd, one_mul])
  exact (schattenNorm_le_card_rpow_mul_l2_opNorm hp _).trans
    (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- As `p → ∞`, `pNumericalRadius p A` converges to the classical numerical radius `w(A)`. -/
theorem tendsto_pNumericalRadius_atTop (A : Matrix n n ℂ) :
    Tendsto (fun p : ℝ ↦ pNumericalRadius p A) atTop (𝓝 A.numericalRadius) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, numericalRadius_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using (pNumericalRadius_zero hp).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_card_rpow_one_div_mul n A.numericalRadius) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using
        numericalRadius_le_pNumericalRadius hp A
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using
        pNumericalRadius_le_card_rpow_mul_numericalRadius hp A

end PNumericalRadius

/-! ### Operator Concavity Power-Mean Bound and `Fin 2` Witnesses -/

section PowerMeanAndWitnesses

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_le_of_posSemidef_le {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, norm_zero]; exact norm_nonneg _
  · have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hAB)
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero, hB.l2_opNorm_eq_eigenvalues₀_zero]
    refine LinearMap.IsSymmetric.eigenvalue_mono
      (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian)
      (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian) finrank_euclideanSpace (fun x ↦ ?_) _
    have hdiff : (B - A).PosSemidef := le_iff.mp hAB
    have hnonneg : 0 ≤ (⟪x, (B - A).toEuclideanLin x⟫_ℂ).re := isAccretive_iff.mp
      (isAccretive_iff_posSemidef_add_conjTranspose.mpr
        (by rw [hdiff.isHermitian.eq]; exact hdiff.add hdiff)) x
    have hsym (M : Matrix n n ℂ) :
        (⟪M.toEuclideanLin x, x⟫_ℂ).re = (⟪x, M.toEuclideanLin x⟫_ℂ).re := by
      rw [← Complex.conj_re, inner_conj_symm]
    rw [RCLike.re_to_complex, RCLike.re_to_complex, hsym A, hsym B]
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hnonneg
    linarith

/-- **Operator concavity power-mean norm bound.** For positive semidefinite complex matrices `A, B`
and `t ∈ [0, 1]`, `‖(1 / 2) • (A ^ t + B ^ t)‖ ≤ ‖(1 / 2) • (A + B)‖ ^ t`. -/
theorem PosSemidef.l2_opNorm_half_rpow_add_rpow_le {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 / 2 : ℂ) • (A ^ t + B ^ t)‖ ≤ ‖(1 / 2 : ℂ) • (A + B)‖ ^ t := by
  have hconc : (1 / 2 : ℝ) • A ^ t + (1 / 2 : ℝ) • B ^ t ≤
      ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) ^ t :=
    (CFC.concaveOn_rpow (A := Matrix n n ℂ) ht).2 hA.nonneg hB.nonneg
      (by norm_num) (by norm_num) (by norm_num)
  have hsmul (X Y : Matrix n n ℂ) :
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y = (1 / 2 : ℂ) • (X + Y) := by
    ext i j; simp [Complex.real_smul, mul_add]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [hsmul (A ^ t) (B ^ t), hsmul A B] at hconc
  set L : Matrix n n ℂ := (1 / 2 : ℂ) • (A ^ t + B ^ t) with hL_def
  set M : Matrix n n ℂ := (1 / 2 : ℂ) • (A + B) with hM_def
  have hL : L.PosSemidef := by
    rw [hL_def, ← hsmul]
    exact ((posSemidef_rpow A t).smul hhalf).add ((posSemidef_rpow B t).smul hhalf)
  have hM : M.PosSemidef := by
    rw [hM_def, ← hsmul]; exact (hA.smul hhalf).add (hB.smul hhalf)
  have hnorm_le : ‖L‖ ≤ ‖M ^ t‖ := l2_opNorm_le_of_posSemidef_le hL hconc
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · calc ‖L‖ ≤ ‖M ^ (0 : ℝ)‖ := hnorm_le
      _ = ‖(1 : Matrix n n ℂ)‖ := by rw [CFC.rpow_zero M hM.nonneg]
      _ ≤ 1 := l2_opNorm_one_le
      _ = ‖M‖ ^ (0 : ℝ) := (Real.rpow_zero _).symm
  · exact hnorm_le.trans_eq (norm_rpow_of_pos hM ht_pos)

/-- On `Fin 2`, the Schatten `p`-quasinorm of the identity matrix is `2 ^ (1 / p)`. -/
theorem schattenNorm_one_fin_two (p : ℝ) :
    schattenNorm p (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℝ) ^ (1 / p) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := PosSemidef.one
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef h1, CFC.one_rpow]; simp

/-- On `Fin 2`, the `p`-numerical radius of the identity matrix is `2 ^ (1 / p)` for `p > 0`. -/
theorem pNumericalRadius_one_fin_two {p : ℝ} (hp : 0 < p) :
    pNumericalRadius p (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℝ) ^ (1 / p) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  refine le_antisymm ?_ ?_
  · refine (pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_
    have hre : (1 / 2 : ℂ) • (c • I2 + (c • I2)ᴴ) = (c.re : ℂ) • I2 := by
      ext i j; by_cases hij : i = j
      · subst hij; apply Complex.ext <;> simp [I2]; ring
      · simp [I2, Matrix.one_apply_ne hij]
    rw [hre, schattenNorm_smul hp, schattenNorm_one_fin_two p, Complex.norm_real,
      Real.norm_eq_abs]
    calc |c.re| * (2 : ℝ) ^ (1 / p) ≤ ‖c‖ * (2 : ℝ) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (by positivity)
      _ = (2 : ℝ) ^ (1 / p) := by rw [hc, one_mul]
  · have h1 := schattenNorm_realPart_le_pNumericalRadius hp I2 norm_one
    have hsimp : (1 / 2 : ℂ) • ((1 : ℂ) • I2 + ((1 : ℂ) • I2)ᴴ) = I2 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [I2]; norm_num
      · simp [I2, Matrix.one_apply_ne hij]
    rwa [hsimp, schattenNorm_one_fin_two p] at h1

/-- On `Fin 2`, the nilpotent shift `Matrix.single 0 1 1` has Schatten `p`-quasinorm `1` for
`p > 0`. -/
theorem schattenNorm_single_zero_one_fin_two {p : ℝ} (hp : 0 < p) :
    schattenNorm p (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) = 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
  have hP_psd : P.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hP_sq : Nᴴ * N = P * P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, N, Matrix.mul_apply, Fin.sum_univ_two]
  have habs : CFC.abs N = P := by
    rw [CFC.abs, star_eq_conjTranspose, hP_sq]; exact CFC.sqrt_mul_self P hP_psd.nonneg
  have hP_rpow : P ^ p = P := by
    rw [CFC.rpow_eq_cfc_real hP_psd.nonneg]
    have hdiag : P = diagonal (RCLike.ofReal ∘ (![0, 1] : Fin 2 → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    have hcomm : cfc (fun x : ℝ ↦ x ^ p) P = cfc (fun x : ℝ ↦ x) P := by
      refine cfc_congr fun t ht ↦ ?_
      rw [hdiag, ← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal] at ht
      rcases ht with ⟨i, hi⟩; fin_cases i
      · have ht0 : t = 0 := by exact_mod_cast (show (t : ℂ) = 0 by simpa using hi.symm)
        rw [ht0, Real.zero_rpow hp.ne']
      · have ht1 : t = 1 := by exact_mod_cast (show (t : ℂ) = 1 by simpa using hi.symm)
        rw [ht1, Real.one_rpow]
    rw [hcomm, cfc_id' ℝ P hP_psd.isHermitian.isSelfAdjoint]
  rw [schattenNorm_eq_re_trace_rpow, habs, hP_rpow]; simp [P, Matrix.trace, Fin.sum_univ_two]

/-- On `Fin 2`, the nilpotent shift `Matrix.single 0 1 1` has `p`-numerical radius
`2 ^ (1 / p) / 2` for `p > 0`. -/
theorem pNumericalRadius_single_zero_one_fin_two {p : ℝ} (hp : 0 < p) :
    pNumericalRadius p (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) =
      (2 : ℝ) ^ (1 / p) / 2 := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hconst (c : ℂ) (hc : ‖c‖ = 1) :
      schattenNorm p ((1 / 2 : ℂ) • (c • N + (c • N)ᴴ)) = (2 : ℝ) ^ (1 / p) / 2 := by
    let H := (1 / 2 : ℂ) • (c • N + (c • N)ᴴ)
    have hcc : starRingEnd ℂ c * c = 1 := by
      rw [Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
    have hcc' : c * starRingEnd ℂ c = 1 := by rw [mul_comm, hcc]
    have hH_sq : Hᴴ * H = ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, N, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (1 / 4 : ℂ) * hcc'
      · linear_combination (1 / 4 : ℂ) * hcc
    have hhalf_psd : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
      have h := (PosSemidef.one (n := Fin 2) (R := ℂ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      rwa [heq] at h
    have habs : CFC.abs H = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [CFC.abs, star_eq_conjTranspose, hH_sq]; exact CFC.sqrt_mul_self _ hhalf_psd.nonneg
    have hnorm_half : schattenNorm p H = schattenNorm p (CFC.abs H) := by
      rw [schattenNorm_eq_re_trace_rpow, schattenNorm_eq_re_trace_rpow, CFC.cfcAbs_cfcAbs]
    rw [hnorm_half, habs, schattenNorm_smul hp, schattenNorm_one_fin_two p]
    have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [h12]; ring
  refine le_antisymm ((pNumericalRadius_le_iff hp).mpr fun c hc ↦ (hconst c hc).le) ?_
  exact (hconst 1 norm_one).symm.trans_le
    (schattenNorm_realPart_le_pNumericalRadius hp N norm_one)

/-- Nontrivial separation witness on `Fin 2`: for every `p > 0`, there exists a matrix whose
`p`-numerical radius strictly exceeds its classical numerical radius (and has Schatten `p`-norm
equal to `1`). -/
theorem exists_numericalRadius_lt_pNumericalRadius_fin_two {p : ℝ} (hp : 0 < p) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.numericalRadius < pNumericalRadius p A ∧
        pNumericalRadius p A = (2 : ℝ) ^ (1 / p) / 2 ∧
        schattenNorm p A = 1 := by
  refine ⟨Matrix.single 0 1 1, ?_, pNumericalRadius_single_zero_one_fin_two hp,
    schattenNorm_single_zero_one_fin_two hp⟩
  rw [numericalRadius_single_zero_one_fin_two, pNumericalRadius_single_zero_one_fin_two hp]
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp)
  linarith

end PowerMeanAndWitnesses

end Matrix
