module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.EpsteinConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Extended Lieb Power Concavity and Ando's Joint Convexity Theorem

For finite-dimensional positive definite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$
or $\mathbb{C}$), this module establishes:

1. **Extended Lieb's power concavity theorem**: for any fixed matrix $K$ and real exponents
   $p, q \ge 0$ with $p + q \le 1$, the trace functionals
   $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(X^p K^* Y^q K)$ and
   $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(K^* X^p K Y^q)$ are jointly concave on pairs of positive
   definite matrices.
2. **Ando's joint convexity theorem (Ando 1979, Corollary 6.3)**: for any fixed matrix $K$, both
   trace functionals $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(X^p K^* Y^q K)$ and
   $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(K^* X^p K Y^q)$ are jointly convex on pairs of positive
   definite matrices in all three Ando regimes:
   - **Regime 1** ($-1 \le p \le 0$, $-1 \le q \le 0$): proved at $(-1, -1)$ via twice
     differentiating along positive definite line segments and factoring the second derivative into
     a sum of Gram traces, then extended to $(-1, q)$ and $(p, q)$ via Bochner integral
     representations from `Real.rpowIntegrand₀₁`.
   - **Regime 2** ($-1 \le p \le 0$, $1 - p \le q \le 2$): proved at $p = 0$ via Loewner convexity
     on $[1, 2]$, along the edge $q = 1 - p$ via a Kronecker quadratic-over-linear Bochner integral
     representation (with $(p, q) = (-1, 2)$ directly via `Matrix.convexOn_quadOverLin`), and in
     the interior $1 - p < q \le 2$ by combining operator concavity on $[0, 1]$, Loewner
     antitonicity on $[-1, 0]$, and the edge bound.
   - **Regime 2'** ($-1 \le q \le 0$, $1 - q \le p \le 2$): deduced from Regime 2 by trace
     cyclicity and $K \mapsto K^*$.
3. **Concrete `2 × 2` witnesses and sharpness counterexamples**: non-commuting positive definite
   witnesses for extended Lieb and Ando Regimes 1 and 2, together with sharp `2 × 2`
   counterexamples showing failure of convexity outside Ando's region at $(p, q) = (-1/2, 1)$ and
   $(p, q) = (0, 3)$.

## Main declarations

- `Matrix.jointConcave_re_trace_rpow_mul_rpow_of_add_le_one`,
  `Matrix.concaveOn_re_trace_rpow_mul_rpow_of_add_le_one`,
  `Matrix.jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one`,
  `Matrix.concaveOn_re_trace_conj_rpow_mul_rpow_of_add_le_one`.
- `Matrix.jointConvex_re_trace_rpow_mul_rpow_neg`,
  `Matrix.convexOn_re_trace_rpow_mul_rpow_neg`,
  `Matrix.jointConvex_re_trace_conj_rpow_mul_rpow_neg`,
  `Matrix.convexOn_re_trace_conj_rpow_mul_rpow_neg`.
- `Matrix.jointConvex_re_trace_rpow_mul_rpow_neg_pos`,
  `Matrix.convexOn_re_trace_rpow_mul_rpow_neg_pos`,
  `Matrix.jointConvex_re_trace_conj_rpow_mul_rpow_neg_pos`,
  `Matrix.convexOn_re_trace_conj_rpow_mul_rpow_neg_pos`.
- `Matrix.jointConvex_re_trace_rpow_mul_rpow_pos_neg`,
  `Matrix.convexOn_re_trace_rpow_mul_rpow_pos_neg`,
  `Matrix.jointConvex_re_trace_conj_rpow_mul_rpow_pos_neg`,
  `Matrix.convexOn_re_trace_conj_rpow_mul_rpow_pos_neg`.
- `Matrix.convexOn_re_trace_rpow_mul_rpow_ando`,
  `Matrix.convexOn_re_trace_conj_rpow_mul_rpow_ando`.
- `Matrix.lieb_general_witness_fin_two`, `Matrix.ando_neg_convexity_witness_fin_two`,
  `Matrix.ando_neg_pos_convexity_witness_fin_two`,
  `Matrix.not_convexOn_re_trace_rpow_mul_rpow_neg_half_one_fin_two`,
  `Matrix.not_convexOn_re_trace_rpow_mul_rpow_zero_three_fin_two`.

## Source correspondence

- `jointConcave_re_trace_rpow_mul_rpow_of_add_le_one`,
  `concaveOn_re_trace_rpow_mul_rpow_of_add_le_one`,
  `jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one`,
  `concaveOn_re_trace_conj_rpow_mul_rpow_of_add_le_one`.
- `jointConvex_re_trace_rpow_mul_rpow_neg`,
  `convexOn_re_trace_rpow_mul_rpow_neg`, `jointConvex_re_trace_conj_rpow_mul_rpow_neg`,
  `convexOn_re_trace_conj_rpow_mul_rpow_neg`, `jointConvex_re_trace_rpow_mul_rpow_neg_pos`,
  `convexOn_re_trace_rpow_mul_rpow_neg_pos`, `jointConvex_re_trace_conj_rpow_mul_rpow_neg_pos`,
  `convexOn_re_trace_conj_rpow_mul_rpow_neg_pos`, `jointConvex_re_trace_rpow_mul_rpow_pos_neg`,
  `convexOn_re_trace_rpow_mul_rpow_pos_neg`, `jointConvex_re_trace_conj_rpow_mul_rpow_pos_neg`,
  `convexOn_re_trace_conj_rpow_mul_rpow_pos_neg`, `convexOn_re_trace_rpow_mul_rpow_ando`,
  `convexOn_re_trace_conj_rpow_mul_rpow_ando`.
- `lieb_general_witness_fin_two`,
  `ando_neg_convexity_witness_fin_two`, `ando_neg_pos_convexity_witness_fin_two`,
  `not_convexOn_re_trace_rpow_mul_rpow_neg_half_one_fin_two`,
  `not_convexOn_re_trace_rpow_mul_rpow_zero_three_fin_two`.

## References

* Frank Hansen, *Geometric properties for a class of deformed trace functions*, arXiv:2307.13097
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder NNReal

namespace Matrix

/-! ### Internal Algebraic, Spectral, and Integral Helpers -/

section Helpers

private def vecOf {n 𝕜 : Type*} (K : Matrix n n 𝕜) : n × n → 𝕜 := fun p ↦ K p.1 p.2

private lemma re_trace_mul_le_of_le_posSemidef_left {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A₁ A₂ B : Matrix n n 𝕜} (hA : A₁ ≤ A₂) (hB : B.PosSemidef) :
    RCLike.re (A₁ * B).trace ≤ RCLike.re (A₂ * B).trace := by
  have hdiff : 0 ≤ RCLike.re ((A₂ - A₁) * B).trace :=
    (Matrix.le_iff.mp hA).re_trace_mul_nonneg hB
  rw [Matrix.sub_mul, trace_sub, map_sub] at hdiff; linarith

private lemma re_trace_mul_le_of_le_posSemidef_right {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B₁ B₂ : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B₁ ≤ B₂) :
    RCLike.re (A * B₁).trace ≤ RCLike.re (A * B₂).trace := by
  have hdiff : 0 ≤ RCLike.re (A * (B₂ - B₁)).trace :=
    hA.re_trace_mul_nonneg (Matrix.le_iff.mp hB)
  rw [Matrix.mul_sub, trace_sub, map_sub] at hdiff; linarith

private lemma trace_mul_left_right_eq {𝕜 n : Type*} [CommRing 𝕜] [Fintype n]
    (A M : Matrix n n 𝕜) : (A * M * A).trace = ((A * A) * M).trace := by
  rw [Matrix.mul_assoc A M A, trace_mul_comm, Matrix.mul_assoc M A A, trace_mul_comm]

private lemma trace_conj_mul_eq {𝕜 n : Type*} [CommRing 𝕜] [Star 𝕜] [Fintype n]
    (K M : Matrix n n 𝕜) : (Kᴴ * M * K).trace = (K * Kᴴ * M).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc]

private lemma map_star_mul_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (h : A * B = 1) : A.map star * B.map star = 1 := by
  ext i j
  have hij := congrArg star (congr_fun₂ h i j)
  rw [show star ((1 : Matrix n n 𝕜) i j) = (1 : Matrix n n 𝕜) i j by
    rw [Matrix.one_apply]; split_ifs <;> simp] at hij
  simp only [Matrix.mul_apply, map_apply, star_sum, star_mul] at hij ⊢
  rw [← hij]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_spectral {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {Y : Matrix n n 𝕜} (hY : Y.IsHermitian) :
    let V : Matrix n n 𝕜 := ↑hY.eigenvectorUnitary
    Yᵀ = V.map star * diagonal (RCLike.ofReal ∘ hY.eigenvalues) * (V.map star)ᴴ := by
  intro V; ext i j
  rw [transpose_apply, hY.apply_eq_sum_eigenvalues j i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_diagonal, map_apply, conjTranspose_apply, star_star, Function.comp_apply]; ring

private lemma re_star_dotProduct_conj_diagonal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (W : Matrix m m 𝕜) (d : m → ℝ) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ (W * diagonal (fun p ↦ (d p : 𝕜)) * Wᴴ) *ᵥ v) =
      ∑ p, d p * ‖(Wᴴ *ᵥ v) p‖ ^ 2 := by
  have hvec : star v ᵥ* W = star (Wᴴ *ᵥ v) := by
    ext p; simp only [vecMul, dotProduct, Pi.star_apply, mulVec, conjTranspose_apply, star_sum,
      star_mul, star_star]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]

private lemma cfc_inv_add_const {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    cfc (fun r : ℝ ↦ (t + r)⁻¹) A = (A + t • (1 : Matrix n n 𝕜))⁻¹ := by
  have h1 : A + t • (1 : Matrix n n 𝕜) = cfc (fun r : ℝ ↦ t + r) A := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, add_comm]
  rw [h1]
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  symm; apply Matrix.inv_eq_right_inv
  rw [← cfc_mul (fun r : ℝ ↦ t + r) (fun r : ℝ ↦ (t + r)⁻¹) A
      (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦
      mul_inv_cancel₀ (by linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma re_trace_cfc_mul_conj_cfc_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (f g : ℝ → ℝ) :
    RCLike.re (cfc f X * Kᴴ * cfc g Y * K).trace =
      ∑ p : n × n, (f (hX.eigenvalues p.1) * g (hY.eigenvalues p.2)) *
        ‖((hX.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * Kᴴ *
          (hY.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hX.eigenvectorUnitary
  set V : Matrix n n 𝕜 := ↑hY.eigenvectorUnitary
  set M : Matrix n n 𝕜 := Uᴴ * Kᴴ * V
  set Df : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ f ∘ hX.eigenvalues)
  set Dg : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ g ∘ hY.eigenvalues)
  have hM : Mᴴ = Vᴴ * K * U := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hX.cfc_eq f, hY.cfc_eq g, IsHermitian.cfc, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, star_eq_conjTranspose]
  change RCLike.re ((U * Df * Uᴴ) * Kᴴ * (V * Dg * Vᴴ) * K).trace = _
  rw [show (U * Df * Uᴴ) * Kᴴ * (V * Dg * Vᴴ) * K =
      U * (Df * M * Dg * Vᴴ * K) by simp only [M, Matrix.mul_assoc],
    trace_mul_comm, show (Df * M * Dg * Vᴴ * K) * U = (Df * M) * (Dg * Mᴴ) by
      rw [hM]; simp only [Matrix.mul_assoc],
    trace, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Df, Dg, diagonal_mul, Function.comp_apply]
  rw [show (f (hX.eigenvalues i) : 𝕜) * M i j * ((g (hY.eigenvalues j) : 𝕜) * Mᴴ j i) =
      (f (hX.eigenvalues i) : 𝕜) * (g (hY.eigenvalues j) : 𝕜) * (M i j * starRingEnd 𝕜 (M i j)) by
    rw [conjTranspose_apply, RCLike.star_def]; ring]
  rw [RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]

private lemma neg_rpow_integrand_eq {q b t : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) (hb : 0 < b)
    (ht : 0 < t) : t ^ q * (b + t)⁻¹ = b⁻¹ * Real.rpowIntegrand₀₁ (q + 1) t b := by
  have hq1 : q + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [Real.rpowIntegrand₀₁_eq_pow_div hq1 ht.le hb.le, add_sub_cancel_right]
  have h1 : t + b ≠ 0 := by positivity
  have h2 : b + t ≠ 0 := by positivity
  field_simp [hb.ne', h1, h2]; ring

private lemma integrableOn_neg_rpow_shift {q b : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ q * (b + t)⁻¹) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨by linarith [hq.1], by linarith [hq.2]⟩
      hb.le).const_mul b⁻¹)
    (fun _ ht ↦ (neg_rpow_integrand_eq hq hb ht).symm) measurableSet_Ioi

private lemma integral_neg_rpow_shift {q b : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ q * (b + t)⁻¹ =
      (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (q + 1) u 1) * b ^ q := by
  have hq1 : q + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ neg_rpow_integrand_eq hq hb ht,
    integral_const_mul, Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hq1 hb.le,
    mul_left_comm b⁻¹ (b ^ (q + 1)), ← mul_assoc, ← Real.rpow_neg_one b,
    ← Real.rpow_add hb, show q + 1 + -1 = q by ring, mul_comm]

end Helpers

section Main

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma re_trace_rpow_conj_eq (K X Y : Matrix n n 𝕜) (p q : ℝ) :
    RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace =
      RCLike.re ((Kᴴ)ᴴ * X ^ p * Kᴴ * Y ^ q).trace := by
  rw [Matrix.trace_mul_comm _ K, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]

private lemma re_trace_conj_rpow_eq (K X Y : Matrix n n 𝕜) (p q : ℝ) :
    RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace =
      RCLike.re (X ^ p * (Kᴴ)ᴴ * Y ^ q * Kᴴ).trace := by
  simpa only [conjTranspose_conjTranspose] using (re_trace_rpow_conj_eq Kᴴ X Y p q).symm

private lemma re_trace_rpow_swap (K X Y : Matrix n n 𝕜) (p q : ℝ) :
    RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace =
      RCLike.re (Y ^ q * (Kᴴ)ᴴ * X ^ p * Kᴴ).trace := by
  rw [show X ^ p * Kᴴ * Y ^ q * K = (X ^ p * Kᴴ) * (Y ^ q * K) by simp only [Matrix.mul_assoc],
    trace_mul_comm, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
private lemma cfcₙ_rpowIntegrand₀₁_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₀₁ p t) A =
      t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := Real.rpowIntegrand₀₁_zero_right),
    Real.rpowIntegrand₀₁_eq_sub hp.2.ne ht,
    cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (p - 1)) A, cfc_const_mul (t ^ p) _ A (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, cfc_inv_add_const hA ht, add_comm A]

open scoped Matrix.Norms.L2Operator in
private lemma posSemidef_rpow_concave_comb {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a • A ^ r + b • B ^ r ≤ (a • A + b • B) ^ r := by
  have hcomb : (a • A + b • B).PosSemidef := (hA.smul ha).add (hB.smul hb)
  rcases hr0.eq_or_lt with rfl | hr0_lt
  · rw [CFC.rpow_zero A hA.nonneg, CFC.rpow_zero B hB.nonneg, CFC.rpow_zero _ hcomb.nonneg,
      ← add_smul, hab, one_smul]
  rcases hr1.eq_or_lt with rfl | hr1_lt
  · rw [CFC.rpow_one A hA.nonneg, CFC.rpow_one B hB.nonneg, CFC.rpow_one _ hcomb.nonneg]
  · let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    let rnn : ℝ≥0 := ⟨r, hr0_lt.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
      (⟨hr0_lt, hr1_lt⟩ : rnn ∈ Ioo (0 : ℝ≥0) 1)
    have hrep : ∀ {M : Matrix n n 𝕜}, M.PosSemidef →
        M ^ r = ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₀₁ (rnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
      change M ^ (rnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow (hr0_lt : 0 < rnn)]; exact (hμ M hM.nonneg).2
    have hintA : IntegrableOn (fun t ↦ a • cfcₙ (Real.rpowIntegrand₀₁ (rnn : ℝ) t) A)
        (Ioi 0) μ := (hμ A hA.nonneg).1.smul a
    have hintB : IntegrableOn (fun t ↦ b • cfcₙ (Real.rpowIntegrand₀₁ (rnn : ℝ) t) B)
        (Ioi 0) μ := (hμ B hB.nonneg).1.smul b
    rw [hrep hA, hrep hB, hrep hcomb, ← integral_smul, ← integral_smul, ← integral_add hintA hintB]
    refine integral_mono_ae (hintA.add hintB) (hμ (a • A + b • B) hcomb.nonneg).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hrnn : (rnn : ℝ) = r := rfl
    rw [hrnn, cfcₙ_rpowIntegrand₀₁_eq hA ⟨hr0_lt, hr1_lt⟩ ht,
      cfcₙ_rpowIntegrand₀₁_eq hB ⟨hr0_lt, hr1_lt⟩ ht,
      cfcₙ_rpowIntegrand₀₁_eq hcomb ⟨hr0_lt, hr1_lt⟩ ht]
    have hinv : (t • (1 : Matrix n n 𝕜) + (a • A + b • B))⁻¹ ≤
        a • (t • (1 : Matrix n n 𝕜) + A)⁻¹ + b • (t • (1 : Matrix n n 𝕜) + B)⁻¹ := by
      have hc : t • (1 : Matrix n n 𝕜) + (a • A + b • B) =
          a • (t • (1 : Matrix n n 𝕜) + A) + b • (t • (1 : Matrix n n 𝕜) + B) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      exact hc ▸ convexOn_posDef_inv.2 ((PosDef.one.smul ht).add_posSemidef hA)
        ((PosDef.one.smul ht).add_posSemidef hB) ha hb hab
    refine le_of_eq_of_le ?_ (sub_le_sub_left
      (smul_le_smul_of_nonneg_left hinv (Real.rpow_nonneg ht.le r)) (t ^ (r - 1) • 1))
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_add, smul_smul,
      smul_smul]
    calc (a * t ^ (r - 1)) • (1 : Matrix n n 𝕜) - (a * t ^ r) • (t • 1 + A)⁻¹ +
          ((b * t ^ (r - 1)) • 1 - (b * t ^ r) • (t • 1 + B)⁻¹)
        = (a + b) • (t ^ (r - 1) • 1) -
            ((t ^ r * a) • (t • 1 + A)⁻¹ + (t ^ r * b) • (t • 1 + B)⁻¹) := by
          simp only [mul_comm a (t ^ r), mul_comm b (t ^ r), smul_smul]; module
      _ = t ^ (r - 1) • 1 - ((t ^ r * a) • (t • 1 + A)⁻¹ + (t ^ r * b) • (t • 1 + B)⁻¹) := by
          rw [hab, one_smul]

/-! ### Extended Lieb's Power Concavity Theorem (`p, q ≥ 0`, `p + q ≤ 1`) -/

private lemma jointConcave_re_trace_conj_rpow_zero_left (K : Matrix n n 𝕜) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef)
    (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (Kᴴ * X₁ ^ (0 : ℝ) * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ (0 : ℝ) * K * Y₂ ^ q).trace ≤
      RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ (0 : ℝ) * K * (a • Y₁ + b • Y₂) ^ q).trace := by
  have hX : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hle := re_trace_mul_le_of_le_posSemidef_right (posSemidef_conjTranspose_mul_self K)
    (posSemidef_rpow_concave_comb hq0 hq1 hY₁.posSemidef hY₂.posSemidef ha hb hab)
  rw [CFC.rpow_zero X₁ hX₁.posSemidef.nonneg, CFC.rpow_zero X₂ hX₂.posSemidef.nonneg,
    CFC.rpow_zero (a • X₁ + b • X₂) hX.posSemidef.nonneg]
  simpa only [Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, map_add,
    RCLike.smul_re, Matrix.mul_assoc] using hle

private lemma jointConcave_re_trace_conj_rpow_zero_right (K : Matrix n n 𝕜) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef)
    (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ (0 : ℝ)).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ (0 : ℝ)).trace ≤
      RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ (0 : ℝ)).trace := by
  have hY : (a • Y₁ + b • Y₂).PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  have hle := re_trace_mul_le_of_le_posSemidef_right (posSemidef_self_mul_conjTranspose K)
    (posSemidef_rpow_concave_comb hp0 hp1 hX₁.posSemidef hX₂.posSemidef ha hb hab)
  rw [CFC.rpow_zero Y₁ hY₁.posSemidef.nonneg, CFC.rpow_zero Y₂ hY₂.posSemidef.nonneg,
    CFC.rpow_zero (a • Y₁ + b • Y₂) hY.posSemidef.nonneg, Matrix.mul_one, Matrix.mul_one,
    Matrix.mul_one, trace_conj_mul_eq K, trace_conj_mul_eq K, trace_conj_mul_eq K]
  simpa only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, map_add, RCLike.smul_re]
    using hle

private lemma jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one_aux (K : Matrix n n 𝕜)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ q).trace ≤
      RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ q).trace := by
  rcases hp.eq_or_lt with rfl | hp0
  · exact jointConcave_re_trace_conj_rpow_zero_left K hq (by linarith) hX₁ hX₂ hY₁ hY₂ ha hb hab
  rcases hq.eq_or_lt with rfl | hq0
  · exact jointConcave_re_trace_conj_rpow_zero_right K hp0.le (by linarith) hX₁ hX₂ hY₁ hY₂ ha hb
      hab
  rcases hpq.eq_or_lt with hpq1 | hpq1
  · have hqeq : q = 1 - p := by linarith
    exact hqeq ▸ jointConcave_re_trace_rpow_mul_rpow K ⟨hp0, by linarith⟩ hX₁ hX₂ hY₁ hY₂ ha hb
      hab
  · set r : ℝ := p + q; set s : ℝ := p / r
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, hpq1⟩
    have hs : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hp0 hr.1, (div_lt_one hr.1).mpr (by dsimp [r]; linarith)⟩
    have hrs : r * s = p := mul_div_cancel₀ p hr.1.ne'
    have hr1s : r * (1 - s) = q := by rw [mul_sub, mul_one, hrs]; dsimp [r]; ring
    set X := a • X₁ + b • X₂; set Y := a • Y₁ + b • Y₂
    have hX : X.PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
    have hY : Y.PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
    set Xbar := a • X₁ ^ r + b • X₂ ^ r; set Ybar := a • Y₁ ^ r + b • Y₂ ^ r
    have hXbar : Xbar.PosDef :=
      TauCeti.convex_setOfPred_posDef (hX₁.rpow_posDef r) (hX₂.rpow_posDef r) ha hb hab
    have hYbar : Ybar.PosDef :=
      TauCeti.convex_setOfPred_posDef (hY₁.rpow_posDef r) (hY₂.rpow_posDef r) ha hb hab
    have hmonoX : Xbar ^ s ≤ X ^ p := by
      have h1 := hXbar.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one ⟨hs.1.le, hs.2.le⟩
        (posSemidef_rpow_concave_comb hr.1.le hr.2.le hX₁.posSemidef hX₂.posSemidef ha hb hab)
      rwa [CFC.rpow_rpow X r s hX.isStrictlyPositive, hrs] at h1
    have hmonoY : Ybar ^ (1 - s) ≤ Y ^ q := by
      have h1 := hYbar.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
        ⟨sub_nonneg.mpr hs.2.le, sub_le_self _ hs.1.le⟩
        (posSemidef_rpow_concave_comb hr.1.le hr.2.le hY₁.posSemidef hY₂.posSemidef ha hb hab)
      rwa [CFC.rpow_rpow Y r (1 - s) hY.isStrictlyPositive, hr1s] at h1
    have hlieb := jointConcave_re_trace_rpow_mul_rpow K hs (hX₁.rpow_posDef r) (hX₂.rpow_posDef r)
      (hY₁.rpow_posDef r) (hY₂.rpow_posDef r) ha hb hab
    rw [CFC.rpow_rpow X₁ r s hX₁.isStrictlyPositive, CFC.rpow_rpow X₂ r s hX₂.isStrictlyPositive,
      CFC.rpow_rpow Y₁ r (1 - s) hY₁.isStrictlyPositive,
      CFC.rpow_rpow Y₂ r (1 - s) hY₂.isStrictlyPositive, hrs, hr1s] at hlieb
    have hstep1 : RCLike.re (Kᴴ * Xbar ^ s * K * Ybar ^ (1 - s)).trace ≤
        RCLike.re (Kᴴ * X ^ p * K * Ybar ^ (1 - s)).trace := by
      have htr : ∀ M : Matrix n n 𝕜, (Kᴴ * M * K * Ybar ^ (1 - s)).trace =
          (M * (K * Ybar ^ (1 - s) * Kᴴ)).trace := fun M ↦ by
        rw [show Kᴴ * M * K * Ybar ^ (1 - s) = Kᴴ * (M * K * Ybar ^ (1 - s)) by
            simp only [Matrix.mul_assoc],
          trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [htr _, htr _]
      exact re_trace_mul_le_of_le_posSemidef_left hmonoX
        ((hYbar.rpow_posDef (1 - s)).posSemidef.mul_mul_conjTranspose_same K)
    have hstep2 : RCLike.re (Kᴴ * X ^ p * K * Ybar ^ (1 - s)).trace ≤
        RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace :=
      re_trace_mul_le_of_le_posSemidef_right
        ((hX.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same K) hmonoY
    exact hlieb.trans (hstep1.trans hstep2)

/-- **Extended Lieb's power concavity theorem (explicit form):** for `K : Matrix n n 𝕜` and
`0 ≤ p`, `0 ≤ q` with `p + q ≤ 1`, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is
jointly concave on positive definite matrices. -/
theorem jointConcave_re_trace_rpow_mul_rpow_of_add_le_one (K : Matrix n n 𝕜) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ q * K).trace +
        b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ q * K).trace ≤
      RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ q * K).trace := by
  simp only [re_trace_rpow_conj_eq K]
  exact jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one_aux Kᴴ hp hq hpq hX₁ hX₂ hY₁ hY₂
    ha hb hab

/-- **Extended Lieb's power concavity theorem (`ConcaveOn` form):** for `K : Matrix n n 𝕜` and
`0 ≤ p`, `0 ≤ q` with `p + q ≤ 1`, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is
jointly concave on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem concaveOn_re_trace_rpow_mul_rpow_of_add_le_one (K : Matrix n n 𝕜) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (r.1 ^ p * Kᴴ * r.2 ^ q * K).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConcave_re_trace_rpow_mul_rpow_of_add_le_one K hp hq hpq hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Extended Lieb's power concavity theorem (conjugate-transpose order, explicit form):** for
`K : Matrix n n 𝕜` and `0 ≤ p`, `0 ≤ q` with `p + q ≤ 1`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly concave on positive definite
matrices. -/
theorem jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one (K : Matrix n n 𝕜) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ q).trace ≤
      RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ q).trace :=
  jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one_aux K hp hq hpq hX₁ hX₂ hY₁ hY₂ ha hb hab

/-- **Extended Lieb's power concavity theorem (conjugate-transpose order, `ConcaveOn` form):**
for `K : Matrix n n 𝕜` and `0 ≤ p`, `0 ≤ q` with `p + q ≤ 1`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly concave on
`{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem concaveOn_re_trace_conj_rpow_mul_rpow_of_add_le_one (K : Matrix n n 𝕜) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (Kᴴ * r.1 ^ p * K * r.2 ^ q).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConcave_re_trace_conj_rpow_mul_rpow_of_add_le_one K hp hq hpq hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-! ### Ando's Convexity Theorem — Regime 1 (`-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`) -/

private lemma inv_mul_inv_second_deriv_nonneg (K C D : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) (hC : C.IsHermitian) (hD : D.IsHermitian) :
    0 ≤ 2 * RCLike.re (X⁻¹ * C * X⁻¹ * C * X⁻¹ * Kᴴ * Y⁻¹ * K).trace +
      2 * RCLike.re (X⁻¹ * C * X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * K).trace +
      2 * RCLike.re (X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * D * Y⁻¹ * K).trace := by
  set A := X ^ (-(1 : ℝ) / 2); set B := Y ^ (-(1 : ℝ) / 2)
  have hAh : A.IsHermitian := (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hBh : B.IsHermitian := (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hAA : A * A = X⁻¹ := by
    rw [show A * A = X ^ (-(1 : ℝ) / 2 + -(1 : ℝ) / 2) from (CFC.rpow_add hX.isUnit).symm,
      show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
      ← CFC.inverse_eq_rpow_neg_one hX.isStrictlyPositive, ← Matrix.nonsing_inv_eq_ringInverse]
  have hBB : B * B = Y⁻¹ := by
    rw [show B * B = Y ^ (-(1 : ℝ) / 2 + -(1 : ℝ) / 2) from (CFC.rpow_add hY.isUnit).symm,
      show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
      ← CFC.inverse_eq_rpow_neg_one hY.isStrictlyPositive, ← Matrix.nonsing_inv_eq_ringInverse]
  set Ct := A * C * A; set Dt := B * D * B; set Ht := B * K * A
  have hCt : Ct.IsHermitian := by
    simp only [IsHermitian, Ct, conjTranspose_mul, hAh.eq, hC.eq, Matrix.mul_assoc]
  have hDt : Dt.IsHermitian := by
    simp only [IsHermitian, Dt, conjTranspose_mul, hBh.eq, hD.eq, Matrix.mul_assoc]
  have hHt : Htᴴ = A * Kᴴ * B := by
    simp only [Ht, conjTranspose_mul, hAh.eq, hBh.eq, Matrix.mul_assoc]
  have ht1 : (Ct ^ 2 * Htᴴ * Ht).trace = (X⁻¹ * C * X⁻¹ * C * X⁻¹ * Kᴴ * Y⁻¹ * K).trace := by
    rw [sq, hHt, show Ct * Ct * (A * Kᴴ * B) * (B * K * A) =
        A * (C * (A * A) * C * (A * A) * Kᴴ * (B * B) * K) * A by
      simp only [Ct, Matrix.mul_assoc], trace_mul_left_right_eq, hAA, hBB]
    simp only [Matrix.mul_assoc]
  have ht2 : (Htᴴ * Dt ^ 2 * Ht).trace = (X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * D * Y⁻¹ * K).trace := by
    rw [sq, hHt, show A * Kᴴ * B * (Dt * Dt) * (B * K * A) =
        A * (Kᴴ * (B * B) * D * (B * B) * D * (B * B) * K) * A by
      simp only [Dt, Matrix.mul_assoc], trace_mul_left_right_eq, hAA, hBB]
    simp only [Matrix.mul_assoc]
  have ht3 : (Ct * Htᴴ * Dt * Ht).trace = (X⁻¹ * C * X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * K).trace := by
    rw [hHt, show Ct * (A * Kᴴ * B) * Dt * Ht =
        A * (C * (A * A) * Kᴴ * (B * B) * D * (B * B) * K) * A by
      simp only [Ct, Dt, Ht, Matrix.mul_assoc], trace_mul_left_right_eq, hAA, hBB]
    simp only [Matrix.mul_assoc]
  have ht4 : (Htᴴ * Dt * Ht * Ct).trace = (X⁻¹ * C * X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * K).trace := by
    rw [hHt, show A * Kᴴ * B * Dt * Ht * Ct =
        A * (Kᴴ * (B * B) * D * (B * B) * K * (A * A) * C) * A by
      simp only [Ct, Dt, Ht, Matrix.mul_assoc], trace_mul_left_right_eq, hAA, hBB,
      show X⁻¹ * (Kᴴ * Y⁻¹ * D * Y⁻¹ * K * X⁻¹ * C) =
        (X⁻¹ * Kᴴ * Y⁻¹ * D * Y⁻¹ * K) * (X⁻¹ * C) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hgram : ((Ht * Ct + Dt * Ht)ᴴ * (Ht * Ct + Dt * Ht)).trace =
      (Ct ^ 2 * Htᴴ * Ht).trace + (Ct * Htᴴ * Dt * Ht).trace +
        (Htᴴ * Dt * Ht * Ct).trace + (Htᴴ * Dt ^ 2 * Ht).trace := by
    rw [conjTranspose_add, conjTranspose_mul Ht Ct, conjTranspose_mul Dt Ht, hCt.eq, hDt.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add]
    have hA1 : (Ct * Htᴴ * (Ht * Ct)).trace = (Ct ^ 2 * Htᴴ * Ht).trace := by
      rw [show Ct * Htᴴ * (Ht * Ct) = Ct * (Htᴴ * Ht) * Ct by simp only [Matrix.mul_assoc],
        trace_mul_left_right_eq, sq]
      simp only [Matrix.mul_assoc]
    have hD1 : (Htᴴ * Dt * (Dt * Ht)).trace = (Htᴴ * Dt ^ 2 * Ht).trace := by
      rw [sq]; simp only [Matrix.mul_assoc]
    rw [hA1, hD1]; simp only [Matrix.mul_assoc]; abel
  have h1 : 0 ≤ RCLike.re (Ct ^ 2 * Htᴴ * Ht).trace := by
    rw [Matrix.mul_assoc (Ct ^ 2)]
    have hC2 : (Ct ^ 2).PosSemidef := by
      rw [sq]; simpa only [hCt.eq] using posSemidef_conjTranspose_mul_self Ct
    exact hC2.re_trace_mul_nonneg (posSemidef_conjTranspose_mul_self Ht)
  have h2 : 0 ≤ RCLike.re (Htᴴ * Dt ^ 2 * Ht).trace := by
    rw [show Htᴴ * Dt ^ 2 * Ht = (Dt * Ht)ᴴ * (Dt * Ht) by
      rw [sq, conjTranspose_mul Dt Ht, hDt.eq]; simp only [Matrix.mul_assoc]]
    exact re_trace_conjTranspose_mul_self_nonneg _
  have h3 := re_trace_conjTranspose_mul_self_nonneg (Ht * Ct + Dt * Ht)
  rw [ht1] at h1; rw [ht2] at h2
  rw [hgram, ht1, ht2, ht3, ht4, map_add, map_add, map_add] at h3
  linarith

open scoped Matrix.Norms.L2Operator in
private lemma jointConvex_re_trace_inv_mul_inv (K : Matrix n n 𝕜) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂)⁻¹ * Kᴴ * (a • Y₁ + b • Y₂)⁻¹ * K).trace ≤
      a * RCLike.re (X₁⁻¹ * Kᴴ * Y₁⁻¹ * K).trace +
        b * RCLike.re (X₂⁻¹ * Kᴴ * Y₂⁻¹ * K).trace := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  set C : Matrix n n 𝕜 := X₂ - X₁; set D : Matrix n n 𝕜 := Y₂ - Y₁
  have hC : C.IsHermitian := hX₂.isHermitian.sub hX₁.isHermitian
  have hD : D.IsHermitian := hY₂.isHermitian.sub hY₁.isHermitian
  let X (s : ℝ) : Matrix n n 𝕜 := X₁ + s • C; let Y (s : ℝ) : Matrix n n 𝕜 := Y₁ + s • D
  have hXeq (s : ℝ) : X s = (1 - s) • X₁ + s • X₂ := by
    simp only [X, C, smul_sub, sub_smul, one_smul]; abel
  have hYeq (s : ℝ) : Y s = (1 - s) • Y₁ + s • Y₂ := by
    simp only [Y, D, smul_sub, sub_smul, one_smul]; abel
  have hXpd : ∀ s ∈ Icc (0 : ℝ) 1, (X s).PosDef := fun s hs ↦
    hXeq s ▸ hX₁.one_sub_smul_add_smul hX₂ hs
  have hYpd : ∀ s ∈ Icc (0 : ℝ) 1, (Y s).PosDef := fun s hs ↦
    hYeq s ▸ hY₁.one_sub_smul_add_smul hY₂ hs
  let P (s : ℝ) : Matrix n n 𝕜 := (X s)⁻¹; let Q (s : ℝ) : Matrix n n 𝕜 := (Y s)⁻¹
  let reTraceCLM : Matrix n n 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re M.trace
      map_add' := fun _ _ ↦ by simp [trace_add]
      map_smul' := fun _ _ ↦ by simp [trace_smul, RCLike.smul_re]
      cont := RCLike.reCLM.continuous.comp
        (by change Continuous fun M : Matrix n n 𝕜 ↦ ∑ i, M i i; fun_prop) }
  have hre : ∀ M : Matrix n n 𝕜, reTraceCLM M = RCLike.re M.trace := fun _ ↦ rfl
  let g (s : ℝ) : ℝ := reTraceCLM (P s * Kᴴ * Q s * K)
  let g' (s : ℝ) : ℝ := -reTraceCLM (P s * C * P s * Kᴴ * Q s * K + P s * Kᴴ * Q s * D * Q s * K)
  let g'' (s : ℝ) : ℝ :=
    2 * reTraceCLM (P s * C * P s * C * P s * Kᴴ * Q s * K) +
      2 * reTraceCLM (P s * C * P s * Kᴴ * Q s * D * Q s * K) +
      2 * reTraceCLM (P s * Kᴴ * Q s * D * Q s * D * Q s * K)
  have hd_inv : ∀ (A B : Matrix n n 𝕜) {s : ℝ}, (A + s • B).PosDef →
      HasDerivAt (fun u : ℝ ↦ (A + u • B)⁻¹) (-((A + s • B)⁻¹ * B * (A + s • B)⁻¹)) s := by
    intro A B s hM
    obtain ⟨u, hu⟩ := hM.isUnit
    have hd : HasDerivAt (fun u : ℝ ↦ A + u • B) B s := by
      simpa only [one_smul] using! ((hasDerivAt_id s).smul_const B).const_add A
    simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using!
      (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq s hd hu
  have hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hP := hd_inv X₁ C (hXpd s hs); have hQ := hd_inv Y₁ D (hYpd s hs)
    have hPQ := (hP.mul_const Kᴴ).mul (hQ.mul_const K)
    refine (reTraceCLM.hasFDerivAt.comp_hasDerivAt s hPQ).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          simp only [g, Function.comp_apply, Pi.mul_apply, P, Q, X, Y, Matrix.mul_assoc])
      |>.congr_deriv ?_
    simp only [g', map_neg, map_add, Matrix.neg_mul, Matrix.mul_neg, P, Q, Matrix.mul_assoc]
    ring
  have hg'' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s := fun s hs ↦ by
    have hP := hd_inv X₁ C (hXpd s hs); have hQ := hd_inv Y₁ D (hYpd s hs)
    have hT1 := (((hP.mul_const C).mul hP).mul_const Kᴴ).mul (hQ.mul_const K)
    have hT2 := (hP.mul_const Kᴴ).mul (((hQ.mul_const D).mul hQ).mul_const K)
    refine ((reTraceCLM.hasFDerivAt.comp_hasDerivAt s (hT1.add hT2)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          simp only [g', Function.comp_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
            P, Q, X, Y, Matrix.mul_assoc])
      |>.congr_deriv ?_
    simp only [g'', map_add, map_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul,
      Matrix.mul_add, Pi.mul_apply, P, Q, Matrix.mul_assoc]
    ring
  have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s hs ↦ (hg' s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg' s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ (hg'' s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      dsimp only [g'']; rw [hre, hre, hre]
      exact inv_mul_inv_second_deriv_nonneg K C D (hXpd s (interior_subset hs))
        (hYpd s (interior_subset hs)) hC hD)
  obtain rfl : a = 1 - b := by linarith
  have hcomb : g b ≤ (1 - b) * g 0 + b * g 1 := by
    simpa only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] using
      hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hg0 : g 0 = RCLike.re (X₁⁻¹ * Kᴴ * Y₁⁻¹ * K).trace := by
    dsimp only [g]; rw [hre]; simp [P, Q, X, Y]
  have hg1 : g 1 = RCLike.re (X₂⁻¹ * Kᴴ * Y₂⁻¹ * K).trace := by
    dsimp only [g]; rw [hre]; simp [P, Q, X, Y, C, D]
  have hgb : g b = RCLike.re (((1 - b) • X₁ + b • X₂)⁻¹ * Kᴴ *
      ((1 - b) • Y₁ + b • Y₂)⁻¹ * K).trace := by
    dsimp only [g]; rw [hre]; simp only [P, Q, hXeq b, hYeq b]
  rw [← hg0, ← hg1, ← hgb]; exact hcomb

private lemma re_trace_inv_mul_rpow_eq_integral (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) :
    let f := fun t : ℝ ↦ t ^ q * RCLike.re (X⁻¹ * Kᴴ * (Y + t • 1)⁻¹ * K).trace
    IntegrableOn f (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), f t =
        (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (q + 1) u 1) *
          RCLike.re (X⁻¹ * Kᴴ * Y ^ q * K).trace := by
  intro f
  set a := hX.isHermitian.eigenvalues; set b := hY.isHermitian.eigenvalues
  set w := fun p : n × n ↦
    ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * Kᴴ *
      (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2
  have hXinv : X⁻¹ = cfc (fun x : ℝ ↦ x ^ (-1 : ℝ)) X := by
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_eq_rpow_neg_one hX.isStrictlyPositive,
      CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
  have hfeq : ∀ t > 0, f t =
      ∑ p : n × n, (a p.1 ^ (-1 : ℝ) * (t ^ q * (b p.2 + t)⁻¹)) * w p := fun t ht ↦ by
    rw [show f t = t ^ q * RCLike.re (X⁻¹ * Kᴴ * (Y + t • 1)⁻¹ * K).trace from rfl, hXinv,
      ← cfc_inv_add_const hY.posSemidef ht,
      re_trace_cfc_mul_conj_cfc_mul K hX.isHermitian hY.isHermitian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [add_comm (b p.2) t]; ring
  have hint : ∀ p : n × n,
      IntegrableOn (fun t : ℝ ↦ (a p.1 ^ (-1 : ℝ) * (t ^ q * (b p.2 + t)⁻¹)) * w p) (Ioi 0) :=
    fun p ↦ ((integrableOn_neg_rpow_shift hq (hY.eigenvalues_pos p.2)).const_mul _).mul_const _
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun p _ ↦ hint p)
      (fun t ht ↦ (hfeq t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfeq, integral_finsetSum _ fun p _ ↦ hint p,
    hXinv, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
    re_trace_cfc_mul_conj_cfc_mul K hX.isHermitian hY.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, integral_neg_rpow_shift hq (hY.eigenvalues_pos p.2)]
  ring

private lemma re_trace_rpow_mul_rpow_eq_integral (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) (q : ℝ) :
    let f := fun s : ℝ ↦ s ^ p * RCLike.re ((X + s • 1)⁻¹ * Kᴴ * Y ^ q * K).trace
    IntegrableOn f (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), f s =
        (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1) *
          RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace := by
  intro f
  set a := hX.isHermitian.eigenvalues; set b := hY.isHermitian.eigenvalues
  set w := fun r : n × n ↦
    ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * Kᴴ *
      (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) r.1 r.2‖ ^ 2
  have hfeq : ∀ s > 0, f s =
      ∑ r : n × n, ((s ^ p * (a r.1 + s)⁻¹) * b r.2 ^ q) * w r := fun s hs ↦ by
    rw [show f s = s ^ p * RCLike.re ((X + s • 1)⁻¹ * Kᴴ * Y ^ q * K).trace from rfl,
      ← cfc_inv_add_const hX.posSemidef hs, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
      re_trace_cfc_mul_conj_cfc_mul K hX.isHermitian hY.isHermitian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [add_comm (a r.1) s]; ring
  have hint : ∀ r : n × n,
      IntegrableOn (fun s : ℝ ↦ ((s ^ p * (a r.1 + s)⁻¹) * b r.2 ^ q) * w r) (Ioi 0) :=
    fun r ↦ ((integrableOn_neg_rpow_shift hp (hX.eigenvalues_pos r.1)).mul_const _).mul_const _
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun r _ ↦ hint r)
      (fun s hs ↦ (hfeq s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfeq, integral_finsetSum _ fun r _ ↦ hint r,
    CFC.rpow_eq_cfc_real hX.posSemidef.nonneg, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
    re_trace_cfc_mul_conj_cfc_mul K hX.isHermitian hY.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_mul_const, integral_mul_const, integral_neg_rpow_shift hp (hX.eigenvalues_pos r.1)]
  ring

private lemma jointConvex_re_trace_inv_mul_rpow (K : Matrix n n 𝕜) {q : ℝ}
    (hq1 : -1 ≤ q) (hq0 : q ≤ 0) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂)⁻¹ * Kᴴ * (a • Y₁ + b • Y₂) ^ q * K).trace ≤
      a * RCLike.re (X₁⁻¹ * Kᴴ * Y₁ ^ q * K).trace +
        b * RCLike.re (X₂⁻¹ * Kᴴ * Y₂ ^ q * K).trace := by
  set X := a • X₁ + b • X₂; set Y := a • Y₁ + b • Y₂
  have hX : X.PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hY : Y.PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hinv : ∀ {M : Matrix n n 𝕜}, M.PosDef → M ^ (-1 : ℝ) = M⁻¹ := fun hM ↦ by
      rw [← CFC.inverse_eq_rpow_neg_one hM.isStrictlyPositive, ← Matrix.nonsing_inv_eq_ringInverse]
    rw [hinv hY, hinv hY₁, hinv hY₂]
    exact jointConvex_re_trace_inv_mul_inv K hX₁ hX₂ hY₁ hY₂ ha hb hab
  rcases eq_or_lt_of_le hq0 with rfl | hq0_lt
  · rw [CFC.rpow_zero Y hY.posSemidef.nonneg, CFC.rpow_zero Y₁ hY₁.posSemidef.nonneg,
      CFC.rpow_zero Y₂ hY₂.posSemidef.nonneg]
    have hle := re_trace_mul_le_of_le_posSemidef_left
      (convexOn_posDef_inv.2 hX₁ hX₂ ha hb hab) (posSemidef_conjTranspose_mul_self K)
    simpa only [Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, map_add,
      RCLike.smul_re, Matrix.mul_assoc] using hle
  · have hq : q ∈ Ioo (-1 : ℝ) 0 := ⟨hq1_lt, hq0_lt⟩
    set c := ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (q + 1) u 1
    have hc : 0 < c := Real.integral_rpowIntegrand₀₁_one_pos ⟨by linarith, by linarith⟩
    have hI := re_trace_inv_mul_rpow_eq_integral K hX hY hq
    have hI₁ := re_trace_inv_mul_rpow_eq_integral K hX₁ hY₁ hq
    have hI₂ := re_trace_inv_mul_rpow_eq_integral K hX₂ hY₂ hq
    refine le_of_mul_le_mul_left ?_ hc
    calc c * RCLike.re (X⁻¹ * Kᴴ * Y ^ q * K).trace
        = ∫ t in Ioi (0 : ℝ), t ^ q * RCLike.re (X⁻¹ * Kᴴ * (Y + t • 1)⁻¹ * K).trace :=
            hI.2.symm
      _ ≤ ∫ t in Ioi (0 : ℝ),
            (a * (t ^ q * RCLike.re (X₁⁻¹ * Kᴴ * (Y₁ + t • 1)⁻¹ * K).trace) +
             b * (t ^ q * RCLike.re (X₂⁻¹ * Kᴴ * (Y₂ + t • 1)⁻¹ * K).trace)) := by
          refine setIntegral_mono_on hI.1 ((hI₁.1.const_mul a).add (hI₂.1.const_mul b))
            measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hcombY : a • (Y₁ + t • (1 : Matrix n n 𝕜)) + b • (Y₂ + t • 1) = Y + t • 1 := by
            rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
          have hstep := jointConvex_re_trace_inv_mul_inv K hX₁ hX₂
            (hY₁.add (PosDef.one.smul ht)) (hY₂.add (PosDef.one.smul ht)) ha hb hab
          rw [hcombY] at hstep
          have htq : 0 ≤ t ^ q := Real.rpow_nonneg ht.le q
          nlinarith
      _ = c * (a * RCLike.re (X₁⁻¹ * Kᴴ * Y₁ ^ q * K).trace +
              b * RCLike.re (X₂⁻¹ * Kᴴ * Y₂ ^ q * K).trace) := by
          rw [integral_add (hI₁.1.const_mul a) (hI₂.1.const_mul b), integral_const_mul,
            integral_const_mul, hI₁.2, hI₂.2]; ring

/-- **Ando's joint convexity theorem — Regime 1 (`-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`, explicit form):**
for `K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`,
`(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_rpow_mul_rpow_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : -1 ≤ q) (hq0 : q ≤ 0)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ q * K).trace ≤
      a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ q * K).trace +
        b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ q * K).trace := by
  set X := a • X₁ + b • X₂; set Y := a • Y₁ + b • Y₂
  have hX : X.PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hY : Y.PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · have hinv : ∀ {M : Matrix n n 𝕜}, M.PosDef → M ^ (-1 : ℝ) = M⁻¹ := fun hM ↦ by
      rw [← CFC.inverse_eq_rpow_neg_one hM.isStrictlyPositive, ← Matrix.nonsing_inv_eq_ringInverse]
    rw [hinv hX, hinv hX₁, hinv hX₂]
    exact jointConvex_re_trace_inv_mul_rpow K hq1 hq0 hX₁ hX₂ hY₁ hY₂ ha hb hab
  rcases eq_or_lt_of_le hp0 with rfl | hp0_lt
  · rw [CFC.rpow_zero X hX.posSemidef.nonneg, CFC.rpow_zero X₁ hX₁.posSemidef.nonneg,
      CFC.rpow_zero X₂ hX₂.posSemidef.nonneg, Matrix.one_mul, trace_conj_mul_eq K,
      trace_conj_mul_eq K, trace_conj_mul_eq K]
    have hconv := (convexOn_posDef_rpow_neg_one_zero ⟨hq1, hq0⟩).2 hY₁ hY₂ ha hb hab
    have hle := re_trace_mul_le_of_le_posSemidef_right (posSemidef_self_mul_conjTranspose K) hconv
    simpa only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, map_add, RCLike.smul_re]
      using hle
  · have hp : p ∈ Ioo (-1 : ℝ) 0 := ⟨hp1_lt, hp0_lt⟩
    set c := ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1
    have hc : 0 < c := Real.integral_rpowIntegrand₀₁_one_pos ⟨by linarith, by linarith⟩
    have hI := re_trace_rpow_mul_rpow_eq_integral K hX hY hp q
    have hI₁ := re_trace_rpow_mul_rpow_eq_integral K hX₁ hY₁ hp q
    have hI₂ := re_trace_rpow_mul_rpow_eq_integral K hX₂ hY₂ hp q
    refine le_of_mul_le_mul_left ?_ hc
    calc c * RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace
        = ∫ s in Ioi (0 : ℝ), s ^ p * RCLike.re ((X + s • 1)⁻¹ * Kᴴ * Y ^ q * K).trace :=
            hI.2.symm
      _ ≤ ∫ s in Ioi (0 : ℝ),
            (a * (s ^ p * RCLike.re ((X₁ + s • 1)⁻¹ * Kᴴ * Y₁ ^ q * K).trace) +
             b * (s ^ p * RCLike.re ((X₂ + s • 1)⁻¹ * Kᴴ * Y₂ ^ q * K).trace)) := by
          refine setIntegral_mono_on hI.1 ((hI₁.1.const_mul a).add (hI₂.1.const_mul b))
            measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          have hcombX : a • (X₁ + s • (1 : Matrix n n 𝕜)) + b • (X₂ + s • 1) = X + s • 1 := by
            rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
          have hstep := jointConvex_re_trace_inv_mul_rpow K hq1 hq0
            (hX₁.add (PosDef.one.smul hs)) (hX₂.add (PosDef.one.smul hs)) hY₁ hY₂ ha hb hab
          rw [hcombX] at hstep
          have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs.le p
          nlinarith
      _ = c * (a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ q * K).trace +
              b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ q * K).trace) := by
          rw [integral_add (hI₁.1.const_mul a) (hI₂.1.const_mul b), integral_const_mul,
            integral_const_mul, hI₁.2, hI₂.2]; ring

/-- **Ando's joint convexity theorem — Regime 1 (`ConvexOn` form):** for `K : Matrix n n 𝕜` and
`-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly convex
on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_rpow_mul_rpow_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : -1 ≤ q) (hq0 : q ≤ 0) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (r.1 ^ p * Kᴴ * r.2 ^ q * K).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_rpow_mul_rpow_neg K hp1 hp0 hq1 hq0 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Ando's joint convexity theorem — Regime 1 (conjugate-transpose order, explicit form):** for
`K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_conj_rpow_mul_rpow_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : -1 ≤ q) (hq0 : q ≤ 0)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ q).trace ≤
      a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ q).trace := by
  simp only [re_trace_conj_rpow_eq K]
  exact jointConvex_re_trace_rpow_mul_rpow_neg Kᴴ hp1 hp0 hq1 hq0 hX₁ hX₂ hY₁ hY₂ ha hb hab

/-- **Ando's joint convexity theorem — Regime 1 (conjugate-transpose order, `ConvexOn` form):**
for `K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `-1 ≤ q ≤ 0`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on
`{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_conj_rpow_mul_rpow_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : -1 ≤ q) (hq0 : q ≤ 0) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (Kᴴ * r.1 ^ p * K * r.2 ^ q).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_conj_rpow_mul_rpow_neg K hp1 hp0 hq1 hq0 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-! ### Ando's Convexity Theorem — Regime 2 (`-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`) and Regime 2' -/

private lemma quadOverLin_kronecker_neg_one_two (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    RCLike.re (star (vecOf Kᴴ) ⬝ᵥ
        quadOverLin ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) (X ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vecOf Kᴴ) =
      RCLike.re (X ^ (-1 : ℝ) * Kᴴ * Y ^ (2 : ℝ) * K).trace := by
  have hquad : quadOverLin ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) (X ⊗ₖ (1 : Matrix n n 𝕜)) =
      X⁻¹ ⊗ₖ (Y ^ (2 : ℝ))ᵀ := by
    have hYH : (Yᵀ)ᴴ = Yᵀ := by ext i j; simpa using congr_fun₂ hY.isHermitian.eq j i
    have hY2 : Y ^ (2 : ℝ) = Y * Y := by
      simpa only [Nat.cast_ofNat, pow_two] using CFC.rpow_natCast Y 2 hY.posSemidef.nonneg
    have hinv : (X ⊗ₖ (1 : Matrix n n 𝕜))⁻¹ = X⁻¹ ⊗ₖ (1 : Matrix n n 𝕜) := by
      let _ : Invertible X := hX.isUnit.invertible
      apply Matrix.inv_eq_right_inv
      rw [← mul_kronecker_mul, Matrix.mul_inv_of_invertible, Matrix.mul_one, one_kronecker_one]
    rw [quadOverLin_def, conjTranspose_kronecker, conjTranspose_one, hYH, hinv,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one Yᵀ, hY2, transpose_mul]
  have hvec : ∀ A B : Matrix n n 𝕜,
      star (vecOf Kᴴ) ⬝ᵥ (A ⊗ₖ Bᵀ) *ᵥ vecOf Kᴴ = (A * Kᴴ * B * K).trace := fun A B ↦ by
    have hmul : ∀ i j, ((A ⊗ₖ Bᵀ) *ᵥ vecOf Kᴴ) (i, j) = (A * Kᴴ * B) i j := fun i j ↦ by
      simp only [mulVec, dotProduct, kroneckerMap_apply, vecOf, Fintype.sum_prod_type,
        Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [show (A * Kᴴ * B * K).trace = (K * (A * Kᴴ * B)).trace from
        (trace_mul_comm K (A * Kᴴ * B)).symm.trans (by simp only [Matrix.mul_assoc])]
    simp only [dotProduct, Fintype.sum_prod_type, hmul, trace, diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp only [vecOf, Pi.star_apply, conjTranspose_apply, star_star]
  rw [hquad, hvec, ← CFC.inverse_eq_rpow_neg_one hX.isStrictlyPositive,
    ← Matrix.nonsing_inv_eq_ringInverse]

private lemma quadOverLin_kronecker_eq_sum (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    RCLike.re (star (vecOf Kᴴ) ⬝ᵥ quadOverLin ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)
        (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) *ᵥ vecOf Kᴴ) =
      ∑ p : n × n, (hY.isHermitian.eigenvalues p.2 ^ 2 /
        (t⁻¹ * hX.isHermitian.eigenvalues p.1 + hY.isHermitian.eigenvalues p.2)) *
        ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * Kᴴ *
          (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2 := by
  set a := hX.isHermitian.eigenvalues; set b := hY.isHermitian.eigenvalues
  set U : Matrix n n 𝕜 := ↑hX.isHermitian.eigenvectorUnitary
  set V : Matrix n n 𝕜 := ↑hY.isHermitian.eigenvectorUnitary
  set Vbar := V.map star; set W : Matrix (n × n) (n × n) 𝕜 := U ⊗ₖ Vbar
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hVbH : Vbarᴴ = Vᴴ.map star := by ext i j; simp [Vbar]
  have hVb1 : Vbar * Vbarᴴ = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_mul_star_self _)
  have hVb2 : Vbarᴴ * Vbar = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_star_mul_self _)
  have hWH : Wᴴ = Uᴴ ⊗ₖ Vbarᴴ := conjTranspose_kronecker U Vbar
  have hW1 : W * Wᴴ = 1 := by rw [hWH, ← mul_kronecker_mul, hU1, hVb1, one_kronecker_one]
  have hW2 : Wᴴ * W = 1 := by rw [hWH, ← mul_kronecker_mul, hU2, hVb2, one_kronecker_one]
  set da : n × n → 𝕜 := fun p ↦ ((t⁻¹ * a p.1 : ℝ) : 𝕜)
  set db : n × n → 𝕜 := fun p ↦ (b p.2 : 𝕜)
  set ds : n × n → 𝕜 := fun p ↦ ((t⁻¹ * a p.1 + b p.2 : ℝ) : 𝕜)
  set dq : n × n → ℝ := fun p ↦ b p.2 ^ 2 / (t⁻¹ * a p.1 + b p.2)
  have hX1 : t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) = W * diagonal da * Wᴴ := by
    have hX0 : X ⊗ₖ (1 : Matrix n n 𝕜) = W * diagonal (fun p : n × n ↦ (a p.1 : 𝕜)) * Wᴴ := by
      symm; rw [← show diagonal (RCLike.ofReal ∘ a) ⊗ₖ (1 : Matrix n n 𝕜) =
            diagonal (fun p : n × n ↦ (a p.1 : 𝕜)) by
          ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
            simp [kroneckerMap_apply, hik, hjl],
        hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← show X = U * diagonal (RCLike.ofReal ∘ a) * Uᴴ by
          simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
            hX.isHermitian.spectral_theorem, mul_one, hVb1]
    rw [hX0, RCLike.real_smul_eq_coe_smul (K := 𝕜), ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext p q; by_cases h : p = q <;> simp [da, h]
  have hY1 : (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ = W * diagonal db * Wᴴ := by
    symm; rw [← show (1 : Matrix n n 𝕜) ⊗ₖ diagonal (RCLike.ofReal ∘ b) = diagonal db by
        ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
          simp [db, kroneckerMap_apply, hik, hjl],
      hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← transpose_spectral hY.isHermitian, mul_one, hU1]
  have hSinv : (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)⁻¹ =
      W * diagonal (fun p ↦ (ds p)⁻¹) * Wᴴ := by
    rw [show t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ = W * diagonal ds * Wᴴ by
      rw [hX1, hY1, ← show diagonal da + diagonal db = diagonal ds by
        ext p q; by_cases h : p = q <;> simp [da, db, ds, h], Matrix.mul_add, Matrix.add_mul]]
    apply Matrix.inv_eq_right_inv
    have hdd : diagonal ds * diagonal (fun p ↦ (ds p)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
      · subst h; have := hX.eigenvalues_pos p.1; have := hY.eigenvalues_pos p.2
        simp only [diagonal_apply_eq, one_apply_eq]
        exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (by positivity))
      · simp [h]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal ds), hdd, Matrix.one_mul, hW1]
  have hYH : ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)ᴴ = (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    congr 1; ext i j; simpa using congr_fun₂ hY.isHermitian.eq j i
  rw [show quadOverLin ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)
        (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) =
      W * diagonal (fun p ↦ (dq p : 𝕜)) * Wᴴ by
    rw [quadOverLin_def, hYH, hSinv, hY1]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal db),
      ← Matrix.mul_assoc (diagonal db * _)]
    congr 2; simp only [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
    · subst h; simp only [diagonal_apply_eq, db, ds, dq]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]; congr 1; ring
    · simp [diagonal_apply_ne _ h], re_star_dotProduct_conj_diagonal]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; congr 2
  rw [show (Wᴴ *ᵥ vecOf Kᴴ) (i, j) = (Uᴴ * Kᴴ * V) i j by
    rw [hWH]
    simp only [mulVec, dotProduct, kroneckerMap_apply, vecOf, Fintype.sum_prod_type,
      Matrix.mul_apply, conjTranspose_apply, Vbar, map_apply, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]

private lemma edge_rpow_integrand_eq {p a b t : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t ^ (p - 1) * (b ^ 2 / (t⁻¹ * a + b)) =
      (b ^ 2 / a) * Real.rpowIntegrand₀₁ (p + 1) t (a / b) := by
  have hp1 : p + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp1 ht.le (div_nonneg ha.le hb.le), add_sub_cancel_right,
    Real.rpow_sub_one ht.ne']
  have h1 : t⁻¹ * a + b ≠ 0 := by positivity
  have h2 : t + a / b ≠ 0 := by positivity
  field_simp [ha.ne', hb.ne', ht.ne', h1, h2]; ring

private lemma integrableOn_edge_rpow {p a b : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (b ^ 2 / (t⁻¹ * a + b))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (div_nonneg ha.le hb.le)).const_mul (b ^ 2 / a))
    (fun _ ht ↦ (edge_rpow_integrand_eq hp ha hb ht).symm) measurableSet_Ioi

private lemma integral_edge_rpow {p a b : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0)
    (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (b ^ 2 / (t⁻¹ * a + b)) =
      (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1) * (a ^ p * b ^ (1 - p)) := by
  have hp1 : p + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ edge_rpow_integrand_eq hp ha hb ht,
    integral_const_mul,
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp1 (div_nonneg ha.le hb.le),
    Real.div_rpow ha.le hb.le]
  set c := ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1
  calc b ^ 2 / a * (a ^ (p + 1) / b ^ (p + 1) * c)
      = c * ((a ^ (-1 : ℝ) * a ^ (p + 1)) * (b ^ (2 : ℝ) * b ^ (-(p + 1)))) := by
        rw [Real.rpow_neg_one, Real.rpow_neg hb.le, Real.rpow_two]; ring
    _ = c * (a ^ p * b ^ (1 - p)) := by
        rw [← Real.rpow_add ha, ← Real.rpow_add hb,
          show (-1 : ℝ) + (p + 1) = p by ring, show (2 : ℝ) + -(p + 1) = 1 - p by ring]

private def andoEdgeIntegrand (K X Y : Matrix n n 𝕜) (p t : ℝ) : ℝ :=
  t ^ (p - 1) * RCLike.re (star (vecOf Kᴴ) ⬝ᵥ quadOverLin ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)
    (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) *ᵥ vecOf Kᴴ)

private lemma andoEdgeIntegrand_eq_sum (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    andoEdgeIntegrand K X Y p t =
      ∑ r : n × n, (t ^ (p - 1) * (hY.isHermitian.eigenvalues r.2 ^ 2 /
        (t⁻¹ * hX.isHermitian.eigenvalues r.1 + hY.isHermitian.eigenvalues r.2))) *
        ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * Kᴴ *
          (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) r.1 r.2‖ ^ 2 := by
  rw [andoEdgeIntegrand, quadOverLin_kronecker_eq_sum K hX hY ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrableOn_andoEdgeIntegrand (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) :
    IntegrableOn (andoEdgeIntegrand K X Y p) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum Finset.univ fun r _ ↦
      (integrableOn_edge_rpow hp (hX.eigenvalues_pos r.1) (hY.eigenvalues_pos r.2)).mul_const _)
    (fun _ ht ↦ (andoEdgeIntegrand_eq_sum K hX hY p ht).symm) measurableSet_Ioi

private lemma integral_andoEdgeIntegrand (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) :
    ∫ t in Ioi (0 : ℝ), andoEdgeIntegrand K X Y p t =
      (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1) *
        RCLike.re (X ^ p * Kᴴ * Y ^ (1 - p) * K).trace := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ andoEdgeIntegrand_eq_sum K hX hY p ht,
    integral_finsetSum _ fun r _ ↦
      (integrableOn_edge_rpow hp (hX.eigenvalues_pos r.1) (hY.eigenvalues_pos r.2)).mul_const _,
    CFC.rpow_eq_cfc_real hX.posSemidef.nonneg, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
    re_trace_cfc_mul_conj_cfc_mul K hX.isHermitian hY.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_mul_const, integral_edge_rpow hp (hX.eigenvalues_pos r.1) (hY.eigenvalues_pos r.2)]
  ring

private lemma andoEdgeIntegrand_convex_step (K : Matrix n n 𝕜) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {a b p t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t) :
    andoEdgeIntegrand K (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) p t ≤
      a * andoEdgeIntegrand K X₁ Y₁ p t + b * andoEdgeIntegrand K X₂ Y₂ p t := by
  set B₁ : Matrix (n × n) (n × n) 𝕜 := (1 : Matrix n n 𝕜) ⊗ₖ Y₁ᵀ
  set B₂ : Matrix (n × n) (n × n) 𝕜 := (1 : Matrix n n 𝕜) ⊗ₖ Y₂ᵀ
  set A₁ : Matrix (n × n) (n × n) 𝕜 := t⁻¹ • (X₁ ⊗ₖ (1 : Matrix n n 𝕜)) + B₁
  set A₂ : Matrix (n × n) (n × n) 𝕜 := t⁻¹ • (X₂ ⊗ₖ (1 : Matrix n n 𝕜)) + B₂
  have hA₁ : A₁.PosDef := ((hX₁.kronecker PosDef.one).smul (inv_pos.mpr ht)).add
    (PosDef.one.kronecker hY₁.transpose)
  have hA₂ : A₂.PosDef := ((hX₂.kronecker PosDef.one).smul (inv_pos.mpr ht)).add
    (PosDef.one.kronecker hY₂.transpose)
  have hBc : (1 : Matrix n n 𝕜) ⊗ₖ (a • Y₁ + b • Y₂)ᵀ = a • B₁ + b • B₂ := by
    simp only [B₁, B₂, transpose_add, transpose_smul, kronecker_add, kronecker_smul]
  have hAc : t⁻¹ • ((a • X₁ + b • X₂) ⊗ₖ (1 : Matrix n n 𝕜)) +
      (1 : Matrix n n 𝕜) ⊗ₖ (a • Y₁ + b • Y₂)ᵀ = a • A₁ + b • A₂ := by
    rw [hBc, add_kronecker, smul_kronecker, smul_kronecker, smul_add]
    simp only [A₁, A₂, smul_add, smul_smul, mul_comm t⁻¹]; abel
  have hq := (convexOn_quadOverLin (𝕜 := 𝕜) (m := n × n) (n := n × n)).2
    (show (B₁, A₁) ∈ Set.univ ×ˢ {M : Matrix (n × n) (n × n) 𝕜 | M.PosDef} from ⟨trivial, hA₁⟩)
    (show (B₂, A₂) ∈ Set.univ ×ˢ {M : Matrix (n × n) (n × n) 𝕜 | M.PosDef} from ⟨trivial, hA₂⟩)
    ha hb hab
  have hquad := (Matrix.le_iff.mp hq).re_dotProduct_nonneg (vecOf Kᴴ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, map_sub, map_add, RCLike.smul_re] at hquad
  rw [andoEdgeIntegrand, andoEdgeIntegrand, andoEdgeIntegrand, hAc, hBc]
  have htpow : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht.le _
  nlinarith

private lemma jointConvex_re_trace_rpow_mul_rpow_neg_one_two (K : Matrix n n 𝕜)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ (-1 : ℝ) * Kᴴ * (a • Y₁ + b • Y₂) ^ (2 : ℝ) * K).trace ≤
      a * RCLike.re (X₁ ^ (-1 : ℝ) * Kᴴ * Y₁ ^ (2 : ℝ) * K).trace +
        b * RCLike.re (X₂ ^ (-1 : ℝ) * Kᴴ * Y₂ ^ (2 : ℝ) * K).trace := by
  have hX : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hY : (a • Y₁ + b • Y₂).PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  set B₁ : Matrix (n × n) (n × n) 𝕜 := (1 : Matrix n n 𝕜) ⊗ₖ Y₁ᵀ
  set B₂ : Matrix (n × n) (n × n) 𝕜 := (1 : Matrix n n 𝕜) ⊗ₖ Y₂ᵀ
  set A₁ : Matrix (n × n) (n × n) 𝕜 := X₁ ⊗ₖ (1 : Matrix n n 𝕜)
  set A₂ : Matrix (n × n) (n × n) 𝕜 := X₂ ⊗ₖ (1 : Matrix n n 𝕜)
  have hBc : (1 : Matrix n n 𝕜) ⊗ₖ (a • Y₁ + b • Y₂)ᵀ = a • B₁ + b • B₂ := by
    simp only [B₁, B₂, transpose_add, transpose_smul, kronecker_add, kronecker_smul]
  have hAc : (a • X₁ + b • X₂) ⊗ₖ (1 : Matrix n n 𝕜) = a • A₁ + b • A₂ := by
    simp only [A₁, A₂, add_kronecker, smul_kronecker]
  have hq := (convexOn_quadOverLin (𝕜 := 𝕜) (m := n × n) (n := n × n)).2
    (show (B₁, A₁) ∈ Set.univ ×ˢ {M : Matrix (n × n) (n × n) 𝕜 | M.PosDef} from
      ⟨trivial, hX₁.kronecker PosDef.one⟩)
    (show (B₂, A₂) ∈ Set.univ ×ˢ {M : Matrix (n × n) (n × n) 𝕜 | M.PosDef} from
      ⟨trivial, hX₂.kronecker PosDef.one⟩)
    ha hb hab
  have hquad := (Matrix.le_iff.mp hq).re_dotProduct_nonneg (vecOf Kᴴ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, map_sub, map_add, RCLike.smul_re, ← hBc, ← hAc] at hquad
  rw [← quadOverLin_kronecker_neg_one_two K hX hY, ← quadOverLin_kronecker_neg_one_two K hX₁ hY₁,
    ← quadOverLin_kronecker_neg_one_two K hX₂ hY₂]
  linarith

private lemma jointConvex_re_trace_rpow_mul_rpow_edge (K : Matrix n n 𝕜) {p : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p < 0) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ (1 - p) * K).trace ≤
      a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ (1 - p) * K).trace +
        b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ (1 - p) * K).trace := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · rw [show (1 - (-1 : ℝ) : ℝ) = 2 by norm_num]
    exact jointConvex_re_trace_rpow_mul_rpow_neg_one_two K hX₁ hX₂ hY₁ hY₂ ha hb hab
  · have hp : p ∈ Ioo (-1 : ℝ) 0 := ⟨hp1_lt, hp0⟩
    have hX : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
    have hY : (a • Y₁ + b • Y₂).PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
    set c := ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p + 1) u 1
    have hc : 0 < c := Real.integral_rpowIntegrand₀₁_one_pos ⟨by linarith, by linarith⟩
    refine le_of_mul_le_mul_left ?_ hc
    calc c * RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ (1 - p) * K).trace
        = ∫ t in Ioi (0 : ℝ), andoEdgeIntegrand K (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) p t :=
            (integral_andoEdgeIntegrand K hX hY hp).symm
      _ ≤ ∫ t in Ioi (0 : ℝ),
            (a * andoEdgeIntegrand K X₁ Y₁ p t + b * andoEdgeIntegrand K X₂ Y₂ p t) :=
          setIntegral_mono_on (integrableOn_andoEdgeIntegrand K hX hY hp)
            (((integrableOn_andoEdgeIntegrand K hX₁ hY₁ hp).const_mul a).add
              ((integrableOn_andoEdgeIntegrand K hX₂ hY₂ hp).const_mul b))
            measurableSet_Ioi fun _ ht ↦
              andoEdgeIntegrand_convex_step K hX₁ hX₂ hY₁ hY₂ ha hb hab ht
      _ = c * (a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ (1 - p) * K).trace +
              b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ (1 - p) * K).trace) := by
          rw [integral_add ((integrableOn_andoEdgeIntegrand K hX₁ hY₁ hp).const_mul a)
              ((integrableOn_andoEdgeIntegrand K hX₂ hY₂ hp).const_mul b),
            integral_const_mul, integral_const_mul,
            integral_andoEdgeIntegrand K hX₁ hY₁ hp, integral_andoEdgeIntegrand K hX₂ hY₂ hp]
          ring

/-- **Ando's joint convexity theorem — Regime 2 (`-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`, explicit form):**
for `K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`,
`(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_rpow_mul_rpow_neg_pos (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : 1 - p ≤ q) (hq2 : q ≤ 2)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ q * K).trace ≤
      a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ q * K).trace +
        b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ q * K).trace := by
  set X := a • X₁ + b • X₂; set Y := a • Y₁ + b • Y₂
  have hX : X.PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hY : Y.PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  rcases eq_or_lt_of_le hp0 with rfl | hp0_lt
  · rw [CFC.rpow_zero X hX.posSemidef.nonneg, CFC.rpow_zero X₁ hX₁.posSemidef.nonneg,
      CFC.rpow_zero X₂ hX₂.posSemidef.nonneg, Matrix.one_mul, trace_conj_mul_eq K,
      trace_conj_mul_eq K, trace_conj_mul_eq K]
    have hconv := (convexOn_posSemidef_rpow ⟨by linarith, hq2⟩).2 hY₁.posSemidef hY₂.posSemidef
      ha hb hab
    have hle := re_trace_mul_le_of_le_posSemidef_right (posSemidef_self_mul_conjTranspose K) hconv
    simpa only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, map_add, RCLike.smul_re]
      using hle
  rcases eq_or_lt_of_le hq1 with hq_eq | hq_lt
  · rw [← hq_eq]
    exact jointConvex_re_trace_rpow_mul_rpow_edge K hp1 hp0_lt hX₁ hX₂ hY₁ hY₂ ha hb hab
  · set p₀ : ℝ := 1 - q
    have hp₀_ge : -1 ≤ p₀ := by dsimp [p₀]; linarith
    have hp₀_lt : p₀ < p := by dsimp [p₀]; linarith
    have hp₀_neg : p₀ < 0 := lt_trans hp₀_lt hp0_lt
    set r : ℝ := p / p₀
    have hr0 : 0 < r := div_pos_of_neg_of_neg hp0_lt hp₀_neg
    have hr1 : r < 1 := (div_lt_one_of_neg hp₀_neg).mpr hp₀_lt
    have hrp₀ : r * p₀ = p := div_mul_cancel₀ p hp₀_neg.ne
    have hq_eq : 1 - p₀ = q := by dsimp [p₀]; ring
    set Xbar := a • X₁ ^ r + b • X₂ ^ r
    have hXbar : Xbar.PosDef :=
      TauCeti.convex_setOfPred_posDef (hX₁.rpow_posDef r) (hX₂.rpow_posDef r) ha hb hab
    have hanti : X ^ p ≤ Xbar ^ p₀ := by
      have h2 := hXbar.rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨hp₀_ge, hp₀_neg.le⟩
        (posSemidef_rpow_concave_comb hr0.le hr1.le hX₁.posSemidef hX₂.posSemidef ha hb hab)
      rwa [CFC.rpow_rpow X r p₀ hX.isStrictlyPositive, hrp₀] at h2
    have hstep1 : RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace ≤
        RCLike.re (Xbar ^ p₀ * Kᴴ * Y ^ q * K).trace := by
      have htr : ∀ M : Matrix n n 𝕜, (M * Kᴴ * Y ^ q * K).trace =
          (M * (Kᴴ * Y ^ q * K)).trace := fun M ↦ by simp only [Matrix.mul_assoc]
      rw [htr _, htr _]
      exact re_trace_mul_le_of_le_posSemidef_left hanti
        ((hY.rpow_posDef q).posSemidef.conjTranspose_mul_mul_same K)
    have hstep2 := jointConvex_re_trace_rpow_mul_rpow_edge K hp₀_ge hp₀_neg
      (hX₁.rpow_posDef r) (hX₂.rpow_posDef r) hY₁ hY₂ ha hb hab
    rw [hq_eq, CFC.rpow_rpow X₁ r p₀ hX₁.isStrictlyPositive,
      CFC.rpow_rpow X₂ r p₀ hX₂.isStrictlyPositive, hrp₀] at hstep2
    exact hstep1.trans hstep2

/-- **Ando's joint convexity theorem — Regime 2 (`ConvexOn` form):** for `K : Matrix n n 𝕜` and
`-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly
convex on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_rpow_mul_rpow_neg_pos (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : 1 - p ≤ q) (hq2 : q ≤ 2) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (r.1 ^ p * Kᴴ * r.2 ^ q * K).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_rpow_mul_rpow_neg_pos K hp1 hp0 hq1 hq2 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Ando's joint convexity theorem — Regime 2 (conjugate-transpose order, explicit form):** for
`K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_conj_rpow_mul_rpow_neg_pos (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : 1 - p ≤ q) (hq2 : q ≤ 2)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ q).trace ≤
      a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ q).trace := by
  simp only [re_trace_conj_rpow_eq K]
  exact jointConvex_re_trace_rpow_mul_rpow_neg_pos Kᴴ hp1 hp0 hq1 hq2 hX₁ hX₂ hY₁ hY₂ ha hb hab

/-- **Ando's joint convexity theorem — Regime 2 (conjugate-transpose order, `ConvexOn` form):**
for `K : Matrix n n 𝕜` and `-1 ≤ p ≤ 0`, `1 - p ≤ q ≤ 2`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on
`{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_conj_rpow_mul_rpow_neg_pos (K : Matrix n n 𝕜) {p q : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hq1 : 1 - p ≤ q) (hq2 : q ≤ 2) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (Kᴴ * r.1 ^ p * K * r.2 ^ q).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_conj_rpow_mul_rpow_neg_pos K hp1 hp0 hq1 hq2 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Ando's joint convexity theorem — Regime 2' (`-1 ≤ q ≤ 0`, `1 - q ≤ p ≤ 2`, explicit form):**
for `K : Matrix n n 𝕜` and `-1 ≤ q ≤ 0`, `1 - q ≤ p ≤ 2`,
`(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_rpow_mul_rpow_pos_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hq1 : -1 ≤ q) (hq0 : q ≤ 0) (hp1 : 1 - q ≤ p) (hp2 : p ≤ 2)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ p * Kᴴ * (a • Y₁ + b • Y₂) ^ q * K).trace ≤
      a * RCLike.re (X₁ ^ p * Kᴴ * Y₁ ^ q * K).trace +
        b * RCLike.re (X₂ ^ p * Kᴴ * Y₂ ^ q * K).trace := by
  simp only [re_trace_rpow_swap K]
  exact jointConvex_re_trace_rpow_mul_rpow_neg_pos Kᴴ hq1 hq0 hp1 hp2 hY₁ hY₂ hX₁ hX₂ ha hb hab

/-- **Ando's joint convexity theorem — Regime 2' (`ConvexOn` form):** for `K : Matrix n n 𝕜` and
`-1 ≤ q ≤ 0`, `1 - q ≤ p ≤ 2`, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is jointly
convex on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_rpow_mul_rpow_pos_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hq1 : -1 ≤ q) (hq0 : q ≤ 0) (hp1 : 1 - q ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (r.1 ^ p * Kᴴ * r.2 ^ q * K).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_rpow_mul_rpow_pos_neg K hq1 hq0 hp1 hp2 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Ando's joint convexity theorem — Regime 2' (conjugate-transpose order, explicit form):** for
`K : Matrix n n 𝕜` and `-1 ≤ q ≤ 0`, `1 - q ≤ p ≤ 2`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on positive definite
matrices. -/
theorem jointConvex_re_trace_conj_rpow_mul_rpow_pos_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hq1 : -1 ≤ q) (hq0 : q ≤ 0) (hp1 : 1 - q ≤ p) (hp2 : p ≤ 2)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ p * K * (a • Y₁ + b • Y₂) ^ q).trace ≤
      a * RCLike.re (Kᴴ * X₁ ^ p * K * Y₁ ^ q).trace +
        b * RCLike.re (Kᴴ * X₂ ^ p * K * Y₂ ^ q).trace := by
  simp only [re_trace_conj_rpow_eq K]
  exact jointConvex_re_trace_rpow_mul_rpow_pos_neg Kᴴ hq1 hq0 hp1 hp2 hX₁ hX₂ hY₁ hY₂ ha hb hab

/-- **Ando's joint convexity theorem — Regime 2' (conjugate-transpose order, `ConvexOn` form):**
for `K : Matrix n n 𝕜` and `-1 ≤ q ≤ 0`, `1 - q ≤ p ≤ 2`,
`(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly convex on
`{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_conj_rpow_mul_rpow_pos_neg (K : Matrix n n 𝕜) {p q : ℝ}
    (hq1 : -1 ≤ q) (hq0 : q ≤ 0) (hp1 : 1 - q ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (Kᴴ * r.1 ^ p * K * r.2 ^ q).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConvex_re_trace_conj_rpow_mul_rpow_pos_neg K hq1 hq0 hp1 hp2 hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-- **Ando's convexity theorem (unified form, Ando 1979 Corollary 6.3):** for `K : Matrix n n 𝕜`
and any `(p, q)` in the Ando region, `(X, Y) ↦ RCLike.re (X ^ p * Kᴴ * Y ^ q * K).trace` is
jointly convex on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_rpow_mul_rpow_ando (K : Matrix n n 𝕜) {p q : ℝ}
    (hpq : (-1 ≤ p ∧ p ≤ 0 ∧ -1 ≤ q ∧ q ≤ 0) ∨ (-1 ≤ p ∧ p ≤ 0 ∧ 1 - p ≤ q ∧ q ≤ 2) ∨
      (-1 ≤ q ∧ q ≤ 0 ∧ 1 - q ≤ p ∧ p ≤ 2)) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (r.1 ^ p * Kᴴ * r.2 ^ q * K).trace) := by
  rcases hpq with ⟨hp1, hp0, hq1, hq0⟩ | ⟨hp1, hp0, hq1, hq2⟩ | ⟨hq1, hq0, hp1, hp2⟩
  · exact convexOn_re_trace_rpow_mul_rpow_neg K hp1 hp0 hq1 hq0
  · exact convexOn_re_trace_rpow_mul_rpow_neg_pos K hp1 hp0 hq1 hq2
  · exact convexOn_re_trace_rpow_mul_rpow_pos_neg K hq1 hq0 hp1 hp2

/-- **Ando's convexity theorem (unified conjugate-transpose form):** for `K : Matrix n n 𝕜` and
any `(p, q)` in the Ando region, `(X, Y) ↦ RCLike.re (Kᴴ * X ^ p * K * Y ^ q).trace` is jointly
convex on `{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_re_trace_conj_rpow_mul_rpow_ando (K : Matrix n n 𝕜) {p q : ℝ}
    (hpq : (-1 ≤ p ∧ p ≤ 0 ∧ -1 ≤ q ∧ q ≤ 0) ∨ (-1 ≤ p ∧ p ≤ 0 ∧ 1 - p ≤ q ∧ q ≤ 2) ∨
      (-1 ≤ q ∧ q ≤ 0 ∧ 1 - q ≤ p ∧ p ≤ 2)) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun r : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ RCLike.re (Kᴴ * r.1 ^ p * K * r.2 ^ q).trace) := by
  rcases hpq with ⟨hp1, hp0, hq1, hq0⟩ | ⟨hp1, hp0, hq1, hq2⟩ | ⟨hq1, hq0, hp1, hp2⟩
  · exact convexOn_re_trace_conj_rpow_mul_rpow_neg K hp1 hp0 hq1 hq0
  · exact convexOn_re_trace_conj_rpow_mul_rpow_neg_pos K hp1 hp0 hq1 hq2
  · exact convexOn_re_trace_conj_rpow_mul_rpow_pos_neg K hq1 hq0 hp1 hp2

end Main

/-! ### Concrete `2 × 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_posDef {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2 a b b d).PosDef := by
  have hsymm : (mat2 a b b d).IsHermitian :=
    isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x =
      a * (x 0 + (b / a) * x 1) ^ 2 + ((a * d - b ^ 2) / a) * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply]
    field_simp [ha.ne']; ring]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [h1]; simp only [mul_zero, add_zero, sq]; exact mul_pos ha (mul_self_pos.mpr h0)
  · positivity

private lemma rpow_diagonal_real {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i) (r : ℝ) :
    (diagonal d) ^ r = diagonal (fun i ↦ d i ^ r) := by
  have hpsd : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr hd
  rw [CFC.rpow_eq_cfc_real hpsd.nonneg]
  ext i j
  have heig : toEuclideanLin (diagonal d) (EuclideanSpace.single j 1) =
      (d j : ℝ) • EuclideanSpace.single j 1 := by ext k; simp [toLpLin_apply]
  have hcfc := hpsd.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ r) heig
  have h' : cfc (fun x : ℝ ↦ x ^ r) (diagonal d) i j = if i = j then d j ^ r else 0 := by
    simpa [toLpLin_apply, mulVec, dotProduct] using congr_arg (fun v ↦ v.ofLp i) hcfc
  rw [h', diagonal_apply]; split_ifs with hij <;> [subst hij; skip] <;> rfl

private lemma ando_witness_mats_fin_two :
    let K := mat2 1 1 0 1; let X₁ := mat2 2 1 1 2; let X₂ := mat2 2 (-1) (-1) 2
    let Y₁ := mat2 3 0 0 1; let Y₂ := mat2 1 0 0 3
    X₁.PosDef ∧ X₂.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * Y₁ ≠ Y₁ * X₁ := by
  intro K X₁ X₂ Y₁ Y₂
  refine ⟨mat2_posDef (by norm_num) (by norm_num), mat2_posDef (by norm_num) (by norm_num),
    mat2_posDef (by norm_num) (by norm_num), mat2_posDef (by norm_num) (by norm_num),
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun₂ h 0 0; simp [K, X₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h0
  · have h0 := congr_fun₂ h 0 1; simp [X₁, Y₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h0

/-- Active non-commuting `2 × 2` witness for extended Lieb power concavity at `p = 1 / 3`,
`q = 1 / 3`. -/
theorem lieb_general_witness_fin_two :
    ∃ (K X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * Y₁ ≠ Y₁ * X₁ ∧
        (1 / 2 : ℝ) * (X₁ ^ (1 / 3 : ℝ) * Kᴴ * Y₁ ^ (1 / 3 : ℝ) * K).trace +
          (1 / 2 : ℝ) * (X₂ ^ (1 / 3 : ℝ) * Kᴴ * Y₂ ^ (1 / 3 : ℝ) * K).trace ≤
          (((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) ^ (1 / 3 : ℝ) * Kᴴ *
            ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ^ (1 / 3 : ℝ) * K).trace := by
  obtain ⟨hX₁, hX₂, hY₁, hY₂, hKX, hXY⟩ := ando_witness_mats_fin_two
  refine ⟨mat2 1 1 0 1, mat2 2 1 1 2, mat2 2 (-1) (-1) 2, mat2 3 0 0 1, mat2 1 0 0 3,
    hX₁, hX₂, hY₁, hY₂, hKX, hXY, ?_⟩
  simpa only [RCLike.re_to_real] using
    jointConcave_re_trace_rpow_mul_rpow_of_add_le_one (mat2 1 1 0 1) (p := (1 / 3 : ℝ))
      (q := (1 / 3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hX₁ hX₂ hY₁ hY₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Active non-commuting `2 × 2` witness for Ando's joint convexity theorem in Regime 1 at
`p = -1 / 2`, `q = -1 / 2`. -/
theorem ando_neg_convexity_witness_fin_two :
    ∃ (K X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * Y₁ ≠ Y₁ * X₁ ∧
        (((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) ^ (-(1 / 2 : ℝ)) * Kᴴ *
            ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ^ (-(1 / 2 : ℝ)) * K).trace ≤
          (1 / 2 : ℝ) * (X₁ ^ (-(1 / 2 : ℝ)) * Kᴴ * Y₁ ^ (-(1 / 2 : ℝ)) * K).trace +
            (1 / 2 : ℝ) * (X₂ ^ (-(1 / 2 : ℝ)) * Kᴴ * Y₂ ^ (-(1 / 2 : ℝ)) * K).trace := by
  obtain ⟨hX₁, hX₂, hY₁, hY₂, hKX, hXY⟩ := ando_witness_mats_fin_two
  refine ⟨mat2 1 1 0 1, mat2 2 1 1 2, mat2 2 (-1) (-1) 2, mat2 3 0 0 1, mat2 1 0 0 3,
    hX₁, hX₂, hY₁, hY₂, hKX, hXY, ?_⟩
  simpa only [RCLike.re_to_real] using
    jointConvex_re_trace_rpow_mul_rpow_neg (mat2 1 1 0 1) (p := -(1 / 2 : ℝ)) (q := -(1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX₁ hX₂ hY₁ hY₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Active non-commuting `2 × 2` witness for Ando's joint convexity theorem in Regime 2 at
`p = -1 / 2`, `q = 3 / 2`. -/
theorem ando_neg_pos_convexity_witness_fin_two :
    ∃ (K X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * Y₁ ≠ Y₁ * X₁ ∧
        (((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) ^ (-(1 / 2 : ℝ)) * Kᴴ *
            ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ^ (3 / 2 : ℝ) * K).trace ≤
          (1 / 2 : ℝ) * (X₁ ^ (-(1 / 2 : ℝ)) * Kᴴ * Y₁ ^ (3 / 2 : ℝ) * K).trace +
            (1 / 2 : ℝ) * (X₂ ^ (-(1 / 2 : ℝ)) * Kᴴ * Y₂ ^ (3 / 2 : ℝ) * K).trace := by
  obtain ⟨hX₁, hX₂, hY₁, hY₂, hKX, hXY⟩ := ando_witness_mats_fin_two
  refine ⟨mat2 1 1 0 1, mat2 2 1 1 2, mat2 2 (-1) (-1) 2, mat2 3 0 0 1, mat2 1 0 0 3,
    hX₁, hX₂, hY₁, hY₂, hKX, hXY, ?_⟩
  simpa only [RCLike.re_to_real] using
    jointConvex_re_trace_rpow_mul_rpow_neg_pos (mat2 1 1 0 1) (p := -(1 / 2 : ℝ)) (q := (3 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX₁ hX₂ hY₁ hY₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Sharpness counterexample: joint convexity fails at `(p, q) = (-1 / 2, 1)` where
`0 < q < 1 - p`. -/
theorem not_convexOn_re_trace_rpow_mul_rpow_neg_half_one_fin_two :
    ¬ ConvexOn ℝ ({X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ
        {Y : Matrix (Fin 2) (Fin 2) ℝ | Y.PosDef})
      (fun r : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        RCLike.re (r.1 ^ (-(1 / 2 : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ *
          r.2 ^ (1 : ℝ) * 1).trace) := by
  intro hconv
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 1]
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(49 : ℝ), 49]
  have hX₁ : X₁.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hX₂ : X₂.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hle := hconv.2
    (show (X₁, X₁) ∈ {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨hX₁, hX₁⟩)
    (show (X₂, X₂) ∈ {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨hX₂, hX₂⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, RCLike.re_to_real, smul_eq_mul, conjTranspose_one,
    Matrix.mul_one] at hle
  have hmid : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ = diagonal ![(25 : ℝ), 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₁, X₂] <;> norm_num
  have hXmid_pd : (diagonal ![(25 : ℝ), 25]).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  rw [hmid, CFC.rpow_one X₁ hX₁.posSemidef.nonneg, CFC.rpow_one X₂ hX₂.posSemidef.nonneg,
    CFC.rpow_one _ hXmid_pd.posSemidef.nonneg,
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num),
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num),
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num)] at hle
  dsimp only [X₁, X₂] at hle
  simp only [diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  have h49 : (49 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 7 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  have h25 : (25 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 5 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  rw [show (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 by norm_num, h49, h25] at hle
  norm_num at hle

/-- Sharpness counterexample: joint convexity fails at `(p, q) = (0, 3)` where `q > 2`. -/
theorem not_convexOn_re_trace_rpow_mul_rpow_zero_three_fin_two :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ ConvexOn ℝ ({X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ
          {Y : Matrix (Fin 2) (Fin 2) ℝ | Y.PosDef})
        (fun r : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
          RCLike.re (r.1 ^ (0 : ℝ) * Kᴴ * r.2 ^ (3 : ℝ) * K).trace) := by
  let K := mat2 1 0 (-1) 0
  refine ⟨K, fun hconv ↦ ?_⟩
  let Y₁ := mat2 1 (-1) (-1) 30; let Y₂ := mat2 5 1 1 30
  have hY₁ : Y₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hY₂ : Y₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hle := hconv.2
    (show ((1 : Matrix (Fin 2) (Fin 2) ℝ), Y₁) ∈
      {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨PosDef.one, hY₁⟩)
    (show ((1 : Matrix (Fin 2) (Fin 2) ℝ), Y₂) ∈
      {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨PosDef.one, hY₂⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, RCLike.re_to_real, smul_eq_mul] at hle
  have h1 : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • 1 = 1 := by
    rw [← add_smul]; norm_num
  have hmid : (1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂ = mat2 3 0 0 30 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, Y₂, mat2] <;> norm_num
  have hM_pd : (mat2 3 0 0 30).PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hM3 : ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ^ (3 : ℝ) = mat2 3 0 0 30 ^ 3 := by
    rw [hmid]; simpa only [Nat.cast_ofNat] using
      CFC.rpow_natCast (mat2 3 0 0 30) 3 hM_pd.posSemidef.nonneg
  have hY1_3 : Y₁ ^ (3 : ℝ) = Y₁ ^ 3 := by
    simpa only [Nat.cast_ofNat] using CFC.rpow_natCast Y₁ 3 hY₁.posSemidef.nonneg
  have hY2_3 : Y₂ ^ (3 : ℝ) = Y₂ ^ 3 := by
    simpa only [Nat.cast_ofNat] using CFC.rpow_natCast Y₂ 3 hY₂.posSemidef.nonneg
  rw [h1, CFC.one_rpow, Matrix.one_mul, hM3, hY1_3, hY2_3] at hle
  have hdiff : ((1 / 2 : ℝ) * (Kᴴ * Y₁ ^ 3 * K).trace + (1 / 2 : ℝ) * (Kᴴ * Y₂ ^ 3 * K).trace) -
      (Kᴴ * mat2 3 0 0 30 ^ 3 * K).trace = -9 := by
    simp only [pow_three, K, Y₁, Y₂, mat2, trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      conjTranspose_apply, Matrix.of_apply, star_trivial]
    norm_num
  linarith

end Witnesses

end Matrix
