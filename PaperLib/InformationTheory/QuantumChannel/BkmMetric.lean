module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bogoliubov–Kubo–Mori Metric and Integral Representation of Quantum Relative Entropy

Finite-dimensional Bogoliubov–Kubo–Mori (BKM) metric $g_\sigma(X)$ on `Matrix n n ℂ`, spectral
expansion and kernel support criterion, Hilbert-seminorm triangle inequality, Loewner comparison,
Hermitian real/imaginary splitting, matrix logarithm derivative along Hermitian lines, and exact
second-order expansion and integral representations of `Matrix.relativeEntropy`.

## Main declarations

- `Matrix.bkmIntegrand`, `Matrix.bkmMetric`, `Matrix.bkmWeight`, `Matrix.bkmIntegrand_eq_sum`,
  `Matrix.bkmIntegrand_nonneg`, `Matrix.lintegral_inv_mul_add_eq_bkmWeight`,
  `Matrix.PosSemidef.bkmMetric_eq_sum`.
- `Matrix.bkmMetric_smul`, `Matrix.bkmMetric_neg`, `Matrix.bkmMetric_conjTranspose`,
  `Matrix.bkmMetric_unitary_conj`, `Matrix.bkmMetric_isometry_conj`,
  `Matrix.PosSemidef.bkmMetric_add_I_smul`, `Matrix.PosSemidef.bkmMetric_eq_add_hermitianPart`.
- `Matrix.PosSemidef.bkmMetric_ne_top_iff`,
  `Matrix.PosSemidef.bkmMetric_ne_top_iff_of_isHermitian`, `Matrix.PosDef.bkmMetric_ne_top`,
  `Matrix.PosSemidef.bkmMetric_eq_zero_iff`, `Matrix.PosSemidef.bkmMetric_smul_one`,
  `Matrix.PosSemidef.bkmMetric_of_commute`, `Matrix.PosSemidef.bkmMetric_add_ne_top`,
  `Matrix.PosSemidef.sqrt_bkmMetric_add_le`, `Matrix.PosSemidef.bkmMetric_le_of_le_smul`.
- `Matrix.PosSemidef.hasDerivAt_klein_line`, `Matrix.PosSemidef.hasDerivAt_relativeEntropy_line`,
  `Matrix.PosSemidef.relativeEntropy_eq_lintegral_bkmMetric`,
  `Matrix.PosSemidef.relativeEntropy_eq_lintegral_lintegral_bkmMetric`.

## References

* Paula Belzig, Li Gao, Graeme Smith, Peixue Wu, *Reverse-Type Data Processing Inequality*,
  arXiv:2411.19890 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### BKM Integrand and Spectral Weight -/

/-- The Bogoliubov–Kubo–Mori resolvent integrand
$\mathrm{Re}\,\mathrm{Tr}(X^{\mathrm{H}} (\sigma + r I)^{-1} X (\sigma + r I)^{-1})$. -/
def bkmIntegrand (σ X : Matrix n n ℂ) (r : ℝ) : ℝ :=
  RCLike.re (Xᴴ * (σ + (r : ℂ) • 1)⁻¹ * X * (σ + (r : ℂ) • 1)⁻¹).trace

/-- Definitional equation for `Matrix.bkmIntegrand`. -/
lemma bkmIntegrand_def (σ X : Matrix n n ℂ) (r : ℝ) :
    bkmIntegrand σ X r =
      RCLike.re (Xᴴ * (σ + (r : ℂ) • 1)⁻¹ * X * (σ + (r : ℂ) • 1)⁻¹).trace := by rw [bkmIntegrand]

@[simp, grind =]
lemma bkmIntegrand_zero_right (σ : Matrix n n ℂ) (r : ℝ) : bkmIntegrand σ 0 r = 0 := by
  simp [bkmIntegrand_def]

private lemma IsHermitian.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary_apply
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (X : Matrix n n ℂ) (i j : n) :
    (star (hA.eigenvectorUnitary : Matrix n n ℂ) * X * hA.eigenvectorUnitary) i j =
      ⟪hA.eigenvectorBasis i, X.toEuclideanLin (hA.eigenvectorBasis j)⟫_ℂ := by
  simp only [Matrix.mul_apply, star_apply, RCLike.star_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, toEuclideanLin, toLpLin_apply, mulVec, Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp only [IsHermitian.eigenvectorUnitary_apply]; ring

private lemma PosSemidef.inv_add_smul_one_eq_conj_diagonal {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) {r : ℝ} (hr : 0 < r) :
    (σ + (r : ℂ) • 1)⁻¹ =
      (hσ.1.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ (((hσ.1.eigenvalues i + r)⁻¹ : ℝ) : ℂ)) *
        star (hσ.1.eigenvectorUnitary : Matrix n n ℂ) := by
  set U : Matrix n n ℂ := ↑hσ.1.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU'U : star U * U = 1 := Unitary.coe_star_mul_self _
  have hshift : σ + (r : ℂ) • 1 =
      U * diagonal (fun i ↦ ((hσ.1.eigenvalues i + r : ℝ) : ℂ)) * star U := by
    have hdiag : diagonal (fun i ↦ ((hσ.1.eigenvalues i + r : ℝ) : ℂ)) =
        diagonal (RCLike.ofReal ∘ hσ.1.eigenvalues) + (r : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU]
    conv_lhs => rw [hσ.1.spectral_theorem]
    rfl
  apply Matrix.inv_eq_right_inv
  rw [hshift]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hU'U, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have h1 : diagonal (fun i ↦ ((hσ.1.eigenvalues i + r : ℝ) : ℂ) *
      (((hσ.1.eigenvalues i + r)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← diagonal_one]; congr 1; funext i
    exact_mod_cast mul_inv_cancel₀
      (by linarith [hσ.eigenvalues_nonneg i] : hσ.1.eigenvalues i + r ≠ 0)
  rw [h1, Matrix.one_mul, hUU]

/-- Eigenbasis expansion of `Matrix.bkmIntegrand` for positive semidefinite `σ` and `r > 0`. -/
theorem bkmIntegrand_eq_sum {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ)
    {r : ℝ} (hr : 0 < r) :
    bkmIntegrand σ X r =
      ∑ i, ∑ j, ‖⟪hσ.1.eigenvectorBasis i, X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ‖ ^ 2 /
          ((hσ.1.eigenvalues i + r) * (hσ.1.eigenvalues j + r)) := by
  set U : Matrix n n ℂ := ↑hσ.1.eigenvectorUnitary
  set d : n → ℝ := fun i ↦ (hσ.1.eigenvalues i + r)⁻¹
  set D : Matrix n n ℂ := diagonal (fun i ↦ (d i : ℂ)); set Y : Matrix n n ℂ := star U * X * U
  have htr : (Xᴴ * (σ + (r : ℂ) • 1)⁻¹ * X * (σ + (r : ℂ) • 1)⁻¹).trace =
      (Yᴴ * D * Y * D).trace := by
    rw [hσ.inv_add_smul_one_eq_conj_diagonal hr]
    have hYstar : Yᴴ = star U * Xᴴ * U := by
      simp [Y, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    calc (Xᴴ * (U * D * star U) * X * (U * D * star U)).trace
        = ((Xᴴ * (U * D * star U) * X * (U * D)) * star U).trace := by simp only [Matrix.mul_assoc]
      _ = (star U * (Xᴴ * (U * D * star U) * X * (U * D))).trace := Matrix.trace_mul_comm _ _
      _ = (Yᴴ * D * Y * D).trace := by rw [hYstar]; simp only [Y, Matrix.mul_assoc]
  rw [bkmIntegrand_def, htr, Matrix.trace]
  have hdiag (i : n) : (Yᴴ * D * Y * D) i i = ∑ j, ((‖Y j i‖ ^ 2 * (d j * d i) : ℝ) : ℂ) := by
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply, RCLike.star_def]
    push_cast; rw [← Complex.conj_mul' (Y j i)]; ring
  simp_rw [diag_apply, hdiag, map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Y i j = ⟪hσ.1.eigenvectorBasis i, X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ from
    hσ.1.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary_apply X i j]
  simp only [d, div_eq_mul_inv, mul_inv]

/-- For positive semidefinite `σ` and `r > 0`, the BKM integrand is nonnegative. -/
theorem bkmIntegrand_nonneg {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ)
    {r : ℝ} (hr : 0 < r) : 0 ≤ bkmIntegrand σ X r := by
  rw [bkmIntegrand_eq_sum hσ X hr]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hi : 0 < hσ.1.eigenvalues i + r := by linarith [hσ.eigenvalues_nonneg i]
  have hj : 0 < hσ.1.eigenvalues j + r := by linarith [hσ.eigenvalues_nonneg j]
  positivity

/-- The spectral weight of the Bogoliubov–Kubo–Mori metric in `ℝ≥0∞`:
`⊤` if `a ≤ 0` or `b ≤ 0`, `ENNReal.ofReal a⁻¹` if `a = b > 0`, and
`ENNReal.ofReal ((Real.log a - Real.log b) / (a - b))` if `a ≠ b` and `a, b > 0`. -/
def bkmWeight (a b : ℝ) : ℝ≥0∞ :=
  if a ≤ 0 ∨ b ≤ 0 then ⊤
  else if a = b then ENNReal.ofReal a⁻¹
  else ENNReal.ofReal ((Real.log a - Real.log b) / (a - b))

/-- Definitional equation for `Matrix.bkmWeight`. -/
lemma bkmWeight_def (a b : ℝ) :
    bkmWeight a b = if a ≤ 0 ∨ b ≤ 0 then ⊤ else if a = b then ENNReal.ofReal a⁻¹
      else ENNReal.ofReal ((Real.log a - Real.log b) / (a - b)) := by rw [bkmWeight]

lemma bkmWeight_comm (a b : ℝ) : bkmWeight a b = bkmWeight b a := by
  simp only [bkmWeight_def]
  by_cases h : a ≤ 0 ∨ b ≤ 0
  · simp [h, h.symm]
  · have h' : ¬(b ≤ 0 ∨ a ≤ 0) := fun hba ↦ h hba.symm
    simp only [h, h', ↓reduceIte]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, Ne.symm hab, ↓reduceIte]; congr 1
      rw [← neg_sub (Real.log b), ← neg_sub b a, neg_div_neg_eq]

@[simp, grind =]
lemma bkmWeight_of_le_zero_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) : bkmWeight a b = ⊤ := by
  simp [bkmWeight_def, ha]

@[simp, grind =]
lemma bkmWeight_of_le_zero_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) : bkmWeight a b = ⊤ := by
  simp [bkmWeight_def, hb]

lemma bkmWeight_self {a : ℝ} (ha : 0 < a) : bkmWeight a a = ENNReal.ofReal a⁻¹ := by
  simp [bkmWeight_def, not_le.mpr ha]

lemma bkmWeight_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    bkmWeight a b = ENNReal.ofReal ((Real.log a - Real.log b) / (a - b)) := by
  simp [bkmWeight_def, not_le.mpr ha, not_le.mpr hb, hab]

private lemma log_sub_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < (Real.log a - Real.log b) / (a - b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log ha hlt)) (sub_neg.mpr hlt)
  · exact div_pos (sub_pos.mpr (Real.log_lt_log hb hgt)) (sub_pos.mpr hgt)

/-- The BKM spectral weight is strictly positive (never zero) for all real arguments. -/
lemma bkmWeight_ne_zero (a b : ℝ) : bkmWeight a b ≠ 0 := by
  by_cases h : a ≤ 0 ∨ b ≤ 0
  · rcases h with ha | hb <;> [simp [ha]; simp [hb]]
  · push Not at h
    rcases eq_or_ne a b with rfl | hab
    · rw [bkmWeight_self h.1]; exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr h.1)).ne'
    · rw [bkmWeight_of_ne h.1 h.2 hab]
      exact (ENNReal.ofReal_pos.mpr (log_sub_div_pos h.1 h.2 hab)).ne'

@[simp, grind =]
lemma bkmWeight_ne_top_iff {a b : ℝ} : bkmWeight a b ≠ ⊤ ↔ 0 < a ∧ 0 < b := by
  by_cases h : a ≤ 0 ∨ b ≤ 0
  · rcases h with ha | hb <;> [simp [ha, not_lt.mpr ha]; simp [hb, not_lt.mpr hb]]
  · push Not at h
    rcases eq_or_ne a b with rfl | hab <;>
      [simp [bkmWeight_self h.1, h.1]; simp [bkmWeight_of_ne h.1 h.2 hab, h.1, h.2]]

private lemma tendsto_log_add_sub_log_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r : ℝ ↦ Real.log (b + r) - Real.log (a + r)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun r : ℝ ↦ (b + r) / (a + r)) atTop (𝓝 1) := by
    have hq := ((tendsto_inv_atTop_zero.const_mul b).add (tendsto_const_nhds (x := (1 : ℝ)))).div
      ((tendsto_inv_atTop_zero.const_mul a).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by simp : a * (0 : ℝ) + 1 ≠ 0)
    simp only [mul_zero, zero_add, div_one] at hq
    refine hq.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_
    have hr0 : r ≠ 0 := hr.ne'; have har : a + r ≠ 0 := by linarith
    simp only [Pi.div_apply]; field_simp
  have hlog : Tendsto (fun r : ℝ ↦ Real.log ((b + r) / (a + r))) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio; rwa [Real.log_one] at hc
  exact hlog.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
    Real.log_div (by linarith) (by linarith)

private lemma lintegral_inv_mul_add_eq_top_of_zero_left {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (((0 + r) * (b + r))⁻¹) = ⊤ := by
  set I := ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (((0 + r) * (b + r))⁻¹)
  by_contra hIfin
  obtain ⟨N, hN⟩ := exists_nat_gt ((b + 1) * I.toReal)
  have hb1 : 0 < b + 1 := by linarith
  have hexp_le : Real.exp (-(N : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg N))
  have hle : ENNReal.ofReal ((b + 1)⁻¹ * (N : ℝ)) ≤ I := by
    have hmono : ∫⁻ r in Set.Ioc (Real.exp (-(N : ℝ))) 1,
        ENNReal.ofReal ((b + 1)⁻¹ * r⁻¹) ≤ I := by
      refine (lintegral_mono_set fun r (hr : r ∈ Set.Ioc _ _) ↦
        lt_trans (Real.exp_pos _) hr.1).trans' (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_)
      refine ENNReal.ofReal_le_ofReal ?_; rw [zero_add, mul_inv, mul_comm (b + 1)⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [Real.exp_pos (-(N : ℝ)), hr.1])
        (by linarith [hr.2])) (inv_nonneg.mpr (lt_trans (Real.exp_pos _) hr.1).le)
    have hint : IntegrableOn (fun r : ℝ ↦ (b + 1)⁻¹ * r⁻¹) (Set.Ioc (Real.exp (-(N : ℝ))) 1) :=
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun r (hr : r ∈ Set.Icc _ _) ↦
        (lt_of_lt_of_le (Real.exp_pos _) hr.1).ne')).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have heval : ∫ r in Set.Ioc (Real.exp (-(N : ℝ))) 1, (b + 1)⁻¹ * r⁻¹ = (b + 1)⁻¹ * (N : ℝ) := by
      rw [← intervalIntegral.integral_of_le hexp_le, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (Real.exp_pos _) zero_lt_one, one_div, Real.log_inv, Real.log_exp,
        neg_neg]
    rwa [← heval, ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun r hr ↦
        mul_nonneg (inv_nonneg.mpr hb1.le) (inv_nonneg.mpr (lt_trans (Real.exp_pos _) hr.1).le))]
  have hle_real := ENNReal.toReal_mono hIfin hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
  have hmul := mul_le_mul_of_nonneg_left hle_real hb1.le
  rw [← mul_assoc, mul_inv_cancel₀ hb1.ne', one_mul] at hmul; linarith

/-- Exact evaluation of the BKM resolvent integral for nonnegative real parameters `a, b ≥ 0`. -/
theorem lintegral_inv_mul_add_eq_bkmWeight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (((a + r) * (b + r))⁻¹) = bkmWeight a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [bkmWeight_of_le_zero_left le_rfl]; exact lintegral_inv_mul_add_eq_top_of_zero_left hb
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [bkmWeight_of_le_zero_right a le_rfl]
    simpa only [mul_comm (a + _)] using lintegral_inv_mul_add_eq_top_of_zero_left ha_pos.le
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ ((a + r) * (b + r))⁻¹ := fun r hr ↦ by
    have h1 : 0 < a + r := by linarith [hr.out]
    have h2 : 0 < b + r := by linarith [hr.out]
    positivity
  rcases eq_or_ne a b with rfl | hab
  · rw [bkmWeight_self ha_pos]
    set g : ℝ → ℝ := fun r ↦ -(a + r)⁻¹
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (((a + r) * (a + r))⁻¹) r := fun r hr ↦ by
      have har : a + r ≠ 0 := by linarith [hr.out]
      simpa [g, neg_div, sq, Pi.neg_def, Pi.inv_def] using
        (((hasDerivAt_id r).const_add a).inv har).neg
    have htend : Tendsto g atTop (𝓝 0) := by
      simpa [g] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ a tendsto_id)).neg
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)),
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
    simp [g]
  · rw [bkmWeight_of_ne ha_pos hb_pos hab]
    set g : ℝ → ℝ := fun r ↦ (Real.log (b + r) - Real.log (a + r)) / (a - b)
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (((a + r) * (b + r))⁻¹) r := fun r hr ↦ by
      have har : a + r ≠ 0 := by linarith [hr.out]
      have hbr : b + r ≠ 0 := by linarith [hr.out]
      have h1 : HasDerivAt (fun x ↦ Real.log (b + x)) (b + r)⁻¹ r := by
        simpa using ((hasDerivAt_id r).const_add b).log hbr
      have h2 : HasDerivAt (fun x ↦ Real.log (a + x)) (a + r)⁻¹ r := by
        simpa using ((hasDerivAt_id r).const_add a).log har
      convert (h1.sub h2).div_const (a - b) using 1
      have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
      field_simp; ring
    have htend : Tendsto g atTop (𝓝 0) := by
      simpa [g] using (tendsto_log_add_sub_log_add ha_pos hb_pos).div_const (a - b)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)),
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
    congr 1; simp only [g, add_zero, zero_sub]; ring

/-! ### The BKM Metric, Symmetries, and Hermitian Splitting -/

/-- The Bogoliubov–Kubo–Mori (BKM) metric $g_\sigma(X) \in [0, \infty]$ defined by the resolvent
integral $\int_0^\infty \mathrm{Re}\,\mathrm{Tr}(X^{\mathrm{H}} (\sigma + r I)^{-1} X
(\sigma + r I)^{-1})\,dr$. -/
def bkmMetric (σ X : Matrix n n ℂ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (bkmIntegrand σ X r)

/-- Definitional equation for `Matrix.bkmMetric`. -/
lemma bkmMetric_def (σ X : Matrix n n ℂ) :
    bkmMetric σ X = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (bkmIntegrand σ X r) := by
  rw [bkmMetric]

@[simp, grind =]
lemma bkmMetric_zero_right (σ : Matrix n n ℂ) : bkmMetric σ 0 = 0 := by simp [bkmMetric_def]

/-- Quadratic homogeneity of the BKM metric in its tangent argument `X`. -/
theorem bkmMetric_smul (σ X : Matrix n n ℂ) (c : ℂ) :
    bkmMetric σ (c • X) = ENNReal.ofReal (‖c‖ ^ 2) * bkmMetric σ X := by
  simp only [bkmMetric_def]; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r ↦ ?_; rw [← ENNReal.ofReal_mul (sq_nonneg ‖c‖)]; congr 1
  simp only [bkmIntegrand_def, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, smul_eq_mul, RCLike.re_eq_complex_re]
  rw [show c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) by rw [RCLike.star_def, RCLike.mul_conj]; norm_cast,
    Complex.re_ofReal_mul]

/-- The BKM metric is invariant under negation of its tangent argument. -/
theorem bkmMetric_neg (σ X : Matrix n n ℂ) : bkmMetric σ (-X) = bkmMetric σ X := by
  simpa using bkmMetric_smul σ X (-1)

/-- The BKM metric is invariant under taking the conjugate transpose of its tangent argument. -/
theorem bkmMetric_conjTranspose (σ X : Matrix n n ℂ) : bkmMetric σ Xᴴ = bkmMetric σ X := by
  simp only [bkmMetric_def]; refine lintegral_congr fun r ↦ congrArg ENNReal.ofReal ?_
  simp only [bkmIntegrand_def, conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using
    congrArg RCLike.re (Matrix.trace_mul_comm (X * (σ + (r : ℂ) • 1)⁻¹) (Xᴴ * (σ + (r : ℂ) • 1)⁻¹))

/-- Unitary invariance of the BKM metric. -/
theorem bkmMetric_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (σ X : Matrix n n ℂ) : bkmMetric (U * σ * Uᴴ) (U * X * Uᴴ) = bkmMetric σ X := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  simp only [bkmMetric_def]; refine lintegral_congr fun r ↦ congrArg ENNReal.ofReal ?_
  simp only [bkmIntegrand_def]; set A := σ + (r : ℂ) • 1
  have hshift : U * σ * Uᴴ + (r : ℂ) • 1 = U * A * Uᴴ := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU]
  have hinv : (U * A * Uᴴ)⁻¹ = U * A⁻¹ * Uᴴ := by
    by_cases hdet : IsUnit A.det
    · let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hdet
      apply Matrix.inv_eq_right_inv; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul, ← Matrix.mul_assoc A A⁻¹,
        Matrix.mul_inv_of_invertible, Matrix.one_mul, hUU]
    · have hdet' : ¬ IsUnit (U * A * Uᴴ).det := fun h ↦ hdet <| by
        rwa [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU, Matrix.det_one,
          one_mul] at h
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hdet', Matrix.mul_zero, Matrix.zero_mul]
  rw [hshift, hinv]
  have hprod : (U * X * Uᴴ)ᴴ * (U * A⁻¹ * Uᴴ) * (U * X * Uᴴ) * (U * A⁻¹ * Uᴴ) =
      U * (Xᴴ * A⁻¹ * X * A⁻¹) * Uᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU'U,
      Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]

/-- Isometric invariance of the BKM metric: for positive semidefinite `σ` and an isometry
`V : Matrix m n ℂ` (`Vᴴ * V = 1`), `bkmMetric (V * σ * Vᴴ) (V * X * Vᴴ) = bkmMetric σ X`. -/
theorem bkmMetric_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (X : Matrix n n ℂ) : bkmMetric (V * σ * Vᴴ) (V * X * Vᴴ) = bkmMetric σ X := by
  simp only [bkmMetric_def]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ congrArg ENNReal.ofReal ?_
  have hr_pos : 0 < r := hr; set A := σ + (r : ℂ) • 1; set B := V * σ * Vᴴ + (r : ℂ) • 1
  have hA : A.PosDef := (show A = r • 1 + σ by simp only [A, Complex.coe_smul, add_comm]) ▸
    (PosDef.one.smul hr_pos).add_posSemidef hσ
  have hVσ : (V * σ * Vᴴ).PosSemidef := by
    simpa [conjTranspose_conjTranspose] using hσ.conjTranspose_mul_mul_same Vᴴ
  have hB : B.PosDef :=
    (show B = r • 1 + V * σ * Vᴴ by simp only [B, Complex.coe_smul, add_comm]) ▸
      (PosDef.one.smul hr_pos).add_posSemidef hVσ
  let _ : Invertible A := hA.isUnit.invertible; let _ : Invertible B := hB.isUnit.invertible
  have hint : Vᴴ * B = A * Vᴴ := by
    simp only [A, B, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Vᴴ (V * σ),
      ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hR : Vᴴ * B⁻¹ = A⁻¹ * Vᴴ := by
    calc Vᴴ * B⁻¹ = A⁻¹ * (A * Vᴴ) * B⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = A⁻¹ * Vᴴ * (B * B⁻¹) := by rw [← hint]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * Vᴴ := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  simp only [bkmIntegrand_def]
  have hprod : (V * X * Vᴴ)ᴴ * B⁻¹ * (V * X * Vᴴ) * B⁻¹ = V * (Xᴴ * A⁻¹ * X * A⁻¹) * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ B⁻¹, hR]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma inv_real_smul_complex {c : ℝ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    ((c : ℂ) • A)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  let _ : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hc)
  by_cases hdet : IsUnit A.det
  · rw [Matrix.inv_smul A (c : ℂ) hdet, invOf_eq_inv, Complex.ofReal_inv]
  · have hcdet : ¬ IsUnit ((c : ℂ) • A).det := fun h ↦ hdet (IsUnit.mul_iff.mp (by
      rwa [Matrix.det_smul] at h)).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- Positive homogeneity of degree `-1` in the base state `σ`:
`bkmMetric (c • σ) X = ENNReal.ofReal c⁻¹ * bkmMetric σ X` for `c > 0`. -/
theorem bkmMetric_real_smul_left (σ X : Matrix n n ℂ) {c : ℝ} (hc : 0 < c) :
    bkmMetric (c • σ) X = ENNReal.ofReal c⁻¹ * bkmMetric σ X := by
  simp only [bkmMetric_def]
  have hchange (f : ℝ → ℝ≥0∞) :
      ∫⁻ r in Set.Ioi (0 : ℝ), f r = ENNReal.ofReal c * ∫⁻ u in Set.Ioi (0 : ℝ), f (c * u) := by
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ c hc.ne'
    have hmap : Measure.map e volume = ENNReal.ofReal c⁻¹ • volume := by
      simpa [e, MeasurableEquiv.coe_mulLeft₀, abs_of_pos (inv_pos.mpr hc)] using
        Real.map_volume_mul_left hc.ne'
    have h1 : ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator f (e u) ∂volume =
        ENNReal.ofReal c⁻¹ * ∫⁻ r, (Set.Ioi (0 : ℝ)).indicator f r ∂volume := by
      rw [← lintegral_map_equiv ((Set.Ioi (0 : ℝ)).indicator f) e, hmap, lintegral_smul_measure,
        smul_eq_mul]
    simp_rw [show ∀ u : ℝ, (Set.Ioi (0 : ℝ)).indicator f (e u) =
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ f (c * u)) u from fun u ↦ by
      simp only [e, MeasurableEquiv.coe_mulLeft₀, Set.indicator, Set.mem_Ioi,
        mul_pos_iff_of_pos_left hc], lintegral_indicator measurableSet_Ioi] at h1
    rw [← ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
      ENNReal.ofReal_ne_top, ← h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  rw [hchange]
  have hscale (u : ℝ) : bkmIntegrand (c • σ) X (c * u) = (c⁻¹ * c⁻¹) * bkmIntegrand σ X u := by
    have hadd : c • σ + ((c * u : ℝ) : ℂ) • (1 : Matrix n n ℂ) = (c : ℂ) • (σ + (u : ℂ) • 1) := by
      rw [← Complex.coe_smul c σ, smul_add, smul_smul, Complex.ofReal_mul]
    simp only [bkmIntegrand_def, hadd, inv_real_smul_complex hc.ne', Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul, RCLike.re_eq_complex_re]
    rw [show (((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ)) = ((c⁻¹ * c⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  simp_rw [hscale, ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hc.le))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Hermitian real/imaginary splitting of the BKM metric: for positive semidefinite `σ` and
Hermitian `H₁, H₂`, `bkmMetric σ (H₁ + Complex.I • H₂) = bkmMetric σ H₁ + bkmMetric σ H₂`. -/
theorem PosSemidef.bkmMetric_add_I_smul {σ H₁ H₂ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    bkmMetric σ (H₁ + Complex.I • H₂) = bkmMetric σ H₁ + bkmMetric σ H₂ := by
  have hint (r : ℝ) :
      bkmIntegrand σ (H₁ + Complex.I • H₂) r = bkmIntegrand σ H₁ r + bkmIntegrand σ H₂ r := by
    set R := (σ + (r : ℂ) • 1)⁻¹
    have hX : (H₁ + Complex.I • H₂)ᴴ = H₁ - Complex.I • H₂ := by
      rw [conjTranspose_add, conjTranspose_smul, hH₁.eq, hH₂.eq, RCLike.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    have hexp : (H₁ - Complex.I • H₂) * R * (H₁ + Complex.I • H₂) * R =
        H₁ * R * H₁ * R + H₂ * R * H₂ * R + Complex.I • (H₁ * R * H₂ * R - H₂ * R * H₁ * R) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(H₂ * R * H₂ * R) i j * Complex.I_sq
    have hcross : (H₁ * R * H₂ * R - H₂ * R * H₁ * R).trace = 0 := by
      rw [trace_sub, sub_eq_zero]
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (H₁ * R) (H₂ * R)
    simp only [bkmIntegrand_def, hH₁.eq, hH₂.eq]
    rw [hX, hexp, trace_add, trace_add, trace_smul, hcross, smul_zero, add_zero, map_add]
  have hmeas : AEMeasurable (fun r ↦ ENNReal.ofReal (bkmIntegrand σ H₁ r))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_const.div ((measurable_const.add measurable_id).mul
        (measurable_const.add measurable_id))).ennreal_ofReal.aemeasurable).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun r hr ↦
        congrArg ENNReal.ofReal (bkmIntegrand_eq_sum hσ H₁ hr).symm)
  simp only [bkmMetric_def]; rw [← lintegral_add_left' hmeas]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [hint r, ENNReal.ofReal_add (bkmIntegrand_nonneg hσ H₁ hr) (bkmIntegrand_nonneg hσ H₂ hr)]

/-- Decomposition of `bkmMetric σ X` into the BKM metrics of the Hermitian and skew-Hermitian
parts of `X`. -/
theorem PosSemidef.bkmMetric_eq_add_hermitianPart {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    bkmMetric σ X =
      bkmMetric σ ((2⁻¹ : ℂ) • (X + Xᴴ)) +
        bkmMetric σ (((2⁻¹ : ℂ) * (-Complex.I)) • (X - Xᴴ)) := by
  set H₁ : Matrix n n ℂ := (2⁻¹ : ℂ) • (X + Xᴴ)
  set H₂ : Matrix n n ℂ := ((2⁻¹ : ℂ) * (-Complex.I)) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by simp [IsHermitian, H₁, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      RCLike.star_def, map_mul, map_inv₀, map_ofNat, map_neg, map_sub, Complex.conj_I, neg_neg,
      starRingEnd_self_apply]; ring
  have hX : H₁ + Complex.I • H₂ = X := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(2⁻¹ : ℂ) * (X i j - Xᴴ i j) * Complex.I_sq
  exact hX ▸ hσ.bkmMetric_add_I_smul hH₁ hH₂

/-! ### Spectral Formula, Support Characterization, Triangle Inequality, and Loewner Comparison -/

/-- Spectral representation of `Matrix.bkmMetric` for positive semidefinite `σ`:
$g_\sigma(X) = \sum_{i,j} |\langle u_i, X u_j\rangle|^2 w(\lambda_i, \lambda_j)$. -/
theorem PosSemidef.bkmMetric_eq_sum {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    bkmMetric σ X =
      ∑ i, ∑ j, ENNReal.ofReal (‖⟪hσ.1.eigenvectorBasis i,
          X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ‖ ^ 2) *
        bkmWeight (hσ.1.eigenvalues i) (hσ.1.eigenvalues j) := by
  simp only [bkmMetric_def]
  have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (bkmIntegrand σ X r) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∑ i, ∑ j,
        ENNReal.ofReal (‖⟪hσ.1.eigenvectorBasis i,
          X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ‖ ^ 2) *
        ENNReal.ofReal (((hσ.1.eigenvalues i + r) * (hσ.1.eigenvalues j + r))⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnn (i j : n) : 0 ≤ ‖⟪hσ.1.eigenvectorBasis i,
        X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ‖ ^ 2 /
        ((hσ.1.eigenvalues i + r) * (hσ.1.eigenvalues j + r)) := by
      have hi : 0 < hσ.1.eigenvalues i + r := by linarith [hσ.eigenvalues_nonneg i, hr.out]
      have hj : 0 < hσ.1.eigenvalues j + r := by linarith [hσ.eigenvalues_nonneg j, hr.out]
      positivity
    rw [bkmIntegrand_eq_sum hσ X hr,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  have hmeas_ij (i j : n) : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (‖⟪hσ.1.eigenvectorBasis i,
        X.toEuclideanLin (hσ.1.eigenvectorBasis j)⟫_ℂ‖ ^ 2) *
      ENNReal.ofReal (((hσ.1.eigenvalues i + r) * (hσ.1.eigenvalues j + r))⁻¹)) :=
    measurable_const.mul (((measurable_const.add measurable_id).mul
      (measurable_const.add measurable_id)).inv.ennreal_ofReal)
  rw [hcongr, lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finsetSum _ fun j _ ↦ hmeas_ij i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_inv_mul_add_eq_bkmWeight (hσ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j)]

private lemma PosSemidef.ker_mulVecLin_le_iff_eigenvectorBasis {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (A : Matrix n n ℂ) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ j : n, hσ.1.eigenvalues j = 0 → A.toEuclideanLin (hσ.1.eigenvectorBasis j) = 0 := by
  constructor
  · intro hker j hj
    have hv : σ *ᵥ (hσ.1.eigenvectorBasis j).ofLp = 0 := by
      rw [hσ.1.mulVec_eigenvectorBasis, hj, zero_smul]
    ext i; exact congrFun (hker hv) i
  · intro hzero v hv
    let vE : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm v
    have hσv : σ.toEuclideanLin vE = 0 := by ext i; exact congrFun hv i
    have hcoord (j : n) : ⟪hσ.1.eigenvectorBasis j, vE⟫_ℂ = 0 ∨ hσ.1.eigenvalues j = 0 := by
      have h0 : ⟪hσ.1.eigenvectorBasis j, σ.toEuclideanLin vE⟫_ℂ = 0 := by
        rw [hσv, inner_zero_right]
      rw [← isSymmetric_toEuclideanLin_iff.mpr hσ.1, hσ.1.toEuclideanLin_eigenvectorBasis,
        inner_smul_left, RCLike.conj_ofReal, mul_eq_zero] at h0
      exact h0.symm.imp id Complex.ofReal_eq_zero.mp
    have hAvE : A.toEuclideanLin vE = 0 := by
      rw [← hσ.1.eigenvectorBasis.sum_repr' vE, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul]
      rcases hcoord j with hc | heig <;> [rw [hc, zero_smul]; rw [hzero j heig, smul_zero]]
    ext i; exact congrFun (congrArg WithLp.ofLp hAvE) i

/-- Support characterization of finiteness of `Matrix.bkmMetric`: for positive semidefinite `σ`,
`bkmMetric σ X ≠ ⊤` if and only if `ker σ ≤ ker X` and `ker σ ≤ ker Xᴴ`. -/
theorem PosSemidef.bkmMetric_ne_top_iff {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (X : Matrix n n ℂ) :
    bkmMetric σ X ≠ ⊤ ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin ∧
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Xᴴ.mulVecLin := by
  have hH := hσ.isHermitian
  rw [hσ.bkmMetric_eq_sum X, hσ.ker_mulVecLin_le_iff_eigenvectorBasis X,
    hσ.ker_mulVecLin_le_iff_eigenvectorBasis Xᴴ]
  simp only [← lt_top_iff_ne_top, ENNReal.sum_lt_top, Finset.mem_univ, true_implies]
  have hterm (i j : n) :
      ENNReal.ofReal (‖⟪hH.eigenvectorBasis i,
        X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ‖ ^ 2) *
          bkmWeight (hH.eigenvalues i) (hH.eigenvalues j) < ⊤ ↔
        (hH.eigenvalues j = 0 →
          ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ = 0) ∧
        (hH.eigenvalues i = 0 →
          ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ = 0) := by
    rw [ENNReal.mul_lt_top_iff]; simp only [lt_top_iff_ne_top, bkmWeight_ne_top_iff]
    have hzero : ENNReal.ofReal (‖⟪hH.eigenvectorBasis i,
        X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ‖ ^ 2) = 0 ↔
        ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ = 0 := by
      rw [ENNReal.ofReal_eq_zero, sq_nonpos_iff, norm_eq_zero]
    constructor
    · rintro (⟨-, hpos⟩ | h0 | hbot)
      · exact ⟨fun hj ↦ absurd hj hpos.2.ne', fun hi ↦ absurd hi hpos.1.ne'⟩
      · exact ⟨fun _ ↦ hzero.mp h0, fun _ ↦ hzero.mp h0⟩
      · exact absurd hbot (bkmWeight_ne_zero _ _)
    · intro ⟨hj, hi⟩
      rcases (hσ.eigenvalues_nonneg i).eq_or_lt with hi' | hi_pos
      · exact Or.inr (Or.inl (hzero.mpr (hi hi'.symm)))
      · rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj' | hj_pos
        · exact Or.inr (Or.inl (hzero.mpr (hj hj'.symm)))
        · exact Or.inl ⟨ENNReal.ofReal_ne_top, hi_pos, hj_pos⟩
  simp_rw [hterm]
  constructor
  · intro h; refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← hH.eigenvectorBasis.sum_repr' (X.toEuclideanLin (hH.eigenvectorBasis j))]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [(h i j).1 hj, zero_smul]
    · rw [← hH.eigenvectorBasis.sum_repr' (Xᴴ.toEuclideanLin (hH.eigenvectorBasis i))]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          ← inner_conj_symm, (h i j).2 hi, map_zero, zero_smul]
  · rintro ⟨h1, h2⟩ i j
    refine ⟨fun hj ↦ by rw [h1 j hj, inner_zero_right], fun hi ↦ ?_⟩
    rw [show ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ =
        ⟪Xᴴ.toEuclideanLin (hH.eigenvectorBasis i), hH.eigenvectorBasis j⟫_ℂ by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left],
      h2 i hi, inner_zero_left]

/-- For positive semidefinite `σ` and Hermitian `X`, `bkmMetric σ X ≠ ⊤` if and only if
`ker σ ≤ ker X`. -/
theorem PosSemidef.bkmMetric_ne_top_iff_of_isHermitian {σ X : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (hX : X.IsHermitian) :
    bkmMetric σ X ≠ ⊤ ↔ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [hσ.bkmMetric_ne_top_iff X, hX.eq, and_self]

/-- The BKM metric at a positive definite matrix `σ` is finite for every matrix `X`. -/
theorem PosDef.bkmMetric_ne_top {σ : Matrix n n ℂ} (hσ : σ.PosDef) (X : Matrix n n ℂ) :
    bkmMetric σ X ≠ ⊤ := by
  rw [hσ.posSemidef.bkmMetric_ne_top_iff X, LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]
  exact ⟨bot_le, bot_le⟩

/-- Faithfulness of the BKM metric: for positive semidefinite `σ`, `bkmMetric σ X = 0 ↔ X = 0`. -/
theorem PosSemidef.bkmMetric_eq_zero_iff {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (X : Matrix n n ℂ) : bkmMetric σ X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bkmMetric_zero_right]⟩
  rw [hσ.bkmMetric_eq_sum X, Finset.sum_eq_zero_iff] at h
  have hzero (j : n) : X.toEuclideanLin (hσ.1.eigenvectorBasis j) = 0 := by
    rw [← hσ.1.eigenvectorBasis.sum_repr' (X.toEuclideanLin (hσ.1.eigenvectorBasis j))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij := Finset.sum_eq_zero_iff.mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h0 := (mul_eq_zero.mp hij).resolve_right (bkmWeight_ne_zero _ _)
    rw [ENNReal.ofReal_eq_zero, sq_nonpos_iff, norm_eq_zero] at h0
    rw [h0, zero_smul]
  exact Matrix.toEuclideanLin.injective <| hσ.1.eigenvectorBasis.toBasis.ext fun j ↦ by
    simpa using hzero j

/-- Closed-form evaluation of the BKM metric at a positive scalar multiple of the identity:
`bkmMetric (c • 1) X = ENNReal.ofReal (c⁻¹ * Re Tr (Xᴴ * X))`. -/
theorem PosSemidef.bkmMetric_smul_one {c : ℝ} (hc : 0 < c) (X : Matrix n n ℂ) :
    bkmMetric (c • (1 : Matrix n n ℂ)) X = ENNReal.ofReal (c⁻¹ * RCLike.re (Xᴴ * X).trace) := by
  have htr_nn : 0 ≤ RCLike.re (Xᴴ * X).trace := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self X
    rw [hpsd.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hpsd.eigenvalues_nonneg i
  have hint (r : ℝ) (hr : 0 < r) : bkmIntegrand (c • (1 : Matrix n n ℂ)) X r =
      ((c + r) * (c + r))⁻¹ * RCLike.re (Xᴴ * X).trace := by
    have hadd : c • (1 : Matrix n n ℂ) + (r : ℂ) • 1 = ((c + r : ℝ) : ℂ) • 1 := by
      rw [← Complex.coe_smul c (1 : Matrix n n ℂ), ← add_smul, Complex.ofReal_add]
    have hinv : (((c + r : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
        (((c + r)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [inv_real_smul_complex (by linarith : c + r ≠ 0), inv_one]
    simp only [bkmIntegrand_def, hadd, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_smul, trace_smul, smul_eq_mul, RCLike.re_eq_complex_re]
    rw [show (((c + r)⁻¹ : ℝ) : ℂ) * (((c + r)⁻¹ : ℝ) : ℂ) = (((c + r) * (c + r))⁻¹ : ℝ) by
      push_cast; rw [mul_inv], Complex.re_ofReal_mul]
  simp only [bkmMetric_def]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [hint r hr, mul_comm, ENNReal.ofReal_mul htr_nn],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_inv_mul_add_eq_bkmWeight hc.le hc.le, bkmWeight_self hc,
    ← ENNReal.ofReal_mul htr_nn, mul_comm]

/-- When positive semidefinite `σ` commutes with Hermitian `X` and `ker σ ≤ ker X`, the BKM metric
reduces to the pseudoinverse trace formula `Re Tr (X * σ⁺ * X)`. -/
theorem PosSemidef.bkmMetric_of_commute {σ X : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hX : X.IsHermitian) (hcomm : σ * X = X * σ)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    bkmMetric σ X = ENNReal.ofReal (RCLike.re (X * cfc (fun t : ℝ ↦ t⁻¹) σ * X).trace) := by
  have hH := hσ.isHermitian; set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set Y : Matrix n n ℂ := star U * X * U
  have hYij (i j : n) : Y i j =
      ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ :=
    hH.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary_apply X i j
  have hzero_off (i j : n) (hne : hH.eigenvalues i ≠ hH.eigenvalues j) : Y i j = 0 := by
    rw [hYij]
    have hmul : σ.toEuclideanLin (X.toEuclideanLin (hH.eigenvectorBasis j)) =
        X.toEuclideanLin (σ.toEuclideanLin (hH.eigenvectorBasis j)) := by
      ext k; simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hcomm]
    have h1 : (hH.eigenvalues i : ℂ) *
        ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ =
        (hH.eigenvalues j : ℂ) *
          ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ := by
      calc _ = ⟪σ.toEuclideanLin (hH.eigenvectorBasis i),
              X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ := by
            rw [hH.toEuclideanLin_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]; rfl
        _ = ⟪hH.eigenvectorBasis i,
              X.toEuclideanLin (σ.toEuclideanLin (hH.eigenvectorBasis j))⟫_ℂ := by
            rw [isSymmetric_toEuclideanLin_iff.mpr hH, hmul]
        _ = _ := by rw [hH.toEuclideanLin_eigenvectorBasis, map_smul, inner_smul_right]; rfl
    have hdiff : ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) *
        ⟪hH.eigenvectorBasis i, X.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hzero_ker (i j : n) (hi : hH.eigenvalues i = 0) : Y i j = 0 := by
    rw [hYij, ← isSymmetric_toEuclideanLin_iff.mpr hX,
      (hσ.ker_mulVecLin_le_iff_eigenvectorBasis X).mp hker i hi, inner_zero_left]
  have hsum : bkmMetric σ X =
      ENNReal.ofReal (∑ i, ∑ j, ‖Y i j‖ ^ 2 * (hH.eigenvalues i)⁻¹) := by
    rw [hσ.bkmMetric_eq_sum X, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hσ.eigenvalues_nonneg i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hσ.eigenvalues_nonneg i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hYij]
    by_cases heq : hH.eigenvalues i = hH.eigenvalues j
    · rcases (hσ.eigenvalues_nonneg i).eq_or_lt with hi | hi_pos
      · simp [hzero_ker i j hi.symm]
      · rw [heq, bkmWeight_self (heq ▸ hi_pos), ← ENNReal.ofReal_mul (sq_nonneg _)]
    · simp [hzero_off i j heq]
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ t⁻¹) ∘ hH.eigenvalues)
  have htr : RCLike.re (X * cfc (fun t : ℝ ↦ t⁻¹) σ * X).trace =
      ∑ i, ∑ j, ‖Y i j‖ ^ 2 * (hH.eigenvalues i)⁻¹ := by
    rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hconj : (X * (U * D * star U) * X).trace = (Yᴴ * D * Y).trace := by
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
      have hYstar : Yᴴ = Y := by simp [Y, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, hX.eq]
      rw [hYstar]
      calc (X * (U * D * star U) * X).trace
          = ((U * star U) * X * (U * D * star U) * X).trace := by rw [hUU, Matrix.one_mul]
        _ = (star U * X * (U * D * star U) * X * U).trace := by
              simpa only [Matrix.mul_assoc] using
                Matrix.trace_mul_comm U (star U * X * (U * D * star U) * X)
        _ = (Y * D * Y).trace := by simp only [Y, Matrix.mul_assoc]
    rw [hconj, Matrix.trace]
    have hdiag (j : n) :
        (Yᴴ * D * Y) j j = ∑ i, ((‖Y i j‖ ^ 2 * (hH.eigenvalues i)⁻¹ : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal, conjTranspose_apply, RCLike.star_def]
      change (starRingEnd ℂ) (Y i j) * (((hH.eigenvalues i)⁻¹ : ℝ) : ℂ) * Y i j = _
      push_cast; rw [← Complex.conj_mul' (Y i j)]; ring
    simp_rw [diag_apply, hdiag, map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact Finset.sum_comm
  rw [hsum, htr]

/-- Finiteness of `bkmMetric σ` is closed under addition of tangent matrices. -/
theorem PosSemidef.bkmMetric_add_ne_top {σ X Y : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hX : bkmMetric σ X ≠ ⊤) (hY : bkmMetric σ Y ≠ ⊤) :
    bkmMetric σ (X + Y) ≠ ⊤ := by
  rw [hσ.bkmMetric_ne_top_iff] at hX hY ⊢
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hx : X *ᵥ v = 0 := hX.1 hv; have hy : Y *ᵥ v = 0 := hY.1 hv
    simp [LinearMap.mem_ker, hx, hy]
  · have hx : Xᴴ *ᵥ v = 0 := hX.2 hv; have hy : Yᴴ *ᵥ v = 0 := hY.2 hv
    simp [LinearMap.mem_ker, conjTranspose_add, hx, hy]

/-- Triangle inequality (Hilbert seminorm property) for the square root of the BKM metric. -/
theorem PosSemidef.sqrt_bkmMetric_add_le {σ X Y : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hX : bkmMetric σ X ≠ ⊤) (hY : bkmMetric σ Y ≠ ⊤) :
    Real.sqrt (bkmMetric σ (X + Y)).toReal ≤
      Real.sqrt (bkmMetric σ X).toReal + Real.sqrt (bkmMetric σ Y).toReal := by
  have hXY : bkmMetric σ (X + Y) ≠ ⊤ := hσ.bkmMetric_add_ne_top hX hY
  set u := hσ.1.eigenvectorBasis; set e := hσ.1.eigenvalues
  set w : n → n → ℝ := fun i j ↦ (bkmWeight (e i) (e j)).toReal
  let embed (Z : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
    (EuclideanSpace.equiv (n × n) ℂ).symm fun p ↦
      (Real.sqrt (w p.1 p.2) : ℂ) * ⟪u p.1, Z.toEuclideanLin (u p.2)⟫_ℂ
  have hnorm (Z : Matrix n n ℂ) (hZ : bkmMetric σ Z ≠ ⊤) :
      ‖embed Z‖ = Real.sqrt (bkmMetric σ Z).toReal := by
    rw [EuclideanSpace.norm_eq, hσ.bkmMetric_eq_sum Z]; congr 1
    have hZ' : ∀ i j,
        ENNReal.ofReal (‖⟪u i, Z.toEuclideanLin (u j)⟫_ℂ‖ ^ 2) * bkmWeight (e i) (e j) ≠ ⊤ := by
      rw [hσ.bkmMetric_eq_sum Z, ← lt_top_iff_ne_top, ENNReal.sum_lt_top] at hZ
      exact fun i j ↦ (ENNReal.sum_lt_top.mp (hZ i (Finset.mem_univ i)) j (Finset.mem_univ j)).ne
    rw [ENNReal.toReal_sum fun i _ ↦ (ENNReal.sum_lt_top.mpr fun j _ ↦ (hZ' i j).lt_top).ne]
    simp_rw [ENNReal.toReal_sum fun j _ ↦ hZ' _ j]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (embed Z).ofLp (i, j) =
        (Real.sqrt (w i j) : ℂ) * ⟪u i, Z.toEuclideanLin (u j)⟫_ℂ := rfl
    rw [hev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
  have hadd : embed (X + Y) = embed X + embed Y := by
    ext p; change (Real.sqrt (w p.1 p.2) : ℂ) * ⟪u p.1, (X + Y).toEuclideanLin (u p.2)⟫_ℂ =
      (Real.sqrt (w p.1 p.2) : ℂ) * ⟪u p.1, X.toEuclideanLin (u p.2)⟫_ℂ +
      (Real.sqrt (w p.1 p.2) : ℂ) * ⟪u p.1, Y.toEuclideanLin (u p.2)⟫_ℂ
    rw [map_add, LinearMap.add_apply, inner_add_right, mul_add]
  rw [← hnorm (X + Y) hXY, ← hnorm X hX, ← hnorm Y hY, hadd]; exact norm_add_le _ _

private lemma PosSemidef.re_trace_mul_nonneg {m : Type*} [Fintype m] {P Q : Matrix m m ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ RCLike.re (P * Q).trace := by
  classical
  have htr : (P * Q).trace = (CFC.sqrt P * Q * CFC.sqrt P).trace := by
    rw [hP.trace_sqrt_mul_mul_sqrt Q, Matrix.trace_mul_comm]
  have hpsd : (CFC.sqrt P * Q * CFC.sqrt P).PosSemidef := by
    simpa only [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq] using
      hQ.conjTranspose_mul_mul_same (CFC.sqrt P)
  rw [htr, hpsd.1.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hpsd.eigenvalues_nonneg i

/-- Loewner antitonicity of the BKM metric: if `0 ≤ ρ ≤ τ` in the Loewner order, then
`bkmMetric τ X ≤ bkmMetric ρ X` for every `X`. -/
theorem PosSemidef.bkmMetric_le_of_sub_posSemidef {ρ τ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hsub : (τ - ρ).PosSemidef) (X : Matrix n n ℂ) :
    bkmMetric τ X ≤ bkmMetric ρ X := by
  simp only [bkmMetric_def]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun r hr ↦
    ENNReal.ofReal_le_ofReal ?_)
  have hr_pos : 0 < r := hr; set A := ρ + (r : ℂ) • 1; set B := τ + (r : ℂ) • 1
  have hA : A.PosDef := (show A = r • 1 + ρ by simp only [A, Complex.coe_smul, add_comm]) ▸
    (PosDef.one.smul hr_pos).add_posSemidef hρ
  have hB : B.PosDef := (show B = r • 1 + τ by simp only [B, Complex.coe_smul, add_comm]) ▸
    (PosDef.one.smul hr_pos).add_posSemidef hτ
  have hinv_le : (A⁻¹ - B⁻¹).PosSemidef := Matrix.le_iff.mp <| hA.inv_le_inv <|
    Matrix.le_iff.mpr (by simpa [A, B, add_sub_add_right_eq_sub] using hsub)
  have h1 := (hinv_le.conjTranspose_mul_mul_same X).re_trace_mul_nonneg hB.inv.posSemidef
  have h2 := (hA.inv.posSemidef.conjTranspose_mul_mul_same X).re_trace_mul_nonneg hinv_le
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, map_sub, sub_nonneg] at h1 h2
  simp only [bkmIntegrand_def]; exact h1.trans h2

/-- Loewner comparison for the BKM metric: if `0 ≤ ρ ≤ c • σ` with `c > 0`, then
`bkmMetric σ X ≤ ENNReal.ofReal c * bkmMetric ρ X` for every `X`. -/
theorem PosSemidef.bkmMetric_le_of_le_smul {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {c : ℝ} (hc : 0 < c)
    (h : (c • σ - ρ).PosSemidef) (X : Matrix n n ℂ) :
    bkmMetric σ X ≤ ENNReal.ofReal c * bkmMetric ρ X := by
  have hle : bkmMetric (c • σ) X ≤ bkmMetric ρ X :=
    hρ.bkmMetric_le_of_sub_posSemidef (hσ.smul hc.le) h X
  rw [bkmMetric_real_smul_left σ X hc] at hle
  calc bkmMetric σ X = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * bkmMetric σ X) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal c * bkmMetric ρ X := by gcongr

/-! ### Logarithm Derivative, Isometric Compression, and Relative Entropy Formulas -/

private lemma dslope_exp_log_mul_bkmWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dslope Real.exp (Real.log a) (Real.log b) * (bkmWeight a b).toReal = 1 := by
  rcases eq_or_ne a b with rfl | hab
  · rw [dslope_same, Real.deriv_exp, Real.exp_log ha, bkmWeight_self ha,
      ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), mul_inv_cancel₀ ha.ne']
  · have hne : Real.log b ≠ Real.log a := fun h ↦ hab (Real.log_injOn_pos hb ha h).symm
    rw [dslope_of_ne _ hne, slope_def_field, Real.exp_log ha, Real.exp_log hb,
      bkmWeight_of_ne ha hb hab, ENNReal.toReal_ofReal (log_sub_div_pos ha hb hab).le]
    have h1 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h2 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h3 : Real.log a - Real.log b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h4 : Real.log b - Real.log a ≠ 0 := sub_ne_zero.mpr hne
    field_simp; ring

private lemma isOpen_posDef_line {m : Type*} [Finite m] {A H : Matrix m m ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) :
    IsOpen {t : ℝ | (A + (t : ℂ) • H).PosDef} := by
  have hmem (t : ℝ) : A + (t : ℂ) • H ∈ selfAdjoint (Matrix m m ℂ) :=
    isHermitian_iff_isSelfAdjoint.mp <|
      hA.add (show ((t : ℂ) • H).IsHermitian by simp [IsHermitian, hH.eq])
  let γ : ℝ → selfAdjoint (Matrix m m ℂ) := fun t ↦ ⟨A + (t : ℂ) • H, hmem t⟩
  have hcont : Continuous γ :=
    Continuous.subtype_mk
      (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)) hmem
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont

/-- Eigenbasis derivative of `cfc Real.log` along a Hermitian line at a positive definite point,
yielding the trace identities `Tr(P D_H log P) = Tr H` and `Re Tr(H D_H log P) = g_P(H)`. -/
private lemma PosDef.log_line_deriv {σ H : Matrix n n ℂ} (hσ : σ.PosDef) (hH : H.IsHermitian)
    {t : ℝ} (ht : (σ + (t : ℂ) • H).PosDef) :
    ∃ L' : Matrix n n ℂ,
      HasDerivAt (fun s : ℝ ↦ cfc Real.log (σ + (s : ℂ) • H)) L' t ∧
      ((σ + (t : ℂ) • H) * L').trace = H.trace ∧
      RCLike.re (H * L').trace = (bkmMetric (σ + (t : ℂ) • H) H).toReal := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set γ : ℝ → Matrix n n ℂ := fun s ↦ σ + (s : ℂ) • H; set P := γ t
  set U : Matrix n n ℂ := ↑ht.isHermitian.eigenvectorUnitary; set lam := ht.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU'U : star U * U = 1 := Unitary.coe_star_mul_self _
  have hγ_d : HasDerivAt γ H t :=
    (by simpa using ((hasDerivAt_id t).smul_const H).const_add σ :
      HasDerivAt (fun s : ℝ ↦ σ + s • H) H t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [γ, Complex.coe_smul])
  have hs : {s : ℝ | (γ s).PosDef} ∈ 𝓝 t := (isOpen_posDef_line hσ.isHermitian hH).mem_nhds ht
  have hdiff_log : DifferentiableWithinAt ℝ (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ)
      {A | A.PosDef} P :=
    (((Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 1)).restrict_scalars ℝ).differentiableOn
      one_ne_zero) P ht
  set L' := deriv (fun s : ℝ ↦ cfc Real.log (γ s)) t
  have hL : HasDerivAt (fun s : ℝ ↦ cfc Real.log (γ s)) L' t :=
    ((hdiff_log.comp t hγ_d.differentiableAt.differentiableWithinAt
      (fun _ hx ↦ hx)).differentiableAt hs).hasDerivAt
  have hEq : TauCeti.expFDeriv ℂ (cfc Real.log P) L' = H := by
    have hf := (TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (cfc Real.log P)).restrictScalars ℝ
    exact ((hf.comp_hasDerivAt t hL).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun _ hx ↦ hx.exp_cfc_log.symm)).unique hγ_d
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star ht.isHermitian.eigenvectorUnitary)
  let eAlg : Matrix n n ℂ →A[ℂ] Matrix n n ℂ :=
    { e.toAlgEquiv.toAlgHom with
      cont := e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous }
  have he_apply (M : Matrix n n ℂ) : e M = star U * M * U := by
    simp [e, U, Unitary.conjStarAlgAut_apply]
  have he_log : e (cfc Real.log P) = diagonal (fun i ↦ (Real.log (lam i) : ℂ)) := by
    rw [he_apply, ht.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU'U, Matrix.one_mul, Matrix.mul_one]; rfl
  have hconj : e H = Matrix.of (fun i j ↦
      ((dslope Real.exp (Real.log (lam i)) (Real.log (lam j)) : ℝ) : ℂ) * (e L') i j) := by
    calc e H = eAlg (TauCeti.expFDeriv ℂ (cfc Real.log P) L') := by rw [hEq]; rfl
      _ = TauCeti.expFDeriv ℂ (e (cfc Real.log P)) (e L') := eAlg.map_expFDeriv _ _
      _ = _ := by rw [he_log]; exact Matrix.expFDeriv_diagonal _ _
  set Y : Matrix n n ℂ := star U * H * U
  set W : Matrix n n ℂ := Matrix.of fun i j ↦ ((bkmWeight (lam i) (lam j)).toReal : ℂ) * Y i j
  have heL' : e L' = W := by
    ext i j
    have hij : Y i j = ((dslope Real.exp (Real.log (lam i)) (Real.log (lam j)) : ℝ) : ℂ) *
        (e L') i j := by
      simpa only [he_apply, Matrix.of_apply] using congrArg (fun M : Matrix n n ℂ ↦ M i j) hconj
    have h1 : (((bkmWeight (lam i) (lam j)).toReal : ℝ) : ℂ) *
        ((dslope Real.exp (Real.log (lam i)) (Real.log (lam j)) : ℝ) : ℂ) = 1 := by
      rw [mul_comm]; exact_mod_cast
        dslope_exp_log_mul_bkmWeight (ht.eigenvalues_pos i) (ht.eigenvalues_pos j)
    simp only [W, Matrix.of_apply]; rw [hij, ← mul_assoc, h1, one_mul]
  have hL'_eq : L' = U * W * star U := by
    rw [← heL', he_apply]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hUU, Matrix.one_mul, Matrix.mul_one]
  have htrPL' : (P * L').trace = H.trace := by
    rw [hL'_eq, show P = U * diagonal (RCLike.ofReal ∘ lam) * star U from
      ht.isHermitian.spectral_theorem]
    have h1 : U * diagonal (RCLike.ofReal ∘ lam) * star U * (U * W * star U) =
        U * (diagonal (RCLike.ofReal ∘ lam) * W) * star U := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hU'U, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul,
      show H.trace = Y.trace by simp only [Y]; rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul],
      Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.diagonal_mul, W, Matrix.of_apply, Function.comp_apply]
    rw [bkmWeight_self (ht.eigenvalues_pos i),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (ht.eigenvalues_pos i).le), ← mul_assoc]
    have hinv : (lam i : ℂ) * (((lam i)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (ht.eigenvalues_pos i).ne'
    change (lam i : ℂ) * (((lam i)⁻¹ : ℝ) : ℂ) * Y i i = Y i i; rw [hinv, one_mul]
  have htrHL' : RCLike.re (H * L').trace = (bkmMetric P H).toReal := by
    rw [hL'_eq, ht.posSemidef.bkmMetric_eq_sum H]
    have hYstar : Yᴴ = Y := by simp [Y, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, hH.eq]
    have htr : (H * (U * W * star U)).trace = (Yᴴ * W).trace := by
      rw [hYstar]
      simpa only [Y, Matrix.mul_assoc] using Matrix.trace_mul_comm (H * (U * W)) (star U)
    rw [htr, Matrix.trace]
    have hdiag (i : n) : (Yᴴ * W) i i =
        ∑ j, ((‖Y j i‖ ^ 2 * (bkmWeight (lam j) (lam i)).toReal : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [conjTranspose_apply, RCLike.star_def, W, Matrix.of_apply]
      push_cast; rw [← Complex.conj_mul' (Y j i)]; ring
    simp_rw [diag_apply, hdiag, map_sum, RCLike.re_eq_complex_re, Complex.ofReal_re]
    rw [Finset.sum_comm]
    have hfin (i j : n) :
        ENNReal.ofReal (‖⟪ht.isHermitian.eigenvectorBasis i,
          H.toEuclideanLin (ht.isHermitian.eigenvectorBasis j)⟫_ℂ‖ ^ 2) *
          bkmWeight (lam i) (lam j) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (bkmWeight_ne_top_iff.mpr ⟨ht.eigenvalues_pos i, ht.eigenvalues_pos j⟩)
    rw [ENNReal.toReal_sum fun i _ ↦ (ENNReal.sum_lt_top.mpr fun j _ ↦ (hfin i j).lt_top).ne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_sum fun j _ ↦ hfin i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        show Y i j = ⟪ht.isHermitian.eigenvectorBasis i,
          H.toEuclideanLin (ht.isHermitian.eigenvectorBasis j)⟫_ℂ from
          ht.isHermitian.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary_apply H i j]
  exact ⟨L', hL, htrPL', htrHL'⟩

private lemma PosDef.line_calculus {σ H : Matrix n n ℂ} (hσ : σ.PosDef) (hH : H.IsHermitian) :
    let γ : ℝ → Matrix n n ℂ := fun t ↦ σ + (t : ℂ) • H
    let f : ℝ → ℝ := fun t ↦ RCLike.re (γ t * (cfc Real.log (γ t) - cfc Real.log σ)).trace
    let f' : ℝ → ℝ := fun t ↦ RCLike.re (H * (cfc Real.log (γ t) - cfc Real.log σ)).trace
    (∀ t : ℝ, (γ t).PosDef → HasDerivAt f (f' t + RCLike.re H.trace) t) ∧
    (∀ t : ℝ, (γ t).PosDef → HasDerivAt f' (bkmMetric (γ t) H).toReal t) ∧
    ContinuousOn (fun t : ℝ ↦ (bkmMetric (γ t) H).toReal) {t : ℝ | (γ t).PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  intro γ f f'
  let trH : Matrix n n ℂ →L[ℝ] ℝ :=
    (RCLike.reLm.comp ((traceLinearMap n ℂ ℂ).restrictScalars ℝ ∘ₗ
      LinearMap.mulLeft ℝ H)).toContinuousLinearMap
  have htr_re (t : ℝ) (ht : (γ t).PosDef) : HasDerivAt f (f' t + RCLike.re H.trace) t := by
    obtain ⟨L', hL, htrPL', -⟩ := hσ.log_line_deriv hH ht
    have hγ_d : HasDerivAt γ H t :=
      (by simpa using ((hasDerivAt_id t).smul_const H).const_add σ :
        HasDerivAt (fun s : ℝ ↦ σ + s • H) H t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [γ, Complex.coe_smul])
    let trRe : Matrix n n ℂ →L[ℝ] ℝ :=
      (RCLike.reLm.comp ((traceLinearMap n ℂ ℂ).restrictScalars ℝ)).toContinuousLinearMap
    have h := trRe.hasFDerivAt.comp_hasDerivAt t (hγ_d.mul (hL.sub_const (cfc Real.log σ)))
    have hval : trRe (H * (cfc Real.log (γ t) - cfc Real.log σ) + γ t * L') =
        f' t + RCLike.re H.trace := by
      change RCLike.re (H * (cfc Real.log (γ t) - cfc Real.log σ) + γ t * L').trace = _
      rw [trace_add, map_add, htrPL']
    exact hval ▸ h
  have hf'_d (t : ℝ) (ht : (γ t).PosDef) : HasDerivAt f' (bkmMetric (γ t) H).toReal t := by
    obtain ⟨L', hL, -, htrHL'⟩ := hσ.log_line_deriv hH ht
    exact htrHL' ▸ trH.hasFDerivAt.comp_hasDerivAt t (hL.sub_const (cfc Real.log σ))
  have hcont : ContinuousOn (fun t : ℝ ↦ (bkmMetric (γ t) H).toReal) {t : ℝ | (γ t).PosDef} := by
    have hlog : ContDiffOn ℝ 1 (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ) {P | P.PosDef} :=
      (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 1)).restrict_scalars ℝ
    have hγc : ContDiffOn ℝ 1 γ {t : ℝ | (γ t).PosDef} :=
      ((contDiff_const (c := σ)).add (contDiff_id.smul (contDiff_const (c := H)))).contDiffOn.congr
        fun t _ ↦ by simp [γ, Complex.coe_smul]
    have hcd : ContDiffOn ℝ 1 f' {t : ℝ | (γ t).PosDef} :=
      (trH.contDiff.comp_contDiffOn
        ((hlog.comp hγc fun _ ht ↦ ht).sub contDiffOn_const)).congr fun _ _ ↦ rfl
    exact (hcd.continuousOn_deriv_of_isOpen (isOpen_posDef_line hσ.isHermitian hH) le_rfl).congr
      fun t ht ↦ (hf'_d t ht).deriv.symm
  exact ⟨htr_re, hf'_d, hcont⟩

/-- Functional calculus commutes with isometric conjugation `A ↦ V * A * Vᴴ` whenever `f 0 = 0`. -/
theorem IsHermitian.cfc_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) : cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  have hB : (V * A * Vᴴ).IsHermitian := by
    simpa [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Vᴴ hA
  have h1 : cfc f (V * A * Vᴴ) * V = V * cfc f A :=
    hB.cfc_mul_eq_mul_cfc hA (by simp only [Matrix.mul_assoc, hV, Matrix.mul_one]) f
  have h2 : cfc f (V * A * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    have hint : (V * A * Vᴴ) * (1 - V * Vᴴ) = (1 - V * Vᴴ) * (0 : Matrix m m ℂ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, sub_self]
    rw [hB.cfc_mul_eq_mul_cfc isHermitian_zero hint f, cfc_apply_zero, hf0, map_zero,
      Matrix.mul_zero]
  calc cfc f (V * A * Vᴴ) = cfc f (V * A * Vᴴ) * (V * Vᴴ) + cfc f (V * A * Vᴴ) * (1 - V * Vᴴ) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = V * cfc f A * Vᴴ := by rw [h2, add_zero, ← Matrix.mul_assoc, h1]

private lemma relativeEntropy_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    relativeEntropy (V * A * Vᴴ) (V * B * Vᴴ) = relativeEntropy A B := by
  have hVinj : ∀ w : n → ℂ, V *ᵥ w = 0 → w = 0 := fun w hw ↦ by
    have := congrArg (Vᴴ *ᵥ ·) hw; rwa [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at this
  have hker_iff :
      LinearMap.ker (V * B * Vᴴ).mulVecLin ≤ LinearMap.ker (V * A * Vᴴ).mulVecLin ↔
        LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    constructor
    · intro h w hw
      have hw' : B *ᵥ w = 0 := hw
      have h1 : (V * B * Vᴴ) *ᵥ (V *ᵥ w) = 0 := by
        rw [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, ← mulVec_mulVec, hw', mulVec_zero]
      have h2 : (V * A * Vᴴ) *ᵥ (V *ᵥ w) = 0 := h h1
      rw [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, ← mulVec_mulVec] at h2
      exact hVinj _ h2
    · intro h x hx
      have h1 : B *ᵥ (Vᴴ *ᵥ x) = 0 := hVinj _ (by simpa [mulVec_mulVec, Matrix.mul_assoc] using hx)
      simpa [mulVec_mulVec, Matrix.mul_assoc] using congrArg (V *ᵥ ·) (h h1 : A *ᵥ (Vᴴ *ᵥ x) = 0)
  by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · rw [relativeEntropy_of_ker_le (hker_iff.mpr hker), relativeEntropy_of_ker_le hker,
      hA.cfc_isometry_conj hV Real.log_zero, hB.cfc_isometry_conj hV Real.log_zero]
    congr 2
    have hprod : V * A * Vᴴ * (V * cfc Real.log A * Vᴴ - V * cfc Real.log B * Vᴴ) =
        V * (A * (cfc Real.log A - cfc Real.log B)) * Vᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  · rw [relativeEntropy_of_not_ker_le (fun h ↦ hker (hker_iff.mp h)),
      relativeEntropy_of_not_ker_le hker]

private lemma PosSemidef.support_isometry {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    let k := {i : n // 0 < hσ.1.eigenvalues i}
    let V : Matrix n k ℂ := Matrix.of fun i j ↦ (hσ.1.eigenvectorUnitary : Matrix n n ℂ) i j.val
    Vᴴ * V = 1 ∧ (Vᴴ * σ * V).PosDef ∧ V * (Vᴴ * σ * V) * Vᴴ = σ ∧
      ∀ Y : Matrix n n ℂ, Y.IsHermitian → LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Y.mulVecLin →
        V * (Vᴴ * Y * V) * Vᴴ = Y := by
  intro k V; set U : Matrix n n ℂ := ↑hσ.1.eigenvectorUnitary
  have hU'U : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV : Vᴴ * V = 1 := by
    ext a b; have h := congrFun₂ hU'U a.val b.val
    simp only [Matrix.mul_apply, star_apply, Matrix.one_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ j, star (U j a.val) * U j b.val = if a = b then 1 else 0; rw [h]
    by_cases hab : a = b <;> [simp [hab]; simp [hab, Subtype.coe_ne_coe.mpr hab]]
  have hcompress (Y : Matrix n n ℂ) (a b : k) : (Vᴴ * Y * V) a b =
    (star U * Y * U) a.val b.val := by
    simp only [V, Matrix.mul_apply, conjTranspose_apply, star_apply, Matrix.of_apply]; rfl
  have hσ_pd : (Vᴴ * σ * V).PosDef := by
    have hσ_diag : Vᴴ * σ * V = diagonal (fun j : k ↦ (hσ.1.eigenvalues j.val : ℂ)) := by
      ext a b; rw [hcompress σ a b]
      have hspec : star U * σ * U = diagonal (RCLike.ofReal ∘ hσ.1.eigenvalues) := by
        conv_lhs => rw [hσ.1.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU'U, Matrix.one_mul, Matrix.mul_one]
      rw [hspec]; by_cases hab : a = b
      · subst hab; simp [diagonal]
      · simp [diagonal, hab, Subtype.coe_ne_coe.mpr hab]
    rw [hσ_diag, posDef_diagonal_iff]; exact fun j ↦ by exact_mod_cast j.property
  have hreconstruct (Y : Matrix n n ℂ) (hY : Y.IsHermitian)
      (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Y.mulVecLin) :
      V * (Vᴴ * Y * V) * Vᴴ = Y := by
    set W : Matrix n n ℂ := star U * Y * U
    have hW_zero (a b : n) (h : ¬(0 < hσ.1.eigenvalues a ∧ 0 < hσ.1.eigenvalues b)) :
        W a b = 0 := by
      rw [show W a b = ⟪hσ.1.eigenvectorBasis a, Y.toEuclideanLin (hσ.1.eigenvectorBasis b)⟫_ℂ from
        hσ.1.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary_apply Y a b]
      have hker' := (hσ.ker_mulVecLin_le_iff_eigenvectorBasis Y).mp hker
      by_cases ha : 0 < hσ.1.eigenvalues a
      · rw [hker' b (le_antisymm (not_lt.mp fun hb ↦ h ⟨ha, hb⟩) (hσ.eigenvalues_nonneg b)),
          inner_zero_right]
      · rw [← isSymmetric_toEuclideanLin_iff.mpr hY,
          hker' a (le_antisymm (not_lt.mp ha) (hσ.eigenvalues_nonneg a)), inner_zero_left]
    have hYeq : Y = U * W * star U := by
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hUU, Matrix.one_mul, Matrix.mul_one]
    ext i j
    have hsum_eq (g : n → ℂ) (hg : ∀ x : n, ¬ 0 < hσ.1.eigenvalues x → g x = 0) :
        ∑ x : k, g x.val = ∑ x : n, g x := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun a : n ↦ 0 < hσ.1.eigenvalues a)
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs with hx <;> [rfl; exact (hg x hx).symm]
    have hLHS : (V * (Vᴴ * Y * V) * Vᴴ) i j =
        ∑ b : k, ∑ a : k, U i a.val * W a.val b.val * star (U j b.val) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      change U i a.val * (Vᴴ * Y * V) a b * star (U j b.val) = _; rw [hcompress Y a b]
    have hRHS : Y i j = ∑ b : n, ∑ a : n, U i a * W a b * star (U j b) := by
      conv_lhs => rw [hYeq]
      simp only [Matrix.mul_apply, star_apply, Finset.sum_mul]
    rw [hLHS, hRHS, hsum_eq (fun b ↦ ∑ a : k, U i a.val * W a.val b * star (U j b))
      (fun b hb ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hW_zero a.val b fun h ↦ hb h.2])]
    exact Finset.sum_congr rfl fun b _ ↦ hsum_eq (fun a ↦ U i a * W a b * star (U j b))
      (fun a ha ↦ by simp [hW_zero a b fun h ↦ ha h.1])
  exact ⟨hV, hσ_pd, hreconstruct σ hσ.1 le_rfl, hreconstruct⟩

private lemma PosDef.hasDerivAt_klein_line_aux {σ X : Matrix n n ℂ} (hσ : σ.PosDef)
    (hX : X.IsHermitian) :
    let g : ℝ → ℝ := fun t ↦
      (relativeEntropy (σ + (t : ℂ) • X) σ).toReal - RCLike.re ((t : ℂ) • X).trace
    g 0 = 0 ∧ HasDerivAt g 0 0 ∧ HasDerivAt (deriv g) (bkmMetric σ X).toReal 0 ∧
      Tendsto (fun t : ℝ ↦ g t / (t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (bkmMetric σ X).toReal) := by
  intro g; set γ : ℝ → Matrix n n ℂ := fun t ↦ σ + (t : ℂ) • X
  set g' : ℝ → ℝ := fun t ↦ RCLike.re (X * (cfc Real.log (γ t) - cfc Real.log σ)).trace
  obtain ⟨hf_d, hg'_d, -⟩ := hσ.line_calculus hX
  have hg_eq (t : ℝ) : g t = RCLike.re (γ t * (cfc Real.log (γ t) - cfc Real.log σ)).trace -
      t * RCLike.re X.trace := by
    simp only [g, γ, relativeEntropy_of_posDef hσ, EReal.toReal_coe, trace_smul, smul_eq_mul,
      RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  have hg0 : g 0 = 0 := by simp [hg_eq, γ]
  have hg'0 : g' 0 = 0 := by simp [g', γ]
  have hg_deriv (t : ℝ) (ht : (γ t).PosDef) : HasDerivAt g (g' t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * RCLike.re X.trace) (RCLike.re X.trace) t := by
      simpa using (hasDerivAt_id t).mul_const (RCLike.re X.trace)
    exact (add_sub_cancel_right (g' t) _ : _ = g' t) ▸
      ((hf_d t ht).sub hlin).congr_of_eventuallyEq (Eventually.of_forall hg_eq)
  have hg'_d0 : HasDerivAt g' (bkmMetric σ X).toReal 0 := by
    have h0 := hg'_d 0 (by simpa [γ] using hσ)
    have heq : bkmMetric (γ 0) X = bkmMetric σ X := by simp [γ]
    rwa [heq] at h0
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (γ t).PosDef :=
    (isOpen_posDef_line hσ.isHermitian hX).mem_nhds (by simpa [γ] using hσ)
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := hnhds.mono hg_deriv
  have hg_d0 : HasDerivAt g 0 0 := by simpa [hg'0] using hg_deriv 0 (by simpa [γ] using hσ)
  have hg''_d0 : HasDerivAt (deriv g) (bkmMetric σ X).toReal 0 :=
    hg'_d0.congr_of_eventuallyEq (hderiv_ev.mono fun _ ht ↦ ht.deriv)
  have htend : Tendsto (fun t : ℝ ↦ g t / (t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (bkmMetric σ X).toReal) := by
    have hq_d : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      Eventually.of_forall fun t ↦ by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hslope : Tendsto (fun t : ℝ ↦ g' t / t) (𝓝[≠] 0) (𝓝 (bkmMetric σ X).toReal) := by
      rw [hasDerivAt_iff_tendsto_slope] at hg'_d0
      exact hg'_d0.congr fun t ↦ by simp [slope_def_field, hg'0]
    have hga : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      simpa [hg0] using hg_d0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hqb : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).div_const 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact HasDerivAt.lhopital_zero_nhdsNE (hderiv_ev.filter_mono nhdsWithin_le_nhds) hq_d
      self_mem_nhdsWithin hga hqb hslope
  exact ⟨hg0, hg_d0, hg''_d0, htend⟩

/-- Second-order expansion of Klein's relative entropy functional
$g(t) = D(\sigma + t X \| \sigma) - \mathrm{Re}\,\mathrm{Tr}(t X)$ along any Hermitian direction `X`
supported in the support of positive semidefinite `σ` (not necessarily traceless). -/
theorem PosSemidef.hasDerivAt_klein_line {σ X : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hX : X.IsHermitian) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    let g : ℝ → ℝ := fun t ↦
      (relativeEntropy (σ + (t : ℂ) • X) σ).toReal - RCLike.re ((t : ℂ) • X).trace
    g 0 = 0 ∧ HasDerivAt g 0 0 ∧ HasDerivAt (deriv g) (bkmMetric σ X).toReal 0 ∧
      Tendsto (fun t : ℝ ↦ g t / (t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (bkmMetric σ X).toReal) := by
  obtain ⟨hV, hσc, hVσ, hVrec⟩ := hσ.support_isometry
  set V : Matrix n {i : n // 0 < hσ.1.eigenvalues i} ℂ :=
    Matrix.of fun i j ↦ (hσ.1.eigenvectorUnitary : Matrix n n ℂ) i j.val
  set σc := Vᴴ * σ * V; set Xc := Vᴴ * X * V
  have hXc : Xc.IsHermitian := isHermitian_conjTranspose_mul_mul V hX
  have hVX : V * Xc * Vᴴ = X := hVrec X hX hker
  have htrX : Xc.trace = X.trace := by
    conv_rhs => rw [← hVX, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  have hbkm : bkmMetric σ X = bkmMetric σc Xc :=
    (by rw [hVσ, hVX] : bkmMetric σ X = bkmMetric (V * σc * Vᴴ) (V * Xc * Vᴴ)).trans
      (bkmMetric_isometry_conj hV hσc.posSemidef Xc)
  have hg_eq (t : ℝ) :
      (relativeEntropy (σ + (t : ℂ) • X) σ).toReal - RCLike.re ((t : ℂ) • X).trace =
        (relativeEntropy (σc + (t : ℂ) • Xc) σc).toReal - RCLike.re ((t : ℂ) • Xc).trace := by
    have hline : V * (σc + (t : ℂ) • Xc) * Vᴴ = σ + (t : ℂ) • X := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hVσ, hVX]
    have hHline : (σc + (t : ℂ) • Xc).IsHermitian :=
      hσc.isHermitian.add (show ((t : ℂ) • Xc).IsHermitian by simp [IsHermitian, hXc.eq])
    have hrel : relativeEntropy (σ + (t : ℂ) • X) σ = relativeEntropy (σc + (t : ℂ) • Xc) σc := by
      calc relativeEntropy (σ + (t : ℂ) • X) σ
          = relativeEntropy (V * (σc + (t : ℂ) • Xc) * Vᴴ) (V * σc * Vᴴ) := by rw [hline, hVσ]
        _ = relativeEntropy (σc + (t : ℂ) • Xc) σc :=
            relativeEntropy_isometry_conj hV hHline hσc.isHermitian
    rw [hrel, trace_smul, trace_smul, htrX]
  simpa only [hbkm, hg_eq] using hσc.hasDerivAt_klein_line_aux hXc

/-- Second-order expansion of Umegaki relative entropy along a traceless Hermitian direction `X`
supported in the support of positive semidefinite `σ`:
$D(\sigma + t X \| \sigma) = \frac{t^2}{2} g_\sigma(X) + o(t^2)$. -/
theorem PosSemidef.hasDerivAt_relativeEntropy_line {σ X : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (hX : X.IsHermitian) (htr : X.trace = 0)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    let f : ℝ → ℝ := fun t ↦ (relativeEntropy (σ + (t : ℂ) • X) σ).toReal
    f 0 = 0 ∧ HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) (bkmMetric σ X).toReal 0 ∧
      Tendsto (fun t : ℝ ↦ f t / (t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (bkmMetric σ X).toReal) := by
  simpa [trace_smul, htr] using hσ.hasDerivAt_klein_line hX hker

omit [Fintype n] [DecidableEq n] in
private lemma segment_eq_line (σ ρ : Matrix n n ℂ) (t : ℝ) :
    ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ = σ + (t : ℂ) • (ρ - σ) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]; abel

private lemma PosSemidef.aemeasurable_bkmMetric_segment {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    AEMeasurable (fun t : ℝ ↦ bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨hV, hσc, hVσ, hVrec⟩ := hσ.support_isometry
  set V : Matrix n {i : n // 0 < hσ.1.eigenvalues i} ℂ :=
    Matrix.of fun i j ↦ (hσ.1.eigenvectorUnitary : Matrix n n ℂ) i j.val
  set σc := Vᴴ * σ * V; set ρc := Vᴴ * ρ * V
  have hρc : ρc.PosSemidef := hρ.conjTranspose_mul_mul_same V
  have hVρ : V * ρc * Vᴴ = ρ := hVrec ρ hρ.1 hker
  have hcont_c := (hσc.line_calculus (hρc.1.sub hσc.isHermitian)).2.2
  have hpd_c : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (σc + (t : ℂ) • (ρc - σc)).PosDef := fun t ht ↦ by
    rw [← segment_eq_line]; simp only [Complex.coe_smul]
    exact (hσc.smul (sub_pos.mpr ht.2)).add_posSemidef (hρc.smul ht.1.le)
  have hEq : EqOn (fun t : ℝ ↦ bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ))
      (fun t : ℝ ↦ ENNReal.ofReal (bkmMetric (σc + (t : ℂ) • (ρc - σc)) (ρc - σc)).toReal)
      (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; have hpd := hpd_c t ht
    rw [ENNReal.ofReal_toReal (hpd.bkmMetric_ne_top _), ← segment_eq_line]
    have hline : ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ =
        V * (((1 - t : ℝ) : ℂ) • σc + (t : ℂ) • ρc) * Vᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hVσ, hVρ]
    rw [hline, show ρ - σ = V * (ρc - σc) * Vᴴ by rw [Matrix.mul_sub, Matrix.sub_mul, hVρ, hVσ],
      bkmMetric_isometry_conj hV ((segment_eq_line σc ρc t ▸ hpd).posSemidef)]
  exact ((ENNReal.continuous_ofReal.comp_continuousOn (hcont_c.mono hpd_c)).congr hEq).aemeasurable
    measurableSet_Ioo

private lemma PosDef.relativeEntropy_eq_lintegral_bkmMetric_aux {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (htr : ρ.trace = σ.trace) :
    relativeEntropy ρ σ =
      ENNReal.toEReal (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - t) *
          bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ)) := by
  set H : Matrix n n ℂ := ρ - σ; have hH : H.IsHermitian := hρ.1.sub hσ.isHermitian
  have hHtr : H.trace = 0 := by simp [H, htr]
  set γ : ℝ → Matrix n n ℂ := fun t ↦ σ + (t : ℂ) • H
  have hγ_pd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (γ t).PosDef := by
    rw [show γ t = ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ from (segment_eq_line σ ρ t).symm]
    simp only [Complex.coe_smul]; exact (hσ.smul (sub_pos.mpr ht1)).add_posSemidef (hρ.smul ht0)
  set φ : ℝ → ℝ := fun t ↦ RCLike.re (γ t * (cfc Real.log (γ t) - cfc Real.log σ)).trace
  set φ' : ℝ → ℝ := fun t ↦ RCLike.re (H * (cfc Real.log (γ t) - cfc Real.log σ)).trace
  obtain ⟨hφ_d, hφ'_d, hbkm_cont⟩ := hσ.line_calculus hH
  have hφ_cont : Continuous φ := by
    have hγc : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hγH (t : ℝ) : (γ t).IsHermitian :=
      hσ.isHermitian.add (show ((t : ℂ) • H).IsHermitian by simp [IsHermitian, hH.eq])
    have hφ_eq (t : ℝ) : φ t = -RCLike.re (cfc Real.negMulLog (γ t)).trace -
        RCLike.re (γ t * cfc Real.log σ).trace := by
      have hvn := (hγH t).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      rw [vonNeumannEntropy_def] at hvn; simp only [φ, Matrix.mul_sub, trace_sub, map_sub]; linarith
    simp_rw [funext hφ_eq]; have htrc := (traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
    have hneg := (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog).comp_continuous hγc hγH
    exact (RCLike.continuous_re.comp (htrc.comp hneg)).neg.sub
      (RCLike.continuous_re.comp (htrc.comp (hγc.mul continuous_const)))
  have hφ_rep {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
      ENNReal.ofReal (φ s) = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo (0 : ℝ) s).indicator (fun t ↦ ENNReal.ofReal (s - t) * bkmMetric (γ t) H) t := by
    set ψ : ℝ → ℝ := fun t ↦ φ t + (s - t) * φ' t
    have hψ_d : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt ψ ((s - t) * (bkmMetric (γ t) H).toReal) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hs0.le] at ht; have hpd := hγ_pd ht.1 (lt_of_le_of_lt ht.2 hs1)
      have h1 : HasDerivAt (fun u : ℝ ↦ s - u) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t s).sub (hasDerivAt_id t)
      have hφt : HasDerivAt φ (φ' t) t :=
        (show φ' t + RCLike.re H.trace = φ' t by rw [hHtr, map_zero, add_zero]) ▸ hφ_d t hpd
      convert hφt.add (h1.mul (hφ'_d t hpd)) using 1; ring
    have hint : IntervalIntegrable (fun t ↦ (s - t) * (bkmMetric (γ t) H).toReal) volume 0 s :=
      ((continuousOn_const.sub continuousOn_id).mul (hbkm_cont.mono fun t (ht : t ∈ Set.Icc 0 s) ↦
        hγ_pd ht.1 (lt_of_le_of_lt ht.2 hs1))).intervalIntegrable_of_Icc hs0.le
    have hftc : φ s = ∫ t in (0 : ℝ)..s, (s - t) * (bkmMetric (γ t) H).toReal := by
      simpa [ψ, φ, φ', γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_d hint).symm
    rw [hftc, intervalIntegral.integral_of_le hs0.le,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).mp hint)
        ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun _ ht ↦
          mul_nonneg (sub_nonneg.mpr ht.2) ENNReal.toReal_nonneg),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) s
    · have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hs1⟩
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht1,
        ENNReal.ofReal_mul (sub_nonneg.mpr ht.2.le),
        ENNReal.ofReal_toReal ((hγ_pd ht.1.le ht1.2).bkmMetric_ne_top H)]
    · by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht, ht1]
  set sSeq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hs_pos (m : ℕ) : 0 < sSeq m := by
    have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
  have hs_lt (m : ℕ) : sSeq m < 1 := sub_lt_self 1 (by positivity)
  have hs_mono : Monotone sSeq := fun m₁ m₂ hm ↦ by
    have : ((m₂ : ℝ) + 2)⁻¹ ≤ ((m₁ : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    simp only [sSeq]; linarith
  have hs_tend : Tendsto sSeq atTop (𝓝 1) := by
    simpa [sSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
  set F : ℕ → ℝ → ℝ≥0∞ := fun m t ↦ (Set.Ioo (0 : ℝ) (sSeq m)).indicator
      (fun t ↦ ENNReal.ofReal (sSeq m - t) * bkmMetric (γ t) H) t
  have hF_meas (m : ℕ) : AEMeasurable (F m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hcont_m : ContinuousOn
        (fun t ↦ ENNReal.ofReal ((sSeq m - t) * (bkmMetric (γ t) H).toReal)) (Set.Ioo (0 : ℝ) 1) :=
      ENNReal.continuous_ofReal.comp_continuousOn <| (continuousOn_const.sub continuousOn_id).mul
        (hbkm_cont.mono fun t (ht : t ∈ Set.Ioo 0 1) ↦ hγ_pd ht.1.le ht.2)
    have hmeas_ind : AEMeasurable ((Set.Ioo (0 : ℝ) (sSeq m)).indicator
        (fun t ↦ ENNReal.ofReal ((sSeq m - t) * (bkmMetric (γ t) H).toReal)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hcont_m.aemeasurable measurableSet_Ioo).indicator measurableSet_Ioo
    refine hmeas_ind.congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| Eventually.of_forall fun t _ ↦ ?_)
    by_cases htm : t ∈ Set.Ioo (0 : ℝ) (sSeq m)
    · simp only [F, Set.indicator_of_mem htm, ENNReal.ofReal_mul (sub_nonneg.mpr htm.2.le),
        ENNReal.ofReal_toReal ((hγ_pd htm.1.le (lt_trans htm.2 (hs_lt m))).bkmMetric_ne_top H)]
    · simp [F, htm]
  have hF_mono_pt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Monotone fun m ↦ F m t :=
    fun m₁ m₂ hm ↦ by
      by_cases h1 : t < sSeq m₁
      · have h2 : t < sSeq m₂ := lt_of_lt_of_le h1 (hs_mono hm)
        simp only [F, Set.indicator, Set.mem_Ioo, ht.1, h1, h2, and_self, ↓reduceIte]
        have hsub : sSeq m₁ - t ≤ sSeq m₂ - t := sub_le_sub_right (hs_mono hm) t; gcongr
      · simp [F, Set.indicator, Set.mem_Ioo, h1]
  have hF_mono : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), Monotone fun m ↦ F m t :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ ht ↦ hF_mono_pt ht)
  have hF_sup : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ⨆ m, F m t = ENNReal.ofReal (1 - t) * bkmMetric (γ t) H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htend_t : Tendsto (fun m ↦ F m t) atTop
        (𝓝 (ENNReal.ofReal (1 - t) * bkmMetric (γ t) H)) :=
      (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto _ |>.comp (hs_tend.sub_const t))
        (Or.inr ((hγ_pd ht.1.le ht.2).bkmMetric_ne_top H))).congr' <|
        (hs_tend.eventually (lt_mem_nhds ht.2)).mono fun m hm ↦ by
          simp [F, Set.indicator, Set.mem_Ioo, ht.1, hm]
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hF_mono_pt ht)) htend_t
  have hφ_mono : Monotone fun m ↦ ENNReal.ofReal (φ (sSeq m)) := fun m₁ m₂ hm ↦ by
    dsimp only; rw [hφ_rep (hs_pos m₁) (hs_lt m₁), hφ_rep (hs_pos m₂) (hs_lt m₂)]
    exact lintegral_mono_ae (hF_mono.mono fun _ ht ↦ ht hm)
  have hint_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - t) * bkmMetric (γ t) H =
      ENNReal.ofReal (φ 1) := by
    rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas hF_mono,
      iSup_congr fun m ↦ (hφ_rep (hs_pos m) (hs_lt m)).symm]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hφ_mono)
      ((ENNReal.continuous_ofReal.comp hφ_cont).tendsto 1 |>.comp hs_tend)
  simp_rw [segment_eq_line]; rw [hint_eq, relativeEntropy_of_posDef hσ]
  have hφ1_eq : φ 1 = RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by simp [φ, γ, H]
  have hφ1_nn : 0 ≤ φ 1 := by
    have h0 := hρ.relativeEntropy_nonneg hσ.posSemidef htr
    rw [relativeEntropy_of_posDef hσ, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0; rwa [hφ1_eq]
  rw [EReal.coe_ennreal_ofReal, max_eq_left hφ1_nn, hφ1_eq]

/-- Exact single-integral representation of Umegaki relative entropy via the BKM metric:
for positive semidefinite `ρ` and `σ` with equal trace and `ker σ ≤ ker ρ`,
$D(\rho \| \sigma) = \int_0^1 (1 - t) g_{(1-t)\sigma + t\rho}(\rho - \sigma)\,dt$. -/
theorem PosSemidef.relativeEntropy_eq_lintegral_bkmMetric {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ σ =
      ENNReal.toEReal (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - t) *
          bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ)) := by
  obtain ⟨hV, hσc, hVσ, hVrec⟩ := hσ.support_isometry
  set V : Matrix n {i : n // 0 < hσ.1.eigenvalues i} ℂ :=
    Matrix.of fun i j ↦ (hσ.1.eigenvectorUnitary : Matrix n n ℂ) i j.val
  set σc := Vᴴ * σ * V; set ρc := Vᴴ * ρ * V
  have hρc : ρc.PosSemidef := hρ.conjTranspose_mul_mul_same V
  have hVρ : V * ρc * Vᴴ = ρ := hVrec ρ hρ.1 hker
  have htrc : ρc.trace = σc.trace := by
    have htr_c (A : Matrix n n ℂ) (hVA : V * (Vᴴ * A * V) * Vᴴ = A) :
        (Vᴴ * A * V).trace = A.trace := by
      conv_rhs => rw [← hVA, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
    rw [htr_c ρ hVρ, htr_c σ hVσ, htr]
  have hrel : relativeEntropy ρ σ = relativeEntropy ρc σc :=
    (by rw [hVρ, hVσ] : relativeEntropy ρ σ = relativeEntropy (V * ρc * Vᴴ) (V * σc * Vᴴ)).trans
      (relativeEntropy_isometry_conj hV hρc.1 hσc.isHermitian)
  rw [hrel, hσc.relativeEntropy_eq_lintegral_bkmMetric_aux hρc htrc]; congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ congrArg _ ?_
  have hline : ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ =
      V * (((1 - t : ℝ) : ℂ) • σc + (t : ℂ) • ρc) * Vᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hVσ, hVρ]
  have hpsd : (((1 - t : ℝ) : ℂ) • σc + (t : ℂ) • ρc).PosSemidef := by
    simp only [Complex.coe_smul]
    exact (hσc.posSemidef.smul (sub_nonneg.mpr ht.2.le)).add (hρc.smul ht.1.le)
  rw [hline, show ρ - σ = V * (ρc - σc) * Vᴴ by rw [Matrix.mul_sub, Matrix.sub_mul, hVρ, hVσ],
    bkmMetric_isometry_conj hV hpsd]

/-- Exact double-integral representation of Umegaki relative entropy via the BKM metric:
for positive semidefinite `ρ` and `σ` with equal trace and `ker σ ≤ ker ρ`,
$D(\rho \| \sigma) = \int_0^1 \int_0^s g_{(1-t)\sigma + t\rho}(\rho - \sigma)\,dt\,ds$. -/
theorem PosSemidef.relativeEntropy_eq_lintegral_lintegral_bkmMetric {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ σ =
      ENNReal.toEReal (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ∫⁻ t in Set.Ioo (0 : ℝ) s,
          bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ)) := by
  rw [hρ.relativeEntropy_eq_lintegral_bkmMetric hσ htr hker]; congr 1
  set g : ℝ → ℝ≥0∞ := fun t ↦ bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ) (ρ - σ)
  set μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hF_meas : AEMeasurable (Function.uncurry fun s t : ℝ ↦
      ({p : ℝ × ℝ | p.2 < p.1}).indicator (fun p ↦ g p.2) (s, t)) (μ.prod μ) :=
    ((hρ.aemeasurable_bkmMetric_segment hσ hker).comp_snd (μ := μ)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h1 : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) s, g t =
      ∫⁻ s, ∫⁻ t, ({p : ℝ × ℝ | p.2 < p.1}).indicator (fun p ↦ g p.2) (s, t) ∂μ ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hts : t < s <;> simp [Set.indicator, Set.mem_Ioo, ht1.1, ht1.2, hts]
    · simp [Set.indicator_of_notMem (fun h : t ∈ Set.Ioo 0 s ↦ ht1 ⟨h.1, lt_trans h.2 hs.2⟩),
        Set.indicator_of_notMem ht1]
  rw [h1, lintegral_lintegral_swap hF_meas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hinner : ∫⁻ s, ({p : ℝ × ℝ | p.2 < p.1}).indicator (fun p ↦ g p.2) (s, t) ∂μ =
      ∫⁻ s in Set.Ioo t 1, g t := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hts : t < s <;> simp [Set.indicator, Set.mem_Ioo, hs1.1, hs1.2, hts]
    · simp [Set.indicator_of_notMem hs1,
        Set.indicator_of_notMem (fun h : s ∈ Set.Ioo t 1 ↦ hs1 ⟨lt_trans ht.1 h.1, h.2⟩)]
  rw [hinner, setLIntegral_const, Real.volume_Ioo, mul_comm]

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

/-- Finite non-vacuity witness on `Fin 2`: the BKM metric of `diagonal ![1, -1]` at
`(2⁻¹ : ℝ) • 1` equals `4`. -/
theorem bkmMetric_fin_two_half_one_diagonal_eq :
    bkmMetric ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (diagonal ![(1 : ℂ), -1]) = ENNReal.ofReal 4 := by
  rw [PosSemidef.bkmMetric_smul_one (by norm_num : (0 : ℝ) < 2⁻¹)]; congr 1
  have htr : RCLike.re ((diagonal ![(1 : ℂ), -1])ᴴ * diagonal ![(1 : ℂ), -1]).trace = 2 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, diagonal]; norm_num
  rw [htr]; norm_num

/-- Infinite non-vacuity witness on `Fin 2`: the BKM metric of the swap matrix at the rank-one
projector `single 0 0 1` is `⊤` because the kernel support condition fails. -/
theorem bkmMetric_fin_two_single_swap_eq_top :
    bkmMetric (single (0 : Fin 2) 0 (1 : ℂ))
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1) = ⊤ := by
  set σ : Matrix (Fin 2) (Fin 2) ℂ := single (0 : Fin 2) 0 (1 : ℂ)
  set X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1
  have hσ : σ.PosSemidef := by
    rw [show σ = diagonal ![(1 : ℂ), 0] by ext i j; fin_cases i <;> fin_cases j <;>
      simp [σ, single, diagonal], posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hX : X.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  by_contra hne
  have hv_mem : (![(0 : ℂ), 1] : Fin 2 → ℂ) ∈ LinearMap.ker σ.mulVecLin := by
    ext i; fin_cases i <;> simp [σ, mulVec, dotProduct, Fin.sum_univ_two]
  have h0 := congrFun ((hσ.bkmMetric_ne_top_iff_of_isHermitian hX).mp hne hv_mem :
    X *ᵥ ![(0 : ℂ), 1] = 0) 0
  simp [X, mulVec, dotProduct, Fin.sum_univ_two] at h0

end Matrix
