module

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.UnitArcDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chebyshev Shell Tail Bounds and Uniform Error Dominance for Poincaré Series

On the fundamental-domain unit-circle arc $I = [\pi/2, 2\pi/3]$ (from $i$ to $\rho$), this module
bounds the higher-norm coprime tail $R_{k,m}(\theta)$ (`PaperLib.ModularForm.poincareArcR`, summed
over coprime pairs $(c, d)$ with $c^2 + d^2 \ge 5$) and the total perturbation $T_{k,m}(\theta)$
(`PaperLib.ModularForm.poincareArcT`) in the exact cosine decomposition
$H_{k,m}(\theta) = 2 \cos b_{k,m}(\theta) + T_{k,m}(\theta)$.

Partitioning coprime pairs $(c, d)$ with $c^2 + d^2 \ge 5$ by Chebyshev norm
$N = \max(|c|, |d|) \ge 2$ and telescoping explicit shell majorants yields the Kala–Saha tail
bound $|e^{2\pi m \sin\theta} R_{k,m}(\theta)| \le 0.359 e^{1.039 m\pi} / 2^{k/2}$ for even
weights $k \ge 10$ and $m \le 0$ (and a companion $0.9$ bound for $k \ge 4$), culminating in the
uniform error dominance $|T_{k,m}(\theta)| < 2$ whenever $m \le -1$ or $k \ge 10$.

## Main declarations

* `PaperLib.ModularForm.three_fourths_max_sq_le_norm_sq_unitCircle_denom`,
  `PaperLib.ModularForm.three_le_norm_sq_unitCircle_denom`,
  `PaperLib.ModularForm.five_le_norm_sq_unitCircle_denom_of_mul_neg`: uniform lower bounds on
  $|c e^{i\theta} + d|^2$ along $\theta \in [\pi/2, 2\pi/3]$.
* `PaperLib.ModularForm.abs_exp_mul_poincareArcR_le`: Kala–Saha shell tail bound for even
  $k \ge 10$, $m \le 0$.
* `PaperLib.ModularForm.abs_exp_mul_poincareArcR_le_four`: low-weight shell tail bound for even
  $k \ge 4$, $m \le 0$.
* `PaperLib.ModularForm.abs_poincareArcT_le_of_ten_le`: explicit triangle-inequality upper bound on
  $|T_{k,m}(\theta)|$ for even $k \ge 10$, $m \le 0$.
* `PaperLib.ModularForm.abs_poincareArcT_lt_two`: uniform error dominance $|T_{k,m}(\theta)| < 2$ on
  $[\pi/2, 2\pi/3]$ for even $k \ge 4$, $m \le 0$ with $m \le -1$ or $k \ge 10$.

## References

* Divyanshu Kala, *On the monomials of Poincaré Series of negative index*, arXiv:2609.28350
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Function Set
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups Modular ModularForm Real Topology

namespace PaperLib.ModularForm

private lemma mem_Ioo_zero_pi_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) : θ ∈ Set.Ioo 0 Real.pi :=
  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_bounds_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    -(1 / 2 : ℝ) ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := by
  have hIoo := mem_Ioo_zero_pi_of_mem_Icc hθ
  refine ⟨?_, ?_⟩
  · rw [← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn (Set.Ioo_subset_Icc_self hIoo)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
  · rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (Set.Ioo_subset_Icc_self hIoo) hθ.1

private noncomputable def arcWeightedSummand (k m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ)) /
    ((v.val 0 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
      (v.val 1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ k

private lemma half_angle_denom_eq (c d : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (d : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2) =
      Complex.exp (-Complex.I * (θ : ℂ) / 2) * ((c : ℂ) * (unitCircleUHP θ : ℂ) + (d : ℂ)) := by
  rw [coe_unitCircleUHP hθ, mul_add, ← mul_assoc, mul_comm (Complex.exp _) (c : ℂ), mul_assoc,
    ← Complex.exp_add, show -Complex.I * (θ : ℂ) / 2 + (θ : ℂ) * Complex.I =
      Complex.I * (θ : ℂ) / 2 by ring, mul_comm (Complex.exp _) (d : ℂ)]

private lemma arcWeightedSummand_eq_exp_mul_poincareSummand {k : ℤ} (heven : Even k) (m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    arcWeightedSummand k m v θ =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2) *
        poincareSummand k m v (unitCircleUHP θ) := by
  dsimp only [arcWeightedSummand]
  rw [poincareSummand_def, EisensteinSeries.eisSummand, half_angle_denom_eq _ _ hθ, mul_zpow]
  obtain ⟨r, rfl⟩ := heven
  have hexp_pow : (Complex.exp (-Complex.I * (θ : ℂ) / 2)) ^ (r + r) =
      Complex.exp (-Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2) := by
    rw [← exp_intCast_mul]; congr 1; push_cast; ring
  have hexp_inv : (Complex.exp (-Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2))⁻¹ =
      Complex.exp (Complex.I * ((r + r : ℤ) : ℂ) * (θ : ℂ) / 2) := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hexp_pow, div_eq_mul_inv, mul_inv, hexp_inv, zpow_neg]; ring

private lemma summable_norm_arcWeightedSummand {k : ℤ} (hk : 3 ≤ k) (heven : Even k) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖arcWeightedSummand k m v θ‖ :=
  (((summable_poincareSummand hk m (unitCircleUHP θ)).mul_left
    (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ) / 2))).congr fun v ↦
    (arcWeightedSummand_eq_exp_mul_poincareSummand heven m v hθ).symm).norm

private def mkGammaSetPair (c d : ℤ) (h : IsCoprime c d) : EisensteinSeries.gammaSet 1 1 0 :=
  ⟨![c, d], (EisensteinSeries.mem_gammaSet_one _).mpr h⟩

/-! ### 1. Denominator Bounds and Chebyshev Shell Tail Estimates -/

private lemma sin_ge_sqrt_three_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.sqrt 3 / 2 ≤ Real.sin θ := by
  have hsub : Real.pi - θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hmono : Real.sin (Real.pi / 3) ≤ Real.sin (Real.pi - θ) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hsub.1, Real.pi_pos], hsub.2⟩ hsub.1
  rwa [Real.sin_pi_sub, Real.sin_pi_div_three] at hmono

private lemma norm_sq_unitCircle_denom_eq (c d : ℤ) (θ : ℝ) :
    ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (d : ℂ)‖ ^ 2 =
      (c : ℝ) ^ 2 + (d : ℝ) ^ 2 + 2 * (c : ℝ) * (d : ℝ) * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma norm_half_angle_denom_eq (c d : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ‖(c : ℂ) * Complex.exp (Complex.I * (θ : ℂ) / 2) +
        (d : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ =
      ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (d : ℂ)‖ := by
  rw [half_angle_denom_eq c d hθ, norm_mul, coe_unitCircleUHP hθ,
    show -Complex.I * (θ : ℂ) / 2 = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma natAbs_cast_eq_abs (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg, Nat.cast_succ]
    exact (abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).symm

/-- Chebyshev lower bound on the squared denominator norm along `[π/2, 2π/3]`: for any `c, d ∈ ℤ`
and `θ ∈ [π/2, 2π/3]`, `(3 / 4) * (max |c| |d|)^2 ≤ ‖c e^{iθ} + d‖^2`. -/
theorem three_fourths_max_sq_le_norm_sq_unitCircle_denom (c d : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (3 / 4 : ℝ) * ((max c.natAbs d.natAbs : ℕ) : ℝ) ^ 2 ≤
      ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (d : ℂ)‖ ^ 2 := by
  rw [norm_sq_unitCircle_denom_eq]
  have ⟨hcos_ge, _⟩ := cos_bounds_of_mem_Icc hθ
  have hcos_abs : |Real.cos θ| ≤ 1 / 2 := abs_le.mpr ⟨hcos_ge, by linarith⟩
  have hcd : -|(c : ℝ) * (d : ℝ)| ≤ 2 * (c : ℝ) * (d : ℝ) * Real.cos θ := by
    have hmul : |2 * (c : ℝ) * (d : ℝ) * Real.cos θ| ≤ |(c : ℝ) * (d : ℝ)| := by
      rw [show 2 * (c : ℝ) * (d : ℝ) * Real.cos θ =
          2 * ((c : ℝ) * (d : ℝ)) * Real.cos θ by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg ((c : ℝ) * (d : ℝ))]
    exact (abs_le.mp hmul).1
  rw [Nat.cast_max, natAbs_cast_eq_abs, natAbs_cast_eq_abs]
  have hquad : (3 / 4 : ℝ) * (max |(c : ℝ)| |(d : ℝ)|) ^ 2 ≤
      (c : ℝ) ^ 2 + (d : ℝ) ^ 2 - |(c : ℝ) * (d : ℝ)| := by
    rw [abs_mul, ← sq_abs (c : ℝ), ← sq_abs (d : ℝ)]
    rcases le_total |(c : ℝ)| |(d : ℝ)| with hle | hle
    · rw [max_eq_right hle]; nlinarith [sq_nonneg (|(c : ℝ)| - |(d : ℝ)| / 2)]
    · rw [max_eq_left hle]; nlinarith [sq_nonneg (|(d : ℝ)| - |(c : ℝ)| / 2)]
  linarith

/-- For coprime `(c, d)` with `5 ≤ c^2 + d^2` and `θ ∈ [π/2, 2π/3]`,
`3 ≤ ‖c e^{iθ} + d‖^2`. -/
theorem three_le_norm_sq_unitCircle_denom {c d : ℤ} (hcop : IsCoprime c d)
    (h5 : 5 ≤ c ^ 2 + d ^ 2) {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (3 : ℝ) ≤ ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (d : ℂ)‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ ((max c.natAbs d.natAbs : ℕ) : ℝ) := by
    exact_mod_cast (five_le_sq_add_sq_iff_two_le_max_natAbs hcop).mp h5
  nlinarith [three_fourths_max_sq_le_norm_sq_unitCircle_denom c d hθ]

/-- When `c * d < 0` and `5 ≤ c^2 + d^2`, `5 ≤ ‖c e^{iθ} + d‖^2` on `[π/2, 2π/3]`. -/
theorem five_le_norm_sq_unitCircle_denom_of_mul_neg {c d : ℤ} (h5 : 5 ≤ c ^ 2 + d ^ 2)
    (hneg : c * d < 0) {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (5 : ℝ) ≤ ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (d : ℂ)‖ ^ 2 := by
  rw [norm_sq_unitCircle_denom_eq]
  have hcos_le : Real.cos θ ≤ 0 := (cos_bounds_of_mem_Icc hθ).2
  have h5R : (5 : ℝ) ≤ (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by exact_mod_cast h5
  have hcdR : (c : ℝ) * (d : ℝ) ≤ 0 := by exact_mod_cast hneg.le
  nlinarith

private lemma exp_phase_tail_le {m : ℤ} (hm : m ≤ 0) {v : EisensteinSeries.gammaSet 1 1 0}
    (h5 : 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
        ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ))‖ ≤
      Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) := by
  have hIoo := mem_Ioo_zero_pi_of_mem_Icc hθ
  have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
  have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ))‖ =
      Real.exp (-2 * Real.pi * (m : ℝ) * (liftBottomRowSL v • unitCircleUHP θ).im) := by
    rw [Complex.norm_exp]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ) =
        ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
          (Complex.I * ((liftBottomRowSL v • unitCircleUHP θ : ℍ) : ℂ)) by push_cast; ring,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, mul_neg, neg_mul, sub_zero, UpperHalfPlane.coe_im]
  have him_eq : (liftBottomRowSL v • unitCircleUHP θ).im =
      Real.sin θ / ‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, im_unitCircleUHP hIoo, ModularGroup.denom_apply,
      liftBottomRowSL_one_zero, liftBottomRowSL_one_one, coe_unitCircleUHP hIoo,
      Complex.normSq_eq_norm_sq]
  rw [hnorm_exp, ← Real.exp_add, him_eq]
  apply Real.exp_le_exp.mpr
  have hinv_le : (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2)⁻¹ ≤
      (1 / 3 : ℝ) :=
    one_div (3 : ℝ) ▸ inv_anti₀ (by norm_num) (three_le_norm_sq_unitCircle_denom hcop h5 hθ)
  have hsqrt3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hfactor : (1039 / 1000 : ℝ) ≤ 2 * Real.sin θ *
      (1 - (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2)⁻¹) := by
    nlinarith [sin_ge_sqrt_three_div_two hθ]
  have hm_pi : (m : ℝ) * Real.pi ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm) Real.pi_pos.le
  rw [show 2 * Real.pi * (m : ℝ) * Real.sin θ + -2 * Real.pi * (m : ℝ) *
        (Real.sin θ / ‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2) =
      ((m : ℝ) * Real.pi) * (2 * Real.sin θ *
        (1 - (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2)⁻¹)) by ring,
    show (1039 / 1000 : ℝ) * (m : ℝ) * Real.pi = ((m : ℝ) * Real.pi) * (1039 / 1000 : ℝ) by ring]
  exact mul_le_mul_of_nonpos_left hfactor hm_pi

private def chebyshevNorm (v : EisensteinSeries.gammaSet 1 1 0) : ℕ :=
  max (v.val 0).natAbs (v.val 1).natAbs

private lemma coprime_chebyshev_props {v : EisensteinSeries.gammaSet 1 1 0} {N : ℕ}
    (hN : 2 ≤ N) (hv : chebyshevNorm v = N) :
    (v.val 0).natAbs ≠ (v.val 1).natAbs ∧ v.val 0 ≠ 0 ∧ v.val 1 ≠ 0 := by
  have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
  have hne : (v.val 0).natAbs ≠ (v.val 1).natAbs := by
    intro heq
    have hN_eq : (v.val 0).natAbs = N := by
      have hmax : max (v.val 0).natAbs (v.val 1).natAbs = N := hv
      rw [heq, max_self] at hmax; exact heq.trans hmax
    have hd0 : ((N : ℕ) : ℤ) ∣ v.val 0 := Int.natCast_dvd.mpr (by rw [hN_eq])
    have hd1 : ((N : ℕ) : ℤ) ∣ v.val 1 := Int.natCast_dvd.mpr (by rw [← heq, hN_eq])
    rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' hd0 hd1) with h1 | hm1 <;> omega
  refine ⟨hne, fun hc0 ↦ ?_, fun hd0 ↦ ?_⟩
  · have h1 : (v.val 1).natAbs = 1 := by
      rw [hc0, isCoprime_zero_left] at hcop
      rcases Int.isUnit_iff.mp hcop with h | h <;> simp [h]
    have hmax1 : max (v.val 0).natAbs (v.val 1).natAbs = 1 := by simp [hc0, h1]
    have : N = 1 := hv.symm.trans hmax1; omega
  · have h0 : (v.val 0).natAbs = 1 := by
      rw [hd0, isCoprime_zero_right] at hcop
      rcases Int.isUnit_iff.mp hcop with h | h <;> simp [h]
    have hmax1 : max (v.val 0).natAbs (v.val 1).natAbs = 1 := by simp [hd0, h0]
    have : N = 1 := hv.symm.trans hmax1; omega

private lemma chebyshevShell_finset_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ s : Finset (EisensteinSeries.gammaSet 1 1 0),
      (∀ v : EisensteinSeries.gammaSet 1 1 0, chebyshevNorm v = N → v ∈ s) ∧
      s.card ≤ 8 * (N - 1) := by
  classical
  let shell8 : ℕ → Finset (ℤ × ℤ) := fun u ↦
    {((N : ℤ), (u : ℤ)), ((N : ℤ), -(u : ℤ)), (-(N : ℤ), (u : ℤ)), (-(N : ℤ), -(u : ℤ)),
     ((u : ℤ), (N : ℤ)), ((u : ℤ), -(N : ℤ)), (-(u : ℤ), (N : ℤ)), (-(u : ℤ), -(N : ℤ))}
  let A : Finset (ℤ × ℤ) := (Finset.Icc (1 : ℕ) (N - 1)).biUnion shell8
  have hA_card : A.card ≤ 8 * (N - 1) := by
    calc A.card ≤ ∑ _u ∈ Finset.Icc (1 : ℕ) (N - 1), 8 := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ ?_)
          repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          exact le_rfl
      _ = (Finset.Icc (1 : ℕ) (N - 1)).card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 8 * (N - 1) := by rw [Nat.card_Icc]; omega
  let s : Finset (EisensteinSeries.gammaSet 1 1 0) :=
    A.attach.biUnion fun p ↦
      if h : IsCoprime p.val.1 p.val.2 then {mkGammaSetPair p.val.1 p.val.2 h} else ∅
  refine ⟨s, ?_, ?_⟩
  · intro v hv
    have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
    have hmemA : (v.val 0, v.val 1) ∈ A := by
      obtain ⟨_, hnz0, hnz1⟩ := coprime_chebyshev_props hN hv
      have hmax : max (v.val 0).natAbs (v.val 1).natAbs = N := hv
      rcases le_total (v.val 0).natAbs (v.val 1).natAbs with hle | hle
      · have hdN : (v.val 1).natAbs = N := by rwa [max_eq_right hle] at hmax
        refine Finset.mem_biUnion.mpr
          ⟨(v.val 0).natAbs, Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz0, by omega⟩, ?_⟩
        rcases Int.natAbs_eq (v.val 0) with hc | hc <;> rcases Int.natAbs_eq
            (v.val 1) with hd | hd <;>
          · rw [hc, hd, hdN]; simp [shell8]
      · have hcN : (v.val 0).natAbs = N := by rwa [max_eq_left hle] at hmax
        refine Finset.mem_biUnion.mpr
          ⟨(v.val 1).natAbs, Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz1, by omega⟩, ?_⟩
        rcases Int.natAbs_eq (v.val 0) with hc | hc <;> rcases Int.natAbs_eq
            (v.val 1) with hd | hd <;>
          · rw [hc, hd, hcN]; simp [shell8]
    refine Finset.mem_biUnion.mpr ⟨⟨(v.val 0, v.val 1), hmemA⟩, Finset.mem_attach _ _, ?_⟩
    simp only [hcop, ↓reduceDIte, Finset.mem_singleton]; ext i; fin_cases i <;> rfl
  · calc s.card ≤ ∑ p ∈ A.attach,
          (if h : IsCoprime p.val.1 p.val.2 then ({mkGammaSetPair p.val.1 p.val.2 h} : Finset _)
           else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ A.attach, 1 := Finset.sum_le_sum fun p _ ↦ by
            by_cases h : IsCoprime p.val.1 p.val.2 <;> simp [h]
      _ = A.card := by simp
      _ ≤ 8 * (N - 1) := hA_card

private lemma chebyshevShell_two_finset :
    ∃ sPos sNeg : Finset (EisensteinSeries.gammaSet 1 1 0),
      (∀ v : EisensteinSeries.gammaSet 1 1 0, chebyshevNorm v = 2 → v ∈ sPos ∪ sNeg) ∧
      (∀ v ∈ sPos, 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2) ∧
      (∀ v ∈ sNeg, 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 ∧ v.val 0 * v.val 1 < 0) ∧
      sPos.card ≤ 4 ∧ sNeg.card ≤ 4 := by
  classical
  let sPos : Finset (EisensteinSeries.gammaSet 1 1 0) :=
    {mkGammaSetPair 1 2 isCoprime_one_left,
     mkGammaSetPair (-1) (-2) isCoprime_one_left.neg_left.neg_right,
     mkGammaSetPair 2 1 isCoprime_one_right,
     mkGammaSetPair (-2) (-1) isCoprime_one_right.neg_left.neg_right}
  let sNeg : Finset (EisensteinSeries.gammaSet 1 1 0) :=
    {mkGammaSetPair 1 (-2) isCoprime_one_left.neg_right,
     mkGammaSetPair (-1) 2 isCoprime_one_left.neg_left,
     mkGammaSetPair 2 (-1) isCoprime_one_right.neg_right,
     mkGammaSetPair (-2) 1 isCoprime_one_right.neg_left}
  refine ⟨sPos, sNeg, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hne, hnz0, hnz1⟩ := coprime_chebyshev_props le_rfl hv
    have hmax : max (v.val 0).natAbs (v.val 1).natAbs = 2 := hv
    have hcases : (v.val 0 = 1 ∧ v.val 1 = 2) ∨ (v.val 0 = -1 ∧ v.val 1 = -2) ∨
        (v.val 0 = 2 ∧ v.val 1 = 1) ∨ (v.val 0 = -2 ∧ v.val 1 = -1) ∨
        (v.val 0 = 1 ∧ v.val 1 = -2) ∨ (v.val 0 = -1 ∧ v.val 1 = 2) ∨
        (v.val 0 = 2 ∧ v.val 1 = -1) ∨ (v.val 0 = -2 ∧ v.val 1 = 1) := by omega
    simp only [Finset.mem_union, sPos, sNeg, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ |
        ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      · simp only [Subtype.ext_iff, funext_iff, Fin.forall_fin_two, mkGammaSetPair,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, hd]
        decide
  · intro v hv; simp only [sPos, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num [mkGammaSetPair]
  · intro v hv; simp only [sNeg, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num [mkGammaSetPair]
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact le_rfl
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact le_rfl

private lemma tsum_subtype_le_finset_sum {α : Type*} {P : α → Prop}
    {f : α → ℝ} (hf_nonneg : ∀ a, 0 ≤ f a) {s : Finset α} (hs : ∀ a, P a → a ∈ s) :
    (∑' x : {a : α // P a}, f x.val) ≤ ∑ a ∈ s, f a := by
  classical
  let _ : Fintype {a : α // P a} := (s.finite_toSet.subset hs).fintype
  rw [tsum_fintype, show (∑ x : {a : α // P a}, f x.val) = ∑ a ∈ s.filter P, f a from
    Finset.sum_nbij (fun x ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨hs x.val x.property, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ ↦ hf_nonneg a

private lemma tsum_fiberwise_real {α β : Type*} {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a)
    (hf_summ : Summable f) (g : α → β)
    (houter : Summable fun b : β ↦ ∑' x : {a : α // g a = b}, f x.val) :
    (∑' a : α, f a) = ∑' b : β, ∑' x : {a : α // g a = b}, f x.val := by
  have hfib_nn : ∀ b : β, 0 ≤ ∑' x : {a : α // g a = b}, f x.val := fun _ ↦
    tsum_nonneg fun x ↦ hf_nn x.val
  have hfib : ∀ b : β,
      ENNReal.ofReal (∑' x : {a : α // g a = b}, f x.val) =
        ∑' x : (g ⁻¹' {b}), ENNReal.ofReal (f x.val) := fun b ↦
    ENNReal.ofReal_tsum_of_nonneg (fun x ↦ hf_nn x.val) (hf_summ.subtype _)
  have hnn : ENNReal.ofReal (∑' a : α, f a) =
      ENNReal.ofReal (∑' b : β, ∑' x : {a : α // g a = b}, f x.val) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf_nn hf_summ,
      ENNReal.ofReal_tsum_of_nonneg hfib_nn houter, tsum_congr hfib]
    exact (tsum_fiberwise (fun a ↦ ENNReal.ofReal (f a)) g).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nn) (tsum_nonneg hfib_nn)).mp hnn

private lemma hasSum_telescope {a : ℕ → ℝ} (ha_anti : ∀ n, a (n + 1) ≤ a n)
    (ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0)) :
    HasSum (fun n ↦ a n - a (n + 1)) (a 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (ha_anti n))]
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (a i - a (i + 1)) = a 0 - a N := fun N ↦ by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [hsum]; simpa using tendsto_const_nhds.sub ha_tendsto

private lemma hasSum_shift_ite {f : ℕ → ℝ} {L : ℝ} (K : ℕ) (hf : HasSum f L) :
    HasSum (fun N : ℕ ↦ if K ≤ N then f (N - K) else 0) L := by
  rw [← hasSum_nat_add_iff' K, Finset.sum_eq_zero (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
    by have := Finset.mem_range.mp hi; omega), sub_zero]
  exact hf.congr_fun fun n ↦ by simp [show K ≤ n + K by omega, show n + K - K = n by omega]

private noncomputable def tailTerm (r m : ℤ) (θ : ℝ) (v : EisensteinSeries.gammaSet 1 1 0) : ℝ :=
  if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then
    Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * ‖arcWeightedSummand (r + r) m v θ‖
  else 0

private lemma tailTerm_nonneg (r m : ℤ) (θ : ℝ) (v : EisensteinSeries.gammaSet 1 1 0) :
    0 ≤ tailTerm r m θ v := by
  dsimp only [tailTerm]; split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · exact le_rfl

private lemma zpow_neg_anti {r : ℤ} (hr : 0 ≤ r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-r) ≤ a ^ (-r) := by
  lift r to ℕ using hr
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos ha r) (pow_le_pow_left₀ ha.le hab r)

private lemma tailTerm_le {r m : ℤ} (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) {v : EisensteinSeries.gammaSet 1 1 0}
    (h5 : 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2) :
    tailTerm r m θ v ≤ Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) *
      (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2) ^ (-r) := by
  dsimp only [tailTerm, arcWeightedSummand]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h5 h), norm_div, norm_zpow,
    norm_half_angle_denom_eq _ _ (mem_Ioo_zero_pi_of_mem_Icc hθ), div_eq_mul_inv, ← mul_assoc,
    show (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ (r + r))⁻¹ =
        (‖(v.val 0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (v.val 1 : ℂ)‖ ^ 2) ^ (-r) by
      rw [show r + r = (2 : ℤ) * r by omega, zpow_mul, zpow_two, ← sq, zpow_neg]]
  exact mul_le_mul_of_nonneg_right (exp_phase_tail_le hm h5 hθ) (zpow_nonneg (sq_nonneg _) _)

private lemma tailShell_two_le {r m : ℤ} (hr : 0 ≤ r) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    (2 : ℝ)⁻¹ * ∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = 2},
        tailTerm r m θ v.val ≤
      Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) *
        ((2 : ℝ) * (3 : ℝ) ^ (-r) + (2 : ℝ) * (5 : ℝ) ^ (-r)) := by
  classical
  let E : ℝ := Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  obtain ⟨sPos, sNeg, hcov, hsPos5, hsNeg5, hsPos_c, hsNeg_c⟩ := chebyshevShell_two_finset
  have hsub := tsum_subtype_le_finset_sum (tailTerm_nonneg r m θ) hcov
  have hunion : (∑ v ∈ sPos ∪ sNeg, tailTerm r m θ v) ≤
      (∑ v ∈ sPos, tailTerm r m θ v) + (∑ v ∈ sNeg, tailTerm r m θ v) := by
    have h := Finset.sum_union_inter (s₁ := sPos) (s₂ := sNeg) (f := tailTerm r m θ)
    have hi : 0 ≤ ∑ v ∈ sPos ∩ sNeg, tailTerm r m θ v :=
      Finset.sum_nonneg fun v _ ↦ tailTerm_nonneg r m θ v
    linarith
  have hpos_sum : ∑ v ∈ sPos, tailTerm r m θ v ≤ (4 : ℝ) * (E * (3 : ℝ) ^ (-r)) := by
    calc ∑ v ∈ sPos, tailTerm r m θ v ≤ ∑ _v ∈ sPos, (E * (3 : ℝ) ^ (-r)) :=
          Finset.sum_le_sum fun v hv ↦ (tailTerm_le hm hθ (hsPos5 v hv)).trans
            (mul_le_mul_of_nonneg_left (zpow_neg_anti hr (by norm_num)
              (three_le_norm_sq_unitCircle_denom
                ((EisensteinSeries.mem_gammaSet_one v.val).mp v.property) (hsPos5 v hv) hθ)) hE)
      _ = (sPos.card : ℝ) * (E * (3 : ℝ) ^ (-r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsPos_c) (by positivity)
  have hneg_sum : ∑ v ∈ sNeg, tailTerm r m θ v ≤ (4 : ℝ) * (E * (5 : ℝ) ^ (-r)) := by
    calc ∑ v ∈ sNeg, tailTerm r m θ v ≤ ∑ _v ∈ sNeg, (E * (5 : ℝ) ^ (-r)) :=
          Finset.sum_le_sum fun v hv ↦ (tailTerm_le hm hθ (hsNeg5 v hv).1).trans
            (mul_le_mul_of_nonneg_left (zpow_neg_anti hr (by norm_num)
              (five_le_norm_sq_unitCircle_denom_of_mul_neg
                (hsNeg5 v hv).1 (hsNeg5 v hv).2 hθ)) hE)
      _ = (sNeg.card : ℝ) * (E * (5 : ℝ) ^ (-r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsNeg_c) (by positivity)
  linarith

private lemma tailShell_ge_three_le {r m : ℤ} (hr : 0 ≤ r) (hm : m ≤ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) {N : ℕ} (hN : 3 ≤ N) :
    (2 : ℝ)⁻¹ * ∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N},
        tailTerm r m θ v.val ≤
      Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) *
        ((4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-r)) := by
  classical
  let E : ℝ := Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  obtain ⟨s, hs_cov, hs_card⟩ := chebyshevShell_finset_bound N (by omega)
  let fN : EisensteinSeries.gammaSet 1 1 0 → ℝ := fun v ↦
    if chebyshevNorm v = N then tailTerm r m θ v else 0
  have hfN_nn : ∀ v, 0 ≤ fN v := fun v ↦ by dsimp only [fN]; split_ifs <;> simp [tailTerm_nonneg]
  have hsub : (∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N},
        tailTerm r m θ v.val) ≤ ∑ v ∈ s, fN v := by
    have h1 : (∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N},
          tailTerm r m θ v.val) =
        ∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N}, fN v.val :=
      tsum_congr fun v ↦ by simp [fN, v.property]
    rw [h1]; exact tsum_subtype_le_finset_sum hfN_nn hs_cov
  have hpos34 : (0 : ℝ) < (3 / 4 : ℝ) * (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hsum_le : ∑ v ∈ s, fN v ≤
      (8 * (N - 1 : ℕ) : ℝ) * (E * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-r)) := by
    calc ∑ v ∈ s, fN v ≤ ∑ _v ∈ s, (E * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-r)) :=
          Finset.sum_le_sum fun v _ ↦ by
            dsimp only [fN]; split_ifs with hcheb
            · have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
              have h5 : 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 := by
                rw [five_le_sq_add_sq_iff_two_le_max_natAbs hcop]; change 2 ≤ chebyshevNorm v; omega
              have h34 := three_fourths_max_sq_le_norm_sq_unitCircle_denom (v.val 0) (v.val 1) hθ
              rw [show max (v.val 0).natAbs (v.val 1).natAbs = N from hcheb] at h34
              exact (tailTerm_le hm hθ h5).trans
                (mul_le_mul_of_nonneg_left (zpow_neg_anti hr hpos34 h34) hE)
            · positivity
      _ = (s.card : ℝ) * (E * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs_card) (by positivity)
  linarith [hsub.trans hsum_le]

private lemma tail_shell_master_bound {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3))
    {M : ℕ → ℝ} (hM_summ : Summable M) (hM_nonneg : ∀ N, 0 ≤ M N)
    (hM_two : (2 : ℝ) * (3 : ℝ) ^ (-(k / 2)) + (2 : ℝ) * (5 : ℝ) ^ (-(k / 2)) ≤ M 2)
    (hM_ge : ∀ N, 3 ≤ N →
      (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-(k / 2)) ≤ M N) :
    |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ| ≤
      Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) * ∑' N : ℕ, M N := by
  have hIoo := mem_Ioo_zero_pi_of_mem_Icc hθ
  have hk3 : 3 ≤ k := by omega
  obtain ⟨r, rfl⟩ := heven
  have hr_div : (r + r) / 2 = r := by omega
  rw [hr_div] at hM_two hM_ge
  let E : ℝ := Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi)
  have hE_pos : 0 < E := Real.exp_pos _
  have hsumm_arc : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦
      if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then arcWeightedSummand (r + r) m v θ else 0 :=
    ((summable_norm_arcWeightedSummand hk3 ⟨r, rfl⟩ m hIoo).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun v ↦ by split_ifs <;> simp [norm_nonneg])).of_norm
  have hsumm_term : Summable (tailTerm r m θ) :=
    ((summable_norm_arcWeightedSummand hk3 ⟨r, rfl⟩ m hIoo).mul_left
      (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ))).of_nonneg_of_le
        (tailTerm_nonneg r m θ) fun v ↦ by
      dsimp only [tailTerm]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hstep1 : |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR (r + r) m θ| ≤
      (2 : ℝ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, tailTerm r m θ v := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre : |poincareArcR (r + r) m θ| ≤ (2 : ℝ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
        ‖if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then arcWeightedSummand (r + r) m v θ else 0‖ := by
      rw [poincareArcR_def]
      calc |(poincareArcRComplex (r + r) m θ).re| ≤ ‖poincareArcRComplex (r + r) m θ‖ :=
            Complex.abs_re_le_norm _
        _ = (2 : ℝ)⁻¹ * ‖∑' v : EisensteinSeries.gammaSet 1 1 0,
              if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then arcWeightedSummand (r + r) m v θ else 0‖ := by
            rw [poincareArcRComplex_def, norm_mul, norm_inv, Complex.norm_ofNat]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsumm_arc.norm) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hre
      (Real.exp_pos (2 * Real.pi * (m : ℝ) * Real.sin θ)).le
    calc Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * |poincareArcR (r + r) m θ|
        ≤ (2 : ℝ)⁻¹ * (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) *
            ∑' v : EisensteinSeries.gammaSet 1 1 0,
              ‖if 5 ≤ v.val 0 ^ 2 + v.val 1 ^ 2 then arcWeightedSummand (r + r) m v θ else 0‖) := by
          linarith
      _ = (2 : ℝ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, tailTerm r m θ v := by
          rw [← tsum_mul_left]; refine congrArg _ (tsum_congr fun v ↦ ?_)
          dsimp only [tailTerm]; split_ifs <;> simp
  let shellSum : ℕ → ℝ := fun N ↦
    (2 : ℝ)⁻¹ * ∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N},
      tailTerm r m θ v.val
  have hshell_bound : ∀ N : ℕ, shellSum N ≤ E * M N := fun N ↦ by
    dsimp only [shellSum]
    by_cases hN2 : 2 ≤ N
    · by_cases hNeq2 : N = 2
      · subst hNeq2
        exact (tailShell_two_le (by omega) hm hθ).trans (mul_le_mul_of_nonneg_left hM_two hE_pos.le)
      · exact (tailShell_ge_three_le (by omega) hm hθ (by omega)).trans
          (mul_le_mul_of_nonneg_left (hM_ge N (by omega)) hE_pos.le)
    · have hzero : ∀ v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v = N},
          tailTerm r m θ v.val = 0 := fun v ↦ by
        dsimp only [tailTerm]
        have hnot5 : ¬ (5 ≤ v.val.val 0 ^ 2 + v.val.val 1 ^ 2) := by
          rw [five_le_sq_add_sq_iff_two_le_max_natAbs
            ((EisensteinSeries.mem_gammaSet_one v.val.val).mp v.val.property)]
          change ¬ (2 ≤ chebyshevNorm v.val); rw [v.property]; exact hN2
        simp [hnot5]
      rw [tsum_congr hzero, tsum_zero, mul_zero]; exact mul_nonneg hE_pos.le (hM_nonneg N)
  have hsumm_shell : Summable shellSum :=
    (hM_summ.mul_left E).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by norm_num) (tsum_nonneg fun v ↦ tailTerm_nonneg r m θ v.val))
      hshell_bound
  have houter : Summable fun N : ℕ ↦
      ∑' v : {v : EisensteinSeries.gammaSet 1 1 0 // chebyshevNorm v =
          N}, tailTerm r m θ v.val := by
    simpa [shellSum] using hsumm_shell.mul_left (2 : ℝ)
  calc |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR (r + r) m θ|
      ≤ (2 : ℝ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, tailTerm r m θ v := hstep1
    _ = ∑' N : ℕ, shellSum N := by
        rw [tsum_fiberwise_real (tailTerm_nonneg r m θ) hsumm_term chebyshevNorm houter,
          ← tsum_mul_left]
    _ ≤ ∑' N : ℕ, E * M N := hsumm_shell.tsum_le_tsum hshell_bound (hM_summ.mul_left E)
    _ = E * ∑' N : ℕ, M N := tsum_mul_left

/-- Kala–Saha Chebyshev shell tail bound for even weights `10 ≤ k` and `m ≤ 0` on
`[π/2, 2π/3]`:
`|exp(2π m sin θ) * R_{k,m}(θ)| ≤ (359 / 1000) * exp((1039 / 1000) * m * π) / 2^(k/2)`. -/
theorem abs_exp_mul_poincareArcR_le {k m : ℤ} (heven : Even k) (hk : 10 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ| ≤
      (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) := by
  obtain ⟨r, rfl⟩ := heven
  have hr_div : (r + r) / 2 = r := by omega
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := zpow_pos two_pos r
  let a : ℕ → ℝ := fun n ↦ ((n + 3 : ℝ) ^ 8)⁻¹
  have ha_anti : ∀ n, a (n + 1) ≤ a n := fun n ↦
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 8)
  have htel : HasSum (fun n ↦ a n - a (n + 1)) (((3 : ℝ) ^ 8)⁻¹) := by
    simpa [a] using hasSum_telescope ha_anti (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)))
  let C : ℝ := (4 : ℝ) * (8 / 3 : ℝ) ^ (5 : ℕ) * (1 / 8 : ℝ)
  let M : ℕ → ℝ := fun N ↦
    ((2 : ℝ) ^ r)⁻¹ *
      (if N = 2 then (2 : ℝ) * (2 / 3 : ℝ) ^ (5 : ℕ) + (2 : ℝ) * (2 / 5 : ℝ) ^ (5 : ℕ)
       else if N = 3 then (8 : ℝ) * (8 / 27 : ℝ) ^ (5 : ℕ)
       else if 4 ≤ N then C * (a (N - 4) - a (N - 4 + 1))
       else 0)
  have hM_nn : ∀ N, 0 ≤ M N := fun N ↦ by
    dsimp only [M]; refine mul_nonneg (inv_nonneg.mpr h2r_pos.le) ?_
    split_ifs
    · positivity
    · positivity
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (ha_anti _))
    · exact le_rfl
  have hM_hasSum : HasSum M (((2 : ℝ) ^ r)⁻¹ *
      ((2 : ℝ) * (2 / 3 : ℝ) ^ (5 : ℕ) + (2 : ℝ) * (2 / 5 : ℝ) ^ (5 : ℕ) +
        (8 : ℝ) * (8 / 27 : ℝ) ^ (5 : ℕ) + C * ((3 : ℝ) ^ 8)⁻¹)) := by
    have h2 := hasSum_ite_eq 2 ((2 : ℝ) * (2 / 3 : ℝ) ^ (5 : ℕ) + (2 : ℝ) * (2 / 5 : ℝ) ^ (5 : ℕ))
    have h3 := hasSum_ite_eq 3 ((8 : ℝ) * (8 / 27 : ℝ) ^ (5 : ℕ))
    refine (((h2.add h3).add (hasSum_shift_ite 4 (htel.mul_left C))).mul_left
      ((2 : ℝ) ^ r)⁻¹).congr_fun fun N ↦ ?_
    dsimp only [M]; congr 1
    by_cases h2' : N = 2; · subst h2'; simp
    · by_cases h3' : N = 3; · subst h3'; simp
      · by_cases h4' : 4 ≤ N <;> simp [h2', h3', h4']
  have hr_pow : ∀ {x : ℝ}, 0 < x → x ≤ 1 → x ^ r ≤ x ^ (5 : ℕ) := fun {x} hx hx1 ↦ by
    lift r to ℕ using (by omega : 0 ≤ r); rw [zpow_natCast]
    exact pow_le_pow_of_le_one hx.le hx1 (by omega)
  have hfactor : ∀ {x : ℝ}, x ^ (-r) = ((2 : ℝ) ^ r)⁻¹ * (2 * x⁻¹) ^ r := fun {x} ↦ by
    rw [mul_zpow, ← mul_assoc, inv_mul_cancel₀ h2r_pos.ne', one_mul, inv_zpow, zpow_neg]
  have hM_two : (2 : ℝ) * (3 : ℝ) ^ (-((r + r) / 2)) + (2 : ℝ) * (5 : ℝ) ^ (-((r + r) / 2)) ≤
      M 2 := by
    rw [hr_div]; dsimp only [M]; simp only [↓reduceIte]
    rw [hfactor (x := 3), hfactor (x := 5), show (2 : ℝ) * (3 : ℝ)⁻¹ = 2 / 3 by norm_num,
      show (2 : ℝ) * (5 : ℝ)⁻¹ = 2 / 5 by norm_num]
    nlinarith [inv_nonneg.mpr h2r_pos.le,
      hr_pow (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num),
      hr_pow (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)]
  have hM_ge : ∀ N, 3 ≤ N →
      (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-((r + r) / 2)) ≤ M N := by
    intro N hN3; rw [hr_div]
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have h83 : (2 : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2)⁻¹ = (8 / 3 : ℝ) / (N : ℝ) ^ 2 := by
      field_simp [show (N : ℝ) ≠ 0 by linarith]; ring
    have hpow_le : ((8 / 3 : ℝ) / (N : ℝ) ^ 2) ^ r ≤ ((8 / 3 : ℝ) / (N : ℝ) ^ 2) ^ (5 : ℕ) :=
      hr_pow (by positivity) (by rw [div_le_one (by positivity)]; nlinarith)
    have hinv_nn : 0 ≤ ((2 : ℝ) ^ r)⁻¹ := inv_nonneg.mpr h2r_pos.le
    rw [hfactor, h83]
    by_cases hNeq3 : N = 3
    · subst hNeq3; dsimp only [M]; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [show (8 / 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 2 = 8 / 27 by norm_num] at hpow_le ⊢
      nlinarith [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
    · have hN4 : 4 ≤ N := by omega
      have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      dsimp only [M]; simp only [show N ≠ 2 by omega, hNeq3, hN4, ↓reduceIte]
      have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have htel_ineq : ((N : ℝ) - 1) / (N : ℝ) ^ 10 ≤
          (1 / 8 : ℝ) * (a (N - 4) - a (N - 4 + 1)) := by
        have ha1 : a (N - 4) = (((N : ℝ) - 1) ^ 8)⁻¹ := by
          dsimp only [a]; congr 2; rw [Nat.cast_sub hN4]; push_cast; ring
        have ha2 : a (N - 4 + 1) = ((N : ℝ) ^ 8)⁻¹ := by
          dsimp only [a]; congr 2; rw [Nat.cast_add, Nat.cast_sub hN4]; push_cast; ring
        rw [ha1, ha2]
        have hpoly : 0 ≤ (((N : ℝ) ^ 8 - ((N : ℝ) - 1) ^ 8) * (N : ℝ) ^ 2 -
            (8 : ℝ) * ((N : ℝ) - 1) ^ 9) := by
          set u : ℝ := (N : ℝ) - 1
          have hu : 0 ≤ u := by linarith
          rw [show (N : ℝ) = u + 1 by ring]; ring_nf; positivity
        have hsub_eq : (1 / 8 : ℝ) * ((((N : ℝ) - 1) ^ 8)⁻¹ - ((N : ℝ) ^ 8)⁻¹) -
              ((N : ℝ) - 1) / (N : ℝ) ^ 10 =
            (((N : ℝ) ^ 8 - ((N : ℝ) - 1) ^ 8) * (N : ℝ) ^ 2 -
              (8 : ℝ) * ((N : ℝ) - 1) ^ 9) / ((8 : ℝ) * ((N : ℝ) - 1) ^ 8 * (N : ℝ) ^ 10) := by
          field_simp [show (N : ℝ) - 1 ≠ 0 by linarith, show (N : ℝ) ≠ 0 by linarith]
        have hden_pos : (0 : ℝ) < (8 : ℝ) * ((N : ℝ) - 1) ^ 8 * (N : ℝ) ^ 10 :=
          mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 8)) (pow_pos (by linarith) 10)
        linarith [show 0 ≤ (1 / 8 : ℝ) * ((((N : ℝ) - 1) ^ 8)⁻¹ - ((N : ℝ) ^ 8)⁻¹) -
          ((N : ℝ) - 1) / (N : ℝ) ^ 10 from hsub_eq ▸ div_nonneg hpoly hden_pos.le]
      calc (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * (((2 : ℝ) ^ r)⁻¹ * ((8 / 3 : ℝ) / (N : ℝ) ^ 2) ^ r)
          ≤ (4 : ℝ) * ((N - 1 : ℕ) : ℝ) *
              (((2 : ℝ) ^ r)⁻¹ * ((8 / 3 : ℝ) / (N : ℝ) ^ 2) ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hinv_nn) (by positivity)
        _ = ((2 : ℝ) ^ r)⁻¹ *
              ((4 : ℝ) * (8 / 3 : ℝ) ^ (5 : ℕ) * (((N : ℝ) - 1) / (N : ℝ) ^ 10)) := by
            rw [hNm1, div_pow, ← pow_mul]; ring
        _ ≤ ((2 : ℝ) ^ r)⁻¹ * (C * (a (N - 4) - a (N - 4 + 1))) := by
            dsimp only [C]
            linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htel_ineq
              (by positivity : 0 ≤ (4 : ℝ) * (8 / 3 : ℝ) ^ (5 : ℕ))) hinv_nn]
  have hmaster := tail_shell_master_bound ⟨r, rfl⟩ (by omega) hm hθ hM_hasSum.summable
    hM_nn hM_two hM_ge
  rw [hM_hasSum.tsum_eq] at hmaster
  have hnum_le : (2 : ℝ) * (2 / 3 : ℝ) ^ (5 : ℕ) + (2 : ℝ) * (2 / 5 : ℝ) ^ (5 : ℕ) +
      (8 : ℝ) * (8 / 27 : ℝ) ^ (5 : ℕ) + C * ((3 : ℝ) ^ 8)⁻¹ ≤ 359 / 1000 := by
    dsimp only [C]; norm_num
  rw [hr_div]
  calc |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR (r + r) m θ|
      ≤ Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) * (((2 : ℝ) ^ r)⁻¹ * (359 / 1000 : ℝ)) :=
        hmaster.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr h2r_pos.le)) (Real.exp_pos _).le)
    _ = (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) / (2 : ℝ) ^ r := by
        rw [div_eq_mul_inv]; ring

/-- Kala–Saha Chebyshev shell tail bound for all even weights `4 ≤ k` and `m ≤ 0` on
`[π/2, 2π/3]`:
`|exp(2π m sin θ) * R_{k,m}(θ)| ≤ (9 / 10) * exp((1039 / 1000) * m * π)`. -/
theorem abs_exp_mul_poincareArcR_le_four {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ| ≤
      (9 / 10 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) := by
  obtain ⟨r, rfl⟩ := heven
  have hr_div : (r + r) / 2 = r := by omega
  let b : ℕ → ℝ := fun n ↦ ((n + 2 : ℝ) * (n + 3 : ℝ))⁻¹
  have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n ↦ inv_anti₀ (by positivity) (by push_cast; nlinarith)
  have htel : HasSum (fun n ↦ b n - b (n + 1)) (1 / 6 : ℝ) := by
    rw [show (1 / 6 : ℝ) = b 0 by dsimp only [b]; norm_num]
    exact hasSum_telescope hb_anti (tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)))
  let C : ℝ := (4 : ℝ) * (16 / 9 : ℝ) * (1 / 2 : ℝ)
  let M : ℕ → ℝ := fun N ↦
    if N = 2 then (68 / 225 : ℝ) else if 3 ≤ N then C * (b (N - 3) - b (N - 3 + 1)) else 0
  have hM_nn : ∀ N, 0 ≤ M N := fun N ↦ by
    dsimp only [M]; split_ifs
    · norm_num
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hb_anti _))
    · exact le_rfl
  have hM_hasSum : HasSum M ((68 / 225 : ℝ) + C * (1 / 6 : ℝ)) := by
    refine ((hasSum_ite_eq 2 (68 / 225 : ℝ)).add (hasSum_shift_ite 3 (htel.mul_left C))).congr_fun
      fun N ↦ ?_
    dsimp only [M]; by_cases h2 : N = 2; · subst h2; simp
    · by_cases h3 : 3 ≤ N <;> simp [h2, h3]
  have hzpow_le : ∀ {x : ℝ}, 1 ≤ x → x ^ (-r) ≤ x ^ (-(2 : ℤ)) := fun hx ↦
    zpow_le_zpow_right₀ hx (by omega)
  have hM_two : (2 : ℝ) * (3 : ℝ) ^ (-((r + r) / 2)) + (2 : ℝ) * (5 : ℝ) ^ (-((r + r) / 2)) ≤
      M 2 := by
    rw [hr_div]; dsimp only [M]; simp only [↓reduceIte]
    have h3 : (3 : ℝ) ^ (-r) ≤ 1 / 9 := by
      simpa [show (3 : ℝ) ^ (-(2 : ℤ)) = 1 / 9 by norm_num] using hzpow_le (x := 3) (by norm_num)
    have h5 : (5 : ℝ) ^ (-r) ≤ 1 / 25 := by
      simpa [show (5 : ℝ) ^ (-(2 : ℤ)) = 1 / 25 by norm_num] using hzpow_le (x := 5) (by norm_num)
    linarith
  have hM_ge : ∀ N, 3 ≤ N →
      (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-((r + r) / 2)) ≤ M N := by
    intro N hN3; rw [hr_div]; dsimp only [M]; simp only [show N ≠ 2 by omega, hN3, ↓reduceIte]
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have htel_ineq : ((N : ℝ) - 1) / (N : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (b (N - 3) - b (N - 3 + 1)) := by
      have hb1 : b (N - 3) = (((N : ℝ) - 1) * (N : ℝ))⁻¹ := by
        dsimp only [b]; congr 1; rw [Nat.cast_sub hN3]; push_cast; ring
      have hb2 : b (N - 3 + 1) = ((N : ℝ) * ((N : ℝ) + 1))⁻¹ := by
        dsimp only [b]; congr 1; rw [Nat.cast_add, Nat.cast_sub hN3]; push_cast; ring
      rw [hb1, hb2]
      have halg : (1 / 2 : ℝ) * ((((N : ℝ) - 1) * (N : ℝ))⁻¹ - ((N : ℝ) * ((N : ℝ) + 1))⁻¹) -
            ((N : ℝ) - 1) / (N : ℝ) ^ 4 =
          ((N : ℝ) ^ 3 - ((N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1)) /
            (((N : ℝ) - 1) * (N : ℝ) ^ 4 * ((N : ℝ) + 1)) := by
        field_simp [show (N : ℝ) - 1 ≠ 0 by linarith, show (N : ℝ) ≠ 0 by linarith,
          show (N : ℝ) + 1 ≠ 0 by linarith]; ring
      have hden_pos : (0 : ℝ) < ((N : ℝ) - 1) * (N : ℝ) ^ 4 * ((N : ℝ) + 1) :=
        mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 4)) (by linarith)
      linarith [show 0 ≤ (1 / 2 : ℝ) * ((((N : ℝ) - 1) * (N : ℝ))⁻¹ -
        ((N : ℝ) * ((N : ℝ) + 1))⁻¹) - ((N : ℝ) - 1) / (N : ℝ) ^ 4 from
        halg ▸ div_nonneg (by nlinarith) hden_pos.le]
    calc (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-r)
        ≤ (4 : ℝ) * ((N - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) ^ (-(2 : ℤ)) :=
          mul_le_mul_of_nonneg_left (hzpow_le (by nlinarith)) (by positivity)
      _ = (4 : ℝ) * (16 / 9 : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 4) := by
          rw [hNm1, zpow_neg, zpow_two, ← sq, mul_pow, ← pow_mul]; ring
      _ ≤ C * (b (N - 3) - b (N - 3 + 1)) := by
          dsimp only [C]; linarith [mul_le_mul_of_nonneg_left htel_ineq
            (by norm_num : (0 : ℝ) ≤ (4 : ℝ) * (16 / 9 : ℝ))]
  have hmaster := tail_shell_master_bound ⟨r, rfl⟩ (by omega) hm hθ hM_hasSum.summable
    hM_nn hM_two hM_ge
  rw [hM_hasSum.tsum_eq] at hmaster
  have hnum_le : (68 / 225 : ℝ) + C * (1 / 6 : ℝ) ≤ 9 / 10 := by dsimp only [C]; norm_num
  calc |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR (r + r) m θ|
      ≤ Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) * (9 / 10 : ℝ) :=
        hmaster.trans (mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le)
    _ = (9 / 10 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) := by ring

private lemma abs_poincareArcT_tri {k m : ℤ} (heven : Even k) (hk : 0 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |poincareArcT k m θ| ≤
      poincareArcP k m θ + Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) +
        |Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ| := by
  rw [poincareArcT_def]
  have h1 : |(-1 : ℝ) ^ m * poincareArcP k m θ| = poincareArcP k m θ := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (poincareArcP_pos hθ)]
  have h2 : |(-1 : ℝ) ^ m * poincareArcQ k m θ| ≤
      Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact abs_poincareArcQ_le_zpow heven hk hm hθ
  linarith [abs_add_le ((-1 : ℝ) ^ m * poincareArcP k m θ + (-1 : ℝ) ^ m * poincareArcQ k m θ)
      (Real.exp (2 * Real.pi * (m : ℝ) * Real.sin θ) * poincareArcR k m θ),
    abs_add_le ((-1 : ℝ) ^ m * poincareArcP k m θ) ((-1 : ℝ) ^ m * poincareArcQ k m θ)]

/-- Explicit triangle-inequality upper bound on `|poincareArcT k m θ|` for even weight `10 ≤ k`
and `m ≤ 0` on `[π/2, 2π/3]`. -/
theorem abs_poincareArcT_le_of_ten_le {k m : ℤ} (heven : Even k) (hk : 10 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |poincareArcT k m θ| ≤
      poincareArcP k m θ + Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) +
        (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) /
          (2 : ℝ) ^ (k / 2) := by
  linarith [abs_poincareArcT_tri heven (by omega) hm hθ,
    abs_exp_mul_poincareArcR_le heven hk hm hθ]

/-- Uniform error dominance `|T_{k,m}(θ)| < 2` on `[π/2, 2π/3]` for even weight `4 ≤ k`, `m ≤ 0`,
and either `m ≤ -1` or `10 ≤ k`, enabling Rankin's sign-alternation localization of zeros. -/
theorem abs_poincareArcT_lt_two {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :
    |poincareArcT k m θ| < 2 := by
  have hP : poincareArcP k m θ ≤ 1 := poincareArcP_le_one (by omega) hm hθ
  rcases hkm with hm1 | hk10
  · have htri := abs_poincareArcT_tri heven (by omega) hm hθ
    have hR := abs_exp_mul_poincareArcR_le_four heven hk hm hθ
    have hm1R : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hexp_m : Real.exp ((m : ℝ) * Real.pi) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_mR : Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_neg3 : Real.exp (-3 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg]
      have h4lt : (4 : ℝ) < Real.exp 3 := by
        linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
      exact (inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)).mpr (by linarith)
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (k / 2) :=
      (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num) ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hQ : Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) ≤ Real.exp (-3) / 4 :=
      (div_le_div_of_nonneg_right hexp_m (by positivity)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h2pow)
    linarith
  · have hbound := abs_poincareArcT_le_of_ten_le heven hk10 hm hθ
    have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
    have hexp_m : Real.exp ((m : ℝ) * Real.pi) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm' Real.pi_pos.le)
    have hexp_mR : Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have h2pow : (32 : ℝ) ≤ (2 : ℝ) ^ (k / 2) :=
      (show (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) by norm_num) ▸
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hQ : Real.exp ((m : ℝ) * Real.pi) / (2 : ℝ) ^ (k / 2) ≤ 1 / 32 :=
      (div_le_div_of_nonneg_right hexp_m (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) h2pow)
    have hR : (359 / 1000 : ℝ) * Real.exp ((1039 / 1000 : ℝ) * (m : ℝ) * Real.pi) /
          (2 : ℝ) ^ (k / 2) ≤ (359 / 1000 : ℝ) / 32 :=
      (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pow)
    linarith

end PaperLib.ModularForm
