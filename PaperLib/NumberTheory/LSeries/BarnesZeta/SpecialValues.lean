module

public import PaperLib.NumberTheory.LSeries.BarnesZeta.Basic
public import PaperLib.NumberTheory.Bernoulli.Norlund
public import PaperLib.NumberTheory.BernoulliPolynomial.DoubleBernoulli
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import PaperLib.NumberTheory.LSeries.LerchZeta

import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Values, Reflections, Derivatives, and Hurwitz Reductions of Barnes Zeta Functions

This module establishes special-value evaluations at nonpositive integers, general reflection
identities, Hurwitz zeta comparisons, derivative formulas, multichoose Dirichlet series, finite
Hurwitz zeta expansions, scaling homogeneity, and two-dimensional Mellin, double-Bernoulli, and
sublattice identities for `BarnesZeta.barnesZeta`.

## Main declarations

- `PaperLib.BarnesZeta.barnesZeta_neg_nat`, `barnesZeta_zero`, `barnesZeta_neg_nat_sumElim_neg`:
  closed-form values of `BarnesZeta.barnesZeta` at nonpositive integers.
- `PaperLib.BarnesZeta.barnesZeta_neg_nat_reflection`, `barnesZeta_zero_odd_reflection`,
  `barnesZeta_zero_odd_midpoint`, `barnesZeta_neg_nat_reflection_ones`,
  `barnesZeta_zero_odd_reflection_ones`, `barnesZeta_zero_odd_midpoint_ones`: reflection identities
  and odd-dimensional midpoint vanishing at `s = 0`.
- `PaperLib.BarnesZeta.barnesZeta_finOne_one_eq_hurwitzZeta`, `deriv_barnesZeta_finOne_one_zero`,
  `deriv_barnesZeta_finOne_one_zero_half`, `deriv_barnesZeta_finOne_one_zero_one`,
  `deriv_barnesZeta_reversal`, `deriv_barnesZeta_reversal_zero`, `deriv_barnesZeta_optionElim_sub`,
  `deriv_barnesZeta_optionElim_sub_zero`: 1D Hurwitz comparison and derivative identities.
- `PaperLib.BarnesZeta.barnesZeta_ones_eq_tsum_multichoose`,
  `barnesZeta_unit_eq_sum_complexHurwitzZeta`, `barnesZeta_unit_eq_sum_hurwitzZeta`: multichoose
  Dirichlet series and finite Hurwitz reductions of unit-weight Barnes zeta functions.
- `PaperLib.BarnesZeta.eval_weightedNorlundBernoulli_finTwo`, `barnesZeta_finTwo_neg_nat`,
  `barnesZeta_finTwo_neg_one`, `barnesZeta_finTwo_neg_one_closed`, `barnesZeta_finTwo_swap`,
  `barnesZeta_finTwo_eq_mellin_of_two_lt_re`, `barnesZeta_finTwo_eq_integral_exp_of_two_lt_re`,
  `barnesZeta_finTwo_eq_tsum_of_two_lt_re`, `barnesZeta_finTwo_eq_iterated_tsum_of_two_lt_re`,
  `barnesZeta_smul`, `barnesZeta_finTwo_smul`, `barnesZeta_finTwo_eq_sum_mod`,
  `hasDerivAt_ofReal_cpow_neg`, `differentiableAt_lerchZeta_zero`,
  `lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta`, `hasDerivAt_barnesLerchSum`,
  `barnesZeta_finTwo_nat_eq_sum_lerchZeta`, `deriv_barnesZeta_finTwo_nat_eq_sum_lerchZeta`,
  `barnesZeta_finTwo_nat_eq_sum_hurwitzZeta`, `barnesZeta_finTwo_one_one_one`,
  `deriv_barnesZeta_finTwo_one_one_one`, `barnesZeta_finTwo_one_two_two_add_three_two_two`:
  scaling homogeneity, 2D Mellin/double-Bernoulli identities, and Lerch/Hurwitz reductions.

## References

- S. N. M. Ruijsenaars, "On Barnes' Multiple Zeta and Gamma Functions", *Advances in Mathematics*
  156 (2000), 107–132, DOI:10.1006/aima.2000.1946.
- B. C. Berndt, "On the Hurwitz zeta-function", *Rocky Mountain Journal of Mathematics* 2 (1972),
  151–158, DOI:10.1216/rmj-1972-2-1-151.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press (1999),
  DOI:10.1017/cbo9781107325937.
- H. M. Srivastava and J. Choi, *Series Associated with the Zeta and Related Functions*, Springer
  (2001), DOI:10.1007/978-94-015-9672-5.
* J. S. Dowker, *A note on the functional determinant of higher-derivative scalar fields on
  sphere products*, arXiv:2310.12027 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral BarnesZeta
open scoped Topology BigOperators Nat PowerSeries

namespace PaperLib.BarnesZeta

/-! ### 1. Special values at nonpositive integers and zero -/

private noncomputable def truncPoly (N : ℕ) (f : ℂ⟦X⟧) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, Polynomial.C (PowerSeries.coeff n f) * Polynomial.X ^ n

private lemma coeff_truncPoly_of_lt {N k : ℕ} (hk : k < N) (f : ℂ⟦X⟧) :
    (truncPoly N f).coeff k = PowerSeries.coeff k f := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro n _ hnk; simp [Ne.symm hnk]
  · intro hkN; exact absurd (Finset.mem_range.mpr hk) hkN

private lemma coeff_mul_eq_of_lt {N : ℕ} {p₁ p₂ : Polynomial ℂ} {f₁ f₂ : ℂ⟦X⟧}
    (h₁ : ∀ k < N, p₁.coeff k = PowerSeries.coeff k f₁)
    (h₂ : ∀ k < N, p₂.coeff k = PowerSeries.coeff k f₂) :
    ∀ k < N, (p₁ * p₂).coeff k = PowerSeries.coeff k (f₁ * f₂) := by
  intro k hk; rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have := Finset.mem_antidiagonal.mp huv
  rw [h₁ uv.1 (by omega), h₂ uv.2 (by omega)]

private lemma coeff_prod_eq_of_lt {κ : Type*} (N : ℕ) (s : Finset κ)
    (p : κ → Polynomial ℂ) (f : κ → ℂ⟦X⟧)
    (h : ∀ i ∈ s, ∀ k < N, (p i).coeff k = PowerSeries.coeff k (f i)) :
    ∀ k < N, (∏ i ∈ s, p i).coeff k = PowerSeries.coeff k (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_eq_of_lt (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma norm_prod_sub_prod_le {κ : Type*} (s : Finset κ) (f g : κ → ℂ)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * M ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_t : ∀ i ∈ t, ‖f i‖ ≤ M := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hf_t (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hpf : ‖∏ i ∈ t, f i‖ ≤ M ^ t.card := (norm_prod _ _).le.trans <|
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf_t).trans_eq (by rw [Finset.prod_const])
    have ha_f := hfg a (Finset.mem_insert_self a t)
    have ha_g := hg a (Finset.mem_insert_self a t)
    have hpow : M ^ t.card ≤ M ^ (t.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) t.card) hM
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ‖f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i‖
        = ‖(f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)‖ := by congr 1; ring
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ t, f i‖ + ‖g a‖ * ‖∏ i ∈ t, f i - ∏ i ∈ t, g i‖ :=
          (norm_add_le _ _).trans_eq (by simp_rw [norm_mul])
      _ ≤ ε * M ^ t.card + M * ((t.card : ℝ) * M ^ t.card * ε) := by gcongr
      _ ≤ ε * M ^ (t.card + 1) + (t.card : ℝ) * M ^ (t.card + 1) * ε := by
          have : M * ((t.card : ℝ) * M ^ t.card * ε) =
              (t.card : ℝ) * M ^ (t.card + 1) * ε := by rw [pow_succ]; ring
          linarith [mul_le_mul_of_nonneg_right hpow hε]
      _ = ((t.card + 1 : ℕ) : ℝ) * M ^ (t.card + 1) * ε := by push_cast; ring

private lemma norm_eval_le_of_coeff_eq_zero {N : ℕ} (p : Polynomial ℂ)
    (hp : ∀ k < N, p.coeff k = 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖p.eval w‖ ≤ (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) * ‖w‖ ^ N := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_pow]
  rcases lt_or_ge k N with hk | hk
  · simp [hp k hk]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw hk) (norm_nonneg _)

private lemma norm_prod_one_sub_exp_ge {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ r₀ < 2 * barnesKeyholeRadius ω ∧
      0 < (∏ i : ι, |ω i| / 2) ∧ ∀ z : ℂ, ‖z‖ ≤ r₀ →
        (∏ i : ι, |ω i| / 2) * ‖z‖ ^ Fintype.card ι ≤
          ‖∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * z))‖ := by
  let S := ∑ i : ι, |ω i| + 1
  have hS_pos : 0 < S :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)) zero_lt_one
  let r₀ : ℝ := min (1 / (2 * S)) (barnesKeyholeRadius ω)
  refine ⟨r₀, lt_min (by positivity) (barnesKeyholeRadius_pos ω),
    le_trans (min_le_left _ _) (div_le_one_of_le₀
      (by linarith [Fintype.sum_nonneg fun i ↦ abs_nonneg (ω i)]) (by positivity)),
    lt_of_le_of_lt (min_le_right _ _) (lt_two_mul_self (barnesKeyholeRadius_pos ω)),
    Finset.prod_pos fun i _ ↦ half_pos (abs_pos.mpr (hω i)), fun z hz ↦ ?_⟩
  have hfac : ∀ i : ι, |ω i| / 2 * ‖z‖ ≤ ‖1 - Complex.exp (-(ω i : ℂ) * z)‖ := fun i ↦ by
    set w := -(ω i : ℂ) * z
    have hwn : ‖w‖ = |ω i| * ‖z‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hω_le : |ω i| ≤ S := le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j))
      (Finset.mem_univ i)) (by dsimp [S]; linarith)
    have hw_half : ‖w‖ ≤ 1 / 2 := by
      rw [hwn]; calc |ω i| * ‖z‖ ≤ S * r₀ := mul_le_mul hω_le hz (norm_nonneg z) hS_pos.le
        _ ≤ S * (1 / (2 * S)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hS_pos.le
        _ = 1 / 2 := by field_simp [hS_pos.ne']
    have hquad := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖w‖ ≤ 1)
    have htri : ‖w‖ ≤ ‖1 - Complex.exp w‖ + ‖Complex.exp w - 1 - w‖ := by
      calc ‖w‖ = ‖(Complex.exp w - 1) - (Complex.exp w - 1 - w)‖ := by congr 1; ring
        _ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := norm_sub_le _ _
        _ = ‖1 - Complex.exp w‖ + ‖Complex.exp w - 1 - w‖ := by rw [norm_sub_rev]
    have hsq : ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ := by nlinarith [norm_nonneg w]
    linarith [hwn]
  rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib, norm_prod]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ mul_nonneg (half_pos (abs_pos.mpr (hω i))).le (norm_nonneg z)) fun i _ ↦ hfac i

private lemma barnesKernel_taylor_error {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (a : ℂ) (m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 2 * barnesKeyholeRadius ω ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r₀ →
        ‖barnesKernel ω a z -
            (∏ i : ι, (ω i : ℂ))⁻¹ * (z ^ Fintype.card ι)⁻¹ *
              (truncPoly (2 * Fintype.card ι + m + 1)
                (PaperLib.PowerSeries.norlundBernoulliSeries a
                  (fun i ↦ (ω i : ℂ)))).eval (-z)‖ ≤
          C * ‖z‖ ^ (m + 1) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le_one, hr₀_lt, hprod_pos, hden_ge⟩ := norm_prod_one_sub_exp_ge hω
  let d : ℕ := Fintype.card ι; let N : ℕ := 2 * d + m + 1
  let ωC : ι → ℂ := fun i ↦ (ω i : ℂ); let D₁ : ℂ := ∏ i : ι, ωC i
  have hD₁_ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω i)
  let G : ℂ⟦X⟧ := PaperLib.PowerSeries.norlundBernoulliSeries a ωC
  let pG : Polynomial ℂ := truncPoly N G
  let pQ : ι → Polynomial ℂ := fun i ↦
    truncPoly N (PowerSeries.rescale (ωC i) (PowerSeries.exp ℂ)) - 1
  let pA : Polynomial ℂ := truncPoly N (PowerSeries.rescale a (PowerSeries.exp ℂ))
  let pErr : Polynomial ℂ := pG * (∏ i : ι, pQ i) - Polynomial.C D₁ * Polynomial.X ^ d * pA
  have hpErr_zero : ∀ k < N, pErr.coeff k = 0 := fun k hk ↦ by
    have hpC : ∀ j < N, (Polynomial.C D₁ * Polynomial.X ^ d).coeff j =
        PowerSeries.coeff j (PowerSeries.C D₁ * PowerSeries.X ^ d) := fun j _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
    have hLHS := coeff_mul_eq_of_lt (fun j hj ↦ coeff_truncPoly_of_lt hj G)
      (coeff_prod_eq_of_lt N Finset.univ pQ
        (fun i ↦ PowerSeries.rescale (ωC i) (PowerSeries.exp ℂ) - 1) fun i _ j hj ↦ by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, map_sub, PowerSeries.coeff_one,
            coeff_truncPoly_of_lt hj]) k hk
    have hRHS := coeff_mul_eq_of_lt hpC
      (fun j hj ↦ coeff_truncPoly_of_lt hj (PowerSeries.rescale a (PowerSeries.exp ℂ))) k hk
    change (pG * ∏ i : ι, pQ i - Polynomial.C D₁ * Polynomial.X ^ d * pA).coeff k = 0
    rw [Polynomial.coeff_sub, hLHS, hRHS]; dsimp only [D₁, d, G]
    rw [congrArg (PowerSeries.coeff k)
      (PaperLib.PowerSeries.norlundBernoulliSeries_mul_prod_exp_sub_one a ωC), sub_self]
  have htrunc_exp : ∀ c w : ℂ, ‖w‖ ≤ 1 →
      ‖Complex.exp (c * w) - (truncPoly N (PowerSeries.rescale c (PowerSeries.exp ℂ))).eval w‖ ≤
        (‖c‖ ^ N * Real.exp ‖c‖) * ‖w‖ ^ N := fun c w hw ↦ by
    have heval : (truncPoly N (PowerSeries.rescale c (PowerSeries.exp ℂ))).eval w =
        ∑ k ∈ Finset.range N, (c * w) ^ k / (k.factorial : ℂ) := by
      simp only [truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [heval]
    calc ‖Complex.exp (c * w) - ∑ k ∈ Finset.range N, (c * w) ^ k / (k.factorial : ℂ)‖
        ≤ ‖c * w‖ ^ N * Real.exp ‖c * w‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (c * w) N
      _ ≤ (‖c‖ * ‖w‖) ^ N * Real.exp (‖c‖ * 1) := by rw [norm_mul]; gcongr
      _ = (‖c‖ ^ N * Real.exp ‖c‖) * ‖w‖ ^ N := by rw [mul_one, mul_pow]; ring
  let cDen : ℝ := ‖D₁‖ * ∏ i : ι, |ω i| / 2
  have hcDen_pos : 0 < cDen := mul_pos (norm_pos_iff.mpr hD₁_ne) hprod_pos
  let CG : ℝ := ∑ k ∈ Finset.range N, ‖PowerSeries.coeff k G‖
  let CQ : ℝ := ∑ i : ι, ‖ωC i‖ ^ N * Real.exp ‖ωC i‖
  let M : ℝ := Real.exp (∑ i : ι, |ω i|) + 1 + CQ
  let CErr : ℝ := ∑ k ∈ Finset.range (pErr.natDegree + 1), ‖pErr.coeff k‖
  let CA : ℝ := ‖D₁‖ * (‖a‖ ^ N * Real.exp ‖a‖)
  let Cnum : ℝ := CG * ((d : ℝ) * M ^ d * CQ) + CErr + CA
  refine ⟨r₀, hr₀_pos, hr₀_lt, Cnum / cDen, by positivity, fun z hz_pos hz_le ↦ ?_⟩
  have hw_le : ‖-z‖ ≤ 1 := by rw [norm_neg]; exact hz_le.trans hr₀_le_one
  let D₂ : ℂ := ∏ i : ι, (1 - Complex.exp (-ωC i * z))
  have hD₂_ge : (∏ i : ι, |ω i| / 2) * ‖z‖ ^ d ≤ ‖D₂‖ := hden_ge z hz_le
  have hD₂_ne : D₂ ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (mul_pos hprod_pos (pow_pos hz_pos d)) hD₂_ge
  have hident : barnesKernel ω a z - D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z) =
      (D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂) / (D₁ * z ^ d * D₂) := by
    rw [barnesKernel_def]
    change Complex.exp (-a * z) / D₂ - D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z) = _
    field_simp [hD₁_ne, pow_ne_zero d (norm_pos_iff.mp hz_pos), hD₂_ne]
  have hnum_eq : D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂ =
      (-1 : ℂ) ^ d * (-(pG.eval (-z) * ∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
        D₁ * (-z) ^ d * Complex.exp (a * (-z)))) := by
    have hD₂_neg : D₂ = (-1 : ℂ) ^ d * ∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) := by
      simp_rw [D₂, show ∀ i : ι, 1 - Complex.exp (-ωC i * z) =
          (-1 : ℂ) * (Complex.exp (ωC i * (-z)) - 1) by intro i; ring_nf,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
    rw [hD₂_neg, show z ^ d = (-1 : ℂ) ^ d * (-z) ^ d by rw [← mul_pow]; ring_nf,
      show -a * z = a * (-z) by ring]; ring
  have hCG : ‖pG.eval (-z)‖ ≤ CG := by
    simp only [pG, truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_le)
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg (ωC j)) N) (Real.exp_pos _).le
  have hf_le : ∀ i ∈ Finset.univ, ‖Complex.exp (ωC i * (-z)) - 1‖ ≤ Real.exp (∑ j, |ω j|) + 1 :=
    fun i _ ↦ by
      have hω_le : ‖ωC i‖ ≤ ∑ j : ι, |ω j| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ i)
      calc ‖Complex.exp (ωC i * (-z)) - 1‖
          ≤ ‖Complex.exp (ωC i * (-z))‖ + 1 := (norm_sub_le _ _).trans_eq (by rw [norm_one])
        _ ≤ Real.exp (‖ωC i‖ * 1) + 1 := by
            gcongr; exact (Complex.norm_exp_le_exp_norm _).trans (by
              gcongr; rw [norm_mul]; exact mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
        _ ≤ Real.exp (∑ j, |ω j|) + 1 := by rw [mul_one]; gcongr
  have hfg_le : ∀ i ∈ Finset.univ,
      ‖(Complex.exp (ωC i * (-z)) - 1) - (pQ i).eval (-z)‖ ≤ CQ * ‖z‖ ^ N := fun i _ ↦ by
    simp only [pQ, Polynomial.eval_sub, Polynomial.eval_one, sub_sub_sub_cancel_right]
    have htn : ∀ j : ι, 0 ≤ ‖ωC j‖ ^ N * Real.exp ‖ωC j‖ := fun j ↦
      mul_nonneg (pow_nonneg (norm_nonneg (ωC j)) N) (Real.exp_pos _).le
    calc _ ≤ (‖ωC i‖ ^ N * Real.exp ‖ωC i‖) * ‖-z‖ ^ N := htrunc_exp (ωC i) (-z) hw_le
      _ ≤ CQ * ‖z‖ ^ N := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ htn j) (Finset.mem_univ i)) (by positivity)
  have hg_le : ∀ i ∈ Finset.univ, ‖(pQ i).eval (-z)‖ ≤ M := fun i hi ↦ by
    have h1 := norm_sub_le (Complex.exp (ωC i * (-z)) - 1)
      ((Complex.exp (ωC i * (-z)) - 1) - (pQ i).eval (-z))
    have h2 : CQ * ‖z‖ ^ N ≤ CQ := mul_le_of_le_one_right hCQ_nn
      (pow_le_one₀ (norm_nonneg z) (hz_le.trans hr₀_le_one))
    rw [sub_sub_cancel] at h1; linarith [hf_le i hi, hfg_le i hi]
  have hprod_diff := norm_prod_sub_prod_le Finset.univ
    (fun i ↦ Complex.exp (ωC i * (-z)) - 1) (fun i ↦ (pQ i).eval (-z))
    (by linarith [(Real.exp_pos (∑ i : ι, |ω i|)).le])
    (mul_nonneg hCQ_nn (pow_nonneg (norm_nonneg z) N))
    (fun i hi ↦ (hf_le i hi).trans (by dsimp [M]; linarith)) hg_le hfg_le
  have hpErr_le : ‖pErr.eval (-z)‖ ≤ CErr * ‖z‖ ^ N := by
    simpa [norm_neg] using norm_eval_le_of_coeff_eq_zero pErr hpErr_zero hw_le
  have hA_le : ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ ≤ CA * ‖z‖ ^ N := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_sub_rev]
    calc ‖D₁‖ * ‖z‖ ^ d * ‖Complex.exp (a * (-z)) - pA.eval (-z)‖
        ≤ ‖D₁‖ * 1 * ((‖a‖ ^ N * Real.exp ‖a‖) * ‖-z‖ ^ N) := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) (hz_le.trans hr₀_le_one))
              (norm_nonneg _)) (htrunc_exp a (-z) hw_le) (norm_nonneg _) (by positivity)
      _ = CA * ‖z‖ ^ N := by rw [mul_one, norm_neg]; dsimp [CA]; ring
  have hnum_le : ‖D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂‖ ≤ Cnum * ‖z‖ ^ N := by
    have hsplit : pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1)) -
          D₁ * (-z) ^ d * Complex.exp (a * (-z)) =
        pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) - ∏ i : ι, (pQ i).eval (-z)) +
          pErr.eval (-z) + D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z))) := by
      simp only [pErr, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [hnum_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg, hsplit]
    calc _ ≤ ‖pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
            ∏ i : ι, (pQ i).eval (-z)) + pErr.eval (-z)‖ +
            ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ := norm_add_le _ _
      _ ≤ ‖pG.eval (-z)‖ * ‖∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
            ∏ i : ι, (pQ i).eval (-z)‖ + ‖pErr.eval (-z)‖ +
            ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ := by
          gcongr; exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ CG * ((d : ℝ) * M ^ d * (CQ * ‖z‖ ^ N)) + CErr * ‖z‖ ^ N + CA * ‖z‖ ^ N :=
          add_le_add (add_le_add (mul_le_mul hCG (by simpa [d] using hprod_diff) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hpErr_le) hA_le
      _ = Cnum * ‖z‖ ^ N := by dsimp [Cnum]; ring
  have hden_lb : cDen * ‖z‖ ^ (2 * d) ≤ ‖D₁ * z ^ d * D₂‖ := by
    rw [norm_mul, norm_mul, norm_pow, two_mul, pow_add]
    calc cDen * (‖z‖ ^ d * ‖z‖ ^ d)
        = ‖D₁‖ * ‖z‖ ^ d * ((∏ i : ι, |ω i| / 2) * ‖z‖ ^ d) := by dsimp [cDen]; ring
      _ ≤ ‖D₁‖ * ‖z‖ ^ d * ‖D₂‖ := mul_le_mul_of_nonneg_left hD₂_ge (by positivity)
  rw [hident, norm_div]
  calc ‖D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂‖ / ‖D₁ * z ^ d * D₂‖
      ≤ (Cnum * ‖z‖ ^ N) / (cDen * ‖z‖ ^ (2 * d)) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hcDen_pos (pow_pos hz_pos (2 * d))) hden_lb
    _ = (Cnum / cDen) * ‖z‖ ^ (m + 1) := by
        rw [show N = 2 * d + (m + 1) by dsimp [N]; omega, pow_add]
        field_simp [hcDen_pos.ne', pow_ne_zero (2 * d) hz_pos.ne']

private lemma intervalIntegral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun ψ : ℝ ↦
        (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun ψ : ℝ ↦ Complex.I * (k : ℂ) * (ψ : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (k : ℂ))
      refine (hlin.cexp.const_mul (Complex.I * (k : ℂ))⁻¹).congr_deriv ?_
      rw [mul_comm (Complex.exp _) (Complex.I * (k : ℂ)), ← mul_assoc, inv_mul_cancel₀ hk_ne,
        one_mul]
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 (2 * Real.pi)), Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) by
        ring, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp

/-- Closed-form evaluation of `barnesZeta ω a (-m)` at any nonpositive integer `-m` (`m : ℕ`)
in terms of `PaperLib.Polynomial.weightedNorlundBernoulli`. -/
theorem barnesZeta_neg_nat {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) (m : ℕ) :
    barnesZeta ω a (-(m : ℂ)) =
      ((-1 : ℂ) ^ Fintype.card ι * (m.factorial : ℂ) /
        (((Fintype.card ι + m).factorial : ℂ) * ∏ i : ι, (ω i : ℂ))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι + m)
          (fun i ↦ (ω i : ℂ))).eval a := by
  let d : ℕ := Fintype.card ι
  let N : ℕ := 2 * d + m + 1
  let ωC : ι → ℂ := fun i ↦ (ω i : ℂ)
  let G : ℂ⟦X⟧ := PaperLib.PowerSeries.norlundBernoulliSeries a ωC
  let pG : Polynomial ℂ := truncPoly N G
  let D₁ : ℂ := ∏ i : ι, ωC i
  have hD₁_ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω i)
  let mainF : ℂ → ℂ := fun z ↦ D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z)
  let c : ℂ := (-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ * (PowerSeries.coeff (d + m) G) *
    (-1 : ℂ) ^ (d + m) * (2 * (Real.pi : ℂ))
  have hsin0 : Complex.sin ((Real.pi : ℂ) * (-(m : ℂ))) = 0 := by
    rw [show (Real.pi : ℂ) * (-(m : ℂ)) = (-(m : ℤ) : ℤ) * (Real.pi : ℂ) by push_cast; ring]
    exact Complex.sin_int_mul_pi (-(m : ℤ))
  have hcirc_main : ∀ {r : ℝ}, 0 < r → (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) *
        mainF ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = c := fun {r} hr ↦ by
    let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let coeffN : ℕ → ℂ := fun n ↦ (-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ *
      PowerSeries.coeff n G * (-1 : ℂ) ^ n * (r : ℂ) ^ ((n : ℤ) - (d + m : ℤ))
    have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hpow_pref : ∀ θ : ℝ, (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) =
          (-1 : ℂ) ^ m * (z θ ^ m)⁻¹ := fun θ ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast,
        show Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ)) =
          (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-((m : ℂ) * (Complex.I * (θ : ℂ)))) by ring,
        Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I, Complex.exp_neg,
        Complex.exp_natCast_mul]
      simp only [z, mul_pow, mul_inv]; ring
    have hterm_eq : ∀ θ : ℝ, (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) * mainF (z θ) =
          ∑ n ∈ Finset.range N, coeffN n *
            Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
      rw [mul_assoc (-Complex.I), hpow_pref θ]
      simp only [mainF, pG, truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, neg_pow (z θ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hzp : (z θ) ^ n * ((z θ) ^ m)⁻¹ * ((z θ) ^ d)⁻¹ = (z θ) ^ ((n : ℤ) - (d + m : ℤ)) := by
        rw [mul_assoc ((z θ) ^ n), ← mul_inv, ← pow_add, add_comm m d, ← zpow_natCast (z θ) n,
          ← zpow_natCast (z θ) (d + m), ← div_eq_mul_inv, ← zpow_sub₀ (hz_ne θ), Nat.cast_add]
      have hz_split : (z θ) ^ ((n : ℤ) - (d + m : ℤ)) = (r : ℂ) ^ ((n : ℤ) - (d + m : ℤ)) *
          Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        simp only [z, mul_zpow, ← Complex.exp_intCast_mul]; congr 2; ring
      dsimp only [coeffN]
      linear_combination ((-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ *
        PowerSeries.coeff n G * (-1 : ℂ) ^ n) * (hzp.trans hz_split)
    rw [intervalIntegral.integral_congr fun θ _ ↦ hterm_eq θ,
      intervalIntegral.integral_finsetSum fun n _ ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        coeffN n * Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
          |>.intervalIntegrable 0 (2 * Real.pi)]
    have hint : ∀ n ∈ Finset.range N, (∫ θ in (0 : ℝ)..(2 * Real.pi), coeffN n *
        Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
        if n = d + m then c else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul_I]
      by_cases hndm : n = d + m
      · subst hndm; simp [coeffN, c]
      · simp [hndm, show (n : ℤ) - (d + m : ℤ) ≠ 0 by omega]
    rw [Finset.sum_congr rfl hint, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by dsimp only [N]; omega)) h]
  obtain ⟨r₀, hr₀_pos, hr₀_lt, C, _, herr⟩ := barnesKernel_taylor_error hω a m
  have hlim : Tendsto (fun r : ℝ ↦ barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a))
      (𝓝[>] 0) (𝓝 c) := by
    let M₁ : ℝ := 2 * Real.pi * C
    have hr_bound : Tendsto (fun r : ℝ ↦ M₁ * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto _ _ (𝓝 (M₁ * 0)))
    have herr_lim : Tendsto (fun r : ℝ ↦
        barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a) - c) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr_bound
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r₀, hr₀_pos, Set.Subset.rfl⟩)] with r hr
      rcases hr with ⟨hr_pos : 0 < r, hr_oo : r ∈ Set.Ioo 0 r₀⟩
      let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let pref : ℝ → ℂ := fun θ ↦ (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ)))
      have hz_cont : Continuous z := by fun_prop
      have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      have hz_norm : ∀ θ : ℝ, ‖z θ‖ = r := fun θ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpref : Continuous pref := by fun_prop
      have hker_int : IntervalIntegrable (fun θ : ℝ ↦ pref θ * barnesKernel ω a (z θ))
          volume 0 (2 * Real.pi) := (hpref.mul ((analyticOnNhd_barnesKernel hω a).continuousOn
            |>.comp_continuous hz_cont fun θ ↦ Or.inr ⟨hz_ne θ, by
              rw [hz_norm θ]; exact lt_trans hr_oo.2 hr₀_lt⟩)).intervalIntegrable 0 (2 * Real.pi)
      have hmain_int : IntervalIntegrable (fun θ : ℝ ↦ pref θ * mainF (z θ))
          volume 0 (2 * Real.pi) := (hpref.mul (Continuous.mul (Continuous.mul continuous_const
            (Continuous.inv₀ (hz_cont.pow d) fun θ ↦ pow_ne_zero d (hz_ne θ)))
            (pG.continuous.comp hz_cont.neg))).intervalIntegrable 0 (2 * Real.pi)
      rw [show barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a) - c =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), pref θ * (barnesKernel ω a (z θ) - mainF (z θ)) by
        rw [barnesHankelIntegral_def, hsin0, mul_zero, zero_mul, zero_add, ← hcirc_main hr_pos,
          ← intervalIntegral.integral_sub hker_int hmain_int]
        exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [pref, z]; ring]
      have hbd : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
          ‖pref θ * (barnesKernel ω a (z θ) - mainF (z θ))‖ ≤ C * r := fun θ _ ↦ by
        have herr_z := herr (z θ) (by rw [hz_norm θ]; exact hr_pos)
          (by rw [hz_norm θ]; exact hr_oo.2.le)
        rw [hz_norm θ] at herr_z
        have hpref_n : ‖pref θ‖ = r ^ (-(m : ℝ)) := by
          simp [pref, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Complex.norm_exp, mul_re]
        calc ‖pref θ * (barnesKernel ω a (z θ) - mainF (z θ))‖
            = r ^ (-(m : ℝ)) * ‖barnesKernel ω a (z θ) - mainF (z θ)‖ := by rw [norm_mul, hpref_n]
          _ ≤ r ^ (-(m : ℝ)) * (C * r ^ (m + 1)) := by gcongr
          _ = C * r := by
              rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast, pow_succ]
              field_simp [pow_ne_zero m hr_pos.ne']
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hi
      exact hi.trans_eq (by dsimp only [M₁]; ring)
    simpa using herr_lim.add_const c
  have hev_eq : (fun r : ℝ ↦ barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a)) =ᶠ[𝓝[>] 0]
      fun _ ↦ barnesHankelIntegral (barnesKeyholeRadius ω) (-(m : ℂ)) (barnesKernel ω a) := by
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min r₀ (barnesKeyholeRadius ω),
      lt_min hr₀_pos (barnesKeyholeRadius_pos ω), Set.Subset.rfl⟩] with r hr
    exact barnesHankelIntegral_barnesKernel_eq_of_lt hω ha (-(m : ℂ)) hr.1
      (le_of_lt (lt_of_lt_of_le hr.2 (min_le_right _ _)))
      (lt_two_mul_self (barnesKeyholeRadius_pos ω))
  have hhank := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev_eq)
  have hcoeff : PowerSeries.coeff (d + m) G = ((1 : ℚ) / ((d + m).factorial : ℚ) : ℂ) *
      (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by
    rw [PaperLib.PowerSeries.coeff_norlundBernoulliSeries]; simp
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (d + m) = (-1 : ℂ) ^ d := by
    rw [← pow_add, show m + (d + m) = d + 2 * m by ring, pow_add, pow_mul]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [barnesZeta_def, hhank, show Complex.Gamma (1 - (-(m : ℂ))) = (m.factorial : ℂ) by
      rw [sub_neg_eq_add, add_comm]; exact Complex.Gamma_nat_eq_factorial m]
  dsimp only [c]; rw [hcoeff]
  calc (Complex.I * (m.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
        ((-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ * (((1 : ℚ) / ((d + m).factorial : ℚ) : ℂ) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a) *
          (-1 : ℂ) ^ (d + m) * (2 * (Real.pi : ℂ)))
      = (-(Complex.I ^ 2)) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (d + m)) * (m.factorial : ℂ) * D₁⁻¹ *
          ((1 : ℂ) / ((d + m).factorial : ℂ)) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by push_cast; ring
    _ = ((-1 : ℂ) ^ d * (m.factorial : ℂ) / (((d + m).factorial : ℂ) * D₁)) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by
        rw [Complex.I_sq, div_self (mul_ne_zero two_ne_zero hpi), hsign]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + m)), hD₁_ne]

/-- Closed-form evaluation of `barnesZeta ω a 0` at `s = 0`. -/
theorem barnesZeta_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) :
    barnesZeta ω a 0 =
      ((-1 : ℂ) ^ Fintype.card ι /
        (((Fintype.card ι).factorial : ℂ) * ∏ i : ι, (ω i : ℂ))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι)
          (fun i ↦ (ω i : ℂ))).eval a := by
  simpa using barnesZeta_neg_nat hω ha 0

/-- Evaluation of `barnesZeta (Sum.elim ω₁ (-ω₂)) a (-m)` at nonpositive integers `-m`: reversing
the second frequency block `ω₂` shifts the polynomial argument by `∑ j, ω₂ j` and cancels
`(-1) ^ Fintype.card ι₂` against `∏ j, (-ω₂ j)`. -/
theorem barnesZeta_neg_nat_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ (-ω₂)) a).re) (m : ℕ) :
    barnesZeta (Sum.elim ω₁ (-ω₂)) a (-(m : ℂ)) =
      ((-1 : ℂ) ^ Fintype.card ι₁ * (m.factorial : ℂ) /
        (((Fintype.card ι₁ + Fintype.card ι₂ + m).factorial : ℂ) *
          ((∏ i : ι₁, (ω₁ i : ℂ)) * ∏ j : ι₂, (ω₂ j : ℂ)))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι₁ + Fintype.card ι₂ + m)
          (fun x ↦ ((Sum.elim ω₁ ω₂ x : ℝ) : ℂ))).eval (a + ∑ j : ι₂, (ω₂ j : ℂ)) := by
  rw [barnesZeta_neg_nat (fun | .inl i => hω₁ i | .inr j => neg_ne_zero.mpr (hω₂ j)) ha m,
    Fintype.card_sum, Fintype.prod_sum_type,
    show (fun x : ι₁ ⊕ ι₂ ↦ ((Sum.elim ω₁ (-ω₂) x : ℝ) : ℂ)) =
      Sum.elim (fun i ↦ (ω₁ i : ℂ)) (-fun j ↦ (ω₂ j : ℂ)) by ext x; cases x <;> simp,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sumElim_neg,
    show Sum.elim (fun i ↦ (ω₁ i : ℂ)) (fun j ↦ (ω₂ j : ℂ)) =
      (fun x : ι₁ ⊕ ι₂ ↦ ((Sum.elim ω₁ ω₂ x : ℝ) : ℂ)) by ext x; cases x <;> rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Complex.ofReal_neg,
    Finset.prod_neg, Finset.card_univ, pow_add]
  have hP₁ : (∏ i : ι₁, (ω₁ i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω₁ i)
  have hP₂ : (∏ j : ι₂, (ω₂ j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hω₂ j)
  field_simp [hP₁, hP₂, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero
    (Fintype.card ι₁ + Fintype.card ι₂ + m)), pow_ne_zero (Fintype.card ι₂) (by norm_num :
      (-1 : ℂ) ≠ 0)]

/-! ### 2. Reflection identities at nonpositive integers and zero -/

/-- General reflection formula for `barnesZeta` at nonpositive integers `-m`: for nonzero real
weights `ω : ι → ℝ`,
$\zeta_\iota(-m, \sum_i \omega_i - a \mid \boldsymbol{\omega}) =
(-1)^{|\iota| + m} \zeta_\iota(-m, a \mid \boldsymbol{\omega})$
whenever both effective offsets have positive real part. -/
theorem barnesZeta_neg_nat_reflection {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (ha' : 0 < (barnesEffectiveOffset ω (∑ i : ι, (ω i : ℂ) - a)).re) (m : ℕ) :
    barnesZeta ω (∑ i : ι, (ω i : ℂ) - a) (-(m : ℂ)) =
      (-1 : ℂ) ^ (Fintype.card ι + m) * barnesZeta ω a (-(m : ℂ)) := by
  rw [barnesZeta_neg_nat hω ha' m, barnesZeta_neg_nat hω ha m,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_sub (Fintype.card ι + m) a
      (fun i ↦ (ω i : ℂ))]
  ring

/-- Odd-dimensional reflection law at `s = 0` for arbitrary nonzero real weights: when
`Odd (Fintype.card ι)`,
$\zeta_\iota(0, \sum_i \omega_i - a \mid \boldsymbol{\omega}) =
-\zeta_\iota(0, a \mid \boldsymbol{\omega})$. -/
theorem barnesZeta_zero_odd_reflection {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    (hd : Odd (Fintype.card ι)) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (ha' : 0 < (barnesEffectiveOffset ω (∑ i : ι, (ω i : ℂ) - a)).re) :
    barnesZeta ω (∑ i : ι, (ω i : ℂ) - a) 0 = -barnesZeta ω a 0 := by
  simpa [hd.neg_one_pow] using barnesZeta_neg_nat_reflection hω ha ha' 0

/-- Midpoint vanishing at `s = 0` in odd dimension for arbitrary nonzero real weights: when
`Odd (Fintype.card ι)` and `0 < (barnesEffectiveOffset ω ((∑ i, ω i) / 2)).re`,
$\zeta_\iota(0, \tfrac{1}{2}\sum_i \omega_i \mid \boldsymbol{\omega}) = 0$. -/
theorem barnesZeta_zero_odd_midpoint {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    (hd : Odd (Fintype.card ι))
    (ha : 0 < (barnesEffectiveOffset ω ((∑ i : ι, (ω i : ℂ)) / 2)).re) :
    barnesZeta ω ((∑ i : ι, (ω i : ℂ)) / 2) 0 = 0 := by
  have hmid : ∑ i : ι, (ω i : ℂ) - (∑ i : ι, (ω i : ℂ)) / 2 =
      (∑ i : ι, (ω i : ℂ)) / 2 := by ring
  have h := barnesZeta_zero_odd_reflection hω hd ha (by rwa [hmid])
  rw [hmid] at h
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  linear_combination h

private lemma sum_ones_fin_complex (d : ℕ) : (∑ _ : Fin d, ((1 : ℝ) : ℂ)) = (d : ℂ) := by
  simp only [Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Reflection formula for the unit-weight Barnes zeta function at nonpositive integers:
$\zeta_d(-m, d - a \mid \mathbf{1}_d) = (-1)^{d+m} \zeta_d(-m, a \mid \mathbf{1}_d)$
for `0 < a.re < d`. -/
theorem barnesZeta_neg_nat_reflection_ones (d m : ℕ) {a : ℂ}
    (ha₀ : 0 < a.re) (had : a.re < d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) - a) (-(m : ℂ)) =
      (-1 : ℂ) ^ (d + m) * barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a (-(m : ℂ)) := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have ha : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ)) a).re := by
    rwa [barnesEffectiveOffset_of_nonneg hnn]
  have ha' : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ))
      (∑ _ : Fin d, ((1 : ℝ) : ℂ) - a)).re := by
    rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, sub_re, natCast_re]
    linarith
  have h := barnesZeta_neg_nat_reflection (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) ha ha' m
  simpa only [sum_ones_fin_complex, Fintype.card_fin] using h

/-- Odd-dimensional reflection law at `s = 0`: for `Odd d` and `0 < a.re < d`,
$\zeta_d(0, d - a \mid \mathbf{1}_d) = -\zeta_d(0, a \mid \mathbf{1}_d)$. -/
theorem barnesZeta_zero_odd_reflection_ones {d : ℕ} (hd : Odd d) {a : ℂ}
    (ha₀ : 0 < a.re) (had : a.re < d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) - a) 0 =
      -barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a 0 := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have ha : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ)) a).re := by
    rwa [barnesEffectiveOffset_of_nonneg hnn]
  have ha' : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ))
      (∑ _ : Fin d, ((1 : ℝ) : ℂ) - a)).re := by
    rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, sub_re, natCast_re]
    linarith
  have h := barnesZeta_zero_odd_reflection (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) (by simpa only [Fintype.card_fin] using hd) ha ha'
  simpa only [sum_ones_fin_complex] using h

/-- Midpoint vanishing at `s = 0` in odd dimension: for `Odd d`,
$\zeta_d(0, d / 2 \mid \mathbf{1}_d) = 0$. -/
theorem barnesZeta_zero_odd_midpoint_ones {d : ℕ} (hd : Odd d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) / 2) 0 = 0 := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have h := barnesZeta_zero_odd_midpoint (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) (by simpa only [Fintype.card_fin] using hd) (by
      rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, div_ofNat_re, natCast_re]
      linarith)
  simpa only [sum_ones_fin_complex] using h

/-! ### 3. Comparison with the Hurwitz zeta function and derivatives -/

private lemma isPreconnected_barnesZetaDomain :
    IsPreconnected {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} := by
  rw [show {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} =
      ((fun n : ℕ ↦ (n : ℂ)) '' {n : ℕ | 1 ≤ n})ᶜ by ext s; simp [Set.mem_image, eq_comm]]
  exact ((Set.countable_univ.mono (Set.subset_univ _)).image _ |>.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

private lemma re_gt_and_ne_nat_of_mem_ball {m : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball ((m : ℂ) + 1 / 2) (1 / 4)) :
    (m : ℝ) < z.re ∧ ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ) := by
  have h := abs_lt.mp <| (Complex.abs_re_le_norm (z - ((m : ℂ) + 1 / 2))).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  rw [sub_re, add_re, natCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at h
  refine ⟨by linarith, fun n _ heq ↦ ?_⟩
  have hre : z.re = (n : ℝ) := by simp [heq]
  have : m < n ∧ n < m + 1 := ⟨by exact_mod_cast (by linarith : (m : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < m + 1)⟩
  omega

private lemma zero_ne_nat_cast_of_one_le : ∀ n : ℕ, 1 ≤ n → (0 : ℂ) ≠ (n : ℂ) := by
  intro n hn heq
  exact absurd (Nat.cast_eq_zero.mp heq.symm) (by omega)

/-- In dimension one with unit frequency, `barnesZeta` coincides with `HurwitzZeta.hurwitzZeta`
on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for every shift `a ∈ Set.Ioc 0 1`. -/
theorem barnesZeta_finOne_one_eq_hurwitzZeta {a : ℝ} (ha : a ∈ Set.Ioc 0 1)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) s =
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hLHS : AnalyticOnNhd ℂ (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ)) U :=
    analyticOnNhd_barnesZeta_of_ne_nat (fun _ ↦ one_ne_zero)
      (by rw [barnesEffectiveOffset_of_nonneg (fun _ ↦ zero_le_one)]; simpa using ha.1)
  have hRHS : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) U :=
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
      isOpen_compl_singleton).mono fun z hz ↦ by simpa using hz 1 le_rfl
  have hmid : (3 / 2 : ℂ) ∈ U := by
    rw [show (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 by norm_num]
    exact (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) =ᶠ[𝓝 (3 / 2 : ℂ)]
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) := by
    filter_upwards [Metric.ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball (m := 1)
      (by rwa [show ((1 : ℕ) : ℂ) + 1 / 2 = 3 / 2 by norm_num])
    rw [barnesZeta_eq_tsum_of_pos (fun _ : Fin 1 ↦ zero_lt_one) (by simpa using ha.1)
        (by simpa using hz_gt) hz_ne,
      ← HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta ha (by simpa using hz_ne 1 le_rfl),
      ← (HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re (by simpa using hz_gt)
        (a : ℂ)).tsum_eq,
      ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [add_comm]
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_barnesZetaDomain hmid hev hs

/-- Derivative of the one-dimensional unit-weight Barnes zeta function at `s = 0` for
`a ∈ Set.Ioc 0 1`, matching Lerch's formula $\log\Gamma(a) - \frac{1}{2}\log(2\pi)$. -/
theorem deriv_barnesZeta_finOne_one_zero {a : ℝ} (ha : a ∈ Set.Ioc 0 1) :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ)) 0 =
      ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  have hev : barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) =ᶠ[𝓝 (0 : ℂ)]
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simp : (0 : ℂ).re < 1)] with z (hz : z.re < 1)
    exact barnesZeta_finOne_one_eq_hurwitzZeta ha fun n hn heq ↦ by
      have hre : z.re = (n : ℝ) := by simp [heq]
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  rw [hev.deriv_eq, HurwitzZeta.deriv_hurwitzZeta_zero_of_mem_Ioc ha]

/-- Derivative at `s = 0` in dimension one at `a = 1 / 2`:
$\partial_s \zeta_1(0, 1/2 \mid 1) = -\frac{1}{2}\log 2$. -/
theorem deriv_barnesZeta_finOne_one_zero_half :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 2)) 0 =
      ((-Real.log 2 / 2 : ℝ) : ℂ) := by
  have h := deriv_barnesZeta_finOne_one_zero (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioc 0 1)
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
  rw [h, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) Real.pi_ne_zero]; push_cast; ring

/-- Derivative at `s = 0` in dimension one at `a = 1`:
$\partial_s \zeta_1(0, 1 \mid 1) = -\frac{1}{2}\log(2\pi)$. -/
theorem deriv_barnesZeta_finOne_one_zero_one :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) 1) 0 =
      ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  have h := deriv_barnesZeta_finOne_one_zero (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1)
  rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num] at h
  rw [h, Real.Gamma_one, Real.log_one, zero_sub]; push_cast; ring

/-- Derivative of the frequency-reversal identity for `barnesZeta` with arbitrary nonzero real
weights `ω₁ : ι₁ → ℝ`, `ω₂ : ι₂ → ℝ` at any `s ∈ ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_reversal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))).re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (barnesZeta (Sum.elim ω₁ (-ω₂)) a) s =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        deriv (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) s := by
  have hdiff : DifferentiableAt ℂ
      (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) s :=
    differentiableAt_barnesZeta (fun | .inl i => hω₁ i | .inr j => hω₂ j) ha hs
  rw [show barnesZeta (Sum.elim ω₁ (-ω₂)) a =
      fun z ↦ (-1 : ℂ) ^ Fintype.card ι₂ *
        barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ)) z from
      funext (barnesZeta_reversal hω₁ hω₂ ha),
    deriv_const_mul _ hdiff]

/-- Derivative at `s = 0` of the frequency-reversal identity for `barnesZeta` with arbitrary
nonzero real weights `ω₁ : ι₁ → ℝ` and `ω₂ : ι₂ → ℝ`. -/
theorem deriv_barnesZeta_reversal_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))).re) :
    deriv (barnesZeta (Sum.elim ω₁ (-ω₂)) a) 0 =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        deriv (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) 0 :=
  deriv_barnesZeta_reversal hω₁ hω₂ ha zero_ne_nat_cast_of_one_le

/-- Derivative of the `Option.elim` shift-difference recurrence for `barnesZeta` with arbitrary
nonzero real weights at any `s ∈ ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_optionElim_sub {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a).re)
    (ha' : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω)
      (a + (ω₀ : ℂ))).re)
    (ha₀ : 0 < (barnesEffectiveOffset ω a).re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a) s -
        deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ))) s =
      deriv (barnesZeta ω a) s := by
  have hω_opt : ∀ i : Option ι, Option.elim i ω₀ ω ≠ 0 :=
    fun | none => hω₀ | some i => hω i
  rw [show barnesZeta ω a = fun z ↦
        barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a z -
          barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ)) z from
      funext fun z ↦ (barnesZeta_optionElim_sub hω hω₀ ha ha' ha₀ z).symm,
    deriv_fun_sub (differentiableAt_barnesZeta hω_opt ha hs)
      (differentiableAt_barnesZeta hω_opt ha' hs)]

/-- Derivative at `s = 0` of the `Option.elim` shift-difference recurrence for `barnesZeta` with
arbitrary nonzero real weights. -/
theorem deriv_barnesZeta_optionElim_sub_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a).re)
    (ha' : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω)
      (a + (ω₀ : ℂ))).re)
    (ha₀ : 0 < (barnesEffectiveOffset ω a).re) :
    deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a) 0 -
        deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ))) 0 =
      deriv (barnesZeta ω a) 0 :=
  deriv_barnesZeta_optionElim_sub hω hω₀ ha ha' ha₀ zero_ne_nat_cast_of_one_le

/-! ### 4. Multichoose Dirichlet series and Hurwitz zeta reductions -/

private lemma hasSum_barnesZeta_ones_multichoose (d : ℕ) {a s : ℂ}
    (ha : 0 < a.re) (hsre : (d : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    HasSum (fun k : ℕ ↦ (d.multichoose k : ℂ) * (a + (k : ℂ)) ^ (-s))
      (barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s) := by
  let F := fun k : ℕ ↦ (Finset.univ : Finset (Fin d)).finsuppAntidiag k
  let e : (Σ k : ℕ, ↥(F k)) ≃ (Fin d → ℕ) :=
    { toFun := fun p i ↦ p.2.val i
      invFun := fun n ↦ ⟨∑ i : Fin d, n i, ⟨Finsupp.equivFunOnFinite.symm n,
        Finset.mem_finsuppAntidiag.mpr ⟨by simp, Finset.subset_univ _⟩⟩⟩
      left_inv := fun ⟨k, ⟨f, hf⟩⟩ ↦ by
        obtain rfl : ∑ i : Fin d, f i = k := (Finset.mem_finsuppAntidiag.mp hf).1
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext i; simp)))
      right_inv := fun n ↦ by ext i; simp }
  have hsig : HasSum (fun p : Σ k : ℕ, ↥(F k) ↦ (a + (p.1 : ℂ)) ^ (-s))
      (barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s) :=
    ((Equiv.hasSum_iff e).mpr (hasSum_barnesZeta_of_pos (ω := fun _ : Fin d ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) ha (by simpa using hsre) hs)).congr_fun fun ⟨k, ⟨f, hf⟩⟩ ↦ by
        dsimp [e]; simp only [mul_one, ← Nat.cast_sum, (Finset.mem_finsuppAntidiag.mp hf).1]
  exact hsig.sigma fun k ↦ by
    simpa [show (F k).card = d.multichoose k by
      simp [F, Finset.card_finsuppAntidiag_nat_eq_multichoose], nsmul_eq_mul] using
      (hasSum_fintype fun _ : ↥(F k) ↦ (a + (k : ℂ)) ^ (-s))

/-- Multichoose Dirichlet series for unit-weight Barnes zeta functions when `(d : ℝ) < s.re`
and `0 < a.re`. -/
theorem barnesZeta_ones_eq_tsum_multichoose (d : ℕ) {a s : ℂ}
    (ha : 0 < a.re) (hsre : (d : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s =
      ∑' k : ℕ, (d.multichoose k : ℂ) * (a + (k : ℂ)) ^ (-s) :=
  (hasSum_barnesZeta_ones_multichoose d ha hsre hs).tsum_eq.symm

private lemma factorial_mul_multichoose_succ (d k : ℕ) :
    d.factorial * (d + 1).multichoose k = ∏ m ∈ Finset.range d, (k + m + 1) := by
  rw [Nat.multichoose_eq, show d + 1 + k - 1 = k + d by omega, Nat.choose_symm_add]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (k + d) d
    rw [show k + d + 1 = k + (d + 1) by omega] at hch
    calc (d + 1) * d.factorial * (k + (d + 1)).choose (d + 1)
        = d.factorial * ((k + (d + 1)).choose (d + 1) * (d + 1)) := by ring
      _ = d.factorial * ((k + (d + 1)) * (k + d).choose d) := by rw [← hch]
      _ = d.factorial * (k + d).choose d * (k + d + 1) := by ring

private lemma natDegree_unitShiftPoly_le (d : ℕ) (a : ℂ) :
    (∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).natDegree ≤ d := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

private lemma eval_unitShiftPoly_add_nat (d k : ℕ) (a : ℂ) :
    (∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).eval (a + (k : ℂ)) =
      (d.factorial : ℂ) * ((d + 1).multichoose k : ℂ) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    show ∀ m : ℕ, a + (k : ℂ) + ((m + 1 : ℂ) - a) = ((k + m + 1 : ℕ) : ℂ) by
      intro m; push_cast; ring]
  rw [← Nat.cast_prod, ← factorial_mul_multichoose_succ d k, Nat.cast_mul]

/-- General reduction of the unit-weight Barnes zeta function of dimension `d + 1` to
`HurwitzZeta.complexHurwitzZeta` on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for `0 < a.re`. -/
theorem barnesZeta_unit_eq_sum_complexHurwitzZeta (d : ℕ) {a : ℂ} (ha : 0 < a.re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a s =
      ∑ j ∈ Finset.range (d + 1),
        (((∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).coeff j) /
          (d.factorial : ℂ)) *
        HurwitzZeta.complexHurwitzZeta (s - (j : ℂ)) a := by
  let P : Polynomial ℂ := ∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hLHS : AnalyticOnNhd ℂ (barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a) U :=
    analyticOnNhd_barnesZeta_of_ne_nat (fun _ ↦ one_ne_zero)
      (by rwa [barnesEffectiveOffset_of_nonneg fun _ ↦ zero_le_one])
  have hRHS_term : ∀ j : ℕ, AnalyticOnNhd ℂ (fun z : ℂ ↦
      (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) U :=
    fun j ↦ (DifferentiableOn.analyticOnNhd (s := {((j + 1 : ℕ) : ℂ)}ᶜ) (fun z hz ↦
      (((HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos ha (fun h ↦
          hz (Set.mem_singleton_iff.mpr (by dsimp at h; push_cast; linear_combination h)))).comp z
        (differentiableAt_id.sub_const (j : ℂ))).const_mul _).differentiableWithinAt)
      isOpen_compl_singleton).mono fun z hz heq ↦
        hz (j + 1) (by omega) (Set.mem_singleton_iff.mp heq)
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
      (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) U :=
    Finset.analyticOnNhd_fun_sum _ fun j _ ↦ hRHS_term j
  have hmid : (((d + 1 : ℕ) : ℂ) + 1 / 2) ∈ U :=
    (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a =ᶠ[𝓝 (((d + 1 : ℕ) : ℂ) + 1 / 2)]
      fun z : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
        (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a := by
    filter_upwards [Metric.ball_mem_nhds (((d + 1 : ℕ) : ℂ) + 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball hz
    have hB := hasSum_barnesZeta_ones_multichoose (d + 1) ha (by simpa using hz_gt) hz_ne
    have hH : ∀ j ∈ Finset.range (d + 1), HasSum
        (fun k : ℕ ↦ (P.coeff j / (d.factorial : ℂ)) * ((k : ℂ) + a) ^ (-(z - (j : ℂ))))
        ((P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) :=
      fun j hj ↦ by
        have hj_le : (j : ℝ) ≤ d := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hre : 1 < (z - (j : ℂ)).re := by
          rw [sub_re, natCast_re]
          rw [Nat.cast_add, Nat.cast_one] at hz_gt
          linarith
        exact (HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hre a).mul_left _
    have hsum := hasSum_sum hH
    have hterm : ∀ k : ℕ, (∑ j ∈ Finset.range (d + 1),
          (P.coeff j / (d.factorial : ℂ)) * ((k : ℂ) + a) ^ (-(z - (j : ℂ)))) =
        ((d + 1).multichoose k : ℂ) * (a + (k : ℂ)) ^ (-z) := fun k ↦ by
      have ha_ne : a + (k : ℂ) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        rw [add_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow : ∀ j : ℕ, ((k : ℂ) + a) ^ (-(z - (j : ℂ))) =
          (a + (k : ℂ)) ^ j * (a + (k : ℂ)) ^ (-z) := fun j ↦ by
        rw [add_comm (k : ℂ) a, show -(z - (j : ℂ)) = (j : ℂ) + (-z) by ring,
          Complex.cpow_add _ _ ha_ne, Complex.cpow_natCast]
      simp_rw [hpow]
      have hP_eval : ∑ j ∈ Finset.range (d + 1), P.coeff j * (a + (k : ℂ)) ^ j =
          P.eval (a + (k : ℂ)) :=
        (Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (natDegree_unitShiftPoly_le d a)
          (Nat.lt_succ_self d)) (a + (k : ℂ))).symm
      have hfac_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      calc ∑ j ∈ Finset.range (d + 1),
              (P.coeff j / (d.factorial : ℂ)) * ((a + (k : ℂ)) ^ j * (a + (k : ℂ)) ^ (-z))
          = (∑ j ∈ Finset.range (d + 1), P.coeff j * (a + (k : ℂ)) ^ j) / (d.factorial : ℂ) *
              (a + (k : ℂ)) ^ (-z) := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = P.eval (a + (k : ℂ)) / (d.factorial : ℂ) * (a + (k : ℂ)) ^ (-z) := by
            rw [hP_eval]
        _ = ((d + 1).multichoose k : ℂ) * (a + (k : ℂ)) ^ (-z) := by
            rw [eval_unitShiftPoly_add_nat d k a, mul_div_cancel_left₀ _ hfac_ne]
    exact hB.unique (hsum.congr_fun fun k ↦ (hterm k).symm)
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_barnesZetaDomain hmid hev hs

/-- General reduction of the unit-weight Barnes zeta function of dimension `d + 1` to
`HurwitzZeta.hurwitzZeta` on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for `a ∈ Set.Ioc 0 1`. -/
theorem barnesZeta_unit_eq_sum_hurwitzZeta (d : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc 0 1)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) (a : ℂ) s =
      ∑ j ∈ Finset.range (d + 1),
        (((∏ m ∈ Finset.range d,
            (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - (a : ℂ)))).coeff j) /
          (d.factorial : ℂ)) *
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (s - (j : ℂ)) := by
  rw [barnesZeta_unit_eq_sum_complexHurwitzZeta d (by simpa using ha.1) hs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsj : s - (j : ℂ) ≠ 1 := fun h ↦ hs (j + 1) (by omega) (by push_cast; linear_combination h)
  rw [HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta ha hsj]

/-! ### 5. Double-Bernoulli, two-dimensional Mellin, scaling, and integer-period identities -/

/-- Evaluation of `weightedNorlundBernoulli n ![α, β]` at `γ : ℝ` equals
`Real.doubleBernoulli n γ α β`. -/
theorem eval_weightedNorlundBernoulli_finTwo (n : ℕ) (γ α β : ℝ) :
    (PaperLib.Polynomial.weightedNorlundBernoulli n ![α, β]).eval γ =
      Real.doubleBernoulli n γ α β := by
  have heq_elim : ![α, β] =
      Sum.elim (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) ∘ finSumFinEquiv.symm := by
    ext i; fin_cases i <;> rfl
  rw [PaperLib.Polynomial.eval_weightedNorlundBernoulli_eq_sum_eval_zero, Real.doubleBernoulli_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  suffices h : (PaperLib.Polynomial.weightedNorlundBernoulli i ![α, β]).eval 0 =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * (bernoulli j : ℝ) * (bernoulli (i - j) : ℝ) * α ^ j * β ^ (i - j) by
    rw [h]; ring
  rw [heq_elim, PaperLib.Polynomial.weightedNorlundBernoulli_comp_equiv finSumFinEquiv.symm,
    ← zero_add (0 : ℝ), PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_elim_add
      (R := ℝ) i 0 0 (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hα0 := PaperLib.Polynomial.eval_weightedNorlundBernoulli_finOne_mul (R := ℝ) j α 0
  have hβ0 := PaperLib.Polynomial.eval_weightedNorlundBernoulli_finOne_mul (R := ℝ) (i - j) β 0
  simp only [mul_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_zero, eq_ratCast] at hα0 hβ0
  rw [hα0, hβ0]; ring

/-- Closed form of `barnesZeta ![α, β] (γ : ℂ)` at nonpositive integers `-(k : ℂ)` (`k : ℕ`)
in terms of `Real.doubleBernoulli` for `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_neg_nat (k : ℕ) {γ α β : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) (-(k : ℂ)) =
      ((Real.doubleBernoulli (k + 2) γ α β /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * α * β) : ℝ) : ℂ) := by
  have hω : ∀ i : Fin 2, ![α, β] i ≠ 0 := by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα.ne', hβ.ne']
  have ha : 0 < (barnesEffectiveOffset ![α, β] (γ : ℂ)).re := by
    rw [barnesEffectiveOffset_of_nonneg (by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα.le, hβ.le])]
    simpa using hγ
  rw [barnesZeta_neg_nat hω ha k, Fintype.card_fin, Fin.prod_univ_two,
    show (PaperLib.Polynomial.weightedNorlundBernoulli (2 + k)
      (fun i : Fin 2 ↦ (![α, β] i : ℂ))).eval (γ : ℂ) =
      ((Real.doubleBernoulli (k + 2) γ α β : ℝ) : ℂ) by
      rw [show (fun i : Fin 2 ↦ (![α, β] i : ℂ)) = Complex.ofRealHom ∘ ![α, β] from rfl,
        ← PaperLib.Polynomial.map_weightedNorlundBernoulli Complex.ofRealHom,
        Polynomial.eval_map, show (γ : ℂ) = Complex.ofRealHom γ from rfl,
        Polynomial.eval₂_hom, eval_weightedNorlundBernoulli_finTwo, add_comm 2 k]; rfl]
  have hfac : ((2 + k).factorial : ℂ) =
      (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ)) * (k.factorial : ℂ) := by
    rw [add_comm 2 k, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, hfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr
    (Nat.succ_ne_zero k), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1)),
    Complex.ofReal_ne_zero.mpr hα.ne', Complex.ofReal_ne_zero.mpr hβ.ne']

/-- Special value `barnesZeta ![α, β] (γ : ℂ) (-1) = doubleBernoulli 3 γ α β / (6 * α * β)`
for `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_neg_one {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) (-1) =
      ((Real.doubleBernoulli 3 γ α β / (6 * α * β) : ℝ) : ℂ) := by
  have h := barnesZeta_finTwo_neg_nat 1 hγ hα hβ; norm_num at h ⊢; exact h

/-- Polynomial closed form of `barnesZeta ![α, β] (γ : ℂ) (-1)` for `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_neg_one_closed {γ α β : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) (-1) =
      (((2 * γ - α - β) * (2 * γ * (γ - α - β) + α * β) / (24 * α * β) : ℝ) : ℂ) := by
  rw [barnesZeta_finTwo_neg_one hγ hα hβ, Real.doubleBernoulli_three]; congr 1; ring

/-- Period symmetry `barnesZeta ![β, α] a s = barnesZeta ![α, β] a s`. -/
theorem barnesZeta_finTwo_swap (α β : ℝ) (a s : ℂ) :
    barnesZeta ![β, α] a s = barnesZeta ![α, β] a s := by
  have hcomp : ![β, α] = ![α, β] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [hcomp, barnesZeta_comp_equiv]

private lemma cpow_sub_three_mul_sq {t : ℝ} (ht : t ≠ 0) (s : ℂ) :
    (t : ℂ) ^ (s - 3) * (t : ℂ) ^ (2 : ℕ) = (t : ℂ) ^ (s - 1) := by
  rw [← Complex.cpow_natCast (t : ℂ) 2, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht)]
  congr 1; push_cast; ring

/-- Mellin integral representation of `barnesZeta ![α, β] (γ : ℂ) s` in terms of
`Real.barnesGeneratingKernel` for `2 < s.re`, `s ∉ ℤ_{\ge 1}`, and `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_eq_mellin_of_two_lt_re {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ))
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ) := by
  have hω : ∀ i : Fin 2, 0 < ![α, β] i := by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα, hβ]
  rw [barnesZeta_eq_mellin_of_pos hω (a := (γ : ℂ)) (by simpa using hγ) (by simpa using hs2) hs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Real.barnesGeneratingKernel_of_ne_zero γ hα hβ ht.ne', barnesKernel_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_neg]
  rw [← cpow_sub_three_mul_sq ht.ne' s]; ring

/-- Explicit exponential Mellin integral representation of `barnesZeta ![α, β] (γ : ℂ) s`
for `2 < s.re`, `s ∉ ℤ_{\ge 1}`, and `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_eq_integral_exp_of_two_lt_re {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ))
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * (Real.exp (-γ * t) : ℂ) /
            ((1 - (Real.exp (-α * t) : ℂ)) * (1 - (Real.exp (-β * t) : ℂ))) := by
  rw [barnesZeta_finTwo_eq_mellin_of_two_lt_re hs2 hs hγ hα hβ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Real.barnesGeneratingKernel_of_ne_zero γ hα hβ ht.ne']
  push_cast
  rw [← cpow_sub_three_mul_sq ht.ne' s]; ring

private def finTwoFunNatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun n := (n 0, n 1)
  invFun p := ![p.1, p.2]
  left_inv n := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma hasSum_barnesZeta_finTwo_prod {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ))
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    HasSum (fun p : ℕ × ℕ ↦ 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ s)
      (barnesZeta ![α, β] (γ : ℂ) s) := by
  have hω : ∀ i : Fin 2, 0 < ![α, β] i := by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα, hβ]
  have hsum := hasSum_barnesZeta_of_pos hω (a := (γ : ℂ)) (by simpa using hγ)
    (by simpa using hs2) hs
  refine ((Equiv.hasSum_iff finTwoFunNatEquiv.symm).mpr hsum).congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, finTwoFunNatEquiv, Equiv.coe_fn_symm_mk, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_div, Complex.cpow_neg]
  push_cast; ring_nf

/-- Double `tsum` Dirichlet series representation of `barnesZeta ![α, β] (γ : ℂ) s` over
`ℕ × ℕ` for `2 < s.re`, `s ∉ ℤ_{\ge 1}`, and `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_eq_tsum_of_two_lt_re {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ))
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) s =
      ∑' p : ℕ × ℕ, 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ s :=
  (hasSum_barnesZeta_finTwo_prod hs2 hs hγ hα hβ).tsum_eq.symm

/-- Iterated double Dirichlet series representation of `barnesZeta ![α, β] (γ : ℂ) s`
for `2 < s.re`, `s ∉ ℤ_{\ge 1}`, and `γ, α, β > 0`. -/
theorem barnesZeta_finTwo_eq_iterated_tsum_of_two_lt_re {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ))
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta ![α, β] (γ : ℂ) s =
      ∑' m : ℕ, ∑' n : ℕ, 1 / ((γ + (m : ℝ) * α + (n : ℝ) * β : ℝ) : ℂ) ^ s := by
  have hs_prod := hasSum_barnesZeta_finTwo_prod hs2 hs hγ hα hβ
  rw [← hs_prod.tsum_eq, hs_prod.summable.tsum_prod]

private lemma ofReal_mul_cpow_eq {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    ((c : ℂ) * w) ^ z = (c : ℂ) ^ z * w ^ z := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hw), Complex.cpow_def_of_ne_zero hc0,
    Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hc hw, ← Complex.exp_add]
  congr 1; rw [← Complex.ofReal_log hc.le]; ring

/-- Complex `s`-derivative of `(x : ℂ) ^ (-s)` for positive real `x`. -/
theorem hasDerivAt_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (-z)) (-(Real.log x : ℂ) * (x : ℂ) ^ (-s)) s := by
  have hd := (hasDerivAt_neg s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  rw [← Complex.ofReal_log hx.le] at hd; exact hd.congr_deriv (by ring)

/-- Global scaling homogeneity `barnesZeta (c • ω) (c * a) s = c ^ (-s) * barnesZeta ω a s`
for `0 < c`, `∀ i, 0 < ω i`, `0 < a.re`, and `s ∉ ℤ_{\ge 1}`. -/
theorem barnesZeta_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {a s : ℂ} (ha : 0 < a.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (c • ω) ((c : ℂ) * a) s = (c : ℂ) ^ (-s) * barnesZeta ω a s := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hωc : ∀ i, 0 < (c • ω) i := fun i ↦ mul_pos hc (hω i)
  have hca_re : 0 < ((c : ℂ) * a).re := by simpa [Complex.mul_re] using mul_pos hc ha
  have ha_eff : 0 < (barnesEffectiveOffset ω a).re := by
    rwa [barnesEffectiveOffset_of_nonneg fun i ↦ (hω i).le]
  have hca_eff : 0 < (barnesEffectiveOffset (c • ω) ((c : ℂ) * a)).re := by
    rwa [barnesEffectiveOffset_of_nonneg fun i ↦ (hωc i).le]
  have hf := analyticOnNhd_barnesZeta_of_ne_nat (fun i ↦ (hωc i).ne') hca_eff
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (c : ℂ) ^ (-z) * barnesZeta ω a z) U :=
    ((DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (hasDerivAt_ofReal_cpow_neg hc z).differentiableAt.differentiableWithinAt)
      isOpen_univ).mono (Set.subset_univ U)).mul
      (analyticOnNhd_barnesZeta_of_ne_nat (fun i ↦ (hω i).ne') ha_eff)
  let d : ℕ := Fintype.card ι
  have hmid : ((d : ℂ) + 1 / 2) ∈ U :=
    (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta (c • ω) ((c : ℂ) * a) =ᶠ[𝓝 ((d : ℂ) + 1 / 2)]
      fun z : ℂ ↦ (c : ℂ) ^ (-z) * barnesZeta ω a z := by
    filter_upwards [Metric.ball_mem_nhds ((d : ℂ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball hz
    rw [barnesZeta_eq_tsum_of_pos hωc hca_re (by simpa [d] using hz_gt) hz_ne,
      barnesZeta_eq_tsum_of_pos hω ha (by simpa [d] using hz_gt) hz_ne, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    let w : ℂ := a + ∑ i : ι, (n i : ℂ) * (ω i : ℂ)
    have hw_re : 0 < w.re := by
      simp only [w, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
      exact add_pos_of_pos_of_nonneg ha
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hω i).le)
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have hsum_eq : (c : ℂ) * a + ∑ i : ι, (n i : ℂ) * ((c • ω) i : ℂ) = (c : ℂ) * w := by
      simp only [w, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, ofReal_mul_cpow_eq hc hw_ne (-z)]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_barnesZetaDomain hmid hev hs

/-- Two-dimensional scaling homogeneity for `barnesZeta ![α, β] (γ : ℂ) s`. -/
theorem barnesZeta_finTwo_smul {c : ℝ} (hc : 0 < c) {γ α β : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![c * α, c * β] ((c * γ : ℝ) : ℂ) s =
      (c : ℂ) ^ (-s) * barnesZeta ![α, β] (γ : ℂ) s := by
  have hsm : c • ![α, β] = ![c * α, c * β] := by ext i; fin_cases i <;> simp
  rw [← hsm, Complex.ofReal_mul]
  exact barnesZeta_smul hc (fun i ↦ by fin_cases i <;> assumption) (by simpa using hγ) hs

private def modDivProdEquiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (ℕ × ℕ) ≃ (Fin b × Fin a) × (ℕ × ℕ) where
  toFun p := ((⟨p.1 % b, Nat.mod_lt p.1 hb⟩, ⟨p.2 % a, Nat.mod_lt p.2 ha⟩), (p.1 / b, p.2 / a))
  invFun q := (b * q.2.1 + q.1.1.val, a * q.2.2 + q.1.2.val)
  left_inv p := Prod.ext (Nat.div_add_mod p.1 b) (Nat.div_add_mod p.2 a)
  right_inv q := by
    rcases q with ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, ⟨M, N⟩⟩
    ext <;> simp [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk,
      Nat.mul_add_div hb, Nat.mul_add_div ha, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hk]

/-- Global two-dimensional sublattice distribution identity for `barnesZeta` on
`ℂ \ ℤ_{\ge 1}`. -/
theorem barnesZeta_finTwo_eq_sum_mod {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![α, β] (γ : ℂ) s =
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        barnesZeta ![(b : ℝ) * α, (a : ℝ) * β]
          ((γ + (j : ℝ) * α + (k : ℝ) * β : ℝ) : ℂ) s := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha_eff : 0 < (barnesEffectiveOffset ![α, β] (γ : ℂ)).re := by
    rw [barnesEffectiveOffset_of_nonneg (by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα.le, hβ.le])]
    simpa using hγ
  have hf := analyticOnNhd_barnesZeta_of_ne_nat
    (by rintro (⟨⟨_ | _⟩⟩) <;> simp [hα.ne', hβ.ne']) ha_eff
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
      barnesZeta ![(b : ℝ) * α, (a : ℝ) * β]
        ((γ + (j : ℝ) * α + (k : ℝ) * β : ℝ) : ℂ) z) U :=
    Finset.analyticOnNhd_fun_sum _ fun j _ ↦ Finset.analyticOnNhd_fun_sum _ fun k _ ↦
      analyticOnNhd_barnesZeta_of_ne_nat
        (by rintro (⟨⟨_ | _⟩⟩) <;> simp [(mul_pos hbR hα).ne', (mul_pos haR hβ).ne'])
        (by
          have hnn : ∀ i : Fin 2, 0 ≤ ![(b : ℝ) * α, (a : ℝ) * β] i := by
            rintro (⟨⟨_ | _⟩⟩) <;> simp [(mul_pos hbR hα).le, (mul_pos haR hβ).le]
          rw [barnesEffectiveOffset_of_nonneg hnn]
          simpa using add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hγ
            (mul_nonneg (Nat.cast_nonneg j) hα.le)) (mul_nonneg (Nat.cast_nonneg k) hβ.le))
  have hmid : (((2 : ℕ) : ℂ) + 1 / 2) ∈ U :=
    (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta ![α, β] (γ : ℂ) =ᶠ[𝓝 (((2 : ℕ) : ℂ) + 1 / 2)] fun z : ℂ ↦
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        barnesZeta ![(b : ℝ) * α, (a : ℝ) * β]
          ((γ + (j : ℝ) * α + (k : ℝ) * β : ℝ) : ℂ) z := by
    filter_upwards [Metric.ball_mem_nhds (((2 : ℕ) : ℂ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball hz
    have hz2 : 2 < z.re := by simpa using hz_gt
    let e := modDivProdEquiv ha hb
    let F : ℕ × ℕ → ℂ := fun p ↦ 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ z
    have hsum_e : Summable (F ∘ e.symm) :=
      e.symm.summable_iff.mpr (hasSum_barnesZeta_finTwo_prod hz2 hz_ne hγ hα hβ).summable
    have hprod := hsum_e.tsum_prod
    dsimp only [Function.comp_apply] at hprod
    rw [barnesZeta_finTwo_eq_tsum_of_two_lt_re hz2 hz_ne hγ hα hβ, ← Equiv.tsum_eq e.symm F,
      hprod, tsum_fintype, Fintype.sum_prod_type]
    simp only [F, e, modDivProdEquiv, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ y : Fin a, ∑' c : ℕ × ℕ,
      1 / ((γ + ((b * c.1 + j : ℕ) : ℝ) * α + ((a * c.2 + (y : ℕ) : ℕ) : ℝ) * β : ℝ) : ℂ) ^ z)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑' c : ℕ × ℕ,
      1 / ((γ + ((b * c.1 + j : ℕ) : ℝ) * α + ((a * c.2 + k : ℕ) : ℝ) * β : ℝ) : ℂ) ^ z)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 0 < γ + (j : ℝ) * α + (k : ℝ) * β := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hγ (mul_nonneg (Nat.cast_nonneg j) hα.le))
      (mul_nonneg (Nat.cast_nonneg k) hβ.le)
    rw [barnesZeta_finTwo_eq_tsum_of_two_lt_re hz2 hz_ne hpos
      (mul_pos hbR hα) (mul_pos haR hβ)]
    exact tsum_congr fun q ↦ by congr 3; push_cast; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_barnesZetaDomain hmid hev hs

/-- Global complex differentiability of `lerchZeta 0 w` at every `s ≠ 1` for `0 < w`. -/
theorem differentiableAt_lerchZeta_zero {w : ℝ} (hw : 0 < w) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (lerchZeta 0 w) s := by
  have hw₀ : 0 < w - (Nat.ceil (w - 1) : ℝ) := by
    by_cases hle : w ≤ 1
    · simp [Nat.ceil_eq_zero.mpr (by linarith : w - 1 ≤ 0), hw]
    · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ w - 1 by linarith)]
  rw [funext (lerchZeta_of_int (α := 0) ⟨0, by norm_num⟩ hw)]
  exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub (DifferentiableAt.fun_sum fun k _ ↦
    (hasDerivAt_ofReal_cpow_neg (by positivity) s).differentiableAt)

/-- Cancellation of the initial-term shift between `lerchZeta 0 w` and `HurwitzZeta.hurwitzZeta`
for `w ∈ Set.Ioc 0 2`. -/
theorem lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta {w : ℝ}
    (hw : w ∈ Ioc (0 : ℝ) 2) (s : ℂ) :
    lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s =
      HurwitzZeta.hurwitzZeta (w : UnitAddCircle) (s - 1) +
        ((1 - w : ℝ) : ℂ) * HurwitzZeta.hurwitzZeta (w : UnitAddCircle) s := by
  by_cases hw1 : w ≤ 1
  · rw [lerchZeta_zero_eq_hurwitzZeta ⟨hw.1, hw1⟩ (s - 1),
      lerchZeta_zero_eq_hurwitzZeta ⟨hw.1, hw1⟩ s]
  · push Not at hw1
    let w₀ : ℝ := w - 1
    have hw₀ : w₀ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hw.2]⟩
    have hw_eq : w = w₀ + 1 := by simp [w₀]
    rw [hw_eq, AddCircle.coe_add_period,
      lerchZeta_beta_add_one_of_int (α := 0) ⟨0, by norm_num⟩ hw₀.1 (s - 1),
      lerchZeta_beta_add_one_of_int (α := 0) ⟨0, by norm_num⟩ hw₀.1 s,
      lerchZeta_zero_eq_hurwitzZeta hw₀ (s - 1), lerchZeta_zero_eq_hurwitzZeta hw₀ s]
    have hpow : (w₀ : ℂ) * (w₀ : ℂ) ^ (-s) = (w₀ : ℂ) ^ (-(s - 1)) := by
      nth_rw 1 [← cpow_one (w₀ : ℂ)]
      rw [← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hw₀.1.ne')]; congr 1; ring
    rw [show ((1 - (w₀ + 1) : ℝ) : ℂ) = -(w₀ : ℂ) by push_cast; ring, ← hpow]; ring

private def antidiagSigmaEquiv : (ℕ × ℕ) ≃ Σ ν : ℕ, Fin (ν + 1) where
  toFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  invFun x := (x.2.val, x.1 - x.2.val)
  left_inv q := by ext <;> simp
  right_inv x := by
    rcases x with ⟨ν, ⟨M, hM⟩⟩
    have haux : ∀ (ν' : ℕ) (_ : M + (ν - M) = ν') (h1 : M < M + (ν - M) + 1) (h2 : M < ν' + 1),
        (⟨M + (ν - M), ⟨M, h1⟩⟩ : Σ n : ℕ, Fin (n + 1)) = ⟨ν', ⟨M, h2⟩⟩ := by
      rintro _ rfl _ _; rfl
    exact haux ν (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hM)) _ hM

private lemma tsum_antidiag_cpow {w : ℝ} (hw : 0 < w) {s : ℂ} (hs2 : 2 < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    (∑' q : ℕ × ℕ, 1 / ((((q.1 + q.2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s) =
      lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s := by
  let F : ℕ × ℕ → ℂ := fun q ↦ 1 / ((((q.1 + q.2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s
  have hsum_pair : Summable F := by
    simpa [F, one_mul, add_assoc, add_comm w] using
      (hasSum_barnesZeta_finTwo_prod hs2 hs hw zero_lt_one zero_lt_one).summable
  have hprod := (antidiagSigmaEquiv.symm.summable_iff.mpr hsum_pair).tsum_sigma
  dsimp only [Function.comp_apply] at hprod
  change ∑' q, F q = _
  rw [← Equiv.tsum_eq antidiagSigmaEquiv.symm F, hprod]
  have hinner : ∀ ν : ℕ, (∑' i : Fin (ν + 1), F (antidiagSigmaEquiv.symm ⟨ν, i⟩)) =
      1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ (s - 1) +
        ((1 - w : ℝ) : ℂ) * (1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ s) := fun ν ↦ by
    have hconst : ∀ i : Fin (ν + 1), F (antidiagSigmaEquiv.symm ⟨ν, i⟩) =
        1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ s := fun i ↦ by
      simp only [F, antidiagSigmaEquiv, Equiv.coe_fn_symm_mk]
      rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    set z : ℂ := (((ν : ℝ) + w : ℝ) : ℂ)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hzpow : z * (1 / z ^ s) = 1 / z ^ (s - 1) := by
      rw [one_div, one_div, ← cpow_neg, ← cpow_neg]
      nth_rw 1 [← cpow_one z]; rw [← cpow_add _ _ hz]; congr 1; ring
    rw [show ((ν + 1 : ℕ) : ℂ) = z + ((1 - w : ℝ) : ℂ) by dsimp only [z]; push_cast; ring,
      add_mul, hzpow]
  simp_rw [hinner]
  have hs1 : HasSum (fun ν : ℕ ↦ 1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ (s - 1))
      (lerchZeta 0 w (s - 1)) := by
    simpa using hasSum_lerchZeta_of_one_lt_re 0 hw (s := s - 1) (by simp; linarith)
  have hs2' : HasSum (fun ν : ℕ ↦ 1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ s) (lerchZeta 0 w s) := by
    simpa using hasSum_lerchZeta_of_one_lt_re 0 hw (s := s) (by linarith)
  exact (hs1.add (hs2'.mul_left ((1 - w : ℝ) : ℂ))).tsum_eq

/-- Complex derivative of the integer-period Lerch zeta combination away from `{1, 2}`. -/
theorem hasDerivAt_barnesLerchSum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ)
    {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    HasDerivAt
      (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z))
      ((-(Real.log ((a * b : ℕ) : ℝ) : ℂ) * (((a * b : ℕ) : ℂ) ^ (-s))) *
          (∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s)) +
        (((a * b : ℕ) : ℂ) ^ (-s)) *
          ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (deriv (lerchZeta 0 w) (s - 1) + ((1 - w : ℝ) : ℂ) * deriv (lerchZeta 0 w) s)) s := by
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hpref : HasDerivAt (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)))
      (-(Real.log ((a * b : ℕ) : ℝ) : ℂ) * (((a * b : ℕ) : ℂ) ^ (-s))) s := by
    simpa only [Complex.ofReal_natCast] using hasDerivAt_ofReal_cpow_neg habR s
  refine hpref.mul (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_)
  set w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
  have hw : 0 < w := div_pos (by positivity) habR
  have hs2' : s - 1 ≠ 1 := fun h ↦ hs2 (by linear_combination h)
  exact (((differentiableAt_lerchZeta_zero hw hs2').hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const 1)).congr_deriv (mul_one _)).add
    ((differentiableAt_lerchZeta_zero hw hs1).hasDerivAt.const_mul _)

/-- Global integer-period reduction of `barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) s` to a finite
sum of shifted Hurwitz/Lerch zeta combinations on `ℂ \ ℤ_{\ge 1}`. -/
theorem barnesZeta_finTwo_nat_eq_sum_lerchZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) s =
      (((a * b : ℕ) : ℂ) ^ (-s)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s) := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hω_ne : ∀ i : Fin 2, ![(a : ℝ), (b : ℝ)] i ≠ 0 := by
    rintro (⟨⟨_ | _⟩⟩) <;> simp [haR.ne', hbR.ne']
  have ha_eff : 0 < (barnesEffectiveOffset ![(a : ℝ), (b : ℝ)] (γ : ℂ)).re := by
    rw [barnesEffectiveOffset_of_nonneg (by rintro (⟨⟨_ | _⟩⟩) <;> simp [haR.le, hbR.le])]
    simpa using hγ
  have hf := analyticOnNhd_barnesZeta_of_ne_nat hω_ne ha_eff
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)) *
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
        (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z)) U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hz ↦ (hasDerivAt_barnesLerchSum ha hb hγ (by simpa using hz 1 le_rfl)
        (by simpa using hz 2 (by decide))).differentiableAt.differentiableWithinAt)
      isOpen_barnesZetaDomain
  have hmid : (((2 : ℕ) : ℂ) + 1 / 2) ∈ U :=
    (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) =ᶠ[𝓝 (((2 : ℕ) : ℂ) + 1 / 2)]
      fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z) := by
    filter_upwards [Metric.ball_mem_nhds (((2 : ℕ) : ℂ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball hz
    have hz2 : 2 < z.re := by simpa using hz_gt
    rw [barnesZeta_finTwo_eq_sum_mod ha hb hγ haR hbR hz_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    set w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
    have hw : 0 < w := div_pos (by positivity) habR
    rw [show γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ) = ((a * b : ℕ) : ℝ) * w by
        dsimp only [w]; field_simp [habR.ne'],
      show (b : ℝ) * (a : ℝ) = ((a * b : ℕ) : ℝ) * 1 by push_cast; ring,
      show (a : ℝ) * (b : ℝ) = ((a * b : ℕ) : ℝ) * 1 by push_cast; ring,
      barnesZeta_finTwo_smul habR hw zero_lt_one zero_lt_one hz_ne, Complex.ofReal_natCast,
      barnesZeta_finTwo_eq_tsum_of_two_lt_re hz2 hz_ne hw zero_lt_one zero_lt_one,
      ← tsum_antidiag_cpow hw hz2 hz_ne]
    congr 1; exact tsum_congr fun q ↦ by congr 3; push_cast; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_barnesZetaDomain hmid hev hs

/-- Complex `s`-derivative of `barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ)` on `ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_finTwo_nat_eq_sum_lerchZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (fun z : ℂ ↦ barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) z) s =
      -(Real.log ((a * b : ℕ) : ℝ) : ℂ) * barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) s +
        (((a * b : ℕ) : ℂ) ^ (-s)) *
          ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (deriv (lerchZeta 0 w) (s - 1) + ((1 - w : ℝ) : ℂ) * deriv (lerchZeta 0 w) s) := by
  have hev : (fun z : ℂ ↦ barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) z) =ᶠ[𝓝 s] fun z : ℂ ↦
      (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z) :=
    Filter.eventually_of_mem (isOpen_barnesZetaDomain.mem_nhds hs) fun _ hz ↦
      barnesZeta_finTwo_nat_eq_sum_lerchZeta ha hb hγ hz
  rw [hev.deriv_eq, (hasDerivAt_barnesLerchSum ha hb hγ (by simpa using hs 1 le_rfl)
      (by simpa using hs 2 (by decide))).deriv, mul_assoc (-(Real.log ((a * b : ℕ) : ℝ) : ℂ)),
    ← barnesZeta_finTwo_nat_eq_sum_lerchZeta ha hb hγ hs]

/-- Global integer-period decomposition of `barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) s` directly
into `HurwitzZeta.hurwitzZeta` whenever `0 < γ ≤ a + b`. -/
theorem barnesZeta_finTwo_nat_eq_sum_hurwitzZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ (a : ℝ) + (b : ℝ)) {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![(a : ℝ), (b : ℝ)] (γ : ℂ) s =
      (((a * b : ℕ) : ℂ) ^ (-s)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (HurwitzZeta.hurwitzZeta (w : UnitAddCircle) (s - 1) +
            ((1 - w : ℝ) : ℂ) * HurwitzZeta.hurwitzZeta (w : UnitAddCircle) s) := by
  rw [barnesZeta_finTwo_nat_eq_sum_lerchZeta ha hb hγ hs]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hj hk
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hj_le : (j : ℝ) ≤ (b : ℝ) - 1 := by linarith [show (j : ℝ) + 1 ≤ b by exact_mod_cast hj]
  have hk_le : (k : ℝ) ≤ (a : ℝ) - 1 := by linarith [show (k : ℝ) + 1 ≤ a by exact_mod_cast hk]
  exact lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta
    ⟨div_pos (by positivity) habR, (div_le_iff₀ habR).mpr (by push_cast; nlinarith)⟩ s

/-- Unit-period Riemann zeta specialization `barnesZeta ![1, 1] 1 s = riemannZeta (s - 1)` on
`ℂ \ ℤ_{\ge 1}`. -/
theorem barnesZeta_finTwo_one_one_one {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![1, 1] 1 s = riemannZeta (s - 1) := by
  have h := barnesZeta_finTwo_nat_eq_sum_lerchZeta (a := 1) (b := 1) le_rfl le_rfl zero_lt_one hs
  norm_num at h; rw [h, lerchZeta_zero_one_eq_riemannZeta]

/-- Derivative of the unit-period two-dimensional Barnes zeta function:
`deriv (barnesZeta ![1, 1] 1) s = deriv riemannZeta (s - 1)` on `ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_finTwo_one_one_one {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (barnesZeta ![1, 1] 1) s = deriv riemannZeta (s - 1) := by
  have hs2 : s - 1 ≠ 1 := fun h ↦ hs 2 (by decide) (by linear_combination h)
  have hev : barnesZeta ![1, 1] 1 =ᶠ[𝓝 s] fun w : ℂ ↦ riemannZeta (w - 1) :=
    Filter.eventually_of_mem (isOpen_barnesZetaDomain.mem_nhds hs) fun _ hw ↦
      barnesZeta_finTwo_one_one_one hw
  rw [hev.deriv_eq]
  exact (((differentiableAt_riemannZeta hs2).hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const 1)).congr_deriv (mul_one _)).deriv

/-- Period-2 parity sum corollary:
`barnesZeta ![2, 2] 1 s + barnesZeta ![2, 2] 3 s = (1 - 2 ^ (1 - s)) * riemannZeta (s - 1)`
on `ℂ \ ℤ_{\ge 1}`. -/
theorem barnesZeta_finTwo_one_two_two_add_three_two_two {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta ![2, 2] 1 s + barnesZeta ![2, 2] 3 s =
      (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta (s - 1) := by
  have hmod := barnesZeta_finTwo_eq_sum_mod (a := 2) (b := 2) (by decide) (by decide)
    zero_lt_one zero_lt_one zero_lt_one hs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hmod
  norm_num at hmod
  have h222 : barnesZeta ![2, 2] 2 s = (2 : ℂ) ^ (-s) * riemannZeta (s - 1) := by
    have hsm := barnesZeta_finTwo_smul (c := 2) zero_lt_two zero_lt_one zero_lt_one zero_lt_one hs
    norm_num at hsm; rw [hsm, barnesZeta_finTwo_one_one_one hs]
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    nth_rw 1 [← Complex.cpow_one (2 : ℂ)]; rw [← Complex.cpow_add _ _ two_ne_zero, sub_eq_add_neg]
  rw [barnesZeta_finTwo_one_one_one hs, h222] at hmod
  linear_combination -hmod - riemannZeta (s - 1) * hpow

end PaperLib.BarnesZeta
