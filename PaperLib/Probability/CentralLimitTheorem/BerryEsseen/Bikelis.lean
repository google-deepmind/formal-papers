module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.EsscherTilting
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bikelis's Non-Uniform Berry–Esseen Inequality

This module proves Bikelis's (1966) non-uniform Berry–Esseen inequality for standardized sums of
i.i.d. real random variables with finite `(2 + δ)`-th moment (`0 < δ ≤ 1`):
`|P((σ √n)⁻¹ ∑_{j < n} (X j - E[X 0]) ≤ t) - Φ(t)| ≤
  1000000 * E[|X 0 - E[X 0]| ^ (2 + δ)] / (σ ^ (2 + δ) * n ^ (δ / 2) * (1 + |t|) ^ (2 + δ))`.

## Main declarations

* `ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_nonuniform`:
  Bikelis's non-uniform Berry–Esseen inequality for i.i.d. real random variables with finite
  `(2 + δ)`-th moment (`0 < δ ≤ 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Truncation and Fuk–Nagaev Tail Estimates -/

private lemma continuous_abs_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun x : ℝ ↦ |x| ^ p :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hp

private lemma mul_rpow_one_add {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    x * x ^ (1 + δ) = x ^ (2 + δ) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring

private lemma sq_mul_rpow {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    x ^ 2 * x ^ δ = x ^ (2 + δ) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0)]
  · rw [← Real.rpow_two x, ← Real.rpow_add hx]

private lemma sqrt_nat_rpow_two_add {n : ℕ} {δ : ℝ} (hn : (0 : ℝ) < n) :
    (√(n : ℝ)) ^ (2 + δ) = (n : ℝ) * (n : ℝ) ^ (δ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, show (1 / 2 : ℝ) * (2 + δ) = 1 + δ / 2 by ring,
    Real.rpow_add hn, Real.rpow_one]

private lemma abs_exp_sub_quadratic_le {a y u δ : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hu : |u| ≤ y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |Real.exp (a * u) - (1 + a * u + (a * u) ^ 2 / 2)| ≤
      (Real.exp (a * y) / y ^ (2 + δ)) * |u| ^ (2 + δ) := by
  have h := abs_exp_sub_sum_range_rpow_le (m := 3) (p := 2 + δ) (b := a * y) (v := a * u)
    (by linarith) (by push_cast; linarith) (mul_pos ha hy)
    (by rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hu ha.le)
  rw [show ∑ j ∈ Finset.range 3, (a * u) ^ j / (j.factorial : ℝ) = 1 + a * u + (a * u) ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial],
    abs_mul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne', Real.div_rpow (abs_nonneg u) hy.le] at h
  exact h.trans_eq (by ring)

private lemma exp_quarter_ge_poly (t : ℝ) : 1 + t ^ 2 / 4 + t ^ 4 / 32 ≤ Real.exp (t ^ 2 / 4) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t ^ 2 / 4) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at h
  linarith

private lemma exp_neg_quarter_le_div {t δ : ℝ} (ht : 0 ≤ t) (hδ1 : δ ≤ 1) :
    Real.exp (-(t ^ 2 / 4)) ≤ 32 / (1 + t) ^ (2 + δ) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), mul_comm]
  have hcube : (1 + t) ^ (2 + δ) ≤ (1 + t) ^ 3 := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1 : ℝ) ≤ 1 + t) (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))
  have hexp : (1 + t) ^ 3 ≤ 32 * Real.exp (t ^ 2 / 4) := by
    nlinarith [exp_quarter_ge_poly t, sq_nonneg (t ^ 2 - t / 2), sq_nonneg (t - 3 / 2), sq_nonneg t]
  calc (1 + t) ^ (2 + δ) * Real.exp (-(t ^ 2 / 4))
      ≤ (32 * Real.exp (t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by gcongr; exact hcube.trans hexp
    _ = 32 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma one_add_rpow_le_quarter_rpow {t δ : ℝ} (ht : 4 < t)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : (1 + t) ^ (2 + δ) ≤ 125 * (t / 4) ^ (2 + δ) := by
  have h1 := Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 5 * (t / 4))
    (by linarith : 0 ≤ 2 + δ)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h5 : (5 : ℝ) ^ (2 + δ) ≤ 125 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
      (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))).trans_eq
      (by rw [Real.rpow_natCast]; norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (by linarith) _))

private lemma abs_measureReal_sub_le_of_eq_on {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B E : Set Ω} (hAB : A ∩ E = B ∩ E) :
    |P.real A - P.real B| ≤ P.real Eᶜ := by
  have h (X Y : Set Ω) (hXY : X ∩ E = Y ∩ E) : P.real X ≤ P.real Y + P.real Eᶜ :=
    calc P.real X ≤ P.real (X ∩ E ∪ Eᶜ) := measureReal_mono fun ω hω ↦ by
            by_cases hE : ω ∈ E <;> [exact Or.inl ⟨hω, hE⟩; exact Or.inr hE]
      _ ≤ P.real (X ∩ E) + P.real Eᶜ := measureReal_union_le _ _
      _ ≤ P.real Y + P.real Eᶜ := by
            rw [hXY]; exact add_le_add (measureReal_mono inter_subset_left) le_rfl
  exact abs_sub_le_iff.mpr ⟨by linarith [h A B hAB], by linarith [h B A hAB.symm]⟩

private lemma abs_measureReal_sub_cdf_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) (ν : Measure ℝ)
    (x : ℝ) : |P.real s - cdf ν x| ≤ 1 := by
  have hle : P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  rw [abs_le]; constructor <;>
    linarith [measureReal_nonneg (μ := P) (s := s),
      ProbabilityTheory.cdf_nonneg ν x, ProbabilityTheory.cdf_le_one ν x]

private lemma abs_sub_rpow_le_four_mul_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : ℝ) :
    |x - y| ^ (2 + δ) ≤ 4 * (|x| ^ (2 + δ) + |y| ^ (2 + δ)) := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_sub x y) (by linarith : 0 ≤ 2 + δ)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ 2 + δ)).2
    (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hsum : (|x| + |y|) ^ (2 + δ) =
      (2 : ℝ) ^ (2 + δ) * (1 / 2 * |x| + 1 / 2 * |y|) ^ (2 + δ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h2p : (2 : ℝ) ^ (2 + δ) ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))).trans_eq
      (by rw [Real.rpow_natCast]; norm_num)
  exact (h1.trans_eq hsum).trans ((mul_le_mul h2p hconv (by positivity) (by norm_num)).trans_eq
    (by ring))

private lemma integrable_of_bound_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} {y : ℝ} (hZ : AEMeasurable Z P) (hbd : ∀ ω, |Z ω| ≤ y)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun ω ↦ f (Z ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -y) (b := y)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp_aemeasurable hZ).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC (Z ω) (abs_le.mp (hbd ω)))

private lemma bikelis_case_fukNagaev
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {barξ : ℕ → Ω → ℝ} {n : ℕ} {δ t γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 4 < t) (hn : 1 ≤ n)
    (hind : iIndepFun barξ P) (hident : ∀ j : ℕ, IdentDistrib (barξ j) (barξ 0) P P)
    (hbd : ∀ j ω, |barξ j ω| ≤ t / 4)
    (hmean : |∫ ω, barξ 0 ω ∂P| ≤ γ / ((n : ℝ) * (t / 4) ^ (1 + δ)))
    (hsq : ∫ ω, barξ 0 ω ^ 2 ∂P ≤ 1 / (n : ℝ))
    (hrpow : ∫ ω, |barξ 0 ω| ^ (2 + δ) ∂P ≤ γ / (n : ℝ))
    (hγ_pos : 0 < γ) (hγ_lo : (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4)) ≤ γ)
    (hγ_hi : γ < (1 / 1000 : ℝ) * (t / 4) ^ (2 + δ)) :
    |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)| ≤
      288000 * γ / (1 + t) ^ (2 + δ) := by
  let y : ℝ := t / 4
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hy_rp : 0 < y ^ (2 + δ) := Real.rpow_pos_of_pos hy_pos _
  have h1t_p : 0 < (1 + t) ^ (2 + δ) := Real.rpow_pos_of_pos (by linarith) _
  have hexp_half : Real.exp (-(t ^ 2 / 2)) ≤ 32000 * γ / (1 + t) ^ (2 + δ) :=
    calc Real.exp (-(t ^ 2 / 2)) = Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1000 * γ) * (32 / (1 + t) ^ (2 + δ)) := by
          gcongr; · linarith
          · exact exp_neg_quarter_le_div (by linarith) hδ1
      _ = 32000 * γ / (1 + t) ^ (2 + δ) := by ring
  have hgauss : 1 - cdf (gaussianReal 0 1) t ≤ 32000 * γ / (1 + t) ^ (2 + δ) :=
    (one_sub_cdf_gaussianReal_le_exp (by linarith)).trans hexp_half
  let L : ℝ := y ^ (2 + δ) / γ
  have hL_gt1 : 1 < L := by dsimp [L]; rw [one_lt_div hγ_pos]; linarith
  let lam : ℝ := min t (y⁻¹ * Real.log L)
  have hlam_pos : 0 < lam :=
    lt_min (by linarith) (mul_pos (inv_pos.mpr hy_pos) (Real.log_pos hL_gt1))
  have hlam_le_t : lam ≤ t := min_le_left _ _
  have hlam_y : lam * y ≤ Real.log L :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hy_pos.le).trans_eq (by field_simp [hy_pos.ne'])
  have hexp_lam_y : Real.exp (lam * y) ≤ L :=
    (Real.exp_le_exp.mpr hlam_y).trans_eq (Real.exp_log (by linarith))
  have hbar_int (j : ℕ) : Integrable (fun ω ↦ Real.exp (lam * barξ j ω)) P :=
    integrable_of_bound_abs_le (hident j).aemeasurable_fst (hbd j)
      (f := fun u : ℝ ↦ Real.exp (lam * u)) (by fun_prop)
  have hmgf_one : ∫ ω, Real.exp (lam * barξ 0 ω) ∂P ≤ Real.exp ((2 + lam ^ 2 / 2) / (n : ℝ)) := by
    have h1 := integrable_of_bound_abs_le (hident 0).aemeasurable_fst (hbd 0)
      (f := fun u : ℝ ↦ u) continuous_id
    have h2 := integrable_of_bound_abs_le (hident 0).aemeasurable_fst (hbd 0) (continuous_pow 2)
    have hr := integrable_of_bound_abs_le (hident 0).aemeasurable_fst (hbd 0)
      (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ))
    have hi12 : Integrable (fun ω ↦ 1 + lam * barξ 0 ω) P :=
      (integrable_const (1 : ℝ)).add (h1.const_mul lam)
    have hi123 : Integrable (fun ω ↦ 1 + lam * barξ 0 ω + (lam ^ 2 / 2) * barξ 0 ω ^ 2) P :=
      hi12.add (h2.const_mul (lam ^ 2 / 2))
    have hi4 : Integrable (fun ω ↦ 1 + lam * barξ 0 ω + (lam ^ 2 / 2) * barξ 0 ω ^ 2 +
        (Real.exp (lam * y) / y ^ (2 + δ)) * |barξ 0 ω| ^ (2 + δ)) P := hi123.add (hr.const_mul _)
    have hint_le := integral_mono (hbar_int 0) hi4 fun ω ↦ by
      have hle := (abs_le.mp (abs_exp_sub_quadratic_le hlam_pos hy_pos (hbd 0 ω) hδ0.le hδ1)).2
      linarith [show (lam * barξ 0 ω) ^ 2 / 2 = lam ^ 2 / 2 * barξ 0 ω ^ 2 by ring]
    rw [integral_add hi123 (hr.const_mul _), integral_add hi12 (h2.const_mul _),
      integral_add (integrable_const _) (h1.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
    have ht1 : lam * ∫ ω, barξ 0 ω ∂P ≤ 1 / (n : ℝ) := by
      have hlyL : lam * y ≤ L :=
        hlam_y.trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)])
      calc lam * ∫ ω, barξ 0 ω ∂P ≤ lam * (γ / ((n : ℝ) * y ^ (1 + δ))) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmean) hlam_pos.le
        _ = (lam * y) * (γ / y ^ (2 + δ)) / (n : ℝ) := by
            rw [← mul_rpow_one_add hy_pos.le hδ0.le]
            field_simp [hn_pos.ne', hy_pos.ne', (Real.rpow_pos_of_pos hy_pos (1 + δ)).ne']
        _ ≤ L * (γ / y ^ (2 + δ)) / (n : ℝ) := by gcongr
        _ = 1 / (n : ℝ) := by dsimp [L]; field_simp [hγ_pos.ne', hy_rp.ne', hn_pos.ne']
    have ht2 : lam ^ 2 / 2 * ∫ ω, barξ 0 ω ^ 2 ∂P ≤ (lam ^ 2 / 2) / (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    have ht3 : Real.exp (lam * y) / y ^ (2 + δ) * ∫ ω, |barξ 0 ω| ^ (2 + δ) ∂P ≤ 1 / (n : ℝ) :=
      (mul_le_mul (div_le_div_of_nonneg_right hexp_lam_y hy_rp.le) hrpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq
        (by dsimp [L]; field_simp [hγ_pos.ne', hy_rp.ne', hn_pos.ne'])
    exact (by linarith [show 1 / (n : ℝ) + (lam ^ 2 / 2) / (n : ℝ) + 1 / (n : ℝ) =
      (2 + lam ^ 2 / 2) / (n : ℝ) by ring] :
        ∫ ω, Real.exp (lam * barξ 0 ω) ∂P ≤ 1 + (2 + lam ^ 2 / 2) / (n : ℝ)).trans
      (by linarith [Real.add_one_le_exp ((2 + lam ^ 2 / 2) / (n : ℝ))])
  have hmgf_sum : ∫ ω, Real.exp (lam * ∑ j ∈ Finset.range n, barξ j ω) ∂P ≤
      Real.exp (2 + lam ^ 2 / 2) := by
    have hind_e : iIndepFun (fun j : Fin n ↦ fun ω ↦ Real.exp (lam * barξ j.val ω)) P :=
      (hind.comp (fun _ u ↦ Real.exp (lam * u)) (fun _ ↦ by fun_prop)).precomp Fin.val_injective
    rw [show (fun ω ↦ Real.exp (lam * ∑ j ∈ Finset.range n, barξ j ω)) =
        fun ω ↦ ∏ j : Fin n, Real.exp (lam * barξ j.val ω) by
          ext ω; rw [Finset.mul_sum, Real.exp_sum, ← Fin.prod_univ_eq_prod_range],
      hind_e.integral_fun_prod_eq_prod_integral (fun j ↦ (hbar_int j.val).aestronglyMeasurable)]
    have heach (j : Fin n) : ∫ ω, Real.exp (lam * barξ j.val ω) ∂P =
        ∫ ω, Real.exp (lam * barξ 0 ω) ∂P :=
      ((hident j.val).comp (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (lam * u))).integral_eq
    simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_one n).trans_eq
      (by rw [← exp_natCast_mul]; congr 1; field_simp [hn_pos.ne'])
  have hsum_int : Integrable (fun ω ↦ Real.exp (lam * ∑ j ∈ Finset.range n, barξ j ω)) P :=
    integrable_of_bound_abs_le (y := (n : ℝ) * y)
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hident j).aemeasurable_fst)
      (fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hbd j ω).trans_eq (by simp [y])))
      (f := fun u : ℝ ↦ Real.exp (lam * u)) (by fun_prop)
  have htail_barW : P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} ≤
      8 * Real.exp (-(lam * t / 2)) := by
    have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf
      (μ := P) (X := fun ω ↦ ∑ j ∈ Finset.range n, barξ j ω) t hlam_pos.le hsum_int
    have hexp2 : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos 1]
    have hsub : P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} ≤
        P.real {ω | t ≤ ∑ j ∈ Finset.range n, barξ j ω} :=
      measureReal_mono fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    calc P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω}
        ≤ Real.exp (-lam * t) * ∫ ω, Real.exp (lam * ∑ j ∈ Finset.range n, barξ j ω) ∂P :=
          hsub.trans hmarkov
      _ ≤ Real.exp (-lam * t) * Real.exp (2 + lam ^ 2 / 2) := by gcongr
      _ = Real.exp 2 * Real.exp (-lam * t + lam ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 8 * Real.exp (-(lam * t / 2)) := by gcongr; nlinarith
  have htail_final : P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} ≤
      256000 * γ / (1 + t) ^ (2 + δ) := by
    rcases le_total t (y⁻¹ * Real.log L) with hmin | hmin
    · rw [show lam = t from min_eq_left hmin, show t * t / 2 = t ^ 2 / 2 by ring] at htail_barW
      exact (htail_barW.trans (mul_le_mul_of_nonneg_left hexp_half (by norm_num))).trans_eq
        (by ring)
    · rw [show lam = y⁻¹ * Real.log L from min_eq_right hmin] at htail_barW
      have hexp_eq : Real.exp (-(y⁻¹ * Real.log L * t / 2)) = (γ / y ^ (2 + δ)) ^ 2 := by
        have hty : y⁻¹ * t / 2 = 2 := by dsimp [y]; field_simp [show t ≠ 0 by linarith]; ring
        have harg : -(y⁻¹ * Real.log L * t / 2) = Real.log ((γ / y ^ (2 + δ)) ^ 2) := by
          rw [Real.log_pow, Nat.cast_ofNat, show γ / y ^ (2 + δ) = L⁻¹ by dsimp [L]; rw [inv_div],
            Real.log_inv]
          linear_combination -Real.log L * hty
        rw [harg, Real.exp_log (by positivity)]
      rw [hexp_eq] at htail_barW
      have hsq_le : (γ / y ^ (2 + δ)) ^ 2 ≤ γ / y ^ (2 + δ) := by
        nlinarith [div_nonneg hγ_pos.le hy_rp.le,
          (div_le_one hy_rp).mpr (by linarith : γ ≤ y ^ (2 + δ))]
      have hdiv_le : γ / y ^ (2 + δ) ≤ 125 * γ / (1 + t) ^ (2 + δ) := by
        rw [div_le_div_iff₀ hy_rp h1t_p]
        exact (mul_le_mul_of_nonneg_left (one_add_rpow_le_quarter_rpow ht hδ0.le hδ1)
          hγ_pos.le).trans_eq (by ring)
      calc P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω}
          ≤ 8 * (125 * γ / (1 + t) ^ (2 + δ)) :=
            htail_barW.trans (by gcongr; exact hsq_le.trans hdiv_le)
        _ ≤ 256000 * γ / (1 + t) ^ (2 + δ) := by
            rw [show 8 * (125 * γ / (1 + t) ^ (2 + δ)) = 1000 * γ / (1 + t) ^ (2 + δ) by ring]
            gcongr; norm_num
  have hnn1 : 0 ≤ P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} := measureReal_nonneg
  have hnn2 : 0 ≤ 1 - cdf (gaussianReal 0 1) t := sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
  rw [abs_le]; constructor <;>
    linarith [show 256000 * γ / (1 + t) ^ (2 + δ) + 32000 * γ / (1 + t) ^ (2 + δ) =
      288000 * γ / (1 + t) ^ (2 + δ) by ring]

/-! ### 2. Nonnegative-Threshold Truncation Reduction -/

private lemma bikelis_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P) (hvar : 0 < Var[X 0; P])
    (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} - cdf (gaussianReal 0 1) t| ≤
      1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + t) ^ (2 + δ)) := by
  let μ₀ : ℝ := P[X 0]
  let σ : ℝ := √Var[X 0; P]
  let γ : ℝ := (∫ ω, |X 0 ω - μ₀| ^ (2 + δ) ∂P) / (σ ^ (2 + δ) * (n : ℝ) ^ (δ / 2))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1t_pos : 0 < (1 + t) ^ (2 + δ) := Real.rpow_pos_of_pos (by linarith) _
  rw [show 1000000 * (∫ ω, |X 0 ω - μ₀| ^ (2 + δ) ∂P) /
    (σ ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + t) ^ (2 + δ)) =
    1000000 * γ / (1 + t) ^ (2 + δ) by dsimp [γ]; ring]
  rcases le_or_gt t 4 with ht4 | ht4
  · have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀) ≤ x} -
          cdf (gaussianReal 0 1) x|) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_measureReal_sub_cdf_le_one _ _ x⟩
    have hpt : |P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀) ≤ t} -
        cdf (gaussianReal 0 1) t| ≤ 96 * γ := by
      simpa only [γ, mul_div_assoc] using (le_csSup hbdd ⟨t, rfl⟩).trans
        (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow hδ0 hδ1 hind hident hint hvar hn)
    have h1t_le : (1 + t) ^ (2 + δ) ≤ 125 :=
      (Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 5) (by linarith)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
          (by push_cast; linarith : 2 + δ ≤ ((3 : ℕ) : ℝ))).trans_eq
          (by rw [Real.rpow_natCast]; norm_num)
    have hγ_nn : 0 ≤ γ := div_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    exact hpt.trans <| (le_div_iff₀ h1t_pos).mpr
      ((mul_le_mul_of_nonneg_left h1t_le (by positivity)).trans (by linarith))
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω - μ₀
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ (σ * √(n : ℝ))⁻¹ * Y j ω
  have hY0_aem : AEMeasurable (Y 0) P := (hident 0).aemeasurable_fst.sub_const μ₀
  have hY0_rpow_int : Integrable (fun ω ↦ |Y 0 ω| ^ (2 + δ)) P :=
    ((hint.add (integrable_const (|μ₀| ^ (2 + δ)))).const_mul 4).mono'
      ((continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)).measurable.comp_aemeasurable
        hY0_aem).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_sub_rpow_le_four_mul_add hδ0.le hδ1 (X 0 ω) μ₀)
  have hY0_sq_int : Integrable (fun ω ↦ Y 0 ω ^ 2) P :=
    integrable_pow_of_integrable_abs_rpow (k := 2) (by push_cast; linarith)
      hY0_aem.aestronglyMeasurable hY0_rpow_int
  have hX0_int1 : Integrable (X 0) P := by
    simpa only [pow_one] using integrable_pow_of_integrable_abs_rpow (k := 1)
      (by push_cast; linarith) (hident 0).aemeasurable_fst.aestronglyMeasurable hint
  have hY0_sq_eq : ∫ ω, Y 0 ω ^ 2 ∂P = σ ^ 2 := by
    dsimp [Y, μ₀, σ]; rw [Real.sq_sqrt hvar.le, variance_eq_integral (hident 0).aemeasurable_fst]
  have hγ_inv_n : (n : ℝ)⁻¹ ≤ γ := by
    let νY : Measure ℝ := P.map (Y 0)
    have : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hY0_aem).mpr ‹_›
    have hlyap := rpow_sqrt_integral_sq_le_integral_abs_rpow hδ0.le
      ((integrable_map_measure
        (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)).aestronglyMeasurable hY0_aem).mpr
        hY0_rpow_int)
    rw [integral_map hY0_aem (continuous_pow 2).aestronglyMeasurable,
      integral_map hY0_aem (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ)).aestronglyMeasurable,
      hY0_sq_eq, Real.sqrt_sq hσ_pos.le] at hlyap
    have hn_le : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
        (by linarith : δ / 2 ≤ 1)
    dsimp [γ]; rw [inv_eq_one_div, div_le_div_iff₀ hn_pos (by positivity)]
    calc 1 * (σ ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) ≤ σ ^ (2 + δ) * (n : ℝ) := by rw [one_mul]; gcongr
      _ ≤ (∫ ω, |X 0 ω - μ₀| ^ (2 + δ) ∂P) * (n : ℝ) := by gcongr
  have hγ_pos : 0 < γ := lt_of_lt_of_le (inv_pos.mpr hn_pos) hγ_inv_n
  have hξ_mean : ∫ ω, ξ 0 ω ∂P = 0 := by
    dsimp [ξ, Y, μ₀]
    rw [integral_const_mul, integral_sub hX0_int1 (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hξ_sq : ∫ ω, ξ 0 ω ^ 2 ∂P = 1 / (n : ℝ) := by
    rw [show (fun ω ↦ ξ 0 ω ^ 2) = fun ω ↦ (σ ^ 2 * (n : ℝ))⁻¹ * Y 0 ω ^ 2 by
      ext ω; dsimp [ξ]; rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le],
      integral_const_mul, hY0_sq_eq]
    field_simp [hσ_pos.ne', hn_pos.ne']
  have hc_pos : 0 < (σ * √(n : ℝ))⁻¹ := inv_pos.mpr (mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos))
  have hξ_rpow : ∫ ω, |ξ 0 ω| ^ (2 + δ) ∂P = γ / (n : ℝ) := by
    rw [show (fun ω ↦ |ξ 0 ω| ^ (2 + δ)) = fun ω ↦ (σ * √(n : ℝ))⁻¹ ^ (2 + δ) * |Y 0 ω| ^ (2 + δ) by
      ext ω; dsimp [ξ]; rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)],
      integral_const_mul, Real.inv_rpow (by positivity),
      Real.mul_rpow hσ_pos.le (Real.sqrt_nonneg _), sqrt_nat_rpow_two_add hn_pos]
    dsimp [γ, Y]; ring
  have hξ_int1 : Integrable (ξ 0) P := (hX0_int1.sub (integrable_const μ₀)).const_mul _
  have hξ_int2 : Integrable (fun ω ↦ ξ 0 ω ^ 2) P := by
    rw [show (fun ω ↦ ξ 0 ω ^ 2) = fun ω ↦ (σ * √(n : ℝ))⁻¹ ^ 2 * Y 0 ω ^ 2 by
      ext ω; dsimp [ξ]; ring]
    exact hY0_sq_int.const_mul _
  have hξ_intr : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + δ)) P := by
    rw [show (fun ω ↦ |ξ 0 ω| ^ (2 + δ)) = fun ω ↦ (σ * √(n : ℝ))⁻¹ ^ (2 + δ) * |Y 0 ω| ^ (2 + δ) by
      ext ω; dsimp [ξ]; rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]]
    exact hY0_rpow_int.const_mul _
  have hξ_ident (j : ℕ) : IdentDistrib (ξ j) (ξ 0) P P :=
    (hident j).comp (by fun_prop : Measurable fun u : ℝ ↦ (σ * √(n : ℝ))⁻¹ * (u - μ₀))
  have hξ_ind : iIndepFun ξ P :=
    hind.comp (fun _ u ↦ (σ * √(n : ℝ))⁻¹ * (u - μ₀)) (fun _ ↦ by fun_prop)
  let y : ℝ := t / 4
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_rp : 0 < y ^ (2 + δ) := Real.rpow_pos_of_pos hy_pos _
  let trunc : ℝ → ℝ := fun u ↦ if |u| ≤ y then u else 0
  have htrunc_m : Measurable trunc :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  let barξ : ℕ → Ω → ℝ := fun j ω ↦ trunc (ξ j ω)
  have hbar_ind : iIndepFun barξ P := hξ_ind.comp (fun _ ↦ trunc) (fun _ ↦ htrunc_m)
  have hbar_ident (j : ℕ) : IdentDistrib (barξ j) (barξ 0) P P := (hξ_ident j).comp htrunc_m
  have hbar_bd (j : ℕ) (ω : Ω) : |barξ j ω| ≤ y := by
    dsimp [barξ, trunc]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact hy_pos.le
  have h1t_le := one_add_rpow_le_quarter_rpow ht4 hδ0.le hδ1
  have htrunc_err : |P.real {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ t} -
      P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t}| ≤ 125 * γ / (1 + t) ^ (2 + δ) := by
    let E : Set Ω := ⋂ j ∈ Finset.range n, {ω | |ξ j ω| ≤ y}
    have hAB : {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ t} ∩ E =
        {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t} ∩ E := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E, Set.mem_iInter]
      refine and_congr_left fun hE ↦ ?_
      have hsum : ∑ j ∈ Finset.range n, barξ j ω = ∑ j ∈ Finset.range n, ξ j ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp [barξ, trunc]; split_ifs with h
          · rfl
          · exact absurd (hE j hj) h
      rw [hsum]
    have hcompl : Eᶜ = ⋃ j ∈ Finset.range n, {ω | y < |ξ j ω|} := by ext ω; simp [E]
    have heach_p (j : ℕ) (_ : j ∈ Finset.range n) : P.real {ω | y < |ξ j ω|} =
        P.real {ω | y < |ξ 0 ω|} := by
      have h1 := ((hξ_ident j).comp continuous_abs.measurable).measure_mem_eq
        (measurableSet_Ioi (a := y))
      simpa [Measure.real, Set.preimage, Set.mem_Ioi] using congrArg ENNReal.toReal h1
    have hmarkov : y ^ (2 + δ) * P.real {ω | y < |ξ 0 ω|} ≤ γ / (n : ℝ) := by
      rw [← hξ_rpow]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
        Real.rpow_le_rpow hy_pos.le (le_of_lt hω) (by linarith)) hy_rp.le).trans
        (mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ |ξ 0 ω| ^ (2 + δ))
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hξ_intr (y ^ (2 + δ)))
    have hEc_le : P.real Eᶜ ≤ γ / y ^ (2 + δ) :=
      calc P.real Eᶜ ≤ ∑ j ∈ Finset.range n, P.real {ω | y < |ξ j ω|} :=
            hcompl ▸ measureReal_biUnion_finset_le _ _
        _ = (n : ℝ) * P.real {ω | y < |ξ 0 ω|} := by
            rw [Finset.sum_congr rfl heach_p, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (γ / (n : ℝ) / y ^ (2 + δ)) := by gcongr; rwa [le_div_iff₀' hy_rp]
        _ = γ / y ^ (2 + δ) := by field_simp [hn_pos.ne', hy_rp.ne']
    have hdiv_le : γ / y ^ (2 + δ) ≤ 125 * γ / (1 + t) ^ (2 + δ) := by
      rw [div_le_div_iff₀ hy_rp h1t_pos]
      exact (mul_le_mul_of_nonneg_left h1t_le hγ_pos.le).trans_eq (by ring)
    exact (abs_measureReal_sub_le_of_eq_on hAB).trans (hEc_le.trans hdiv_le)
  have hbar_int1 := integrable_of_bound_abs_le (hbar_ident 0).aemeasurable_fst (hbar_bd 0)
    (f := fun u : ℝ ↦ u) continuous_id
  have hbar_int2 := integrable_of_bound_abs_le (hbar_ident 0).aemeasurable_fst (hbar_bd 0)
    (continuous_pow 2)
  have hbar_intr := integrable_of_bound_abs_le (hbar_ident 0).aemeasurable_fst (hbar_bd 0)
    (continuous_abs_rpow (by linarith : 0 ≤ 2 + δ))
  have hbar_mean : |∫ ω, barξ 0 ω ∂P| ≤ γ / ((n : ℝ) * y ^ (1 + δ)) := by
    rw [← abs_neg, show -∫ ω, barξ 0 ω ∂P = ∫ ω, (ξ 0 ω - barξ 0 ω) ∂P by
      rw [integral_sub hξ_int1 hbar_int1, hξ_mean, zero_sub]]
    calc |∫ ω, (ξ 0 ω - barξ 0 ω) ∂P| ≤ ∫ ω, (y ^ (1 + δ))⁻¹ * |ξ 0 ω| ^ (2 + δ) ∂P := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hξ_intr.const_mul _) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs]; dsimp [barξ, trunc]; split_ifs with h
          · rw [sub_self, abs_zero]; positivity
          · rw [sub_zero]; have hlt : y < |ξ 0 ω| := lt_of_not_ge h
            have h2 := le_mul_of_one_le_right (abs_nonneg (ξ 0 ω))
              (Real.one_le_rpow ((one_le_div hy_pos).mpr hlt.le) (by linarith : 0 ≤ 1 + δ))
            rw [Real.div_rpow (abs_nonneg _) hy_pos.le] at h2
            exact h2.trans_eq (by rw [← mul_rpow_one_add (abs_nonneg _) hδ0.le]; ring)
      _ = γ / ((n : ℝ) * y ^ (1 + δ)) := by rw [integral_const_mul, hξ_rpow]; ring
  have hbar_sq_le : ∫ ω, barξ 0 ω ^ 2 ∂P ≤ 1 / (n : ℝ) := by
    rw [← hξ_sq]; refine integral_mono hbar_int2 hξ_int2 fun ω ↦ ?_
    dsimp [barξ, trunc]; split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hbar_sq_diff : |∫ ω, barξ 0 ω ^ 2 ∂P - 1 / (n : ℝ)| ≤ γ / ((n : ℝ) * y ^ δ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hbar_sq_le), neg_sub, ← hξ_sq,
      ← integral_sub hξ_int2 hbar_int2]
    calc ∫ ω, (ξ 0 ω ^ 2 - barξ 0 ω ^ 2) ∂P ≤ ∫ ω, (y ^ δ)⁻¹ * |ξ 0 ω| ^ (2 + δ) ∂P := by
          refine integral_mono (hξ_int2.sub hbar_int2) (hξ_intr.const_mul _) fun ω ↦ ?_
          dsimp [barξ, trunc]; split_ifs with h
          · rw [sub_self]; positivity
          · rw [zero_pow two_ne_zero, sub_zero]; have hlt : y < |ξ 0 ω| := lt_of_not_ge h
            have h2 := le_mul_of_one_le_right (sq_nonneg |ξ 0 ω|)
              (Real.one_le_rpow ((one_le_div hy_pos).mpr hlt.le) hδ0.le)
            rw [Real.div_rpow (abs_nonneg _) hy_pos.le, sq_abs] at h2
            exact h2.trans_eq (by rw [← sq_mul_rpow (abs_nonneg _) hδ0.le, sq_abs]; ring)
      _ = γ / ((n : ℝ) * y ^ δ) := by rw [integral_const_mul, hξ_rpow]; ring
  have hbar_rpow : ∫ ω, |barξ 0 ω| ^ (2 + δ) ∂P ≤ γ / (n : ℝ) := by
    rw [← hξ_rpow]; refine integral_mono hbar_intr hξ_intr fun ω ↦ ?_
    dsimp [barξ, trunc]; split_ifs
    · exact le_rfl
    · rw [abs_zero, Real.zero_rpow (by linarith)]; exact Real.rpow_nonneg (abs_nonneg _) _
  have hcompl_bar : |P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t} - cdf (gaussianReal 0 1) t| =
      |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)| := by
    have hcomp := MeasureTheory.measureReal_compl₀
      ((Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦
        (hbar_ident j).aemeasurable_fst).nullMeasurable (measurableSet_Iic (a := t)))
    change P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t}ᶜ =
      P.real Set.univ - P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t} at hcomp
    rw [show {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t}ᶜ =
      {ω | t < ∑ j ∈ Finset.range n, barξ j ω} by ext ω; simp [not_le], probReal_univ] at hcomp
    rw [show P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t} - cdf (gaussianReal 0 1) t =
      -(P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)) by
        linarith, abs_neg]
  have hbar_bound : |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} -
      (1 - cdf (gaussianReal 0 1) t)| ≤ 809600 * γ / (1 + t) ^ (2 + δ) := by
    by_cases hcase1 : (1 / 1000 : ℝ) * y ^ (2 + δ) ≤ γ
    · have habs1 : |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} -
          (1 - cdf (gaussianReal 0 1) t)| ≤ 1 := by
        rw [← hcompl_bar]; exact abs_measureReal_sub_cdf_le_one _ _ _
      calc |P.real {ω | t < ∑ j ∈ Finset.range n, barξ j ω} - (1 - cdf (gaussianReal 0 1) t)|
          ≤ 1000 * γ / y ^ (2 + δ) := habs1.trans ((le_div_iff₀ hy_rp).mpr (by linarith))
        _ ≤ 125000 * γ / (1 + t) ^ (2 + δ) := by
            rw [div_le_div_iff₀ hy_rp h1t_pos]
            exact (mul_le_mul_of_nonneg_left h1t_le (by positivity)).trans_eq (by ring)
        _ ≤ 809600 * γ / (1 + t) ^ (2 + δ) := by gcongr; norm_num
    · push Not at hcase1
      by_cases hcase2 : (1 / 1000 : ℝ) * Real.exp (-(t ^ 2 / 4)) ≤ γ
      · exact (bikelis_case_fukNagaev hδ0 hδ1 ht4 hn hbar_ind hbar_ident hbar_bd
          hbar_mean hbar_sq_le hbar_rpow hγ_pos hcase2 hcase1).trans (by gcongr; norm_num)
      · push Not at hcase2
        have hbar_mean' : |∫ ω, barξ 0 ω ∂P| ≤ γ / (n : ℝ) :=
          hbar_mean.trans (div_le_div_of_nonneg_left hγ_pos.le hn_pos
            (le_mul_of_one_le_right hn_pos.le
              (Real.one_le_rpow (by dsimp [y]; linarith) (by linarith))))
        have hbar_sq' : |∫ ω, barξ 0 ω ^ 2 ∂P - 1 / (n : ℝ)| ≤ γ / (n : ℝ) :=
          hbar_sq_diff.trans (div_le_div_of_nonneg_left hγ_pos.le hn_pos
            (le_mul_of_one_le_right hn_pos.le (Real.one_le_rpow (by dsimp [y]; linarith) hδ0.le)))
        exact abs_measureReal_Ioi_iid_sum_sub_gaussian_tail_le_of_esscher hδ0 hδ1 ht4 hn hbar_ind
          hbar_ident hbar_bd hbar_mean' hbar_sq' hbar_rpow hγ_pos hγ_inv_n hcase2
  rw [show {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - μ₀) ≤ t} =
    {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ t} by ext ω; simp only [Set.mem_ofPred_eq, ξ, Y,
      Finset.mul_sum]]
  have htri := abs_sub_le (P.real {ω | ∑ j ∈ Finset.range n, ξ j ω ≤ t})
    (P.real {ω | ∑ j ∈ Finset.range n, barξ j ω ≤ t}) (cdf (gaussianReal 0 1) t)
  rw [hcompl_bar] at htri
  have htot : 125 * γ / (1 + t) ^ (2 + δ) + 809600 * γ / (1 + t) ^ (2 + δ) ≤
      1000000 * γ / (1 + t) ^ (2 + δ) := by
    rw [show 125 * γ / (1 + t) ^ (2 + δ) + 809600 * γ / (1 + t) ^ (2 + δ) =
      809725 * γ / (1 + t) ^ (2 + δ) by ring]
    gcongr; norm_num
  linarith

/-! ### 3. Bikelis's Non-Uniform Berry–Esseen Inequality -/

/-- **Bikelis's (1966) non-uniform Berry–Esseen inequality**: for `δ ∈ (0, 1]`, mutually
independent, identically distributed real random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` with
`Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P`, positive variance `0 < Var[X 0; P]`, and sample size
`1 ≤ n`, every `t : ℝ` satisfies
`|P.real {(√Var[X 0; P] * √n)⁻¹ * ∑ j < n, (X j ω - P[X 0]) ≤ t} - cdf (gaussianReal 0 1) t| ≤
  1000000 * E[|X 0 - P[X 0]| ^ (2 + δ)] /
    ((√Var[X 0; P]) ^ (2 + δ) * n ^ (δ / 2) * (1 + |t|) ^ (2 + δ))`. -/
theorem abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_nonuniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P) (hvar : 0 < Var[X 0; P])
    (hn : 1 ≤ n) (t : ℝ) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} - cdf (gaussianReal 0 1) t| ≤
      1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ)) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]; exact bikelis_nonneg hδ0 hδ1 hind hident hint hvar hn ht0
  · let X' : ℕ → Ω → ℝ := fun j ω ↦ -X j ω
    have hind' : iIndepFun X' P := hind.comp (fun _ u ↦ -u) (fun _ ↦ measurable_neg)
    have hident' (j : ℕ) : IdentDistrib (X' j) (X' 0) P P := (hident j).comp measurable_neg
    have hint' : Integrable (fun ω ↦ |X' 0 ω| ^ (2 + δ)) P := by simpa [X', abs_neg] using hint
    have hmean' : P[X' 0] = -P[X 0] := integral_neg (X 0)
    have hvar' : Var[X' 0; P] = Var[X 0; P] := by
      rw [variance_eq_integral (hident' 0).aemeasurable_fst,
        variance_eq_integral (hident 0).aemeasurable_fst, hmean']
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [X']; ring)
    have hrpow' : ∫ ω, |X' 0 ω - P[X' 0]| ^ (2 + δ) ∂P =
        ∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P := by
      rw [hmean']
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp [X']; rw [show -X 0 ω - -P[X 0] = -(X 0 ω - P[X 0]) by ring, abs_neg])
    let W : Ω → ℝ := fun ω ↦ (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
    have hW' (ω : Ω) : (√Var[X' 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X' j ω - P[X' 0]) = -W ω := by
      rw [hvar', hmean']; dsimp [X', W]
      rw [show (∑ j ∈ Finset.range n, (-X j ω - -P[X 0])) =
        -(∑ j ∈ Finset.range n, (X j ω - P[X 0])) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    let s : ℕ → ℝ := fun k ↦ (-t) * (1 - ((k : ℝ) + 2)⁻¹)
    have hs_pos (k : ℕ) : 0 ≤ s k := mul_nonneg (by linarith)
      (by linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        (1 : ℝ) ≤ (k : ℝ) + 2)])
    have hs_lt (k : ℕ) : s k < -t := by
      dsimp [s]; have hpos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity); nlinarith
    have hs_mono : Monotone s := fun i j hij ↦ by
      dsimp [s]
      have hle : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
      exact mul_le_mul_of_nonneg_left (by linarith [inv_anti₀ (by positivity) hle]) (by linarith)
    have hs_tendsto : Tendsto s atTop (𝓝 (-t)) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (-t)
    have hbound_k (k : ℕ) :
        |P.real {ω | -W ω ≤ s k} - cdf (gaussianReal 0 1) (s k)| ≤
          1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
            ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + s k) ^ (2 + δ)) := by
      have h := bikelis_nonneg hδ0 hδ1 hind' hident' hint' (hvar'.symm ▸ hvar) hn (hs_pos k)
      have hset : {ω | (√Var[X' 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X' j ω - P[X' 0]) ≤ s k} = {ω | -W ω ≤ s k} := by
        ext ω; simp only [Set.mem_ofPred_eq, hW']
      rw [hset, hvar', hrpow'] at h; exact h
    have hUnion : ⋃ k : ℕ, {ω | -W ω ≤ s k} = {ω | -W ω < -t} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ ↦ hk.trans_lt (hs_lt k), fun hlt ↦
        let ⟨k, hk⟩ := (hs_tendsto.eventually (Ioi_mem_nhds hlt)).exists; ⟨k, hk.le⟩⟩
    have hmeas_t : Tendsto (fun k : ℕ ↦ P.real {ω | -W ω ≤ s k}) atTop
        (𝓝 (P.real {ω | -W ω < -t})) := by
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P)
        (fun i j hij ω hω ↦ hω.trans (hs_mono hij) : Monotone fun k : ℕ ↦ {ω | -W ω ≤ s k})
      rw [hUnion] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
    have hcompl_W : P.real {ω | W ω ≤ t} = 1 - P.real {ω | -W ω < -t} := by
      have hW_aem : AEMeasurable W P :=
        (Finset.aemeasurable_fun_sum _ fun j _ ↦
          (hident j).aemeasurable_fst.sub_const _).const_mul _
      have hcomp := MeasureTheory.measureReal_compl₀
        (hW_aem.neg.nullMeasurable (measurableSet_Iio (a := -t)))
      change P.real {ω | -W ω < -t}ᶜ = P.real Set.univ - P.real {ω | -W ω < -t} at hcomp
      rw [show {ω | -W ω < -t}ᶜ = {ω | W ω ≤ t} by ext ω; simp [not_lt], probReal_univ] at hcomp
      exact hcomp
    have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have hlhs_t : Tendsto (fun k : ℕ ↦ |P.real {ω | -W ω ≤ s k} - cdf (gaussianReal 0 1) (s k)|)
        atTop (𝓝 |P.real {ω | W ω ≤ t} - cdf (gaussianReal 0 1) t|) := by
      have h1 := (hmeas_t.sub (hcont_cdf.continuousAt.tendsto.comp hs_tendsto)).abs
      have heq : |P.real {ω | -W ω < -t} - cdf (gaussianReal 0 1) (-t)| =
          |P.real {ω | W ω ≤ t} - cdf (gaussianReal 0 1) t| := by
        rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcompl_W,
          show P.real {ω | -W ω < -t} - (1 - cdf (gaussianReal 0 1) t) =
            -((1 - P.real {ω | -W ω < -t}) - cdf (gaussianReal 0 1) t) by ring, abs_neg]
      rwa [heq] at h1
    have hrhs_t : Tendsto (fun k : ℕ ↦ 1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + s k) ^ (2 + δ))) atTop
        (𝓝 (1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ)))) := by
      rw [abs_of_neg ht0]
      have h1 : 0 < √Var[X 0; P] := Real.sqrt_pos.mpr hvar
      have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h3 : 0 < 1 + -t := by linarith
      exact tendsto_const_nhds.div
        (tendsto_const_nhds.mul ((tendsto_const_nhds.add hs_tendsto).rpow_const (Or.inl h3.ne')))
        (by positivity)
    exact le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hbound_k)

end ProbabilityTheory
