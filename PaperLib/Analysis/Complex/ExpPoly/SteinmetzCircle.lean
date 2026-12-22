module

public import PaperLib.Analysis.Complex.ExpPoly.Circumference
public import PaperLib.Analysis.Complex.ExpPoly.LinearIndep

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Complex Exponential Polynomials: Steinmetz $L^1$ Circle Asymptotic

This module proves Steinmetz's $L^1$ circle asymptotic for general complex exponential sums
`∑ w ∈ W, G w z * exp (w * z ^ q)` with nonzero entire coefficients `G w` of Nevanlinna order
strictly less than `q`. Using Blaschke--Poisson factorization on circles avoiding zeros together
with angle-separation and Markov small-modulus bounds, we show that the normalized $L^1$ circle
deviation between `log ‖g (r e^{iθ})‖` and `r ^ q * expSupportFun (W.image star) (q * θ)` is
`o(r ^ q)` as `r → ∞`.

## Main declarations

* `Complex.isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun`: Steinmetz $L^1$ circle
  asymptotic for general exponential sums `∑ w ∈ W, G w z * exp (w * z ^ q)` with entire
  coefficients `G w` of Nevanlinna order strictly less than `q`.
* `Complex.intervalIntegral_abs_log_norm_cexp_sub_cos`: exact vanishing of the circle $L^1$
  deviation for the single exponential `exp z`.
* `Complex.isLittleO_intervalIntegral_abs_log_norm_cexp_add_cexp_neg`: concrete multi-frequency
  witness of the Steinmetz $L^1$ circle asymptotic for `exp z + exp (-z)`.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

public section

open Asymptotics Bornology Filter Function InnerProductSpace MeasureTheory MeromorphicOn Metric
  Polynomial Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Complex

/-! ### Private Analytic, Angle-Separation, and Blaschke-Harmonic Helpers -/

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt

private lemma rpow_isLittleO_pow {τ : ℝ} {q : ℕ} (hτq : τ < q) :
    (fun r : ℝ ↦ r ^ τ) =o[atTop] fun r : ℝ ↦ r ^ q := by
  refine isLittleO_of_tendsto'
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact absurd h0 (pow_pos hr q).ne')
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hτq)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← Real.rpow_natCast r q, ← Real.rpow_sub hr, neg_sub]

private lemma isLittleO_const_rpow {q : ℕ} (hq : 1 ≤ q) (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] fun r : ℝ ↦ r ^ q :=
  isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop (by omega))))

private lemma characteristic_isLittleO_pow_of_hasOrderLE {f : ℂ → ℂ} {σ : ℝ} {q : ℕ}
    (_hq : 1 ≤ q) (hσ : σ < q) (hord : ValueDistribution.HasOrderLE f σ) :
    ValueDistribution.characteristic f ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
  let τ : ℝ := (max 0 σ + (q : ℝ)) / 2
  have hq_gt : max 0 σ < (q : ℝ) := max_lt (by positivity) hσ
  exact (hord τ (by dsimp only [τ]; linarith [le_max_right 0 σ])).trans_isLittleO
    (rpow_isLittleO_pow (by dsimp only [τ]; linarith))

private lemma integrableOn_circleMap_posLog {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.posLog ‖f (circleMap 0 r θ)‖)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((circleIntegrable_def _ 0 r).mp (hf.meromorphicOn.circleIntegrable_posLog_norm))

private lemma integrableOn_circleMap_log {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.log ‖f (circleMap 0 r θ)‖)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    ((circleIntegrable_def _ 0 r).mp (hf.meromorphicOn.circleIntegrable_log_norm))

private lemma proximity_inv_le_characteristic_add {g : ℂ → ℂ} (hg : Meromorphic g)
    {r : ℝ} (hr1 : 1 ≤ r) :
    ValueDistribution.proximity g⁻¹ ⊤ r ≤ ValueDistribution.characteristic g ⊤ r +
      max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| := by
  have hm : ValueDistribution.proximity g⁻¹ ⊤ r ≤ ValueDistribution.characteristic g⁻¹ ⊤ r :=
    le_add_of_nonneg_right (ValueDistribution.logCounting_nonneg hr1)
  linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le hg (R := r))).1]

private lemma countable_setOf_re_mul_cexp_eq_zero {m : ℕ} (hm : 1 ≤ m) {v : ℂ} (hv : v ≠ 0) :
    ({θ : ℝ | (v * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)).re = 0}).Countable := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (Set.countable_range fun k : ℤ ↦ ((2 * (k : ℝ) + 1) * Real.pi / 2 - v.arg) / m).mono ?_
  intro θ hθ
  simp only [Set.mem_ofPred_eq] at hθ
  have hprod : v * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) =
      (‖v‖ : ℂ) * Complex.exp (((v.arg + (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_eq_zero] at hθ
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (hθ.resolve_left (norm_ne_zero_iff.mpr hv))
  refine ⟨k, ?_⟩
  dsimp only
  rw [div_eq_iff hm0]
  linarith

private lemma countable_tieNullSet {m : ℕ} (hm : 1 ≤ m) (W : Finset ℂ) :
    (⋃ p ∈ (W ×ˢ W).filter (fun p ↦ p.1 ≠ p.2),
      {θ : ℝ | ((p.1 - p.2) * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)).re = 0}).Countable :=
  Set.Countable.biUnion ((W ×ˢ W).filter (fun p ↦ p.1 ≠ p.2)).countable_toSet fun _ hp ↦
    countable_setOf_re_mul_cexp_eq_zero hm (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)

private lemma exists_tie_set_and_sep {q : ℕ} (hq : 1 ≤ q) (W : Finset ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ E_tie : Set ℝ, MeasurableSet E_tie ∧
      E_tie ⊆ Set.Ioc 0 (2 * Real.pi) ∧ volume E_tie < ENNReal.ofReal η ∧
      ∀ θ ∈ Set.Ioc 0 (2 * Real.pi) \ E_tie, ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
        δ ≤ |((w₁ - w₂) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re| := by
  let P := (W ×ˢ W).filter (fun p ↦ p.1 ≠ p.2)
  let φ : ℂ × ℂ → ℝ → ℝ := fun p θ ↦
    |((p.1 - p.2) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re|
  let A : ℕ → Set ℝ := fun n ↦
    Set.Ioc 0 (2 * Real.pi) ∩ ⋃ p ∈ P, {θ : ℝ | φ p θ < 1 / ((n : ℝ) + 1)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_Ioc.inter (Finset.measurableSet_biUnion P fun p _ ↦
      (isOpen_lt (by dsimp only [φ]; fun_prop) continuous_const).measurableSet)
  have hA_anti : Antitone A := fun m n hmn θ hθ ↦ by
    obtain ⟨p, hp, hθS⟩ := Set.mem_iUnion₂.mp hθ.2
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact ⟨hθ.1, Set.mem_iUnion₂.mpr ⟨p, hp, (show φ p θ < 1 / ((n : ℝ) + 1) from hθS).trans_le
      (one_div_le_one_div_of_le hm (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩⟩
  have hInter_sub : (⋂ n : ℕ, A n) ⊆
      ⋃ p ∈ P, {θ : ℝ | ((p.1 - p.2) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re = 0} := by
    intro θ hθ
    by_contra hnot
    have hex : ∀ p : ℂ × ℂ, ∃ n : ℕ, p ∈ P → 1 / ((n : ℝ) + 1) < φ p θ := fun p ↦ by
      by_cases hp : p ∈ P
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
          (abs_pos.mpr fun h0 ↦ hnot (Set.mem_iUnion₂.mpr ⟨p, hp, h0⟩))
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun hp' ↦ absurd hp' hp⟩
    choose n_fun hn_fun using hex
    obtain ⟨p, hp, hθp⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hθ (P.sup n_fun)).2
    have hleN : n_fun p ≤ P.sup n_fun := Finset.le_sup hp
    have hn : (0 : ℝ) < (n_fun p : ℝ) + 1 := by positivity
    have hlt2 : 1 / (((P.sup n_fun : ℕ) : ℝ) + 1) ≤ 1 / ((n_fun p : ℝ) + 1) := by gcongr
    linarith [hn_fun p hp, show φ p θ < 1 / (((P.sup n_fun : ℕ) : ℝ) + 1) from hθp]
  have htend := MeasureTheory.tendsto_measure_iInter_atTop (μ := volume)
    (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
    ⟨0, ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne⟩
  rw [le_antisymm ((measure_mono hInter_sub).trans_eq
    ((countable_tieNullSet hq W).measure_zero volume)) bot_le] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨1 / ((N : ℝ) + 1), by positivity, A N, hA_meas N, Set.inter_subset_left, hN, ?_⟩
  intro θ hθ w₁ hw₁ w₂ hw₂ hwne
  by_contra! hlt
  exact hθ.2 ⟨hθ.1, Set.mem_iUnion₂.mpr
    ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hwne⟩, hlt⟩⟩

private lemma exists_growth_bounds_of_hasOrderLE {q : ℕ} (hq : 1 ≤ q) {W : Finset ℂ}
    (hW : W.Nonempty) {G : ℂ → ℂ → ℂ} (hdiff : ∀ w ∈ W, Differentiable ℂ (G w))
    {σ : ℝ} (hσ : σ < q) (hord : ∀ w ∈ W, ValueDistribution.HasOrderLE (G w) σ) :
    ∃ τ C₁ C_g K R_bd : ℝ, 0 < τ ∧ τ < q ∧ 0 < C₁ ∧ 0 < C_g ∧ 0 < K ∧ 1 ≤ R_bd ∧
      (∀ φ : ℝ, |expSupportFun (W.image star) φ| ≤ K) ∧
      (∀ r ≥ R_bd, ∀ w ∈ W, ∀ z ∈ closedBall (0 : ℂ) (4 * r),
        ‖G w z‖ ≤ Real.exp (C₁ * r ^ τ)) ∧
      (∀ r ≥ R_bd, ∀ z ∈ closedBall (0 : ℂ) (4 * r),
        Real.posLog ‖∑ w ∈ W, G w z * Complex.exp (w * z ^ q)‖ ≤ C_g * r ^ q) ∧
      (∀ r ≥ R_bd, ValueDistribution.characteristic
        (fun z ↦ ∑ w ∈ W, G w z * Complex.exp (w * z ^ q)) ⊤ (4 * r) ≤ C_g * r ^ q) := by
  let τ : ℝ := (max 0 σ + (q : ℝ)) / 2
  have hq_gt : max 0 σ < (q : ℝ) := max_lt (by positivity) hσ
  have hτ_pos : 0 < τ := by dsimp only [τ]; linarith [le_max_left 0 σ]
  have hτ_lt : τ < (q : ℝ) := by dsimp only [τ]; linarith
  have hex : ∀ w : ℂ, ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
      (w ∈ W → ∀ r ≥ R, ValueDistribution.characteristic (G w) ⊤ r ≤ C * r ^ τ) := fun w ↦ by
    by_cases hw : w ∈ W
    · obtain ⟨C, hC, hC_ev⟩ :=
        (hord w hw τ (by dsimp only [τ]; linarith [le_max_right 0 σ])).exists_pos
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC_ev.bound
      refine ⟨C, max R₀ 1, hC, le_max_right _ _, fun _ r hr ↦ ?_⟩
      have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
      have hb := hR₀ r ((le_max_left R₀ 1).trans hr)
      rwa [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1),
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) τ)] at hb
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun hw' ↦ absurd hw' hw⟩
  choose C_fun R_fun hC_pos hR_one hC_bound using hex
  have ⟨w₀, hw₀⟩ := hW
  let C_max : ℝ := W.sup' hW C_fun
  let C₁ : ℝ := 3 * C_max * (8 : ℝ) ^ τ
  let K : ℝ := W.sup' hW norm + 1
  let C_g : ℝ := K * (4 : ℝ) ^ q + 1
  have hC₁_pos : 0 < C₁ := by
    have := (hC_pos w₀).trans_le (Finset.le_sup' C_fun hw₀)
    positivity
  have hK_pos : 0 < K := by linarith [norm_nonneg w₀, Finset.le_sup' norm hw₀]
  let g : ℂ → ℂ := fun z ↦ ∑ w ∈ W, G w z * Complex.exp (w * z ^ q)
  have hg_diff : Differentiable ℂ g := Differentiable.fun_sum fun w hw ↦
    (hdiff w hw).mul ((differentiable_const w).mul (differentiable_id.pow q)).cexp
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (((isLittleO_const_rpow hq (Real.log (max (W.card : ℝ) 1))).add
      ((rpow_isLittleO_pow hτ_lt).const_mul_left C₁)).bound zero_lt_one)
  let R_bd : ℝ := max (W.sup' hW R_fun) (max R₂ 1)
  have hR_bd_one : 1 ≤ R_bd := (le_max_right _ _).trans (le_max_right _ _)
  have hG_bd : ∀ r ≥ R_bd, ∀ w ∈ W, ∀ z ∈ closedBall (0 : ℂ) (4 * r),
      ‖G w z‖ ≤ Real.exp (C₁ * r ^ τ) := fun r hr w hw z hz ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans_le (hR_bd_one.trans hr)
    have hz_le : ‖z‖ ≤ 4 * r := mem_closedBall_zero_iff.mp hz
    have hchar_le : ValueDistribution.characteristic (G w) ⊤ (8 * r) ≤ C_max * (8 * r) ^ τ :=
      (hC_bound w hw (8 * r)
        (by linarith [Finset.le_sup' R_fun hw, (le_max_left (W.sup' hW R_fun) _).trans hr])).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' C_fun hw) (Real.rpow_nonneg (by positivity) τ))
    have hpl_le : Real.posLog ‖G w z‖ ≤ C₁ * r ^ τ := by
      have hpl := (ValueDistribution.posLog_norm_le_characteristic_of_differentiable (hdiff w hw) z
        (by linarith)).trans (mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (by linarith)).mpr (by linarith) : (8 * r + ‖z‖) / (8 * r - ‖z‖) ≤ 3)
          (ValueDistribution.characteristic_nonneg (by linarith)))
      rw [show C₁ * r ^ τ = 3 * (C_max * (8 * r) ^ τ) by
        rw [Real.mul_rpow (by norm_num) hr_pos.le]; dsimp only [C₁]; ring]
      linarith
    rcases le_or_gt ‖G w z‖ 1 with h1 | h1
    · exact h1.trans (Real.one_le_exp (by positivity))
    · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le)] at hpl_le
      exact (Real.exp_log (zero_lt_one.trans h1)).symm.trans_le (Real.exp_le_exp.mpr hpl_le)
  have hg_pl : ∀ r ≥ R_bd, ∀ z ∈ closedBall (0 : ℂ) (4 * r),
      Real.posLog ‖g z‖ ≤ C_g * r ^ q := fun r hr z hz ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans_le (hR_bd_one.trans hr)
    have hz_le : ‖z‖ ≤ 4 * r := mem_closedBall_zero_iff.mp hz
    have hlog_le : Real.log (max (W.card : ℝ) 1) + C₁ * r ^ τ ≤ r ^ q := by
      have hb := hR₂ r ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
      rwa [Real.norm_of_nonneg (add_nonneg (Real.log_nonneg (le_max_right _ _))
          (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hr_pos.le τ))),
        Real.norm_of_nonneg (pow_nonneg hr_pos.le q), one_mul] at hb
    have hnorm_g : ‖g z‖ ≤ Real.exp (C_g * r ^ q) := by
      have hterm : ∀ w ∈ W, ‖G w z * Complex.exp (w * z ^ q)‖ ≤
          Real.exp (C₁ * r ^ τ + K * (4 * r) ^ q) := fun w hw ↦ by
        have hw_K : ‖w‖ ≤ K := by dsimp only [K]; linarith [Finset.le_sup' norm hw]
        have hre_le : (w * z ^ q).re ≤ K * (4 * r) ^ q :=
          (Complex.re_le_norm _).trans ((by rw [norm_mul, norm_pow] : ‖w * z ^ q‖ = ‖w‖ * ‖z‖ ^ q) ▸
            mul_le_mul hw_K (pow_le_pow_left₀ (norm_nonneg z) hz_le q)
              (pow_nonneg (norm_nonneg z) q) hK_pos.le)
        rw [norm_mul, Complex.norm_exp, Real.exp_add]
        exact mul_le_mul (hG_bd r hr w hw z hz) (Real.exp_le_exp.mpr hre_le)
          (Real.exp_pos _).le (Real.exp_pos _).le
      have hcard_exp : (W.card : ℝ) ≤ Real.exp (Real.log (max (W.card : ℝ) 1)) :=
        (le_max_left _ _).trans_eq (Real.exp_log (zero_lt_one.trans_le (le_max_right _ _))).symm
      calc ‖g z‖ ≤ ∑ w ∈ W, ‖G w z * Complex.exp (w * z ^ q)‖ := norm_sum_le _ _
        _ ≤ ∑ _w ∈ W, Real.exp (C₁ * r ^ τ + K * (4 * r) ^ q) := Finset.sum_le_sum hterm
        _ = (W.card : ℝ) * Real.exp (C₁ * r ^ τ + K * (4 * r) ^ q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (Real.log (max (W.card : ℝ) 1)) *
            Real.exp (C₁ * r ^ τ + K * (4 * r) ^ q) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
        _ ≤ Real.exp (C_g * r ^ q) := by
            rw [← Real.exp_add, ← add_assoc]
            exact Real.exp_le_exp.mpr (by rw [mul_pow]; dsimp only [C_g]; nlinarith)
    have hCgr_nn : 0 ≤ C_g * r ^ q := mul_nonneg (by positivity) (pow_nonneg hr_pos.le q)
    rw [Real.posLog_apply]
    refine max_le hCgr_nn ?_
    rcases eq_or_ne ‖g z‖ 0 with h0 | hne0
    · simpa [h0] using hCgr_nn
    · exact (Real.log_le_log ((norm_nonneg _).lt_of_ne' hne0) hnorm_g).trans_eq (Real.log_exp _)
  refine ⟨τ, C₁, C_g, K, R_bd, hτ_pos, hτ_lt, hC₁_pos, by positivity, hK_pos, hR_bd_one,
    fun φ ↦ ?_, hG_bd, hg_pl, fun r hr ↦ ?_⟩
  · rw [expSupportFun_image_star_of_nonempty hW φ]
    obtain ⟨w, hw, heq⟩ :=
      Finset.exists_mem_eq_sup' hW fun u ↦ (u * Complex.exp ((φ : ℂ) * Complex.I)).re
    rw [heq]
    dsimp only [K]
    linarith [(Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] :
        ‖w * Complex.exp ((φ : ℂ) * Complex.I)‖ = ‖w‖), Finset.le_sup' norm hw]
  · rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hg_diff,
      ValueDistribution.proximity_top]
    have h4r_pos : 0 < 4 * r := by linarith [hR_bd_one.trans hr]
    exact circleAverage_mono_on_of_le_circle
      (meromorphic_of_differentiable hg_diff).meromorphicOn.circleIntegrable_posLog_norm
      fun z hz ↦ hg_pl r hr z (sphere_subset_closedBall (by simpa [abs_of_pos h4r_pos] using hz))

private lemma countable_circleMap_preimage_finset {r : ℝ} (hr : r ≠ 0) (Z : Finset ℂ) :
    ({θ : ℝ | circleMap 0 r θ ∈ Z}).Countable := by
  rw [show {θ : ℝ | circleMap 0 r θ ∈ Z} = ⋃ z ∈ Z, {θ : ℝ | circleMap 0 r θ = z} by ext; simp]
  refine Set.Countable.biUnion Z.countable_toSet fun z _ ↦ ?_
  by_cases hne : ({θ : ℝ | circleMap 0 r θ = z}).Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hne
    refine (Set.countable_range fun k : ℤ ↦ θ₀ + 2 * Real.pi * k).mono fun θ hθ ↦ ?_
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
        (by simpa [circleMap] using hθ.trans hθ₀.symm))
    have hre : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using congrArg Complex.im hk
    exact ⟨k, by dsimp only; linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.countable_empty

private lemma exists_small_set_bound {q : ℕ} (hq : 1 ≤ q) {W : Finset ℂ} (hW : W.Nonempty)
    {G : ℂ → ℂ → ℂ} (hdiff : ∀ w ∈ W, Differentiable ℂ (G w)) (hne : ∀ w ∈ W, G w ≠ 0)
    {σ : ℝ} (hσ : σ < q) (hord : ∀ w ∈ W, ValueDistribution.HasOrderLE (G w) σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ R_sm : ℝ, 1 ≤ R_sm ∧ ∀ r ≥ R_sm,
      let E_sm : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩
        {θ : ℝ | ∃ w ∈ W, ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)}
      MeasurableSet E_sm ∧ E_sm ⊆ Set.Ioc 0 (2 * Real.pi) ∧ volume E_sm < ENNReal.ofReal η := by
  have hex : ∀ w : ℂ, ∃ R : ℝ, 1 ≤ R ∧ (w ∈ W → ∀ r ≥ R,
      volume (Set.Ioc 0 (2 * Real.pi) ∩
        {θ : ℝ | ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)}) ≤
        ENNReal.ofReal (η / (2 * (W.card : ℝ)))) := fun w ↦ by
    by_cases hw : w ∈ W
    · let c₀ : ℝ := max |Real.log ‖G w 0‖| |Real.log ‖meromorphicTrailingCoeffAt (G w) 0‖|
      have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hW)
      let ε : ℝ := (η * δ) / (8 * Real.pi * (W.card : ℝ))
      have hε : 0 < ε := by positivity
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
        ((characteristic_isLittleO_pow_of_hasOrderLE hq hσ (hord w hw)).bound (half_pos hε))
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
        ((tendsto_pow_atTop (by omega : q ≠ 0)).eventually_gt_atTop (c₀ / (ε / 2)))
      refine ⟨max R₁ (max R₂ 1), (le_max_right _ _).trans (le_max_right _ _), fun _ r hr ↦ ?_⟩
      have hr1 : 1 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hchar_le : ValueDistribution.characteristic (G w) ⊤ r ≤ (ε / 2) * r ^ q := by
        have hb := hR₁ r ((le_max_left _ _).trans hr)
        rwa [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1),
          Real.norm_of_nonneg (pow_nonneg hr_pos.le q)] at hb
      have hc₀_lt : c₀ < (ε / 2) * r ^ q := by
        rw [mul_comm]
        exact (div_lt_iff₀ (half_pos hε)).mp
          (hR₂ r ((le_max_left _ _).trans ((le_max_right _ _).trans hr)))
      have hGw_mero : Meromorphic (G w) := meromorphic_of_differentiable (hdiff w hw)
      have hprox_le : ValueDistribution.proximity (G w)⁻¹ ⊤ r < ε * r ^ q := by
        have := proximity_inv_le_characteristic_add hGw_mero hr1
        dsimp only [c₀] at hc₀_lt
        linarith
      let Zw : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩ {θ : ℝ | G w (circleMap 0 r θ) = 0}
      have hZw_vol : volume Zw = 0 := by
        obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp (hne w hw)
        have hZ_fin := AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
          ((hdiff w hw).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
          (Set.mem_univ z₀) hz₀ (isCompact_closedBall 0 r) (Set.subset_univ _)
        exact le_antisymm ((measure_mono fun θ hθ ↦ by
          rw [Set.mem_ofPred_eq, hZ_fin.mem_toFinset]
          exact ⟨mem_closedBall_zero_iff.mpr (by simp [abs_of_pos hr_pos]), hθ.2⟩).trans_eq
          ((countable_circleMap_preimage_finset hr_pos.ne' hZ_fin.toFinset).measure_zero volume))
          bot_le
      let S_ge : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩
        {θ : ℝ | (δ / 2) * r ^ q ≤ Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖}
      have hsub_all : Set.Ioc 0 (2 * Real.pi) ∩
          {θ : ℝ | ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)} ⊆ Zw ∪ S_ge := by
        intro θ ⟨hθ_I, hθ_lt⟩
        by_cases h0 : G w (circleMap 0 r θ) = 0
        · exact Or.inl ⟨hθ_I, h0⟩
        · refine Or.inr ⟨hθ_I, ?_⟩
          rw [Set.mem_ofPred_eq, Real.posLog_apply]
          have hlt_log : (δ / 2) * r ^ q < Real.log ‖(G w (circleMap 0 r θ))⁻¹‖ := by
            rw [← Real.log_exp ((δ / 2) * r ^ q)]
            refine Real.log_lt_log (Real.exp_pos _) ?_
            rw [norm_inv, lt_inv_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr h0), ← Real.exp_neg]
            simpa [neg_mul] using hθ_lt
          exact hlt_log.le.trans (le_max_right 0 _)
      let φ : ℝ → ℝ := fun θ ↦ Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖
      have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))) (f := φ)
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
        (integrableOn_circleMap_posLog hGw_mero.inv r) ((δ / 2) * r ^ q)
      have hint_eq : ∫ θ, φ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))) =
          (2 * Real.pi) * ValueDistribution.proximity (G w)⁻¹ ⊤ r := by
        rw [ValueDistribution.proximity_top, Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le]
        field_simp [Real.two_pi_pos.ne']
        rfl
      have hμ_eq : (volume.restrict (Set.Ioc 0 (2 * Real.pi)))
          {θ : ℝ | (δ / 2) * r ^ q ≤ φ θ} = volume S_ge := by
        rw [Measure.restrict_apply' measurableSet_Ioc]
        congr 1
        ext θ
        simp [S_ge, φ, Set.inter_comm]
      have hSge_fin : volume S_ge < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top
      rw [Measure.real, hμ_eq, hint_eq] at hmarkov
      have hreal_lt : volume.real S_ge < η / (2 * (W.card : ℝ)) := by
        have h1 : (δ / 2) * r ^ q * volume.real S_ge < (2 * Real.pi) * (ε * r ^ q) :=
          hmarkov.trans_lt (mul_lt_mul_of_pos_left hprox_le Real.two_pi_pos)
        exact ((lt_div_iff₀' (by positivity)).mpr h1).trans_eq (by
          dsimp only [ε]
          field_simp [hδ.ne', Real.pi_ne_zero, hW_pos.ne', (pow_pos hr_pos q).ne']
          ring)
      refine (measure_mono hsub_all).trans ((measure_union_le _ _).trans ?_)
      rw [hZw_vol, zero_add, ← ENNReal.ofReal_toReal hSge_fin.ne]
      exact ENNReal.ofReal_le_ofReal hreal_lt.le
    · exact ⟨1, le_rfl, fun hw' ↦ absurd hw' hw⟩
  choose R_fun hR_one hR_bound using hex
  have ⟨w₀, hw₀⟩ := hW
  refine ⟨W.sup' hW R_fun, (hR_one w₀).trans (Finset.le_sup' R_fun hw₀), fun r hr ↦ ?_⟩
  dsimp only
  let F_sm : ℂ → Set ℝ := fun w ↦ Set.Ioc 0 (2 * Real.pi) ∩
    {θ : ℝ | ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)}
  have hmeas : MeasurableSet (Set.Ioc 0 (2 * Real.pi) ∩
      {θ : ℝ | ∃ w ∈ W, ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)}) := by
    rw [show {θ : ℝ | ∃ w ∈ W, ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)} =
        ⋃ w ∈ W, {θ : ℝ | ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)} by ext; simp]
    exact measurableSet_Ioc.inter (Finset.measurableSet_biUnion W fun w hw ↦
      (isOpen_lt ((hdiff w hw).continuous.comp (continuous_circleMap 0 r)).norm
        continuous_const).measurableSet)
  have hsum_eq : ∑ _w ∈ W, ENNReal.ofReal (η / (2 * (W.card : ℝ))) = ENNReal.ofReal (η / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp [(Nat.cast_pos.mpr (Finset.Nonempty.card_pos hW)).ne']
  have hsub_sm : Set.Ioc 0 (2 * Real.pi) ∩
      {θ : ℝ | ∃ w ∈ W, ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)} ⊆
      ⋃ w ∈ W, F_sm w := fun θ ⟨hI, w, hw, hlt⟩ ↦
    Set.mem_iUnion₂.mpr ⟨w, hw, hI, hlt⟩
  refine ⟨hmeas, Set.inter_subset_left,
    (measure_mono hsub_sm).trans_lt
      ((measure_biUnion_finset_le W F_sm).trans_lt
        (((Finset.sum_le_sum fun w hw ↦
          hR_bound w hw r ((Finset.le_sup' R_fun hw).trans hr)).trans_eq hsum_eq).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))))⟩

private lemma good_set_integrand_bound {q : ℕ} {W : Finset ℂ} (hW : W.Nonempty)
    {G : ℂ → ℂ → ℂ} {τ C₁ δ r θ : ℝ} (hr1 : 1 ≤ r)
    (hcard : (W.card : ℝ) * Real.exp (C₁ * r ^ τ - (δ / 2) * r ^ q) ≤ 1 / 2)
    (hG_up : ∀ w ∈ W, ‖G w (circleMap 0 r θ)‖ ≤ Real.exp (C₁ * r ^ τ))
    (hG_lo : ∀ w ∈ W, Real.exp (-(δ / 2) * r ^ q) ≤ ‖G w (circleMap 0 r θ)‖)
    (hsep : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
      δ ≤ |((w₁ - w₂) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re|) :
    |Real.log ‖∑ w ∈ W, G w (circleMap 0 r θ) * Complex.exp (w * (circleMap 0 r θ) ^ q)‖ -
        r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)| ≤
      Real.log 2 + ∑ w ∈ W, (Real.posLog ‖G w (circleMap 0 r θ)‖ +
        Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖) := by
  let z : ℂ := circleMap 0 r θ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hz_pow : z ^ q = (r ^ q : ℝ) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) := by
    dsimp only [z, circleMap]
    rw [zero_add, mul_pow, ← exp_natCast_mul, ← Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  obtain ⟨w₀, hw₀, hw₀_max⟩ := Finset.exists_mem_eq_sup' hW
    fun w ↦ (w * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re
  have hM_eq : expSupportFun (W.image star) ((q : ℝ) * θ) =
      (w₀ * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re := by
    rw [expSupportFun_image_star_of_nonempty hW, hw₀_max]
  have hGw₀_ne : G w₀ z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (hG_lo w₀ hw₀))
  let u : ℂ := ∑ w ∈ W.erase w₀, (G w z / G w₀ z) * Complex.exp ((w - w₀) * z ^ q)
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans (((Finset.sum_le_sum fun w hw ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.erase_subset w₀ W))) (Real.exp_pos _).le).trans hcard))
    have hwW := Finset.mem_of_mem_erase hw
    have hre_le0 : ((w - w₀) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re ≤ 0 := by
      rw [sub_mul, Complex.sub_re, sub_nonpos, ← hw₀_max]
      exact Finset.le_sup' (fun v ↦ (v * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re) hwW
    have hre_z : ((w - w₀) * z ^ q).re ≤ -δ * r ^ q := by
      have hre_neg : ((w - w₀) * Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I)).re ≤ -δ := by
        linarith [abs_of_nonpos hre_le0 ▸ hsep w hwW w₀ hw₀ (Finset.ne_of_mem_erase hw)]
      rw [hz_pow, mul_left_comm, Complex.re_ofReal_mul, mul_comm (r ^ q)]
      exact mul_le_mul_of_nonneg_right hre_neg (pow_nonneg hr_pos.le q)
    rw [norm_mul, norm_div, Complex.norm_exp]
    exact ((mul_le_mul (div_le_div₀ (Real.exp_pos _).le (hG_up w hwW) (Real.exp_pos _)
      (hG_lo w₀ hw₀)) (Real.exp_le_exp.mpr hre_z) (Real.exp_pos _).le (by positivity))).trans_eq
      (by rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring)
  have h1u_lo : (1 / 2 : ℝ) ≤ ‖1 + u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith
  have hlog_1u : |Real.log ‖1 + u‖| ≤ Real.log 2 := abs_le.mpr
    ⟨by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h1u_lo,
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]],
      Real.log_le_log (by linarith) ((norm_add_le _ _).trans (by rw [norm_one]; linarith))⟩
  have hsum_eq : ∑ w ∈ W, G w z * Complex.exp (w * z ^ q) =
      G w₀ z * Complex.exp (w₀ * z ^ q) * (1 + u) := by
    rw [← Finset.add_sum_erase W _ hw₀, mul_add, mul_one]
    congr 1
    dsimp only [u]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [mul_mul_mul_comm, mul_div_cancel₀ _ hGw₀_ne, ← Complex.exp_add]
      congr 2
      ring
  have hlog_eq : Real.log ‖∑ w ∈ W, G w z * Complex.exp (w * z ^ q)‖ -
      r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ) =
      Real.log ‖G w₀ z‖ + Real.log ‖1 + u‖ := by
    rw [hsum_eq, norm_mul, norm_mul, Complex.norm_exp, hM_eq, hz_pow, mul_left_comm,
      Complex.re_ofReal_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hGw₀_ne)
        (Real.exp_pos _).ne') (by linarith : ‖1 + u‖ ≠ 0),
      Real.log_mul (norm_ne_zero_iff.mpr hGw₀_ne) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog_eq]
  refine (abs_add_le _ _).trans ?_
  rw [Real.abs_log_eq_posLog_add_posLog_inv ‖G w₀ z‖, ← norm_inv]
  linarith [Finset.single_le_sum (f := fun w ↦ Real.posLog ‖G w z‖ + Real.posLog ‖(G w z)⁻¹‖)
    (fun _ _ ↦ add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hw₀]

private lemma posLog_le_two_mul_sqrt_self {x : ℝ} (hx : 0 ≤ x) : Real.posLog x ≤ 2 * √x := by
  have hle := (Real.posLog_le_abs √x).trans_eq (abs_of_nonneg (Real.sqrt_nonneg x))
  calc Real.posLog x = Real.posLog ((√x) ^ 2) := by rw [Real.sq_sqrt hx]
    _ = 2 * Real.posLog √x := by rw [Real.posLog_pow, Nat.cast_ofNat]
    _ ≤ 2 * √x := by linarith

private lemma posLog_inv_bound_on_sphere {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
    (hg_ne : g ≠ 0) {q : ℕ} {C_g r η : ℝ} (hr1 : 1 ≤ r) (hη0 : 0 < η)
    (hC_g_nn : 0 ≤ C_g)
    (hchar_4r : ValueDistribution.characteristic g ⊤ (4 * r) ≤ C_g * r ^ q) :
    ∃ S : Finset ℂ, ∃ d : ℂ → ℕ,
      (∑ u ∈ S, (d u : ℝ)) ≤ 8 * C_g * r ^ q +
        4 * max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| ∧
      ∀ z ∈ sphere (0 : ℂ) r, Real.posLog ‖g z‖⁻¹ ≤
        (6 * C_g * r ^ q +
          3 * max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|) +
        (∑ u ∈ S, (d u : ℝ)) * Real.posLog (4 / η) +
        ∑ u ∈ S, (d u : ℝ) * (2 * √η * √r * ‖z - u‖ ^ (-(1 / 2 : ℝ))) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hg_mero : Meromorphic g := meromorphic_of_differentiable hg_diff
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hg_ne
  have hZ_fin : ({z ∈ closedBall (0 : ℂ) (3 * r) | g z = 0}).Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hg_an isPreconnected_univ
      (Set.mem_univ z₀) hz₀ (isCompact_closedBall 0 (3 * r)) (Set.subset_univ _)
  obtain ⟨R', hR'_mem, hR'_not⟩ :=
    (Set.Ioo_infinite (show 2 * r < 3 * r by linarith)).exists_notMem_finset
      (hZ_fin.toFinset.image norm)
  have h2r_R' : 2 * r < R' := hR'_mem.1
  have hR'_3r : R' < 3 * r := hR'_mem.2
  have hR'_pos : 0 < R' := by linarith
  have hR'1 : 1 ≤ R' := by linarith
  have hR'_4r : R' < 4 * r := by linarith
  have hsphere_ne : ∀ ζ ∈ sphere (0 : ℂ) R', g ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hζ_norm : ‖ζ‖ = R' := by simpa using hζ
    rw [← hζ_norm] at hR'_not
    exact hR'_not (Finset.mem_image_of_mem norm
      (hZ_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith), h0⟩))
  let CB : Set ℂ := closedBall (0 : ℂ) R'
  let D := divisor g CB
  have hD_fin : D.support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall 0 R')
  let S : Finset ℂ := hD_fin.toFinset
  have hord_ne_top : ∀ u : CB, meromorphicOrderAt g u ≠ ⊤ := by
    rw [← (hg_an.mono (Set.subset_univ _)).meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨nonempty_closedBall.mpr hR'_pos.le, (convex_closedBall 0 R').isPreconnected⟩]
    refine ⟨⟨(R' : ℂ), mem_closedBall_zero_iff.mpr (by simp [abs_of_pos hR'_pos])⟩, ?_⟩
    rw [(hg_an _ trivial).meromorphicOrderAt_eq, (hg_an _ trivial).analyticOrderAt_eq_zero.mpr
      (hsphere_ne (R' : ℂ) (by simp [abs_of_pos hR'_pos]))]
    simp
  have hS_lt : ∀ u ∈ S, ‖u‖ < R' := fun u hu ↦ by
    have hu_supp : D u ≠ 0 := hD_fin.mem_toFinset.mp hu
    have hu_CB : u ∈ CB := (divisor g CB).supportWithinDomain hu_supp
    refine (mem_closedBall_zero_iff.mp hu_CB).lt_of_ne fun heq ↦ hu_supp ?_
    rw [hg_mero.meromorphicOn.divisor_apply hu_CB, (hg_an u trivial).meromorphicOrderAt_eq,
      (hg_an u trivial).analyticOrderAt_eq_zero.mpr (hsphere_ne u (by simpa using heq))]
    simp
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := (hg_an.mono (Set.subset_univ _)).divisor_nonneg
  let d : ℂ → ℕ := fun u ↦ (D u).toNat
  have hd_cast : ∀ u : ℂ, (d u : ℤ) = D u := fun u ↦ Int.toNat_of_nonneg (hD_nn u)
  obtain ⟨g₀, hg₀_an, hg₀_ne, hfg_cod⟩ :=
    hg_mero.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
  have hfinprod_eq : factorizedRational (D : ℂ → ℤ) = fun z ↦ ∏ u ∈ S, (z - u) ^ (d u) := by
    rw [Function.FactorizedRational.finprod_eq_fun hD_fin]
    ext z
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · exact Finset.prod_congr rfl fun u _ ↦ by simp only [← hd_cast u, zpow_natCast]
    · intro u hu
      have hDu : D u ≠ 0 := fun h0 ↦ hu (by simp [h0])
      exact Finset.mem_coe.mpr (hD_fin.mem_toFinset.mpr hDu)
  let G_harm : ℂ → ℂ := fun z ↦ g₀ z * ∏ u ∈ S, ValueDistribution.blaschkeDenom R' u z ^ (d u)
  have hG_harm : HarmonicOnNhd (fun z ↦ Real.log ‖G_harm z‖) (closedBall (0 : ℂ) R') :=
    fun z hz ↦ ((hg₀_an z hz).mul (Finset.analyticAt_fun_prod S fun u _ ↦
      (ValueDistribution.analyticAt_blaschkeDenom R' u z).pow (d u))).harmonicAt_log_norm
      (mul_ne_zero (hg₀_ne ⟨z, hz⟩) (Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _
        (ValueDistribution.blaschkeDenom_ne_zero_of_mem_closedBall hR'_pos (hS_lt u hu) hz)))
  let c₀ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  have hM_le : (∑ u ∈ S, (d u : ℝ)) ≤ 8 * C_g * r ^ q + 4 * c₀ := by
    have hsum_eq : (∑ u ∈ S, (d u : ℝ)) = ∑ u ∈ S, |(D u : ℝ)| := Finset.sum_congr rfl fun u _ ↦ by
      rw [abs_of_nonneg (Int.cast_nonneg (hD_nn u))]
      exact_mod_cast (hd_cast u)
    have hfac : 4 * r / (4 * r - R') ≤ 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hR'_4r)]
      linarith
    have hT_le :
        2 * ValueDistribution.characteristic g ⊤ (4 * r) + c₀ ≤ 2 * (C_g * r ^ q) + c₀ := by gcongr
    rw [hsum_eq]
    exact (ValueDistribution.sum_abs_divisor_closedBall_le_characteristic hg_mero
      hR'1 hR'_4r hD_fin).2.trans ((mul_le_mul hfac hT_le
        (add_nonneg (mul_nonneg zero_le_two (ValueDistribution.characteristic_nonneg (by linarith)))
          hc₀_nn) zero_le_four).trans_eq (by ring))
  have hsphere_abs : sphere (0 : ℂ) |R'| = sphere (0 : ℂ) R' := by rw [abs_of_pos hR'_pos]
  have hG_avg_eq : ∀ z ∈ ball (0 : ℂ) R',
      Real.log ‖G_harm z‖ = circleAverage (poissonKernel 0 z • fun ζ ↦ Real.log ‖g ζ‖) 0 R' :=
    fun z hz ↦ by
      rw [← hG_harm.circleAverage_poissonKernel_smul hz]
      refine circleAverage_congr_codiscreteWithin ?_ hR'_pos.ne'
      filter_upwards [codiscreteWithin_mono (hsphere_abs ▸ sphere_subset_closedBall) hfg_cod,
        self_mem_codiscreteWithin (sphere (0 : ℂ) |R'|)] with ζ hζ_eq hζ_sph
      have hnorm_eq : ‖g ζ‖ = ‖G_harm ζ‖ := by
        rw [hζ_eq, Pi.smul_apply', smul_eq_mul, hfinprod_eq, norm_mul, norm_mul, mul_comm _ ‖g₀ ζ‖]
        congr 1
        rw [norm_prod, norm_prod]
        exact Finset.prod_congr rfl fun u _ ↦ by
          rw [norm_pow, norm_pow,
            ValueDistribution.norm_blaschkeDenom_eq_norm_sub hR'_pos u (hsphere_abs ▸ hζ_sph)]
      rw [smul_eq_mul, smul_eq_mul, Pi.mul_apply, Pi.mul_apply, hnorm_eq]
  have hG_harm_bd : ∀ z ∈ sphere (0 : ℂ) r,
      Real.posLog ‖G_harm z‖⁻¹ ≤ 6 * C_g * r ^ q + 3 * c₀ := fun z hz ↦ by
    have hz_norm : ‖z‖ = r := by simpa using hz
    have hz_ball : z ∈ ball (0 : ℂ) R' := mem_ball_zero_iff.mpr (by linarith)
    have hK_bd : ∀ ζ ∈ sphere (0 : ℂ) |R'|,
        poissonKernel 0 z ζ * (-Real.log ‖g ζ‖) ≤ 3 * |Real.log ‖g ζ‖| := fun ζ hζ ↦ by
      have hζ_sph : ζ ∈ sphere (0 : ℂ) R' := hsphere_abs ▸ hζ
      have hK_nn : 0 ≤ poissonKernel 0 z ζ := TauCeti.poissonKernel_nonneg
        (by simp [hz_norm, (by simpa using hζ_sph : ‖ζ‖ = R'), (by linarith : r ≤ R')])
      have hK_le : poissonKernel 0 z ζ ≤ 3 := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        exact (by simpa [herglotzRieszKernel_def] using
          re_herglotzRieszKernel_le hζ_sph hz_ball :
            (herglotzRieszKernel 0 z ζ).re ≤ (R' + ‖z‖) / (R' - ‖z‖)).trans
          (by rw [hz_norm, div_le_iff₀ (by linarith)]; linarith)
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hK_nn).trans
        (mul_le_mul_of_nonneg_right hK_le (abs_nonneg _))
    have hlog_int := hg_mero.meromorphicOn.circleIntegrable_log_norm (c := 0) (R := R')
    have hz_ns : z ∉ sphere (0 : ℂ) |R'| := by
      rw [hsphere_abs, mem_sphere_zero_iff_norm, hz_norm]
      linarith
    have havg_abs : circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R' =
        ValueDistribution.proximity g ⊤ R' + ValueDistribution.proximity g⁻¹ ⊤ R' := by
      rw [show (fun ζ : ℂ ↦ |Real.log ‖g ζ‖|) =
          fun ζ ↦ Real.posLog ‖g ζ‖ + Real.posLog ‖g ζ‖⁻¹ from
            funext fun ζ ↦ Real.abs_log_eq_posLog_add_posLog_inv ‖g ζ‖,
        circleAverage_fun_add hg_mero.meromorphicOn.circleIntegrable_posLog_norm
          (by simpa using hg_mero.inv.meromorphicOn.circleIntegrable_posLog_norm (R := R'))]
      simp [ValueDistribution.proximity_top]
    have hm1 : ValueDistribution.proximity g ⊤ R' ≤ ValueDistribution.characteristic g ⊤ R' :=
      le_add_of_nonneg_right (ValueDistribution.logCounting_nonneg hR'1)
    have hinv := proximity_inv_le_characteristic_add hg_mero hR'1
    have hmono_T := ValueDistribution.characteristic_monotoneOn hg_mero hR'_pos
      (by linarith : 0 < 4 * r) hR'_4r.le
    have hlog_G : -Real.log ‖G_harm z‖ ≤ 6 * C_g * r ^ q + 3 * c₀ := by
      rw [hG_avg_eq z hz_ball,
        show -circleAverage (poissonKernel 0 z • fun ζ ↦ Real.log ‖g ζ‖) 0 R' =
          circleAverage (fun ζ ↦ poissonKernel 0 z ζ * (-Real.log ‖g ζ‖)) 0 R' by
          rw [← neg_one_smul ℝ (circleAverage _ 0 R'), ← circleAverage_smul]
          congr 1; ext ζ; simp [mul_neg]]
      calc circleAverage (fun ζ ↦ poissonKernel 0 z ζ * (-Real.log ‖g ζ‖)) 0 R'
          ≤ circleAverage (fun ζ ↦ 3 * |Real.log ‖g ζ‖|) 0 R' := circleAverage_mono
            (hlog_int.fun_neg.fun_continuousOn_mul (TauCeti.continuousOn_poissonKernel hz_ns))
            (hlog_int.fun_abs.const_smul (a := (3 : ℝ))) hK_bd
        _ = 3 * circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R' := by
            simpa [smul_eq_mul] using circleAverage_fun_smul (a := (3 : ℝ))
              (f := fun ζ ↦ |Real.log ‖g ζ‖|) (c := 0) (R := R')
        _ ≤ 3 * (2 * C_g * r ^ q + c₀) := by rw [havg_abs]; dsimp only [c₀]; linarith
        _ = 6 * C_g * r ^ q + 3 * c₀ := by ring
    rw [Real.posLog_apply, Real.log_inv]
    exact max_le (by positivity) (by linarith)
  refine ⟨S, d, hM_le, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : ℂ) R' :=
    mem_ball_zero_iff.mpr (by linarith [(by simpa using hz : ‖z‖ = r)])
  have hz_CB : z ∈ CB := ball_subset_closedBall hz_ball
  by_cases hgz : g z = 0
  · rw [hgz, norm_zero, inv_zero, Real.posLog_zero]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_g_nn) (pow_nonneg hr_pos.le q))
        (mul_nonneg (by norm_num) hc₀_nn)
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) Real.posLog_nonneg
    · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hPg_an : AnalyticAt ℂ (factorizedRational (D : ℂ → ℤ) • g₀) z :=
      (Function.FactorizedRational.analyticAt (hD_nn z)).smul (hg₀_an z hz_CB)
    have hz_acc : AccPt z (𝓟 CB) := accPt_iff_frequently_nhdsNE.mpr <| compl_notMem <|
      mem_nhdsWithin.mpr ⟨ball 0 R', isOpen_ball, hz_ball, fun _ hx ↦ ball_subset_closedBall hx.1⟩
    have hnhds : g =ᶠ[𝓝 z] (factorizedRational (D : ℂ → ℤ) • g₀) :=
      ((hg_an z trivial).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        hPg_an.continuousAt).mp <|
        (hg_mero.meromorphicOn z hz_CB).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
          hPg_an.meromorphicAt hz_CB hz_acc hfg_cod
    have hg_eq : g z = G_harm z * ∏ u ∈ S, ((z - u) / ValueDistribution.blaschkeDenom R' u z) ^
        (d u) := by
      have h0 := hnhds.eq_of_nhds
      rw [Pi.smul_apply', smul_eq_mul, hfinprod_eq] at h0
      rw [h0, mul_comm _ (g₀ z), mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u hu ↦ by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _
          (ValueDistribution.blaschkeDenom_ne_zero_of_mem_closedBall hR'_pos (hS_lt u hu) hz_CB))]
    have hinv_norm : ‖g z‖⁻¹ =
        ‖G_harm z‖⁻¹ * ∏ u ∈ S, (‖ValueDistribution.blaschkeDenom R' u z / (z - u)‖) ^ (d u) := by
      rw [hg_eq, norm_mul, mul_inv, norm_prod, ← Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun u _ ↦ by
        rw [norm_pow, ← inv_pow, norm_div, inv_div, ← norm_div]
    have hprod_pl : Real.posLog ‖g z‖⁻¹ ≤ Real.posLog ‖G_harm z‖⁻¹ +
        ∑ u ∈ S, (d u : ℝ) * Real.posLog ‖ValueDistribution.blaschkeDenom R' u z / (z - u)‖ :=
      hinv_norm ▸ Real.posLog_mul.trans (add_le_add le_rfl
        ((Real.posLog_prod S _).trans (Finset.sum_le_sum fun u _ ↦ by rw [Real.posLog_pow])))
    have hterm_pl : ∀ u ∈ S, Real.posLog ‖ValueDistribution.blaschkeDenom R' u z / (z - u)‖ ≤
        Real.posLog (4 / η) + 2 * √η * √r * ‖z - u‖ ^ (-(1 / 2 : ℝ)) := fun u hu ↦ by
      have hzu_ne : z - u ≠ 0 := fun h0 ↦ hgz (by
        have hd_ne : d u ≠ 0 := fun hd0 ↦
          hD_fin.mem_toFinset.mp hu (by rw [← hd_cast u, hd0]; rfl)
        rw [hg_eq, Finset.prod_eq_zero hu (by rw [h0, zero_div, zero_pow hd_ne]), mul_zero])
      have hB_le : ‖ValueDistribution.blaschkeDenom R' u z‖ ≤ 4 * r := by
        rw [ValueDistribution.blaschkeDenom_apply, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hR'_pos.le]
        have hnum : ‖(R' : ℂ) ^ 2 - conj u * z‖ ≤ R' * (4 * r) := by
          refine ((norm_sub_le _ _).trans ?_).trans (by nlinarith [hR'_3r] : R' ^ 2 + R' * r ≤ _)
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'_pos.le,
            norm_mul, RCLike.norm_conj]
          have hzn : ‖z‖ = r := by simpa using hz
          gcongr
          · exact (hS_lt u hu).le
          · exact hzn.le
        exact (div_le_div_of_nonneg_right hnum hR'_pos.le).trans_eq
          (mul_div_cancel_left₀ _ hR'_pos.ne')
      have hzu_pos : 0 < ‖z - u‖ := norm_pos_iff.mpr hzu_ne
      have hdiv_le : ‖ValueDistribution.blaschkeDenom R' u z / (z - u)‖ ≤
          (4 / η) * (η * r * ‖z - u‖⁻¹) := by
        rw [norm_div, show (4 / η) * (η * r * ‖z - u‖⁻¹) = (4 * r) / ‖z - u‖ by
          field_simp [hη0.ne']]
        exact div_le_div_of_nonneg_right hB_le hzu_pos.le
      have hpl1 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hdiv_le
      have hpl3 : Real.posLog (η * r * ‖z - u‖⁻¹) ≤ 2 * √η * √r * ‖z - u‖ ^ (-(1 / 2 : ℝ)) := by
        refine (posLog_le_two_mul_sqrt_self (by positivity)).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg hη0.le hr_pos.le), Real.sqrt_mul hη0.le,
          Real.sqrt_eq_rpow ‖z - u‖⁻¹, Real.inv_rpow hzu_pos.le, ← Real.rpow_neg hzu_pos.le]
        ring
      linarith [Real.posLog_mul (x := 4 / η) (y := η * r * ‖z - u‖⁻¹)]
    have hsum_pl : ∑ u ∈ S, (d u : ℝ) *
        Real.posLog ‖ValueDistribution.blaschkeDenom R' u z / (z - u)‖ ≤
        (∑ u ∈ S, (d u : ℝ)) * Real.posLog (4 / η) +
          ∑ u ∈ S, (d u : ℝ) * (2 * √η * √r * ‖z - u‖ ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u hu ↦ by rw [← mul_add]; gcongr; exact hterm_pl u hu
    linarith [hG_harm_bd z hz]

private lemma integrableOn_abs_log_sub_expSupportFun {g : ℂ → ℂ} (hg_mero : Meromorphic g)
    (W : Finset ℂ) (q : ℕ) (r : ℝ) :
    IntegrableOn (fun θ : ℝ ↦
      |Real.log ‖g (circleMap 0 r θ)‖ - r ^ q * expSupportFun W ((q : ℝ) * θ)|)
      (Set.Ioc 0 (2 * Real.pi)) volume := by
  have h2 : IntegrableOn (fun θ ↦ r ^ q * expSupportFun W ((q : ℝ) * θ))
      (Set.Ioc 0 (2 * Real.pi)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    exact (continuous_const.mul ((continuous_expSupportFun W).comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi)
  exact ((integrableOn_circleMap_log hg_mero r).sub h2).abs

private lemma bad_set_integral_bound {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g) (hg_ne : g ≠ 0)
    {W : Finset ℂ} {q : ℕ} {C_g K r η : ℝ} (hr1 : 1 ≤ r) (hη0 : 0 < η)
    (hC_g_nn : 0 ≤ C_g) (hK_nn : 0 ≤ K)
    (hg_pl : ∀ z ∈ closedBall (0 : ℂ) (4 * r), Real.posLog ‖g z‖ ≤ C_g * r ^ q)
    (hchar_4r : ValueDistribution.characteristic g ⊤ (4 * r) ≤ C_g * r ^ q)
    (hM_bd : ∀ φ : ℝ, |expSupportFun (W.image star) φ| ≤ K)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ioc 0 (2 * Real.pi))
    (hE_vol : volume E ≤ ENNReal.ofReal (2 * η)) :
    (2 * Real.pi)⁻¹ * ∫ θ in E,
        |Real.log ‖g (circleMap 0 r θ)‖ - r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)| ≤
      (2 * η * (7 * C_g + K) + 128 * C_g * √η) * r ^ q +
        (6 * η + 64 * √η) *
          max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hrq_nn : 0 ≤ r ^ q := pow_nonneg hr_pos.le q
  let c₀ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  obtain ⟨S, d, hM_le, hposLog_inv⟩ :=
    posLog_inv_bound_on_sphere hg_diff hg_ne hr1 hη0 hC_g_nn hchar_4r
  let M_S : ℝ := ∑ u ∈ S, (d u : ℝ)
  let C_const : ℝ := (7 * C_g + K) * r ^ q + 3 * c₀ + M_S * Real.posLog (4 / η)
  let φ : ℂ → ℝ → ℝ := fun u θ ↦ ‖circleMap 0 r θ - u‖ ^ (-(1 / 2 : ℝ))
  let ψ : ℂ → ℝ → ℝ := fun u θ ↦ ((d u : ℝ) * (2 * √η * √r)) * φ u θ
  let F : ℝ → ℝ := fun θ ↦
    |Real.log ‖g (circleMap 0 r θ)‖ - r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)|
  have hpt : ∀ θ ∈ E, F θ ≤ C_const + ∑ u ∈ S, ψ u θ := fun θ _ ↦ by
    let z : ℂ := circleMap 0 r θ
    have htri : F θ ≤ (Real.posLog ‖g z‖ + Real.posLog ‖g z‖⁻¹) +
        r ^ q * |expSupportFun (W.image star) ((q : ℝ) * θ)| :=
      (abs_sub _ _).trans_eq (by
        rw [Real.abs_log_eq_posLog_add_posLog_inv, abs_mul, abs_of_nonneg hrq_nn])
    have h1 := hg_pl z (mem_closedBall_zero_iff.mpr (by
      rw [norm_circleMap_zero, abs_of_pos hr_pos]; linarith))
    have h2 := hposLog_inv z (circleMap_mem_sphere 0 hr_pos.le θ)
    have h3 : r ^ q * |expSupportFun (W.image star) ((q : ℝ) * θ)| ≤ K * r ^ q := by
      rw [mul_comm K (r ^ q)]
      exact mul_le_mul_of_nonneg_left (hM_bd _) hrq_nn
    have hsum_ψ : ∑ u ∈ S, (d u : ℝ) * (2 * √η * √r * ‖z - u‖ ^ (-(1 / 2 : ℝ))) =
        ∑ u ∈ S, ψ u θ := Finset.sum_congr rfl fun u _ ↦ by dsimp only [ψ, φ, z]; ring
    dsimp only [C_const, M_S]
    linarith
  have hφ_int_Ioc : ∀ u : ℂ, IntegrableOn (φ u) (Set.Ioc 0 (2 * Real.pi)) volume := fun u ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((circleIntegrable_def _ 0 r).mp
        (ValueDistribution.circleIntegrable_norm_sub_rpow_neg_half hr_pos u))
  have hψ_int : ∀ u ∈ S, IntegrableOn (ψ u) E volume := fun u _ ↦
    ((hφ_int_Ioc u).mono_set hE_sub).const_mul _
  have hE_lt : volume E < ⊤ := hE_vol.trans_lt ENNReal.ofReal_lt_top
  have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in E, F θ ≤
      ((2 * Real.pi)⁻¹ * ∫ _ in E, C_const) + (2 * Real.pi)⁻¹ * ∑ u ∈ S, ∫ θ in E, ψ u θ := by
    let H_bad : ℝ → ℝ := fun θ ↦ C_const + (∑ u ∈ S, ψ u) θ
    have hH_bad_int : IntegrableOn H_bad E volume :=
      (integrableOn_const (C := C_const) hE_lt.ne).add
        (MeasureTheory.integrable_finsetSum' S hψ_int)
    have hmono := MeasureTheory.setIntegral_mono_on
      ((integrableOn_abs_log_sub_expSupportFun (meromorphic_of_differentiable hg_diff)
        (W.image star) q r).mono_set hE_sub)
      hH_bad_int hE_meas fun θ hθ ↦ by
        dsimp only [H_bad]
        rw [Finset.sum_apply]
        exact hpt θ hθ
    rw [MeasureTheory.integral_add (integrableOn_const (C := C_const) hE_lt.ne)
      (MeasureTheory.integrable_finsetSum' S hψ_int)] at hmono
    simp_rw [Finset.sum_apply] at hmono
    rw [MeasureTheory.integral_finsetSum S hψ_int] at hmono
    linarith [mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hconst_int : (2 * Real.pi)⁻¹ * ∫ _ in E, C_const ≤
      2 * η * ((7 * C_g + K) * r ^ q + 3 * c₀) + 8 * √η * M_S := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hvol_real : volume.real E ≤ 2 * η :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_vol).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hC_nn : 0 ≤ C_const := add_nonneg (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) Real.posLog_nonneg)
    have hpl4 : Real.posLog (4 / η) ≤ 4 / √η :=
      (posLog_le_two_mul_sqrt_self (by positivity)).trans_eq
        (by rw [Real.sqrt_div (by positivity),
              show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
            ring)
    have hη_sq : 2 * η * (4 / √η) = 8 * √η := by
      field_simp [(Real.sqrt_pos.mpr hη0).ne']
      nlinarith [Real.mul_self_sqrt hη0.le]
    calc (2 * Real.pi)⁻¹ * (volume.real E * C_const)
        ≤ 1 * (2 * η * C_const) := mul_le_mul
          (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
          (mul_le_mul_of_nonneg_right hvol_real hC_nn) (by positivity) zero_le_one
      _ ≤ 2 * η * ((7 * C_g + K) * r ^ q + 3 * c₀) + (2 * η * (4 / √η)) * M_S := by
          rw [one_mul]
          dsimp only [C_const]
          rw [mul_add, show 2 * η * (M_S * Real.posLog (4 / η)) =
            (2 * η * Real.posLog (4 / η)) * M_S by ring]
          have hM_nn : 0 ≤ M_S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          gcongr
      _ = 2 * η * ((7 * C_g + K) * r ^ q + 3 * c₀) + 8 * √η * M_S := by rw [hη_sq]
  have hsing_sum : (2 * Real.pi)⁻¹ * ∑ u ∈ S, ∫ θ in E, ψ u θ ≤ 8 * √η * M_S := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, mul_comm])
    have havg_u : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), φ u θ ≤ 4 / √r := by
      have havg := ValueDistribution.circleAverage_norm_sub_rpow_neg_half_le hr_pos u
      rwa [Real.circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    have hmono_u := MeasureTheory.setIntegral_mono_set (hφ_int_Ioc u)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hE_sub.eventuallySubset
    rw [MeasureTheory.integral_const_mul, mul_left_comm]
    calc (d u : ℝ) * (2 * √η * √r) * ((2 * Real.pi)⁻¹ * ∫ θ in E, φ u θ)
        ≤ (d u : ℝ) * (2 * √η * √r) * (4 / √r) := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hmono_u (by positivity)).trans havg_u) (by positivity)
      _ = (d u : ℝ) * (8 * √η) := by field_simp [(Real.sqrt_pos.mpr hr_pos).ne']; ring
  have : 16 * √η * M_S ≤ 16 * √η * (8 * C_g * r ^ q + 4 * c₀) := by gcongr
  linarith [show (2 * η * (7 * C_g + K) + 128 * C_g * √η) * r ^ q + (6 * η + 64 * √η) * c₀ =
    2 * η * ((7 * C_g + K) * r ^ q + 3 * c₀) + 16 * √η * (8 * C_g * r ^ q + 4 * c₀) by ring]

/-! ### Steinmetz $L^1$ Circle Asymptotic for General Exponential Sums -/

/-- **Steinmetz's $L^1$ circle asymptotic for general exponential sums**: if `1 ≤ q`,
`W : Finset ℂ` is nonempty, and each `G w` (`w ∈ W`) is a nonzero entire function of Nevanlinna
order at most `σ < q`, then for `g z = ∑ w ∈ W, G w z * Complex.exp (w * z ^ q)`,
`(2 * π)⁻¹ * ∫ θ in 0..2π, |log ‖g (r e^{iθ})‖ - r ^ q * h_{\overline{W}}(q θ)| = o(r ^ q)`. -/
theorem isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun {q : ℕ} (hq : 1 ≤ q)
    {W : Finset ℂ} (hW : W.Nonempty) {G : ℂ → ℂ → ℂ} (hdiff : ∀ w ∈ W, Differentiable ℂ (G w))
    (hne : ∀ w ∈ W, G w ≠ 0) {σ : ℝ} (hσ : σ < q)
    (hord : ∀ w ∈ W, ValueDistribution.HasOrderLE (G w) σ) :
    (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      |Real.log ‖∑ w ∈ W, G w (circleMap 0 r θ) * Complex.exp (w * (circleMap 0 r θ) ^ q)‖ -
        r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)|) =o[atTop] fun r : ℝ ↦ r ^ q := by
  let g : ℂ → ℂ := fun z ↦ ∑ w ∈ W, G w z * Complex.exp (w * z ^ q)
  have hg_diff : Differentiable ℂ g := Differentiable.fun_sum fun w hw ↦
    (hdiff w hw).mul ((differentiable_const w).mul (differentiable_id.pow q)).cexp
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    obtain ⟨w₀, hw₀⟩ := hW
    exact hne w₀ hw₀ (eq_zero_of_sum_mul_cexp_mul_pow_eq_zero hq hdiff
      (fun w hw ↦ characteristic_isLittleO_pow_of_hasOrderLE hq hσ (hord w hw))
      (fun z ↦ congr_fun h0 z) w₀ hw₀)
  obtain ⟨τ, C₁, C_g, K, R_bd, hτ_pos, hτ_lt, hC₁_pos, hC_g_pos, hK_pos, hR_bd_one, hM_bd,
    hG_bd, hg_pl, hchar_4r⟩ := exists_growth_bounds_of_hasOrderLE hq hW hdiff hσ hord
  let c₀ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  let F : ℝ → ℝ → ℝ := fun r θ ↦
    |Real.log ‖g (circleMap 0 r θ)‖ - r ^ q * expSupportFun (W.image star) ((q : ℝ) * θ)|
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let A : ℝ := 142 * C_g + 2 * K + 1
  have hA_pos : 0 < A := by positivity
  let η : ℝ := min 1 ((c / (2 * A)) ^ 2)
  have hη0 : 0 < η := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hsqrt_η_le : √η ≤ c / (2 * A) := Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
  have hη_le_sqrt : η ≤ √η := by
    have := Real.sqrt_le_one.mpr hη1
    nlinarith [Real.mul_self_sqrt hη0.le, Real.sqrt_nonneg η]
  obtain ⟨δ, hδ, E_tie, hE_tie_meas, hE_tie_sub, hE_tie_vol, hsep⟩ :=
    exists_tie_set_and_sep hq W hη0
  obtain ⟨R_sm, hR_sm_one, hE_sm⟩ := exists_small_set_bound hq hW hdiff hne hσ hord hδ hη0
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ q) atTop atTop := tendsto_pow_atTop (by omega)
  have hcard_ev :
      ∀ᶠ r in atTop, (W.card : ℝ) * Real.exp (C₁ * r ^ τ - (δ / 2) * r ^ q) ≤ 1 / 2 := by
    have h1 : ∀ᶠ r in atTop, C₁ * r ^ τ ≤ (δ / 4) * r ^ q := by
      filter_upwards [((rpow_isLittleO_pow hτ_lt).const_mul_left C₁).bound
        (by positivity : 0 < δ / 4), eventually_gt_atTop (0 : ℝ)] with r hb hr
      rwa [Real.norm_of_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hr.le τ)),
        Real.norm_of_nonneg (pow_pos hr q).le] at hb
    filter_upwards [h1, hpow_top.eventually_ge_atTop (Real.log (2 * max (W.card : ℝ) 1) / (δ / 4)),
      eventually_gt_atTop (0 : ℝ)] with r hr1 hr2 hr_pos
    have h3 : Real.log (2 * max (W.card : ℝ) 1) ≤ (δ / 4) * r ^ q := by
      rw [mul_comm (δ / 4)]
      exact (div_le_iff₀ (by positivity : 0 < δ / 4)).mp hr2
    have hm : max (W.card : ℝ) 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    calc (W.card : ℝ) * Real.exp (C₁ * r ^ τ - (δ / 2) * r ^ q)
        ≤ (W.card : ℝ) * Real.exp (-Real.log (2 * max (W.card : ℝ) 1)) := by gcongr; linarith
      _ ≤ (max (W.card : ℝ) 1) / (2 * max (W.card : ℝ) 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
          gcongr
          exact le_max_left _ _
      _ = 1 / 2 := by field_simp [hm]
  have hgood_o : (fun r : ℝ ↦ Real.log 2 + ∑ w ∈ W,
      (ValueDistribution.proximity (G w) ⊤ r +
        ValueDistribution.proximity (G w)⁻¹ ⊤ r)) =o[atTop] fun r : ℝ ↦ r ^ q := by
    refine (isLittleO_const_rpow hq (Real.log 2)).add
      ((IsLittleO.sum fun w hw ↦ ?_).congr_left fun r ↦ Finset.sum_apply r W _)
    let cw : ℝ := max |Real.log ‖G w 0‖| |Real.log ‖meromorphicTrailingCoeffAt (G w) 0‖|
    refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
      (((characteristic_isLittleO_pow_of_hasOrderLE hq hσ (hord w hw)).const_mul_left 2).add
        (isLittleO_const_rpow hq cw))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [Real.norm_of_nonneg (add_nonneg (ValueDistribution.proximity_nonneg r)
      (ValueDistribution.proximity_nonneg r))]
    have h1 : ValueDistribution.proximity (G w)⁻¹ ⊤ r ≤
        ValueDistribution.characteristic (G w) ⊤ r + cw :=
      proximity_inv_le_characteristic_add (meromorphic_of_differentiable (hdiff w hw)) hr1
    have h2 : ValueDistribution.proximity (G w) ⊤ r ≤
        ValueDistribution.characteristic (G w) ⊤ r :=
      le_add_of_nonneg_right (ValueDistribution.logCounting_nonneg hr1)
    exact (add_le_add h2 h1).trans_eq (by ring)
  have hconst_ev : ∀ᶠ r in atTop, 70 * c₀ ≤ (c / 4) * r ^ q := by
    filter_upwards [hpow_top.eventually_ge_atTop (70 * c₀ / (c / 4))] with r hr
    rw [mul_comm (c / 4)]
    exact (div_le_iff₀ (by positivity : 0 < c / 4)).mp hr
  filter_upwards [eventually_ge_atTop (max R_bd R_sm), hcard_ev,
    hgood_o.bound (by positivity : 0 < c / 4), hconst_ev] with r hr_bd hcard hgood_bd hconst_bd
  have hr_Rbd : R_bd ≤ r := (le_max_left _ _).trans hr_bd
  have hr1 : 1 ≤ r := hR_bd_one.trans hr_Rbd
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hrq_nn : 0 ≤ r ^ q := pow_nonneg hr_pos.le q
  obtain ⟨hE_sm_meas, hE_sm_sub, hE_sm_vol⟩ := hE_sm r ((le_max_right _ _).trans hr_bd)
  let E_sm : Set ℝ := Set.Ioc 0 (2 * Real.pi) ∩
    {θ : ℝ | ∃ w ∈ W, ‖G w (circleMap 0 r θ)‖ < Real.exp (-(δ / 2) * r ^ q)}
  let E : Set ℝ := E_tie ∪ E_sm
  have hE_meas : MeasurableSet E := hE_tie_meas.union hE_sm_meas
  have hE_sub : E ⊆ Set.Ioc 0 (2 * Real.pi) := Set.union_subset hE_tie_sub hE_sm_sub
  have hE_vol : volume E ≤ ENNReal.ofReal (2 * η) :=
    (measure_union_le _ _).trans ((add_le_add hE_tie_vol.le hE_sm_vol.le).trans_eq
      (by rw [← ENNReal.ofReal_add hη0.le hη0.le, two_mul]))
  have hF_int_Ioc : IntegrableOn (F r) (Set.Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_abs_log_sub_expSupportFun (meromorphic_of_differentiable hg_diff)
      (W.image star) q r
  have hsplit : ∫ θ in Set.Ioc 0 (2 * Real.pi), F r θ =
      (∫ θ in E, F r θ) + ∫ θ in Set.Ioc 0 (2 * Real.pi) \ E, F r θ := by
    have htmp := MeasureTheory.integral_inter_add_sdiff (s := Set.Ioc 0 (2 * Real.pi)) (t := E)
      hE_meas hF_int_Ioc
    rw [Set.inter_eq_right.mpr hE_sub] at htmp
    exact htmp.symm
  have hbad_le : (2 * Real.pi)⁻¹ * ∫ θ in E, F r θ ≤ (c / 2 + c / 4) * r ^ q := by
    have hbd := bad_set_integral_bound hg_diff hg_ne hr1 hη0 hC_g_pos.le hK_pos.le
      (hg_pl r hr_Rbd) (hchar_4r r hr_Rbd) hM_bd hE_meas hE_sub hE_vol
    have hcoef_r : 2 * η * (7 * C_g + K) + 128 * C_g * √η ≤ c / 2 := calc
      2 * η * (7 * C_g + K) + 128 * C_g * √η ≤ A * √η := by
        dsimp only [A]; nlinarith [hη_le_sqrt, hC_g_pos, hK_pos]
      _ ≤ A * (c / (2 * A)) := mul_le_mul_of_nonneg_left hsqrt_η_le hA_pos.le
      _ = c / 2 := by field_simp [hA_pos.ne']
    have h1 := mul_le_mul_of_nonneg_right hcoef_r hrq_nn
    have h2 := mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sqrt_le_one.mpr hη1] : 6 * η + 64 * √η ≤ 70) hc₀_nn
    dsimp only [F, c₀] at hbd ⊢
    linarith
  let h_sum : ℝ → ℝ := ∑ w ∈ W, fun θ ↦
    Real.posLog ‖G w (circleMap 0 r θ)‖ + Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖
  let H : ℝ → ℝ := fun θ ↦ Real.log 2 + h_sum θ
  have h1_int : ∀ w ∈ W, IntegrableOn (fun θ ↦ Real.posLog ‖G w (circleMap 0 r θ)‖)
      (Set.Ioc 0 (2 * Real.pi)) volume := fun w hw ↦
    integrableOn_circleMap_posLog (meromorphic_of_differentiable (hdiff w hw)) r
  have h2_int : ∀ w ∈ W, IntegrableOn (fun θ ↦ Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖)
      (Set.Ioc 0 (2 * Real.pi)) volume := fun w hw ↦
    integrableOn_circleMap_posLog (meromorphic_of_differentiable (hdiff w hw)).inv r
  have hterm_int : ∀ w ∈ W, IntegrableOn (fun θ ↦
      Real.posLog ‖G w (circleMap 0 r θ)‖ + Real.posLog ‖(G w (circleMap 0 r θ))⁻¹‖)
      (Set.Ioc 0 (2 * Real.pi)) volume := fun w hw ↦ (h1_int w hw).add (h2_int w hw)
  have hH_int_Ioc : IntegrableOn H (Set.Ioc 0 (2 * Real.pi)) volume :=
    (integrableOn_const (C := Real.log 2) measure_Ioc_lt_top.ne).add
      (MeasureTheory.integrable_finsetSum' W hterm_int)
  have hmono1 := MeasureTheory.setIntegral_mono_on (hF_int_Ioc.mono_set Set.sdiff_subset)
    (hH_int_Ioc.mono_set Set.sdiff_subset) (measurableSet_Ioc.diff hE_meas) fun θ ⟨hI, hnotE⟩ ↦ by
      have hG_lo : ∀ w ∈ W, Real.exp (-(δ / 2) * r ^ q) ≤ ‖G w (circleMap 0 r θ)‖ := fun w hw ↦ by
        by_contra! hlt
        exact hnotE (Or.inr ⟨hI, w, hw, hlt⟩)
      have hG_up : ∀ w ∈ W, ‖G w (circleMap 0 r θ)‖ ≤ Real.exp (C₁ * r ^ τ) := fun w hw ↦
        hG_bd r hr_Rbd w hw (circleMap 0 r θ)
          (by rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; linarith)
      dsimp only [F, H, h_sum]
      rw [Finset.sum_apply]
      exact good_set_integrand_bound hW hr1 hcard hG_up hG_lo
        (hsep θ ⟨hI, fun h ↦ hnotE (Or.inl h)⟩)
  have hH_eval : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), H θ =
      Real.log 2 + ∑ w ∈ W,
        (ValueDistribution.proximity (G w) ⊤ r + ValueDistribution.proximity (G w)⁻¹ ⊤ r) := by
    rw [MeasureTheory.integral_add (integrableOn_const (C := Real.log 2) measure_Ioc_lt_top.ne)
        (MeasureTheory.integrable_finsetSum' W hterm_int), MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simp_rw [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum W hterm_int, mul_add, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [MeasureTheory.integral_add (h1_int w hw) (h2_int w hw), ValueDistribution.proximity_top,
      ValueDistribution.proximity_top, Real.circleAverage_def, Real.circleAverage_def,
      smul_eq_mul, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, mul_add]
    rfl
  rw [Real.norm_of_nonneg (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (ValueDistribution.proximity_nonneg r) (ValueDistribution.proximity_nonneg r))),
    Real.norm_of_nonneg hrq_nn] at hgood_bd
  have hgood_le : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi) \ E, F r θ ≤ (c / 4) * r ^ q :=
    ((mul_le_mul_of_nonneg_left (hmono1.trans (MeasureTheory.setIntegral_mono_set hH_int_Ioc
      (Eventually.of_forall fun θ ↦ by
        dsimp only [H, h_sum]
        rw [Finset.sum_apply]
        exact add_nonneg (Real.log_nonneg one_le_two)
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg Real.posLog_nonneg Real.posLog_nonneg))
      (Set.sdiff_subset (t := E)).eventuallySubset))
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq hH_eval).trans hgood_bd
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _)),
    Real.norm_of_nonneg hrq_nn, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    hsplit, mul_add]
  linarith

/-! ### Concrete Circle Asymptotic Witnesses -/

/-- Exact vanishing of the circle $L^1$ deviation for the single exponential `Complex.exp`:
`∫ θ in 0..2π, |log ‖exp (circleMap 0 r θ)‖ - r * cos θ| = 0`. -/
theorem intervalIntegral_abs_log_norm_cexp_sub_cos (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      |Real.log ‖Complex.exp (circleMap 0 r θ)‖ - r * Real.cos θ| = 0 := by
  have hpt : ∀ θ : ℝ, |Real.log ‖Complex.exp (circleMap 0 r θ)‖ - r * Real.cos θ| = 0 := fun θ ↦ by
    rw [Complex.norm_exp, Real.log_exp, circleMap, zero_add, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, sub_self, abs_zero]
  simp [hpt]

/-- Multi-frequency witness for Steinmetz's $L^1$ circle asymptotic: for `exp z + exp (-z)`,
`(2 * π)⁻¹ * ∫ θ in 0..2π, |log ‖exp (r e^{iθ}) + exp (-r e^{iθ})‖ - r * (|cos θ|)| = o(r)`. -/
theorem isLittleO_intervalIntegral_abs_log_norm_cexp_add_cexp_neg :
    (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      |Real.log ‖Complex.exp (circleMap 0 r θ) + Complex.exp (-circleMap 0 r θ)‖ -
        r * (|Real.cos θ|)|) =o[atTop] fun r : ℝ ↦ r := by
  let W : Finset ℂ := {1, -1}
  have hW : W.Nonempty := ⟨1, by simp [W]⟩
  have hmain := isLittleO_intervalIntegral_abs_log_norm_sub_expSupportFun (q := 1) le_rfl hW
    (G := fun _ _ ↦ 1) (fun _ _ ↦ differentiable_const 1)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0)) (σ := (0 : ℕ)) (by norm_num)
    (fun _ _ ↦ (isExpPolyOfOrderLe_one_fun 0).hasOrderLE)
  refine hmain.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ pow_one r)
  have hint : (fun θ : ℝ ↦
      |Real.log ‖∑ w ∈ W, (1 : ℂ) * Complex.exp (w * (circleMap 0 r θ) ^ 1)‖ -
        r ^ 1 * expSupportFun (W.image star) (((1 : ℕ) : ℝ) * θ)|) =
      fun θ : ℝ ↦
        |Real.log ‖Complex.exp (circleMap 0 r θ) + Complex.exp (-circleMap 0 r θ)‖ -
          r * (|Real.cos θ|)| := funext fun θ ↦ by
    have hsum : ∑ w ∈ W, (1 : ℂ) * Complex.exp (w * (circleMap 0 r θ) ^ 1) =
        Complex.exp (circleMap 0 r θ) + Complex.exp (-circleMap 0 r θ) := by
      rw [Finset.sum_pair (by norm_num : (1 : ℂ) ≠ -1)]
      simp
    have hsup : expSupportFun (W.image star) (((1 : ℕ) : ℝ) * θ) = |Real.cos θ| := by
      rw [expSupportFun_image_star_of_nonempty hW, Nat.cast_one, one_mul]
      have hsup_pair : W.sup' hW (fun w ↦ (w * Complex.exp ((θ : ℂ) * Complex.I)).re) =
          max ((1 * Complex.exp ((θ : ℂ) * Complex.I)).re)
            (((-1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) := by
        dsimp only [W]
        rw [Finset.sup'_insert (H := Finset.singleton_nonempty (-1)), Finset.sup'_singleton]
      rw [hsup_pair, one_mul, neg_one_mul, Complex.neg_re, Complex.exp_ofReal_mul_I_re,
        ← abs_eq_max_neg]
    rw [hsum, hsup, pow_one]
  dsimp only
  rw [hint]

end Complex
