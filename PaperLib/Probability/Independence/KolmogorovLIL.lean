module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import PaperLib.Probability.LargeDeviations.PetrovBoundedTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kolmogorov's Law of the Iterated Logarithm for Bounded I.I.D. Sums

This module proves Kolmogorov's law of the iterated logarithm for partial sums of centered,
bounded, independent identically distributed real random variables, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.kolmogorov_lil_upper_bounded_iid`: almost-sure upper bound on normalized
  partial sums by `√(Var Z₀) + ε` for every `ε > 0`.
- `ProbabilityTheory.kolmogorov_lil_lower_bounded_iid`: almost-sure frequent lower bound on
  normalized partial sums by `√(Var Z₀) - ε` for every `ε > 0`.
- `ProbabilityTheory.kolmogorov_lil_isBoundedUnder_bounded_iid`: almost-sure upper boundedness and
  coboundedness of the normalized partial-sum sequence, ensuring the `Filter.limsup` is genuine.
- `ProbabilityTheory.kolmogorov_lil_bounded_iid`: Kolmogorov's law of the iterated logarithm,
  identifying the almost-sure `Filter.limsup` of
  `(∑ i ∈ Finset.range n, Z i ω) / √(2 n log (log n))` as `√(Var Z₀)`.

## Source correspondence

- A. N. Kolmogorov, *Über das Gesetz des iterierten Logarithmus*, Math. Ann. 101 (1929),
  126–135; V. V. Petrov, *Limit Theorems of Probability Theory*, Oxford University Press (1995),
  Chapter 7, Theorem 7.1.

## References

* Kazuki Okamura, *Asymptotics of the maximum likelihood estimator of the location parameter of
  Pearson Type VII distribution*, arXiv:2511.03535 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Elementary analytic and probabilistic helpers -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : (1 : ℝ) < Real.log x :=
  ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))).trans_le (Real.log_le_log (by norm_num) hx)

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) :=
  Real.log_pos (one_lt_log_of_three_le hx)

private lemma log_log_mono_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) :=
  Real.log_le_log (by linarith [one_lt_log_of_three_le hx]) (Real.log_le_log (by linarith) hxy)

private lemma log_log_div_le {x : ℝ} (hx : 3 ≤ x) :
    Real.log (Real.log x) / x ≤ 2 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx0.le, Real.log_pow]
    ring
  have h1 : Real.log (Real.log x) ≤ 2 * Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith [one_lt_log_of_three_le hx] : 0 < Real.log x),
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)]
  exact (div_le_div_of_nonneg_right h1 hx0.le).trans_eq (by
    field_simp [(Real.sqrt_pos.mpr hx0).ne']; linarith [Real.mul_self_sqrt hx0.le])

private lemma mul_sqrt_two_div_eq {n c a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    n * (c * Real.sqrt (2 * a / n)) = c * Real.sqrt (2 * n * a) := by
  rw [Real.sqrt_div (by positivity), show Real.sqrt (2 * n * a) =
    Real.sqrt n * Real.sqrt (2 * a) by rw [← Real.sqrt_mul hn.le]; congr 1; ring]
  field_simp [(Real.sqrt_pos.mpr hn).ne']; rw [Real.sq_sqrt hn.le]; ring

private lemma eventually_mul_sqrt_log_log_div_le {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ k : ℕ in atTop, c * Real.sqrt (2 * Real.log (Real.log (f k)) / f k) ≤ B := by
  filter_upwards [hf.eventually_ge_atTop 3,
    (Real.tendsto_sqrt_atTop.comp hf).eventually_ge_atTop (4 * (c / B) ^ 2)] with k hk3 hksq
  dsimp only [Function.comp_apply] at hksq
  have h1 : 2 * Real.log (Real.log (f k)) / f k ≤ 4 / Real.sqrt (f k) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (log_log_div_le hk3) (by norm_num)).trans_eq (by ring)
  have h2 : 4 / Real.sqrt (f k) ≤ (B / c) ^ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have : (B / c) ^ 2 * (4 * (c / B) ^ 2) = 4 := by field_simp [hB.ne', hc.ne']
    nlinarith [sq_nonneg (B / c)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans h2⟩)
    hc.le).trans_eq (by field_simp [hc.ne'])

private lemma chebyshev_block_norm_tail_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    P.real {ω | Real.sqrt (2 * (N : ℝ) * variance (Z 0) P) ≤ ‖∑ i ∈ Finset.Ico k N, Z i ω‖} ≤
      1 / 2 := by
  set σ2 := variance (Z 0) P; set y := Real.sqrt (2 * (N : ℝ) * σ2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h_memLp : ∀ i, MemLp (Z i) 2 P := fun i ↦ (h_ident i).memLp_iff.mpr
    (memLp_of_bounded (h_bdd.mono fun _ hω ↦ abs_le.mp hω) (hZ 0).aestronglyMeasurable 2)
  let T : Ω → ℝ := ∑ i ∈ Finset.Ico k N, Z i
  have hT_memLp : MemLp T 2 P := Finset.sum_induction _ (fun f ↦ MemLp f 2 P)
    (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun i _ ↦ h_memLp i
  have hT_mean : ∫ ω, T ω ∂P = 0 :=
    (Finset.sum_induction (f := Z) (fun f : Ω → ℝ ↦ Integrable f P ∧ ∫ ω, f ω ∂P = 0)
      (fun f g ha hb ↦ ⟨ha.1.add hb.1, by
        change ∫ ω, f ω + g ω ∂P = 0; rw [integral_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩)
      ⟨integrable_zero _ _ _, integral_zero _ _⟩
      (fun i _ ↦ ⟨(h_memLp i).integrable one_le_two, (h_ident i).integral_eq.trans h_mean⟩)).2
  have hT_sq : ∫ ω, (T ω) ^ 2 ∂P = ((N - k : ℕ) : ℝ) * σ2 := by
    rw [← variance_of_integral_eq_zero hT_memLp.aemeasurable hT_mean,
      IndepFun.variance_sum (fun i _ ↦ h_memLp i) (fun i _ j _ hij ↦ h_indep.indepFun hij)]
    simp only [fun i ↦ (h_ident i).variance_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; rfl
  have h_sub : {ω | y ≤ ‖∑ i ∈ Finset.Ico k N, Z i ω‖} ⊆ {ω | y ^ 2 ≤ (T ω) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, T, Finset.sum_apply, Real.norm_eq_abs] at hω ⊢
    rw [← sq_abs (∑ i ∈ Finset.Ico k N, Z i ω)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
  have h_bound : y ^ 2 * P.real {ω | y ≤ ‖∑ i ∈ Finset.Ico k N, Z i ω‖} ≤ (N : ℝ) * σ2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono h_sub) (sq_nonneg y)).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (T ω))
        hT_memLp.integrable_sq (y ^ 2)).trans (hT_sq.trans_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N k) h_var_pos.le)))
  rw [Real.sq_sqrt (by positivity)] at h_bound; have : 0 < 2 * (N : ℝ) * σ2 := by positivity
  nlinarith

private lemma petrov_upper_tail_norm_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ variance (Z 0) P / M) :
    P.real {ω | (n : ℝ) * x ≤ ‖∑ i ∈ Finset.range n, Z i ω‖} ≤
      2 * Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) := by
  have h_pos := petrov_upper_tail_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean
    h_var_pos n hx0 hxM
  have h_nv : variance (-Z 0) P = variance (Z 0) P := variance_neg
  have h_neg := petrov_upper_tail_bounded_iid (Z := fun i ↦ -Z i) (fun i ↦ (hZ_meas i).neg)
    (h_indep.comp (fun _ v ↦ -v) (fun _ ↦ measurable_neg)) (fun i ↦ (h_ident i).comp measurable_neg)
    hM (h_bdd.mono fun _ hω ↦ by simpa [Pi.neg_apply] using hω)
    (by simp only [Pi.neg_apply, integral_neg, h_mean, neg_zero])
    (h_nv.symm ▸ h_var_pos) n hx0 (h_nv.symm ▸ hxM)
  rw [h_nv] at h_neg
  refine (measureReal_mono (s₂ := {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} ∪
    {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, (-Z i) ω}) fun ω hω ↦ ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union, Pi.neg_apply,
    Finset.sum_neg_distrib] at hω ⊢; exact le_abs.mp hω

private lemma identDistrib_sum_Ico_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (a m : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ Finset.Ico a (a + m), Z i ω)
      (fun ω ↦ ∑ i ∈ Finset.range m, Z i ω) P P := by
  let φ₁ : Ω → (Fin m → ℝ) := fun ω i ↦ Z (a + i.val) ω
  let φ₂ : Ω → (Fin m → ℝ) := fun ω i ↦ Z i.val ω
  have h_map₁ : P.map φ₁ = Measure.pi (fun _ : Fin m ↦ P.map (Z 0)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m ↦ (hZ (a + i.val)).aemeasurable).mp
      (h_indep.precomp (fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij)))]
    congr 1; ext i : 1; exact (h_ident (a + i.val)).map_eq
  have h_map₂ : P.map φ₂ = Measure.pi (fun _ : Fin m ↦ P.map (Z 0)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m ↦ (hZ i.val).aemeasurable).mp
      (h_indep.precomp Fin.val_injective)]
    congr 1; ext i : 1; exact (h_ident i.val).map_eq
  have h_comp := (⟨(Measurable.of_eval fun i : Fin m ↦ hZ (a + i.val)).aemeasurable,
    (Measurable.of_eval fun i : Fin m ↦ hZ i.val).aemeasurable,
    h_map₁.trans h_map₂.symm⟩ : IdentDistrib φ₁ φ₂ P P).comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  change IdentDistrib (fun ω ↦ ∑ i : Fin m, φ₁ ω i) (fun ω ↦ ∑ i : Fin m, φ₂ ω i) P P at h_comp
  rwa [show (fun ω ↦ ∑ i : Fin m, φ₁ ω i) = fun ω ↦ ∑ i ∈ Finset.Ico a (a + m), Z i ω by
      ext ω; rw [Fin.sum_univ_eq_sum_range (fun j ↦ Z (a + j) ω) m,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left],
    show (fun ω ↦ ∑ i : Fin m, φ₂ ω i) = fun ω ↦ ∑ i ∈ Finset.range m, Z i ω by
      ext ω; exact Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω) m] at h_comp

private lemma upper_threshold_step {δ σ n0 n1 : ℝ} (hδ0 : 0 < δ) (hδq : δ ≤ 1 / 4) (hσ : 0 < σ)
    (hn0 : 3 ≤ n0) (hn1 : 3 ≤ n1) (hratio : n1 ≤ (1 + 3 / 2 * δ) * n0)
    (hll : max (4 / δ) (256 / δ ^ 2) ≤ Real.log (Real.log n0)) :
    (1 + δ / 2) * σ * Real.sqrt (2 * n1 * Real.log (Real.log n1)) + σ * Real.sqrt (2 * n1) ≤
      (1 + 2 * δ) * σ * Real.sqrt (2 * n0 * Real.log (Real.log n0)) := by
  set ll0 := Real.log (Real.log n0); set ll1 := Real.log (Real.log n1)
  have hll0_pos : 0 < ll0 := log_log_pos_of_three_le hn0
  have hll1_pos : 0 < ll1 := log_log_pos_of_three_le hn1
  have hn1_le_2 : n1 ≤ 2 * n0 := by nlinarith
  have hll1_le : ll1 ≤ (1 + δ / 4) * ll0 := by
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hlog0 : (1 : ℝ) ≤ Real.log n0 := (one_lt_log_of_three_le hn0).le
    have hlog_le : Real.log n1 ≤ 2 * Real.log n0 := (Real.log_le_log (by linarith) hn1_le_2).trans
      (by rw [Real.log_mul (by norm_num) (by linarith)]; linarith)
    have h_ll_add : ll1 ≤ Real.log 2 + ll0 :=
      (Real.log_le_log (by linarith [one_lt_log_of_three_le hn1]) hlog_le).trans_eq
        (Real.log_mul (by norm_num) (by linarith))
    have := (div_le_iff₀ hδ0).mp ((le_max_left _ _).trans hll); linarith
  have hsq_n : Real.sqrt n1 ≤ (1 + 3 / 4 * δ) * Real.sqrt n0 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + 3 / 4 * δ), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hratio.trans (by nlinarith))
  have hsq_ll : Real.sqrt ll1 ≤ (1 + δ / 4) * Real.sqrt ll0 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + δ / 4), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hll1_le.trans (by nlinarith))
  have h_term1 : (1 + δ / 2) * Real.sqrt (2 * n1 * ll1) ≤
      (1 + 15 / 8 * δ) * Real.sqrt (2 * n0 * ll0) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hprod := mul_le_mul_of_nonneg_left
      (mul_le_mul hsq_n hsq_ll (Real.sqrt_nonneg _) (by positivity))
      (by positivity : 0 ≤ (1 + δ / 2) * Real.sqrt 2)
    have h_end := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg δ] : (1 + δ / 2) * (1 + 3 / 4 * δ) * (1 + δ / 4) ≤ 1 + 15 / 8 * δ)
      (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt n0 * Real.sqrt ll0)
    linarith
  have h_term2 : Real.sqrt (2 * n1) ≤ δ / 8 * Real.sqrt (2 * n0 * ll0) := by
    have := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp ((le_max_right _ _).trans hll)
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ δ / 8), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

/-! ### Upper half of Kolmogorov's law of the iterated logarithm -/

private lemma kolmogorov_lil_upper_fixed_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        Real.sqrt (variance (Z 0) P) + ε := by
  set σ2 := variance (Z 0) P; set σ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h_var_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt h_var_pos.le
  set δ : ℝ := min (1 / 4) (ε / (2 * σ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have h2δσ : 2 * δ * σ ≤ ε := by
    have hδ_le : δ ≤ ε / (2 * σ) := min_le_right (1 / 4) (ε / (2 * σ))
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * σ)).mp hδ_le]
  set r : ℝ := 1 + δ; have hr_gt_one : 1 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt_one
  let nk : ℕ → ℕ := fun k ↦ ⌊r ^ k⌋₊
  let E : ℕ → Set Ω := fun k ↦ {ω | ∃ m ≤ nk (k + 1),
    (1 + 2 * δ) * σ * Real.sqrt (2 * (nk k : ℝ) * Real.log (Real.log (nk k : ℝ))) ≤
      ‖∑ i ∈ Finset.range m, Z i ω‖}
  have h_rk_atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt_one
  have h_nk_atTop : Tendsto (fun k : ℕ ↦ (nk k : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ let ⟨K, hK⟩ := tendsto_atTop_atTop.mp h_rk_atTop (b + 1)
      ⟨K, fun k hk ↦ by linarith [Nat.lt_floor_add_one (r ^ k), hK k hk]⟩
  have h_ll_atTop : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nk k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h_nk_atTop)
  set B_bound := min (σ2 / M) ((2 * σ2 / M) * (1 - 1 / (1 + δ / 2)))
  have hB_pos : 0 < B_bound := lt_min (by positivity)
    (mul_pos (by positivity) (by rw [sub_pos, div_lt_one (by linarith)]; linarith))
  have h_prob_ev : ∀ᶠ k : ℕ in atTop,
      P.real (E k) ≤ 4 * (Real.log r) ^ (-(1 + δ / 2)) * (1 / ((k : ℝ) ^ (1 + δ / 2))) := by
    filter_upwards [h_rk_atTop.eventually_ge_atTop (4 / δ),
      h_ll_atTop.eventually_ge_atTop (max (4 / δ) (256 / δ ^ 2)),
      eventually_mul_sqrt_log_log_div_le (h_nk_atTop.comp (tendsto_add_atTop_nat 1))
        (by positivity : 0 < (1 + δ / 2) * σ) hB_pos, Filter.eventually_ge_atTop 1]
      with k hrk hll huk hk1
    dsimp only [Function.comp_apply] at huk
    have h_drk : 4 ≤ δ * r ^ k := by linarith [(div_le_iff₀ hδ_pos).mp hrk]
    have h_fl0 : r ^ k - 1 < (nk k : ℝ) := by linarith [Nat.lt_floor_add_one (r ^ k)]
    have h_fl1_hi : (nk (k + 1) : ℝ) ≤ r ^ (k + 1) := Nat.floor_le (by positivity)
    have hnk_ge3 : (3 : ℝ) ≤ (nk k : ℝ) := by nlinarith
    have hnk1_ge_rk : r ^ k ≤ (nk (k + 1) : ℝ) := by
      have : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ]; dsimp [r]; ring
      linarith [Nat.lt_floor_add_one (r ^ (k + 1))]
    have hnk1_ge3 : (3 : ℝ) ≤ (nk (k + 1) : ℝ) := by nlinarith
    have hnk1_ratio : (nk (k + 1) : ℝ) ≤ (1 + 3 / 2 * δ) * (nk k : ℝ) := by
      have : (1 - δ / 4) * r ^ k ≤ (nk k : ℝ) := by nlinarith
      have : r ≤ (1 + 3 / 2 * δ) * (1 - δ / 4) := by dsimp [r]; nlinarith
      rw [pow_succ, mul_comm] at h_fl1_hi; nlinarith
    set Tk := (1 + 2 * δ) * σ * Real.sqrt (2 * (nk k : ℝ) * Real.log (Real.log (nk k : ℝ)))
    set yk := Real.sqrt (2 * (nk (k + 1) : ℝ) * σ2)
    set llk1 := Real.log (Real.log (nk (k + 1) : ℝ))
    have hllk1_pos : 0 < llk1 := log_log_pos_of_three_le hnk1_ge3
    set uk := (1 + δ / 2) * σ * Real.sqrt (2 * llk1 / (nk (k + 1) : ℝ))
    have h_ott : P.real (E k) ≤
        2 * P.real {ω | Tk - yk ≤ ‖∑ i ∈ Finset.range (nk (k + 1)), Z i ω‖} := by
      have h1 := measureReal_exists_add_le_norm_sum_range_le_of_tail_le
        (fun i ↦ (hZ_meas i).aemeasurable) h_indep (nk (k + 1)) (α := yk) (β := Tk - yk)
        (c := 1 / 2) fun m _ ↦ chebyshev_block_norm_tail_le_half hZ_meas h_indep h_ident h_bdd
          h_mean h_var_pos (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (nk (k + 1) : ℝ))) m
      rw [add_sub_cancel] at h1; linarith
    have h_uk_le_T : (nk (k + 1) : ℝ) * uk ≤ Tk - yk := by
      rw [mul_sqrt_two_div_eq (by linarith) hllk1_pos.le,
        show yk = σ * Real.sqrt (2 * (nk (k + 1) : ℝ)) by
          dsimp [yk, σ]; rw [Real.sqrt_mul (by positivity), mul_comm]]
      linarith [upper_threshold_step hδ_pos hδ_le_q hσ_pos hnk_ge3 hnk1_ge3 hnk1_ratio hll]
    have h_petrov := petrov_upper_tail_norm_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean
      h_var_pos (nk (k + 1)) (by positivity) (huk.trans (min_le_left _ _))
    have h_exp_le : -((nk (k + 1) : ℝ) * uk ^ 2 / (2 * σ2)) * (1 - M * uk / (2 * σ2)) ≤
        -(1 + δ / 2) * llk1 := by
      have h_quad : (nk (k + 1) : ℝ) * uk ^ 2 / (2 * σ2) = (1 + δ / 2) ^ 2 * llk1 := by
        dsimp [uk]; rw [mul_pow, mul_pow, hσ_sq, Real.sq_sqrt (by positivity)]
        field_simp [h_var_pos.ne', (by linarith : (nk (k + 1) : ℝ) ≠ 0)]
      have h1 := mul_le_mul_of_nonneg_left (huk.trans (min_le_right _ _)) hM.le
      rw [show M * (2 * σ2 / M * (1 - 1 / (1 + δ / 2))) =
        2 * σ2 * (1 - 1 / (1 + δ / 2)) by field_simp [hM.ne']] at h1
      have h_fac : 1 / (1 + δ / 2) ≤ 1 - M * uk / (2 * σ2) := by
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * σ2)).mpr (by linarith :
          M * uk ≤ (1 - 1 / (1 + δ / 2)) * (2 * σ2))]
      rw [h_quad]
      have : (1 + δ / 2) ^ 2 * llk1 * (1 / (1 + δ / 2)) = (1 + δ / 2) * llk1 := by
        field_simp [(by linarith : (1 + δ / 2 : ℝ) ≠ 0)]
      linarith [mul_le_mul_of_nonneg_left h_fac (by positivity : 0 ≤ (1 + δ / 2) ^ 2 * llk1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_log_ge : (k : ℝ) * Real.log r ≤ Real.log (nk (k + 1) : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hnk1_ge_rk
    have h_exp_rpow : Real.exp (-(1 + δ / 2) * llk1) ≤
        (Real.log r) ^ (-(1 + δ / 2)) * (1 / (k : ℝ) ^ (1 + δ / 2)) := by
      rw [show -(1 + δ / 2) * llk1 = Real.log (Real.log (nk (k + 1) : ℝ)) * (-(1 + δ / 2)) by ring,
        ← Real.rpow_def_of_pos (lt_of_lt_of_le (mul_pos hk_pos hlogr_pos) h_log_ge)]
      exact (Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlogr_pos) h_log_ge (by linarith)).trans_eq
        (by rw [Real.mul_rpow hk_pos.le hlogr_pos.le, mul_comm, Real.rpow_neg hk_pos.le, one_div])
    have h_step : P.real {ω | Tk - yk ≤ ‖∑ i ∈ Finset.range (nk (k + 1)), Z i ω‖} ≤
        2 * Real.exp (-(1 + δ / 2) * llk1) :=
      (measureReal_mono fun _ hω ↦ h_uk_le_T.trans hω).trans
        (h_petrov.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) (by norm_num)))
    linarith [h_ott, h_step, mul_le_mul_of_nonneg_left h_exp_rpow (by norm_num : (0 : ℝ) ≤ 4)]
  have h_summable : Summable (fun k : ℕ ↦ P.real (E k)) := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h_prob_ev
    exact (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hK (k + K) (by omega)) ((summable_nat_add_iff K).mpr
        ((Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _)))
  have h_ae_not_E : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ E k := by
    rw [ae_iff]; convert measure_limsup_eq_zero_of_summable_measureReal h_summable using 2
    ext ω; simp [Filter.limsup_eq_iInf_iSup_of_nat]
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (h_nk_atTop.eventually_ge_atTop 3)
  filter_upwards [h_ae_not_E] with ω hω
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp hω
  refine Filter.eventually_atTop.mpr ⟨nk (max K0 K1), fun n hn ↦ ?_⟩
  have h_ex : ∃ j, n < nk j := let ⟨j, hj⟩ := (tendsto_atTop_atTop.mp h_nk_atTop) ((n : ℝ) + 1)
    ⟨j, by exact_mod_cast (by linarith [hj j le_rfl] : (n : ℝ) < (nk j : ℝ))⟩
  let j₀ := Nat.find h_ex; have hj₀ : n < nk j₀ := Nat.find_spec h_ex
  have hK_lt_j₀ : max K0 K1 < j₀ := by
    by_contra hle; push Not at hle
    have : nk j₀ ≤ nk (max K0 K1) := Nat.floor_mono (pow_le_pow_right₀ hr_gt_one.le hle); omega
  let k := j₀ - 1; have hk_ge_K : max K0 K1 ≤ k := by omega
  have hnk_le_n : nk k ≤ n := by have := Nat.find_min h_ex (by omega : k < j₀); omega
  have hSn_lt : ∑ i ∈ Finset.range n, Z i ω <
      (1 + 2 * δ) * σ * Real.sqrt (2 * (nk k : ℝ) * Real.log (Real.log (nk k : ℝ))) := by
    by_contra hge; push Not at hge
    refine hK1 k ((le_max_right K0 K1).trans hk_ge_K)
      ⟨n, by rw [show k + 1 = j₀ by omega]; omega, ?_⟩
    exact (Real.norm_eq_abs _).symm ▸ hge.trans (le_abs_self _)
  have hnk_ge3 : (3 : ℝ) ≤ (nk k : ℝ) := hK0 k ((le_max_left K0 K1).trans hk_ge_K)
  have hn_ge_nk : (nk k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk_le_n
  have hll_mono := log_log_mono_of_three_le hnk_ge3 hn_ge_nk
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos (by linarith)
    (log_log_pos_of_three_le (hnk_ge3.trans hn_ge_nk))))]
  exact hSn_lt.le.trans (mul_le_mul (by linarith [h2δσ])
    (Real.sqrt_le_sqrt (by have := log_log_pos_of_three_le hnk_ge3; gcongr))
    (Real.sqrt_nonneg _) (by positivity))

/-- **Upper half of Kolmogorov's law of the iterated logarithm** for centered, bounded, independent
identically distributed real random variables. -/
public theorem kolmogorov_lil_upper_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        Real.sqrt (variance (Z 0) P) + ε := by
  filter_upwards [ae_all_iff.mpr fun j : ℕ ↦ kolmogorov_lil_upper_fixed_eps hZ_meas h_indep h_ident
    hM h_bdd h_mean h_var_pos (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))] with ω hω ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j] with n hn; linarith

/-! ### Lower half of Kolmogorov's law of the iterated logarithm -/

private lemma kolmogorov_lil_lower_fixed_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (variance (Z 0) P) - ε ≤
        (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  set σ2 := variance (Z 0) P; set σ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h_var_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt h_var_pos.le
  set δ : ℝ := min (1 / 4) (ε / (3 * σ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h1mδ : 0 < 1 - δ := by linarith [min_le_left (1 / 4) (ε / (3 * σ))]
  have hδσ : δ * σ ≤ ε / 3 := by
    have hδ_le : δ ≤ ε / (3 * σ) := min_le_right (1 / 4) (ε / (3 * σ))
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 3 * σ)).mp hδ_le]
  let R : ℕ := max 4 (max (⌈(6 * σ / ε) ^ 2⌉₊ + 1) (⌈3 * σ / ε⌉₊ + 1))
  have hR_ge4 : 4 ≤ R := le_max_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have h_R1_pos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - 1)
  have h_logR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt1
  have h_comb_coeff : σ - ε ≤
      (1 - δ) * Real.sqrt (1 - 1 / (R : ℝ)) * σ - 2 * σ / Real.sqrt (R : ℝ) := by
    have h_two : 2 * σ / Real.sqrt (R : ℝ) ≤ ε / 3 := by
      have h1 : (6 * σ / ε) ^ 2 ≤ (R : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      have h2 : 6 * σ / ε ≤ Real.sqrt (R : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hR_pos)]; linarith [(div_le_iff₀ hε).mp h2]
    have h_divR : σ / (R : ℝ) ≤ ε / 3 := by
      have h1 : 3 * σ / ε ≤ (R : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      rw [div_le_iff₀ hR_pos]; linarith [(div_le_iff₀ hε).mp h1]
    have h0 : 0 ≤ 1 - 1 / (R : ℝ) := by rw [sub_nonneg, div_le_one hR_pos]; linarith
    have h_sub_ge : 1 - 1 / (R : ℝ) ≤ Real.sqrt (1 - 1 / (R : ℝ)) := by
      rw [Real.le_sqrt h0 h0]; nlinarith [div_pos one_pos hR_pos]
    have h1 := mul_le_mul_of_nonneg_left h_sub_ge h1mδ.le
    have h2 : 1 - δ - 1 / (R : ℝ) ≤ (1 - δ) * (1 - 1 / (R : ℝ)) := by
      nlinarith [div_pos one_pos hR_pos]
    have : (1 - δ - 1 / (R : ℝ)) * σ = σ - δ * σ - σ / (R : ℝ) := by ring
    nlinarith
  let m : ℕ → ℕ := fun k ↦ (R - 1) * R ^ k
  let B : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Ico (R ^ k) (R ^ (k + 1)), Z i ω
  let E : ℕ → Set Ω := fun k ↦
    {ω | (1 - δ) * σ * Real.sqrt (2 * (m k : ℝ) * Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) ≤
      B k ω}
  have hm_add (k : ℕ) : R ^ k + m k = R ^ (k + 1) := by
    dsimp [m]; rw [show R ^ k + (R - 1) * R ^ k = (1 + (R - 1)) * R ^ k by ring,
      Nat.add_sub_of_le (by omega), pow_succ, mul_comm]
  have h_mk_bk (k : ℕ) : (m k : ℝ) = ((R - 1 : ℕ) : ℝ) / (R : ℝ) * ((R ^ (k + 1) : ℕ) : ℝ) := by
    have : (m k : ℝ) * (R : ℝ) = ((R - 1 : ℕ) : ℝ) * ((R ^ (k + 1) : ℕ) : ℝ) := by
      dsimp [m]; exact_mod_cast (show (R - 1) * R ^ k * R = (R - 1) * R ^ (k + 1) by
        rw [pow_succ]; ring)
    rw [div_mul_eq_mul_div, eq_div_iff hR_pos.ne']; linarith
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hZ_meas i)
  have hE_indep : Pairwise (fun j k ↦ IndepSet (E j) (E k) P) := fun j k hjk ↦ by
    dsimp only
    have hdisj : Disjoint (Finset.Ico (R ^ j) (R ^ (j + 1)))
        (Finset.Ico (R ^ k) (R ^ (k + 1))) := Finset.disjoint_left.mpr fun i hi hj ↦ by
      simp only [Finset.mem_Ico] at hi hj
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : R ^ (j + 1) ≤ R ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ R) hlt; omega
      · have : R ^ (k + 1) ≤ R ^ j := Nat.pow_le_pow_right (by omega : 1 ≤ R) hgt; omega
    let S_set (n : ℕ) : Set (Finset.Ico (R ^ n) (R ^ (n + 1)) → ℝ) :=
      {v | (1 - δ) * σ * Real.sqrt (2 * (m n : ℝ) * Real.log (Real.log ((R ^ (n + 1) : ℕ) : ℝ))) ≤
        ∑ i : Finset.Ico (R ^ n) (R ^ (n + 1)), v i}
    have hpre (n : ℕ) :
        E n = (fun ω (i : Finset.Ico (R ^ n) (R ^ (n + 1))) ↦ Z i ω) ⁻¹' S_set n := by
      ext ω; simp only [E, B, S_set, mem_preimage, Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort (Finset.Ico (R ^ n) (R ^ (n + 1))) (fun i ↦ Z i ω)]
    rw [indepSet_iff_measure_inter_eq_mul (hE_meas j) (hE_meas k) P, hpre j, hpre k]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp
      (h_indep.indepFun_finset _ _ hdisj hZ_meas) _ _
      (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
      (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  obtain ⟨r₀, hr₀, C₀, _, h_unif⟩ := petrov_lower_tail_bounded_iid_uniform hM h_var_pos hδ_pos
  have h_bk_atTop : Tendsto (fun k : ℕ ↦ ((R ^ (k + 1) : ℕ) : ℝ)) atTop atTop := by
    convert (tendsto_pow_atTop_atTop_of_one_lt hR_gt1).comp (tendsto_add_atTop_nat 1) using 1
    ext k; push_cast; rfl
  have h_ll_atTop : Tendsto (fun k : ℕ ↦ Real.log (Real.log ((R ^ (k + 1) : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h_bk_atTop)
  have h_prob_lower : ∀ᶠ k : ℕ in atTop,
      1 / (((k + 1 : ℕ) : ℝ) * Real.log (R : ℝ)) ≤ P.real (E k) := by
    filter_upwards [h_ll_atTop.eventually_ge_atTop (C₀ / (2 * (1 - δ) ^ 2 * σ2)),
      eventually_mul_sqrt_log_log_div_le h_bk_atTop
        (by positivity : 0 < (1 - δ) * σ * Real.sqrt ((R : ℝ) / ((R - 1 : ℕ) : ℝ))) hr₀]
      with k hkC hxk_ev
    set bk : ℝ := ((R ^ (k + 1) : ℕ) : ℝ); set llk : ℝ := Real.log (Real.log bk)
    have hbk_ge4 : (4 : ℝ) ≤ bk := by
      dsimp [bk]; exact_mod_cast hR_ge4.trans (Nat.le_self_pow (Nat.succ_ne_zero k) R)
    have hllk_pos : 0 < llk := log_log_pos_of_three_le (by linarith)
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < R - 1) (Nat.pow_pos (by omega : 0 < R))
    set xk : ℝ := (1 - δ) * σ * Real.sqrt (2 * llk / (m k : ℝ))
    have hxk_le_r0 : xk ≤ r₀ := by
      have h_eq : 2 * llk / (m k : ℝ) = ((R : ℝ) / ((R - 1 : ℕ) : ℝ)) * (2 * llk / bk) := by
        rw [h_mk_bk k]; field_simp [hR_pos.ne', h_R1_pos.ne', (by linarith : bk ≠ 0)]; rfl
      exact (show xk = (1 - δ) * σ * Real.sqrt ((R : ℝ) / ((R - 1 : ℕ) : ℝ)) *
        Real.sqrt (2 * llk / bk) by dsimp [xk]; rw [h_eq, Real.sqrt_mul (by positivity)]; ring) ▸
        hxk_ev
    have h_mx2 : (m k : ℝ) * xk ^ 2 = 2 * (1 - δ) ^ 2 * σ2 * llk := by
      dsimp [xk]; rw [mul_pow, mul_pow, hσ_sq, Real.sq_sqrt (by positivity)]
      field_simp [hmk_pos.ne']
    have h_low := h_unif hZ_meas h_indep h_ident h_bdd h_mean le_rfl (by positivity) hxk_le_r0
      (by rw [h_mx2]; linarith [(div_le_iff₀ (by positivity :
        (0 : ℝ) < 2 * (1 - δ) ^ 2 * σ2)).mp hkC])
    have h_id_k : IdentDistrib (B k) (fun ω ↦ ∑ i ∈ Finset.range (m k), Z i ω) P P := by
      have h1 := identDistrib_sum_Ico_range hZ_meas h_indep h_ident (R ^ k) (m k)
      rwa [hm_add k] at h1
    rw [show P.real (E k) = P.real {ω | (m k : ℝ) * xk ≤ ∑ i ∈ Finset.range (m k), Z i ω} by
      rw [show E k = (B k) ⁻¹' Set.Ici ((m k : ℝ) * xk) by
            ext ω; simp only [E, mem_preimage, mem_Ici, Set.mem_ofPred_eq]
            rw [mul_sqrt_two_div_eq hmk_pos hllk_pos.le],
        show {ω | (m k : ℝ) * xk ≤ ∑ i ∈ Finset.range (m k), Z i ω} =
          (fun ω ↦ ∑ i ∈ Finset.range (m k), Z i ω) ⁻¹' Set.Ici ((m k : ℝ) * xk) from rfl,
        measureReal_def, measureReal_def, h_id_k.measure_mem_eq measurableSet_Ici]]
    refine le_trans ?_ h_low
    have h_coeff : (1 - δ) ^ 2 * (1 + δ) ≤ 1 := by
      have : 1 - (1 - δ) ^ 2 * (1 + δ) = δ + δ ^ 2 * (1 - δ) := by ring
      nlinarith only [this, hδ_pos, h1mδ, sq_nonneg δ]
    have h_exp : -llk ≤ -((m k : ℝ) * xk ^ 2 / (2 * σ2)) * (1 + δ) := by
      rw [h_mx2, show 2 * (1 - δ) ^ 2 * σ2 * llk / (2 * σ2) = (1 - δ) ^ 2 * llk by
        field_simp [h_var_pos.ne']]; nlinarith only [h_coeff, hllk_pos]
    exact (show 1 / (((k + 1 : ℕ) : ℝ) * Real.log (R : ℝ)) = Real.exp (-llk) by
      rw [Real.exp_neg, Real.exp_log (by linarith [one_lt_log_of_three_le (by linarith : 3 ≤ bk)]),
        one_div]; congr 1; dsimp [bk]; push_cast; rw [Real.log_pow]; push_cast; ring).trans_le
      (Real.exp_le_exp.mpr h_exp)
  have h_not_summable : ¬ Summable (fun k : ℕ ↦ P.real (E k)) := fun hsum ↦ by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h_prob_lower
    have h_cmp := Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hK (k + K) (by omega))
      ((summable_nat_add_iff K).mpr hsum)
    have h_mul : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ)) := by
      convert h_cmp.mul_right (Real.log (R : ℝ)) using 1
      ext k; field_simp [h_logR_pos.ne']; push_cast; ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (K + 1)).mp h_mul)
  have h_ae_freq_E : ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ E k := by
    have h_lim : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ hE_meas _
    have h_mem : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := by
      rw [ae_iff, show {a | a ∉ limsup E atTop} = (limsup E atTop)ᶜ from rfl,
        prob_compl_eq_one_sub h_lim,
        measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep h_not_summable,
        tsub_self]
    filter_upwards [h_mem] with ω hω
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, Filter.frequently_atTop] using hω
  have h_neg_upper : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      (∑ i ∈ Finset.range n, (-Z i ω)) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        2 * σ := by
    have h_nv : variance (-Z 0) P = σ2 := variance_neg
    have h_up := kolmogorov_lil_upper_bounded_iid (Z := fun i ↦ -Z i) (fun i ↦ (hZ_meas i).neg)
      (h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (fun i ↦ (h_ident i).comp measurable_neg) hM
      (h_bdd.mono fun _ hω ↦ by simpa [Pi.neg_apply] using hω)
      (by simp only [Pi.neg_apply, integral_neg, h_mean, neg_zero]) (h_nv.symm ▸ h_var_pos)
    filter_upwards [h_up] with ω hω; filter_upwards [hω σ hσ_pos] with n hn
    rw [h_nv] at hn; simp only [Pi.neg_apply] at hn; linarith
  filter_upwards [h_ae_freq_E, h_neg_upper] with ω hω_E hω_neg
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hω_neg
  rw [Filter.frequently_atTop] at hω_E ⊢; intro N
  obtain ⟨k, hk_ge, hEk⟩ := hω_E (max (max N N₀) 1)
  have hk_N : N ≤ k := (le_max_left N N₀).trans ((le_max_left _ 1).trans hk_ge)
  have hk_N0 : N₀ ≤ k := (le_max_right N N₀).trans ((le_max_left _ 1).trans hk_ge)
  have hk1 : 1 ≤ k := (le_max_right _ 1).trans hk_ge
  have hRk_ge_k : k ≤ R ^ k := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < R))
  have hRk_ge3 : (3 : ℝ) ≤ ((R ^ k : ℕ) : ℝ) := by
    have := hR_ge4.trans (Nat.le_self_pow (by omega : k ≠ 0) R)
    exact_mod_cast (by omega : 3 ≤ R ^ k)
  refine ⟨R ^ (k + 1), hk_N.trans (hRk_ge_k.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_succ k))), ?_⟩
  set ak : ℝ := ((R ^ k : ℕ) : ℝ); set bk : ℝ := ((R ^ (k + 1) : ℕ) : ℝ)
  have hbk_eq : bk = (R : ℝ) * ak := by dsimp [ak, bk]; push_cast; rw [pow_succ, mul_comm]
  have hlla_pos : 0 < Real.log (Real.log ak) := log_log_pos_of_three_le hRk_ge3
  have h_ll_le : Real.log (Real.log ak) ≤ Real.log (Real.log bk) :=
    log_log_mono_of_three_le hRk_ge3 (by nlinarith [hbk_eq])
  have h_db_pos : 0 < Real.sqrt (2 * bk * Real.log (Real.log bk)) :=
    Real.sqrt_pos.mpr (mul_pos (by nlinarith [hbk_eq]) (hlla_pos.trans_le h_ll_le))
  have h_neg_bound : -(∑ i ∈ Finset.range (R ^ k), Z i ω) ≤
      (2 * σ / Real.sqrt (R : ℝ)) * Real.sqrt (2 * bk * Real.log (Real.log bk)) := by
    have h1 := hN₀ (R ^ k) (hk_N0.trans hRk_ge_k)
    rw [Finset.sum_neg_distrib, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at h1
    have h2 : Real.sqrt (2 * ak * Real.log (Real.log ak)) ≤
        Real.sqrt (2 * bk * Real.log (Real.log bk)) / Real.sqrt (R : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hR_pos), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [show 2 * ak * Real.log (Real.log ak) * (R : ℝ) =
        2 * ((R : ℝ) * ak) * Real.log (Real.log ak) by ring, ← hbk_eq]; gcongr
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * σ)).trans_eq
      (by ring))
  have h_B_bound : (1 - δ) * Real.sqrt (1 - 1 / (R : ℝ)) * σ *
      Real.sqrt (2 * bk * Real.log (Real.log bk)) ≤ B k ω := by
    have h_mk1 : (m k : ℝ) = (1 - 1 / (R : ℝ)) * bk := by
      rw [h_mk_bk k, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]; field_simp [hR_pos.ne']; rfl
    have h_sq : Real.sqrt (2 * (m k : ℝ) * Real.log (Real.log bk)) =
        Real.sqrt (1 - 1 / (R : ℝ)) * Real.sqrt (2 * bk * Real.log (Real.log bk)) := by
      rw [← Real.sqrt_mul (by rw [sub_nonneg, div_le_one hR_pos]; linarith), h_mk1]; congr 1; ring
    have hEk' : (1 - δ) * σ * Real.sqrt (2 * (m k : ℝ) * Real.log (Real.log bk)) ≤ B k ω := hEk
    rw [h_sq] at hEk'; linarith
  rw [le_div_iff₀ h_db_pos, (Finset.sum_range_add_sum_Ico (fun i ↦ Z i ω)
    (Nat.pow_le_pow_right (by omega : 1 ≤ R) (Nat.le_succ k))).symm]
  exact (mul_le_mul_of_nonneg_right h_comb_coeff h_db_pos.le).trans (by linarith)

/-- **Lower half of Kolmogorov's law of the iterated logarithm** for centered, bounded, independent
identically distributed real random variables. -/
public theorem kolmogorov_lil_lower_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (variance (Z 0) P) - ε ≤
        (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  filter_upwards [ae_all_iff.mpr fun j : ℕ ↦ kolmogorov_lil_lower_fixed_eps hZ_meas h_indep h_ident
    hM h_bdd h_mean h_var_pos (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))] with ω hω ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact (hω j).mono fun n hn ↦ by linarith

/-! ### Main theorem: Kolmogorov's law of the iterated logarithm -/

/-- Almost-sure upper boundedness and coboundedness of the LIL-normalized partial-sum sequence
for centered, bounded i.i.d. random variables. -/
public theorem kolmogorov_lil_isBoundedUnder_bounded_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, Z i ω) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, Z i ω) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  filter_upwards [kolmogorov_lil_upper_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean
    h_var_pos, kolmogorov_lil_lower_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos]
    with ω hω_up hω_lo
  refine ⟨⟨Real.sqrt (variance (Z 0) P) + 1, by simpa using hω_up 1 one_pos⟩,
    ⟨Real.sqrt (variance (Z 0) P) - 1, fun a ha ↦ ?_⟩⟩
  obtain ⟨n, hlo_n, hhi_n⟩ := ((hω_lo 1 one_pos).and_eventually ha).exists
  exact hlo_n.trans hhi_n

/-- **Kolmogorov's Law of the Iterated Logarithm** for centered, bounded, independent identically
distributed real random variables: almost surely,
$$\limsup_{n \to \infty} \frac{\sum_{i=0}^{n-1} Z_i}{\sqrt{2 n \log \log n}}
  = \sqrt{\mathrm{Var}(Z_0)}.$$ -/
public theorem kolmogorov_lil_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, Z i ω) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) Filter.atTop =
      Real.sqrt (variance (Z 0) P) := by
  filter_upwards [kolmogorov_lil_upper_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean
    h_var_pos, kolmogorov_lil_lower_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos,
    kolmogorov_lil_isBoundedUnder_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos]
    with ω hω_up hω_lo ⟨h_bdd_le, h_cobdd_le⟩
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le h_cobdd_le (hω_up ε hε))
    (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [Filter.le_limsup_of_frequently_le (hω_lo ε hε) h_bdd_le])

end ProbabilityTheory
