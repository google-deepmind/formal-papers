module

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.MeanInequalities

/-!
# Binary Kullback–Leibler Chernoff–Hoeffding Inequalities

This module establishes the sharp binary Kullback–Leibler (Chernoff–Hoeffding) tail inequalities
for finite sums of mutually independent `[0, 1]`-valued random variables under standard Lean
axioms, reusing `InformationTheory.binaryKLDiv` from
`PaperLib.Statistics.Sequential.InformationBound` and the single-variable chord-convexity MGF
bound `ProbabilityTheory.mgf_le_one_add_integral_mul_exp_sub_one` from
`PaperLib.Probability.Concentration.MultiplicativeChernoff`:

- **Analytic lower bound for `InformationTheory.binaryKLDiv`**:
  - `p * log (p / q) + (q - p) ≤ binaryKLDiv p q` on `p ∈ [0, 1]`, `q ∈ (0, 1)`, handling the
    boundary points `p = 0`, `p = 1` and interior `0 < p < 1` cleanly.
- **AM-GM MGF bound and optimal binary-KL Chernoff–Hoeffding tail bounds**:
  - `mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ (1 + p * (exp t - 1)) ^ s.card` for `t ≥ 0` whenever
    `∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p`.
  - Upper tail: `μ.real {ω | q * s.card ≤ ∑ i ∈ s, X i ω} ≤ exp (-s.card * binaryKLDiv q p)` for
    `0 < p < 1`, `p ≤ q ≤ 1`, and `∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p`, covering `s = ∅`, `q = p`,
    `p < q < 1`, and `q = 1` (via the `t → +∞` limit).
  - Lower tail: `μ.real {ω | ∑ i ∈ s, X i ω ≤ q * s.card} ≤ exp (-s.card * binaryKLDiv q p)` for
    `0 < p < 1`, `0 ≤ q ≤ p`, and `s.card * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ`, obtained by applying the
    upper tail to `1 - X i` and invoking `InformationTheory.binaryKLDiv_one_sub`.
  - Support-boundary vanishing: `μ {ω | q * s.card ≤ ∑ i ∈ s, X i ω} = 0` for `s.Nonempty`,
    `1 < q`, and `X i ≤ 1` a.e. on an arbitrary measure space (and hence
    `μ.real {ω | q * s.card ≤ ∑ i ∈ s, X i ω} = 0` whenever `[IsFiniteMeasure μ]`).

## Main declarations

- `PaperLib.InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub`:
  Poissonian lower bound `p * log (p / q) + (q - p) ≤ binaryKLDiv p q` for `p ∈ [0, 1]`,
  `q ∈ (0, 1)`.
- `PaperLib.ProbabilityTheory.iIndepFun.mgf_sum_le_pow_one_add_mul_exp_sub_one`:
  AM-GM binomial MGF majorant for mutually independent `[0, 1]` sums under nonnegative tilts.
- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv`:
  optimal upper-tail binary-KL Chernoff–Hoeffding inequality.
- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv`:
  optimal lower-tail binary-KL Chernoff–Hoeffding inequality.
- `PaperLib.ProbabilityTheory.measure_sum_ge_eq_zero_of_one_lt`:
  vanishing upper-tail measure above `s.card` on an arbitrary measure space.
- `PaperLib.ProbabilityTheory.measureReal_sum_ge_eq_zero_of_one_lt`:
  vanishing upper-tail real measure above `s.card` on a finite measure space
  (`[IsFiniteMeasure μ]`).

## References

* Herman Chernoff, "A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the sum
  of Observations", *The Annals of Mathematical Statistics* 23(4) (1952), 493–507.
  DOI: `10.1214/aoms/1177729330`.
* Wassily Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", *Journal of
  the American Statistical Association* 58(301) (1963), 13–30.
  DOI: `10.1080/01621459.1963.10500830`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities*, Oxford
  University Press, 2013. DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*, Springer, 1998.
  DOI: `10.1007/978-1-4612-5320-4`.
* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ProbabilityTheory

namespace PaperLib

/-! ### Analytic lower bound for `InformationTheory.binaryKLDiv` -/

namespace InformationTheory

open _root_.InformationTheory

/-- **Poissonian lower bound on `binaryKLDiv`**: for all `p ∈ [0, 1]` and `q ∈ (0, 1)`,
`p * log (p / q) + (q - p) ≤ binaryKLDiv p q`. Boundary cases `p = 0` and `p = 1` agree with the
interior `0 < p < 1` via `0 * log 0 = 0`. -/
theorem binaryKLDiv_ge_mul_log_div_add_sub {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (p / q) + (q - p) ≤ binaryKLDiv p q := by
  rcases hp0.eq_or_lt with rfl | _
  · rw [binaryKLDiv_zero_left]
    have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hq1)
    simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero]
    linarith
  · rcases hp1.eq_or_lt with rfl | hp_lt1
    · rw [binaryKLDiv_one_left, one_mul, one_div, Real.log_inv]
      linarith
    · rw [binaryKLDiv_eq_add_mul_klFun p ⟨hq0, hq1⟩]
      have hq_kl : q * klFun (p / q) = p * Real.log (p / q) + (q - p) := by
        rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ p hq0.ne']
        ring
      have hrem : 0 ≤ (1 - q) * klFun ((1 - p) / (1 - q)) :=
        mul_nonneg (sub_pos.mpr hq1).le
          (klFun_nonneg (div_nonneg (sub_nonneg.mpr hp_lt1.le) (sub_pos.mpr hq1).le))
      linarith

end InformationTheory

/-! ### Optimal binary-KL Chernoff–Hoeffding inequalities -/

namespace ProbabilityTheory

open _root_.ProbabilityTheory

private lemma mgf_sum_of_aemeasurable_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ) {s : Finset ι}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
  let Y : s → Ω → ℝ := fun i ↦ (hMeas i.val i.property).mk (X i.val)
  have hY_meas : ∀ i : s, Measurable (Y i) := fun i ↦ (hMeas i.val i.property).measurable_mk
  have hXY : ∀ i : s, X i.val =ᵐ[μ] Y i := fun i ↦ (hMeas i.val i.property).ae_eq_mk
  have hY_indep : iIndepFun Y μ := (hIndep.precomp Subtype.val_injective).congr hXY
  have hsum_ae : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[μ] ∑ i ∈ (Finset.univ : Finset s), Y i := by
    have hae : ∀ᵐ ω ∂μ, ∀ i : s, X i.val ω = Y i ω := ae_all_iff.mpr hXY
    filter_upwards [hae] with ω hω
    rw [Finset.sum_apply, ← Finset.sum_attach (s := s) (f := fun i ↦ X i ω)]
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  rw [mgf_congr hsum_ae, hY_indep.mgf_sum hY_meas Finset.univ,
    ← Finset.prod_attach (s := s) (f := fun i ↦ mgf (X i) μ t)]
  exact Finset.prod_congr rfl fun i _ ↦ mgf_congr (hXY i).symm

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **AM-GM binomial MGF bound for independent `[0, 1]` sums**: if `(X i)` is mutually independent
on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]` a.e., and
`∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p`, then for every nonnegative tilt `t ≥ 0`,
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ (1 + p * (exp t - 1)) ^ s.card`.

Note that `IsProbabilityMeasure μ` is already implied by `hIndep`, and `0 ≤ p` follows
automatically from `hBdd` and `hmean` whenever `s.Nonempty` (while for `s = ∅` both sides equal
`1`). -/
theorem mgf_sum_le_pow_one_add_mul_exp_sub_one (hIndep : iIndepFun X μ) {s : Finset ι} {p t : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * p) (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ (1 + p * (Real.exp t - 1)) ^ s.card := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mgf]
  · have hexp_nn : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    let z : ι → ℝ := fun i ↦ 1 + (∫ ω, X i ω ∂μ) * (Real.exp t - 1)
    have hz_nn : ∀ i ∈ s, 0 ≤ z i := fun i hi ↦ by
      have hmi : 0 ≤ ∫ ω, X i ω ∂μ := integral_nonneg_of_ae ((hBdd i hi).mono fun _ hω ↦ hω.1)
      dsimp only [z]
      positivity
    have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
    have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (s.card : ℝ)⁻¹) z
      hw_nn hw_sum hz_nn
    have hgm_nn : 0 ≤ ∏ i ∈ s, z i ^ (s.card : ℝ)⁻¹ :=
      Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hz_nn i hi) _
    have hpow_lhs : (∏ i ∈ s, z i ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, z i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nn i hi),
        inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
    have ham_le : ∑ i ∈ s, (s.card : ℝ)⁻¹ * z i ≤ 1 + p * (Real.exp t - 1) := by
      have hsum_z : ∑ i ∈ s, z i =
          (s.card : ℝ) + (∑ i ∈ s, ∫ ω, X i ω ∂μ) * (Real.exp t - 1) := by
        simp only [z, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_mul]
      calc
        ∑ i ∈ s, (s.card : ℝ)⁻¹ * z i = (s.card : ℝ)⁻¹ * ∑ i ∈ s, z i := (Finset.mul_sum ..).symm
        _ = (s.card : ℝ)⁻¹ * ((s.card : ℝ) + (∑ i ∈ s, ∫ ω, X i ω ∂μ) * (Real.exp t - 1)) := by
            rw [hsum_z]
        _ ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) + ((s.card : ℝ) * p) * (Real.exp t - 1)) := by
            gcongr
        _ = 1 + p * (Real.exp t - 1) := by
            field_simp [hcard_pos.ne']
    calc
      mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t :=
        mgf_sum_of_aemeasurable_aux hIndep hMeas t
      _ ≤ ∏ i ∈ s, z i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
          mgf_le_one_add_integral_mul_exp_sub_one (hMeas i hi) (hBdd i hi) t
      _ = (∏ i ∈ s, z i ^ (s.card : ℝ)⁻¹) ^ s.card := hpow_lhs.symm
      _ ≤ (1 + p * (Real.exp t - 1)) ^ s.card :=
        pow_le_pow_left₀ hgm_nn (hamgm.trans ham_le) s.card

/-- **Optimal upper-tail binary-KL Chernoff–Hoeffding inequality**: if `(X i)` is mutually
independent on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]` a.e.,
`0 < p < 1`, `∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p`, and `p ≤ q ≤ 1`, then
`μ.real {ω | q * s.card ≤ ∑ i ∈ s, X i ω} ≤ exp (-s.card * InformationTheory.binaryKLDiv q p)`.

Covers `s = ∅`, `q = p`, interior `p < q < 1`, and the endpoint `q = 1` (via `t → +∞`). -/
theorem measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv (hIndep : iIndepFun X μ)
    {s : Finset ι} {p q : ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * p)
    (hpq : p ≤ q) (hq1 : q ≤ 1) :
    μ.real {ω | q * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(s.card : ℝ) * _root_.InformationTheory.binaryKLDiv q p) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · rw [_root_.InformationTheory.binaryKLDiv_self, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · rcases hq1.eq_or_lt with rfl | hq_lt1
    · have hstep : ∀ k : ℕ,
          μ.real {ω | 1 * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤
            ((1 - p) * Real.exp (-(k : ℝ)) + p) ^ s.card := fun k ↦ by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        calc
          μ.real {ω | 1 * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω}
            ≤ Real.exp (-(k : ℝ) * (1 * (s.card : ℝ))) *
                mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (k : ℝ) :=
              measure_ge_le_exp_mul_mgf (1 * (s.card : ℝ)) hk
                (hIndep.integrable_exp_mul_sum_of_ae_mem_Icc hMeas hBdd (k : ℝ))
          _ ≤ Real.exp (-(k : ℝ) * (1 * (s.card : ℝ))) *
                (1 + p * (Real.exp (k : ℝ) - 1)) ^ s.card := by
              gcongr
              exact mgf_sum_le_pow_one_add_mul_exp_sub_one hIndep hMeas hBdd hmean hk
          _ = (Real.exp (-(k : ℝ)) * (1 + p * (Real.exp (k : ℝ) - 1))) ^ s.card := by
              rw [mul_pow, ← exp_natCast_mul]
              congr 2; ring
          _ = ((1 - p) * Real.exp (-(k : ℝ)) + p) ^ s.card := by
              congr 1
              have hexp_cancel : Real.exp (-(k : ℝ)) * Real.exp (k : ℝ) = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc
                Real.exp (-(k : ℝ)) * (1 + p * (Real.exp (k : ℝ) - 1))
                  = Real.exp (-(k : ℝ)) + p * (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) -
                      p * Real.exp (-(k : ℝ)) := by ring
                _ = (1 - p) * Real.exp (-(k : ℝ)) + p := by rw [hexp_cancel]; ring
      have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hbase : Tendsto (fun k : ℕ ↦ (1 - p) * Real.exp (-(k : ℝ)) + p) atTop (nhds p) := by
        simpa using (hexp0.const_mul (1 - p)).add (tendsto_const_nhds (x := p))
      have hle_pow : μ.real {ω | 1 * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ p ^ s.card :=
        ge_of_tendsto (hbase.pow s.card) (Eventually.of_forall hstep)
      have hpow_eq : p ^ s.card =
          Real.exp (-(s.card : ℝ) * _root_.InformationTheory.binaryKLDiv 1 p) := by
        rw [_root_.InformationTheory.binaryKLDiv_one_left]
        conv_lhs => rw [← Real.exp_log hp0]
        rw [← exp_natCast_mul]
        congr 1; ring
      rwa [hpow_eq] at hle_pow
    · have hq_pos : 0 < q := hp0.trans hpq_lt
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hratio_gt1 : 1 < (q * (1 - p)) / (p * (1 - q)) := by
        rw [one_lt_div (mul_pos hp0 h1q_pos)]
        nlinarith
      set t : ℝ := Real.log ((q * (1 - p)) / (p * (1 - q)))
      have ht_nn : 0 ≤ t := (Real.log_pos hratio_gt1).le
      have hexp_t : Real.exp t = (q * (1 - p)) / (p * (1 - q)) :=
        Real.exp_log (zero_lt_one.trans hratio_gt1)
      have hbase_eq : 1 + p * (Real.exp t - 1) = (1 - p) / (1 - q) := by
        rw [hexp_t]
        field_simp [hp0.ne', h1q_pos.ne']
        ring
      have hratio_pos : 0 < (1 - p) / (1 - q) := div_pos h1p_pos h1q_pos
      calc
        μ.real {ω | q * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω}
          ≤ Real.exp (-t * (q * (s.card : ℝ))) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
            measure_ge_le_exp_mul_mgf (q * (s.card : ℝ)) ht_nn
              (hIndep.integrable_exp_mul_sum_of_ae_mem_Icc hMeas hBdd t)
        _ ≤ Real.exp (-t * (q * (s.card : ℝ))) * (1 + p * (Real.exp t - 1)) ^ s.card := by
            gcongr
            exact mgf_sum_le_pow_one_add_mul_exp_sub_one hIndep hMeas hBdd hmean ht_nn
        _ = Real.exp (-t * (q * (s.card : ℝ))) *
              Real.exp ((s.card : ℝ) * Real.log ((1 - p) / (1 - q))) := by
            rw [hbase_eq]
            congr 1
            conv_lhs => rw [← Real.exp_log hratio_pos]
            rw [← exp_natCast_mul]
        _ = Real.exp (-(s.card : ℝ) * _root_.InformationTheory.binaryKLDiv q p) := by
            rw [← Real.exp_add]
            congr 1
            have hfrac : (q * (1 - p)) / (p * (1 - q)) = (q / p) / ((1 - q) / (1 - p)) := by
              field_simp [hp0.ne', h1p_pos.ne', h1q_pos.ne']
            have ht_eq : t = Real.log (q / p) - Real.log ((1 - q) / (1 - p)) := by
              dsimp only [t]
              rw [hfrac, Real.log_div (div_pos hq_pos hp0).ne' (div_pos h1q_pos h1p_pos).ne']
            have hinv_log : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
              rw [← Real.log_inv, inv_div]
            rw [ht_eq, hinv_log, _root_.InformationTheory.binaryKLDiv_def]
            ring

/-- **Optimal lower-tail binary-KL Chernoff–Hoeffding inequality**: if `(X i)` is mutually
independent on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]` a.e.,
`0 < p < 1`, `s.card * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ`, and `0 ≤ q ≤ p`, then
`μ.real {ω | ∑ i ∈ s, X i ω ≤ q * s.card} ≤ exp (-s.card * InformationTheory.binaryKLDiv q p)`. -/
theorem measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv (hIndep : iIndepFun X μ)
    {s : Finset ι} {p q : ℝ} (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hmean : (s.card : ℝ) * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ q * (s.card : ℝ)} ≤
      Real.exp (-(s.card : ℝ) * _root_.InformationTheory.binaryKLDiv q p) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ 1 - X i ω
  have hY_indep : iIndepFun Y μ :=
    hIndep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ :=
    fun i hi ↦ aemeasurable_const.sub (hMeas i hi)
  have hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    (hBdd i hi).mono fun _ hω ↦ ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩
  have hY_mean : ∑ i ∈ s, ∫ ω, Y i ω ∂μ ≤ (s.card : ℝ) * (1 - p) := by
    have hterm : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 1 - ∫ ω, X i ω ∂μ := fun i hi ↦ by
      have hXi : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hMeas i hi) (hBdd i hi)
      rw [integral_sub (integrable_const 1) hXi]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hset : {ω | ∑ i ∈ s, X i ω ≤ q * (s.card : ℝ)} =
      {ω | (1 - q) * (s.card : ℝ) ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp only [Y, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    constructor <;> intro h <;> linarith
  rw [hset, ← _root_.InformationTheory.binaryKLDiv_one_sub q p]
  exact measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv hY_indep hY_meas hY_bdd
    (sub_pos.mpr hp1) (sub_lt_self 1 hp0) hY_mean (sub_le_sub_left hqp 1) (sub_le_self 1 hq0)

end iIndepFun

/-- **Zero upper-tail measure above the support**: if `s` is nonempty, `1 < q`, and
`X i ≤ 1` a.e. for all `i ∈ s` on an arbitrary measure space `(Ω, μ)`, then
`μ {ω | q * s.card ≤ ∑ i ∈ s, X i ω} = 0`. -/
theorem measure_sum_ge_eq_zero_of_one_lt {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} {q : ℝ}
    (hs : s.Nonempty) (hq : 1 < q) (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ 1) :
    μ {ω | q * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} = 0 := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω ≤ (s.card : ℝ) := by
    filter_upwards [(eventually_all_finset s).mpr hX] with ω hω
    calc
      ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hω
      _ = (s.card : ℝ) := by simp
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsum_le)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlt : (s.card : ℝ) < q * (s.card : ℝ) := lt_mul_of_one_lt_left hcard hq
  linarith

/-- **Zero upper-tail real measure above the support**: if `s` is nonempty, `1 < q`, and
`X i ≤ 1` a.e. for all `i ∈ s` on a finite measure space `(Ω, μ)`, then
`μ.real {ω | q * s.card ≤ ∑ i ∈ s, X i ω} = 0`. -/
theorem measureReal_sum_ge_eq_zero_of_one_lt {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} {q : ℝ}
    (hs : s.Nonempty) (hq : 1 < q) (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ 1) :
    μ.real {ω | q * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} = 0 := by
  rw [measureReal_eq_zero_iff (measure_ne_top μ _)]
  exact measure_sum_ge_eq_zero_of_one_lt hs hq hX

end ProbabilityTheory

end PaperLib
