module

public import PaperLib.Probability.EmpiricalProcess.EmpiricalL2Covering
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.EmpiricalProcess.TalagrandInequality
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Giné–Guillou Polynomial-Covering Expectation Bound

Expectation inequality for the supremum of empirical sums over a countable centered bounded
function class with polynomial uniform empirical $L^2$ covering numbers, proved via Dudley
chaining, Jensen's inequality for `Real.negMulLog`, Ledoux–Talagrand variance comparison, and
quadratic root self-bounding under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.gineGuillouExpConst`, `ProbabilityTheory.gineGuillouExpConst_def`,
  `ProbabilityTheory.gineGuillouExpConst_pos`: explicit constant in the expectation inequality.
- `ProbabilityTheory.integral_iSup_abs_sum_le_of_polynomial_covering`: Giné–Guillou
  polynomial-covering expectation bound.

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Giné–Guillou Expectation Constant and Analytic Helpers -/

/-- Explicit constant in the Giné–Guillou polynomial-covering expectation inequality,
`18432 * max 1 v * (1 + 2 * Real.log (4 * max 1 C_cov * Real.exp 1)) + 1`. -/
def gineGuillouExpConst (C_cov v : ℝ) : ℝ :=
  18432 * max 1 v * (1 + 2 * Real.log (4 * max 1 C_cov * Real.exp 1)) + 1

/-- Definitional expansion of `gineGuillouExpConst`. -/
theorem gineGuillouExpConst_def (C_cov v : ℝ) :
    gineGuillouExpConst C_cov v =
      18432 * max 1 v * (1 + 2 * Real.log (4 * max 1 C_cov * Real.exp 1)) + 1 := by rfl

/-- Positivity of `gineGuillouExpConst`. -/
theorem gineGuillouExpConst_pos (C_cov v : ℝ) : 0 < gineGuillouExpConst C_cov v := by
  have h4 : (1 : ℝ) ≤ 4 * max 1 C_cov := by nlinarith [le_max_left (1 : ℝ) C_cov]
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 0 ≤ Real.log (4 * max 1 C_cov * Real.exp 1) :=
    Real.log_nonneg (by nlinarith)
  have hv : 0 ≤ max 1 v := le_trans zero_le_one (le_max_left 1 v)
  rw [gineGuillouExpConst_def]; positivity

private lemma enat_toNat_pos {m : ℕ∞} (h0 : 0 < m) (htop : m ≠ ⊤) : 0 < m.toNat :=
  Nat.pos_of_ne_zero fun h ↦ (ENat.toNat_eq_zero.mp h).elim (fun h1 ↦ h0.ne' h1) htop

private lemma integral_sqrt_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) :
    ∫ x, √(g x) ∂μ ≤ √(∫ x, g x ∂μ) := by
  have hs_int : Integrable (fun x ↦ √(g x)) μ :=
    ((integrable_const (1 : ℝ)).add hg_int).div_const 2 |>.mono'
      (continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        change √(g x) ≤ (1 + g x) / 2
        nlinarith [sq_nonneg (1 - √(g x)), Real.sq_sqrt (hg_nn x)])
  let J : ℝ := ∫ x, √(g x) ∂μ
  rcases le_or_gt J 0 with hJ | hJ
  · exact hJ.trans (Real.sqrt_nonneg _)
  have hmono : ∫ x, (2 * J * √(g x)) ∂μ ≤ ∫ x, (J ^ 2 + g x) ∂μ :=
    integral_mono (hs_int.const_mul _) ((integrable_const (J ^ 2)).add hg_int) fun x ↦ by
      nlinarith [sq_nonneg (J - √(g x)), Real.sq_sqrt (hg_nn x)]
  rw [integral_const_mul, integral_add (integrable_const _) hg_int, integral_const,
    probReal_univ, one_smul] at hmono
  exact (Real.sqrt_sq hJ.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

private lemma intervalIntegral_sqrt_log_div_le {M δ : ℝ} (hδ0 : 0 < δ) (hδM : δ ≤ M) :
    IntervalIntegrable (fun ε ↦ √(Real.log (M / ε))) volume 0 δ ∧
      ∫ ε in (0 : ℝ)..δ, √(Real.log (M / ε)) ≤ δ * √(Real.log (M / δ) + 1) := by
  have hM : 0 < M := hδ0.trans_le hδM
  let g_ext : ℝ → ℝ := fun ε ↦ Real.log M - Real.log ε
  have hg_int : IntervalIntegrable g_ext volume 0 δ :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  have hg_eq : ∀ ε ∈ Set.Ioc 0 δ, Real.log (M / ε) = g_ext ε := fun ε hε ↦
    Real.log_div hM.ne' hε.1.ne'
  have hg_nn : ∀ ε ∈ Set.Ioc 0 δ, 0 ≤ Real.log (M / ε) := fun ε hε ↦
    Real.log_nonneg ((one_le_div hε.1).mpr (hε.2.trans hδM))
  have hs_ii : IntervalIntegrable (fun ε ↦ √(Real.log (M / ε))) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
    refine (((intervalIntegrable_const (c := (1 : ℝ))).add hg_int).div_const 2).1.mono'
      (continuous_sqrt.measurable.comp
        ((measurable_const.div measurable_id).log)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun ε hε ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        change √(Real.log (M / ε)) ≤ (1 + g_ext ε) / 2
        rw [← hg_eq ε hε]
        nlinarith [sq_nonneg (1 - √(Real.log (M / ε))), Real.sq_sqrt (hg_nn ε hε)]))
  refine ⟨hs_ii, ?_⟩
  let t : ℝ := √(Real.log (M / δ) + 1)
  have ht_sq : t ^ 2 = Real.log (M / δ) + 1 :=
    Real.sq_sqrt (by linarith [Real.log_nonneg ((one_le_div hδ0).mpr hδM)])
  have hmono : ∫ ε in (0 : ℝ)..δ, 2 * t * √(Real.log (M / ε)) ≤
      ∫ ε in (0 : ℝ)..δ, (t ^ 2 + g_ext ε) := by
    rw [intervalIntegral.integral_of_le hδ0.le, intervalIntegral.integral_of_le hδ0.le]
    refine setIntegral_mono_on (hs_ii.const_mul _).1 (intervalIntegrable_const.add hg_int).1
      measurableSet_Ioc fun ε hε ↦ ?_
    change 2 * t * √(Real.log (M / ε)) ≤ t ^ 2 + g_ext ε
    rw [← hg_eq ε hε]
    nlinarith [sq_nonneg (t - √(Real.log (M / ε))), Real.sq_sqrt (hg_nn ε hε)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hg_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_log_from_zero, ht_sq] at hmono
  have hlog : Real.log M - Real.log δ = Real.log (M / δ) := (Real.log_div hM.ne' hδ0.ne').symm
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by
    linarith [Real.log_nonneg ((one_le_div hδ0).mpr hδM)])
  nlinarith [show δ * Real.log M - (δ * Real.log δ - δ) = δ * (Real.log (M / δ) + 1) by
    linear_combination δ * hlog]

private lemma negMulLog_monotoneOn :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (Real.hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx; rw [(Real.hasDerivAt_negMulLog hx.1.ne').deriv]
    linarith [(Real.log_lt_iff_lt_exp hx.1).mpr hx.2]

private lemma negMulLog_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : Real.negMulLog u ≤ 1 := by
  rcases hu0.eq_or_lt with rfl | hu_pos; · simp
  rw [Real.negMulLog_def]; dsimp only
  rw [show -u * Real.log u = u * Real.log (1 / u) by rw [one_div, Real.log_inv]; ring]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos))
    hu_pos.le).trans (by rw [mul_sub, mul_one, mul_one_div_cancel hu_pos.ne']; linarith)

/-! ### 2. Dudley Entropy and Polynomial-Covering Rademacher Bounds -/

private lemma absDudleyEntropyIntegral_polynomial_le {S ι : Type*} [Nonempty ι] {n : ℕ}
    (x : Fin n → S) {f : ι → S → ℝ} {Sm : Finset (S → ℝ)} {U C_cov v D : ℝ}
    (hU : 0 < U) (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v) (hD_pos : 0 < D) (hD_2U : D ≤ 2 * U)
    (hbound : ∀ j a, |f j a| ≤ U) (hSm_sub : (Sm : Set (S → ℝ)) ⊆ insert 0 (Set.range f))
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ U →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        C_cov * (U / ε) ^ v) :
    absDudleyEntropyIntegral D (toEmpiricalL2 x '' (Sm : Set (S → ℝ))) ≤
      √v * (D * √(Real.log (8 * C_cov * U / D) + 1)) := by
  let Am : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (Sm : Set (S → ℝ))
  let B : Set (EmpiricalL2 x) := toEmpiricalL2 x '' Set.range f
  let M : ℝ := 8 * C_cov * U
  have h2UM : 2 * U ≤ M := by dsimp only [M]; nlinarith
  obtain ⟨hM_ii, hM_int⟩ := intervalIntegral_sqrt_log_div_le hD_pos (hD_2U.trans h2UM)
  have hAm_ii : IntervalIntegrable
      (fun ε ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ))))
      volume 0 D :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD_pos.le).mpr
      (integrableOn_absDudleyEntropyIntegrand_of_finite (Sm.finite_toSet.image _) D)
  rw [absDudleyEntropyIntegral_eq_intervalIntegral hD_pos.le Am]
  have hmono : ∫ ε in (0 : ℝ)..D,
        √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ))) ≤
      ∫ ε in (0 : ℝ)..D, √v * √(Real.log (M / ε)) := by
    rw [intervalIntegral.integral_of_le hD_pos.le, intervalIntegral.integral_of_le hD_pos.le]
    refine setIntegral_mono_on hAm_ii.1 (hM_ii.const_mul _).1 measurableSet_Ioc fun ε hε ↦ ?_
    change √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ))) ≤
      √v * √(Real.log (M / ε))
    by_cases hAm0 : (Metric.coveringNumber (Real.toNNReal ε) Am).toNat = 0
    · simp only [hAm0, Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]; positivity
    have hε_pos : 0 < ε := hε.1
    let r : ℝ≥0 := Real.toNNReal (ε / 2)
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr (by positivity)
    have hB_ne : Metric.coveringNumber r B ≠ ⊤ :=
      coveringNumber_empiricalL2_ne_top_of_bdd x (by rintro _ ⟨j, rfl⟩ a; exact hbound j a) hr_pos
    obtain ⟨C, _, _, hC_cov', hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hB_ne
    have hAm_sub : Am ⊆ insert 0 B := by
      rintro _ ⟨g, hg, rfl⟩; rcases hSm_sub hg with rfl | ⟨j, rfl⟩
      exacts [Or.inl (toEmpiricalL2_zero x), Or.inr ⟨f j, Set.mem_range_self j, rfl⟩]
    have hcov_ins : Metric.IsCover r (insert 0 B) (insert 0 C) := by
      rintro y (rfl | hy)
      · exact ⟨0, Set.mem_insert 0 C, by simp⟩
      · obtain ⟨c, hc, hcy⟩ := hC_cov' hy; exact ⟨c, Set.mem_insert_of_mem 0 hc, hcy⟩
    have hN_le :
        Metric.coveringNumber (Real.toNNReal ε) Am ≤ Metric.coveringNumber r B + 1 := by
      rw [show Real.toNNReal ε = 2 * r from by
        apply NNReal.coe_injective; push_cast
        rw [Real.coe_toNNReal _ hε_pos.le, Real.coe_toNNReal _ (by positivity)]; ring]
      exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber r Am).trans
        ((Metric.externalCoveringNumber_mono_set hAm_sub).trans
          (hcov_ins.externalCoveringNumber_le_encard.trans
            ((Set.encard_insert_le _ _).trans_eq (by rw [hC_card]))))
    have hB_pos : 0 < (Metric.coveringNumber r B).toNat :=
      enat_toNat_pos (Metric.coveringNumber_pos_iff.mpr ⟨toEmpiricalL2 x
        (f (Classical.arbitrary ι)), Set.mem_image_of_mem _ (Set.mem_range_self _)⟩) hB_ne
    have hN_toNat : (Metric.coveringNumber (Real.toNNReal ε) Am).toNat ≤
        2 * (Metric.coveringNumber r B).toNat := by
      have h1 : (Metric.coveringNumber (Real.toNNReal ε) Am).toNat ≤
          (Metric.coveringNumber r B).toNat + 1 :=
        ENat.toNat_le_of_le_natCast (hN_le.trans_eq (by
          rw [Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hB_ne]))
      omega
    have hcov_r := hcov (ε / 2) (by positivity) (by linarith [hε.2])
    have hN_real : 2 * ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ) ≤
        4 * C_cov * (2 * U / ε) ^ v := by
      have h2 : ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ) ≤
          2 * ((Metric.coveringNumber r B).toNat : ℝ) := by exact_mod_cast hN_toNat
      dsimp only [r] at h2
      linarith [show 2 * (C_cov * (U / (ε / 2)) ^ v) = 2 * C_cov * (2 * U / ε) ^ v by
        rw [show U / (ε / 2) = 2 * U / ε by ring]; ring]
    have hAm_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) Am).toNat :=
      Nat.pos_of_ne_zero hAm0
    have hq_ge : 1 ≤ 2 * U / ε := (one_le_div hε_pos).mpr (hε.2.trans hD_2U)
    have hlog_M : Real.log (M / ε) = Real.log (4 * C_cov) + Real.log (2 * U / ε) := by
      rw [show M / ε = (4 * C_cov) * (2 * U / ε) by dsimp only [M]; ring,
        Real.log_mul (by positivity) (by positivity)]
    have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) Am).toNat : ℝ)) ≤
        v * Real.log (M / ε) := by
      refine (Real.log_le_log (by positivity) hN_real).trans ?_
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity), hlog_M, mul_add]
      linarith [le_mul_of_one_le_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * C_cov)) hv]
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul (by positivity) _)
  exact hmono.trans ((intervalIntegral.integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hM_int (Real.sqrt_nonneg _)))

private lemma sSup_abs_eval_tendsto_range {S ι : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → S) {f : ι → S → ℝ} {U : ℝ} (hbound : ∀ j a, |f j a| ≤ U)
    (u : ℕ → ι) (hu : Function.Surjective u) (Sm : ℕ → Finset (S → ℝ))
    (hSm0 : ∀ m, (0 : S → ℝ) ∈ Sm m) (hSm_mem : ∀ m k, k ≤ m → f (u k) ∈ Sm m)
    (hSm_sub : ∀ m, (Sm m : Set (S → ℝ)) ⊆ insert 0 (Set.range f)) (ε : Fin n → ℤˣ) :
    Tendsto (fun m : ℕ ↦
      sSup ((fun g ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) ''
        (Sm m : Set (S → ℝ)))) atTop (𝓝 (sSup ((fun g ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) '' Set.range f))) := by
  classical
  let _ : Nonempty ι := ⟨u 0⟩
  let Φ : (S → ℝ) → ℝ :=
    fun g ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|
  have hΦ_le_U : ∀ j : ι, Φ (f j) ≤ U := fun j ↦ by
    dsimp only [Φ]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Fintype.card_fin]
    have hsum : |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f j (x i)| ≤ (n : ℝ) * U :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦ U)
        fun i _ ↦ by
          rw [abs_mul, show |((ε i : ℤ) : ℝ)| = 1 from by
            cases Int.units_eq_one_or (ε i) <;> simp [*], one_mul]
          exact hbound j (x i)).trans_eq (by simp))
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f j (x i)|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * U) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = U := by have : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp
  have hΦ_bdd : BddAbove (Set.range fun k : ℕ ↦ Φ (f (u k))) :=
    ⟨U, by rintro _ ⟨k, rfl⟩; exact hΦ_le_U (u k)⟩
  have hΦ_rbdd : BddAbove (Φ '' Set.range f) :=
    ⟨U, by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact hΦ_le_U j⟩
  have hsup_eq : sSup (Φ '' Set.range f) = ⨆ k : ℕ, Φ (f (u k)) := by
    refine le_antisymm (csSup_le (Set.Nonempty.image _ (Set.range_nonempty f)) ?_)
      (ciSup_le fun k ↦ le_csSup hΦ_rbdd (Set.mem_image_of_mem Φ (Set.mem_range_self _)))
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; obtain ⟨k, rfl⟩ := hu j; exact le_ciSup hΦ_bdd k
  have ht_lo : Tendsto (fun m : ℕ ↦ (Finset.range (m + 1)).sup'
      Finset.nonempty_range_add_one (fun k ↦ Φ (f (u k)))) atTop (𝓝 (sSup (Φ '' Set.range f))) := by
    rw [hsup_eq]
    exact tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono _
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) _)
      ⟨by rintro _ ⟨m, rfl⟩; exact Finset.sup'_le _ _ fun k _ ↦ le_ciSup hΦ_bdd k,
        fun _ hb ↦ ciSup_le fun k ↦ (Finset.le_sup' (fun j ↦ Φ (f (u j)))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo tendsto_const_nhds
    (fun m ↦ ?_) (fun m ↦ ?_)
  · exact Finset.sup'_le _ _ fun k hk ↦ le_csSup (Set.Finite.image Φ (Sm m).finite_toSet).bddAbove
      (Set.mem_image_of_mem Φ (Finset.mem_coe.mpr (hSm_mem m k (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)))))
  · refine csSup_le (Set.Nonempty.image _ ⟨0, Finset.mem_coe.mpr (hSm0 m)⟩) ?_
    rintro _ ⟨g, hg, rfl⟩
    rcases hSm_sub m (Finset.mem_coe.mp hg) with rfl | ⟨j, rfl⟩
    · change Φ 0 ≤ sSup (Φ '' Set.range f)
      rw [show Φ 0 = 0 by simp [Φ]]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    · exact le_csSup hΦ_rbdd (Set.mem_image_of_mem Φ (Set.mem_range_self j))

private lemma absEmpiricalRademacherComplexity_tendsto_range {S ι : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → S) {f : ι → S → ℝ} {U : ℝ} (hbound : ∀ j a, |f j a| ≤ U)
    (u : ℕ → ι) (hu : Function.Surjective u) (Sm : ℕ → Finset (S → ℝ))
    (hSm0 : ∀ m, (0 : S → ℝ) ∈ Sm m) (hSm_mem : ∀ m k, k ≤ m → f (u k) ∈ Sm m)
    (hSm_sub : ∀ m, (Sm m : Set (S → ℝ)) ⊆ insert 0 (Set.range f)) :
    Tendsto (fun m : ℕ ↦ absEmpiricalRademacherComplexity (Sm m : Set (S → ℝ)) x) atTop
      (𝓝 (absEmpiricalRademacherComplexity (Set.range f) x)) := by
  let _ := Classical.decEq (Fin n)
  simp_rw [absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
  have hsum : ∀ s : Finset (Fin n → ℤˣ), Tendsto (fun m : ℕ ↦ ∑ ε ∈ s,
      sSup ((fun g ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) ''
        (Sm m : Set (S → ℝ)))) atTop (𝓝 (∑ ε ∈ s, sSup ((fun g ↦
          |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) '' Set.range f))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert ε s hε ih =>
      simp only [Finset.sum_insert hε]
      exact (sSup_abs_eval_tendsto_range hn x hbound u hu Sm hSm0 hSm_mem hSm_sub ε).add ih
  exact (hsum _).div_const _

private lemma absEmpiricalRademacherComplexity_range_le_of_polynomial_covering
    {S ι : Type*} [Countable ι] [Nonempty ι] {n : ℕ} (hn : 0 < n) (x : Fin n → S)
    {f : ι → S → ℝ} {U C_cov v : ℝ} (hU : 0 < U) (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v)
    (hbound : ∀ j a, |f j a| ≤ U)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ U →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        C_cov * (U / ε) ^ v) :
    let K_M := 8 * C_cov * U * Real.exp 1
    let D := 2 * √((n : ℝ)⁻¹ * ⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2)
    absEmpiricalRademacherComplexity (Set.range f) x ≤
      12 * √(v / (2 * (n : ℝ))) * K_M * √(Real.negMulLog (D ^ 2 / K_M ^ 2)) := by
  classical
  intro K_M D
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_le_U : ∀ j : ι, ∑ i : Fin n, (f j (x i)) ^ 2 ≤ (n : ℝ) * U ^ 2 := fun j ↦
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ U ^ 2) fun i _ ↦ by
      rw [← sq_abs (f j (x i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j _) 2).trans_eq
      (by simp)
  have hsum_bdd : BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, (f j (x i)) ^ 2) :=
    ⟨(n : ℝ) * U ^ 2, by rintro _ ⟨j, rfl⟩; exact hsum_le_U j⟩
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hD_le_2U : D ≤ 2 * U := by
    have hle :=
      (mul_le_mul_of_nonneg_left (ciSup_le hsum_le_U) (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by field_simp : (n : ℝ)⁻¹ * ((n : ℝ) * U ^ 2) = U ^ 2)
    have hrt := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hU.le)
    dsimp only [D]; linarith
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hsup0 : ⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2 = 0 := by
      have hrt0 : √((n : ℝ)⁻¹ * ⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) = 0 := by
        dsimp only [D] at hD0; linarith
      have := congrArg (· ^ 2) hrt0
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        zero_pow two_ne_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hn_pos.ne')
    have hf0 : ∀ j i, f j (x i) = 0 := fun j i ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun i' _ ↦ sq_nonneg (f j (x i'))) (Finset.mem_univ i)).trans
        (hsup0 ▸ le_ciSup hsum_bdd j)) (sq_nonneg _))
    have hrad0 : absEmpiricalRademacherComplexity (Set.range f) x = 0 := by
      rw [absEmpiricalRademacherComplexity_def]
      refine Finset.expect_eq_zero fun ε _ ↦ ?_
      rw [show (fun g : S → ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) '' Set.range f = {0} from by
          ext r; simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; simp [hf0],
            fun h ↦ ⟨f (Classical.arbitrary ι), ⟨_, rfl⟩, by subst h; simp [hf0]⟩⟩,
        csSup_singleton]
    rw [hrad0]; positivity
  obtain ⟨u, hu⟩ := exists_surjective_nat ι
  let Sm : ℕ → Finset (S → ℝ) := fun m ↦ insert 0 ((Finset.range (m + 1)).image (fun k ↦ f (u k)))
  have hdiam_Sm : ∀ m, ∀ g ∈ Sm m, ∀ h ∈ Sm m, empiricalL2Dist x g h ≤ D := by
    have hdist0 : ∀ j : ι, empiricalL2Dist x (f j) 0 ≤ D / 2 := fun j ↦ by
      rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
      simp only [Pi.zero_apply, sub_zero]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_ciSup hsum_bdd j)
        (by positivity))).trans_eq (by dsimp only [D]; ring)
    intro m g hg h hh
    have hg0 : empiricalL2Dist x g 0 ≤ D / 2 := by
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · rw [empiricalL2Dist_self]; positivity
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg'; exact hdist0 (u k)
    have hh0 : empiricalL2Dist x 0 h ≤ D / 2 := by
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · rw [empiricalL2Dist_self]; positivity
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh'
        rw [empiricalL2Dist_comm]; exact hdist0 (u k)
    exact (empiricalL2Dist_triangle x g 0 h).trans (by linarith)
  have hSm_sub : ∀ m, (Sm m : Set (S → ℝ)) ⊆ insert 0 (Set.range f) := by
    intro m g hg; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with rfl | hg'
    · exact Or.inl rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg'; exact Or.inr (Set.mem_range_self _)
  have hrhs_eq : (12 / √(n : ℝ)) * (√v * (D * √(Real.log (8 * C_cov * U / D) + 1))) =
      12 * √(v / (2 * (n : ℝ))) * K_M * √(Real.negMulLog (D ^ 2 / K_M ^ 2)) := by
    have hKM_pos : 0 < K_M := by dsimp only [K_M]; positivity
    have h1 : Real.log (8 * C_cov * U / D) + 1 = Real.log (K_M / D) := by
      rw [show K_M / D = (8 * C_cov * U / D) * Real.exp 1 by dsimp only [K_M]; ring,
        Real.log_mul (div_pos (by positivity) hD_pos).ne' (Real.exp_pos 1).ne', Real.log_exp]
    have h2 : Real.log (D ^ 2 / K_M ^ 2) = -2 * Real.log (K_M / D) := by
      rw [show D ^ 2 / K_M ^ 2 = ((K_M / D) ^ 2)⁻¹ by field_simp, Real.log_inv, Real.log_pow]
      ring
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2U_KM : 2 * U ≤ K_M :=
      calc 2 * U ≤ 8 * 1 * U * 1 := by linarith
        _ ≤ 8 * C_cov * U * Real.exp 1 := by gcongr
    have hneg_nn : 0 ≤ -Real.log (D ^ 2 / K_M ^ 2) := by
      linarith [Real.log_nonpos (by positivity) ((div_le_one (sq_pos_of_pos hKM_pos)).mpr
        (pow_le_pow_left₀ hD_pos.le (hD_le_2U.trans h2U_KM) 2))]
    have hD_negMul : D * √(Real.log (8 * C_cov * U / D) + 1) =
        (K_M / √2) * √(Real.negMulLog (D ^ 2 / K_M ^ 2)) := by
      rw [show Real.log (8 * C_cov * U / D) + 1 = (1 / 2) * (-Real.log (D ^ 2 / K_M ^ 2)) by
        linarith, Real.negMulLog_def]
      calc D * √((1 / 2 : ℝ) * (-Real.log (D ^ 2 / K_M ^ 2)))
          = D * ((√2)⁻¹ * √(-Real.log (D ^ 2 / K_M ^ 2))) := by
            rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv]
        _ = (K_M / √2) * (√(D ^ 2 / K_M ^ 2) * √(-Real.log (D ^ 2 / K_M ^ 2))) := by
            rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD_pos.le, Real.sqrt_sq hKM_pos.le]
            field_simp
        _ = (K_M / √2) * √(-(D ^ 2 / K_M ^ 2) * Real.log (D ^ 2 / K_M ^ 2)) := by
            rw [← Real.sqrt_mul (by positivity), mul_neg, neg_mul]
    rw [hD_negMul, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]; ring
  refine le_of_tendsto (absEmpiricalRademacherComplexity_tendsto_range hn x hbound u hu Sm
    (fun m ↦ Finset.mem_insert_self 0 _)
    (fun m k hk ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))) hSm_sub) (Eventually.of_forall fun m ↦ ?_)
  have hch := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x
    (Finset.mem_insert_self 0 _) hD_pos.le (hdiam_Sm m)
  rw [Fintype.card_fin] at hch
  exact hch.trans ((mul_le_mul_of_nonneg_left (absDudleyEntropyIntegral_polynomial_le x hU hC_cov
    hv hD_pos hD_le_2U hbound (hSm_sub m) hcov) (by positivity)).trans_eq hrhs_eq)

private lemma quad_root_le {S A E : ℝ} (hS : 0 < S) (hA : 0 < A)
    (h : E ^ 2 ≤ A * S ^ 2 + 8 * A * S * E) : E ≤ (8 * A + 1) * S := by
  by_contra! hlt
  have hAS : 0 < A * S := mul_pos hA hS
  have h1 : S < E - 8 * A * S := by linarith
  have h2 : A * S < E := by linarith
  have h3 := mul_lt_mul h2 h1.le hS (hAS.trans h2).le
  linarith [show E * (E - 8 * A * S) = E ^ 2 - 8 * A * S * E by ring,
    show A * S * S = A * S ^ 2 by ring]

private lemma gineGuillou_quad_algebra {n_r U σ C_cov v E q_int q_bar : ℝ}
    (hn : 0 < n_r) (hU : 0 < U) (hσ : 0 < σ) (hσU : σ ≤ U / 2)
    (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v) (hE_nn : 0 ≤ E) (hE_nU : E ≤ n_r * U)
    (hn_cond : U ^ 2 * Real.log (U / σ) ≤ n_r * σ ^ 2)
    (hq_int_nn : 0 ≤ q_int) (hq_int_le : q_int ≤ q_bar)
    (hq_eq : q_bar = 4 * (n_r * σ ^ 2 + 8 * U * E) / (n_r * (8 * C_cov * U * Real.exp 1) ^ 2))
    (hE_bd : E ≤ 24 * n_r * √(v / (2 * n_r)) * (8 * C_cov * U * Real.exp 1) *
      √(Real.negMulLog q_int)) :
    E ≤ gineGuillouExpConst C_cov v * √(n_r * σ ^ 2 * Real.log (U / σ)) := by
  let K_M : ℝ := 8 * C_cov * U * Real.exp 1
  have hKM_pos : 0 < K_M := by positivity
  have hqbar_pos : 0 < q_bar := by rw [hq_eq]; positivity
  have hlogUσ_ge : Real.log 2 ≤ Real.log (U / σ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hσ).mpr (by linarith))
  have hlogUσ_pos : 0 < Real.log (U / σ) := (Real.log_pos (by norm_num)).trans_le hlogUσ_ge
  have hhalf_logUσ : (1 / 2 : ℝ) ≤ Real.log (U / σ) := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
    exact ((Real.le_log_iff_exp_le zero_lt_two).mpr hexp).trans hlogUσ_ge
  have hqbar_le_exp : q_bar ≤ Real.exp (-1) := by
    have hσ_sq : σ ^ 2 ≤ U ^ 2 / 4 := by
      calc σ ^ 2 ≤ (U / 2) ^ 2 := pow_le_pow_left₀ hσ.le hσU 2
        _ = U ^ 2 / 4 := by ring
    have hnum : 4 * (n_r * σ ^ 2 + 8 * U * E) ≤ 33 * n_r * U ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hE_nU (show 0 ≤ 8 * U by positivity),
        mul_le_mul_of_nonneg_left hσ_sq hn.le]
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hc : 1 ≤ C_cov ^ 2 := one_le_pow₀ hC_cov
    have hden : 33 * n_r * U ^ 2 ≤ Real.exp (-1) * (n_r * K_M ^ 2) := by
      rw [Real.exp_neg, show (Real.exp 1)⁻¹ * (n_r * K_M ^ 2) =
          64 * n_r * C_cov ^ 2 * U ^ 2 * Real.exp 1 by
        dsimp only [K_M]; field_simp; ring]
      calc 33 * n_r * U ^ 2 ≤ 64 * n_r * 1 * U ^ 2 * 2 := by
            linarith [mul_pos hn (sq_pos_of_pos hU)]
        _ ≤ 64 * n_r * C_cov ^ 2 * U ^ 2 * Real.exp 1 := by gcongr
    rw [hq_eq, div_le_iff₀ (by positivity)]; exact hnum.trans hden
  have hE_bd' : E ≤ 24 * n_r * √(v / (2 * n_r)) * K_M * √(Real.negMulLog q_bar) :=
    hE_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (negMulLog_monotoneOn
      ⟨hq_int_nn, hq_int_le.trans hqbar_le_exp⟩ ⟨hqbar_pos.le, hqbar_le_exp⟩ hq_int_le))
      (by positivity))
  let L_cov : ℝ := 1 + 2 * Real.log (4 * C_cov * Real.exp 1)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_nn : 0 ≤ Real.log (4 * C_cov * Real.exp 1) :=
    Real.log_nonneg (calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
      _ ≤ 4 * C_cov * Real.exp 1 := by gcongr)
  have hL_pos : 0 < L_cov := by dsimp only [L_cov]; positivity
  have hKM_negMul : K_M ^ 2 * Real.negMulLog q_bar ≤
      8 * (n_r * σ ^ 2 + 8 * U * E) / n_r * L_cov * Real.log (U / σ) := by
    rw [Real.negMulLog_def]; dsimp only
    rw [show K_M ^ 2 * (-q_bar * Real.log q_bar) =
        4 * (n_r * σ ^ 2 + 8 * U * E) / n_r * Real.log (q_bar⁻¹) by
      rw [Real.log_inv, hq_eq]; dsimp only [K_M]; field_simp]
    have hinv_le : q_bar⁻¹ ≤ (4 * C_cov * Real.exp 1) ^ 2 * (U / σ) ^ 2 := by
      calc q_bar⁻¹ = n_r * K_M ^ 2 / (4 * (n_r * σ ^ 2 + 8 * U * E)) := by
            rw [hq_eq]; dsimp only [K_M]; field_simp
        _ ≤ n_r * K_M ^ 2 / (4 * (n_r * σ ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by linarith [mul_nonneg hU.le hE_nn])
        _ = (4 * C_cov * Real.exp 1) ^ 2 * (U / σ) ^ 2 := by
            dsimp only [K_M]; field_simp; ring
    have hlog_le : Real.log (q_bar⁻¹) ≤ 2 * L_cov * Real.log (U / σ) := by
      have h1 := Real.log_le_log (inv_pos.mpr hqbar_pos) hinv_le
      rw [Real.log_mul (pow_pos (by positivity : 0 < 4 * C_cov * Real.exp 1) 2).ne'
        (pow_pos (div_pos hU hσ) 2).ne', Real.log_pow, Real.log_pow] at h1
      dsimp only [L_cov]; linarith [mul_le_mul_of_nonneg_left hhalf_logUσ hlog_nn]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
  let S_rad : ℝ := √(n_r * σ ^ 2 * Real.log (U / σ))
  have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S_rad ^ 2 = n_r * σ ^ 2 * Real.log (U / σ) := Real.sq_sqrt (by positivity)
  have hE_sq : E ^ 2 ≤ 288 * n_r * v *
      (8 * (n_r * σ ^ 2 + 8 * U * E) / n_r * L_cov * Real.log (U / σ)) := by
    have hE_le2 : E ≤ 24 * n_r * √(v / (2 * n_r)) * √(K_M ^ 2 * Real.negMulLog q_bar) :=
      hE_bd'.trans_eq (by rw [Real.sqrt_mul (sq_nonneg K_M), Real.sqrt_sq hKM_pos.le]; ring)
    have hsq1 := (pow_le_pow_left₀ hE_nn hE_le2 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg K_M) (Real.negMulLog_nonneg hqbar_pos.le
        (hqbar_le_exp.trans (Real.exp_le_one_iff.mpr (by norm_num))))),
        show (24 * n_r * √(v / (2 * n_r))) ^ 2 = 288 * n_r * v by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring])
    exact hsq1.trans (mul_le_mul_of_nonneg_left hKM_negMul (by positivity))
  have hUlog_le : U * Real.log (U / σ) ≤ S_rad := by
    have hsq : (U * Real.log (U / σ)) ^ 2 ≤ S_rad ^ 2 := by
      rw [hS_sq]
      calc (U * Real.log (U / σ)) ^ 2 = U ^ 2 * Real.log (U / σ) * Real.log (U / σ) := by ring
        _ ≤ n_r * σ ^ 2 * Real.log (U / σ) :=
          mul_le_mul_of_nonneg_right hn_cond hlogUσ_pos.le
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hS_pos.le))
  let A₀ : ℝ := 2304 * v * L_cov
  have hA₀_pos : 0 < A₀ := by positivity
  have hE_quad : E ^ 2 ≤ A₀ * S_rad ^ 2 + 8 * A₀ * S_rad * E := by
    rw [show 288 * n_r * v * (8 * (n_r * σ ^ 2 + 8 * U * E) / n_r * L_cov * Real.log (U / σ)) =
        A₀ * S_rad ^ 2 + 8 * A₀ * (U * Real.log (U / σ)) * E by
      dsimp only [A₀]; rw [hS_sq]; field_simp; ring] at hE_sq
    linarith [mul_le_mul_of_nonneg_left hUlog_le (show 0 ≤ 8 * A₀ * E by positivity)]
  have hE_le : E ≤ (8 * A₀ + 1) * S_rad := quad_root_le hS_pos hA₀_pos hE_quad
  rwa [show gineGuillouExpConst C_cov v = 8 * A₀ + 1 from by
    rw [gineGuillouExpConst_def, max_eq_right hC_cov, max_eq_right hv]
    dsimp only [A₀, L_cov]; ring]

/-! ### 3. Giné–Guillou Polynomial-Covering Expectation Theorem -/

/-- **Giné–Guillou polynomial-covering expectation bound**: for i.i.d. random variables
`X : Fin n → Ω → S` with common law `P`, a countable nonempty centered measurable class
`{f j | j ∈ ι}` with `|f j a| ≤ U`, `∫ (f j)^2 ∂P ≤ σ^2`, `0 < σ ≤ U / 2`, uniform empirical
$L^2$ covering numbers `N(ε, toEmpiricalL2 x '' range f) ≤ C_cov * (U / ε)^v` (`C_cov, v ≥ 1`),
and `U^2 * log (U / σ) ≤ n * σ^2`,
`∫ ω, (⨆ j, |∑ i : Fin n, f j (X i ω)|) ∂μ` is at most
`gineGuillouExpConst C_cov v * √(n * σ^2 * log (U / σ))`. -/
theorem integral_iSup_abs_sum_le_of_polynomial_covering {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure S}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j)) {U σ C_cov v : ℝ} (hU : 0 < U)
    (hσ : 0 < σ) (hσU : σ ≤ U / 2) (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v)
    (hbound : ∀ j a, |f j a| ≤ U) (hmean : ∀ j, ∫ a, f j a ∂P = 0)
    (hvar : ∀ j, ∫ a, (f j a) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ x : Fin n → S, ∀ ε : ℝ, 0 < ε → ε ≤ U →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        C_cov * (U / ε) ^ v)
    (hn_cond : U ^ 2 * Real.log (U / σ) ≤ (n : ℝ) * σ ^ 2) :
    ∫ ω, (⨆ j, |∑ i : Fin n, f j (X i ω)|) ∂μ ≤
      gineGuillouExpConst C_cov v * √((n : ℝ) * σ ^ 2 * Real.log (U / σ)) := by
  have hlogUσ_pos : 0 < Real.log (U / σ) := (Real.log_pos (by norm_num)).trans_le
    (Real.log_le_log zero_lt_two ((le_div_iff₀ hσ).mpr (by linarith)))
  have hn_pos_real : (0 : ℝ) < n := (mul_pos_iff_of_pos_right (sq_pos_of_pos hσ)).mp
    ((mul_pos (sq_pos_of_pos hU) hlogUσ_pos).trans_le hn_cond)
  have hn : 0 < n := Nat.cast_pos.mp hn_pos_real
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ_pi : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ P)
  have hmp : MeasurePreserving (fun ω i ↦ X i ω) μ μ_pi :=
    ⟨measurable_pi_iff.mpr hX, by
      rw [ProbabilityTheory.iIndepFun.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable) h_indep]
      simp_rw [hlaw]; rfl⟩
  let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i : Fin n, f j (X i ω)|
  let E : ℝ := ∫ ω, Z ω ∂μ
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hE_le_nU : E ≤ (n : ℝ) * U :=
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (integrable_const ((n : ℝ) * U)) (ae_of_all _ fun ω ↦ ciSup_le fun j ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦ U)
          fun i _ ↦ hbound j _).trans_eq (by simp)))).trans_eq (by simp)
  have hmean_X : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0 := fun j i ↦ by
    rw [← integral_map (hX i).aemeasurable (hf j).aestronglyMeasurable, hlaw i]; exact hmean j
  have hdisc_eq : ∀ x : Fin n → S,
      empiricalSupDiscrepancy P (Set.range f) x = (n : ℝ)⁻¹ * ⨆ j, |∑ i : Fin n, f j (x i)| := by
    intro x; rw [empiricalSupDiscrepancy_def]
    have hset : (fun g : S → ℝ ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' Set.range f =
        Set.range fun j : ι ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, f j (x i)| := by
      ext r; simp only [Set.mem_image, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, by rw [hmean j, sub_zero, empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨f j, ⟨j, rfl⟩, by rw [hmean j, sub_zero, empiricalExpectation_def, Fintype.card_fin,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]⟩
    rw [hset]
    have hbdd : BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, f j (x i)|) := ⟨(n : ℝ) * U, by
      rintro _ ⟨j, rfl⟩; exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : Fin n ↦ U) fun i _ ↦ hbound j _).trans_eq (by simp))⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
      hj ▸ mul_le_mul_of_nonneg_left (le_ciSup hbdd j) (by positivity)) ?_
    rw [Real.mul_iSup_of_nonneg (inv_nonneg.mpr hn_pos_real.le)]
    refine ciSup_le fun j ↦ le_csSup ⟨U, by
      rintro _ ⟨j', rfl⟩
      have hj' : |∑ i : Fin n, f j' (x i)| ≤ (n : ℝ) * U :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦ U)
          fun i _ ↦ hbound j' _).trans_eq (by simp))
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, f j' (x i)| ≤ (n : ℝ)⁻¹ * ((n : ℝ) * U) :=
            mul_le_mul_of_nonneg_left hj' (by positivity)
        _ = U := by field_simp⟩ ⟨j, rfl⟩
  have hdisc_meas : Measurable (empiricalSupDiscrepancy (κ := Fin n) P (Set.range f)) := by
    rw [show empiricalSupDiscrepancy (κ := Fin n) P (Set.range f) =
      fun x ↦ (n : ℝ)⁻¹ * ⨆ j, |∑ i : Fin n, f j (x i)| from funext hdisc_eq]
    exact measurable_const.mul (Measurable.iSup fun j ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (hf j).comp (measurable_pi_apply i)))
  have hE_sym : (n : ℝ)⁻¹ * E ≤ 2 * ∫ x : Fin n → S,
      absEmpiricalRademacherComplexity (Set.range f) x ∂μ_pi := by
    have hcomp : ∫ x : Fin n → S, empiricalSupDiscrepancy P (Set.range f) x ∂μ_pi =
        (n : ℝ)⁻¹ * E := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hdisc_meas.aestronglyMeasurable]
      simp_rw [hdisc_eq, integral_const_mul]; rfl
    have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P
      (Set.countable_range f) (by rintro _ ⟨j, rfl⟩; exact hf j) hU.le
      (by rintro _ ⟨j, rfl⟩ a; exact hbound j a)
    rwa [hcomp, absPopulationRademacherComplexity_def] at hsym
  let K_M : ℝ := 8 * C_cov * U * Real.exp 1
  have hKM_pos : 0 < K_M := by positivity
  let q : (Fin n → S) → ℝ := fun x ↦
    4 * (n : ℝ)⁻¹ * (⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) / K_M ^ 2
  have hq_meas : Measurable q := (measurable_const.mul (Measurable.iSup fun j ↦
    Finset.measurable_sum _ fun i _ ↦
      ((hf j).comp (measurable_pi_apply i)).pow_const 2)).div_const _
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ by
    dsimp only [q]
    have : 0 ≤ ⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2 :=
      Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hq_le_one : ∀ x, q x ≤ 1 := fun x ↦ by
    have hsup_le : (⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) ≤ (n : ℝ) * U ^ 2 :=
      ciSup_le fun j ↦ (Finset.sum_le_sum (g := fun _ : Fin n ↦ U ^ 2) fun i _ ↦ by
        rw [← sq_abs (f j (x i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j _) 2).trans_eq
        (by simp)
    have hq_le : q x ≤ 4 * U ^ 2 / K_M ^ 2 := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans_eq (by field_simp)) (sq_nonneg _)
    refine hq_le.trans ((div_le_one (sq_pos_of_pos hKM_pos)).mpr ?_)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hc : 1 ≤ C_cov ^ 2 := one_le_pow₀ hC_cov
    have he1_sq : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := one_le_pow₀ he1
    calc 4 * U ^ 2 ≤ 64 * 1 * U ^ 2 * 1 := by linarith [sq_nonneg U]
      _ ≤ 64 * C_cov ^ 2 * U ^ 2 * (Real.exp 1) ^ 2 := by gcongr
      _ = K_M ^ 2 := by dsimp only [K_M]; ring
  have hq_int : Integrable q μ_pi := (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn x)]; exact hq_le_one x)
  have hnq_int : Integrable (fun x ↦ Real.negMulLog (q x)) μ_pi := (integrable_const (1 : ℝ)).mono'
    (Real.continuous_negMulLog.measurable.comp hq_meas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hq_nn x) (hq_le_one x))]
      exact negMulLog_le_one (hq_nn x) (hq_le_one x))
  have hrad_int := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) P
    (Set.countable_range f) (by rintro _ ⟨j, rfl⟩; exact hf j) hU.le
    (by rintro _ ⟨j, rfl⟩ a; exact hbound j a)
  have hsr_int : Integrable (fun x : Fin n → S ↦ √(Real.negMulLog (q x))) μ_pi :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_sqrt.measurable.comp
        (Real.continuous_negMulLog.measurable.comp hq_meas)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (negMulLog_le_one (hq_nn x) (hq_le_one x)))
  have hpt : ∀ x : Fin n → S, absEmpiricalRademacherComplexity (Set.range f) x ≤
      12 * √(v / (2 * (n : ℝ))) * K_M * √(Real.negMulLog (q x)) := fun x ↦ by
    have h := absEmpiricalRademacherComplexity_range_le_of_polynomial_covering hn x hU hC_cov hv
      hbound (hcov x)
    dsimp only at h
    refine h.trans_eq ?_
    congr 2
    dsimp only [q, K_M]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_pos_real.le)
      (Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    ring
  have hE_rad : E ≤ 24 * (n : ℝ) * √(v / (2 * (n : ℝ))) * K_M *
      √(Real.negMulLog (∫ x, q x ∂μ_pi)) := by
    have h1 : (n : ℝ)⁻¹ * E ≤ 2 * (12 * √(v / (2 * (n : ℝ))) * K_M *
        ∫ x, √(Real.negMulLog (q x)) ∂μ_pi) :=
      hE_sym.trans (mul_le_mul_of_nonneg_left
        ((integral_mono hrad_int (hsr_int.const_mul _) hpt).trans_eq (integral_const_mul _ _))
        zero_le_two)
    have h2 : ∫ x, √(Real.negMulLog (q x)) ∂μ_pi ≤ √(Real.negMulLog (∫ x, q x ∂μ_pi)) :=
      (integral_sqrt_nonneg_le
        (fun x ↦ Real.negMulLog_nonneg (hq_nn x) (hq_le_one x)) hnq_int).trans
        (Real.sqrt_le_sqrt (Real.concaveOn_negMulLog.le_map_integral
          Real.continuous_negMulLog.continuousOn isClosed_Ici (ae_of_all _ fun x ↦ hq_nn x)
          hq_int hnq_int))
    calc E = (n : ℝ) * ((n : ℝ)⁻¹ * E) := by field_simp
      _ ≤ (n : ℝ) * (2 * (12 * √(v / (2 * (n : ℝ))) * K_M *
            √(Real.negMulLog (∫ x, q x ∂μ_pi)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by positivity)) zero_le_two)) hn_pos_real.le
      _ = 24 * (n : ℝ) * √(v / (2 * (n : ℝ))) * K_M *
            √(Real.negMulLog (∫ x, q x ∂μ_pi)) := by ring
  let q_bar : ℝ := 4 * ((n : ℝ) * σ ^ 2 + 8 * U * E) / ((n : ℝ) * K_M ^ 2)
  have hq_int_le : ∫ x, q x ∂μ_pi ≤ q_bar := by
    have hW_m : Measurable (fun x : Fin n → S ↦ ⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) :=
      Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦
        ((hf j).comp (measurable_pi_apply i)).pow_const 2
    have hW_eq : ∫ x : Fin n → S, (⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) ∂μ_pi =
        ∫ ω, (⨆ j, ∑ i : Fin n, (f j (X i ω)) ^ 2) ∂μ := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hW_m.aestronglyMeasurable]
    have hweak : (⨆ j, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ (n : ℝ) * σ ^ 2 := by
      refine ciSup_le fun j ↦ (Finset.sum_le_sum (g := fun _ : Fin n ↦ σ ^ 2) fun i _ ↦ ?_).trans_eq
        (by simp)
      rw [← integral_map (hX i).aemeasurable ((hf j).pow_const 2).aestronglyMeasurable, hlaw i]
      exact hvar j
    have hW_le : ∫ x, (⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) ∂μ_pi ≤ (n : ℝ) * σ ^ 2 + 8 * U * E := by
      rw [hW_eq]
      exact (integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul hX h_indep hf hU.le
        hbound hmean_X).trans (add_le_add hweak le_rfl)
    rw [show (∫ x, q x ∂μ_pi) = 4 * (n : ℝ)⁻¹ / K_M ^ 2 *
        ∫ x, (⨆ j, ∑ i : Fin n, (f j (x i)) ^ 2) ∂μ_pi by
      rw [← integral_const_mul]; congr 1; ext x; dsimp only [q]; ring]
    exact (mul_le_mul_of_nonneg_left hW_le (by positivity)).trans_eq (by
      dsimp only [q_bar]; field_simp)
  exact gineGuillou_quad_algebra hn_pos_real hU hσ hσU hC_cov hv hE_nn hE_le_nU hn_cond
    (integral_nonneg hq_nn) hq_int_le rfl hE_rad

end ProbabilityTheory
