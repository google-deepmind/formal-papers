module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.HittingTime

/-!
# Multidimensional Exponential Supermartingales and Continuous-Time Local-Martingale CLT

This module develops exponential supermartingale bounds, self-normalized tail inequalities, complex
exponential martingale identities, and the continuous-time local-martingale central limit theorem
for multidimensional Brownian Itô integrals driven by any finite family of mutually independent
filtered Brownian motions (`ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`, `ι : Type*`
`[Fintype ι]`) with almost surely continuous coordinate paths:

1. **Multidimensional real Doléans–Dade exponential supermartingale and self-normalized tails**:
   `lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one`,
   `integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one`,
   `measure_abs_multiLocalItoIntegral_ge_le`, and `measure_abs_multiLocalItoIntegral_gt_le`.
2. **Complex exponential martingale identity and continuous-time local-martingale CLT**:
   `integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one` for bounded quadratic variation and
   `ProbabilityTheory.tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto` across varying
   probability spaces and index dimensions when the total quadratic variation converges in
   probability to a deterministic limit `v ≥ 0`.

## Main declarations

* `IsFilteredIndepPreBrownian.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one`,
  `IsFilteredIndepPreBrownian.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one`
* `IsFilteredIndepPreBrownian.measure_abs_multiLocalItoIntegral_ge_le`,
  `IsFilteredIndepPreBrownian.measure_abs_multiLocalItoIntegral_gt_le`
* `IsFilteredIndepPreBrownian.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one`,
  `ProbabilityTheory.tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto`

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Shared Gaussian increment law, common-grid approximation, and localization helpers -/

section SharedHelpers

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Any deterministic linear combination of independent filtered Brownian increments over `[s, t]`
is centered Gaussian with variance `(∑ i, c i ^ 2) * (t - s)`. -/
private lemma hasLaw_sum_mul_sub [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i : ι, c i * (B i t ω - B i s ω))
      (gaussianReal 0
        (NNReal.mk (∑ i : ι, c i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (t - s))) P := by
  have := hB.isProbabilityMeasure
  have hm (i : ι) : Measurable (fun ω ↦ c i * (B i t ω - B i s ω)) :=
    measurable_const.mul
      (((hB.coord_isFilteredPreBrownianReal i).adapted t).mono (ℱ.le t) le_rfl |>.sub
        (((hB.coord_isFilteredPreBrownianReal i).adapted s).mono (ℱ.le s) le_rfl))
  have hlaw_i (i : ι) : HasLaw (fun ω ↦ c i * (B i t ω - B i s ω))
      (gaussianReal 0 (NNReal.mk (c i ^ 2) (sq_nonneg _) * (t - s))) P := by
    have h := gaussianReal_const_mul
      ((hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hst) (c i)
    simpa only [mul_zero, Pi.sub_apply] using h
  have hind : iIndepFun (fun i ω ↦ c i * (B i t ω - B i s ω)) P :=
    (hB.2.2.2 hst).1.comp (fun i x ↦ c i * x) fun _ ↦ measurable_const.mul measurable_id
  refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ hm i).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  ext u
  rw [congr_fun (hind.charFun_map_fun_sum_eq_prod fun i ↦ (hm i).aemeasurable) u,
    Finset.prod_apply]
  have hterm (i : ι) : charFun (P.map fun ω ↦ c i * (B i t ω - B i s ω)) u =
      Complex.exp (-((u : ℂ) ^ 2 * ((c i ^ 2 * ((t - s : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2)) := by
    rw [(hlaw_i i).map_eq, charFun_gaussianReal]; congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_mk,
      Complex.ofReal_mul]; ring
  simp_rw [hterm, ← Complex.exp_sum, charFun_gaussianReal]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_mk,
    Complex.ofReal_mul, Complex.ofReal_sum]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Clamping into `[-K, K]` is nonexpansive relative to any target in `[-K, K]`. -/
private lemma abs_clamp_sub_le' {K x y : ℝ} (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  have hy' := abs_le.mp hy
  rw [abs_le]
  constructor
  · by_cases hx : x ≤ K
    · rw [min_eq_right hx]
      exact (le_sub_right_of_add_le (by linarith [neg_abs_le (x - y)])).trans
        (sub_le_sub_right (le_max_right _ _) y)
    · rw [min_eq_left (le_of_not_ge hx), max_eq_right (by linarith)]; linarith [abs_nonneg (x - y)]
  · by_cases hx : -K ≤ x
    · exact (sub_le_sub_right (max_le (by linarith) (min_le_right _ _)) y).trans
        (le_abs_self (x - y))
    · rw [max_eq_left (min_le_of_right_le (le_of_not_ge hx))]; linarith [abs_nonneg (x - y)]

/-- A globally bounded strongly predictable process is `BrownianIntegrable`. -/
private lemma brownianIntegrable_of_bound' [IsFiniteMeasure P] {h : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hpred : IsStronglyPredictable ℱ h) (hbdd : ∀ t ω, |h t ω| ≤ K) :
    BrownianIntegrable ℱ P h :=
  ⟨hpred, fun _ ↦ MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hbdd p.1 p.2)⟩

/-- Common-grid refinement of finitely many bounded simple holdings on `[0, t]`. -/
private lemma refine_finite_simpleHoldings' [Finite ι] (t : ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (n : ι → ℕ) (τ : ι → ℕ → ℝ≥0) (a : ι → ℕ → Ω → ℝ)
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (ha : ∀ k j, j < n k → StronglyMeasurable[ℱ (τ k j)] (a k j))
    (hb : ∀ k j ω, j < n k → |a k j ω| ≤ K) :
    ∃ (N : ℕ) (ρ : ℕ → ℝ≥0) (b : ι → ℕ → Ω → ℝ),
      Monotone ρ ∧ ρ 0 = 0 ∧ ρ N = t ∧
      (∀ k j, j < N → StronglyMeasurable[ℱ (ρ j)] (b k j)) ∧
      (∀ k j ω, j < N → |b k j ω| ≤ K) ∧
      (∀ k, ∀ u ∈ Set.Ioc 0 t, ∀ ω,
        simpleHolding ρ N (b k) u ω = simpleHolding (τ k) (n k) (a k) u ω) := by
  classical
  have := Fintype.ofFinite ι
  let d : Finset ℝ≥0 := insert 0 (insert t (Finset.univ.biUnion fun k : ι ↦
    (Finset.range (n k + 1)).image fun j ↦ min (τ k j) t))
  obtain ⟨ρ₀, -, hρ₀, -, hρ₀_img, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let N : ℕ := d.card - 1
  have hsurj {x : ℝ≥0} (hx : x ∈ d) : ∃ r ≤ N, ρ₀ r = x := by
    have hx' : x ∈ ρ₀ '' Set.Iic N := hρ₀_img.symm ▸ hx; exact hx'
  have hρ₀_m {r s : ℕ} (hr : r ≤ N) (hs : s ≤ N) (h : r ≤ s) : ρ₀ r ≤ ρ₀ s :=
    hρ₀.monotoneOn (Set.mem_Iic.mpr hr) (Set.mem_Iic.mpr hs) h
  have hρ₀_zero : ρ₀ 0 = 0 := by
    obtain ⟨r, hr, heq⟩ := hsurj (Finset.mem_insert_self _ _)
    exact le_bot_iff.mp ((hρ₀_m (Nat.zero_le N) hr (Nat.zero_le r)).trans_eq heq)
  have hρ₀_le {r : ℕ} (hr : r ≤ N) : ρ₀ r ≤ t := by
    have hmem : ρ₀ r ∈ (d : Set ℝ≥0) := hρ₀_img ▸ ⟨r, hr, rfl⟩
    simp only [d, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with h0 | ht | ⟨_, _, _, hmin⟩
    · exact h0 ▸ zero_le
    · exact ht.le
    · exact hmin ▸ min_le_right _ _
  have hρ₀_last : ρ₀ N = t := by
    obtain ⟨r, hr, heq⟩ := hsurj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact le_antisymm (hρ₀_le le_rfl) (heq ▸ hρ₀_m hr le_rfl hr)
  let ρ (r : ℕ) : ℝ≥0 := ρ₀ (min r N)
  have hρ_mono : Monotone ρ := fun _ _ h ↦ hρ₀_m (min_le_right _ _) (min_le_right _ _)
    (min_le_min_right N h)
  have hρ_eq {r : ℕ} (hr : r ≤ N) : ρ r = ρ₀ r := by simp [ρ, min_eq_left hr]
  have hmem_d {k : ι} {j : ℕ} (hj : j ≤ n k) (hle : τ k j ≤ t) : τ k j ∈ d :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), min_eq_left hle⟩⟩))
  let b (k : ι) (r : ℕ) (ω : Ω) : ℝ :=
    if r < N then simpleHolding (τ k) (n k) (a k) (ρ (r + 1)) ω else 0
  have hb_eq (k : ι) (r : ℕ) (hr : r < N) :
      (∃ j < n k, ρ (r + 1) ∈ Set.Ioc (τ k j) (τ k (j + 1)) ∧ τ k j ≤ ρ r ∧
        ∀ ω, b k r ω = a k j ω) ∨
      ((∀ j < n k, ρ (r + 1) ∉ Set.Ioc (τ k j) (τ k (j + 1))) ∧ ∀ ω, b k r ω = 0) := by
    by_cases hex : ∃ j < n k, ρ (r + 1) ∈ Set.Ioc (τ k j) (τ k (j + 1))
    · obtain ⟨j, hj, hmem⟩ := hex
      refine Or.inl ⟨j, hj, hmem, ?_, fun ω ↦ by
        simp only [b, hr, ↓reduceIte]; exact simpleHolding_of_mem_Ioc (hτ k) hj hmem ω⟩
      obtain ⟨q, hqN, hqeq⟩ := hsurj (hmem_d hj.le
        (hmem.1.le.trans (hρ_eq hr ▸ hρ₀_le hr)))
      have hqlt : q < r + 1 := by
        by_contra hge; push Not at hge
        exact hmem.1.not_ge (hρ_eq hr ▸ hqeq ▸ hρ₀_m hr hqN hge)
      exact hqeq ▸ hρ_eq hr.le ▸ hρ₀_m hqN hr.le (Nat.le_of_lt_succ hqlt)
    · push Not at hex
      exact Or.inr ⟨hex, fun ω ↦ by
        simp only [b, hr, ↓reduceIte, simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _⟩
  refine ⟨N, ρ, b, hρ_mono, by rw [hρ_eq (Nat.zero_le N), hρ₀_zero],
    by rw [hρ_eq le_rfl, hρ₀_last], fun k r hr ↦ ?_, fun k r ω hr ↦ ?_, fun k u hu ω ↦ ?_⟩
  · rcases hb_eq k r hr with ⟨j, hj, _, hle, heq⟩ | ⟨_, heq⟩
    · rw [show b k r = a k j from funext heq]; exact (ha k j hj).mono (ℱ.mono hle)
    · rw [show b k r = 0 from funext heq]; exact stronglyMeasurable_zero
  · rcases hb_eq k r hr with ⟨j, hj, _, _, heq⟩ | ⟨_, heq⟩
    · exact heq ω ▸ hb k j ω hj
    · rw [heq ω, abs_zero]; exact hK
  · have hu_mem : u ∈ Set.Ioc (ρ 0) (ρ N) := by
      rwa [hρ_eq (Nat.zero_le N), hρ₀_zero, hρ_eq le_rfl, hρ₀_last]
    obtain ⟨r, hr, hur⟩ := exists_lt_mem_Ioc_of_mem_Ioc hu_mem
    rw [simpleHolding_of_mem_Ioc (hρ_mono.monotoneOn _) hr hur]
    rcases hb_eq k r hr with ⟨j, hj, hmem, hle, heq⟩ | ⟨hnone, heq⟩
    · rw [heq ω]
      exact (simpleHolding_of_mem_Ioc (hτ k) hj ⟨hle.trans_lt hur.1, hur.2.trans hmem.2⟩ ω).symm
    · rw [heq ω]; symm; simp only [simpleHolding_def]
      refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hu_j ↦ ?_) _
      have hj' := Finset.mem_range.mp hj
      obtain ⟨q, hqN, hqeq⟩ := hsurj (hmem_d hj'.le (hu_j.1.le.trans hu.2))
      have hq_le_r : q ≤ r := by
        by_contra hgt; push Not at hgt
        exact hu_j.1.not_ge (hur.2.trans (hρ_eq hr ▸ hqeq ▸ hρ₀_m hr hqN (Nat.succ_le_of_lt hgt)))
      have hτj_lt_r1 : τ k j < ρ (r + 1) :=
        (hqeq ▸ hρ_eq hr.le ▸ hρ₀_m hqN hr.le hq_le_r).trans_lt
          (hρ_eq hr.le ▸ hρ_eq hr ▸ hρ₀ (Set.mem_Iic.mpr hr.le) (Set.mem_Iic.mpr hr)
            (Nat.lt_succ_self r))
      have hr1_le_τj1 : ρ (r + 1) ≤ τ k (j + 1) := by
        by_cases hle_t : τ k (j + 1) ≤ t
        · obtain ⟨q₁, hq₁N, hq₁eq⟩ := hsurj (hmem_d (Nat.succ_le_of_lt hj') hle_t)
          have hr_lt_q₁ : r < q₁ := by
            by_contra hge; push Not at hge
            exact hur.1.not_ge (hu_j.2.trans (hq₁eq ▸ hρ_eq hr.le ▸ hρ₀_m hq₁N hr.le hge))
          exact hρ_eq hr ▸ hq₁eq ▸ hρ₀_m hr hq₁N (Nat.succ_le_of_lt hr_lt_q₁)
        · exact (hρ_eq hr ▸ hρ₀_le hr).trans (le_of_not_ge hle_t)
      exact hnone j hj' ⟨hτj_lt_r1, hr1_le_τj1⟩

/-- Common-grid bounded simple-holding approximation for any uniformly bounded strongly predictable
family on an arbitrary finite measure space. -/
private lemma exists_commonGrid_simpleHolding_bound' [Finite ι] [IsFiniteMeasure P]
    {H : ι → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ i, IsStronglyPredictable ℱ (H i))
    (hbdd : ∀ i u ω, |H i u ω| ≤ K) (t : ℝ≥0) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ≥0) (b : ℕ → ι → ℕ → Ω → ℝ),
      (∀ m, Monotone (ρ m)) ∧ (∀ m, ρ m 0 = 0) ∧ (∀ m, ρ m (N m) = t) ∧
      (∀ m i j, j < N m → StronglyMeasurable[ℱ (ρ m j)] (b m i j)) ∧
      (∀ m i j ω, j < N m → |b m i j ω| ≤ K) ∧
      (∀ i, Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (ρ m) (N m) (b m i) p.1 p.2 - H i p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0)) := by
  choose nk τk ak _ _ hτk hak _ herrk using fun i ↦
    (brownianIntegrable_of_bound' (P := P) (hpred i)
      (hbdd i)).exists_seq_simpleHolding_tendsto_eLpNorm
  let ak_cl (m : ℕ) (i : ι) (j : ℕ) (ω : Ω) : ℝ := max (-K) (min K (ak i m j ω))
  choose N ρ b hρ_mono hρ0 hρt hb_meas hb_bdd hb_eq using fun m ↦
    refine_finite_simpleHoldings' (ℱ := ℱ) t hK (fun i ↦ nk i m) (fun i ↦ τk i m) (ak_cl m)
      (fun i ↦ (hτk i m).monotoneOn)
      (fun i j hj ↦ (continuous_const.max (continuous_const.min continuous_id)
        ).comp_stronglyMeasurable (hak i m j hj))
      (fun i j ω _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  refine ⟨N, ρ, b, hρ_mono, hρ0, hρt, hb_meas, hb_bdd, fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrk i t)
      (fun _ ↦ zero_le) fun m ↦ ?_⟩
  have hnull : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  refine eLpNorm_mono_ae
    ((((isStronglyPredictable_simpleHolding (hb_meas m i)).mono ℱ.predictable_le_prod).sub
      ((hpred i).mono ℱ.predictable_le_prod)).aestronglyMeasurable) ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  rw [hb_eq m i p.1 (by simpa using hp) p.2, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hex : ∃ j < nk i m, p.1 ∈ Set.Ioc (τk i m j) (τk i m (j + 1))
  · obtain ⟨j, hj, hmem⟩ := hex
    rw [simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem,
      simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem]
    exact abs_clamp_sub_le' (hbdd i p.1 p.2)
  · push Not at hex
    have h0 (f : ℕ → Ω → ℝ) : simpleHolding (τk i m) (nk i m) f p.1 p.2 = 0 := by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
    rw [h0, h0]

/-- Common localizing sequence reducing a finite family of `LocallyBrownianIntegrable` integrands
simultaneously to `BrownianIntegrable`. -/
private lemma exists_common_localizingSequence [Finite ι] [IsFiniteMeasure P]
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧ Monotone σ ∧ (∀ n ω, (0 : WithTop ℝ≥0) < σ n ω) ∧
      ∀ n i, BrownianIntegrable ℱ P
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H i t ω else 0) := by
  classical
  have := Fintype.ofFinite ι
  choose τ hτ_loc hτ_mono hτ_pos hτ_bi using fun i ↦
    (hH i).exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Finset.univ.inf (fun i ↦ τ i n ω)
  have hlt_inf_iff {n : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < σ n ω ↔ a < ⊤ ∧ ∀ i : ι, a < τ i n ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h i ↦ h.trans_le (Finset.inf_le (Finset.mem_univ i)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τ i n ω) hne
        have hinf : σ n ω = τ i₀ n ω := le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
          (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
        exact hinf.symm ▸ h i₀
      · rw [show σ n ω = ⊤ by simp [σ, Finset.not_nonempty_iff_eq_empty.mp hne]]
        exact lt_top_iff_ne_top.mpr ha
  have hσ_stop (n : ℕ) : IsStoppingTime ℱ (σ n) := fun t ↦ by
    have heq : {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = ⋃ i : ι, {ω | τ i n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ (Finset.inf_le (Finset.mem_univ i)).trans hi⟩
      by_contra hno; push Not at hno
      exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτ_loc i).isStoppingTime n t
  have hσ_mono : Monotone σ := fun _ _ hnm ω ↦
    Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτ_mono i hnm ω)
  have hσ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hτ_loc i).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (tendsto_order.mp (hω i)).1 a ha] with n hn
    exact hlt_inf_iff.mpr ⟨ha, hn⟩
  refine ⟨σ, ⟨⟨hσ_stop, hσ_top⟩, .of_forall fun ω _ _ hnm ↦ hσ_mono hnm ω⟩, hσ_mono,
    fun n ω ↦ hlt_inf_iff.mpr ⟨WithTop.coe_lt_top 0, fun i ↦ hτ_pos i n ω⟩, fun n i ↦ ?_⟩
  have heq : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H i t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then
        (if (t : WithTop ℝ≥0) ≤ τ i n ω then H i t ω else 0) else 0 := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ σ n ω
    · rw [ite_eq_left h, ite_eq_left h,
        ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j n ω) (Finset.mem_univ i)))]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]; exact (hτ_bi i n).ite_le (hσ_stop n)

/-- Extract a common strictly increasing subsequence along which finitely many sequences converging
in measure all converge almost everywhere simultaneously. -/
private lemma exists_subseq_forall_tendsto_ae {κ α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} (s : Finset κ) {f : κ → ℕ → α → ℝ} {g : κ → α → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∀ᵐ ω ∂μ, Tendsto (fun m ↦ f i (φ m) ω) atTop (𝓝 (g i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨φ₁, hφ₁, h1⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨φ₂, hφ₂, h2⟩ := ((hf a (Finset.mem_insert_self a s)).comp
      hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact h2
    · exact (h1 i his).mono fun _ hω ↦ hω.comp hφ₂.tendsto_atTop

/-- Clamping a `BrownianIntegrable` integrand to `[-k, k]` produces bounded `BrownianIntegrable`
approximants converging in `L²(timeMeasure T × P)`. -/
private lemma clamp_brownianIntegrable_tendsto_L2 [IsFiniteMeasure P] {h : ℝ≥0 → Ω → ℝ}
    (hh : BrownianIntegrable ℱ P h) (T : ℝ≥0) :
    let hc (k : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ := max (-(k : ℝ)) (min (k : ℝ) (h u ω))
    (∀ k, IsStronglyPredictable ℱ (hc k)) ∧
    (∀ k u ω, |hc k u ω| ≤ (k : ℝ) ∧ |hc k u ω| ≤ |h u ω|) ∧
    (∀ k, BrownianIntegrable ℱ P (hc k)) ∧
    Tendsto (fun k ↦ eLpNorm
      (Function.uncurry (hc k) - Function.uncurry h) 2 ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  intro hc
  have hpred (k : ℕ) : IsStronglyPredictable ℱ (hc k) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      hh.isStronglyPredictable
  have habs (k : ℕ) (u : ℝ≥0) (ω : Ω) : |hc k u ω| ≤ (k : ℝ) ∧ |hc k u ω| ≤ |h u ω| := by
    have := Nat.cast_nonneg (α := ℝ) k; have := abs_nonneg (h u ω)
    exact ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩⟩
  have hbi (k : ℕ) := brownianIntegrable_of_bound' (P := P) (hpred k) fun u ω ↦ (habs k u ω).1
  refine ⟨hpred, habs, hbi, tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
    (fun k ↦ ((hbi k).memLp_timeMeasure T).sub (hh.memLp_timeMeasure T)) ?_⟩
  rw [← integral_zero (ℝ≥0 × Ω) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * (h p.1 p.2) ^ 2)
    (fun k ↦
      (((hbi k).memLp_timeMeasure T).sub (hh.memLp_timeMeasure T)).aestronglyMeasurable.pow 2)
    ((hh.memLp_timeMeasure T).integrable_sq.const_mul 4) (fun k ↦ .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |hc k p.1 p.2 - h p.1 p.2| ≤ 2 * |h p.1 p.2| := by
        linarith [abs_sub (hc k p.1 p.2) (h p.1 p.2), (habs k p.1 p.2).2]
      calc |hc k p.1 p.2 - h p.1 p.2| ^ 2 ≤ (2 * |h p.1 p.2|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * (h p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]; ring) (.of_forall fun p ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge |h p.1 p.2|
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hk))
  change (0 : ℝ) = (hc k p.1 p.2 - h p.1 p.2) ^ 2
  rw [show hc k p.1 p.2 = h p.1 p.2 by
      dsimp only [hc]; rw [min_eq_right hle.2, max_eq_right hle.1], sub_self, zero_pow two_ne_zero]

/-- Common-grid simple-holding approximation with simultaneous almost-everywhere convergence of
total simple gains to `indepMultiIto` and total simple quadratic variation to `multiItoQuadVar`
along a common subsequence, plus uniform quadratic-variation bound `|ι| K² T`. -/
private lemma exists_commonGrid_tendsto_ae [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hpred : ∀ i, IsStronglyPredictable ℱ (H i))
    (hbdd : ∀ i u ω, |H i u ω| ≤ K) (T : ℝ≥0) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ≥0) (b : ℕ → ι → ℕ → Ω → ℝ),
      (∀ m, Monotone (ρ m)) ∧ (∀ m, ρ m 0 = 0) ∧ (∀ m, ρ m (N m) = T) ∧
      (∀ m i j, j < N m → StronglyMeasurable[ℱ (ρ m j)] (b m i j)) ∧
      (∀ m i j ω, j < N m → |b m i j ω| ≤ K) ∧
      (∀ m ω, (∑ j ∈ Finset.range (N m), ∑ i : ι,
        (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j)) ≤
          (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ j ∈ Finset.range (N m), ∑ i : ι,
        b m i j ω * (B i (ρ m (j + 1)) ω - B i (ρ m j) ω))
          atTop (𝓝 (indepMultiIto hB H T ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ j ∈ Finset.range (N m), ∑ i : ι,
        (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j))
          atTop (𝓝 (multiItoQuadVar H T ω))) := by
  have := hB.isProbabilityMeasure
  have hbi (i : ι) := brownianIntegrable_of_bound' (P := P) (hpred i) (hbdd i)
  obtain ⟨N₀, ρ₀, b₀, hρ_mono, hρ0, hρT, hb_meas, hb_bdd, herr⟩ :=
    exists_commonGrid_simpleHolding_bound' (P := P) hK hpred hbdd T
  have hsh_bdd (m : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) :
      |simpleHolding (ρ₀ m) (N₀ m) (b₀ m i) u ω| ≤ K := by
    by_cases hex : ∃ j < N₀ m, u ∈ Set.Ioc (ρ₀ m j) (ρ₀ m (j + 1))
    · obtain ⟨j, hj, hmem⟩ := hex
      rw [simpleHolding_of_mem_Ioc ((hρ_mono m).monotoneOn _) hj hmem]; exact hb_bdd m i j ω hj
    · push Not at hex
      have h0 : simpleHolding (ρ₀ m) (N₀ m) (b₀ m i) u ω = 0 := by
        rw [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
      rw [h0, abs_zero]; exact hK
  have hconv (p : Bool × ι) : TendstoInMeasure P
      (fun m ω ↦ if p.1 then simpleGains (ρ₀ m) (N₀ m) (b₀ m p.2) (B p.2) T ω else
        itoQuadVar (simpleHolding (ρ₀ m) (N₀ m) (b₀ m p.2)) T ω) atTop
      (fun ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H p.2) T ω else
        itoQuadVar (H p.2) T ω) := by
    rcases p with ⟨false | true, i⟩
    · exact tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (brownianIntegrable_of_bound' (P := P)
          (isStronglyPredictable_simpleHolding (hb_meas m i)) (hsh_bdd m i)).memLp_timeMeasure T)
        ((hbi i).memLp_timeMeasure T) (herr i)
    · exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (OfNat.ofNat_ne_zero 2)
        (((hB.coord_isFilteredPreBrownianReal i).isBrownianItoIntegral_itoIntegral
          (hc i) (hbi i)).tendsto_simpleGains T N₀ ρ₀ (fun m ↦ b₀ m i)
            (fun m ↦ (hρ_mono m).monotoneOn _) (fun m j hj ↦ hb_meas m i j hj)
            (fun m j hj ↦ MemLp.of_bound ((hb_meas m i j hj).mono (ℱ.le _)).aestronglyMeasurable K
              (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m i j ω hj)) (herr i))
  obtain ⟨φ, -, hsub⟩ := exists_subseq_forall_tendsto_ae (Finset.univ : Finset (Bool × ι))
    fun p _ ↦ hconv p
  have hG_eq (m : ℕ) (ω : Ω) : (∑ i : ι, simpleGains (ρ₀ m) (N₀ m) (b₀ m i) (B i) T ω) =
      ∑ j ∈ Finset.range (N₀ m), ∑ i : ι, b₀ m i j ω * (B i (ρ₀ m (j + 1)) ω - B i (ρ₀ m j) ω) := by
    simp only [simpleGains_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [min_eq_left (hρT m ▸ hρ_mono m (Nat.succ_le_of_lt hj')),
      min_eq_left (hρT m ▸ hρ_mono m hj'.le)]
  have hQ_eq (m : ℕ) (ω : Ω) :
      (∑ i : ι, itoQuadVar (simpleHolding (ρ₀ m) (N₀ m) (b₀ m i)) T ω) =
      ∑ j ∈ Finset.range (N₀ m), ∑ i : ι, (b₀ m i j ω) ^ 2 * ((ρ₀ m (j + 1) : ℝ) - ρ₀ m j) := by
    have hQi (i : ι) : itoQuadVar (simpleHolding (ρ₀ m) (N₀ m) (b₀ m i)) T ω =
        ∑ j ∈ Finset.range (N₀ m), (b₀ m i j ω) ^ 2 * ((ρ₀ m (j + 1) : ℝ) - ρ₀ m j) := by
      rw [itoQuadVar_apply, nnvolume_def,
        setIntegral_sq_simpleHolding ((hρ_mono m).monotoneOn _) (b₀ m i) T ω]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [min_eq_left (NNReal.coe_le_coe.mpr (hρT m ▸ hρ_mono m (Nat.succ_le_of_lt hj'))),
        min_eq_left (NNReal.coe_le_coe.mpr (hρT m ▸ hρ_mono m hj'.le))]
    simp_rw [hQi]; exact Finset.sum_comm
  refine ⟨fun m ↦ N₀ (φ m), fun m ↦ ρ₀ (φ m), fun m ↦ b₀ (φ m),
    fun m ↦ hρ_mono (φ m), fun m ↦ hρ0 (φ m), fun m ↦ hρT (φ m),
    fun m ↦ hb_meas (φ m), fun m ↦ hb_bdd (φ m), fun m ω ↦ ?_,
    (ae_all_iff.mpr fun i ↦ hsub (true, i) (Finset.mem_univ _)).mono fun ω hω ↦ by
      rw [indepMultiIto_apply]; simp_rw [← hG_eq]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ hω i,
    (ae_all_iff.mpr fun i ↦ hsub (false, i) (Finset.mem_univ _)).mono fun ω hω ↦ by
      rw [multiItoQuadVar_apply]; simp_rw [← hQ_eq]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ hω i⟩
  calc ∑ j ∈ Finset.range (N₀ (φ m)), ∑ i : ι,
        (b₀ (φ m) i j ω) ^ 2 * ((ρ₀ (φ m) (j + 1) : ℝ) - ρ₀ (φ m) j)
      ≤ ∑ j ∈ Finset.range (N₀ (φ m)), ∑ _i : ι,
          K ^ 2 * ((ρ₀ (φ m) (j + 1) : ℝ) - ρ₀ (φ m) j) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr ((hb_bdd (φ m) i j ω (Finset.mem_range.mp hj)).trans (le_abs_self K)))
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hρ_mono (φ m) (Nat.le_succ j))))
    _ = (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_range_sub (fun j ↦ (ρ₀ (φ m) j : ℝ)), hρT (φ m), hρ0 (φ m),
          NNReal.coe_zero, sub_zero, mul_assoc]

/-- Clamping a `BrownianIntegrable` family along a subsequence so both `indepMultiIto` and
`multiItoQuadVar` converge almost everywhere simultaneously. -/
private lemma exists_clamp_tendsto_ae [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    ∃ φ : ℕ → ℕ,
      let Hc (m : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ :=
        max (-(φ m : ℝ)) (min (φ m : ℝ) (H i u ω))
      (∀ m i, IsStronglyPredictable ℱ (Hc m i)) ∧
      (∀ m i u ω, |Hc m i u ω| ≤ (φ m : ℝ) ∧ |Hc m i u ω| ≤ |H i u ω|) ∧
      (∀ m i, BrownianIntegrable ℱ P (Hc m i)) ∧
      (∀ m, ∀ᵐ ω ∂P, multiItoQuadVar (Hc m) T ω ≤ multiItoQuadVar H T ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ indepMultiIto hB (Hc m) T ω) atTop
        (𝓝 (indepMultiIto hB H T ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ multiItoQuadVar (Hc m) T ω) atTop
        (𝓝 (multiItoQuadVar H T ω))) := by
  have := hB.isProbabilityMeasure
  let H₀ (k : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := max (-(k : ℝ)) (min (k : ℝ) (H i u ω))
  have hcl (i : ι) := clamp_brownianIntegrable_tendsto_L2 (hH i) T
  have hconv (p : Bool × ι) : TendstoInMeasure P
      (fun k ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H₀ k p.2) T ω
        else itoQuadVar (H₀ k p.2) T ω) atTop
      (fun ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H p.2) T ω else
        itoQuadVar (H p.2) T ω) := by
    rcases p with ⟨false | true, i⟩
    · exact tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun k ↦ ((hcl i).2.2.1 k).memLp_timeMeasure T) ((hH i).memLp_timeMeasure T) (hcl i).2.2.2
    · refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (OfNat.ofNat_ne_zero 2)
        ((hcl i).2.2.2.congr fun k ↦ ?_)
      change eLpNorm (Function.uncurry (H₀ k i - H i)) 2 _ = _
      rw [← (hB.coord_isFilteredPreBrownianReal i).eLpNorm_itoIntegral_eq (hc i)
        (((hcl i).2.2.1 k).sub (hH i)) T]
      exact eLpNorm_congr_ae (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist (hc i)
        ((hcl i).2.2.1 k) (hH i)).ae_eq_eval T)
  obtain ⟨φ, -, hsub⟩ := exists_subseq_forall_tendsto_ae (Finset.univ : Finset (Bool × ι))
    fun p _ ↦ hconv p
  refine ⟨φ, fun m i ↦ (hcl i).1 (φ m), fun m i u ω ↦ (hcl i).2.1 (φ m) u ω,
    fun m i ↦ (hcl i).2.2.1 (φ m), fun m ↦ ?_,
    (ae_all_iff.mpr fun i ↦ hsub (true, i) (Finset.mem_univ _)).mono fun ω hω ↦ by
      simp_rw [indepMultiIto_apply]; exact tendsto_finsetSum Finset.univ fun i _ ↦ hω i,
    (ae_all_iff.mpr fun i ↦ hsub (false, i) (Finset.mem_univ _)).mono fun ω hω ↦ by
      simp_rw [multiItoQuadVar_apply]; exact tendsto_finsetSum Finset.univ fun i _ ↦ hω i⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hH i).locallyBrownianIntegrable.ae_integrableOn_sq]
    with ω hsq
  simp only [multiItoQuadVar_apply, itoQuadVar_apply]
  refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on ((hsq i T).mono'
    (((((hcl i).1 (φ m)).pow 2).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun r ↦ by
      change ‖(H₀ (φ m) i r ω) ^ 2‖ ≤ (H i r ω) ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq.mpr ((hcl i).2.1 (φ m) r ω).2))
    (hsq i T) measurableSet_Ioc fun r _ ↦ sq_le_sq.mpr ((hcl i).2.1 (φ m) r ω).2

/-- One-step conditional-expectation reduction for a `ℱ s`-measurable state coupled with an
independent multi-Brownian increment over `[s, t]`. -/
private lemma integral_step_of_indep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {M : Ω → E} {θ : ι → Ω → ℝ} (hM : Measurable[ℱ s] M) (hθ : ∀ i, Measurable[ℱ s] (θ i))
    {f : (E × (ι → ℝ)) × (ι → ℝ) → E} (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f ((M ω, fun i ↦ θ i ω), fun i ↦ B i t ω - B i s ω)) P)
    (hinner : ∀ (x : E) (c : ι → ℝ),
      ∫ ω, f ((x, c), fun i ↦ B i t ω - B i s ω) ∂P = x) :
    ∫ ω, f ((M ω, fun i ↦ θ i ω), fun i ↦ B i t ω - B i s ω) ∂P = ∫ ω, M ω ∂P := by
  have := hB.isProbabilityMeasure
  let ΔB : Ω → ι → ℝ := fun ω i ↦ B i t ω - B i s ω
  have hΔB_m : Measurable ΔB := Measurable.of_eval fun i ↦
    (((hB.coord_isFilteredPreBrownianReal i).adapted t).mono (ℱ.le _) le_rfl).sub
      (((hB.coord_isFilteredPreBrownianReal i).adapted s).mono (ℱ.le _) le_rfl)
  have hθm : Measurable[ℱ s] (fun ω i ↦ θ i ω) := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro i; rw [MeasurableSpace.comap_comp]; exact (hθ i).comap_le
  have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) (hM.prodMk hθm) hΔB_m
    (hB.2.2.2 hst).2 hf hint
  calc ∫ ω, f ((M ω, fun i ↦ θ i ω), ΔB ω) ∂P
      = ∫ ω, P[fun ω' ↦ f ((M ω', fun i ↦ θ i ω'), ΔB ω') | ℱ s] ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, ∫ y, f ((M ω, fun i ↦ θ i ω), y) ∂(P.map ΔB) ∂P := integral_congr_ae hce
    _ = ∫ ω, M ω ∂P := integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [integral_map (f := fun y ↦ f ((M ω, fun i ↦ θ i ω), y)) hΔB_m.aemeasurable
          (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
        exact hinner _ _)

end SharedHelpers

/-! ### Multidimensional Real Doléans–Dade Exponential Supermartingale and Self-Normalized Tails -/

namespace IsFilteredIndepPreBrownian

section RealExponential

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- Multi-Brownian real grid exponential density on a monotone grid `τ` with heights `θ`. -/
private def multiGridExp (τ : ℕ → ℝ≥0) (θ : ι → ℕ → Ω → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ j ∈ Finset.range n, ∑ i : ι,
    (θ i j ω * (B i (τ (j + 1)) ω - B i (τ j) ω) -
      θ i j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2))

/-- Every multi-Brownian real grid exponential with bounded left-measurable heights is integrable
with integral `1`. -/
private lemma integral_multiGridExp_eq_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {θ : ι → ℕ → Ω → ℝ} {K : ℝ}
    (hθ : ∀ i j, Measurable[ℱ (τ j)] (θ i j)) (hK : ∀ i j ω, |θ i j ω| ≤ K) (n : ℕ) :
    Integrable (multiGridExp τ θ B n) P ∧ ∫ ω, multiGridExp τ θ B n ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hmeas (m : ℕ) : Measurable[ℱ (τ m)] (multiGridExp τ θ B m) :=
    Measurable.exp (Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ by
      have hjlt : j < m := Finset.mem_range.mp hj
      have hθj := (hθ i j).mono (ℱ.mono (hτ hjlt.le)) le_rfl
      have h1 := ((hB.coord_isFilteredPreBrownianReal i).adapted (τ (j + 1))).mono
        (ℱ.mono (hτ hjlt)) le_rfl
      have h0 := ((hB.coord_isFilteredPreBrownianReal i).adapted (τ j)).mono
        (ℱ.mono (hτ hjlt.le)) le_rfl
      exact (hθj.mul (h1.sub h0)).sub (((hθj.pow_const 2).mul_const _).div_const 2))
  induction n with
  | zero =>
    rw [show multiGridExp τ θ B 0 = fun _ ↦ 1 from by ext; simp [multiGridExp]]
    exact ⟨integrable_const 1, by simp⟩
  | succ m ih =>
    have hstep : τ m ≤ τ (m + 1) := hτ (Nat.le_succ m)
    let d : ℝ := (τ (m + 1) : ℝ) - τ m
    have hd : 0 ≤ d := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hstep)
    let ΔB : Ω → ι → ℝ := fun ω i ↦ B i (τ (m + 1)) ω - B i (τ m) ω
    let f : (ℝ × (ι → ℝ)) × (ι → ℝ) → ℝ := fun z ↦
      z.1.1 * Real.exp (∑ i : ι, (z.1.2 i * z.2 i - z.1.2 i ^ 2 * d / 2))
    have hf_sm : StronglyMeasurable f :=
      ((continuous_fst.comp continuous_fst).mul (Real.continuous_exp.comp
        (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst) |>.mul
            ((continuous_apply i).comp continuous_snd)).sub
          ((((continuous_apply i).comp (continuous_snd.comp continuous_fst)).pow 2).mul
            continuous_const |>.div_const 2)))).stronglyMeasurable
    have hrew : multiGridExp τ θ B (m + 1) =
        fun ω ↦ f ((multiGridExp τ θ B m ω, fun i ↦ θ i m ω), ΔB ω) := by
      ext ω; simp only [multiGridExp, Finset.sum_range_succ, Real.exp_add, f, ΔB, d]
    have hprod_int : Integrable (fun ω ↦ ∏ i : ι, Real.exp (K * |ΔB ω i|)) P := by
      have hind_exp : iIndepFun (fun i ω ↦ Real.exp (K * |ΔB ω i|)) P :=
        (hB.2.2.2 hstep).1.comp (fun _ x ↦ Real.exp (K * |x|))
          fun _ ↦ (measurable_const.mul continuous_abs.measurable).exp
      have hint_i (i : ι) : Integrable (fun ω ↦ Real.exp (K * |ΔB ω i|)) P :=
        have hlaw := (hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hstep
        integrable_exp_mul_abs (hlaw.integrable_comp (integrable_exp_mul_gaussianReal K))
          (hlaw.integrable_comp (integrable_exp_mul_gaussianReal (-K)))
      have hsub (s : Finset ι) : Integrable (fun ω ↦ ∏ i ∈ s, Real.exp (K * |ΔB ω i|)) P := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          simp_rw [Finset.prod_insert ha]
          have hpf : (∏ j ∈ s, fun ω ↦ Real.exp (K * |ΔB ω j|)) =
              fun ω ↦ ∏ i ∈ s, Real.exp (K * |ΔB ω i|) := by ext ω; simp [Finset.prod_apply]
          exact (hpf ▸ (iIndepFun.indepFun_finsetProd_of_notMem₀ hind_exp
            (fun i ↦ (hint_i i).aemeasurable) ha).symm).integrable_mul (hint_i a) ihs
      exact hsub Finset.univ
    have hint_next :
        Integrable (fun ω ↦ f ((multiGridExp τ θ B m ω, fun i ↦ θ i m ω), ΔB ω)) P := by
      have hm_g : Measurable (fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (K * |y i|)) :=
        Finset.measurable_prod _ fun i _ ↦ (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp (continuous_apply i)))).measurable
      have h1 : Indep (MeasurableSpace.comap
          ((fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (K * |y i|)) ∘ ΔB) inferInstance) (ℱ (τ m)) P :=
        indep_of_indep_of_le_left (hB.2.2.2 hstep).2
          (by rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hm_g.comap_le)
      have hind_X : IndepFun (multiGridExp τ θ B m)
          (fun ω ↦ ∏ i : ι, Real.exp (K * |ΔB ω i|)) P :=
        (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le_right h1 (hmeas m).comap_le).symm
      refine (hind_X.integrable_mul ih.1 hprod_int).mono'
        ((hrew ▸ (hmeas (m + 1)).mono (ℱ.le _) le_rfl).stronglyMeasurable.aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      have hpos_m : 0 < multiGridExp τ θ B m ω := Real.exp_pos _
      simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos hpos_m,
        abs_of_pos (Real.exp_pos _), Pi.mul_apply, ← Real.exp_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ ?_))
        hpos_m.le
      have h1 : θ i m ω * ΔB ω i ≤ K * |ΔB ω i| := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK i m ω) (abs_nonneg _))
      linarith [show 0 ≤ θ i m ω ^ 2 * d / 2 by positivity]
    rw [hrew]; refine ⟨hint_next, (integral_step_of_indep hB hstep (hmeas m) (fun i ↦ hθ i m)
      hf_sm hint_next fun x c ↦ ?_).trans ih.2⟩
    have hsplit : (fun ω ↦ f ((x, c), ΔB ω)) = fun ω ↦
        (x * Real.exp (-(∑ i : ι, c i ^ 2 * d / 2))) * Real.exp (∑ i : ι, c i * ΔB ω i) := by
      ext ω; simp only [f, Finset.sum_sub_distrib, Real.exp_sub, mul_assoc, div_eq_mul_inv,
        Real.exp_neg]; ring
    rw [hsplit, integral_const_mul]
    have hlaw := hasLaw_sum_mul_sub hB hstep c
    have h1 := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ))
      (v := NNReal.mk (∑ i : ι, c i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) *
        (τ (m + 1) - τ m))) 1
    simp only [mgf, one_mul, zero_add, one_pow, mul_one] at h1
    have hmgf : ∫ ω, Real.exp (∑ i : ι, c i * ΔB ω i) ∂P =
        Real.exp (∑ i : ι, c i ^ 2 * d / 2) := by
      rw [(integral_map hlaw.aemeasurable Real.continuous_exp.aestronglyMeasurable).symm,
        hlaw.map_eq, h1]
      congr 1; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hstep, d,
        ← Finset.sum_mul, ← Finset.sum_div]
    rw [hmgf, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Real exponential supermartingale bound for uniformly bounded strongly predictable integrands. -/
private lemma lintegral_exp_indepMultiIto_of_bdd_le_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {K : ℝ} (hK : 0 ≤ K) (hpred : ∀ i, IsStronglyPredictable ℱ (H i))
    (hbdd : ∀ i u ω, |H i u ω| ≤ K) (lam : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * indepMultiIto hB H T ω -
      lam ^ 2 / 2 * multiItoQuadVar H T ω)) ∂P ≤ 1 := by
  have := hB.isProbabilityMeasure
  obtain ⟨N, ρ, b, hρ_mono, -, -, hb_meas, hb_bdd, -, hG_ae, hQ_ae⟩ :=
    exists_commonGrid_tendsto_ae hB hc hK hpred hbdd T
  let E (m : ℕ) (ω : Ω) : ℝ :=
    multiGridExp (ρ m) (fun i j ω' ↦ if j < N m then lam * b m i j ω' else 0) B (N m) ω
  have hE_int (m : ℕ) : Integrable (E m) P ∧ ∫ ω, E m ω ∂P = 1 :=
    integral_multiGridExp_eq_one hB (hρ_mono m) (K := |lam| * K)
      (fun i j ↦ by split_ifs with hj
                    · exact (hb_meas m i j hj).measurable.const_mul lam
                    · exact measurable_const)
      (fun i j ω ↦ by split_ifs with hj
                      · rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left (hb_bdd m i j ω hj) (abs_nonneg _)
                      · rw [abs_zero]; positivity) (N m)
  have hliminf : (fun ω ↦ ENNReal.ofReal (Real.exp (lam * indepMultiIto hB H T ω -
        lam ^ 2 / 2 * multiItoQuadVar H T ω))) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun m ↦ ENNReal.ofReal (E m ω)) atTop := by
    filter_upwards [hG_ae, hQ_ae] with ω hGω hQω
    refine ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((hGω.const_mul lam).sub (hQω.const_mul (lam ^ 2 / 2))))).congr fun m ↦ ?_).liminf_eq.symm
    dsimp only [Function.comp_def, E, multiGridExp]; congr 2
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [lintegral_congr_ae hliminf]
  refine (lintegral_liminf_le' fun m ↦
    (hE_int m).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
  have hconst (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (E m ω) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hE_int m).1
      (.of_forall fun _ ↦ (Real.exp_pos _).le), (hE_int m).2, ENNReal.ofReal_one]
  simp_rw [hconst, Filter.liminf_const]; exact le_rfl

/-- Real exponential supermartingale bound for any `BrownianIntegrable` family via clamping. -/
private lemma lintegral_exp_indepMultiIto_le_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (lam : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * indepMultiIto hB H T ω -
      lam ^ 2 / 2 * multiItoQuadVar H T ω)) ∂P ≤ 1 := by
  have := hB.isProbabilityMeasure
  obtain ⟨φ, hHc_pred, hHc_abs, hHc_bi, -, hM_ae, hQ_ae⟩ := exists_clamp_tendsto_ae hB hc hH T
  let Hc (m : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := max (-(φ m : ℝ)) (min (φ m : ℝ) (H i u ω))
  have hliminf : (fun ω ↦ ENNReal.ofReal (Real.exp (lam * indepMultiIto hB H T ω -
        lam ^ 2 / 2 * multiItoQuadVar H T ω))) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun m ↦ ENNReal.ofReal (Real.exp (lam * indepMultiIto hB
        (Hc m) T ω - lam ^ 2 / 2 * multiItoQuadVar (Hc m) T ω))) atTop := by
    filter_upwards [hM_ae, hQ_ae] with ω hMω hQω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((hMω.const_mul lam).sub (hQω.const_mul (lam ^ 2 / 2))))).liminf_eq.symm
  rw [lintegral_congr_ae hliminf]
  refine (lintegral_liminf_le' fun m ↦ ?_).trans ?_
  · have hmM := ((hB.isStronglyPredictable_indepMultiIto hc (hHc_bi m)).stronglyAdapted T
      |>.mono (ℱ.le T)).measurable
    have hmQ := ((isStronglyPredictable_multiItoQuadVar (hHc_pred m)).stronglyAdapted T
      |>.mono (ℱ.le T)).measurable
    exact (((hmM.const_mul lam).sub (hmQ.const_mul _)).exp.ennreal_ofReal).aemeasurable
  · refine (Filter.liminf_le_liminf (.of_forall fun m ↦
      lintegral_exp_indepMultiIto_of_bdd_le_one hB hc (Nat.cast_nonneg (φ m))
        (hHc_pred m) (fun i u ω ↦ (hHc_abs m i u ω).1) lam T)).trans_eq (Filter.liminf_const 1)

/-- **Multidimensional Doléans–Dade real exponential supermartingale bound (`lintegral` form)**:
for any locally Brownian-integrable family `H`, real parameter `lam`, and horizon `T : ℝ≥0`,
`∫⁻ ω, ENNReal.ofReal (Real.exp (lam * M_T ω - lam^2 / 2 * ⟨M⟩_T ω)) ∂P ≤ 1`. -/
theorem lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (lam : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * multiLocalItoIntegral hB H T ω -
      lam ^ 2 / 2 * multiItoQuadVar H T ω)) ∂P ≤ 1 := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨σ, hσ_loc, -, -, hσ_bi⟩ := exists_common_localizingSequence hH
  let Hσ (n : ℕ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    if (t : WithTop ℝ≥0) ≤ σ n ω then H i t ω else 0
  have hliminf : (fun ω ↦ ENNReal.ofReal (Real.exp (lam * multiLocalItoIntegral hB H T ω -
        lam ^ 2 / 2 * multiItoQuadVar H T ω))) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (Real.exp
        (lam * indepMultiIto hB (Hσ n) T ω -
          lam ^ 2 / 2 * multiItoQuadVar (Hσ n) T ω))) atTop := by
    filter_upwards [hσ_loc.tendsto_top, ae_all_iff.mpr fun n ↦
        (hB.stoppedProcess_multiLocalItoIntegral_indist hc hH
          (hσ_loc.isStoppingTime n)).ae_eq_eval T,
      ae_all_iff.mpr fun n ↦ (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc
        (hσ_bi n)).ae_eq_eval T,
      ae_all_iff.mpr fun n ↦ (stoppedProcess_multiItoQuadVar_indist hH (σ n)).ae_eq_eval T]
      with ω htop hstopM hlocM hstopQ
    refine (tendsto_const_nhds.congr' (((tendsto_order.mp htop).1 (T : WithTop ℝ≥0)
      (WithTop.coe_lt_top T)).mono fun n hn ↦ ?_)).liminf_eq.symm
    have hM := hstopM n; rw [stoppedProcess_eq_of_le hn.le] at hM
    have hQ := hstopQ n; rw [stoppedProcess_eq_of_le hn.le] at hQ
    rw [hM.trans (hlocM n), hQ]
  rw [lintegral_congr_ae hliminf]
  refine (lintegral_liminf_le' fun n ↦ ?_).trans ((Filter.liminf_le_liminf (.of_forall fun n ↦
    lintegral_exp_indepMultiIto_le_one hB hc (hσ_bi n) lam T)).trans_eq (Filter.liminf_const 1))
  have hmM := ((hB.isStronglyPredictable_indepMultiIto hc (hσ_bi n)).stronglyAdapted T
    |>.mono (ℱ.le T)).measurable
  have hmQ := ((isStronglyPredictable_multiItoQuadVar fun i ↦
    (hσ_bi n i).isStronglyPredictable).stronglyAdapted T |>.mono (ℱ.le T)).measurable
  exact (((hmM.const_mul lam).sub (hmQ.const_mul _)).exp.ennreal_ofReal).aemeasurable

/-- **Multidimensional Doléans–Dade real exponential supermartingale bound (Bochner form)**:
`exp (lam * multiLocalItoIntegral hB H T - lam^2 / 2 * multiItoQuadVar H T)` is `P`-integrable with
expectation at most `1`. -/
theorem integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (lam : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (lam * multiLocalItoIntegral hB H T ω -
      lam ^ 2 / 2 * multiItoQuadVar H T ω)) P ∧
      ∫ ω, Real.exp (lam * multiLocalItoIntegral hB H T ω -
        lam ^ 2 / 2 * multiItoQuadVar H T ω) ∂P ≤ 1 := by
  have hlint := hB.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH lam T
  have hmM := ((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted T
    |>.mono (ℱ.le T)).measurable
  have hmQ := ((isStronglyPredictable_multiItoQuadVar fun i ↦
    (hH i).isStronglyPredictable).stronglyAdapted T |>.mono (ℱ.le T)).measurable
  have hint : Integrable (fun ω ↦ Real.exp (lam * multiLocalItoIntegral hB H T ω -
      lam ^ 2 / 2 * multiItoQuadVar H T ω)) P :=
    ⟨(((hmM.const_mul lam).sub (hmQ.const_mul _)).exp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (hlint.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]

/-- **Self-normalized tail inequality (`≤` form)** for multidimensional local Itô integrals:
for `0 ≤ η`, `0 ≤ r`, and any `L : ℝ`,
`P {ω | η * r * ⟨M⟩_T ω ≤ |M_T ω|} ≤ P {ω | r^2 * ⟨M⟩_T ω < L} + 2 exp (-(η^2 * L / 2))`. -/
theorem measure_abs_multiLocalItoIntegral_ge_le (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hr : 0 ≤ r) :
    P {ω | η * r * multiItoQuadVar H T ω ≤ |multiLocalItoIntegral hB H T ω|} ≤
      P {ω | r ^ 2 * multiItoQuadVar H T ω < L} +
        ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * L / 2))) := by
  have hside (s : ℝ) (hs : |s| = 1) :
      P {ω | η * r * multiItoQuadVar H T ω ≤ s * multiLocalItoIntegral hB H T ω ∧
        L ≤ r ^ 2 * multiItoQuadVar H T ω} ≤ ENNReal.ofReal (Real.exp (-(η ^ 2 * L / 2))) := by
    let lam : ℝ := s * (η * r)
    have hlam_sq : lam ^ 2 = η ^ 2 * r ^ 2 := by
      dsimp only [lam]; rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul, mul_pow]
    have hlint := hB.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH lam T
    have hmeas := (hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH lam T).1
      |>.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hsub : {ω | η * r * multiItoQuadVar H T ω ≤ s * multiLocalItoIntegral hB H T ω ∧
          L ≤ r ^ 2 * multiItoQuadVar H T ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (η ^ 2 * L / 2)) ≤
          ENNReal.ofReal (Real.exp (lam * multiLocalItoIntegral hB H T ω -
            lam ^ 2 / 2 * multiItoQuadVar H T ω))} := fun ω ⟨h1, h2⟩ ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        have h1' := (mul_le_mul_of_nonneg_left h1 (mul_nonneg hη hr)).trans_eq
          (by dsimp only [lam]; ring :
            (η * r) * (s * multiLocalItoIntegral hB H T ω) = lam * multiLocalItoIntegral hB H T ω)
        have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ η ^ 2 / 2)
        rw [hlam_sq]; linarith))
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ENNReal.le_inv_iff_mul_le,
      mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans ((mul_meas_ge_le_lintegral₀ hmeas _).trans
      hlint)
  have hunion : {ω | η * r * multiItoQuadVar H T ω ≤ |multiLocalItoIntegral hB H T ω|} ⊆
      {ω | r ^ 2 * multiItoQuadVar H T ω < L} ∪
      ({ω | η * r * multiItoQuadVar H T ω ≤ (1 : ℝ) * multiLocalItoIntegral hB H T ω ∧
          L ≤ r ^ 2 * multiItoQuadVar H T ω} ∪
       {ω | η * r * multiItoQuadVar H T ω ≤ (-1 : ℝ) * multiLocalItoIntegral hB H T ω ∧
          L ≤ r ^ 2 * multiItoQuadVar H T ω}) := fun ω hω ↦ by
    simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hL : r ^ 2 * multiItoQuadVar H T ω < L
    · exact Or.inl hL
    · rcases le_abs.mp hω with hpos | hneg
      · exact Or.inr (Or.inl ⟨by simpa using hpos, le_of_not_gt hL⟩)
      · exact Or.inr (Or.inr ⟨by simpa using hneg, le_of_not_gt hL⟩)
  refine (((measure_mono hunion).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    (measure_union_le _ _)))).trans (add_le_add le_rfl (add_le_add (hside 1 (by simp))
      (hside (-1) (by simp))))).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

/-- **Self-normalized tail inequality (`<` form)** for multidimensional local Itô integrals:
for `0 ≤ η`, `0 ≤ r`, and any `L : ℝ`,
`P {ω | η * r * ⟨M⟩_T ω < |M_T ω|} ≤ P {ω | r^2 * ⟨M⟩_T ω < L} + 2 exp (-(η^2 * L / 2))`. -/
theorem measure_abs_multiLocalItoIntegral_gt_le (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hr : 0 ≤ r) :
    P {ω | η * r * multiItoQuadVar H T ω < |multiLocalItoIntegral hB H T ω|} ≤
      P {ω | r ^ 2 * multiItoQuadVar H T ω < L} +
        ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * L / 2))) :=
  (measure_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (hB.measure_abs_multiLocalItoIntegral_ge_le hc hH T L hη hr)

end RealExponential

/-! ### Complex Exponential Martingale Identity and Continuous-Time Local-Martingale CLT -/

section ComplexExponential

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- Multi-Brownian complex grid exponential on a monotone grid `τ` with real heights `θ`. -/
private def multiComplexGridExp (τ : ℕ → ℝ≥0) (θ : ι → ℕ → Ω → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (∑ j ∈ Finset.range n, ∑ i : ι,
    (Complex.I * (θ i j ω : ℂ) * ((B i (τ (j + 1)) ω - B i (τ j) ω : ℝ) : ℂ) +
      ((θ i j ω : ℂ) ^ 2 * (((τ (j + 1) : ℝ) - τ j : ℝ) : ℂ) / 2)))

/-- Every multi-Brownian complex grid exponential with bounded left-measurable real heights is
integrable with expectation `1`. -/
private lemma integral_multiComplexGridExp_eq_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {θ : ι → ℕ → Ω → ℝ} {K : ℝ}
    (hθ : ∀ i j, Measurable[ℱ (τ j)] (θ i j)) (hK : ∀ i j ω, |θ i j ω| ≤ K) (n : ℕ) :
    Integrable (multiComplexGridExp τ θ B n) P ∧
      ∫ ω, multiComplexGridExp τ θ B n ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hmeas (m : ℕ) : Measurable[ℱ (τ m)] (multiComplexGridExp τ θ B m) :=
    Complex.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ by
        have hjlt : j < m := Finset.mem_range.mp hj
        have hθj := Complex.continuous_ofReal.measurable.comp
          ((hθ i j).mono (ℱ.mono (hτ hjlt.le)) le_rfl)
        have h1 := ((hB.coord_isFilteredPreBrownianReal i).adapted (τ (j + 1))).mono
          (ℱ.mono (hτ hjlt)) le_rfl
        have h0 := ((hB.coord_isFilteredPreBrownianReal i).adapted (τ j)).mono
          (ℱ.mono (hτ hjlt.le)) le_rfl
        exact ((measurable_const.mul hθj).mul (Complex.continuous_ofReal.measurable.comp
          (h1.sub h0))).add (((hθj.pow_const 2).mul_const _).div_const 2))
  have hint (m : ℕ) : Integrable (multiComplexGridExp τ θ B m) P :=
    Integrable.of_bound ((hmeas m).mono (ℱ.le _) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (τ m : ℝ) / 2)) (.of_forall fun ω ↦ by
        rw [multiComplexGridExp, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre : (∑ j ∈ Finset.range m, ∑ i : ι,
            (Complex.I * (θ i j ω : ℂ) * ((B i (τ (j + 1)) ω - B i (τ j) ω : ℝ) : ℂ) +
              ((θ i j ω : ℂ) ^ 2 * (((τ (j + 1) : ℝ) - τ j : ℝ) : ℂ) / 2))).re =
            ∑ j ∈ Finset.range m, ∑ i : ι, θ i j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2 := by
          simp only [Complex.re_sum, Complex.add_re]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : (Complex.I * (θ i j ω : ℂ) *
              ((B i (τ (j + 1)) ω - B i (τ j) ω : ℝ) : ℂ)).re = 0 := by simp [mul_assoc]
          have h2 : ((θ i j ω : ℂ) ^ 2 * (((τ (j + 1) : ℝ) - τ j : ℝ) : ℂ) / 2).re =
              θ i j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2 := by norm_cast
          rw [h1, zero_add, h2]
        rw [hre]
        calc ∑ j ∈ Finset.range m, ∑ i : ι, θ i j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2
            ≤ ∑ j ∈ Finset.range m, ∑ _i : ι, K ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2 :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hK i j ω).trans (le_abs_self K)))
                  (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ j))))) (by positivity)
          _ = (Fintype.card ι : ℝ) * K ^ 2 * ((τ m : ℝ) - τ 0) / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div,
                ← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (τ j : ℝ)) m]; ring
          _ ≤ (Fintype.card ι : ℝ) * K ^ 2 * (τ m : ℝ) / 2 := by
              nlinarith [(τ 0).coe_nonneg, show 0 ≤ (Fintype.card ι : ℝ) * K ^ 2 by positivity])
  refine ⟨hint n, ?_⟩
  induction n with
  | zero =>
    rw [show multiComplexGridExp τ θ B 0 = fun _ ↦ 1 from by ext; simp [multiComplexGridExp]]; simp
  | succ m ih =>
    have hstep : τ m ≤ τ (m + 1) := hτ (Nat.le_succ m)
    let d : ℝ := (τ (m + 1) : ℝ) - τ m
    let ΔB : Ω → ι → ℝ := fun ω i ↦ B i (τ (m + 1)) ω - B i (τ m) ω
    let f : (ℂ × (ι → ℝ)) × (ι → ℝ) → ℂ := fun z ↦
      z.1.1 * Complex.exp (∑ i : ι,
        (Complex.I * (z.1.2 i : ℂ) * (z.2 i : ℂ) + (z.1.2 i : ℂ) ^ 2 * (d : ℂ) / 2))
    have hf_sm : StronglyMeasurable f :=
      ((continuous_fst.comp continuous_fst).mul (Complex.continuous_exp.comp
        (continuous_finsetSum _ fun i _ ↦
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).mul
            (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd))).add
          ((((Complex.continuous_ofReal.comp
            ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).pow 2).mul
            continuous_const).div_const 2)))).stronglyMeasurable
    have hrew : multiComplexGridExp τ θ B (m + 1) =
        fun ω ↦ f ((multiComplexGridExp τ θ B m ω, fun i ↦ θ i m ω), ΔB ω) := by
      ext ω; simp only [multiComplexGridExp, Finset.sum_range_succ, Complex.exp_add, f, ΔB, d]
    rw [hrew]
    refine (integral_step_of_indep hB hstep (hmeas m) (fun i ↦ hθ i m) hf_sm
      (hrew ▸ hint (m + 1)) fun x c ↦ ?_).trans ih
    have hsplit : (fun ω ↦ f ((x, c), ΔB ω)) = fun ω ↦
        (x * Complex.exp (∑ i : ι, (c i : ℂ) ^ 2 * (d : ℂ) / 2)) *
          Complex.exp (((∑ i : ι, c i * ΔB ω i : ℝ) : ℂ) * Complex.I) := by
      ext ω; dsimp only [f]
      have hexp_eq : ∑ i : ι, (Complex.I * (c i : ℂ) * (ΔB ω i : ℂ) +
            (c i : ℂ) ^ 2 * (d : ℂ) / 2) =
          (∑ i : ι, (c i : ℂ) ^ 2 * (d : ℂ) / 2) +
            ((∑ i : ι, c i * ΔB ω i : ℝ) : ℂ) * Complex.I := by
        rw [Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_mul, add_comm]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      rw [hexp_eq, Complex.exp_add]; ring
    rw [hsplit, integral_const_mul]
    have hlaw := hasLaw_sum_mul_sub hB hstep c
    have hcf : ∫ ω, Complex.exp (((∑ i : ι, c i * ΔB ω i : ℝ) : ℂ) * Complex.I) ∂P =
        Complex.exp (-(∑ i : ι, (c i : ℂ) ^ 2 * (d : ℂ) / 2)) := by
      have h1 : ∫ ω, Complex.exp (((∑ i : ι, c i * ΔB ω i : ℝ) : ℂ) * Complex.I) ∂P =
          charFun (P.map fun ω ↦ ∑ i : ι, c i * ΔB ω i) 1 := by
        rw [charFun_apply_real, integral_map (f := fun x : ℝ ↦
            Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I)) hlaw.aemeasurable
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const)).aestronglyMeasurable]
        simp only [Complex.ofReal_one, one_mul]; rfl
      rw [h1, hlaw.map_eq, charFun_gaussianReal]; congr 1
      simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, zero_mul, zero_sub, one_pow,
        NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hstep, d, Complex.ofReal_mul,
        Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcf, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Complex exponential martingale identity for uniformly bounded strongly predictable
integrands. -/
private lemma integral_cexp_indepMultiIto_of_bdd_eq_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {K : ℝ} (hK : 0 ≤ K) (hpred : ∀ i, IsStronglyPredictable ℱ (H i))
    (hbdd : ∀ i u ω, |H i u ω| ≤ K) (T : ℝ≥0) (θ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (indepMultiIto hB H T ω : ℂ) +
      ((θ : ℂ) ^ 2 / 2) * (multiItoQuadVar H T ω : ℂ)) ∂P = 1 := by
  have := hB.isProbabilityMeasure
  obtain ⟨N, ρ, b, hρ_mono, -, -, hb_meas, hb_bdd, hQ_bdd, hG_ae, hQ_ae⟩ :=
    exists_commonGrid_tendsto_ae hB hc hK hpred hbdd T
  let E (m : ℕ) (ω : Ω) : ℂ :=
    multiComplexGridExp (ρ m) (fun i j ω' ↦ if j < N m then θ * b m i j ω' else 0) B (N m) ω
  have hE_int (m : ℕ) : Integrable (E m) P ∧ ∫ ω, E m ω ∂P = 1 :=
    integral_multiComplexGridExp_eq_one hB (hρ_mono m) (K := |θ| * K)
      (fun i j ↦ by split_ifs with hj
                    · exact (hb_meas m i j hj).measurable.const_mul θ
                    · exact measurable_const)
      (fun i j ω ↦ by split_ifs with hj
                      · rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left (hb_bdd m i j ω hj) (abs_nonneg θ)
                      · rw [abs_zero]; positivity) (N m)
  have hE_rew (m : ℕ) (ω : Ω) : E m ω = Complex.exp
      (Complex.I * (θ : ℂ) * ((∑ j ∈ Finset.range (N m), ∑ i : ι,
          b m i j ω * (B i (ρ m (j + 1)) ω - B i (ρ m j) ω) : ℝ) : ℂ) +
        ((θ : ℂ) ^ 2 / 2) * ((∑ j ∈ Finset.range (N m), ∑ i : ι,
          (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) : ℝ) : ℂ)) := by
    dsimp only [E, multiComplexGridExp]; congr 1
    simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let Bnd : ℝ := Real.exp (θ ^ 2 / 2 * ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ)))
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd)
    (fun m ↦ (hE_int m).1.aestronglyMeasurable) (integrable_const Bnd)
    (fun m ↦ .of_forall fun ω ↦ by
      rw [hE_rew m ω, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have h1 : (Complex.I * (θ : ℂ) * ((∑ j ∈ Finset.range (N m), ∑ i : ι,
          b m i j ω * (B i (ρ m (j + 1)) ω - B i (ρ m j) ω) : ℝ) : ℂ)).re = 0 := by simp [mul_assoc]
      have h2 : (((θ : ℂ) ^ 2 / 2) * ((∑ j ∈ Finset.range (N m), ∑ i : ι,
          (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) : ℝ) : ℂ)).re = θ ^ 2 / 2 *
          ∑ j ∈ Finset.range (N m), ∑ i : ι, (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) := by
        norm_cast
      rw [Complex.add_re, h1, zero_add, h2]
      exact mul_le_mul_of_nonneg_left (hQ_bdd m ω) (by positivity))
    (by filter_upwards [hG_ae, hQ_ae] with ω hGω hQω
        exact (Complex.continuous_exp.continuousAt.tendsto.comp
          (((Complex.continuous_ofReal.continuousAt.tendsto.comp hGω).const_mul _).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hQω).const_mul _))).congr
          fun m ↦ (hE_rew m ω).symm)
  exact tendsto_nhds_unique hdom ((funext fun m ↦ (hE_int m).2) ▸ tendsto_const_nhds)

/-- **Multidimensional complex Doléans–Dade exponential martingale identity** under bounded
total quadratic variation: if `multiItoQuadVar H T ≤ M` almost everywhere, then
`Complex.exp (i θ M_T + (θ^2 / 2) ⟨M⟩_T)` is `P`-integrable with expectation `1`. -/
theorem integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {M : ℝ}
    (hQM : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ M) (θ : ℝ) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) *
        (multiLocalItoIntegral hB H T ω : ℂ) +
      ((θ : ℂ) ^ 2 / 2) * (multiItoQuadVar H T ω : ℂ))) P ∧
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (multiLocalItoIntegral hB H T ω : ℂ) +
        ((θ : ℂ) ^ 2 / 2) * (multiItoQuadVar H T ω : ℂ)) ∂P = 1 := by
  classical
  have := hB.isProbabilityMeasure
  let HT (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then H i t ω else 0
  have hHT_loc (i : ι) : LocallyBrownianIntegrable ℱ P (HT i) :=
    (hH i).ite_le (isStoppingTime_const ℱ T)
  have hQ_HT_le (i : ι) (u : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (HT i) u ω ≤ M := by
    filter_upwards [hQM, (hH i).ae_integrableOn_sq] with ω hle hsq
    calc itoQuadVar (HT i) u ω
        ≤ itoQuadVar (H i) T ω := by
          rw [itoQuadVar_apply, itoQuadVar_apply, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          have hint_HT : IntegrableOn (fun s ↦ (HT i s ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
            ((hsq (max u T)).mono_set (Set.Ioc_subset_Ioc_right (le_max_left u T))).mono'
              ((((hHT_loc i).isStronglyPredictable.pow 2).mono
                ℱ.predictable_le_prod).measurable.comp
                (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              (.of_forall fun s ↦ by dsimp only [HT]; split_ifs <;> simp [sq_nonneg])
          refine integral_mono ((integrable_indicator_iff measurableSet_Ioc).mpr hint_HT)
            ((integrable_indicator_iff measurableSet_Ioc).mpr (hsq T)) fun s ↦ ?_
          by_cases hsu : s ∈ Set.Ioc 0 u
          · rw [Set.indicator_of_mem hsu]
            by_cases hsT : s ≤ T
            · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hsu.1, hsT⟩)]
              dsimp only [HT]; rw [ite_eq_left (WithTop.coe_le_coe.mpr hsT)]
            · dsimp only [HT]
              rw [ite_eq_right (mt WithTop.coe_le_coe.mp hsT), zero_pow two_ne_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) s
          · rw [Set.indicator_of_notMem hsu]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) s
      _ ≤ multiItoQuadVar H T ω := by
          rw [multiItoQuadVar_apply]
          exact Finset.single_le_sum (fun j _ ↦ itoQuadVar_nonneg (H j) T ω) (Finset.mem_univ i)
      _ ≤ M := hle
  have hHT_bi (i : ι) : BrownianIntegrable ℱ P (HT i) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hHT_loc i) (hQ_HT_le i)).1
  obtain ⟨φ, hHc_pred, hHc_abs, hHc_bi, hHc_Q_le_HT, hM_ae, hQ_ae⟩ :=
    exists_clamp_tendsto_ae hB hc hHT_bi T
  have hHT_eq_M : multiLocalItoIntegral hB H T =ᵐ[P] indepMultiIto hB HT T := by
    filter_upwards [(hB.stoppedProcess_multiLocalItoIntegral_indist hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval T,
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hHT_bi).ae_eq_eval T] with ω h1 h2
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) le_rfl] at h1; exact h1.trans h2
  have hHT_eq_Q (ω : Ω) : multiItoQuadVar H T ω = multiItoQuadVar HT T ω := by
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [HT]; rw [ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
  let cexpPair (x q : ℝ) : ℂ :=
    Complex.exp (Complex.I * (θ : ℂ) * (x : ℂ) + ((θ : ℂ) ^ 2 / 2) * (q : ℂ))
  have hsm_pair {g q : Ω → ℝ} (hg : StronglyMeasurable g) (hq : StronglyMeasurable q) :
      AEStronglyMeasurable (fun ω ↦ cexpPair (g ω) (q ω)) P :=
    (Complex.continuous_exp.comp_stronglyMeasurable
      (((Complex.continuous_ofReal.comp_stronglyMeasurable hg).const_mul _).add
        ((Complex.continuous_ofReal.comp_stronglyMeasurable hq).const_mul _))).aestronglyMeasurable
  have hnorm_bound {x q : ℝ} (hq : q ≤ M) : ‖cexpPair x q‖ ≤ Real.exp (θ ^ 2 / 2 * M) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have h1 : (Complex.I * (θ : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
    have h2 : (((θ : ℂ) ^ 2 / 2) * (q : ℂ)).re = θ ^ 2 / 2 * q := by norm_cast
    rw [Complex.add_re, h1, zero_add, h2]; exact mul_le_mul_of_nonneg_left hq (by positivity)
  refine ⟨Integrable.of_bound (hsm_pair
    (((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted T).mono (ℱ.le T))
    (((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH i).isStronglyPredictable
      ).stronglyAdapted T).mono (ℱ.le T))) _ (hQM.mono fun _ h ↦ hnorm_bound h),
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (fun _ ↦ Real.exp (θ ^ 2 / 2 * M))
      (fun m ↦ hsm_pair
        (((hB.isStronglyPredictable_indepMultiIto hc (hHc_bi m)).stronglyAdapted T
          ).mono (ℱ.le T))
        (((isStronglyPredictable_multiItoQuadVar (hHc_pred m)).stronglyAdapted T).mono (ℱ.le T)))
      (integrable_const _)
      (fun m ↦ (hHc_Q_le_HT m).mp (hQM.mono fun ω h2 h1 ↦
        hnorm_bound (h1.trans ((hHT_eq_Q ω).symm.le.trans h2))))
      (by filter_upwards [hM_ae, hQ_ae, hHT_eq_M] with ω hMω hQω hMeq
          dsimp only [cexpPair]; rw [hMeq, hHT_eq_Q ω]
          exact Complex.continuous_exp.continuousAt.tendsto.comp
            (((Complex.continuous_ofReal.continuousAt.tendsto.comp hMω).const_mul _).add
              ((Complex.continuous_ofReal.continuousAt.tendsto.comp hQω).const_mul _))))
      ((funext fun m ↦ integral_cexp_indepMultiIto_of_bdd_eq_one hB hc (Nat.cast_nonneg (φ m))
        (hHc_pred m) (fun i u ω ↦ (hHc_abs m i u ω).1) T θ) ▸ tendsto_const_nhds)⟩

end ComplexExponential

end IsFilteredIndepPreBrownian

section LocalMartingaleCLT

/-- Pathwise continuity of `nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h)` in time. -/
private lemma continuous_accumulatedEnergy_cutoff {Ω : Type*} (h : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous (fun t ↦ nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h) t ω) := by
  let E₁ (t : ℝ≥0) : ℝ≥0∞ := nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff h) t ω
  have hcut_le (u : ℝ≥0) : E₁ u ≤ nnvolume.accumulatedEnergy h u ω := by
    simp only [E₁, Measure.accumulatedEnergy_def]; refine lintegral_mono fun s ↦ ?_
    by_cases hs : nnvolume.accumulatedEnergy h s ω < ∞
    · rw [Measure.finiteEnergyCutoff_of_lt_top hs]
    · rw [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (le_of_not_gt hs))]; simp
  refine continuous_iff_continuousAt.mpr fun t ↦ continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp (nnvolume.isLeftContinuous_accumulatedEnergy _ ω t), ?_⟩
  by_cases htop : E₁ t = ∞
  · refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    exact htop.trans (top_le_iff.mp (htop ▸ nnvolume.monotone_accumulatedEnergy _ ω hs)).symm
  · have hdisj {s : ℝ≥0} : Disjoint (Set.Iic t) (Set.Ioc t s) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1
    by_cases hex : ∃ u > t, nnvolume.accumulatedEnergy h u ω < ∞
    · obtain ⟨u, htu, hu_fin⟩ := hex
      have hdom :
          ∫⁻ r, ‖nnvolume.finiteEnergyCutoff h r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Set.Iic u)) ≠ ∞ := by
        have hlt : E₁ u < ∞ := (hcut_le u).trans_lt hu_fin
        dsimp only [E₁] at hlt; rw [Measure.accumulatedEnergy_def] at hlt; exact hlt.ne
      have hsub : Tendsto (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) (𝓝[≥] t) (𝓝 0) := by
        have hcont : Continuous (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) :=
          ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)
        simpa only [tsub_self, ENNReal.coe_zero] using
          (hcont.tendsto t).mono_left nhdsWithin_le_nhds
      have hmeas_zero :
          Tendsto ((nnvolume.restrict (Set.Iic u)) ∘ fun s ↦ Set.Ioc t s) (𝓝[≥] t) (𝓝 0) := by
        refine hsub.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s (hsu : s < u)
        dsimp only [Function.comp_apply]
        rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic, min_eq_left hsu.le,
          nnvolume_Ioc]
      refine ((by simpa using tendsto_const_nhds.add (tendsto_setLIntegral_zero hdom hmeas_zero) :
          Tendsto (fun s ↦ E₁ t + ∫⁻ r in Set.Ioc t s,
            ‖nnvolume.finiteEnergyCutoff h r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Set.Iic u)))
            (𝓝[≥] t) (𝓝 (E₁ t)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htu)]
        with s (hts : t ≤ s) (hsu : s < u)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic, min_eq_left hsu.le,
        ← lintegral_union measurableSet_Ioc hdisj, Set.Iic_union_Ioc_eq_Iic hts]
    · push Not at hex
      refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [← Set.Iic_union_Ioc_eq_Iic hts, lintegral_union measurableSet_Ioc hdisj,
        setLIntegral_congr_fun measurableSet_Ioc (g := 0) fun r hr ↦ by
          simp [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (hex r hr.1))]]; simp

/-- Hitting-time localization of `multiItoQuadVar` at any positive threshold `R > 0` on a general
raw filtration `ℱ` (no right-continuity or completeness assumptions). -/
private lemma exists_isStoppingTime_multiItoQuadVar_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {R : ℝ} (hR : 0 < R) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P,
        multiItoQuadVar (fun i t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H i t ω' else 0) T ω ≤ R) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, multiItoQuadVar H T ω < R → (T : WithTop ℝ≥0) < τ ω) := by
  classical
  let Etot : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    ∑ i : ι, nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff (H i)) t ω
  have hcont_b (ω : Ω) :
      Continuous (fun t ↦ (ENNReal.orderIsoUnitIntervalBirational (Etot t ω) : ℝ)) :=
    (continuous_subtypeVal.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous
      ).comp (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_accumulatedEnergy_cutoff (H i) ω)
  let R_enn : ℝ≥0∞ := ENNReal.ofReal R
  let birat : ℝ≥0 → Ω → ℝ := fun t ω ↦ ENNReal.orderIsoUnitIntervalBirational (Etot t ω)
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦
    Function.hittingAfter (birat · ω) (Set.Ici (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ)) 0
  have hτ_stop : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun t ↦ (continuous_subtypeVal.comp
        ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (((hH i).isStronglyPredictable.finiteEnergyCutoff nnvolume).isStronglyProgressive
            |>.isStronglyPredictable_accumulatedEnergy nnvolume).stronglyAdapted.adapted t))
      hcont_b isClosed_Ici 0
  have hle_at_hit {ω : Ω} {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ τ ω) : Etot u ω ≤ R_enn := by
    by_contra hgt
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hgt (by simp [Etot, h0])
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
    have hle_lt : ∀ᶠ s in 𝓝[<] u, birat s ω ≤
        (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hsu : s < u)
      by_contra hgt_s; push Not at hgt_s
      exact (WithTop.coe_lt_coe.mpr hsu).not_ge
        (hu.trans (Function.hittingAfter_le_of_mem bot_le hgt_s.le))
    have hlim := le_of_tendsto
      ((hcont_b ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle_lt
    change birat u ω ≤ (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) at hlim
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hlim; exact hgt hlim
  have hE_eq_Q (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ u ≤ T,
      Etot u ω = ENNReal.ofReal (multiItoQuadVar H u ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hH i).ae_integrableOn_sq] with ω hsq u huT
    rw [multiItoQuadVar_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ itoQuadVar_nonneg _ u ω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfinT : nnvolume.accumulatedEnergy (H i) T ω < ∞ := by
      rw [Measure.accumulatedEnergy_def]; dsimp only
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero]
      simpa only [← eNorm_pow] using hasFiniteIntegral_iff_eNorm.mp (hsq i T).2
    rw [Measure.accumulatedEnergy_def]; dsimp only
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero, itoQuadVar_apply,
      ofReal_integral_eq_lintegral_ofReal (hsq i u) (.of_forall fun _ ↦ sq_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hfeq : nnvolume.finiteEnergyCutoff (H i) s ω = H i s ω :=
        nnvolume.finiteEnergyCutoff_eqOn hfinT (hs.2.trans huT)
      rw [hfeq, ← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
  refine ⟨τ, hτ_stop, fun T ↦ ?_, fun T ↦ ?_⟩
  · filter_upwards [hE_eq_Q T, (stoppedProcess_multiItoQuadVar_indist hH τ).ae_eq_eval T]
      with ω hEQ hstopQ
    rw [← hstopQ]
    by_cases hT : (T : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hT]
      exact (ENNReal.ofReal_le_ofReal_iff hR.le).mp ((hEQ T le_rfl).symm.trans_le (hle_at_hit hT))
    · have hlt := lt_of_not_ge hT
      obtain ⟨u, hu_eq, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
        (hcont_b ω).isRightContinuous hlt.ne_top
      have hu_eq' : τ ω = u := hu_eq
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hu_eq']; rfl]
      exact (ENNReal.ofReal_le_ofReal_iff hR.le).mp
        ((hEQ u (WithTop.coe_le_coe.mp (hu_eq' ▸ hlt.le))).symm.trans_le
          (hle_at_hit hu_eq'.symm.le))
  · filter_upwards [hE_eq_Q T] with ω hEQ hltR
    by_contra hge
    obtain ⟨u, hu_mem, hb_ge⟩ := (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (hcont_b ω).isRightContinuous).mp (show τ ω ≤ (T : ℝ≥0) from le_of_not_gt hge)
    change (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) ≤ birat u ω at hb_ge
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hb_ge
    exact ((hb_ge.trans (Finset.sum_le_sum fun i _ ↦
      nnvolume.monotone_accumulatedEnergy _ ω hu_mem.2)).trans_eq (hEQ T le_rfl)).not_gt
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hltR)

/-- **Continuous-time multidimensional local-martingale central limit theorem**:
let `(Ω N, mΩ N, P N)` be a sequence of probability spaces carrying filtrations `ℱ N`, finite
families of independent Brownian motions `hB N : IsFilteredIndepPreBrownian (ℱ N) (B N) (P N)`
with almost surely continuous coordinate paths, and locally Brownian-integrable integrands `H N`.
If at horizon `T : ℝ≥0` the total quadratic variations `multiItoQuadVar (H N) T` converge in
probability to a deterministic constant `v ≥ 0`, then `multiLocalItoIntegral (hB N) (H N) T`
converges in distribution to `gaussianReal 0 ⟨v, hv⟩`. -/
theorem tendstoInDistribution_multiLocalItoIntegral_of_quadVar_tendsto
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N, Filtration ℝ≥0 (mΩ N)} {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    {B H : ∀ N, ι N → ℝ≥0 → Ω N → ℝ}
    (hB : ∀ N, IsFilteredIndepPreBrownian (ℱ N) (B N) (P N))
    (hc : ∀ N i, ∀ᵐ ω ∂(P N), Continuous (fun t ↦ B N i t ω))
    (hH : ∀ N i, LocallyBrownianIntegrable (ℱ N) (P N) (H N i))
    (T : ℝ≥0) {v : ℝ} (hv : 0 ≤ v)
    (hQ : ∀ ε > 0, Tendsto
      (fun N ↦ P N {ω | ε < |multiItoQuadVar (H N) T ω - v|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun N ω ↦ multiLocalItoIntegral (hB N) (H N) T ω)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk v hv)) := by
  have hX_meas (N : ℕ) : AEMeasurable (multiLocalItoIntegral (hB N) (H N) T) (P N) :=
    (((hB N).isStronglyPredictable_multiLocalItoIntegral (H N)).stronglyAdapted T
      |>.mono ((ℱ N).le T)).measurable.aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hX_meas aemeasurable_id fun θ ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_mk]
  have hR : 0 < v + 1 := by linarith
  choose τ hτ_stop hτ_le hτ_lt using fun N ↦
    exists_isStoppingTime_multiItoQuadVar_le (hH N) hR
  let Hτ (N : ℕ) (i : ι N) (t : ℝ≥0) (ω : Ω N) : ℝ :=
    if (t : WithTop ℝ≥0) ≤ τ N ω then H N i t ω else 0
  have hHτ_loc (N : ℕ) (i : ι N) : LocallyBrownianIntegrable (ℱ N) (P N) (Hτ N i) :=
    (hH N i).ite_le (hτ_stop N)
  let M_N (N : ℕ) : Ω N → ℝ := multiLocalItoIntegral (hB N) (H N) T
  let Mτ (N : ℕ) : Ω N → ℝ := multiLocalItoIntegral (hB N) (Hτ N) T
  let Q_N (N : ℕ) : Ω N → ℝ := multiItoQuadVar (H N) T
  let Qτ (N : ℕ) : Ω N → ℝ := multiItoQuadVar (Hτ N) T
  have hMτ_meas (N : ℕ) : StronglyMeasurable (Mτ N) :=
    (((hB N).isStronglyPredictable_multiLocalItoIntegral (Hτ N)).stronglyAdapted T
      |>.mono ((ℱ N).le T))
  have hagree (N : ℕ) : ∀ᵐ ω ∂(P N), Q_N N ω < v + 1 →
      M_N N ω = Mτ N ω ∧ Q_N N ω = Qτ N ω := by
    filter_upwards [hτ_lt N T,
      ((hB N).stoppedProcess_multiLocalItoIntegral_indist (hc N) (hH N) (hτ_stop N)).ae_eq_eval T,
      (stoppedProcess_multiItoQuadVar_indist (hH N) (τ N)).ae_eq_eval T]
      with ω hlt hstopM hstopQ hQL
    have hT_lt : (T : WithTop ℝ≥0) < τ N ω := hlt hQL
    rw [stoppedProcess_eq_of_le hT_lt.le] at hstopM hstopQ
    exact ⟨hstopM, hstopQ⟩
  have hprob_zero {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun N ↦ (P N).real {ω | δ < |Q_N N ω - v|}) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hQ δ hδ)
  have hQ_set_meas (N : ℕ) (δ : ℝ) : MeasurableSet {ω : Ω N | δ < |Q_N N ω - v|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH N i).isStronglyPredictable
        ).stronglyAdapted T).mono ((ℱ N).le T)).measurable.sub_const v))
  have hnorm_cexp (x : ℝ) : ‖Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    rw [show (θ : ℂ) * (x : ℂ) * Complex.I = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_cexp (N : ℕ) {g : Ω N → ℝ} (hg : AEMeasurable g (P N)) :
      Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (g ω : ℂ) * Complex.I)) (P N) :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).measurable.comp_aemeasurable hg).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (hnorm_cexp (g ω)).le)
  have hdiff1 : Tendsto (fun N ↦
      (∫ ω, Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) ∂(P N)) -
        (∫ ω, Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) ∂(P N))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (hprob_zero (by norm_num : (0 : ℝ) < 1 / 2))
      (ε / 2) (half_pos hε)] with N hN
    rw [dist_zero_right, ← integral_sub (hint_cexp N (hX_meas N))
      (hint_cexp N (hMτ_meas N).measurable.aemeasurable)]
    let A : Set (Ω N) := {ω | 1 / 2 < |Q_N N ω - v|}
    have hbound_ae : ∀ᵐ ω ∂(P N), ‖Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I)‖ ≤ A.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [hagree N] with ω hω
      by_cases hA : ω ∈ A
      · rw [Set.indicator_of_mem hA]; linarith [norm_sub_le
          (Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I)),
          hnorm_cexp (M_N N ω), hnorm_cexp (Mτ N ω)]
      · have hle : |Q_N N ω - v| ≤ 1 / 2 := le_of_not_gt (by simpa [A] using hA)
        rw [Set.indicator_of_notMem hA, (hω (by linarith [(abs_le.mp hle).2])).1,
          sub_self, norm_zero]
    have hle_int := (norm_integral_le_of_norm_le
      ((integrable_const (2 : ℝ)).indicator (hQ_set_meas N _)) hbound_ae).trans_eq
      (by rw [integral_indicator_const _ (hQ_set_meas N _), smul_eq_mul, mul_comm])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN; linarith
  let c_lim : ℂ := Complex.exp (-((v : ℂ) * (θ : ℂ) ^ 2 / 2))
  have hlim_τ : Tendsto (fun N ↦ ∫ ω, Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) ∂(P N))
      atTop (𝓝 c_lim) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let C0 : ℝ := Real.exp (θ ^ 2 / 2 * (v + 1)) + 1
    have hC0_pos : 0 < C0 := by positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) :
        ContinuousAt (fun q : ℝ ↦ Real.exp (θ ^ 2 / 2 * (q - v))) v) (ε / 2) (half_pos hε)
    let δ : ℝ := min (δ₀ / 2) ((1 : ℝ) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
    filter_upwards [Metric.tendsto_nhds.mp (hprob_zero hδ_pos) (ε / (2 * C0)) (by positivity)]
      with N hN
    have hmart := (hB N).integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one (hc N)
      (hHτ_loc N) T (hτ_le N T) θ
    have h1_eq : c_lim = ∫ ω, c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
        ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ)) ∂(P N) := by rw [integral_const_mul, hmart.2, mul_one]
    rw [Complex.dist_eq, h1_eq, ← integral_sub (hint_cexp N (hMτ_meas N).measurable.aemeasurable)
      (hmart.1.const_mul c_lim)]
    let B_set : Set (Ω N) := {ω | δ < |Q_N N ω - v|}
    have hpw_bound : ∀ᵐ ω ∂(P N), ‖Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) -
        c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
          ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ))‖ ≤ (ε / 2) + B_set.indicator (fun _ ↦ C0) ω := by
      filter_upwards [hagree N, hτ_le N T] with ω hω hQle
      have hfac : Complex.exp ((θ : ℂ) * (Mτ N ω : ℂ) * Complex.I) -
          c_lim * Complex.exp (Complex.I * (θ : ℂ) * (Mτ N ω : ℂ) +
            ((θ : ℂ) ^ 2 / 2) * (Qτ N ω : ℂ)) =
          Complex.exp (((θ * Mτ N ω : ℝ) : ℂ) * Complex.I) *
            (1 - ((Real.exp (θ ^ 2 / 2 * (Qτ N ω - v)) : ℝ) : ℂ)) := by
        dsimp only [c_lim]
        rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hBω : ω ∈ B_set
      · rw [Set.indicator_of_mem hBω]; dsimp only [C0]
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by linarith : Qτ N ω - v ≤ v + 1) (by positivity : (0 : ℝ) ≤ θ ^ 2 / 2)),
          abs_sub (1 : ℝ) (Real.exp (θ ^ 2 / 2 * (Qτ N ω - v))),
          abs_of_pos (Real.exp_pos (θ ^ 2 / 2 * (Qτ N ω - v))), abs_one (α := ℝ)]
      · rw [Set.indicator_of_notMem hBω, add_zero]
        have hle_δ : |Q_N N ω - v| ≤ δ := le_of_not_gt (by simpa [B_set] using hBω)
        have hδ_le_half : δ ≤ (1 : ℝ) / 2 := min_le_right (δ₀ / 2) ((1 : ℝ) / 2)
        rw [← (hω (by linarith [(abs_le.mp hle_δ).2])).2]
        have hδ_lt_δ₀ : δ < δ₀ :=
          (min_le_left (δ₀ / 2) ((1 : ℝ) / 2)).trans_lt (half_lt_self hδ₀_pos)
        have hb := @hδ₀_ball (Q_N N ω) (by rw [Real.dist_eq]; exact hle_δ.trans_lt hδ_lt_δ₀)
        dsimp only [Function.comp_apply] at hb
        simp only [Real.dist_eq, sub_self, mul_zero, Real.exp_zero, abs_sub_comm] at hb; exact hb.le
    have hle_int := (norm_integral_le_of_norm_le
      (g := fun ω ↦ (ε / 2) + B_set.indicator (fun _ ↦ C0) ω)
      ((integrable_const (ε / 2)).add ((integrable_const C0).indicator (hQ_set_meas N δ)))
      hpw_bound).trans_eq (by
        rw [integral_add (integrable_const _) ((integrable_const C0).indicator (hQ_set_meas N δ)),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ (hQ_set_meas N δ),
          smul_eq_mul, mul_comm])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN
    have hC0_lt : C0 * (P N).real B_set < ε / 2 :=
      (mul_lt_mul_of_pos_left hN hC0_pos).trans_eq (by field_simp)
    linarith
  rw [show Complex.exp (0 * Complex.I - (v : ℂ) * (θ : ℂ) ^ 2 / 2) = c_lim by simp [c_lim]]
  refine ((by simpa only [sub_add_cancel, zero_add] using hdiff1.add hlim_τ :
      Tendsto (fun N ↦ ∫ ω, Complex.exp ((θ : ℂ) * (M_N N ω : ℂ) * Complex.I) ∂(P N))
        atTop (𝓝 c_lim))).congr fun N ↦ ?_
  rw [charFun_apply_real, integral_map
    (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I))
    (hX_meas N) (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]

end LocalMartingaleCLT
end ProbabilityTheory
end
