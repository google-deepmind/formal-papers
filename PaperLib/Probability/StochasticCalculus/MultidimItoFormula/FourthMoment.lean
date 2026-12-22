module

public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Conditional Fourth-Moment Burkholder–Davis–Gundy Inequality

This leaf module establishes the conditional and unconditional $p = 4$ Burkholder–Davis–Gundy
inequality with explicit constant `36` for continuous Brownian stochastic calculus on raw
filtrations `ℱ` ( part (a)):

* For any finite-dimensional independent filtered Brownian motion
  `IsFilteredIndepPreBrownian ℱ B P` (`[Fintype ι]`), `H: ι → ℝ≥0 → Ω → ℝ` with
  `∀ i, BrownianIntegrable ℱ P (H i)`, and `s ≤ t` such that
  `Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P`, the increment
  `indepMultiIto hB H t - indepMultiIto hB H s` belongs to `L⁴(P)` and satisfies
  `P[(M_t - M_s)^4 | ℱ s] ≤ᵐ[P] 36 * P[(A_t - A_s)^2 | ℱ s]` and
  `E[(M_t - M_s)^4] ≤ 36 * E[(A_t - A_s)^2]`, together with one-dimensional specializations.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.integrable_pow_four_indepMultiIto_sub`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_four_indepMultiIto_sub`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_pow_four_indepMultiIto_sub_le`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.condExp_pow_four_indepMultiIto_sub_ae_le`
* `TauCeti.Probability.IsFilteredPreBrownianReal.integrable_pow_four_itoIntegral_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_four_itoIntegral_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_pow_four_itoIntegral_sub_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_pow_four_itoIntegral_sub_ae_le`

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

/-! ### Section 1: Conditional and unconditional $p = 4$ BDG inequality with constant `36` -/

section CondBdgFour

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

private lemma pow_four_eq_abs_pow_four (x : ℝ) : x ^ 4 = |x| ^ 4 := by
  calc x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
    _ = |x| ^ 4 := by ring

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
    simpa only [mul_zero, Pi.sub_apply] using
      gaussianReal_const_mul ((hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hst) (c i)
  have hind : iIndepFun (fun i ω ↦ c i * (B i t ω - B i s ω)) P :=
    (hB.2.2.2 hst).1.comp (fun i x ↦ c i * x) fun _ ↦ measurable_const.mul measurable_id
  refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ hm i).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun; ext u
  rw [congr_fun (hind.charFun_map_fun_sum_eq_prod fun i ↦ (hm i).aemeasurable) u, Finset.prod_apply]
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

private lemma memLp_coord_sub (hB : IsFilteredIndepPreBrownian ℱ B P)
    {u v : ℝ≥0} (huv : u ≤ v) (i : ι) (p : ℕ) :
    MemLp (fun ω ↦ B i v ω - B i u ω) p P := by
  have hlaw := (hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le huv
  exact MemLp.comp_of_map (g := id)
    (hlaw.map_eq.symm ▸ memLp_id_gaussianReal' (μ := 0) (v := v - u) p
      (ENNReal.natCast_ne_top p)) hlaw.aemeasurable

private lemma abs_clamp_sub_le {K x y : ℝ} (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  have hy' := abs_le.mp hy
  rw [abs_le]; constructor
  · by_cases hx : x ≤ K
    · rw [min_eq_right hx]
      exact (le_sub_right_of_add_le (by linarith [neg_abs_le (x - y)])).trans
        (sub_le_sub_right (le_max_right _ _) y)
    · rw [min_eq_left (le_of_not_ge hx), max_eq_right (by linarith)]; linarith [abs_nonneg (x - y)]
  · by_cases hx : -K ≤ x
    · exact (sub_le_sub_right (max_le (by linarith) (min_le_right _ _)) y).trans
        (le_abs_self (x - y))
    · rw [max_eq_left (min_le_of_right_le (le_of_not_ge hx))]; linarith [abs_nonneg (x - y)]

private lemma brownianIntegrable_of_bound [IsFiniteMeasure P] {h : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hpred : IsStronglyPredictable ℱ h) (hbdd : ∀ t ω, |h t ω| ≤ K) :
    BrownianIntegrable ℱ P h :=
  ⟨hpred, fun _ ↦ MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hbdd p.1 p.2)⟩

private lemma isStronglyPredictable_ite_Ioc {h : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ h)
    (s t : ℝ≥0) : IsStronglyPredictable ℱ (fun u ω ↦ if u ∈ Set.Ioc s t then h u ω else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have heq : Function.uncurry (fun u ω ↦ if u ∈ Set.Ioc s t then h u ω else 0) =
      (Set.Ioc s t ×ˢ (univ : Set Ω)).indicator (Function.uncurry h) := by
    ext ⟨u, ω⟩; by_cases hu : u ∈ Set.Ioc s t
    · rw [Function.uncurry_apply_pair,
        Set.indicator_of_mem (s := Set.Ioc s t ×ˢ (univ : Set Ω)) ⟨hu, trivial⟩,
        Function.uncurry_apply_pair, ite_eq_left hu]
    · rw [Function.uncurry_apply_pair,
        Set.indicator_of_notMem (s := Set.Ioc s t ×ˢ (univ : Set Ω)) (fun h ↦ hu h.1),
        ite_eq_right hu]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]; exact hpred.indicator (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ)

private lemma refine_finite_simpleHoldings_Ioc [Finite ι] {s t : ℝ≥0} (hst : s ≤ t)
    {K : ℝ} (hK : 0 ≤ K) (n : ι → ℕ) (τ : ι → ℕ → ℝ≥0) (a : ι → ℕ → Ω → ℝ)
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (ha : ∀ k j, j < n k → StronglyMeasurable[ℱ (τ k j)] (a k j))
    (hb : ∀ k j ω, j < n k → |a k j ω| ≤ K) :
    ∃ (N : ℕ) (ρ : ℕ → ℝ≥0) (b : ι → ℕ → Ω → ℝ),
      Monotone ρ ∧ ρ 0 = s ∧ ρ N = t ∧
      (∀ k j, j < N → StronglyMeasurable[ℱ (ρ j)] (b k j)) ∧
      (∀ k j ω, j < N → |b k j ω| ≤ K) ∧
      (∀ k, ∀ u ∈ Set.Ioc s t, ∀ ω,
        simpleHolding ρ N (b k) u ω = simpleHolding (τ k) (n k) (a k) u ω) := by
  classical
  have := Fintype.ofFinite ι
  let d : Finset ℝ≥0 := insert s (insert t (Finset.univ.biUnion fun k : ι ↦
    (Finset.range (n k + 1)).image fun j ↦ max s (min (τ k j) t)))
  obtain ⟨ρ₀, -, hρ₀, -, hρ₀_img, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨s, Finset.mem_insert_self _ _⟩
  let N : ℕ := d.card - 1
  have hsurj {x : ℝ≥0} (hx : x ∈ d) : ∃ r ≤ N, ρ₀ r = x := by
    have hx' : x ∈ ρ₀ '' Set.Iic N := hρ₀_img.symm ▸ hx; exact hx'
  have hρ₀_m {r q : ℕ} (hr : r ≤ N) (hq : q ≤ N) (h : r ≤ q) : ρ₀ r ≤ ρ₀ q :=
    hρ₀.monotoneOn (Set.mem_Iic.mpr hr) (Set.mem_Iic.mpr hq) h
  have hρ₀_bounds {r : ℕ} (hr : r ≤ N) : s ≤ ρ₀ r ∧ ρ₀ r ≤ t := by
    have hmem : ρ₀ r ∈ (d : Set ℝ≥0) := hρ₀_img ▸ ⟨r, hr, rfl⟩
    simp only [d, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with rfl | rfl | ⟨_, _, _, hmax⟩
    · exact ⟨le_rfl, hst⟩
    · exact ⟨hst, le_rfl⟩
    · exact hmax ▸ ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩
  have hρ₀_zero : ρ₀ 0 = s := by
    obtain ⟨r, hr, heq⟩ := hsurj (Finset.mem_insert_self _ _)
    exact le_antisymm ((hρ₀_m (Nat.zero_le N) hr (Nat.zero_le r)).trans_eq heq)
      (hρ₀_bounds (Nat.zero_le N)).1
  have hρ₀_last : ρ₀ N = t := by
    obtain ⟨r, hr, heq⟩ := hsurj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact le_antisymm (hρ₀_bounds le_rfl).2 (heq ▸ hρ₀_m hr le_rfl hr)
  let ρ (r : ℕ) : ℝ≥0 := ρ₀ (min r N)
  have hρ_mono : Monotone ρ := fun _ _ h ↦ hρ₀_m (min_le_right _ _) (min_le_right _ _)
    (min_le_min_right N h)
  have hρ_eq {r : ℕ} (hr : r ≤ N) : ρ r = ρ₀ r := by simp [ρ, min_eq_left hr]
  have hmem_d {k : ι} {j : ℕ} (hj : j ≤ n k) (h1 : s ≤ τ k j) (h2 : τ k j ≤ t) : τ k j ∈ d :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by rw [min_eq_left h2, max_eq_right h1]⟩⟩))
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
      by_cases hsτ : s ≤ τ k j
      · obtain ⟨q, hqN, hqeq⟩ := hsurj (hmem_d hj.le hsτ
          (hmem.1.le.trans (hρ_eq hr ▸ (hρ₀_bounds hr).2)))
        have hqlt : q < r + 1 := by
          by_contra hge; push Not at hge
          exact hmem.1.not_ge (hρ_eq hr ▸ hqeq ▸ hρ₀_m hr hqN hge)
        exact hqeq ▸ hρ_eq hr.le ▸ hρ₀_m hqN hr.le (Nat.le_of_lt_succ hqlt)
      · exact (le_of_not_ge hsτ).trans (hρ_eq hr.le ▸ (hρ₀_bounds hr.le).1)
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
      have hτj_lt_r1 : τ k j < ρ (r + 1) := by
        by_cases hsτ : s ≤ τ k j
        · obtain ⟨q, hqN, hqeq⟩ := hsurj (hmem_d hj'.le hsτ (hu_j.1.le.trans hu.2))
          have hq_le_r : q ≤ r := by
            by_contra hgt; push Not at hgt
            exact hu_j.1.not_ge
              (hur.2.trans (hρ_eq hr ▸ hqeq ▸ hρ₀_m hr hqN (Nat.succ_le_of_lt hgt)))
          exact (hqeq ▸ hρ_eq hr.le ▸ hρ₀_m hqN hr.le hq_le_r).trans_lt
            (hρ_eq hr.le ▸ hρ_eq hr ▸ hρ₀ (Set.mem_Iic.mpr hr.le) (Set.mem_Iic.mpr hr)
              (Nat.lt_succ_self r))
        · exact (lt_of_not_ge hsτ).trans ((hρ_eq hr.le ▸ (hρ₀_bounds hr.le).1).trans_lt
            (hρ_eq hr.le ▸ hρ_eq hr ▸ hρ₀ (Set.mem_Iic.mpr hr.le) (Set.mem_Iic.mpr hr)
              (Nat.lt_succ_self r)))
      have hr1_le_τj1 : ρ (r + 1) ≤ τ k (j + 1) := by
        by_cases hle_t : τ k (j + 1) ≤ t
        · obtain ⟨q₁, hq₁N, hq₁eq⟩ := hsurj (hmem_d (Nat.succ_le_of_lt hj')
            (hu.1.le.trans hu_j.2) hle_t)
          have hr_lt_q₁ : r < q₁ := by
            by_contra hge; push Not at hge
            exact hur.1.not_ge (hu_j.2.trans (hq₁eq ▸ hρ_eq hr.le ▸ hρ₀_m hq₁N hr.le hge))
          exact hρ_eq hr ▸ hq₁eq ▸ hρ₀_m hr hq₁N (Nat.succ_le_of_lt hr_lt_q₁)
        · exact (hρ_eq hr ▸ (hρ₀_bounds hr).2).trans (le_of_not_ge hle_t)
      exact hnone j hj' ⟨hτj_lt_r1, hr1_le_τj1⟩

private lemma exists_subseq_forall_tendsto_ae {κ α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} (s : Finset κ) {f : κ → ℕ → α → ℝ} {g : κ → α → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∀ᵐ ω ∂μ, Tendsto (fun m ↦ f i (φ m) ω) atTop (𝓝 (g i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨φ₁, hφ₁, h1⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨φ₂, hφ₂, h2⟩ := ((hf a (Finset.mem_insert_self a s)).comp
      hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact h2
    · exact (h1 i his).mono fun _ hω ↦ hω.comp hφ₂.tendsto_atTop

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
  have hbi (k : ℕ) := brownianIntegrable_of_bound (P := P) (hpred k) fun u ω ↦ (habs k u ω).1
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

private lemma integral_quartic_poly_gaussianReal [IsProbabilityMeasure P] {S : Ω → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw S (gaussianReal 0 v) P) (y q : ℝ) :
    ∫ ω, ((y + S ω) ^ 4 - 6 * (y + S ω) ^ 2 * (q + (v : ℝ)) + 3 * (q + (v : ℝ)) ^ 2) ∂P =
      y ^ 4 - 6 * y ^ 2 * q + 3 * q ^ 2 := by
  have hS_lp (p : ℕ) : MemLp S p P :=
    MemLp.comp_of_map (g := id)
      (hlaw.map_eq.symm ▸ memLp_id_gaussianReal' (μ := 0) (v := v) p
        (ENNReal.natCast_ne_top p)) hlaw.aemeasurable
  have hS_pow (p : ℕ) (hp : p ≠ 0) : Integrable (fun ω ↦ S ω ^ p) P :=
    ((hS_lp p).integrable_norm_pow hp).mono' ((hS_lp p).aestronglyMeasurable.pow p)
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have h1 : ∫ ω, S ω ∂P = 0 := by
    have hm : ∫ x : ℝ, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
    rw [← hm, ← hlaw.map_eq, integral_map (f := fun x : ℝ ↦ x) hlaw.aemeasurable
      measurable_id.aestronglyMeasurable]
  have h2 : ∫ ω, S ω ^ 2 ∂P = (v : ℝ) := by
    have hm := integral_sq_gaussianReal 0 v
    rw [zero_pow two_ne_zero, add_zero] at hm
    rw [← hm, ← hlaw.map_eq, integral_map (f := fun x : ℝ ↦ x ^ 2) hlaw.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable]
  have h3 : ∫ ω, S ω ^ 3 ∂P = 0 := by
    have hm := centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
    simp only [centralMoment, id_eq, integral_id_gaussianReal, Pi.sub_apply, sub_zero,
      Nat.mul_one, Nat.reduceAdd, Pi.pow_apply] at hm
    rw [← hm, ← hlaw.map_eq, integral_map (f := fun x : ℝ ↦ x ^ 3) hlaw.aemeasurable
      (measurable_id.pow_const 3).aestronglyMeasurable]
  have h4 : ∫ ω, S ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
    have hm := integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at hm
    rw [← hm, ← hlaw.map_eq, integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable
      (measurable_id.pow_const 4).aestronglyMeasurable]
  let c0 : ℝ := y ^ 4 - 6 * y ^ 2 * q + 3 * q ^ 2 - 6 * y ^ 2 * v + 6 * q * v + 3 * (v : ℝ) ^ 2
  let c1 : ℝ := 4 * y ^ 3 - 12 * y * (q + v)
  let c2 : ℝ := 6 * y ^ 2 - 6 * (q + v)
  let c3 : ℝ := 4 * y
  have hexp : (fun ω ↦ (y + S ω) ^ 4 - 6 * (y + S ω) ^ 2 * (q + v) + 3 * (q + v) ^ 2) =
      fun ω ↦ (((c0 + c1 * S ω) + c2 * S ω ^ 2) + c3 * S ω ^ 3) + S ω ^ 4 := by
    ext ω; dsimp only [c0, c1, c2, c3]; ring
  have hi01 : Integrable (fun ω ↦ c0 + c1 * S ω) P :=
    (integrable_const c0).add (((hS_pow 1 one_ne_zero).const_mul c1).congr
      (.of_forall fun ω ↦ by simp))
  have hi02 : Integrable (fun ω ↦ (c0 + c1 * S ω) + c2 * S ω ^ 2) P :=
    hi01.add ((hS_pow 2 two_ne_zero).const_mul c2)
  have hi03 : Integrable (fun ω ↦ ((c0 + c1 * S ω) + c2 * S ω ^ 2) + c3 * S ω ^ 3) P :=
    hi02.add ((hS_pow 3 (by norm_num)).const_mul c3)
  rw [hexp, integral_add hi03 (hS_pow 4 (by norm_num)),
    integral_add hi02 ((hS_pow 3 (by norm_num)).const_mul c3),
    integral_add hi01 ((hS_pow 2 two_ne_zero).const_mul c2),
    integral_add (integrable_const c0) (((hS_pow 1 one_ne_zero).const_mul c1).congr
      (.of_forall fun ω ↦ by simp)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, h1, h2, h3, h4, c0, c1, c2, c3]; ring

private lemma grid_quartic_step_integral [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    {u v : ℝ≥0} (huv : u ≤ v) {Y Q : Ω → ℝ} {c : ι → Ω → ℝ}
    (hY : Measurable[ℱ u] Y) (hQ : Measurable[ℱ u] Q)
    (hc : ∀ i, Measurable[ℱ u] (c i))
    (hint : Integrable (fun ω ↦
      (Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 4 -
        6 * (Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 2 *
          (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) +
        3 * (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) ^ 2) P) :
    ∫ ω, ((Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 4 -
        6 * (Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 2 *
          (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) +
        3 * (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) ^ 2) ∂P =
      ∫ ω, (Y ω ^ 4 - 6 * Y ω ^ 2 * Q ω + 3 * Q ω ^ 2) ∂P := by
  have := hB.isProbabilityMeasure
  let dt : ℝ := (v : ℝ) - u
  let f : ((ℝ × ℝ) × (ι → ℝ)) × (ι → ℝ) → ℝ := fun z ↦
    let δ := ∑ i : ι, z.1.2 i * z.2 i
    let w := (∑ i : ι, z.1.2 i ^ 2) * dt
    (z.1.1.1 + δ) ^ 4 - 6 * (z.1.1.1 + δ) ^ 2 * (z.1.1.2 + w) + 3 * (z.1.1.2 + w) ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    have hδ : Continuous (fun z : ((ℝ × ℝ) × (ι → ℝ)) × (ι → ℝ) ↦
        ∑ i : ι, z.1.2 i * z.2 i) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).mul
          ((continuous_apply i).comp continuous_snd)
    have hw : Continuous (fun z : ((ℝ × ℝ) × (ι → ℝ)) × (ι → ℝ) ↦
        (∑ i : ι, z.1.2 i ^ 2) * dt) :=
      (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).pow 2).mul continuous_const
    have hy : Continuous (fun z : ((ℝ × ℝ) × (ι → ℝ)) × (ι → ℝ) ↦ z.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    have hq : Continuous (fun z : ((ℝ × ℝ) × (ι → ℝ)) × (ι → ℝ) ↦ z.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    exact (((hy.add hδ).pow 4).sub
      ((continuous_const.mul ((hy.add hδ).pow 2)).mul (hq.add hw))).add
      (continuous_const.mul ((hq.add hw).pow 2))
  let ΔB : Ω → ι → ℝ := fun ω i ↦ B i v ω - B i u ω
  have hΔB_m : Measurable ΔB := Measurable.of_eval fun i ↦
    (((hB.coord_isFilteredPreBrownianReal i).adapted v).mono (ℱ.le _) le_rfl).sub
      (((hB.coord_isFilteredPreBrownianReal i).adapted u).mono (ℱ.le _) le_rfl)
  have hcm : Measurable[ℱ u] (fun ω i ↦ c i ω) := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro i; rw [MeasurableSpace.comap_comp]; exact (hc i).comap_le
  have hf_eq (ω : Ω) : f (((Y ω, Q ω), fun i ↦ c i ω), ΔB ω) =
      (Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 4 -
        6 * (Y ω + ∑ i : ι, c i ω * (B i v ω - B i u ω)) ^ 2 *
          (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) +
        3 * (Q ω + ∑ i : ι, c i ω ^ 2 * ((v : ℝ) - u)) ^ 2 := by
    dsimp only [f, ΔB, dt]; rw [Finset.sum_mul]
  have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le u)
    ((hY.prodMk hQ).prodMk hcm) hΔB_m (hB.2.2.2 huv).2 hf_cont.stronglyMeasurable
    (hint.congr (.of_forall fun ω ↦ (hf_eq ω).symm))
  calc _ = ∫ ω, f (((Y ω, Q ω), fun i ↦ c i ω), ΔB ω) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ (hf_eq ω).symm)
    _ = ∫ ω, P[fun ω' ↦ f (((Y ω', Q ω'), fun i ↦ c i ω'), ΔB ω') | ℱ u] ω ∂P :=
        (integral_condExp (ℱ.le u)).symm
    _ = ∫ ω, ∫ z, f (((Y ω, Q ω), fun i ↦ c i ω), z) ∂(P.map ΔB) ∂P := integral_congr_ae hce
    _ = ∫ ω, (Y ω ^ 4 - 6 * Y ω ^ 2 * Q ω + 3 * Q ω ^ 2) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only
          rw [integral_map (f := fun z ↦ f (((Y ω, Q ω), fun i ↦ c i ω), z)) hΔB_m.aemeasurable
            (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
          let vNN : ℝ≥0 := NNReal.mk (∑ i : ι, c i ω ^ 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (v - u)
          have hv_coe : (vNN : ℝ) = (∑ i : ι, c i ω ^ 2) * dt := by
            simp [vNN, dt, NNReal.coe_sub huv]
          simpa only [f, ΔB, ← hv_coe] using
            integral_quartic_poly_gaussianReal (hasLaw_sum_mul_sub hB huv (fun i ↦ c i ω))
              (Y ω) (Q ω))

private lemma setIntegral_pow_four_grid_le [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    {s : ℝ≥0} {N : ℕ} {ρ : ℕ → ℝ≥0} (hρ_mono : Monotone ρ) (hρ0 : ρ 0 = s)
    {b : ι → ℕ → Ω → ℝ} {K : ℝ}
    (hb_meas : ∀ i j, j < N → StronglyMeasurable[ℱ (ρ j)] (b i j))
    (hb_bdd : ∀ i j ω, j < N → |b i j ω| ≤ K)
    {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    ∫ ω in E, (∑ j ∈ Finset.range N, ∑ i : ι,
      b i j ω * (B i (ρ (j + 1)) ω - B i (ρ j) ω)) ^ 4 ∂P ≤
    36 * ∫ ω in E, (∑ j ∈ Finset.range N, ∑ i : ι,
      (b i j ω) ^ 2 * ((ρ (j + 1) : ℝ) - ρ j)) ^ 2 ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let Δ (r : ℕ) (ω : Ω) : ℝ := ∑ i : ι, b i r ω * (B i (ρ (r + 1)) ω - B i (ρ r) ω)
  let d (r : ℕ) (ω : Ω) : ℝ := ∑ i : ι, (b i r ω) ^ 2 * ((ρ (r + 1) : ℝ) - ρ r)
  let Y (k : ℕ) (ω : Ω) : ℝ := E.indicator (fun ω' ↦ ∑ r ∈ Finset.range k, Δ r ω') ω
  let Q (k : ℕ) (ω : Ω) : ℝ := E.indicator (fun ω' ↦ ∑ r ∈ Finset.range k, d r ω') ω
  let D (k : ℕ) (ω : Ω) : ℝ := Y k ω ^ 4 - 6 * Y k ω ^ 2 * Q k ω + 3 * Q k ω ^ 2
  have hs_le (k : ℕ) : s ≤ ρ k := hρ0 ▸ hρ_mono (Nat.zero_le k)
  have hYQ_meas (k : ℕ) (hkN : k ≤ N) :
      Measurable[ℱ (ρ k)] (Y k) ∧ Measurable[ℱ (ρ k)] (Q k) := by
    have hEk : MeasurableSet[ℱ (ρ k)] E := ℱ.mono (hs_le k) E hE
    refine ⟨(Finset.measurable_sum _ fun r hr ↦ Finset.measurable_sum _ fun i _ ↦ ?_).indicator hEk,
      (Finset.measurable_sum _ fun r hr ↦ Finset.measurable_sum _ fun i _ ↦ ?_).indicator hEk⟩
    · have hrk := Finset.mem_range.mp hr
      exact ((hb_meas i r (hrk.trans_le hkN)).measurable.mono
          (ℱ.mono (hρ_mono hrk.le)) le_rfl).mul
        ((((hB.coord_isFilteredPreBrownianReal i).adapted (ρ (r + 1))).mono
          (ℱ.mono (hρ_mono (Nat.succ_le_of_lt hrk))) le_rfl).sub
          (((hB.coord_isFilteredPreBrownianReal i).adapted (ρ r)).mono
            (ℱ.mono (hρ_mono hrk.le)) le_rfl))
    · have hrk := Finset.mem_range.mp hr
      exact (((hb_meas i r (hrk.trans_le hkN)).measurable.mono
        (ℱ.mono (hρ_mono hrk.le)) le_rfl).pow_const 2).mul_const _
  have hY_memLp (k : ℕ) (hk : k ≤ N) (p : ℕ) : MemLp (Y k) p P :=
    (memLp_finsetSum (Finset.range k) fun r hr ↦ memLp_finsetSum Finset.univ fun i _ ↦ by
      have hB_lp := memLp_coord_sub hB (hρ_mono (Nat.le_succ r)) i p
      have hrN := (Finset.mem_range.mp hr).trans_le hk
      exact hB_lp.of_le_mul (c := K)
        (((hb_meas i r hrN).mono (ℱ.le _)).aestronglyMeasurable.mul hB_lp.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hb_bdd i r ω hrN) (norm_nonneg _))).indicator
      (ℱ.le s E hE).nullMeasurableSet
  have hQ_memLp (k : ℕ) (hk : k ≤ N) (p : ℝ≥0∞) : MemLp (Q k) p P := by
    refine (MemLp.of_bound (Finset.stronglyMeasurable_fun_sum (Finset.range k) fun r hr ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (((hb_meas i r ((Finset.mem_range.mp hr).trans_le hk)).mono (ℱ.le _)).pow 2).mul_const _
        ).aestronglyMeasurable
      (∑ r ∈ Finset.range k, (Fintype.card ι : ℝ) * K ^ 2 * ((ρ (r + 1) : ℝ) - ρ r))
      (.of_forall fun ω ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_))).indicator
      (ℱ.le s E hE).nullMeasurableSet
    have hdt : 0 ≤ (ρ (r + 1) : ℝ) - ρ r :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hρ_mono (Nat.le_succ r)))
    dsimp only [Pi.pow_apply]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hdt)]
    calc ∑ i : ι, (b i r ω) ^ 2 * ((ρ (r + 1) : ℝ) - ρ r)
        ≤ ∑ _i : ι, K ^ 2 * ((ρ (r + 1) : ℝ) - ρ r) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr ((hb_bdd i r ω ((Finset.mem_range.mp hr).trans_le hk)).trans
              (le_abs_self K))) hdt
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hY4_int_k (k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ Y k ω ^ 4) P :=
    ((hY_memLp k hk 4).integrable_norm_pow (by norm_num)).mono'
      ((hY_memLp k hk 4).aestronglyMeasurable.pow 4) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, pow_four_eq_abs_pow_four])
  have hYQ_int_k (k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ 6 * Y k ω ^ 2 * Q k ω) P := by
    have hY2 : MemLp (fun ω ↦ Y k ω ^ 2) 2 P :=
      (integrable_norm_rpow_iff ((hY_memLp k hk 4).aestronglyMeasurable.pow 2) two_ne_zero
        ENNReal.ofNat_ne_top).mp ((hY4_int_k k hk).congr (.of_forall fun ω ↦ by
          dsimp only [Pi.pow_apply]
          rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]; ring))
    exact ((hY2.integrable_mul (hQ_memLp k hk 2)).const_mul 6).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hD_zero (k : ℕ) (hk : k ≤ N) : ∫ ω, D k ω ∂P = 0 := by
    induction k with
    | zero => simp [D, Y, Q]
    | succ r ih =>
      have hrN : r < N := Nat.lt_of_succ_le hk
      let bE (i : ι) (ω : Ω) : ℝ := E.indicator (b i r) ω
      have hstep (ω : Ω) :
          D (r + 1) ω = (Y r ω + ∑ i : ι, bE i ω * (B i (ρ (r + 1)) ω - B i (ρ r) ω)) ^ 4 -
            6 * (Y r ω + ∑ i : ι, bE i ω * (B i (ρ (r + 1)) ω - B i (ρ r) ω)) ^ 2 *
              (Q r ω + ∑ i : ι, bE i ω ^ 2 * ((ρ (r + 1) : ℝ) - ρ r)) +
            3 * (Q r ω + ∑ i : ι, bE i ω ^ 2 * ((ρ (r + 1) : ℝ) - ρ r)) ^ 2 := by
        by_cases hω : ω ∈ E <;> simp [D, Y, Q, bE, Δ, d, hω, Finset.sum_range_succ]
      have hD_int_succ : Integrable (D (r + 1)) P :=
        ((hY4_int_k (r + 1) hk).sub (hYQ_int_k (r + 1) hk)).add
          ((hQ_memLp (r + 1) hk 2).integrable_sq.const_mul 3)
      rw [integral_congr_ae (.of_forall hstep),
        grid_quartic_step_integral hB (hρ_mono (Nat.le_succ r))
          (hYQ_meas r hrN.le).1 (hYQ_meas r hrN.le).2
          (fun i ↦ (hb_meas i r hrN).measurable.indicator (ℱ.mono (hs_le r) E hE))
          (hD_int_succ.congr (.of_forall hstep))]
      exact ih hrN.le
  have hY4_int := hY4_int_k N le_rfl
  have hQ2_int : Integrable (fun ω ↦ Q N ω ^ 2) P := (hQ_memLp N le_rfl 2).integrable_sq
  have hYQ_int := hYQ_int_k N le_rfl
  have hexp_D : ∫ ω, D N ω ∂P =
      (∫ ω, Y N ω ^ 4 ∂P) - (∫ ω, 6 * Y N ω ^ 2 * Q N ω ∂P) + 3 * ∫ ω, Q N ω ^ 2 ∂P := by
    have hsub : Integrable (fun ω ↦ Y N ω ^ 4 - 6 * Y N ω ^ 2 * Q N ω) P := hY4_int.sub hYQ_int
    dsimp only [D]
    rw [integral_add hsub (hQ2_int.const_mul 3), integral_sub hY4_int hYQ_int, integral_const_mul]
  have hyoung : ∫ ω, 6 * Y N ω ^ 2 * Q N ω ∂P ≤
      (1 / 2) * (∫ ω, Y N ω ^ 4 ∂P) + 18 * ∫ ω, Q N ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hY4_int.const_mul (1 / 2)) (hQ2_int.const_mul 18)]
    exact integral_mono hYQ_int ((hY4_int.const_mul (1 / 2)).add (hQ2_int.const_mul 18))
      fun ω ↦ by dsimp only; nlinarith [sq_nonneg (Y N ω ^ 2 - 6 * Q N ω)]
  have hbound : ∫ ω, Y N ω ^ 4 ∂P ≤ 36 * ∫ ω, Q N ω ^ 2 ∂P := by
    have hQ_nn : 0 ≤ ∫ ω, Q N ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    linarith [hD_zero N le_rfl, hexp_D, hyoung]
  have hY_ind : (fun ω ↦ Y N ω ^ 4) = E.indicator fun ω ↦ (∑ j ∈ Finset.range N, Δ j ω) ^ 4 := by
    ext ω; by_cases hω : ω ∈ E <;> simp [Y, hω]
  have hQ_ind : (fun ω ↦ Q N ω ^ 2) = E.indicator fun ω ↦ (∑ j ∈ Finset.range N, d j ω) ^ 2 := by
    ext ω; by_cases hω : ω ∈ E <;> simp [Q, hω]
  rw [← integral_indicator (ℱ.le s E hE), ← integral_indicator (ℱ.le s E hE), ← hY_ind, ← hQ_ind]
  exact hbound

private lemma indepMultiIto_indicator_Ioc_ae_eq [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t) :
    indepMultiIto hB (fun i u ω ↦ if u ∈ Set.Ioc s t then H i u ω else 0) t =ᵐ[P]
      fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω := by
  have := hB.isProbabilityMeasure
  have h1d (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral
        (fun u ω ↦ if u ∈ Set.Ioc s t then H i u ω else 0) t =ᵐ[P]
      fun ω ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) t ω -
        (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) s ω := by
    let Ht : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t then H i u ω else 0
    let Hs : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ s then H i u ω else 0
    have hdiff_eq : (fun u ω ↦ if u ∈ Set.Ioc s t then H i u ω else 0) = Ht - Hs := by
      ext u ω; dsimp only [Ht, Hs, Pi.sub_apply]
      by_cases hu_s : u ≤ s
      · simp [hu_s, hu_s.trans hst, show u ∉ Set.Ioc s t from fun h ↦ h.1.not_ge hu_s]
      · have hgt : s < u := lt_of_not_ge hu_s
        by_cases hu_t : u ≤ t <;> simp [Set.mem_Ioc, hu_s, hgt, hu_t]
    rw [hdiff_eq]
    filter_upwards [((hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist
        (hc i) ((hH i).ite_le_const t) ((hH i).ite_le_const s)).ae_eq_eval t,
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist
        (hc i) (hH i) t).ae_eq_eval t,
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist
        (hc i) (hH i) s).ae_eq_eval t] with ω hsub h1 h2
    dsimp only [Pi.sub_apply] at hsub
    rw [hsub, h1, h2, min_self, min_eq_right hst]
  filter_upwards [ae_all_iff.mpr h1d] with ω hω
  simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma multiItoQuadVar_indicator_Ioc_ae_eq [Fintype ι] [IsFiniteMeasure P]
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t) :
    multiItoQuadVar (fun i u ω ↦ if u ∈ Set.Ioc s t then H i u ω else 0) t =ᵐ[P]
      fun ω ↦ multiItoQuadVar H t ω - multiItoQuadVar H s ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hH i).locallyBrownianIntegrable.ae_integrableOn_sq]
    with ω hsq
  simp only [multiItoQuadVar_apply, ← Finset.sum_sub_distrib, itoQuadVar_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_st : IntegrableOn (fun u ↦ (H i u ω) ^ 2) (Set.Ioc s t) nnvolume :=
    (hsq i t).mono_set (Set.Ioc_subset_Ioc_left zero_le)
  have hadd : ∫ u in Set.Ioc 0 t, (H i u ω) ^ 2 ∂nnvolume =
      (∫ u in Set.Ioc 0 s, (H i u ω) ^ 2 ∂nnvolume) +
        ∫ u in Set.Ioc s t, (H i u ω) ^ 2 ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hsq i s) hint_st]
  have hind : ∫ u in Set.Ioc 0 t, (if u ∈ Set.Ioc s t then H i u ω else 0) ^ 2 ∂nnvolume =
      ∫ u in Set.Ioc s t, (H i u ω) ^ 2 ∂nnvolume := by
    have heq : (fun u ↦ (if u ∈ Set.Ioc s t then H i u ω else 0) ^ 2) =
        (Set.Ioc s t).indicator (fun u ↦ (H i u ω) ^ 2) := by
      ext u; by_cases hu : u ∈ Set.Ioc s t <;> simp [hu]
    rw [heq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left zero_le)]
  linarith

private lemma exists_commonGrid_Ioc_tendsto_ae [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ i, IsStronglyPredictable ℱ (H i)) (hbdd : ∀ i u ω, |H i u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ≥0) (b : ℕ → ι → ℕ → Ω → ℝ),
      (∀ m, Monotone (ρ m)) ∧ (∀ m, ρ m 0 = s) ∧ (∀ m, ρ m (N m) = t) ∧
      (∀ m i j, j < N m → StronglyMeasurable[ℱ (ρ m j)] (b m i j)) ∧
      (∀ m i j ω, j < N m → |b m i j ω| ≤ K) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ j ∈ Finset.range (N m), ∑ i : ι,
        b m i j ω * (B i (ρ m (j + 1)) ω - B i (ρ m j) ω)) atTop
        (𝓝 (indepMultiIto hB H t ω - indepMultiIto hB H s ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ j ∈ Finset.range (N m), ∑ i : ι,
        (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j)) atTop
        (𝓝 (multiItoQuadVar H t ω - multiItoQuadVar H s ω))) := by
  classical
  have := hB.isProbabilityMeasure
  have hbi (i : ι) := brownianIntegrable_of_bound (P := P) (hpred i) (hbdd i)
  let H' (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := if u ∈ Set.Ioc s t then H i u ω else 0
  have hpred' (i : ι) : IsStronglyPredictable ℱ (H' i) :=
    isStronglyPredictable_ite_Ioc (hpred i) s t
  have hbdd' (i : ι) (u : ℝ≥0) (ω : Ω) : |H' i u ω| ≤ K := by
    dsimp only [H']; split_ifs <;> [exact hbdd i u ω; (rw [abs_zero]; exact hK)]
  have hbi' (i : ι) := brownianIntegrable_of_bound (P := P) (hpred' i) (hbdd' i)
  choose nk τk ak _ _ hτk hak _ herrk using
    fun i ↦ (hbi' i).exists_seq_simpleHolding_tendsto_eLpNorm
  let ak_cl (m : ℕ) (i : ι) (j : ℕ) (ω : Ω) : ℝ := max (-K) (min K (ak i m j ω))
  choose N ρ b hρ_m hρ_s hρ_last hb_m hb_bdd hb_eq using fun m ↦
    refine_finite_simpleHoldings_Ioc (ℱ := ℱ) hst hK (fun i ↦ nk i m) (fun i ↦ τk i m) (ak_cl m)
      (fun i ↦ (hτk i m).monotoneOn)
      (fun i j hj ↦ (continuous_const.max (continuous_const.min continuous_id)
        ).comp_stronglyMeasurable (hak i m j hj))
      (fun i j ω _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have herr (i : ι) : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (ρ m) (N m) (b m i) p.1 p.2 - H' i p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrk i t)
      (fun _ ↦ zero_le) fun m ↦ eLpNorm_mono_ae
        ((((isStronglyPredictable_simpleHolding (hb_m m i)).mono ℱ.predictable_le_prod).sub
          ((hpred' i).mono ℱ.predictable_le_prod)).aestronglyMeasurable)
        (.of_forall fun ⟨u, ω⟩ ↦ ?_)
    dsimp only
    by_cases hust : u ∈ Set.Ioc s t
    · rw [hb_eq m i u hust ω, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hex : ∃ j < nk i m, u ∈ Set.Ioc (τk i m j) (τk i m (j + 1))
      · obtain ⟨j, hj, hmem⟩ := hex
        rw [simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem,
          simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem]
        exact abs_clamp_sub_le (hbdd' i u ω)
      · push Not at hex
        have h0 (f : ℕ → Ω → ℝ) : simpleHolding (τk i m) (nk i m) f u ω = 0 := by
          rw [simpleHolding_def]
          exact Finset.sum_eq_zero fun j hj ↦
            Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
        rw [h0, h0]
    · have h0 : simpleHolding (ρ m) (N m) (b m i) u ω = 0 := by
        rw [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
          (fun (hu_j : u ∈ Set.Ioc (ρ m j) (ρ m (j + 1))) ↦ hust
            ⟨(hρ_s m ▸ hρ_m m (Nat.zero_le j)).trans_lt hu_j.1,
              hu_j.2.trans (hρ_last m ▸ hρ_m m (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩) _
      rw [h0, show H' i u ω = 0 from ite_eq_right hust, sub_self, norm_zero]; exact norm_nonneg _
  have hsh_bdd (m : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) :
      |simpleHolding (ρ m) (N m) (b m i) u ω| ≤ K := by
    by_cases hex : ∃ j < N m, u ∈ Set.Ioc (ρ m j) (ρ m (j + 1))
    · obtain ⟨j, hj, hmem⟩ := hex
      rw [simpleHolding_of_mem_Ioc ((hρ_m m).monotoneOn _) hj hmem]; exact hb_bdd m i j ω hj
    · push Not at hex
      rw [simpleHolding_def, Finset.sum_eq_zero fun j hj ↦
        indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _, abs_zero]; exact hK
  have hconv (p : Bool × ι) : TendstoInMeasure P
      (fun m ω ↦ if p.1 then simpleGains (ρ m) (N m) (b m p.2) (B p.2) t ω else
        itoQuadVar (simpleHolding (ρ m) (N m) (b m p.2)) t ω) atTop
      (fun ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H' p.2) t ω else
        itoQuadVar (H' p.2) t ω) := by
    rcases p with ⟨false | true, i⟩
    · exact tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (brownianIntegrable_of_bound (P := P)
          (isStronglyPredictable_simpleHolding (hb_m m i)) (hsh_bdd m i)).memLp_timeMeasure t)
        ((hbi' i).memLp_timeMeasure t) (herr i)
    · exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (OfNat.ofNat_ne_zero 2)
        (((hB.coord_isFilteredPreBrownianReal i).isBrownianItoIntegral_itoIntegral
          (hc i) (hbi' i)).tendsto_simpleGains t N ρ (fun m ↦ b m i)
            (fun m ↦ (hρ_m m).monotoneOn _) (fun m j hj ↦ hb_m m i j hj)
            (fun m j hj ↦ MemLp.of_bound ((hb_m m i j hj).mono (ℱ.le _)).aestronglyMeasurable K
              (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb_bdd m i j ω hj)) (herr i))
  obtain ⟨φ, -, hsub⟩ := exists_subseq_forall_tendsto_ae (Finset.univ : Finset (Bool × ι))
    fun p _ ↦ hconv p
  refine ⟨N ∘ φ, ρ ∘ φ, b ∘ φ, fun m ↦ hρ_m (φ m), fun m ↦ hρ_s (φ m), fun m ↦ hρ_last (φ m),
    fun m ↦ hb_m (φ m), fun m ↦ hb_bdd (φ m), ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ hsub (true, i) (Finset.mem_univ _),
      indepMultiIto_indicator_Ioc_ae_eq hB hc hbi hst] with ω hω heq
    rw [← heq, indepMultiIto_apply]
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hω i).congr fun m ↦ ?_
    simp only [↓reduceIte, Function.comp_apply, simpleGains_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [min_eq_left (hρ_last (φ m) ▸ hρ_m (φ m) (Nat.succ_le_of_lt hj')),
      min_eq_left (hρ_last (φ m) ▸ hρ_m (φ m) hj'.le)]
  · filter_upwards [ae_all_iff.mpr fun i ↦ hsub (false, i) (Finset.mem_univ _),
      multiItoQuadVar_indicator_Ioc_ae_eq hbi hst] with ω hω heq
    rw [← heq, multiItoQuadVar_apply]
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hω i).congr fun m ↦ ?_
    have hQi (i : ι) : itoQuadVar (simpleHolding (ρ (φ m)) (N (φ m)) (b (φ m) i)) t ω =
        ∑ j ∈ Finset.range (N (φ m)),
          (b (φ m) i j ω) ^ 2 * ((ρ (φ m) (j + 1) : ℝ) - ρ (φ m) j) := by
      rw [itoQuadVar_apply, nnvolume_def,
        setIntegral_sq_simpleHolding ((hρ_m (φ m)).monotoneOn _) (b (φ m) i) t ω]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [min_eq_left (NNReal.coe_le_coe.mpr (hρ_last (φ m) ▸ hρ_m (φ m) (Nat.succ_le_of_lt hj'))),
        min_eq_left (NNReal.coe_le_coe.mpr (hρ_last (φ m) ▸ hρ_m (φ m) hj'.le))]
    simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, hQi]; exact Finset.sum_comm

private lemma lintegral_pow_four_bounded_le [Fintype ι] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ i, IsStronglyPredictable ℱ (H i)) (hbdd : ∀ i u ω, |H i u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    ∫⁻ ω in E, ENNReal.ofReal
      ((indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) ∂P ≤
      ENNReal.ofReal (36 * ∫ ω in E, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P) := by
  have := hB.isProbabilityMeasure
  obtain ⟨N, ρ, b, hρ_m, hρ_s, hρ_last, hb_m, hb_bdd, hY_ae, hQ_ae⟩ :=
    exists_commonGrid_Ioc_tendsto_ae hB hc hK hpred hbdd hst
  let Ym (m : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (N m), ∑ i : ι,
    b m i j ω * (B i (ρ m (j + 1)) ω - B i (ρ m j) ω)
  let Qm (m : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (N m), ∑ i : ι,
    (b m i j ω) ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j)
  have hQm_bdd (m : ℕ) (ω : Ω) : 0 ≤ Qm m ω ∧
      Qm m ω ≤ (Fintype.card ι : ℝ) * K ^ 2 * ((t : ℝ) - s) := by
    refine ⟨Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hρ_m m (Nat.le_succ j)))), ?_⟩
    calc Qm m ω ≤ ∑ j ∈ Finset.range (N m), ∑ _i : ι,
            K ^ 2 * ((ρ m (j + 1) : ℝ) - ρ m j) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (sq_le_sq.mpr ((hb_bdd m i j ω (Finset.mem_range.mp hj)).trans (le_abs_self K)))
              (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hρ_m m (Nat.le_succ j))))
      _ = (Fintype.card ι : ℝ) * K ^ 2 * ((t : ℝ) - s) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.sum_range_sub (fun j ↦ (ρ m j : ℝ)), hρ_last m, hρ_s m, mul_assoc]
  have hRHS_lim : Tendsto (fun m ↦ 36 * ∫ ω in E, Qm m ω ^ 2 ∂P) atTop
      (𝓝 (36 * ∫ ω in E, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P)) := by
    refine Tendsto.const_mul 36 (tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((Fintype.card ι : ℝ) * K ^ 2 * ((t : ℝ) - s)) ^ 2)
      (fun m ↦ ((Finset.stronglyMeasurable_fun_sum (Finset.range (N m)) fun j hj ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (((hb_m m i j (Finset.mem_range.mp hj)).mono (ℱ.le _)).pow 2).mul_const _).pow
        2).aestronglyMeasurable)
      (integrableOn_const (measure_ne_top P E))
      (fun m ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hQm_bdd m ω).1 (hQm_bdd m ω).2 2)
      (ae_restrict_of_ae (hQ_ae.mono fun ω hω ↦ hω.pow 2)))
  have hYm_meas (m : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (Ym m ω ^ 4)) (P.restrict E) := by
    have hm : StronglyMeasurable (Ym m) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range (N m)) fun j hj ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
          have hb_sm := (hb_m m i j (Finset.mem_range.mp hj)).mono (ℱ.le _)
          have hB1 := (((hB.coord_isFilteredPreBrownianReal i).adapted (ρ m (j + 1))).mono
            (ℱ.le _) le_rfl).stronglyMeasurable
          have hB0 := (((hB.coord_isFilteredPreBrownianReal i).adapted (ρ m j)).mono
            (ℱ.le _) le_rfl).stronglyMeasurable
          exact hb_sm.mul (hB1.sub hB0)
    exact (hm.pow 4).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_congr_ae ((ae_restrict_of_ae hY_ae).mono fun _ hω ↦
    (ENNReal.continuous_ofReal.tendsto _ |>.comp (hω.pow 4)).liminf_eq.symm)]
  refine (lintegral_liminf_le' hYm_meas).trans ?_
  have hle_m (m : ℕ) : ∫⁻ ω in E, ENNReal.ofReal (Ym m ω ^ 4) ∂P ≤
      ENNReal.ofReal (36 * ∫ ω in E, Qm m ω ^ 2 ∂P) := by
    have hYm_lp : MemLp (Ym m) 4 P :=
      memLp_finsetSum _ fun j hj ↦ memLp_finsetSum _ fun i _ ↦ by
        have hB4 := memLp_coord_sub hB (hρ_m m (Nat.le_succ j)) i 4
        have hj' := Finset.mem_range.mp hj
        exact hB4.of_le_mul (c := K)
          (((hb_m m i j hj').mono (ℱ.le _)).aestronglyMeasurable.mul hB4.aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hb_bdd m i j ω hj') (norm_nonneg _))
    have hint4 : IntegrableOn (fun ω ↦ Ym m ω ^ 4) E P :=
      (hYm_lp.integrable_norm_pow (by norm_num)).integrableOn.mono'
        (hYm_lp.aestronglyMeasurable.pow 4).restrict (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, pow_four_eq_abs_pow_four])
    rw [← ofReal_integral_eq_lintegral_ofReal hint4 (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (setIntegral_pow_four_grid_le hB (hρ_m m) (hρ_s m) (hb_m m) (hb_bdd m) hE)
  exact (liminf_le_liminf (.of_forall hle_m)).trans_eq
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hRHS_lim).liminf_eq

private lemma setIntegral_pow_four_indepMultiIto_sub_le [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P) :
    Integrable (fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) P ∧
      ∀ E, MeasurableSet[ℱ s] E →
        ∫ ω in E, (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4 ∂P ≤
          36 * ∫ ω in E, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  let H' (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := if u ∈ Set.Ioc s t then H i u ω else 0
  have hH'_eq (i : ι) : H' i =
      (fun u ω ↦ if u ≤ t then H i u ω else 0) - (fun u ω ↦ if u ≤ s then H i u ω else 0) := by
    ext u ω; dsimp only [H', Pi.sub_apply]
    by_cases hus : u ≤ s
    · simp [hus, hus.trans hst, show u ∉ Set.Ioc s t from fun h ↦ h.1.not_ge hus]
    · have hgt : s < u := lt_of_not_ge hus
      by_cases hut : u ≤ t <;> simp [Set.mem_Ioc, hus, hgt, hut]
  have hH' (i : ι) : BrownianIntegrable ℱ P (H' i) :=
    hH'_eq i ▸ ((hH i).ite_le_const t).sub ((hH i).ite_le_const s)
  let H₀ (k : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := max (-(k : ℝ)) (min (k : ℝ) (H' i u ω))
  have hcl (i : ι) := clamp_brownianIntegrable_tendsto_L2 (hH' i) t
  have hconv (p : Bool × ι) : TendstoInMeasure P
      (fun k ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H₀ k p.2) t ω
        else itoQuadVar (H₀ k p.2) t ω) atTop
      (fun ω ↦ if p.1 then (hB.coord_isFilteredPreBrownianReal p.2).itoIntegral (H' p.2) t ω
        else itoQuadVar (H' p.2) t ω) := by
    rcases p with ⟨false | true, i⟩
    · exact tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun k ↦ ((hcl i).2.2.1 k).memLp_timeMeasure t) ((hH' i).memLp_timeMeasure t) (hcl i).2.2.2
    · refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (OfNat.ofNat_ne_zero 2)
        ((hcl i).2.2.2.congr fun k ↦ ?_)
      change eLpNorm (Function.uncurry (H₀ k i - H' i)) 2 _ = _
      rw [← (hB.coord_isFilteredPreBrownianReal i).eLpNorm_itoIntegral_eq (hc i)
        (((hcl i).2.2.1 k).sub (hH' i)) t]
      exact eLpNorm_congr_ae (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist
        (hc i) ((hcl i).2.2.1 k) (hH' i)).ae_eq_eval t)
  obtain ⟨φ, -, hsub⟩ := exists_subseq_forall_tendsto_ae (Finset.univ : Finset (Bool × ι))
    fun p _ ↦ hconv p
  let Hc (m : ℕ) (i : ι) := H₀ (φ m) i
  have hHc_zero_s (m : ℕ) :
      (∀ᵐ ω ∂P, indepMultiIto hB (Hc m) s ω = 0) ∧ ∀ ω, multiItoQuadVar (Hc m) s ω = 0 := by
    have h0 (i : ι) (u : ℝ≥0) (hu : u ≤ s) (ω : Ω) : Hc m i u ω = 0 := by
      have : H' i u ω = 0 := ite_eq_right fun h ↦ h.1.not_ge hu
      simp [Hc, H₀, this]
    refine ⟨?_, fun ω ↦ by
      rw [multiItoQuadVar_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [itoQuadVar_apply]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [h0 i u hu.2 ω, zero_pow two_ne_zero]⟩
    have hi (i : ι) :
        ∀ᵐ ω ∂P, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (Hc m i) s ω = 0 := by
      have hzero : (fun u ω ↦ if u ≤ s then Hc m i u ω else 0) = 0 := by
        ext u ω; by_cases hu : u ≤ s <;> simp [hu, h0 i u]
      filter_upwards [((hB.coord_isFilteredPreBrownianReal i).itoIntegral_indicator_Iic_indist
        (hc i) ((hcl i).2.2.1 (φ m)) s).ae_eq_eval s,
        ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist (hc i)).ae_eq_eval s]
        with ω h1 h2
      rw [min_self] at h1; rw [← h1, hzero, h2]; rfl
    filter_upwards [ae_all_iff.mpr hi] with ω hω
    simp [indepMultiIto_apply, hω]
  have hM_ae : ∀ᵐ ω ∂P, Tendsto
      (fun m ↦ indepMultiIto hB (Hc m) t ω - indepMultiIto hB (Hc m) s ω) atTop
      (𝓝 (indepMultiIto hB H t ω - indepMultiIto hB H s ω)) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hsub (true, i) (Finset.mem_univ _),
      indepMultiIto_indicator_Ioc_ae_eq hB hc hH hst,
      ae_all_iff.mpr fun m ↦ (hHc_zero_s m).1] with ω hω heq h0
    rw [← heq, indepMultiIto_apply]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ hω i).congr fun m ↦ by
      rw [h0 m, sub_zero, indepMultiIto_apply]; rfl
  have hQ_ae : ∀ᵐ ω ∂P, Tendsto
      (fun m ↦ multiItoQuadVar (Hc m) t ω - multiItoQuadVar (Hc m) s ω) atTop
      (𝓝 (multiItoQuadVar H t ω - multiItoQuadVar H s ω)) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hsub (false, i) (Finset.mem_univ _),
      multiItoQuadVar_indicator_Ioc_ae_eq hH hst] with ω hω heq
    rw [← heq, multiItoQuadVar_apply]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ hω i).congr fun m ↦ by
      rw [(hHc_zero_s m).2 ω, sub_zero, multiItoQuadVar_apply]; rfl
  have hQ_dom (m : ℕ) : ∀ᵐ ω ∂P,
      0 ≤ multiItoQuadVar (Hc m) t ω - multiItoQuadVar (Hc m) s ω ∧
        multiItoQuadVar (Hc m) t ω - multiItoQuadVar (Hc m) s ω ≤
          multiItoQuadVar H t ω - multiItoQuadVar H s ω := by
    filter_upwards [multiItoQuadVar_indicator_Ioc_ae_eq hH hst,
      ae_all_iff.mpr fun i ↦ (hH' i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω heq hsq
    rw [(hHc_zero_s m).2 ω, sub_zero, ← heq]
    refine ⟨multiItoQuadVar_nonneg _ t ω, ?_⟩
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on
      ((hsq i t).mono' (((((hcl i).1 (φ m)).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
        (.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq.mpr ((hcl i).2.1 (φ m) u ω).2))
      (hsq i t) measurableSet_Ioc fun u _ ↦ sq_le_sq.mpr ((hcl i).2.1 (φ m) u ω).2
  have hlint_le (E : Set Ω) (hE : MeasurableSet[ℱ s] E) :
      ∫⁻ ω in E, ENNReal.ofReal
        ((indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) ∂P ≤
      ENNReal.ofReal (36 * ∫ ω in E, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P) := by
    have hRHS : Tendsto (fun m ↦ 36 * ∫ ω in E,
        (multiItoQuadVar (Hc m) t ω - multiItoQuadVar (Hc m) s ω) ^ 2 ∂P) atTop
        (𝓝 (36 * ∫ ω in E, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P)) :=
      Tendsto.const_mul 36 (tendsto_integral_of_dominated_convergence
        (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2)
        (fun m ↦ (((((isStronglyPredictable_multiItoQuadVar fun i ↦
          (hcl i).1 (φ m)).stronglyAdapted t).mono (ℱ.le t)).sub
          (((isStronglyPredictable_multiItoQuadVar fun i ↦
            (hcl i).1 (φ m)).stronglyAdapted s).mono (ℱ.le s))).pow 2
          ).aestronglyMeasurable.restrict)
        hQ2.integrableOn
        (fun m ↦ ae_restrict_of_ae ((hQ_dom m).mono fun _ hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hω.1 hω.2 2))
        (ae_restrict_of_ae (hQ_ae.mono fun _ hω ↦ hω.pow 2)))
    have hMc_meas (m : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal
        ((indepMultiIto hB (Hc m) t ω - indepMultiIto hB (Hc m) s ω) ^ 4)) (P.restrict E) :=
      (((((hB.martingale_indepMultiIto hc (fun i ↦ (hcl i).2.2.1 (φ m))).stronglyAdapted t).mono
        (ℱ.le t)).sub
      (((hB.martingale_indepMultiIto hc (fun i ↦ (hcl i).2.2.1 (φ m))).stronglyAdapted s).mono
        (ℱ.le s))).pow 4).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_congr_ae ((ae_restrict_of_ae hM_ae).mono fun _ hω ↦
      (ENNReal.continuous_ofReal.tendsto _ |>.comp (hω.pow 4)).liminf_eq.symm)]
    exact ((lintegral_liminf_le' hMc_meas).trans (liminf_le_liminf (.of_forall fun m ↦
      lintegral_pow_four_bounded_le hB hc (Nat.cast_nonneg (φ m))
        (fun i ↦ (hcl i).1 (φ m)) (fun i u ω ↦ ((hcl i).2.1 (φ m) u ω).1) hst hE))).trans_eq
      (ENNReal.continuous_ofReal.tendsto _ |>.comp hRHS).liminf_eq
  have hM4_sm : StronglyMeasurable
      (fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) :=
    ((((hB.martingale_indepMultiIto hc hH).stronglyAdapted t).mono (ℱ.le t)).sub
      (((hB.martingale_indepMultiIto hc hH).stronglyAdapted s).mono (ℱ.le s))).pow 4
  have hM4_int : Integrable
      (fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) P := by
    refine ⟨hM4_sm.aestronglyMeasurable, ?_⟩
    have huniv := hlint_le univ MeasurableSet.univ
    rw [Measure.restrict_univ] at huniv
    rw [hasFiniteIntegral_def, lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]]
    exact huniv.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hM4_int, fun E hE ↦ ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    hM4_sm.aestronglyMeasurable.restrict]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) (hlint_le E hE)

/-- **Fourth-moment integrability of multidimensional Itô integral increments**: for `s ≤ t`, if
the quadratic-variation increment `multiItoQuadVar H t - multiItoQuadVar H s` belongs to `L²(P)`,
then `(indepMultiIto hB H t - indepMultiIto hB H s) ^ 4` is `P`-integrable. -/
theorem IsFilteredIndepPreBrownian.integrable_pow_four_indepMultiIto_sub [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P) :
    Integrable (fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4) P :=
  (setIntegral_pow_four_indepMultiIto_sub_le hB hc hH hst hQ2).1

/-- **`L⁴(P)` membership of multidimensional Itô integral increments** under square-integrable
quadratic-variation increment (`s ≤ t`). -/
theorem IsFilteredIndepPreBrownian.memLp_four_indepMultiIto_sub [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P) :
    MemLp (fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω) 4 P := by
  have hsm : StronglyMeasurable
      (fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω) :=
    (((hB.martingale_indepMultiIto hc hH).stronglyAdapted t).mono (ℱ.le t)).sub
      (((hB.martingale_indepMultiIto hc hH).stronglyAdapted s).mono (ℱ.le s))
  rw [← integrable_norm_rpow_iff hsm.aestronglyMeasurable (by norm_num) ENNReal.ofNat_ne_top]
  refine (hB.integrable_pow_four_indepMultiIto_sub hc hH hst hQ2).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, pow_four_eq_abs_pow_four]

/-- **Unconditional $p = 4$ Burkholder–Davis–Gundy inequality with constant `36`** for
multidimensional Itô integral increments (`s ≤ t`). -/
theorem IsFilteredIndepPreBrownian.integral_pow_four_indepMultiIto_sub_le [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P) :
    ∫ ω, (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4 ∂P ≤
      36 * ∫ ω, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P := by
  have h := (setIntegral_pow_four_indepMultiIto_sub_le hB hc hH hst hQ2).2 univ
    MeasurableSet.univ
  simpa only [Measure.restrict_univ] using h

/-- **Conditional $p = 4$ Burkholder–Davis–Gundy inequality with constant `36`** for
multidimensional Itô integral increments given `ℱ s` (`s ≤ t`). -/
theorem IsFilteredIndepPreBrownian.condExp_pow_four_indepMultiIto_sub_ae_le [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i))
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2) P) :
    P[fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4 | ℱ s] ≤ᵐ[P]
      fun ω ↦ 36 * P[fun ω' ↦ (multiItoQuadVar H t ω' - multiItoQuadVar H s ω') ^ 2 | ℱ s] ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨hM4, hset⟩ := setIntegral_pow_four_indepMultiIto_sub_le hB hc hH hst hQ2
  let lhs := P[fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4 | ℱ s]
  let rhs := fun ω ↦
    36 * P[fun ω' ↦ (multiItoQuadVar H t ω' - multiItoQuadVar H s ω') ^ 2 | ℱ s] ω
  have hlhs_int : Integrable lhs P := integrable_condExp
  have hrhs_int : Integrable rhs P := integrable_condExp.const_mul 36
  let A : Set Ω := {ω | rhs ω < lhs ω}
  have hA_meas : MeasurableSet[ℱ s] A :=
    measurableSet_lt (stronglyMeasurable_condExp.const_mul 36).measurable
      stronglyMeasurable_condExp.measurable
  have hA_amb : MeasurableSet A := ℱ.le s A hA_meas
  have hint_le : ∫ ω in A, lhs ω ∂P ≤ ∫ ω in A, rhs ω ∂P :=
    calc ∫ ω in A, lhs ω ∂P
        = ∫ ω in A, (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 4 ∂P :=
          setIntegral_condExp (ℱ.le s) hM4 hA_meas
      _ ≤ 36 * ∫ ω in A, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ^ 2 ∂P := hset A hA_meas
      _ = 36 * ∫ ω in A,
            P[fun ω' ↦ (multiItoQuadVar H t ω' - multiItoQuadVar H s ω') ^ 2 | ℱ s] ω ∂P := by
          rw [setIntegral_condExp (ℱ.le s) hQ2 hA_meas]
      _ = ∫ ω in A, rhs ω ∂P := (integral_const_mul 36 _).symm
  have hdiff_le : ∫ ω in A, (lhs ω - rhs ω) ∂P ≤ 0 := by
    rw [integral_sub hlhs_int.integrableOn hrhs_int.integrableOn]; linarith
  have hdiff_zero : ∀ᵐ ω ∂(P.restrict A), lhs ω - rhs ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hA_amb).mono fun _ (hω : rhs _ < lhs _) ↦ sub_nonneg.mpr hω.le)
      (hlhs_int.sub hrhs_int).integrableOn).mp
      (le_antisymm hdiff_le
        (setIntegral_nonneg hA_amb fun _ (hω : rhs _ < lhs _) ↦ sub_nonneg.mpr hω.le))
  have hempty : ∀ᵐ ω ∂(P.restrict A), False := by
    filter_upwards [hdiff_zero, ae_restrict_mem hA_amb] with _ h0 (hlt : rhs _ < lhs _)
    linarith
  have hA_null : P A = 0 := by
    have h0 : (P.restrict A) univ = 0 := by simpa using ae_iff.mp hempty
    rwa [Measure.restrict_apply_univ] at h0
  exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hA_null) fun _ hω ↦ not_lt.mp hω

private lemma isFilteredIndepPreBrownian_unit_bdg {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S f _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · simp
    · have hS : S = {()} := by ext u; cases u; simp [show () ∈ S by cases x; exact hx]
      subst hS; simp only [Finset.mem_singleton, Finset.prod_singleton]
      congr 1; ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ h () trivial, fun h u _ ↦ by cases u; exact h⟩
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) fun A ⟨E, hE, hAE⟩ ↦ ?_
    exact ⟨(fun x _ ↦ x : ℝ → Unit → ℝ) ⁻¹' E,
      (Measurable.of_eval fun _ ↦ measurable_id) hE, hAE⟩

end CondBdgFour

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section OneDimBdgFour

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

/-- **Fourth-moment integrability of 1D Brownian Itô integral increments** (`s ≤ t`). -/
theorem integrable_pow_four_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H t ω - itoQuadVar H s ω) ^ 2) P) :
    Integrable (fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 4) P := by
  let hB := ProbabilityTheory.isFilteredIndepPreBrownian_unit_bdg hW
  simpa only [indepMultiIto_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton] using hB.integrable_pow_four_indepMultiIto_sub
      (fun _ ↦ hc) (fun _ ↦ hH) hst (by simpa [multiItoQuadVar_apply] using hQ2)

/-- **`L⁴(P)` membership of 1D Brownian Itô integral increments** (`s ≤ t`). -/
theorem memLp_four_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H t ω - itoQuadVar H s ω) ^ 2) P) :
    MemLp (fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω) 4 P := by
  let hB := ProbabilityTheory.isFilteredIndepPreBrownian_unit_bdg hW
  simpa only [indepMultiIto_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton] using hB.memLp_four_indepMultiIto_sub
      (fun _ ↦ hc) (fun _ ↦ hH) hst (by simpa [multiItoQuadVar_apply] using hQ2)

/-- **Unconditional 1D $p = 4$ Burkholder–Davis–Gundy inequality with constant `36`** (`s ≤ t`). -/
theorem integral_pow_four_itoIntegral_sub_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H t ω - itoQuadVar H s ω) ^ 2) P) :
    ∫ ω, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 4 ∂P ≤
      36 * ∫ ω, (itoQuadVar H t ω - itoQuadVar H s ω) ^ 2 ∂P := by
  let hB := ProbabilityTheory.isFilteredIndepPreBrownian_unit_bdg hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.integral_pow_four_indepMultiIto_sub_le
      (fun _ ↦ hc) (fun _ ↦ hH) hst (by simpa [multiItoQuadVar_apply] using hQ2)

/-- **Conditional 1D $p = 4$ Burkholder–Davis–Gundy inequality with constant `36`** given `ℱ s`
(`s ≤ t`). -/
theorem condExp_pow_four_itoIntegral_sub_ae_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hQ2 : Integrable (fun ω ↦ (itoQuadVar H t ω - itoQuadVar H s ω) ^ 2) P) :
    P[fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 4 | ℱ s] ≤ᵐ[P]
      fun ω ↦ 36 * P[fun ω' ↦ (itoQuadVar H t ω' - itoQuadVar H s ω') ^ 2 | ℱ s] ω := by
  let hB := ProbabilityTheory.isFilteredIndepPreBrownian_unit_bdg hW
  simpa only [indepMultiIto_apply, multiItoQuadVar_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton] using
    hB.condExp_pow_four_indepMultiIto_sub_ae_le
      (fun _ ↦ hc) (fun _ ↦ hH) hst (by simpa [multiItoQuadVar_apply] using hQ2)

end OneDimBdgFour

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
