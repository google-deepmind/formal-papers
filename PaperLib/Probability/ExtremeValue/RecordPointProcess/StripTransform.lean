module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.FiniteBoxPGF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# Single-Strip Exponential-Horizon Laplace–PGF Identity

This module integrates the finite-box Poisson record-count probability generating functions from
`FiniteBoxPGF` against an independent exponential horizon `s ~ expMeasure (Real.exp (-b))`,
yielding the single-strip recursion step (`singleStrip_integral_identity`) for Resnick's (§4.1–4.4)
canonical record-value Poisson theorem.

## Main declarations

- `ProbabilityTheory.singleStrip_integral_identity`: single-strip exponential-horizon transform
  integrating the finite-box Poisson record PGF against `expMeasure (Real.exp (-b))`.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Single-strip exponential-horizon transform -/

section StripRecursion

private lemma multichoose_nonneg_of_pos {u : ℝ} (hu : 0 < u) (k : ℕ) :
    0 ≤ Ring.multichoose u k := by
  rw [← prod_one_add_div_eq_multichoose]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have h1 : 1 + (u - 1) / ((j : ℝ) + 1) = (u + (j : ℝ)) / ((j : ℝ) + 1) := by
    field_simp [hj.ne']; ring
  rw [h1]
  positivity

private lemma lintegral_exp_pow_div_factorial {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (k : ℕ) :
    ∫⁻ s : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-(r * s)) * (c * s) ^ k / (k ! : ℝ)) =
      ENNReal.ofReal (c ^ k / r ^ (k + 1)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-(r * s)) * (c * s) ^ k / (k ! : ℝ)) (Ioi 0) := by
    have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun s : ℝ ↦ (c ^ k / (r * (k ! : ℝ))) * s ^ k)).mp
      ((TauCeti.Probability.integrable_pow_expMeasure hr k).const_mul _)
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_pow]
    have hr0 : r ≠ 0 := hr.ne'
    have hfac : (k ! : ℝ) ≠ 0 := by positivity
    field_simp [hr0, hfac]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.le
      positivity)]
  congr 1
  have heq := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr
    (fun s : ℝ ↦ (c ^ k / (r * (k ! : ℝ))) * s ^ k)
  rw [integral_const_mul, TauCeti.Probability.integral_pow_expMeasure hr k] at heq
  have hcongr : ∫ s in Ioi 0, Real.exp (-(r * s)) * (c * s) ^ k / (k ! : ℝ) =
      ∫ s in Ioi 0, (r * Real.exp (-(r * s))) • ((c ^ k / (r * (k ! : ℝ))) * s ^ k) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [smul_eq_mul, mul_pow]
    have hr0 : r ≠ 0 := hr.ne'
    have hfac : (k ! : ℝ) ≠ 0 := by positivity
    field_simp [hr0, hfac]
  rw [hcongr, ← heq]
  have hr0 : r ≠ 0 := hr.ne'
  have hfac : (k ! : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hr0, hfac]

/-- **Single-strip exponential-horizon Laplace–PGF identity.** Integrating the joint
Laplace–PGF transform of the finite-box strip `(0, s) × (a, b]` against an independent exponential
horizon `s ~ expMeasure (Real.exp (-b))` yields
`ENNReal.ofReal (Real.exp (-a) / (θ + Real.exp (-a)) * Real.exp (-(1 - u) * (b - a)))`. -/
theorem singleStrip_integral_identity {a b : ℝ} (hab : a < b)
    {θ : ℝ} (hθ : 0 ≤ θ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let B : ℝ := Real.exp (-b)
    let A : ℝ := Real.exp (-a)
    let Φ : ℝ → ℝ≥0∞ := fun s ↦
      if hs : 0 < s then
        ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(θ *
            (min (ENNReal.ofReal s)
              (∫⁻ t : Set.Ioi (0 : ℝ),
                {t | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue)).toReal))) *
            ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)
          ∂((timeLebesgue.restrict (Iio ⟨s, hs⟩)).prod
              (expValueMeasure.restrict (Ioc a b))).finitePoissonLawOf
      else 0
    ∫⁻ s, Φ s ∂expMeasure B =
      ENNReal.ofReal (A / (θ + A) * Real.exp (-(1 - u) * (b - a))) := by
  intro B A Φ
  let Δ : ℝ := A - B
  have hB : 0 < B := Real.exp_pos (-b)
  have hA : 0 < A := Real.exp_pos (-a)
  have hΔ : 0 < Δ := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hBA : B + Δ = A := by simp [B, A, Δ]
  have hΔ_lt_A : Δ / A < 1 := (div_lt_one hA).mpr (by linarith)
  have hΔ_div_nonneg : 0 ≤ Δ / A := div_nonneg hΔ.le hA.le
  have h1_sub : 1 - Δ / A = B / A := by
    have hA0 : A ≠ 0 := hA.ne'
    field_simp [hA0]; linarith
  have hB_div_A : B / A = Real.exp (-(b - a)) := by
    simp only [B, A, ← Real.exp_sub]; congr 1; ring
  have hseries : ∑' k : ℕ, ENNReal.ofReal (B / A * (Δ / A) ^ k * Ring.multichoose u k) =
      ENNReal.ofReal (Real.exp (-(1 - u) * (b - a))) := by
    have hhs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := u) (x := Δ / A)
      (by rw [abs_of_nonneg hΔ_div_nonneg]; exact hΔ_lt_A)).mul_left (B / A)
    have hnn (k : ℕ) : 0 ≤ B / A * (Δ / A) ^ k * Ring.multichoose u k :=
      mul_nonneg (mul_nonneg (div_nonneg hB.le hA.le) (pow_nonneg hΔ_div_nonneg k))
        (multichoose_nonneg_of_pos hu0 k)
    have hhs' : HasSum (fun k : ℕ ↦ B / A * (Δ / A) ^ k * Ring.multichoose u k)
        (B / A * (1 / (1 - Δ / A) ^ u)) := by
      refine hhs.congr_fun fun k ↦ by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs'.summable, hhs'.tsum_eq]
    congr 1
    rw [h1_sub, hB_div_A, one_div, ← Real.rpow_neg (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hexp_split (s : ℝ) (hs : 0 < s) (y : ℝ≥0∞) (hy : y ≤ ENNReal.ofReal s) :
      ENNReal.ofReal (Real.exp (-(θ * y.toReal))) +
          ∫⁻ x in Ioo 0 s,
            ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
              {x : ℝ | ENNReal.ofReal x ≤ y}.indicator 1 x = 1 := by
    have hy_lt : y < ∞ := lt_of_le_of_lt hy ENNReal.ofReal_lt_top
    have hy_nonneg : 0 ≤ y.toReal := ENNReal.toReal_nonneg
    have hy_le_s : y.toReal ≤ s := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
      rwa [ENNReal.toReal_ofReal hs.le] at this
    have hmeas_set : MeasurableSet {x : ℝ | ENNReal.ofReal x ≤ y} :=
      measurableSet_le ENNReal.measurable_ofReal measurable_const
    have hfun_eq : (fun x : ℝ ↦ ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
        {x : ℝ | ENNReal.ofReal x ≤ y}.indicator 1 x) =
        {x : ℝ | ENNReal.ofReal x ≤ y}.indicator
          (fun x ↦ ENNReal.ofReal (θ * Real.exp (-(θ * x)))) := by
      funext x; by_cases hx : ENNReal.ofReal x ≤ y <;> simp [hx]
    rw [hfun_eq, lintegral_indicator hmeas_set, Measure.restrict_restrict hmeas_set]
    have hset_ae : (({x : ℝ | ENNReal.ofReal x ≤ y} ∩ Ioo 0 s) : Set ℝ) =ᵐ[volume]
        Ioo 0 y.toReal := by
      have hsub1 : Ioo 0 y.toReal ⊆ {x : ℝ | ENNReal.ofReal x ≤ y} ∩ Ioo 0 s := by
        intro x ⟨hx0, hxy⟩
        refine ⟨?_, hx0, lt_of_lt_of_le hxy hy_le_s⟩
        simpa [ENNReal.ofReal_toReal hy_lt.ne] using ENNReal.ofReal_le_ofReal hxy.le
      have hsub2 : {x : ℝ | ENNReal.ofReal x ≤ y} ∩ Ioo 0 s ⊆ Ioc 0 y.toReal := by
        intro x ⟨hxy, hx0, _⟩
        refine ⟨hx0, ?_⟩
        have := ENNReal.toReal_mono hy_lt.ne hxy
        rwa [ENNReal.toReal_ofReal hx0.le] at this
      have hsymm : symmDiff ({x : ℝ | ENNReal.ofReal x ≤ y} ∩ Ioo 0 s) (Ioo 0 y.toReal) ⊆
          {y.toReal} := by
        intro x hx
        rw [mem_symmDiff] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hxIoc := hsub2 h1
          have : x = y.toReal := le_antisymm hxIoc.2 (not_lt.mp fun hlt ↦ h2 ⟨hxIoc.1, hlt⟩)
          exact this ▸ mem_singleton _
        · exact (h2 (hsub1 h1)).elim
      exact ae_eq_set.mpr ⟨measure_mono_null (subset_union_left.trans hsymm) Real.volume_singleton,
        measure_mono_null (subset_union_right.trans hsymm) Real.volume_singleton⟩
    rw [Measure.restrict_congr_set hset_ae]
    have hint_real : ∫ x in Ioo 0 y.toReal, θ * Real.exp (-(θ * x)) =
        1 - Real.exp (-(θ * y.toReal)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy_nonneg]
      have hderiv : ∀ x ∈ uIcc 0 y.toReal,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-(θ * t))) (θ * Real.exp (-(θ * x))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ -(θ * t)) (-θ) x := by
          have h1' : HasDerivAt (fun t : ℝ ↦ (-θ) * t) (-θ) x := by
            simpa using (hasDerivAt_id x).const_mul (-θ)
          refine h1'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
          ring
        have h2 := (Real.hasDerivAt_exp (-(θ * x))).comp x h1
        have h3 := h2.neg
        have hfun : (fun t : ℝ ↦ -Real.exp (-(θ * t))) = -Real.exp ∘ fun t : ℝ ↦ -(θ * t) := rfl
        rw [hfun]
        convert h3 using 1; ring
      have hint_ivl : IntervalIntegrable (fun x : ℝ ↦ θ * Real.exp (-(θ * x))) volume 0 y.toReal :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl, mul_zero, neg_zero,
        Real.exp_zero]
      ring
    have hint_on : IntegrableOn (fun x : ℝ ↦ θ * Real.exp (-(θ * x))) (Ioo 0 y.toReal) := by
      refine (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦
          mul_nonneg hθ (Real.exp_pos _).le),
      hint_real, ← ENNReal.ofReal_add (Real.exp_pos _).le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hy_nonneg))))]
    simp
  have hPhi_add (s : ℝ) (hs : 0 < s) :
      Φ s + ∫⁻ x in Ioo 0 s,
          ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
              Ring.multichoose u k)) =
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k) := by
    let Λ_box : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      (timeLebesgue.restrict (Iio ⟨s, hs⟩)).prod (expValueMeasure.restrict (Ioc a b))
    let Y_strip : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
      min (ENNReal.ofReal s)
        (∫⁻ t : Set.Ioi (0 : ℝ),
          {t | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue)
    let U : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)
    have hY_meas : Measurable Y_strip := by
      have hstrip_m : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          ∫⁻ t : Set.Ioi (0 : ℝ),
            {t | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue := by
        let ratPos : {q : ℚ // 0 < q} → Set.Ioi (0 : ℝ) := fun q ↦
          ⟨(q.val : ℝ), show (0 : ℝ) < (q.val : ℝ) by exact_mod_cast q.property⟩
        let S : Set (Measure (Set.Ioi (0 : ℝ) × ℝ) × Set.Ioi (0 : ℝ)) :=
          {p | p.1 (Iio p.2 ×ˢ Ioc a b) = 0}
        have hS : MeasurableSet S := by
          have hrat : S = ⋂ q : {q : ℚ // 0 < q},
              {p : Measure (Set.Ioi (0 : ℝ) × ℝ) × Set.Ioi (0 : ℝ) |
                p.2 ≤ ratPos q ∨ p.1 (Iio (ratPos q) ×ˢ Ioc a b) = 0} := by
            ext ⟨ξ, t⟩
            simp only [S, mem_ofPred_eq, mem_iInter]
            constructor
            · intro h0 q
              by_cases hqt : t ≤ ratPos q
              · exact Or.inl hqt
              · refine Or.inr (le_antisymm ((measure_mono ?_).trans_eq h0) zero_le)
                exact Set.prod_mono (Iio_subset_Iio (le_of_not_ge hqt)) Subset.rfl
            · intro hall
              have hcov : Iio t ×ˢ Ioc a b =
                  ⋃ (q : {q : ℚ // 0 < q}) (_ : ratPos q < t), Iio (ratPos q) ×ˢ Ioc a b := by
                ext ⟨r, z⟩
                simp only [mem_prod, mem_Iio, mem_Ioc, mem_iUnion]
                constructor
                · rintro ⟨hrt, hzu⟩
                  obtain ⟨q, hrq, hqt⟩ := exists_rat_btwn (show (r : ℝ) < t from hrt)
                  have hqpos : (0 : ℚ) < q := by
                    have : (0 : ℝ) < (q : ℝ) := lt_trans r.property hrq
                    exact_mod_cast this
                  exact ⟨⟨q, hqpos⟩, hqt, hrq, hzu⟩
                · rintro ⟨q, hqt, hrq, hzu⟩
                  exact ⟨lt_trans hrq hqt, hzu⟩
              rw [hcov, measure_iUnion_null_iff]
              intro q
              rw [measure_iUnion_null_iff]
              intro hqt
              rcases hall q with hle | h0
              · exact (not_le_of_gt hqt hle).elim
              · exact h0
          rw [hrat]
          refine MeasurableSet.iInter fun q ↦ ?_
          exact (measurableSet_le measurable_snd measurable_const).union
            (measurableSet_eq_fun ((Measure.measurable_coe
              (measurableSet_Iio.prod measurableSet_Ioc)).comp measurable_fst) measurable_const)
        have heq : (fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
            ∫⁻ t : Set.Ioi (0 : ℝ),
              {t | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue) =
            fun ξ ↦ ∫⁻ t : Set.Ioi (0 : ℝ), S.indicator 1 (ξ, t) ∂timeLebesgue := by
          funext ξ
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : ξ (Iio t ×ˢ Ioc a b) = 0 <;> simp [S, ht]
        rw [heq]
        exact (measurable_const.indicator hS).lintegral_prod_right'
      exact measurable_const.min hstrip_m
    have hU_meas : Measurable U :=
      ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
        (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
          ((Measure.measurable_coe MeasurableSet.univ).comp measurable_recordValueMeasureLoc))))
    have hΦs : Φ s = ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(θ * (Y_strip ξ).toReal))) * U ξ
        ∂Λ_box.finitePoissonLawOf := by
      simp [Φ, hs, Λ_box, Y_strip, U]
    have h2nd :
        ∫⁻ x in Ioo 0 s,
            ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
              (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
                Ring.multichoose u k)) =
          ∫⁻ ξ, (∫⁻ x in Ioo 0 s,
              ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
                {x : ℝ | ENNReal.ofReal x ≤ Y_strip ξ}.indicator 1 x) * U ξ
            ∂Λ_box.finitePoissonLawOf := by
      have hcongr_x : ∀ x ∈ Ioo 0 s,
          ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
              Ring.multichoose u k)) =
          ∫⁻ ξ, ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            {x : ℝ | ENNReal.ofReal x ≤ Y_strip ξ}.indicator 1 x * U ξ
            ∂Λ_box.finitePoissonLawOf := by
        intro x ⟨hx0, hxs⟩
        have hbox := lintegral_finiteBox_record_pgf_gt hab ⟨s, hs⟩ (x := ⟨x, hx0⟩) hxs hu0 hu1
        rw [← hbox, ← lintegral_const_mul _ (by
          refine Measurable.indicator hU_meas ?_
          exact measurableSet_eq_fun
            (Measure.measurable_coe (measurableSet_Iio.prod measurableSet_Ioc)) measurable_const)]
        refine lintegral_congr fun ξ ↦ ?_
        have hiff : ENNReal.ofReal x ≤ Y_strip ξ ↔ ξ (Iio ⟨x, hx0⟩ ×ˢ Ioc a b) = 0 := by
          simp only [Y_strip, le_min_iff, firstExceedTime_strip_gt_iff ξ ⟨x, hx0⟩]
          exact and_iff_right (ENNReal.ofReal_le_ofReal hxs.le)
        by_cases h0 : ξ (Iio ⟨x, hx0⟩ ×ˢ Ioc a b) = 0
        · have hle : ENNReal.ofReal x ≤ Y_strip ξ := hiff.mpr h0
          simp [h0, hle, U]
        · have hnot : ¬ (ENNReal.ofReal x ≤ Y_strip ξ) := mt hiff.mp h0
          simp [h0, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_x]
      have hjoint : Measurable fun p : ℝ × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          ENNReal.ofReal (θ * Real.exp (-(θ * p.1))) *
            {q : ℝ × Measure (Set.Ioi (0 : ℝ) × ℝ) | ENNReal.ofReal q.1 ≤ Y_strip q.2}.indicator
              1 p * U p.2 := by
        have hS : MeasurableSet {q : ℝ × Measure (Set.Ioi (0 : ℝ) × ℝ) |
            ENNReal.ofReal q.1 ≤ Y_strip q.2} :=
          measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst)
            (hY_meas.comp measurable_snd)
        have h1 : Measurable fun p : ℝ × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
            ENNReal.ofReal (θ * Real.exp (-(θ * p.1))) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst).neg))
        exact (h1.mul (measurable_const.indicator hS)).mul (hU_meas.comp measurable_snd)
      have hΛ_fin : IsFiniteMeasure Λ_box := by
        refine ⟨?_⟩
        rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      rw [lintegral_lintegral_swap hjoint.aemeasurable]
      refine lintegral_congr fun ξ ↦ ?_
      rw [← lintegral_mul_const _ (by
        have hS : MeasurableSet {x : ℝ | ENNReal.ofReal x ≤ Y_strip ξ} :=
          measurableSet_le ENNReal.measurable_ofReal measurable_const
        exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))).mul
            (measurable_const.indicator hS))]
    rw [hΦs, h2nd, ← lintegral_add_left]
    · have hcomb : (fun ξ ↦ ENNReal.ofReal (Real.exp (-(θ * (Y_strip ξ).toReal))) * U ξ +
          (∫⁻ x in Ioo 0 s, ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            {x : ℝ | ENNReal.ofReal x ≤ Y_strip ξ}.indicator 1 x) * U ξ) = U := by
        funext ξ
        rw [← add_mul, hexp_split s hs (Y_strip ξ) (min_le_left _ _), one_mul]
      rw [hcomb]
      exact lintegral_finiteBox_record_pgf_zero hab ⟨s, hs⟩ hu0 hu1
    · exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (ENNReal.measurable_toReal.comp hY_meas)).neg)).mul hU_meas
  have hhm2 : Measurable fun s : ℝ ↦
      ∫⁻ x in Ioo 0 s,
        ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
          (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
            Ring.multichoose u k)) := by
    have heq2 : (fun s : ℝ ↦ ∫⁻ x in Ioo 0 s,
          ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
              Ring.multichoose u k))) =
        fun s : ℝ ↦ ∫⁻ x : ℝ,
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p ↦ ENNReal.ofReal (θ * Real.exp (-(θ * p.2))) *
              (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(p.1 * Δ)) * ((p.1 - p.2) * Δ) ^ k /
                (k ! : ℝ) * Ring.multichoose u k))) (s, x) := by
      funext s
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo 0 s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (s, x) ∈ _ from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (s, x) ∉ _ from hx)]
    rw [heq2]
    refine Measurable.lintegral_prod_right' ?_
    refine Measurable.indicator ?_ ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
    have ha : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (θ * Real.exp (-(θ * p.2))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hb : Measurable fun p : ℝ × ℝ ↦
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(p.1 * Δ)) * ((p.1 - p.2) * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k) :=
      Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
    exact ha.mul hb
  have hPhi_meas : Measurable Φ := by
    have hRHS_lt_top (s : ℝ) (hs : 0 < s) :
        (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k)) < ∞ := by
      have h1 : ∀ k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
            Ring.multichoose u k) ≤
          ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ)) := fun k ↦ by
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
        rw [← prod_one_add_div_eq_multichoose]
        have h_prod_le1 : ∀ n : ℕ, ∏ j ∈ Finset.range n, (1 + (u - 1) / ((j : ℝ) + 1)) ≤ 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_range_succ]
            have h0 : 0 ≤ ∏ j ∈ Finset.range n, (1 + (u - 1) / ((j : ℝ) + 1)) :=
              Finset.prod_nonneg fun j _ ↦ by
                have hj : 0 < (j : ℝ) + 1 := by positivity
                have : 1 + (u - 1) / ((j : ℝ) + 1) = (u + (j : ℝ)) / ((j : ℝ) + 1) := by
                  field_simp [hj.ne']; ring
                rw [this]; positivity
            have h1' : 1 + (u - 1) / ((n : ℝ) + 1) ≤ 1 := by
              have : (u - 1) / ((n : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
                (by positivity)
              linarith
            have h0' : 0 ≤ 1 + (u - 1) / ((n : ℝ) + 1) := by
              have hj : 0 < (n : ℝ) + 1 := by positivity
              have : 1 + (u - 1) / ((n : ℝ) + 1) = (u + (n : ℝ)) / ((n : ℝ) + 1) := by
                field_simp [hj.ne']; ring
              rw [this]; positivity
            calc (∏ j ∈ Finset.range n, (1 + (u - 1) / ((j : ℝ) + 1))) *
                    (1 + (u - 1) / ((n : ℝ) + 1))
                ≤ 1 * (1 + (u - 1) / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right ih h0'
              _ ≤ 1 := by linarith
        exact h_prod_le1 k
      refine lt_of_le_of_lt (tsum_le_tsum h1) ?_
      have hsum' : HasSum (fun k : ℕ ↦ Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ)) 1 := by
        have h0 := TauCeti.Probability.hasSum_pow_poissonMeasure ⟨s * Δ, (mul_pos hs hΔ).le⟩ 1
        have h0' : HasSum (fun k : ℕ ↦
            Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) * (1 : ℝ) ^ k)
            (Real.exp ((1 - 1) * (s * Δ))) := h0
        simpa [one_pow, mul_one, sub_self, zero_mul, Real.exp_zero] using h0'
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum'.summable, hsum'.tsum_eq,
        ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    have hPhi_eq : Φ = fun s : ℝ ↦
        if 0 < s then
          (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
            Ring.multichoose u k)) -
          (∫⁻ x in Ioo 0 s,
            ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
              (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
                Ring.multichoose u k)))
        else 0 := by
      funext s
      by_cases hs : 0 < s
      · simp only [hs, ↓reduceIte]
        have hfin2 : (∫⁻ x in Ioo 0 s,
            ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
              (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
                Ring.multichoose u k))) ≠ ∞ :=
          ne_top_of_le_ne_top (hRHS_lt_top s hs).ne (hPhi_add s hs ▸ le_add_self)
        exact ENNReal.eq_sub_of_add_eq hfin2 (hPhi_add s hs)
      · simp [Φ, hs]
    rw [hPhi_eq]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    have hm1 : Measurable fun s : ℝ ↦
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k) :=
      Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
    exact hm1.sub hhm2
  have hexpPDF_meas : Measurable (exponentialPDF B) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal B)
  have hterm1 :
      ∫⁻ s, (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k)) ∂expMeasure B =
        ENNReal.ofReal (Real.exp (-(1 - u) * (b - a))) := by
    rw [lintegral_tsum (f := fun k s ↦ ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k /
        (k ! : ℝ) * Ring.multichoose u k))
        (fun k ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable),
      ← hseries]
    refine tsum_congr fun k ↦ ?_
    have hk_meas : Measurable fun s : ℝ ↦
        ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) * Ring.multichoose u k) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hexpPDF_meas hk_meas]
    simp only [Pi.mul_apply]
    have hcongr_s : ∫⁻ s : ℝ,
        exponentialPDF B s *
          ENNReal.ofReal (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) *
            Ring.multichoose u k) =
        ENNReal.ofReal (B * Ring.multichoose u k) *
          ∫⁻ s : ℝ in Ioi 0,
            ENNReal.ofReal (Real.exp (-(A * s)) * (Δ * s) ^ k / (k ! : ℝ)) := by
      have hm_inner : Measurable fun s : ℝ ↦
          ENNReal.ofReal (Real.exp (-(A * s)) * (Δ * s) ^ k / (k ! : ℝ)) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [← lintegral_const_mul _ hm_inner, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with s hs0
      by_cases hs : 0 < s
      · rw [Set.indicator_of_mem hs, exponentialPDF_eq, ite_eq_left hs.le,
          ← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (mul_nonneg hB.le (multichoose_nonneg_of_pos hu0 k))]
        congr 1
        have hexp : Real.exp (-(B * s)) * Real.exp (-(s * Δ)) = Real.exp (-(A * s)) := by
          rw [← Real.exp_add]; congr 1; nlinarith [hBA]
        calc B * Real.exp (-(B * s)) *
              (Real.exp (-(s * Δ)) * (s * Δ) ^ k / (k ! : ℝ) * Ring.multichoose u k)
            = B * Ring.multichoose u k *
                ((Real.exp (-(B * s)) * Real.exp (-(s * Δ))) * (Δ * s) ^ k / (k ! : ℝ)) := by
              rw [mul_comm s Δ]; ring
          _ = B * Ring.multichoose u k *
                (Real.exp (-(A * s)) * (Δ * s) ^ k / (k ! : ℝ)) := by rw [hexp]
      · rw [Set.indicator_of_notMem hs]
        have hneg : ¬ (0 ≤ s) := not_le.mpr (lt_of_le_of_ne (not_lt.mp hs) hs0)
        simp [exponentialPDF_eq, hneg]
    rw [hcongr_s, lintegral_exp_pow_div_factorial hA hΔ.le k,
      ← ENNReal.ofReal_mul (mul_nonneg hB.le (multichoose_nonneg_of_pos hu0 k))]
    congr 1
    rw [pow_succ, div_pow]
    have hA0 : A ≠ 0 := hA.ne'
    have hApow : A ^ k ≠ 0 := pow_ne_zero k hA0
    field_simp [hA0, hApow]
  have hterm2 :
      ∫⁻ s, (∫⁻ x in Ioo 0 s,
          ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
            (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
              Ring.multichoose u k))) ∂expMeasure B =
        ENNReal.ofReal (θ / (θ + A) * Real.exp (-(1 - u) * (b - a))) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hexpPDF_meas hhm2]
    simp only [Pi.mul_apply]
    have hstep1 :
        ∫⁻ s : ℝ, exponentialPDF B s *
            (∫⁻ x in Ioo 0 s,
              ENNReal.ofReal (θ * Real.exp (-(θ * x))) *
                (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
                  Ring.multichoose u k))) =
          ∫⁻ s : ℝ, ∫⁻ x : ℝ,
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
              (fun p ↦ ENNReal.ofReal (B * Real.exp (-(B * p.1))) *
                ENNReal.ofReal (θ * Real.exp (-(θ * p.2))) *
                (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(p.1 * Δ)) * ((p.1 - p.2) * Δ) ^ k /
                  (k ! : ℝ) * Ring.multichoose u k))) (s, x) := by
      refine lintegral_congr fun s ↦ ?_
      rw [← lintegral_const_mul _ (by
        have ha : Measurable fun x : ℝ ↦ ENNReal.ofReal (θ * Real.exp (-(θ * x))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        have hb : Measurable fun x : ℝ ↦
            ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(s * Δ)) * ((s - x) * Δ) ^ k / (k ! : ℝ) *
              Ring.multichoose u k) :=
          Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
        exact ha.mul hb), ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < x ∧ x < s
      · have hs0 : 0 ≤ s := (lt_trans hx.1 hx.2).le
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (s, x) ∈ _ from hx),
          exponentialPDF_eq, ite_eq_left hs0, mul_assoc]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (s, x) ∉ _ from hx)]
    rw [hstep1]
    have hjoint2 : Measurable fun p : ℝ × ℝ ↦
        {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator
          (fun q ↦ ENNReal.ofReal (B * Real.exp (-(B * q.1))) *
            ENNReal.ofReal (θ * Real.exp (-(θ * q.2))) *
            (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(q.1 * Δ)) * ((q.1 - q.2) * Δ) ^ k /
              (k ! : ℝ) * Ring.multichoose u k))) p := by
      refine Measurable.indicator ?_ ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
      have ha : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (B * Real.exp (-(B * q.1))) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      have hb : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (θ * Real.exp (-(θ * q.2))) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      have hc : Measurable fun q : ℝ × ℝ ↦
          ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(q.1 * Δ)) * ((q.1 - q.2) * Δ) ^ k / (k ! : ℝ) *
            Ring.multichoose u k) :=
        Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
      exact (ha.mul hb).mul hc
    rw [lintegral_lintegral_swap hjoint2.aemeasurable]
    have hshift (x : ℝ) :
        (∫⁻ s : ℝ,
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p ↦ ENNReal.ofReal (B * Real.exp (-(B * p.1))) *
              ENNReal.ofReal (θ * Real.exp (-(θ * p.2))) *
              (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(p.1 * Δ)) * ((p.1 - p.2) * Δ) ^ k /
                (k ! : ℝ) * Ring.multichoose u k))) (s, x)) =
        (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (θ * Real.exp (-((θ + A) * x)))) x *
          ENNReal.ofReal (Real.exp (-(1 - u) * (b - a))) := by
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx, ← lintegral_add_right_eq_self _ x]
        have hrew : ∀ y : ℝ,
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
              (fun p ↦ ENNReal.ofReal (B * Real.exp (-(B * p.1))) *
                ENNReal.ofReal (θ * Real.exp (-(θ * p.2))) *
                (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(p.1 * Δ)) * ((p.1 - p.2) * Δ) ^ k /
                  (k ! : ℝ) * Ring.multichoose u k))) (y + x, x) =
            ENNReal.ofReal (θ * Real.exp (-((θ + A) * x))) *
              (Ioi (0 : ℝ)).indicator
                (fun y ↦ ∑' k : ℕ, ENNReal.ofReal (B * Ring.multichoose u k *
                  (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ)))) y := by
          intro y
          by_cases hy : 0 < y
          · have hmem : (y + x, x) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := ⟨hx, by linarith⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy, add_sub_cancel_right]
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB.le (Real.exp_pos _).le)
                (mul_nonneg hθ (Real.exp_pos _).le)),
              ← ENNReal.ofReal_mul (mul_nonneg hθ (Real.exp_pos _).le)]
            congr 1
            have hexp : Real.exp (-(B * (y + x))) * Real.exp (-(θ * x)) *
                  Real.exp (-((y + x) * Δ)) =
                Real.exp (-((θ + A) * x)) * Real.exp (-(A * y)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; nlinarith [hBA]
            calc B * Real.exp (-(B * (y + x))) * (θ * Real.exp (-(θ * x))) *
                  (Real.exp (-((y + x) * Δ)) * (y * Δ) ^ k / (k ! : ℝ) * Ring.multichoose u k)
                = θ * B * Ring.multichoose u k *
                    (Real.exp (-(B * (y + x))) * Real.exp (-(θ * x)) *
                      Real.exp (-((y + x) * Δ))) * (Δ * y) ^ k / (k ! : ℝ) := by
                  rw [mul_comm y Δ]; ring
              _ = θ * B * Ring.multichoose u k *
                    (Real.exp (-((θ + A) * x)) * Real.exp (-(A * y))) *
                    (Δ * y) ^ k / (k ! : ℝ) := by
                  rw [hexp]
              _ = θ * Real.exp (-((θ + A) * x)) *
                    (B * Ring.multichoose u k *
                      (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ))) := by
                  ring
          · have hnot : (y + x, x) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
              intro h; exact hy (by linarith [h.2])
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy, mul_zero]
        simp_rw [hrew]
        have hterm_meas (k : ℕ) : Measurable fun y : ℝ ↦
            ENNReal.ofReal (B * Ring.multichoose u k *
              (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        have hind_tsum_meas : Measurable ((Ioi (0 : ℝ)).indicator fun y : ℝ ↦
            ∑' k : ℕ, ENNReal.ofReal (B * Ring.multichoose u k *
              (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ)))) :=
          (Measurable.tsum hterm_meas).indicator measurableSet_Ioi
        rw [lintegral_const_mul _ hind_tsum_meas, lintegral_indicator measurableSet_Ioi,
          lintegral_tsum (fun k ↦ (hterm_meas k).aemeasurable)]
        congr 1
        rw [← hseries]
        refine tsum_congr fun k ↦ ?_
        have hfac_eq : ∀ y : ℝ, ENNReal.ofReal (B * Ring.multichoose u k *
              (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ))) =
            ENNReal.ofReal (B * Ring.multichoose u k) *
              ENNReal.ofReal (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ)) := fun y ↦
          ENNReal.ofReal_mul (mul_nonneg hB.le (multichoose_nonneg_of_pos hu0 k))
        simp_rw [hfac_eq]
        have hm_y : Measurable fun y : ℝ ↦
            ENNReal.ofReal (Real.exp (-(A * y)) * (Δ * y) ^ k / (k ! : ℝ)) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [lintegral_const_mul _ hm_y, lintegral_exp_pow_div_factorial hA hΔ.le k,
          ← ENNReal.ofReal_mul (mul_nonneg hB.le (multichoose_nonneg_of_pos hu0 k))]
        congr 1
        rw [pow_succ, div_pow]
        have hA0 : A ≠ 0 := hA.ne'
        have hApow : A ^ k ≠ 0 := pow_ne_zero k hA0
        field_simp [hA0, hApow]
      · rw [Set.indicator_of_notMem hx, zero_mul]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s ↦ ?_)
        have hnot : (s, x) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := fun h ↦ hx h.1
        exact Set.indicator_of_notMem hnot _
    simp_rw [hshift]
    have hm_outer : Measurable ((Ioi (0 : ℝ)).indicator fun x : ℝ ↦
        ENNReal.ofReal (θ * Real.exp (-((θ + A) * x)))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioi
    rw [lintegral_mul_const _ hm_outer, lintegral_indicator measurableSet_Ioi]
    have hθA : 0 < θ + A := by linarith
    have hint_x : IntegrableOn (fun x : ℝ ↦ θ * Real.exp (-((θ + A) * x))) (Ioi 0) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ θ * Real.exp (-(θ + A) * x)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (a := -(θ + A)) (by linarith) 0).const_mul θ
      refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only
      congr 2; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          mul_nonneg hθ (Real.exp_pos _).le)]
    have hval_x : ∫ x in Ioi 0, θ * Real.exp (-((θ + A) * x)) = θ / (θ + A) := by
      rw [integral_const_mul]
      have h1 := integral_exp_mul_Ioi (a := -(θ + A)) (by linarith) 0
      have hcongr_e : ∫ x in Ioi 0, Real.exp (-((θ + A) * x)) =
          ∫ x in Ioi 0, Real.exp (-(θ + A) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 1; ring
      rw [hcongr_e, h1, mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
    rw [hval_x, ← ENNReal.ofReal_mul (div_nonneg hθ hθA.le)]
  have hsum_all :
      (∫⁻ s, Φ s ∂expMeasure B) +
        ENNReal.ofReal (θ / (θ + A) * Real.exp (-(1 - u) * (b - a))) =
      ENNReal.ofReal (Real.exp (-(1 - u) * (b - a))) := by
    rw [← hterm2, ← hterm1, ← lintegral_add_left hPhi_meas]
    refine lintegral_congr_ae ?_
    have hpos_ae : ∀ᵐ s : ℝ ∂expMeasure B, 0 < s := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ 0 < s} = Iic 0 := by ext s; simp
      rw [hset]
      have hcompl : Iic (0 : ℝ) = (Ioi 0)ᶜ := by ext s; simp
      let : IsProbabilityMeasure (expMeasure B) := isProbabilityMeasure_expMeasure hB
      rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi,
        TauCeti.Probability.measure_Ioi_expMeasure hB 0]
      simp
    filter_upwards [hpos_ae] with s hs
    exact hPhi_add s hs
  have hθA : 0 < θ + A := by linarith
  have hfin2 : ENNReal.ofReal (θ / (θ + A) * Real.exp (-(1 - u) * (b - a))) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  rw [ENNReal.eq_sub_of_add_eq hfin2 hsum_all,
    ← ENNReal.ofReal_sub _ (mul_nonneg (div_nonneg hθ hθA.le) (Real.exp_pos _).le)]
  congr 1
  field_simp [hθA.ne']
  ring

end StripRecursion

end ProbabilityTheory

