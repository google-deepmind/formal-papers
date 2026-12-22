module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Spitzer's Laplace Identity for I.I.D. Random Walks

Establishes Spitzer's exponential generating function identity for the Laplace transform of the
running maximum `walkMax X m` of an arbitrary i.i.d. real-valued random walk (with no moment or
continuity hypotheses), proved from the Feller–Spitzer measure-valued convolution factorization
in `PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion`.

## Main declarations

- `ProbabilityTheory.tsum_pow_mul_integral_exp_neg_walkMax_eq_exp`: Spitzer's Laplace identity
  `∑' m, z ^ m * ∫ ω, exp (-s * walkMax X m ω) ∂P =`
  `exp (∑' k, z^(k+1)/(k+1) * ∫ ω, exp (-s * max (walkSum X (k+1) ω) 0) ∂P)`
  for all `s > 0` and `z ∈ (-1, 1)`.
-/

@[expose] public section

open Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

section SpitzerLaplace

private lemma walkMax_eq_walkSum_of_firstArgmax {Ω : Type*} (X : ℕ → Ω → ℝ) {m k : ℕ}
    (hkm : k ≤ m) {ω : Ω} (hp : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k)
    (hn : (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)) :
    walkMax X m ω = walkSum X k ω := by
  have h0 : ∀ q r, r ≤ q → finPrefSum (fun i : Fin q ↦ X i.val ω) r = walkSum X r ω :=
    fun q r hr ↦ by simpa using finPrefSum_eq_walkSum X 0 q r hr ω
  refine le_antisymm ?_ (walkSum_le_walkMax X hkm ω)
  rw [walkMax_def]; refine Finset.sup'_le _ _ fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rcases lt_or_ge r k with hlt | hge
  · have := hp ⟨r, hlt⟩; rw [h0 k r hlt.le, h0 k k le_rfl] at this; exact this.le
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact le_rfl
    · have hr' := hn (r - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [finPrefSum_eq_walkSum X k (m - k) (r - k) (by omega) ω] at hr'
      have hadd := walkSum_add X k (r - k) ω; rw [show k + (r - k) = r by omega] at hadd
      linarith

private lemma summable_norm_pow_mul {z : ℝ} (hz : |z| < 1) {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ 1) :
    Summable (fun k ↦ ‖z ^ k * f k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |z| ^ k * |f k| ≤ |z| ^ k * 1 := by gcongr; exact hf k
      _ = |z| ^ k := mul_one _) (summable_geometric_of_lt_one (abs_nonneg z) hz)

/-- **Spitzer's Laplace identity**: for any i.i.d. real-valued random walk `X : ℕ → Ω → ℝ` on a
probability space `(Ω, P)`, every `s > 0`, and every `z ∈ (-1, 1)`,
`∑' m, z ^ m * ∫ ω, exp (-s * walkMax X m ω) ∂P =`
`exp (∑' k, z^(k+1)/(k+1) * ∫ ω, exp (-s * max (walkSum X (k+1) ω) 0) ∂P)`.
-/
theorem tsum_pow_mul_integral_exp_neg_walkMax_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {s : ℝ} (hs : 0 < s) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' m : ℕ, z ^ m * ∫ ω, Real.exp (-s * walkMax X m ω) ∂P =
      Real.exp (∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) *
        ∫ ω, Real.exp (-s * max (walkSum X (k + 1) ω) 0) ∂P) := by
  let μ : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have haeS : ∀ k, AEMeasurable (walkSum X k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i
  have hexp_m : Measurable (fun u : ℝ ↦ Real.exp (-s * u)) := by fun_prop
  let Epos (k : ℕ) : Set Ω := {ω | (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k}
  have hEpos_null : ∀ k, NullMeasurableSet (Epos k) P := fun k ↦
    (AEMeasurable.of_eval fun i : Fin k ↦ hae i.val).nullMeasurableSet_preimage
      (measurableSet_firstArgmaxPrefix k)
  let Bpos (k : ℕ) : Measure ℝ := (P.restrict (Epos k)).map (walkSum X k)
  have hBpos_eq : ∀ k, Bpos k = spitzerMeasure μ (Set.Ioi 0) k := fun k ↦
    (firstArgmax_and_weakSurvival_measure_eq_spitzerMeasure hind hident k).1
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-s * x))
  have hφ_m : Measurable φ := by fun_prop
  have hφ_mul : ∀ x y, φ (x + y) = φ x * φ y := fun x y ↦ by
    simp only [φ, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  let q (k : ℕ) : ℝ := (∫⁻ x, φ x ∂(Bpos k)).toReal
  let p (k : ℕ) : ℝ := (∫⁻ x in Set.Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k)).toReal
  have hBpos_supp : ∀ k, ∀ᵐ x ∂(Bpos k), 0 ≤ x := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hBpos_eq 0, spitzerMeasure_zero]; simp
    · rw [hBpos_eq k]
      have h0 := spitzerMeasure_compl_eq_zero μ measurableSet_Ioi
        (fun _ hx _ hy ↦ add_pos hx hy) hk
      exact ae_iff.mpr (measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt]; linarith [not_le.mp hx]) h0)
  have hlint_Bpos_le : ∀ k, ∫⁻ x, φ x ∂(Bpos k) ≤ 1 := fun k ↦ by
    calc ∫⁻ x, φ x ∂(Bpos k) ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(Bpos k) := by
          refine lintegral_mono_ae ((hBpos_supp k).mono fun x hx ↦ ?_)
          dsimp only [φ]; rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
      _ = Bpos k Set.univ := by simp
      _ ≤ 1 := by
          rw [Measure.map_apply_of_aemeasurable (haeS k).restrict MeasurableSet.univ,
            Set.preimage_univ, Measure.restrict_apply_univ]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hlint_p_le : ∀ k, ∫⁻ x in Set.Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k) ≤ 1 := fun k ↦ by
    calc ∫⁻ x in Set.Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k)
        ≤ ∫⁻ _ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) ∂(μ.convolutionPower k) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
          dsimp only [φ]; rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hx]))
      _ = (μ.convolutionPower k) (Set.Ioi 0) := by simp
      _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hq0 : q 0 = 1 := by simp [q, hBpos_eq 0, spitzerMeasure_zero, φ]
  have hq_bd : ∀ k, |q k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlint_Bpos_le k)
  have hp_bd : ∀ k, |p k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlint_p_le k)
  have hrec : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * q n = ∑ k ∈ Finset.Icc 1 n, p k * q (n - k) := by
    intro n hn
    have hconv_eq : ∀ k, ∫⁻ x, φ x ∂(((μ.convolutionPower k).restrict (Set.Ioi 0)) ∗
        spitzerMeasure μ (Set.Ioi 0) (n - k)) =
        (∫⁻ x in Set.Ioi (0 : ℝ), φ x ∂(μ.convolutionPower k)) *
          ∫⁻ x, φ x ∂(Bpos (n - k)) := fun k ↦ by
      have : IsFiniteMeasure (spitzerMeasure μ (Set.Ioi 0) (n - k)) :=
        isFiniteMeasure_spitzerMeasure μ (Set.Ioi 0) (n - k)
      rw [Measure.lintegral_conv hφ_m]
      simp_rw [hφ_mul, lintegral_const_mul _ hφ_m, lintegral_mul_const _ hφ_m, ← hBpos_eq (n - k)]
    have hsmul := congrArg (fun ν : Measure ℝ ↦ (∫⁻ x, φ x ∂ν).toReal)
      (nsmul_spitzerMeasure μ (Set.Ioi 0) hn)
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← hBpos_eq n, lintegral_finset_sum_measure, ENNReal.toReal_sum] at hsmul
    · refine hsmul.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [hconv_eq k, ENNReal.toReal_mul]
    · intro k _; rw [hconv_eq k]
      exact (ENNReal.mul_lt_top (lt_of_le_of_lt (hlint_p_le k) ENNReal.one_lt_top)
        (lt_of_le_of_lt (hlint_Bpos_le (n - k)) ENNReal.one_lt_top)).ne
  have hq_series := tsum_pow_mul_eq_exp_of_rec hq0 hq_bd hp_bd hrec hz
  have hw_series := tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hz
  have hM_conv : ∀ m, ∫ ω, Real.exp (-s * walkMax X m ω) ∂P =
      ∑ k ∈ Finset.range (m + 1), q k * weakSurvivalProb P X (m - k) := by
    intro m
    let D (k : ℕ) : Set Ω :=
      Epos k ∩ {ω | (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)}
    have hD_null : ∀ k, NullMeasurableSet (D k) P := fun k ↦
      (hEpos_null k).inter
        ((AEMeasurable.of_eval fun i : Fin (m - k) ↦ hae (k + i.val)).nullMeasurableSet_preimage
          (measurableSet_weakSurvivalBlock (m - k)))
    have hpt : ∀ ω, Real.exp (-s * walkMax X m ω) =
        ∑ k ∈ Finset.range (m + 1), (D k).indicator (fun ω ↦ Real.exp (-s * walkSum X k ω)) ω := by
      intro ω; obtain ⟨k₀, ⟨hk₀_mem, hk₀_p, hk₀_n⟩, hk₀_u⟩ := firstArgmax_unique X m ω
      have hk₀_le : k₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem (show ω ∈ D k₀ from ⟨hk₀_p, hk₀_n⟩),
          walkMax_eq_walkSum_of_firstArgmax X hk₀_le hk₀_p hk₀_n]
      · intro k hk hne
        exact Set.indicator_of_notMem (f := fun ω ↦ Real.exp (-s * walkSum X k ω))
          (fun h : ω ∈ D k ↦ hne (hk₀_u k ⟨hk, h.1, h.2⟩))
      · exact fun h ↦ absurd hk₀_mem h
    have hterm_int : ∀ k ∈ Finset.range (m + 1),
        Integrable ((D k).indicator fun ω ↦ Real.exp (-s * walkSum X k ω)) P := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Integrable.of_bound
        (((hexp_m.comp_aemeasurable (haeS k)).indicator₀ (hD_null k)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ ?_)
      by_cases h : ω ∈ D k
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (Real.exp_nonneg _),
          ← walkMax_eq_walkSum_of_firstArgmax X hkm h.1 h.2]
        exact Real.exp_le_one_iff.mpr (by nlinarith [walkMax_nonneg X m ω])
      · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let U : Ω → Fin k → ℝ := fun ω i ↦ X i.val ω
    let V : Ω → Fin (m - k) → ℝ := fun ω i ↦ X (k + i.val) ω
    let V₀ : Ω → Fin (m - k) → ℝ := fun ω i ↦ X i.val ω
    have hU_ae : AEMeasurable U P := AEMeasurable.of_eval fun i ↦ hae i.val
    have hV_ae : AEMeasurable V P := AEMeasurable.of_eval fun i ↦ hae (k + i.val)
    have hindUV : IndepFun U V P := indepFun_fin_blocks hind hae k (m - k)
    have hV_id : IdentDistrib V V₀ P P := identDistrib_fin_shift hind hident k (m - k)
    let f₁ : (Fin k → ℝ) → ℝ := (firstArgmaxPrefix k).indicator fun x ↦ Real.exp (-s * ∑ i, x i)
    let f₂ : (Fin (m - k) → ℝ) → ℝ := (weakSurvivalBlock (m - k)).indicator fun _ ↦ (1 : ℝ)
    have hf₁_m : Measurable f₁ :=
      (hexp_m.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)).indicator
        (measurableSet_firstArgmaxPrefix k)
    have hf₂_m : Measurable f₂ :=
      measurable_const.indicator (measurableSet_weakSurvivalBlock (m - k))
    have hprod_eq : (D k).indicator (fun ω ↦ Real.exp (-s * walkSum X k ω)) =
        fun ω ↦ (f₁ ∘ U) ω * (f₂ ∘ V) ω := by
      ext ω; dsimp only [Function.comp_apply, f₁, f₂, U, V]
      by_cases h1 : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k <;>
        by_cases h2 : (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k)
      · rw [Set.indicator_of_mem (show ω ∈ D k from ⟨h1, h2⟩), Set.indicator_of_mem h1,
          Set.indicator_of_mem h2, mul_one, walkSum_def, Fin.sum_univ_eq_sum_range (X · ω) k]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h2 h.2), Set.indicator_of_notMem h2,
          mul_zero]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h1 h.1), Set.indicator_of_notMem h1,
          zero_mul]
      · rw [Set.indicator_of_notMem (fun h : ω ∈ D k ↦ h1 h.1), Set.indicator_of_notMem h2,
          mul_zero]
    rw [hprod_eq, (hindUV.comp hf₁_m hf₂_m).integral_fun_mul_eq_mul_integral
      (hf₁_m.comp_aemeasurable hU_ae).aestronglyMeasurable
      (hf₂_m.comp_aemeasurable hV_ae).aestronglyMeasurable]
    have h1_eq : ∫ ω, (f₁ ∘ U) ω ∂P = q k := by
      have hrew : (f₁ ∘ U) = (Epos k).indicator fun ω ↦ Real.exp (-s * walkSum X k ω) := by
        ext ω; dsimp only [Function.comp_apply, f₁, U]
        by_cases h1 : (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ω ∈ Epos k from h1),
            walkSum_def, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show ω ∉ Epos k from h1)]
      rw [hrew, integral_indicator₀ (hEpos_null k),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          ((hexp_m.comp_aemeasurable (haeS k).restrict).aestronglyMeasurable)]
      exact congrArg ENNReal.toReal (lintegral_map' hφ_m.aemeasurable (haeS k).restrict).symm
    have h2_eq : ∫ ω, (f₂ ∘ V) ω ∂P = weakSurvivalProb P X (m - k) := by
      rw [(hV_id.comp hf₂_m).integral_eq]
      have hiff : ∀ ω, V₀ ω ∈ weakSurvivalBlock (m - k) ↔
          ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0 := fun ω ↦
        forall₂_congr fun r hr ↦ by
          simpa using congrArg (· ≤ 0)
            (finPrefSum_eq_walkSum X 0 (m - k) r (Finset.mem_Icc.mp hr).2 ω)
      have hrew : (f₂ ∘ V₀) =
          {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; dsimp only [Function.comp_apply, f₂]
        by_cases h : ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0
        · rw [Set.indicator_of_mem ((hiff ω).mpr h), Set.indicator_of_mem
            (show ω ∈ {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} from h)]
        · rw [Set.indicator_of_notMem (mt (hiff ω).mp h), Set.indicator_of_notMem
            (show ω ∉ {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} from h)]
      have hnull_neg : NullMeasurableSet {ω | ∀ r ∈ Finset.Icc 1 (m - k), walkSum X r ω ≤ 0} P :=
        ((AEMeasurable.of_eval fun i : Fin (m - k) ↦ hae i.val).nullMeasurableSet_preimage
          (measurableSet_weakSurvivalBlock (m - k))).congr (ae_of_all _ hiff)
      rw [hrew, integral_indicator₀ hnull_neg, integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply_univ, ← measureReal_def, weakSurvivalProb_def]
    rw [h1_eq, h2_eq]
  have habs_z : |z| < 1 := abs_lt.mpr hz
  have hsum_q := summable_norm_pow_mul habs_z hq_bd
  have hsum_w := summable_norm_pow_mul habs_z (f := weakSurvivalProb P X) fun m ↦ by
    rw [abs_of_nonneg (weakSurvivalProb_nonneg P X m)]; exact weakSurvivalProb_le_one P X m
  have hlhs : ∑' m : ℕ, z ^ m * ∫ ω, Real.exp (-s * walkMax X m ω) ∂P =
      (∑' k : ℕ, z ^ k * q k) * (∑' m : ℕ, z ^ m * weakSurvivalProb P X m) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_q hsum_w]
    refine tsum_congr fun m ↦ ?_
    rw [hM_conv m, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : z ^ k * z ^ (m - k) = z ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [← hpow]; ring
  rw [hlhs, hq_series, hw_series, ← Real.exp_add]
  have hsum_div : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
      Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1) * f (k + 1)) := fun f hf ↦
    Summable.of_norm_bounded (g := fun k : ℕ ↦ |z| ^ (k + 1))
      ((summable_geometric_of_lt_one (abs_nonneg z) habs_z).comp_injective Nat.succ_injective)
      fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
        calc |z| ^ (k + 1) / ((k : ℝ) + 1) * |f (k + 1)| ≤ |z| ^ (k + 1) / 1 * 1 := by
              gcongr; · linarith [Nat.cast_nonneg (α := ℝ) k]
              · exact hf (k + 1)
          _ = |z| ^ (k + 1) := by ring
  have hsum1 := hsum_div p hp_bd
  have hsum2 := hsum_div (fun k ↦ P.real {ω | walkSum X k ω ≤ 0}) fun k ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ
  rw [← hsum1.tsum_add hsum2]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [← mul_add]; congr 1
  have hS_null : NullMeasurableSet {ω | 0 < walkSum X (k + 1) ω} P :=
    (haeS (k + 1)).nullMeasurableSet_preimage measurableSet_Ioi
  have hp_eq : p (k + 1) = ∫ ω in {ω | 0 < walkSum X (k + 1) ω},
      Real.exp (-s * walkSum X (k + 1) ω) ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      ((hexp_m.comp_aemeasurable (haeS (k + 1)).restrict).aestronglyMeasurable)]
    dsimp only [p]
    rw [← (walkSum_hasLaw_convolutionPower hind hident (k + 1)).map_eq,
      ← lintegral_indicator measurableSet_Ioi,
      lintegral_map' (hφ_m.indicator measurableSet_Ioi).aemeasurable (haeS (k + 1)),
      ← lintegral_indicator₀ hS_null]; congr 1
  rw [hp_eq]
  have hint_pos : Integrable (fun ω ↦ Real.exp (-s * max (walkSum X (k + 1) ω) 0)) P :=
    Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.max continuous_const))).measurable.comp_aemeasurable
        (haeS (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (walkSum X (k + 1) ω) 0]))
  have hcompl : {ω | 0 < walkSum X (k + 1) ω}ᶜ = {ω | walkSum X (k + 1) ω ≤ 0} := by ext ω; simp
  rw [← integral_add_compl₀ hS_null hint_pos, hcompl]; congr 1
  · exact setIntegral_congr_fun₀ hS_null fun ω hω ↦ by
      rw [max_eq_left (Set.mem_ofPred_eq.mp hω).le]
  · calc P.real {ω | walkSum X (k + 1) ω ≤ 0} = ∫ _ in {ω | walkSum X (k + 1) ω ≤ 0}, (1 : ℝ) ∂P :=
          by simp
      _ = ∫ ω in {ω | walkSum X (k + 1) ω ≤ 0}, Real.exp (-s * max (walkSum X (k + 1) ω) 0) ∂P :=
          setIntegral_congr_fun₀ (hcompl ▸ hS_null.compl) fun ω hω ↦ by
            rw [max_eq_right (Set.mem_ofPred_eq.mp hω), mul_zero, Real.exp_zero]

end SpitzerLaplace

end ProbabilityTheory
