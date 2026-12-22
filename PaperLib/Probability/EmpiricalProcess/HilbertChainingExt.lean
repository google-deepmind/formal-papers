module

public import PaperLib.Probability.EmpiricalProcess.HilbertCosh
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Metric Entropy Chaining and Uniform Sample-Average Bounds in Hilbert Spaces

Building on `PaperLib.Probability.EmpiricalProcess.HilbertCosh`, this module develops multiscale
metric-entropy chaining for Banach-space-valued random fields with sub-Gaussian hyperbolic cosine
increments and uniform expectation bounds for empirical sample averages of independent
Hilbert-space-valued Carathéodory mappings indexed by a pseudometric space:

1. **Metric covering entropy integrand and exponential covering integral bound**:
   `ProbabilityTheory.coveringEntropyIntegrand` ($\sqrt{\ln(2 \mathcal{N}(C, \varepsilon))}$),
   its extended-real counterpart `ProbabilityTheory.coveringEntropyENNIntegrand`, universal Borel
   measurability, and the closed-form integral bound $\sqrt{2 c D} + D / 2$ under exponential
   covering growth $\mathcal{N}(C, \varepsilon) \le 2^{c / \varepsilon}$ ($c \ge 0$).
2. **Banach-valued multiscale chaining bound**:
   Buldygin–Kozachenko backward dyadic net chaining yielding both the extended-real Lebesgue
   integral inequality `ProbabilityTheory.lintegral_iSup_enorm_le_of_hasSubgaussianCosh` and the
   Bochner expectation bound `ProbabilityTheory.integral_iSup_norm_le_of_hasSubgaussianCosh`
   (together with almost-sure boundedness `BddAbove`, `Integrable` of the pathwise supremum, the
   unit-scale specialization at $\sigma = 1$, and Carathéodory random-element wrappers).
3. **Uniform sample-average expectation bound in Hilbert spaces**:
   `ProbabilityTheory.saaHilbertAvg` ($\widehat{G}_N(x) = N^{-1} \sum_{i=1}^N G(x, \xi_i)$ for
   $G : Y_1 \to \Xi \to E$), the uniform expectation inequality
   `ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le` over subsets $C \subseteq Y_1$ of any
   pseudometric space $Y_1$ into a real Hilbert space $H$ with constant $4 \sqrt{3}\,M / \sqrt{N}$,
   exact diameter $D$ specialization, and the end-to-end Lipschitz + exponential-covering corollary
   `ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering`.
4. **Separation witnesses**: `[Nontrivial]` active Rademacher sample-average witness on
   `EuclideanSpace ℝ (Fin 2)` and infinite-entropy discrete unbounded witness.

## Main declarations

- Covering entropy integrands & exponential covering integral bounds:
  `ProbabilityTheory.coveringEntropyIntegrand`,
  `ProbabilityTheory.coveringEntropyENNIntegrand`,
  `ProbabilityTheory.measurable_coveringEntropyIntegrand`,
  `ProbabilityTheory.intervalIntegrable_coveringEntropyIntegrand_of_rpow_le`,
  `ProbabilityTheory.integral_coveringEntropyIntegrand_le_of_rpow_le`,
  `ProbabilityTheory.intervalIntegrable_coveringEntropyIntegrand_of_rpow_le_Ioc`,
  `ProbabilityTheory.integral_coveringEntropyIntegrand_le_of_rpow_le_Ioc`.
- Banach-valued multiscale chaining bounds:
  `ProbabilityTheory.lintegral_iSup_enorm_le_of_hasSubgaussianCosh`,
  `ProbabilityTheory.lintegral_iSup_enorm_le_of_hasSubgaussianCosh_one`,
  `ProbabilityTheory.bddAbove_ae_norm_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integrable_iSup_norm_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integral_iSup_norm_le_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integral_iSup_norm_le_of_hasSubgaussianCosh_one`,
  `ProbabilityTheory.integral_iSup_norm_comp_le_of_hasSubgaussianCosh`.
- Uniform Hilbert sample-average bounds:
  `ProbabilityTheory.saaHilbertAvg`,
  `ProbabilityTheory.bddAbove_ae_norm_saaHilbertAvg`,
  `ProbabilityTheory.integrable_iSup_norm_saaHilbertAvg`,
  `ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le`,
  `ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le_of_diam_eq`,
  `ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering`.
- Separation witnesses:
  `ProbabilityTheory.exists_nontrivial_saaHilbertAvg_chaining_witness`,
  `ProbabilityTheory.exists_nontrivial_coveringEntropyENNIntegrand_eq_top`.

## References

* Olena Melnikov, Johannes Milz, *Convergence Rates for Ensemble-Based Solutions to Optimal
  Control of Uncertain Dynamical Systems*, arXiv:2407.18182 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Metric Covering Entropy Integrand and Exponential Covering Bound -/

section CoveringEntropy

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Real metric covering entropy integrand
$\varepsilon \mapsto \sqrt{\ln(2 \mathcal{N}(C, \varepsilon))}$ (taking value $0$ when the internal
covering number is $0$ or $\top$ via `ENat.toNat`). -/
noncomputable def coveringEntropyIntegrand (C : Set Y) (ε : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ)))

lemma coveringEntropyIntegrand_def (C : Set Y) (ε : ℝ) :
    coveringEntropyIntegrand C ε =
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ))) := rfl

/-- Extended-real metric covering entropy integrand
$\varepsilon \mapsto \sqrt{\ln(2 \mathcal{N}(C, \varepsilon))} \in [0, \infty]$, mapping infinite
internal covering numbers to `⊤`. -/
noncomputable def coveringEntropyENNIntegrand (C : Set Y) (ε : ℝ) : ℝ≥0∞ :=
  match Metric.coveringNumber (Real.toNNReal ε) C with
  | ⊤ => ⊤
  | (n : ℕ) => ENNReal.ofReal (Real.sqrt (Real.log (2 * (n : ℝ))))

lemma coveringEntropyENNIntegrand_def (C : Set Y) (ε : ℝ) :
    coveringEntropyENNIntegrand C ε =
      match Metric.coveringNumber (Real.toNNReal ε) C with
      | ⊤ => ⊤
      | (n : ℕ) => ENNReal.ofReal (Real.sqrt (Real.log (2 * (n : ℝ)))) := rfl

@[simp, grind =]
theorem coveringEntropyENNIntegrand_eq_top_iff (C : Set Y) (ε : ℝ) :
    coveringEntropyENNIntegrand C ε = ⊤ ↔ Metric.coveringNumber (Real.toNNReal ε) C = ⊤ := by
  rw [coveringEntropyENNIntegrand_def]
  cases Metric.coveringNumber (Real.toNNReal ε) C with
  | top => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | coe n => simp [ENNReal.ofReal_ne_top]

/-- When `Metric.coveringNumber (Real.toNNReal ε) C < ⊤`, `coveringEntropyENNIntegrand` agrees with
`ENNReal.ofReal (coveringEntropyIntegrand C ε)`. -/
theorem coveringEntropyENNIntegrand_eq_ofReal {C : Set Y} {ε : ℝ}
    (h : Metric.coveringNumber (Real.toNNReal ε) C < ⊤) :
    coveringEntropyENNIntegrand C ε = ENNReal.ofReal (coveringEntropyIntegrand C ε) := by
  rw [coveringEntropyENNIntegrand_def, coveringEntropyIntegrand_def]
  cases hc : Metric.coveringNumber (Real.toNNReal ε) C with
  | top => exact False.elim (h.ne hc)
  | coe n => rfl

/-- For every subset $C$ and every $\varepsilon \in \mathbb{R}$,
`coveringEntropyIntegrand C ε = (coveringEntropyENNIntegrand C ε).toReal`. -/
theorem coveringEntropyIntegrand_eq_toReal (C : Set Y) (ε : ℝ) :
    coveringEntropyIntegrand C ε = (coveringEntropyENNIntegrand C ε).toReal := by
  rw [coveringEntropyENNIntegrand_def, coveringEntropyIntegrand_def]
  cases Metric.coveringNumber (Real.toNNReal ε) C with
  | top =>
    change Real.sqrt (Real.log (2 * ((0 : ℕ) : ℝ))) = (⊤ : ℝ≥0∞).toReal
    simp
  | coe n => exact (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)).symm

theorem coveringEntropyIntegrand_nonneg (C : Set Y) (ε : ℝ) :
    0 ≤ coveringEntropyIntegrand C ε :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem coveringEntropyIntegrand_empty (ε : ℝ) :
    coveringEntropyIntegrand (∅ : Set Y) ε = 0 := by
  simp [coveringEntropyIntegrand_def]

@[simp, grind =]
theorem coveringEntropyIntegrand_singleton (x : Y) (ε : ℝ) :
    coveringEntropyIntegrand ({x} : Set Y) ε = Real.sqrt (Real.log 2) := by
  simp [coveringEntropyIntegrand_def]

private lemma monotone_sqrt_log_two_mul_nat :
    Monotone (fun n : ℕ ↦ Real.sqrt (Real.log (2 * (n : ℝ)))) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.sqrt_nonneg]
  · exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) zero_le_two))

/-- `coveringEntropyENNIntegrand C` is antitone on $\mathbb{R}$. -/
theorem coveringEntropyENNIntegrand_antitone (C : Set Y) :
    Antitone (coveringEntropyENNIntegrand C) := by
  intro ε₁ ε₂ hle
  have hcov := Metric.coveringNumber_anti (A := C) (Real.toNNReal_mono hle)
  rw [coveringEntropyENNIntegrand_def, coveringEntropyENNIntegrand_def]
  cases h₁ : Metric.coveringNumber (Real.toNNReal ε₁) C with
  | top => exact le_top
  | coe n₁ =>
    cases h₂ : Metric.coveringNumber (Real.toNNReal ε₂) C with
    | top =>
      rw [h₁, h₂] at hcov; exact False.elim (ENat.natCast_ne_top n₁ (top_le_iff.mp hcov))
    | coe n₂ =>
      rw [h₁, h₂] at hcov
      exact ENNReal.ofReal_le_ofReal (monotone_sqrt_log_two_mul_nat (Nat.cast_le.mp hcov))

/-- `coveringEntropyENNIntegrand C` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_coveringEntropyENNIntegrand (C : Set Y) :
    Measurable (coveringEntropyENNIntegrand C) :=
  (coveringEntropyENNIntegrand_antitone C).measurable

/-- `coveringEntropyIntegrand C` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_coveringEntropyIntegrand (C : Set Y) :
    Measurable (coveringEntropyIntegrand C) := by
  have heq : coveringEntropyIntegrand C = fun ε ↦ (coveringEntropyENNIntegrand C ε).toReal :=
    funext (coveringEntropyIntegrand_eq_toReal C)
  rw [heq]
  exact ENNReal.measurable_toReal.comp (measurable_coveringEntropyENNIntegrand C)

/-- `coveringEntropyIntegrand C` is antitone on any set of scales where internal covering numbers
are finite. -/
theorem coveringEntropyIntegrand_antitoneOn {C : Set Y} {S : Set ℝ}
    (hfin : ∀ ε ∈ S, Metric.coveringNumber (Real.toNNReal ε) C < ⊤) :
    AntitoneOn (coveringEntropyIntegrand C) S := by
  intro ε₁ h₁ ε₂ _ hle
  have hcov := ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
    (hfin ε₁ h₁).ne
  exact monotone_sqrt_log_two_mul_nat hcov

private lemma coveringEntropyIntegrand_le_one_add_sqrt_div {C : Set Y} (hC : C.Nonempty)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hfin : Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hle : ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    coveringEntropyIntegrand C ε ≤ 1 + Real.sqrt c * ε ^ (-(1 / 2 : ℝ)) := by
  let N : ℕ := (Metric.coveringNumber (Real.toNNReal ε) C).toNat
  have hN_pos : 1 ≤ N := by
    have hpos : 0 < Metric.coveringNumber (Real.toNNReal ε) C :=
      Metric.coveringNumber_pos_iff.mpr hC
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
      hpos.ne' ((ENat.natCast_toNat hfin.ne).symm.trans (by simp [N, h0])))
  have h2N_pos : 0 < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have h2pow : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (1 + c / ε) := by
    calc 2 * (N : ℝ)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (c / ε) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hle zero_le_two
      _ = (2 : ℝ) ^ (1 + c / ε) := (Real.rpow_add zero_lt_two 1 (c / ε)).symm
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_le : Real.log (2 * (N : ℝ)) ≤ 1 + c / ε := by
    calc Real.log (2 * (N : ℝ))
      _ ≤ Real.log ((2 : ℝ) ^ (1 + c / ε)) := Real.log_le_log h2N_pos h2pow
      _ = (1 + c / ε) * Real.log 2 := Real.log_rpow zero_lt_two _
      _ ≤ (1 + c / ε) * 1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      _ = 1 + c / ε := mul_one _
  have hsqrt_le : Real.sqrt (1 + c / ε) ≤ 1 + Real.sqrt (c / ε) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : Real.sqrt (c / ε) ^ 2 = c / ε := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (c / ε)]
  have hrpow_eq : Real.sqrt (c / ε) = Real.sqrt c * ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hc, div_eq_mul_inv, Real.sqrt_eq_rpow ε, ← Real.rpow_neg hε.le]
  exact (Real.sqrt_le_sqrt hlog_le).trans (hsqrt_le.trans_eq (by rw [hrpow_eq]))

/-- Interval integrability of `coveringEntropyIntegrand C` on $[0, D / 2]$ under exponential
covering growth $\mathcal{N}(C, \varepsilon) \le 2^{c / \varepsilon}$ on $(0, D / 2]$. -/
theorem intervalIntegrable_coveringEntropyIntegrand_of_rpow_le {C : Set Y} (hC : C.Nonempty)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hfin : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hle : ∀ ε ∈ Set.Ioc 0 (D / 2),
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2) := by
  have hmaj : IntervalIntegrable (fun ε : ℝ ↦ 1 + Real.sqrt c * ε ^ (-(1 / 2 : ℝ)))
      volume 0 (D / 2) :=
    intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ D / 2)] at hmaj ⊢
  refine hmaj.mono' (measurable_coveringEntropyIntegrand C).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun ε hε ↦ by
    rw [Real.norm_of_nonneg (coveringEntropyIntegrand_nonneg C ε)]
    exact coveringEntropyIntegrand_le_one_add_sqrt_div hC hc hε.1 (hfin ε hε) (hle ε hε)

/-- **Metric entropy integral bound under exponential covering growth on $(0, D / 2]$.**
If $C$ is nonempty, $c \ge 0$, $D > 0$, and $\mathcal{N}(C, \varepsilon) \le 2^{c / \varepsilon}$
for all $\varepsilon \in (0, D / 2]$, then
$\int_0^{D / 2} \sqrt{\ln(2 \mathcal{N}(C, \varepsilon))}\,\mathrm{d}\varepsilon \le
  \sqrt{2 c D} + D / 2$. -/
theorem integral_coveringEntropyIntegrand_le_of_rpow_le {C : Set Y} (hC : C.Nonempty)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hfin : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hle : ∀ ε ∈ Set.Ioc 0 (D / 2),
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε ≤ Real.sqrt (2 * c * D) + D / 2 := by
  have hint_lhs := intervalIntegrable_coveringEntropyIntegrand_of_rpow_le hC hc hD hfin hle
  have hint_rpow : IntervalIntegrable (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) volume 0 (D / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hint_rhs : IntervalIntegrable (fun ε : ℝ ↦ 1 + Real.sqrt c * ε ^ (-(1 / 2 : ℝ)))
      volume 0 (D / 2) := intervalIntegrable_const.add (hint_rpow.const_mul _)
  have hmono : ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε ≤
      ∫ ε in (0 : ℝ)..(D / 2), (1 + Real.sqrt c * ε ^ (-(1 / 2 : ℝ))) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ D / 2),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ D / 2)]
    exact setIntegral_mono_on hint_lhs.1 hint_rhs.1 measurableSet_Ioc fun ε hε ↦
      coveringEntropyIntegrand_le_one_add_sqrt_div hC hc hε.1 (hfin ε hε) (hle ε hε)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_rpow.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  have hhalf : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow,
    smul_eq_mul]
  have hsqrt_prod : Real.sqrt c * (Real.sqrt (D / 2) / (1 / 2 : ℝ)) = Real.sqrt (2 * c * D) := by
    have hrt4 : Real.sqrt 4 = (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h1 : Real.sqrt c * (Real.sqrt (D / 2) / (1 / 2 : ℝ)) =
        Real.sqrt c * (Real.sqrt 4 * Real.sqrt (D / 2)) := by
      rw [hrt4]; ring
    rw [h1, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul hc]
    congr 1; ring
  linarith [hsqrt_prod]

/-- Interval integrability of `coveringEntropyIntegrand C` on $[0, D / 2]$ when exponential
covering growth holds across $(0, D]$. -/
theorem intervalIntegrable_coveringEntropyIntegrand_of_rpow_le_Ioc {C : Set Y} (hC : C.Nonempty)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hle : ∀ ε ∈ Set.Ioc 0 D,
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2) :=
  intervalIntegrable_coveringEntropyIntegrand_of_rpow_le hC hc hD
    (fun ε hε ↦ hfin ε ⟨hε.1, hε.2.trans (by linarith)⟩)
    (fun ε hε ↦ hle ε ⟨hε.1, hε.2.trans (by linarith)⟩)

/-- **Metric entropy integral bound under exponential covering growth on $(0, D]$.** -/
theorem integral_coveringEntropyIntegrand_le_of_rpow_le_Ioc {C : Set Y} (hC : C.Nonempty)
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hfin : ∀ ε ∈ Set.Ioc 0 D, Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hle : ∀ ε ∈ Set.Ioc 0 D,
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε ≤ Real.sqrt (2 * c * D) + D / 2 :=
  integral_coveringEntropyIntegrand_le_of_rpow_le hC hc hD
    (fun ε hε ↦ hfin ε ⟨hε.1, hε.2.trans (by linarith)⟩)
    (fun ε hε ↦ hle ε ⟨hε.1, hε.2.trans (by linarith)⟩)

end CoveringEntropy

/-! ### 2. Banach-Valued Multiscale Chaining Bound -/

section BanachChaining

variable {Ω Y₁ Y₂ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y₁] [NormedAddCommGroup Y₂]

private lemma exists_finset_internal_net {C : Set Y₁} (hC : C.Nonempty) {r : ℝ≥0}
    (hcov : Metric.coveringNumber r C < ⊤) :
    ∃ (T : Finset Y₁) (π : Y₁ → Y₁),
      T.Nonempty ∧ (T : Set Y₁) ⊆ C ∧ T.card = (Metric.coveringNumber r C).toNat ∧
        ∀ x ∈ C, π x ∈ T ∧ dist x (π x) ≤ (r : ℝ) := by
  classical
  let T : Finset Y₁ := (Metric.finite_minimalCover (ε := r) (A := C)).toFinset
  have hT_coe : (T : Set Y₁) = Metric.minimalCover r C := Set.Finite.coe_toFinset _
  have hcover : Metric.IsCover r C (T : Set Y₁) := hT_coe ▸ Metric.isCover_minimalCover hcov.ne
  obtain ⟨c₀, hc₀⟩ := Finset.coe_nonempty.mp (hcover.nonempty hC)
  have hex : ∀ x : Y₁, ∃ c : Y₁, x ∈ C → c ∈ T ∧ dist x c ≤ (r : ℝ) := fun x ↦
    if hx : x ∈ C then
      let ⟨c, hc_mem, hxc⟩ := Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall hx)
      ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem, Metric.mem_closedBall.mp hxc⟩⟩
    else ⟨c₀, fun h ↦ False.elim (hx h)⟩
  choose π hπ using hex
  have hcard : T.card = (Metric.coveringNumber r C).toNat := by
    have henc := Metric.encard_minimalCover hcov.ne
    rw [← hT_coe, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast T.card).symm.trans (congrArg ENat.toNat henc)
  exact ⟨T, π, ⟨c₀, hc₀⟩, hT_coe.trans_subset Metric.minimalCover_subset, hcard, hπ⟩

private lemma isBounded_of_coveringNumber_lt_top {C : Set Y₁} {r : ℝ≥0}
    (hcov : Metric.coveringNumber r C < ⊤) : Bornology.IsBounded C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact Bornology.isBounded_empty
  · obtain ⟨T, _, _, _, _, hπ⟩ := exists_finset_internal_net hC hcov
    have hsub : C ⊆ ⋃ c ∈ T, Metric.closedBall c (r : ℝ) := fun x hx ↦
      Set.mem_biUnion (hπ x hx).1 (Metric.mem_closedBall.mpr (hπ x hx).2)
    have hT_bdd : ∀ S : Finset Y₁, Bornology.IsBounded (⋃ c ∈ S, Metric.closedBall c (r : ℝ)) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp [Bornology.isBounded_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact Metric.isBounded_closedBall.union ih
    exact (hT_bdd T).subset hsub

private lemma chaining_core_enorm_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤) :
    ∃ (D_sub : Set C) (Δ : ℕ → Ω → ℝ),
      D_sub.Countable ∧ D_sub.Nonempty ∧
      (∀ x : C, ∃ seq : ℕ → D_sub, Tendsto (fun n ↦ (seq n : C).val) atTop (𝓝[C] x.val)) ∧
      (∀ m ω, 0 ≤ Δ m ω) ∧
      (∀ m, Integrable (Δ m) P) ∧
      (∀ ω, ∀ x ∈ C, ‖G x ω‖ₑ ≤ ‖G x₀ ω‖ₑ + ∑' m : ℕ, ENNReal.ofReal (Δ m ω)) ∧
      (∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (Δ m ω)) ∂P ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
          ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε) := by
  classical
  have hε_mem : ∀ m : ℕ, D₁ / 2 ^ (m + 1) ∈ Set.Ioc 0 (D₁ / 2) := fun m ↦ by
    have hpow : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le m))
    exact ⟨by positivity, div_le_div_of_nonneg_left hD₁.le zero_lt_two hpow⟩
  choose C_pos π_pos hC_ne hC_sub hC_card hπ_pos using fun m : ℕ ↦
    exists_finset_internal_net ⟨x₀, hx₀⟩ (hcov _ (hε_mem m))
  let Ck : ℕ → Finset Y₁ := fun k ↦ Nat.casesOn k {x₀} C_pos
  let πk : ℕ → Y₁ → Y₁ := fun k ↦ Nat.casesOn k (fun _ ↦ x₀) π_pos
  have hCk_ne : ∀ k, (Ck k).Nonempty := by
    intro k; cases k with
    | zero => exact Finset.singleton_nonempty x₀
    | succ m => exact hC_ne m
  have hCk_sub : ∀ k, ∀ {z : Y₁}, z ∈ Ck k → z ∈ C := by
    intro k z hz; cases k with
    | zero => rw [Finset.mem_singleton.mp hz]; exact hx₀
    | succ m => exact hC_sub m hz
  have hπk_spec : ∀ k, ∀ x ∈ C, πk k x ∈ Ck k ∧ dist x (πk k x) ≤ D₁ / 2 ^ k := fun k x hx ↦ by
    cases k with
    | zero => simpa [Ck, πk] using hdiam x hx x₀ hx₀
    | succ m =>
      obtain ⟨hm, hd⟩ := hπ_pos m x hx
      exact ⟨hm, hd.trans_eq (Real.coe_toNNReal _ (by positivity))⟩
  have htend_π : ∀ x ∈ C, Tendsto (fun m : ℕ ↦ πk (m + 1) x) atTop (𝓝[C] x) := fun x hx ↦ by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_atTop.mpr fun r hr ↦ ?_,
      Eventually.of_forall fun m ↦ hCk_sub (m + 1) (hπk_spec (m + 1) x hx).1⟩
    have hlim : Tendsto (fun m : ℕ ↦ D₁ * (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul D₁
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim r hr
    refine ⟨N₀, fun m hm ↦ ?_⟩
    have hd := (hπk_spec (m + 1) x hx).2
    have hlt := hN₀ m hm
    rw [Real.dist_0_eq_abs, abs_of_pos (by positivity), one_div, inv_pow, ← div_eq_mul_inv] at hlt
    rw [dist_comm]
    exact hd.trans_lt hlt
  let Δ : ℕ → Ω → ℝ := fun m ω ↦
    (Ck (m + 1)).sup' (hCk_ne (m + 1)) (fun z ↦ ‖G z ω - G (πk m z) ω‖)
  have hΔ_nonneg : ∀ m ω, 0 ≤ Δ m ω := fun m ω ↦ by
    obtain ⟨z₀, hz₀⟩ := hCk_ne (m + 1)
    exact (norm_nonneg _).trans (Finset.le_sup' (fun z ↦ ‖G z ω - G (πk m z) ω‖) hz₀)
  have hΔ_step_cosh : ∀ m, ∀ z ∈ Ck (m + 1),
      HasSubgaussianCosh (fun ω ↦ G z ω - G (πk m z) ω)
        (σ * Real.toNNReal (D₁ / 2 ^ m)) P := fun m z hz ↦ by
    have hzC : z ∈ C := hCk_sub (m + 1) hz
    obtain ⟨hπC_mem, hdist⟩ := hπk_spec m z hzC
    have hπC : πk m z ∈ C := hCk_sub m hπC_mem
    have hnnd : nnDist z (πk m z) ≤ Real.toNNReal (D₁ / 2 ^ m) := by
      rw [← NNReal.coe_le_coe, coe_nnDist, Real.coe_toNNReal _ (by positivity)]
      exact hdist
    exact (hG_cosh z hzC (πk m z) hπC).mono (mul_le_mul_of_nonneg_left hnnd σ.coe_nonneg)
  have hΔ_int : ∀ m, Integrable (Δ m) P := fun m ↦
    integrable_sup'_norm_of_hasSubgaussianCosh (hCk_ne (m + 1)) (hΔ_step_cosh m)
  have hΔ_mean_raw : ∀ m, ∫ ω, Δ m ω ∂P ≤
      Real.sqrt 2 * (σ : ℝ) * (D₁ / 2 ^ m) * coveringEntropyIntegrand C (D₁ / 2 ^ (m + 1)) := by
    intro m
    have hmax := integral_sup'_norm_le_of_hasSubgaussianCosh (hCk_ne (m + 1)) (hΔ_step_cosh m)
    refine hmax.trans_eq ?_
    change ((σ * Real.toNNReal (D₁ / 2 ^ m) : ℝ≥0) : ℝ) *
      Real.sqrt (2 * Real.log (2 * (C_pos m).card)) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), hC_card m,
      Real.sqrt_mul zero_le_two, coveringEntropyIntegrand_def]
    ring
  let Im : ℕ → Set ℝ := fun m ↦ Set.Ioc (D₁ / 2 ^ (m + 2)) (D₁ / 2 ^ (m + 1))
  have hIm_sub : ∀ m, Im m ⊆ Set.Ioc 0 (D₁ / 2) := fun m ε hε ↦
    ⟨lt_trans (by positivity) hε.1, hε.2.trans (hε_mem m).2⟩
  have hIm_int : ∀ m, IntegrableOn (coveringEntropyIntegrand C) (Im m) volume := fun m ↦ by
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (measurable_coveringEntropyIntegrand C).aestronglyMeasurable
      (M := coveringEntropyIntegrand C (D₁ / 2 ^ (m + 2))) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun ε hε ↦ by
      rw [Real.norm_of_nonneg (coveringEntropyIntegrand_nonneg C ε)]
      exact coveringEntropyIntegrand_antitoneOn hcov
        (hε_mem (m + 1)) (hIm_sub m hε) hε.1.le
  have hΔ_mean : ∀ m, ∫ ω, Δ m ω ∂P ≤
      4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in Im m, coveringEntropyIntegrand C ε := fun m ↦ by
    have hle_end : D₁ / 2 ^ (m + 2) ≤ D₁ / 2 ^ (m + 1) :=
      div_le_div_of_nonneg_left hD₁.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (m + 1)))
    have hconst_le : ∫ _ in Im m, coveringEntropyIntegrand C (D₁ / 2 ^ (m + 1)) ≤
        ∫ ε in Im m, coveringEntropyIntegrand C ε :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hIm_int m)
        measurableSet_Ioc fun ε hε ↦
          coveringEntropyIntegrand_antitoneOn hcov (hIm_sub m hε) (hε_mem m) hε.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hconst_le
    have hlen : D₁ / 2 ^ m = 4 * (D₁ / 2 ^ (m + 1) - D₁ / 2 ^ (m + 2)) := by
      rw [pow_succ, pow_succ]; ring
    refine (hΔ_mean_raw m).trans ?_
    rw [hlen]
    calc Real.sqrt 2 * (σ : ℝ) * (4 * (D₁ / 2 ^ (m + 1) - D₁ / 2 ^ (m + 2))) *
          coveringEntropyIntegrand C (D₁ / 2 ^ (m + 1))
      _ = 4 * Real.sqrt 2 * (σ : ℝ) *
          ((D₁ / 2 ^ (m + 1) - D₁ / 2 ^ (m + 2)) *
            coveringEntropyIntegrand C (D₁ / 2 ^ (m + 1))) := by ring
      _ ≤ 4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in Im m, coveringEntropyIntegrand C ε :=
        mul_le_mul_of_nonneg_left hconst_le (by positivity)
  have hCk_bound : ∀ k ω, ∀ z ∈ Ck k,
      ‖G z ω‖ ≤ ‖G x₀ ω‖ + ∑ j ∈ Finset.range k, Δ j ω := by
    intro k
    induction k with
    | zero =>
      intro ω z hz
      rw [Finset.mem_singleton.mp hz, Finset.sum_range_zero, add_zero]
    | succ m ih =>
      intro ω z hz
      have hzC : z ∈ C := hCk_sub (m + 1) hz
      have hπ_mem : πk m z ∈ Ck m := (hπk_spec m z hzC).1
      have hstep : ‖G z ω - G (πk m z) ω‖ ≤ Δ m ω :=
        Finset.le_sup' (s := Ck (m + 1)) (fun y ↦ ‖G y ω - G (πk m y) ω‖) hz
      have htri : ‖G z ω‖ ≤ ‖G (πk m z) ω‖ + ‖G z ω - G (πk m z) ω‖ := by
        simpa [sub_add_cancel] using norm_add_le (G (πk m z) ω) (G z ω - G (πk m z) ω)
      rw [Finset.sum_range_succ]
      linarith [ih ω (πk m z) hπ_mem]
  have hpt_enorm : ∀ ω, ∀ x ∈ C,
      ‖G x ω‖ₑ ≤ ‖G x₀ ω‖ₑ + ∑' m : ℕ, ENNReal.ofReal (Δ m ω) := by
    intro ω x hx
    have htend_enorm : Tendsto (fun m : ℕ ↦ ‖G (πk (m + 1) x) ω‖ₑ) atTop (𝓝 ‖G x ω‖ₑ) :=
      ((hG_cont ω x hx).eNorm).tendsto.comp (htend_π x hx)
    refine le_of_tendsto' htend_enorm fun m ↦ ?_
    have hz_mem := (hπk_spec (m + 1) x hx).1
    have hbd := hCk_bound (m + 1) ω (πk (m + 1) x) hz_mem
    calc ‖G (πk (m + 1) x) ω‖ₑ
      _ = ENNReal.ofReal ‖G (πk (m + 1) x) ω‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (‖G x₀ ω‖ + ∑ j ∈ Finset.range (m + 1), Δ j ω) :=
        ENNReal.ofReal_le_ofReal hbd
      _ = ‖G x₀ ω‖ₑ + ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (Δ j ω) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ hΔ_nonneg j ω),
          ofReal_norm, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hΔ_nonneg j ω]
      _ ≤ ‖G x₀ ω‖ₑ + ∑' j : ℕ, ENNReal.ofReal (Δ j ω) :=
        add_le_add_right
          (CompleteLattice.summable.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ zero_le) _
  have hIm_disj : Pairwise (Function.onFun Disjoint Im) := by
    intro m₁ m₂ hne
    have haux : ∀ a b : ℕ, a < b → Disjoint (Im a) (Im b) := fun a b hab ↦
      Set.disjoint_left.mpr fun ε hεa hεb ↦ by
        have hle : D₁ / 2 ^ (b + 1) ≤ D₁ / 2 ^ (a + 2) :=
          div_le_div_of_nonneg_left hD₁.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        linarith [hεa.1, hεb.2]
    exact (lt_or_gt_of_ne hne).elim (haux m₁ m₂) fun hgt ↦ (haux m₂ m₁ hgt).symm
  have hlinteg_le : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (Δ m ω)) ∂P ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
        ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε := by
    rw [lintegral_tsum fun m ↦ (hΔ_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hterm_le : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (Δ m ω) ∂P ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
          ∫⁻ ε in Im m, coveringEntropyENNIntegrand C ε := fun m ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hΔ_int m) (Eventually.of_forall (hΔ_nonneg m))]
      calc ENNReal.ofReal (∫ ω, Δ m ω ∂P)
        _ ≤ ENNReal.ofReal
            (4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in Im m, coveringEntropyIntegrand C ε) :=
          ENNReal.ofReal_le_ofReal (hΔ_mean m)
        _ = ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ENNReal.ofReal (∫ ε in Im m, coveringEntropyIntegrand C ε) :=
          ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in Im m, ENNReal.ofReal (coveringEntropyIntegrand C ε) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hIm_int m)
            (Eventually.of_forall (coveringEntropyIntegrand_nonneg C))]
        _ = ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in Im m, coveringEntropyENNIntegrand C ε := by
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦
            (coveringEntropyENNIntegrand_eq_ofReal (hcov ε (hIm_sub m hε))).symm
    calc (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (Δ m ω) ∂P)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in Im m, coveringEntropyENNIntegrand C ε :=
        CompleteLattice.summable.tsum_le_tsum hterm_le CompleteLattice.summable
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∑' m : ℕ, ∫⁻ ε in Im m, coveringEntropyENNIntegrand C ε := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in ⋃ m : ℕ, Im m, coveringEntropyENNIntegrand C ε := by
        rw [lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hIm_disj]
      _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε := by
        gcongr
        exact Set.iUnion_subset hIm_sub
  let D_raw : Set Y₁ := ⋃ k : ℕ, {z : Y₁ | z ∈ Ck k}
  let D_sub : Set C := {x : C | x.val ∈ D_raw}
  have hD_count : D_sub.Countable :=
    (Set.countable_iUnion fun k ↦ (Ck k).countable_toSet).preimage Subtype.val_injective
  have hD_ne : D_sub.Nonempty :=
    ⟨⟨x₀, hx₀⟩, Set.mem_iUnion.mpr ⟨0, Finset.mem_singleton_self x₀⟩⟩
  have hD_dense : ∀ x : C, ∃ seq : ℕ → D_sub,
      Tendsto (fun n ↦ (seq n : C).val) atTop (𝓝[C] x.val) := fun x ↦
    ⟨fun n ↦ ⟨⟨πk (n + 1) x.val, hCk_sub (n + 1) (hπk_spec (n + 1) x.val x.property).1⟩,
      Set.mem_iUnion.mpr ⟨n + 1, (hπk_spec (n + 1) x.val x.property).1⟩⟩,
      htend_π x.val x.property⟩
  exact ⟨D_sub, Δ, hD_count, hD_ne, hD_dense, hΔ_nonneg, hΔ_int, hpt_enorm, hlinteg_le⟩

/-- **Extended-real Banach-valued multiscale chaining bound.**
If $x_0 \in C$, $0 < D_1$, $\mathrm{ediam}(C) \le D_1$, $G(\cdot, \omega)$ is continuous on $C$
for every $\omega$, and $G(x, \cdot) - G(y, \cdot)$ satisfies `HasSubgaussianCosh` with parameter
$\sigma\,\mathrm{nndist}(x, y)$ (with $\sigma > 0$ or finite covering numbers on $(0, D_1 / 2]$),
then the extended-real supremum norm expectation is bounded by the anchor expectation at $x_0$ plus
$4 \sqrt{2}\,\sigma$ times the extended metric covering entropy integral on $(0, D_1 / 2]$. -/
theorem lintegral_iSup_enorm_le_of_hasSubgaussianCosh {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hediam : Metric.ediam C ≤ ENNReal.ofReal D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas₀ : AEStronglyMeasurable (G x₀) P) {σ : ℝ≥0}
    (hσ : 0 < σ ∨ ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P) :
    ∫⁻ ω, (⨆ x : C, ‖G x.val ω‖ₑ) ∂P ≤
      (∫⁻ ω, ‖G x₀ ω‖ₑ ∂P) +
        ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
          ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε := by
  by_cases hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤
  · have hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D₁ := fun x hx y hy ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff hD₁.le, ← edist_dist]
      exact (Metric.edist_le_ediam_of_mem hx hy).trans hediam
    obtain ⟨_, Δ, _, _, _, _, _, hpt_enorm, hlinteg_le⟩ :=
      chaining_core_enorm_bound hx₀ hD₁ hdiam hG_cont hG_cosh hcov
    have hsup_le : ∀ ω, (⨆ x : C, ‖G x.val ω‖ₑ) ≤
        ‖G x₀ ω‖ₑ + ∑' m : ℕ, ENNReal.ofReal (Δ m ω) := fun ω ↦
      iSup_le fun x ↦ hpt_enorm ω x.val x.property
    calc ∫⁻ ω, (⨆ x : C, ‖G x.val ω‖ₑ) ∂P
      _ ≤ ∫⁻ ω, (‖G x₀ ω‖ₑ + ∑' m : ℕ, ENNReal.ofReal (Δ m ω)) ∂P := lintegral_mono hsup_le
      _ = (∫⁻ ω, ‖G x₀ ω‖ₑ ∂P) + ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (Δ m ω)) ∂P :=
        lintegral_add_left' hG_meas₀.eNorm _
      _ ≤ (∫⁻ ω, ‖G x₀ ω‖ₑ ∂P) + ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
            ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε :=
        add_le_add_right hlinteg_le _
  · rcases hσ with hσ_pos | hcov_all
    · push Not at hcov
      obtain ⟨ε₀, hε₀_mem, hε₀_top⟩ := hcov
      have htop_eq : Metric.coveringNumber (Real.toNNReal ε₀) C = ⊤ := top_unique hε₀_top
      have hσ_r : (0 : ℝ) < σ := mod_cast hσ_pos
      have hc_ne : ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hint_top : ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε = ⊤ := by
        refine top_unique <| calc
          (⊤ : ℝ≥0∞) = ⊤ * volume (Set.Ioc 0 ε₀) := by
            rw [Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hε₀_mem.1).ne']
          _ = ∫⁻ _ in Set.Ioc 0 ε₀, (⊤ : ℝ≥0∞) := (setLIntegral_const _ _).symm
          _ = ∫⁻ ε in Set.Ioc 0 ε₀, coveringEntropyENNIntegrand C ε := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦ ?_
            symm
            rw [coveringEntropyENNIntegrand_eq_top_iff]
            exact top_unique (htop_eq ▸ Metric.coveringNumber_anti (Real.toNNReal_mono hε.2))
          _ ≤ ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_right hε₀_mem.2)
      rw [hint_top, ENNReal.mul_top hc_ne, add_top]
      exact le_top
    · exact False.elim (hcov hcov_all)

/-- Unit-scale ($\sigma = 1$) specialization of `lintegral_iSup_enorm_le_of_hasSubgaussianCosh`. -/
theorem lintegral_iSup_enorm_le_of_hasSubgaussianCosh_one {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hediam : Metric.ediam C ≤ ENNReal.ofReal D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas₀ : AEStronglyMeasurable (G x₀) P)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (nnDist x y) P) :
    ∫⁻ ω, (⨆ x : C, ‖G x.val ω‖ₑ) ∂P ≤
      (∫⁻ ω, ‖G x₀ ω‖ₑ ∂P) +
        ENNReal.ofReal (4 * Real.sqrt 2) *
          ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε := by
  simpa using lintegral_iSup_enorm_le_of_hasSubgaussianCosh hx₀ hD₁ hediam hG_cont hG_meas₀
    (σ := 1) (Or.inl zero_lt_one) (by simpa using hG_cosh)

private lemma bddAbove_and_integrable_and_integral_iSup_norm_aux {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hdiam : Metric.diam C ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas : ∀ x ∈ C, AEStronglyMeasurable (G x) P)
    (hint₀ : Integrable (G x₀) P) {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    (∀ᵐ ω ∂P, BddAbove ((fun x ↦ ‖G x ω‖) '' C)) ∧
      Integrable (fun ω ↦ ⨆ x : C, ‖G x.val ω‖) P ∧
      ∫ ω, (⨆ x : C, ‖G x.val ω‖) ∂P ≤
        ∫ ω, ‖G x₀ ω‖ ∂P +
          4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in (0 : ℝ)..(D₁ / 2), coveringEntropyIntegrand C ε := by
  have hC_bdd : Bornology.IsBounded C :=
    isBounded_of_coveringNumber_lt_top (hcov (D₁ / 2) ⟨by positivity, le_rfl⟩)
  have hdiam_pt : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D₁ := fun x hx y hy ↦
    (Metric.dist_le_diam_of_mem hC_bdd hx hy).trans hdiam
  obtain ⟨D_sub, Δ, hD_count, hD_ne, hD_dense, _, hΔ_int, hpt_enorm, hlinteg_le⟩ :=
    chaining_core_enorm_bound hx₀ hD₁ hdiam_pt hG_cont hG_cosh hcov
  let S_enn : Ω → ℝ≥0∞ := fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (Δ m ω)
  have hS_meas : AEMeasurable S_enn P :=
    AEMeasurable.tsum fun m ↦ (hΔ_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hent_on : IntegrableOn (coveringEntropyIntegrand C) (Set.Ioc 0 (D₁ / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ D₁ / 2)).mp hent
  let B_ent : ℝ := 4 * Real.sqrt 2 * (σ : ℝ) *
      ∫ ε in (0 : ℝ)..(D₁ / 2), coveringEntropyIntegrand C ε
  have hB_nonneg : 0 ≤ B_ent := by
    dsimp [B_ent]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ D₁ / 2)]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc
      fun ε _ ↦ coveringEntropyIntegrand_nonneg C ε)
  have hlinteg_ent_eq : ENNReal.ofReal (4 * Real.sqrt 2 * (σ : ℝ)) *
      (∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε) = ENNReal.ofReal B_ent := by
    have heq1 : ∫⁻ ε in Set.Ioc 0 (D₁ / 2), coveringEntropyENNIntegrand C ε =
        ∫⁻ ε in Set.Ioc 0 (D₁ / 2), ENNReal.ofReal (coveringEntropyIntegrand C ε) :=
      setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦
        coveringEntropyENNIntegrand_eq_ofReal (hcov ε hε)
    rw [heq1, ← ofReal_integral_eq_lintegral_ofReal hent_on
      (Eventually.of_forall (coveringEntropyIntegrand_nonneg C)),
      ← ENNReal.ofReal_mul (by positivity),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ D₁ / 2)]
  have hS_lt_top : ∫⁻ ω, S_enn ω ∂P < ⊤ :=
    (hlinteg_le.trans_eq hlinteg_ent_eq).trans_lt ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P, S_enn ω ≠ ⊤ :=
    (ae_lt_top' hS_meas hS_lt_top.ne).mono fun _ h ↦ h.ne
  have hS_toReal_int : Integrable (fun ω ↦ (S_enn ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hS_meas hS_lt_top.ne
  have hpt_real : ∀ ω, S_enn ω ≠ ⊤ → ∀ x ∈ C, ‖G x ω‖ ≤ ‖G x₀ ω‖ + (S_enn ω).toReal := by
    intro ω hfin x hx
    have hen := hpt_enorm ω x hx
    have hadd_ne : ‖G x₀ ω‖ₑ + S_enn ω ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, hfin⟩
    have htr := ENNReal.toReal_mono hadd_ne hen
    rwa [ENNReal.toReal_add eNorm_ne_top hfin, toReal_eNorm, toReal_eNorm] at htr
  have hae_bdd : ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ‖G x ω‖) '' C) := by
    filter_upwards [hae_fin] with ω hfin
    refine ⟨‖G x₀ ω‖ + (S_enn ω).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hpt_real ω hfin x hx
  have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
  have : Nonempty D_sub := hD_ne.to_subtype
  have : Countable D_sub := hD_count.to_subtype
  let f_count : Ω → ℝ := fun ω ↦ (⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖).toReal
  have hf_count_meas : AEStronglyMeasurable f_count P := by
    let hy : ∀ y : D_sub, AEMeasurable (fun ω ↦ ENNReal.ofReal ‖G y.val.val ω‖) P :=
      fun y ↦ (hG_meas y.val.val y.val.property).norm.aemeasurable.ennreal_ofReal
    have hmk_meas : Measurable (fun ω ↦ ⨆ y : D_sub, (hy y).mk _ ω) :=
      Measurable.iSup fun y ↦ (hy y).measurable_mk
    have hmk_ae : (fun ω ↦ ⨆ y : D_sub, (hy y).mk _ ω) =ᵐ[P]
        fun ω ↦ ⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖ := by
      filter_upwards [ae_all_iff.mpr fun y ↦ (hy y).ae_eq_mk] with ω hω
      exact iSup_congr fun y ↦ (hω y).symm
    exact ENNReal.measurable_toReal.aestronglyMeasurable.comp_aemeasurable
      (hmk_meas.aemeasurable.congr hmk_ae)
  have hae_eq_sup : (fun ω ↦ ⨆ x : C, ‖G x.val ω‖) =ᵐ[P] f_count := by
    filter_upwards [hae_fin] with ω hfin
    let Mω : ℝ := ‖G x₀ ω‖ + (S_enn ω).toReal
    have hbdd_C : BddAbove (Set.range (fun x : C ↦ ‖G x.val ω‖)) :=
      ⟨Mω, by rintro _ ⟨x, rfl⟩; exact hpt_real ω hfin x.val x.property⟩
    have hsup_enn_le : (⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖) ≤ ENNReal.ofReal Mω :=
      iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (hpt_real ω hfin y.val.val y.val.property)
    have hsup_enn_ne_top : (⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖) ≠ ⊤ :=
      (hsup_enn_le.trans_lt ENNReal.ofReal_lt_top).ne
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      obtain ⟨seq, hseq⟩ := hD_dense x
      have htend_norm : Tendsto (fun n ↦ ‖G (seq n : C).val ω‖) atTop (𝓝 ‖G x.val ω‖) :=
        ((hG_cont ω x.val x.property).norm.tendsto).comp hseq
      refine le_of_tendsto' htend_norm fun n ↦ ?_
      have hle_enn : ENNReal.ofReal ‖G (seq n : C).val ω‖ ≤
          ⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖ :=
        le_iSup (fun y : D_sub ↦ ENNReal.ofReal ‖G y.val.val ω‖) (seq n)
      have htr := ENNReal.toReal_mono hsup_enn_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htr
    · dsimp [f_count]
      have hsup_le_ofReal : (⨆ y : D_sub, ENNReal.ofReal ‖G y.val.val ω‖) ≤
          ENNReal.ofReal (⨆ x : C, ‖G x.val ω‖) :=
        iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd_C y.val)
      have hsup_nn : 0 ≤ ⨆ x : C, ‖G x.val ω‖ :=
        (norm_nonneg (G x₀ ω)).trans (le_ciSup hbdd_C ⟨x₀, hx₀⟩)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le_ofReal).trans_eq
        (ENNReal.toReal_ofReal hsup_nn)
  have hsup_meas : AEStronglyMeasurable (fun ω ↦ ⨆ x : C, ‖G x.val ω‖) P :=
    hf_count_meas.congr hae_eq_sup.symm
  have hae_sup_bound : ∀ᵐ ω ∂P,
      0 ≤ (⨆ x : C, ‖G x.val ω‖) ∧ (⨆ x : C, ‖G x.val ω‖) ≤ ‖G x₀ ω‖ + (S_enn ω).toReal := by
    filter_upwards [hae_fin] with ω hfin
    have hbdd_C : BddAbove (Set.range (fun x : C ↦ ‖G x.val ω‖)) :=
      ⟨‖G x₀ ω‖ + (S_enn ω).toReal, by rintro _ ⟨x, rfl⟩; exact hpt_real ω hfin x.val x.property⟩
    exact ⟨(norm_nonneg (G x₀ ω)).trans (le_ciSup hbdd_C ⟨x₀, hx₀⟩),
      ciSup_le fun x ↦ hpt_real ω hfin x.val x.property⟩
  have hdom_int : Integrable (fun ω ↦ ‖G x₀ ω‖ + (S_enn ω).toReal) P :=
    Integrable.add hint₀.norm hS_toReal_int
  have hsup_int : Integrable (fun ω ↦ ⨆ x : C, ‖G x.val ω‖) P :=
    Integrable.mono' hdom_int hsup_meas
      (hae_sup_bound.mono fun _ hω ↦ (Real.norm_of_nonneg hω.1).trans_le hω.2)
  refine ⟨hae_bdd, hsup_int, ?_⟩
  calc ∫ ω, (⨆ x : C, ‖G x.val ω‖) ∂P
    _ ≤ ∫ ω, (‖G x₀ ω‖ + (S_enn ω).toReal) ∂P :=
      integral_mono_ae hsup_int hdom_int (hae_sup_bound.mono fun _ h ↦ h.2)
    _ = ∫ ω, ‖G x₀ ω‖ ∂P + ∫ ω, (S_enn ω).toReal ∂P := integral_add hint₀.norm hS_toReal_int
    _ ≤ ∫ ω, ‖G x₀ ω‖ ∂P + B_ent := by
      gcongr
      rw [integral_toReal hS_meas (ae_lt_top' hS_meas hS_lt_top.ne)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hlinteg_le.trans_eq hlinteg_ent_eq)).trans_eq (ENNReal.toReal_ofReal hB_nonneg)

/-- Almost-sure sample-path boundedness of $x \mapsto \|G(x, \omega)\|$ on $C$ under sub-Gaussian
hyperbolic cosine increments and finite covering entropy integral. -/
theorem bddAbove_ae_norm_of_hasSubgaussianCosh {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁) (hdiam : Metric.diam C ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas : ∀ x ∈ C, AEStronglyMeasurable (G x) P)
    (hint₀ : Integrable (G x₀) P) {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ‖G x ω‖) '' C) :=
  (bddAbove_and_integrable_and_integral_iSup_norm_aux hx₀ hD₁ hdiam hG_cont hG_meas hint₀
    hG_cosh hcov hent).1

/-- Integrability of $\omega \mapsto \sup_{x \in C} \|G(x, \omega)\|$ under sub-Gaussian hyperbolic
cosine increments and finite covering entropy integral. -/
theorem integrable_iSup_norm_of_hasSubgaussianCosh {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁) (hdiam : Metric.diam C ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas : ∀ x ∈ C, AEStronglyMeasurable (G x) P)
    (hint₀ : Integrable (G x₀) P) {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    Integrable (fun ω ↦ ⨆ x : C, ‖G x.val ω‖) P :=
  (bddAbove_and_integrable_and_integral_iSup_norm_aux hx₀ hD₁ hdiam hG_cont hG_meas hint₀
    hG_cosh hcov hent).2.1

/-- **Banach-valued multiscale chaining bound (Bochner expectation form).**
For any nonempty subset $C \subseteq Y_1$ ($x_0 \in C$) of diameter $\le D_1$ ($D_1 > 0$) with
finite internal covering numbers on $(0, D_1 / 2]$ and interval-integrable entropy integrand, if
$G(\cdot, \omega)$ is continuous on $C$ for every $\omega$, $G(x, \cdot)$ is $P$-almost everywhere
strongly measurable for each $x \in C$, $G(x_0, \cdot)$ is $P$-integrable, and every increment
$G(x, \cdot) - G(y, \cdot)$ satisfies `HasSubgaussianCosh` with parameter
$\sigma\,\mathrm{nndist}(x, y)$, then $\mathbb{E}[\sup_{x \in C} \|G(x, \cdot)\|]$ is bounded by
$\mathbb{E}[\|G(x_0, \cdot)\|] + 4 \sqrt{2}\,\sigma \int_0^{D_1 / 2}
  \sqrt{\ln(2 \mathcal{N}(C, \varepsilon))}\,\mathrm{d}\varepsilon$. -/
theorem integral_iSup_norm_le_of_hasSubgaussianCosh {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁) (hdiam : Metric.diam C ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas : ∀ x ∈ C, AEStronglyMeasurable (G x) P)
    (hint₀ : Integrable (G x₀) P) {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    ∫ ω, (⨆ x : C, ‖G x.val ω‖) ∂P ≤
      ∫ ω, ‖G x₀ ω‖ ∂P +
        4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in (0 : ℝ)..(D₁ / 2), coveringEntropyIntegrand C ε :=
  (bddAbove_and_integrable_and_integral_iSup_norm_aux hx₀ hD₁ hdiam hG_cont hG_meas hint₀
    hG_cosh hcov hent).2.2

/-- Unit-scale ($\sigma = 1$) specialization of `integral_iSup_norm_le_of_hasSubgaussianCosh`. -/
theorem integral_iSup_norm_le_of_hasSubgaussianCosh_one {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hdiam : Metric.diam C ≤ D₁)
    {G : Y₁ → Ω → Y₂} (hG_cont : ∀ ω, ContinuousOn (fun x ↦ G x ω) C)
    (hG_meas : ∀ x ∈ C, AEStronglyMeasurable (G x) P)
    (hint₀ : Integrable (G x₀) P)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C, HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    ∫ ω, (⨆ x : C, ‖G x.val ω‖) ∂P ≤
      ∫ ω, ‖G x₀ ω‖ ∂P +
        4 * Real.sqrt 2 * ∫ ε in (0 : ℝ)..(D₁ / 2), coveringEntropyIntegrand C ε := by
  simpa using integral_iSup_norm_le_of_hasSubgaussianCosh hx₀ hD₁ hdiam hG_cont hG_meas hint₀
    (σ := 1) (by simpa using hG_cosh) hcov hent

/-- Carathéodory random-element wrapper for `integral_iSup_norm_le_of_hasSubgaussianCosh`:
$G_0 : Y_1 \to \Xi \to Y_2$ evaluated at a $\Xi$-valued random element $\xi : \Omega \to \Xi$. -/
theorem integral_iSup_norm_comp_le_of_hasSubgaussianCosh {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {D₁ : ℝ} (hD₁ : 0 < D₁) (hdiam : Metric.diam C ≤ D₁)
    {G₀ : Y₁ → Ξ → Y₂} {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hG_cont : ∀ z, ContinuousOn (fun x ↦ G₀ x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G₀ x z))
    (hint₀ : Integrable (fun ω ↦ G₀ x₀ (ξ ω)) P) {σ : ℝ≥0}
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G₀ x (ξ ω) - G₀ y (ξ ω)) (σ * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D₁ / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D₁ / 2)) :
    ∫ ω, (⨆ x : C, ‖G₀ x.val (ξ ω)‖) ∂P ≤
      ∫ ω, ‖G₀ x₀ (ξ ω)‖ ∂P +
        4 * Real.sqrt 2 * (σ : ℝ) * ∫ ε in (0 : ℝ)..(D₁ / 2), coveringEntropyIntegrand C ε :=
  integral_iSup_norm_le_of_hasSubgaussianCosh hx₀ hD₁ hdiam (fun ω ↦ hG_cont (ξ ω))
    (fun x hx ↦ (hG_meas x hx).aestronglyMeasurable.comp_aemeasurable hξ) hint₀ hG_cosh hcov hent

end BanachChaining

/-! ### 3. Uniform Sample-Average Expectation Bound in Hilbert Spaces -/

section UniformSampleAverage

/-- Empirical sample-average mapping
$\widehat{G}_N(x, \omega) = N^{-1} \sum_{i=1}^N G(x, \xi_i(\omega))$. -/
noncomputable def saaHilbertAvg {Ω Ξ Y₁ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Y₁ → Ξ → E) {N : ℕ} (ξ : Fin N → Ω → Ξ) (x : Y₁) (ω : Ω) : E :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, G x (ξ i ω)

lemma saaHilbertAvg_def {Ω Ξ Y₁ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Y₁ → Ξ → E) {N : ℕ} (ξ : Fin N → Ω → Ξ) (x : Y₁) (ω : Ω) :
    saaHilbertAvg G ξ x ω = (N : ℝ)⁻¹ • ∑ i : Fin N, G x (ξ i ω) := rfl

@[simp, grind =]
theorem saaHilbertAvg_apply {Ω Ξ Y₁ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Y₁ → Ξ → E) {N : ℕ} (ξ : Fin N → Ω → Ξ) (x : Y₁) (ω : Ω) :
    saaHilbertAvg G ξ x ω = (N : ℝ)⁻¹ • ∑ i : Fin N, G x (ξ i ω) := rfl

/-- At $N = 0$ samples, `saaHilbertAvg` evaluates to $0$. -/
theorem saaHilbertAvg_zero_samples {Ω Ξ Y₁ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Y₁ → Ξ → E) (ξ : Fin 0 → Ω → Ξ) (x : Y₁) (ω : Ω) :
    saaHilbertAvg G ξ x ω = 0 := by
  simp

/-- Pointwise increment formula for `saaHilbertAvg`. -/
theorem saaHilbertAvg_sub {Ω Ξ Y₁ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Y₁ → Ξ → E) {N : ℕ} (ξ : Fin N → Ω → Ξ) (x y : Y₁) (ω : Ω) :
    saaHilbertAvg G ξ x ω - saaHilbertAvg G ξ y ω =
      (N : ℝ)⁻¹ • ∑ i : Fin N, (G x (ξ i ω) - G y (ξ i ω)) := by
  rw [saaHilbertAvg_def, saaHilbertAvg_def, ← smul_sub, Finset.sum_sub_distrib]

section HilbertTheorem

variable {Ω Ξ Y₁ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  [PseudoMetricSpace Y₁] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma saaHilbertAvg_chaining_setup {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_cont : ∀ z, ContinuousOn (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P) :
    (∀ ω, ContinuousOn (fun x ↦ saaHilbertAvg G ξ x ω) C) ∧
      (∀ x ∈ C, AEStronglyMeasurable (saaHilbertAvg G ξ x) P) ∧
      Integrable (saaHilbertAvg G ξ x₀) P ∧
      ∀ x ∈ C, ∀ y ∈ C,
        HasSubgaussianCosh (fun ω ↦ saaHilbertAvg G ξ x ω - saaHilbertAvg G ξ y ω)
          (Real.toNNReal (Real.sqrt (3 / 2) * M / Real.sqrt N) * nnDist x y) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hcont_sum : ∀ (S : Finset (Fin N)) (ω : Ω),
      ContinuousOn (fun x ↦ ∑ i ∈ S, G x (ξ i ω)) C := by
    classical
    intro S ω
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, G x (ξ i ω)) =
          fun x ↦ G x (ξ a ω) + ∑ i ∈ s, G x (ξ i ω) :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact (hG_cont (ξ a ω)).add ih
  have hcont_avg : ∀ ω, ContinuousOn (fun x ↦ saaHilbertAvg G ξ x ω) C := fun ω ↦
    continuousOn_const.smul (hcont_sum Finset.univ ω)
  have hmeas_avg : ∀ x ∈ C, AEStronglyMeasurable (saaHilbertAvg G ξ x) P := fun x hx ↦
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hG_meas x hx).aestronglyMeasurable.comp_aemeasurable
        (h_ident i).aemeasurable_fst).const_smul (N : ℝ)⁻¹
  have hint_x₀ : Integrable (saaHilbertAvg G ξ x₀) P := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).smul (N : ℝ)⁻¹
    have hid_x₀ : IdentDistrib (fun ω ↦ G x₀ (ξ i ω)) (fun ω ↦ G x₀ (ξ_base ω)) P P :=
      (h_ident i).comp (hG_meas x₀ hx₀).measurable
    exact hid_x₀.symm.integrable_iff.mp (hG_int x₀ hx₀)
  refine ⟨hcont_avg, hmeas_avg, hint_x₀, fun x hx y hy ↦ ?_⟩
  let Φxy : Ξ → H := fun z ↦ G x z - G y z
  have hΦ_smeas : StronglyMeasurable Φxy := (hG_meas x hx).sub (hG_meas y hy)
  have hΦ_base_mean : ∫ ω, Φxy (ξ_base ω) ∂P = 0 := by
    change ∫ ω, (G x (ξ_base ω) - G y (ξ_base ω)) ∂P = 0
    rw [integral_sub (hG_int x hx) (hG_int y hy), hG_mean x hx, hG_mean y hy, sub_zero]
  have hΦ_i_mean : ∀ i : Fin N, ∫ ω, Φxy (ξ i ω) ∂P = 0 := fun i ↦
    ((h_ident i).comp hΦ_smeas.measurable).integral_eq.trans hΦ_base_mean
  have hΦ_i_cosh : ∀ i : Fin N,
      HasSubgaussianCosh (fun ω ↦ Φxy (ξ i ω)) (Real.toNNReal M * nnDist x y) P := fun i ↦
    (hG_cosh x hx y hy).congr_identDistrib_comp hΦ_smeas (h_ident i)
  have havg_cosh := h_indep.hasSubgaussianCosh_inv_smul_sum_comp hN
    (Φ := fun _ ↦ Φxy) (fun i ↦ (h_ident i).aemeasurable_fst)
    (fun _ ↦ hΦ_smeas.aestronglyMeasurable) hΦ_i_mean hΦ_i_cosh
  have hparam_eq : Real.toNNReal (Real.sqrt (3 / 2) *
      ((Real.toNNReal M * nnDist x y : ℝ≥0) : ℝ) / Real.sqrt N) =
      Real.toNNReal (Real.sqrt (3 / 2) * M / Real.sqrt N) * nnDist x y := by
    ext
    rw [NNReal.coe_mul, coe_nnDist, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal M hM, NNReal.coe_mul, coe_nnDist, Real.coe_toNNReal _ (by positivity)]
    ring
  rw [← hparam_eq]
  exact havg_cosh.congr (Eventually.of_forall fun ω ↦ (saaHilbertAvg_sub G ξ x y ω).symm)

/-- Almost-sure sample-path boundedness of $x \mapsto \|\widehat{G}_N(x, \omega)\|_H$ on $C$. -/
theorem bddAbove_ae_norm_saaHilbertAvg {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam C ≤ D) {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_cont : ∀ z, ContinuousOn (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2)) :
    ∀ᵐ ω ∂P, BddAbove ((fun x ↦ ‖saaHilbertAvg G ξ x ω‖) '' C) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hc, hm, hi₀, hcosh⟩ := saaHilbertAvg_chaining_setup hx₀ hM hN h_indep h_ident
    hG_cont hG_meas hG_int hG_mean hG_cosh
  exact bddAbove_ae_norm_of_hasSubgaussianCosh hx₀ hD hdiam hc hm hi₀ hcosh hcov hent

/-- Integrability of $\omega \mapsto \sup_{x \in C} \|\widehat{G}_N(x, \omega)\|_H$. -/
theorem integrable_iSup_norm_saaHilbertAvg {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam C ≤ D) {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_cont : ∀ z, ContinuousOn (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2)) :
    Integrable (fun ω ↦ ⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hc, hm, hi₀, hcosh⟩ := saaHilbertAvg_chaining_setup hx₀ hM hN h_indep h_ident
    hG_cont hG_meas hG_int hG_mean hG_cosh
  exact integrable_iSup_norm_of_hasSubgaussianCosh hx₀ hD hdiam hc hm hi₀ hcosh hcov hent

/-- **Uniform sample-average expectation bound in Hilbert spaces.**
Let $Y_1$ be a pseudometric space, $H$ a real Hilbert space, $C \subseteq Y_1$ a nonempty set
($x_0 \in C$) of diameter $\le D$ ($D > 0$), $M \ge 0$, $N > 0$,
$\xi_1, \dots, \xi_N : \Omega \to \Xi$ mutually independent random elements identically distributed
with $\xi_{\mathrm{base}}$, and $G : Y_1 \to \Xi \to H$ a Carathéodory mapping whose centered
increments $G(x, \xi_{\mathrm{base}}) - G(y, \xi_{\mathrm{base}})$ satisfy `HasSubgaussianCosh`
with parameter $M\,\mathrm{nndist}(x, y)$. Then
$\mathbb{E}[\sup_{x \in C} \|\widehat{G}_N(x)\|_H] \le \mathbb{E}[\|\widehat{G}_N(x_0)\|_H] +
  \frac{4 \sqrt{3}\,M}{\sqrt{N}} \int_0^{D / 2}
    \sqrt{\ln(2 \mathcal{N}(C, \varepsilon))}\,\mathrm{d}\varepsilon$. -/
theorem integral_iSup_norm_saaHilbertAvg_le {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam C ≤ D) {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_cont : ∀ z, ContinuousOn (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2)) :
    ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P ≤
      ∫ ω, ‖saaHilbertAvg G ξ x₀ ω‖ ∂P +
        (4 * Real.sqrt 3 * M / Real.sqrt N) *
          ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hc, hm, hi₀, hcosh⟩ := saaHilbertAvg_chaining_setup hx₀ hM hN h_indep h_ident
    hG_cont hG_meas hG_int hG_mean hG_cosh
  refine (integral_iSup_norm_le_of_hasSubgaussianCosh
    hx₀ hD hdiam hc hm hi₀ hcosh hcov hent).trans_eq ?_
  congr 1
  rw [Real.coe_toNNReal _ (by positivity)]
  have hrt : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
    rw [← Real.sqrt_mul zero_le_two]
    norm_num
  calc 4 * Real.sqrt 2 * (Real.sqrt (3 / 2) * M / Real.sqrt N) *
        ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε
    _ = (4 * (Real.sqrt 2 * Real.sqrt (3 / 2)) * M / Real.sqrt N) *
        ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε := by ring
    _ = (4 * Real.sqrt 3 * M / Real.sqrt N) *
        ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε := by rw [hrt]

/-- Exact-diameter ($\mathrm{diam}(C) = D > 0$) specialization of
`integral_iSup_norm_saaHilbertAvg_le`. -/
theorem integral_iSup_norm_saaHilbertAvg_le_of_diam_eq {C : Set Y₁} {x₀ : Y₁} (hx₀ : x₀ ∈ C)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam C = D) {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_cont : ∀ z, ContinuousOn (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P)
    (hcov : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hent : IntervalIntegrable (coveringEntropyIntegrand C) volume 0 (D / 2)) :
    ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P ≤
      ∫ ω, ‖saaHilbertAvg G ξ x₀ ω‖ ∂P +
        (4 * Real.sqrt 3 * M / Real.sqrt N) *
          ∫ ε in (0 : ℝ)..(D / 2), coveringEntropyIntegrand C ε :=
  integral_iSup_norm_saaHilbertAvg_le hx₀ hD hdiam.le hM hN h_indep h_ident hG_cont hG_meas
    hG_int hG_mean hG_cosh hcov hent

/-- **End-to-end uniform sample-average bound under Lipschitz continuity and exponential covering.**
Combining Lipschitz sub-Gaussian cosh increments, Yurinsky's $L^2$ anchor bound at $x_0 \in C$,
the Hilbert sample-average chaining bound, and the exponential covering integral bound yields
$\mathbb{E}[\sup_{x \in C} \|\widehat{G}_N(x)\|_H] \le
  \frac{\sqrt{\mathbb{E}[\|G(x_0, \xi_{\mathrm{base}})\|_H^2]} +
    4 \sqrt{3}\,M (\sqrt{2 c D} + D / 2)}{\sqrt{N}}$. -/
theorem integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering {C : Set Y₁} {x₀ : Y₁}
    (hx₀ : x₀ ∈ C) {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam C ≤ D)
    {M : ℝ} (hM : 0 ≤ M) {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i, IdentDistrib (ξ i) ξ_base P P)
    {G : Y₁ → Ξ → H} (hG_lip : ∀ z, LipschitzOnWith (Real.toNNReal M) (fun x ↦ G x z) C)
    (hG_meas : ∀ x ∈ C, StronglyMeasurable (fun z ↦ G x z))
    (hG_lp₀ : MemLp (fun ω ↦ G x₀ (ξ_base ω)) 2 P)
    (hG_mean : ∀ x ∈ C, ∫ ω, G x (ξ_base ω) ∂P = 0)
    (hcov_fin : ∀ ε ∈ Set.Ioc 0 (D / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤)
    (hcov_le : ∀ ε ∈ Set.Ioc 0 (D / 2),
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε)) :
    ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P ≤
      (Real.sqrt (∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) +
        4 * Real.sqrt 3 * M * (Real.sqrt (2 * c * D) + D / 2)) / Real.sqrt N := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hξ_base_meas : AEMeasurable ξ_base P := (h_ident ⟨0, hN⟩).aemeasurable_snd
  have hG_int₀ : Integrable (fun ω ↦ G x₀ (ξ_base ω)) P := hG_lp₀.integrable one_le_two
  have hG_int : ∀ x ∈ C, Integrable (fun ω ↦ G x (ξ_base ω)) P := fun x hx ↦ by
    have hdiff_int : Integrable (fun ω ↦ G x (ξ_base ω) - G x₀ (ξ_base ω)) P := by
      refine Integrable.of_bound
        (((hG_meas x hx).sub (hG_meas x₀ hx₀)).aestronglyMeasurable.comp_aemeasurable
          hξ_base_meas)
        (M * dist x x₀) (Eventually.of_forall fun ω ↦ ?_)
      have hlip := (hG_lip (ξ_base ω)).dist_le_mul x hx x₀ hx₀
      rw [dist_eq_norm, Real.coe_toNNReal M hM] at hlip
      exact hlip
    exact (hG_int₀.add hdiff_int).congr (Eventually.of_forall fun ω ↦
      add_sub_cancel (G x₀ (ξ_base ω)) (G x (ξ_base ω)))
  have hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nnDist x y) P := fun x hx y hy ↦
    hasSubgaussianCosh_sub_of_lipschitzOnWith
      (G := fun u ω ↦ G u (ξ_base ω))
      (fun u hu v hv ↦
        (((hG_meas u hu).sub (hG_meas v hv)).aestronglyMeasurable.comp_aemeasurable
          hξ_base_meas).norm)
      (Eventually.of_forall fun ω ↦ hG_lip (ξ_base ω)) hx hy
  have hent_int := intervalIntegrable_coveringEntropyIntegrand_of_rpow_le ⟨x₀, hx₀⟩ hc hD
    hcov_fin hcov_le
  have hent_le := integral_coveringEntropyIntegrand_le_of_rpow_le ⟨x₀, hx₀⟩ hc hD hcov_fin hcov_le
  have hmain := integral_iSup_norm_saaHilbertAvg_le hx₀ hD hdiam hM hN h_indep h_ident
    (fun z ↦ (hG_lip z).continuousOn) hG_meas hG_int hG_mean hG_cosh hcov_fin hent_int
  have hyur : ∫ ω, ‖saaHilbertAvg G ξ x₀ ω‖ ∂P ≤
      Real.sqrt ((∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) / N) := by
    refine h_indep.integral_norm_inv_smul_sum_comp_le_sqrt hN
      (Φ := fun _ z ↦ G x₀ z)
      (fun _ ↦ hG_meas x₀ hx₀) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · exact ((h_ident i).comp (hG_meas x₀ hx₀).measurable).symm.memLp_snd hG_lp₀
    · exact ((h_ident i).comp (hG_meas x₀ hx₀).measurable).integral_eq.trans (hG_mean x₀ hx₀)
    · have hid_sq : IdentDistrib (fun ω ↦ ‖G x₀ (ξ i ω)‖ ^ 2)
          (fun ω ↦ ‖G x₀ (ξ_base ω)‖ ^ 2) P P :=
        (h_ident i).comp (by fun_prop : Measurable (fun z ↦ ‖G x₀ z‖ ^ 2))
      exact hid_sq.integral_eq.le
  have hyur' : Real.sqrt ((∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) / N) =
      Real.sqrt (∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) / Real.sqrt N :=
    Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _) N
  calc ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P
    _ ≤ (Real.sqrt (∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) / Real.sqrt N) +
          (4 * Real.sqrt 3 * M / Real.sqrt N) * (Real.sqrt (2 * c * D) + D / 2) :=
      hmain.trans (add_le_add (hyur.trans_eq hyur')
        (mul_le_mul_of_nonneg_left hent_le (by positivity)))
    _ = (Real.sqrt (∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) +
          4 * Real.sqrt 3 * M * (Real.sqrt (2 * c * D) + D / 2)) / Real.sqrt N := by ring

end HilbertTheorem

end UniformSampleAverage

/-! ### 4. Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

private noncomputable def witnessRadPi : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)

private instance : IsProbabilityMeasure witnessRadPi := by
  dsimp [witnessRadPi]; infer_instance

private noncomputable def witnessE0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def witnessTwoPtSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, witnessE0}

private noncomputable def witnessClamp (z : ℝ) : ℝ :=
  max (-1) (min 1 z)

private noncomputable def witnessField (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessClamp z • x

private lemma witnessTwoPtSet_covering :
    (∀ ε ∈ Set.Ioc 0 ((1 : ℝ) / 2), Metric.coveringNumber (Real.toNNReal ε) witnessTwoPtSet < ⊤) ∧
      ∀ ε ∈ Set.Ioc 0 ((1 : ℝ) / 2),
        ((Metric.coveringNumber (Real.toNNReal ε) witnessTwoPtSet).toNat : ℝ) ≤
          (2 : ℝ) ^ ((1 : ℝ) / ε) := by
  have hcov_card : witnessTwoPtSet.encard ≤ 2 := by
    calc witnessTwoPtSet.encard
      _ ≤ ({witnessE0} : Set (EuclideanSpace ℝ (Fin 2))).encard + 1 :=
        Set.encard_insert_le ({witnessE0} : Set (EuclideanSpace ℝ (Fin 2))) 0
      _ = 2 := by simp; rfl
  refine ⟨fun ε _ ↦
    ((Metric.coveringNumber_le_encard_self witnessTwoPtSet).trans hcov_card).trans_lt
      (ENat.natCast_lt_top 2), fun ε hε ↦ ?_⟩
  have hle_two : (Metric.coveringNumber (Real.toNNReal ε) witnessTwoPtSet).toNat ≤ 2 := by
    have hcov_le_two : Metric.coveringNumber (Real.toNNReal ε) witnessTwoPtSet ≤ 2 :=
      (Metric.coveringNumber_le_encard_self witnessTwoPtSet).trans hcov_card
    have h1 := ENat.toNat_le_toNat hcov_le_two (ENat.natCast_lt_top 2).ne
    simpa using h1
  have h1_le_inv : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
  calc ((Metric.coveringNumber (Real.toNNReal ε) witnessTwoPtSet).toNat : ℝ)
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast hle_two
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / ε) := Real.rpow_le_rpow_of_exponent_le one_le_two h1_le_inv

private lemma witnessField_props :
    (∀ z : ℝ, LipschitzOnWith (Real.toNNReal 1) (fun x ↦ witnessField x z) witnessTwoPtSet) ∧
      (∀ x ∈ witnessTwoPtSet, StronglyMeasurable (fun z ↦ witnessField x z)) ∧
      (∀ x ∈ witnessTwoPtSet, ∫ ω, witnessField x (ω 0) ∂witnessRadPi = 0) := by
  have hclamp_cont : Continuous witnessClamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ z : ℝ, |witnessClamp z| ≤ 1 := fun z ↦
    abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 z)⟩
  have hG_meas : ∀ x ∈ witnessTwoPtSet, StronglyMeasurable (fun z ↦ witnessField x z) :=
    fun x _ ↦ (hclamp_cont.smul continuous_const).stronglyMeasurable
  refine ⟨fun z x _ y _ ↦ ?_, hG_meas, fun x _ ↦ ?_⟩
  · simp only [witnessField, edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      Real.toNNReal_one, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hclamp_abs z))
  · have hmap : witnessRadPi.map (fun ω : Fin 2 → ℝ ↦ ω 0) =
        TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) 0).map_eq
    have hξb : AEMeasurable (fun ω : Fin 2 → ℝ ↦ ω 0) witnessRadPi :=
      (measurable_pi_apply (0 : Fin 2)).aemeasurable
    have hf_meas : AEStronglyMeasurable (fun z : ℝ ↦ witnessClamp z • x)
        (witnessRadPi.map (fun ω : Fin 2 → ℝ ↦ ω 0)) :=
      (hclamp_cont.smul continuous_const).aestronglyMeasurable
    dsimp only [witnessField]
    rw [← integral_map hξb hf_meas, hmap, TauCeti.Probability.integral_rademacherMeasure]
    have hc_neg : witnessClamp (-1) = -1 := by simp [witnessClamp]
    have hc_pos : witnessClamp 1 = 1 := by simp [witnessClamp]
    simp [hc_neg, hc_pos]

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` over a two-sample Rademacher
product space satisfying every hypothesis of `integral_iSup_norm_saaHilbertAvg_le` and
`integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering` with strictly positive supremum
expectation. -/
theorem exists_nontrivial_saaHilbertAvg_chaining_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (C : Set (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2))
      (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ) (ξ_base : (Fin 2 → ℝ) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (Fin 2 → ℝ) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      x₀ ∈ C ∧ IsClosed C ∧ Metric.diam C = 1 ∧
      iIndepFun ξ P ∧ (∀ i, IdentDistrib (ξ i) ξ_base P P) ∧
      0 < ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P ∧
      ∫ ω, (⨆ x : C, ‖saaHilbertAvg G ξ x.val ω‖) ∂P ≤
        (Real.sqrt (∫ ω, ‖G x₀ (ξ_base ω)‖ ^ 2 ∂P) +
          4 * Real.sqrt 3 * 1 * (Real.sqrt (2 * 1 * 1) + 1 / 2)) / Real.sqrt (2 : ℕ) := by
  have he₀_norm : ‖witnessE0‖ = 1 := by simp [witnessE0]
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessTwoPtSet := Set.mem_insert 0 {witnessE0}
  have he₀_mem : witnessE0 ∈ witnessTwoPtSet :=
    Set.mem_insert_of_mem 0 (Set.mem_singleton witnessE0)
  have hC_closed : IsClosed witnessTwoPtSet :=
    (Set.Finite.insert (0 : EuclideanSpace ℝ (Fin 2)) (Set.finite_singleton witnessE0)).isClosed
  have hC_diam : Metric.diam witnessTwoPtSet = 1 := by
    rw [witnessTwoPtSet, Metric.diam_pair, dist_zero_left, he₀_norm]
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let ξ_base : (Fin 2 → ℝ) → ℝ := fun ω ↦ ω 0
  have h_indep : iIndepFun ξ witnessRadPi :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (r : ℝ) ↦ r) (fun _ ↦ aemeasurable_id)
  have h_ident : ∀ i : Fin 2, IdentDistrib (ξ i) ξ_base witnessRadPi witnessRadPi := fun i ↦
    { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by
        dsimp [witnessRadPi]
        let μf : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
        rw [(measurePreserving_eval μf i).map_eq, (measurePreserving_eval μf 0).map_eq] }
  obtain ⟨hG_lip, hG_meas, hG_mean⟩ := witnessField_props
  obtain ⟨hcov_fin, hcov_le⟩ := witnessTwoPtSet_covering
  have hG_lp₀ : MemLp (fun ω ↦ witnessField 0 (ξ_base ω)) 2 witnessRadPi := by simp [witnessField]
  have hbound := integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering hx₀ zero_lt_one
    hC_diam.le zero_le_one zero_le_one (by decide : 0 < 2) h_indep h_ident hG_lip hG_meas
    hG_lp₀ hG_mean hcov_fin hcov_le
  have hsup_int : Integrable (fun ω ↦ ⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖)
      witnessRadPi := by
    have hG_int : ∀ x ∈ witnessTwoPtSet, Integrable (fun ω ↦ witnessField x (ξ_base ω))
        witnessRadPi := fun x hx ↦ by
      have hclamp_abs : ∀ z : ℝ, |witnessClamp z| ≤ 1 := fun z ↦
        abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 z)⟩
      exact Integrable.of_bound ((hG_meas x hx).aestronglyMeasurable.comp_aemeasurable
        (measurable_pi_apply (0 : Fin 2)).aemeasurable) ‖x‖ (Eventually.of_forall fun ω ↦ by
          simp only [witnessField, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg x) (hclamp_abs _))
    have hG_cosh : ∀ x ∈ witnessTwoPtSet, ∀ y ∈ witnessTwoPtSet,
        HasSubgaussianCosh (fun ω ↦ witnessField x (ξ_base ω) - witnessField y (ξ_base ω))
          (Real.toNNReal 1 * nnDist x y) witnessRadPi := fun x hx y hy ↦
      hasSubgaussianCosh_sub_of_lipschitzOnWith
        (G := fun u ω ↦ witnessField u (ξ_base ω))
        (fun u hu v hv ↦
          (((hG_meas u hu).sub (hG_meas v hv)).aestronglyMeasurable.comp_aemeasurable
            (measurable_pi_apply (0 : Fin 2)).aemeasurable).norm)
        (Eventually.of_forall fun ω ↦ hG_lip (ξ_base ω)) hx hy
    exact integrable_iSup_norm_saaHilbertAvg hx₀ zero_lt_one hC_diam.le zero_le_one
      (by decide : 0 < 2) h_indep h_ident (fun z ↦ (hG_lip z).continuousOn) hG_meas hG_int
      hG_mean hG_cosh hcov_fin
      (intervalIntegrable_coveringEntropyIntegrand_of_rpow_le ⟨0, hx₀⟩ zero_le_one zero_lt_one
        hcov_fin hcov_le)
  have hpos : 0 < ∫ ω, (⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖)
      ∂witnessRadPi := by
    let E1 : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 ↦ {(1 : ℝ)})
    have hE1_meas : MeasurableSet E1 :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton (1 : ℝ)
    have hPE1 : witnessRadPi E1 = 1 / 4 := by
      have h1_rad : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 1 / 2 := by
        simp [TauCeti.Probability.rademacherMeasure_singleton]
      dsimp [witnessRadPi]
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1_rad, one_div]
      rw [sq, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    have hPE1_real : (0 : ℝ) < witnessRadPi.real E1 := by
      rw [Measure.real, hPE1]; norm_num
    have hfin_two : Finite witnessTwoPtSet :=
      (Set.Finite.insert (0 : EuclideanSpace ℝ (Fin 2)) (Set.finite_singleton witnessE0)).to_subtype
    have hsup_nonneg : ∀ ω : Fin 2 → ℝ,
        0 ≤ ⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖ := fun ω ↦ by
      have hbdd : BddAbove (Set.range
          (fun x : witnessTwoPtSet ↦ ‖saaHilbertAvg witnessField ξ x.val ω‖)) :=
        (Set.finite_range _).bddAbove
      exact (norm_nonneg _).trans (le_ciSup hbdd ⟨0, hx₀⟩)
    have hE1_one : ∀ ω ∈ E1,
        (1 : ℝ) ≤ ⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖ := fun ω hω ↦ by
      have hbdd : BddAbove (Set.range
          (fun x : witnessTwoPtSet ↦ ‖saaHilbertAvg witnessField ξ x.val ω‖)) :=
        (Set.finite_range _).bddAbove
      have hω0 : ω 0 = 1 := Set.mem_singleton_iff.mp (hω 0 (Set.mem_univ 0))
      have hω1 : ω 1 = 1 := Set.mem_singleton_iff.mp (hω 1 (Set.mem_univ 1))
      have hc1 : witnessClamp 1 = 1 := by simp [witnessClamp]
      have hval : ‖saaHilbertAvg witnessField ξ witnessE0 ω‖ = 1 := by
        rw [saaHilbertAvg_def, Fin.sum_univ_two]
        simp [witnessField, ξ, hω0, hω1, hc1, ← two_smul ℝ witnessE0, smul_smul, he₀_norm]
      exact hval.symm.le.trans (le_ciSup hbdd ⟨witnessE0, he₀_mem⟩)
    calc (0 : ℝ)
      _ < witnessRadPi.real E1 * 1 := by linarith
      _ = ∫ _ in E1, (1 : ℝ) ∂witnessRadPi := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in E1, (⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖)
            ∂witnessRadPi :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top witnessRadPi E1))
          hsup_int.integrableOn hE1_meas hE1_one
      _ ≤ ∫ ω, (⨆ x : witnessTwoPtSet, ‖saaHilbertAvg witnessField ξ x.val ω‖) ∂witnessRadPi :=
        setIntegral_le_integral hsup_int (Eventually.of_forall hsup_nonneg)
  have hnt_dom : Nontrivial (Fin 2 → ℝ) :=
    ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩
  have hnt_cod : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, witnessE0, fun h ↦ by have := congrArg norm h; simp [he₀_norm] at this⟩
  exact ⟨witnessRadPi, inferInstance, witnessTwoPtSet, 0, ξ, ξ_base, witnessField,
    hnt_dom, hnt_cod, hx₀, hC_closed, hC_diam, h_indep, h_ident, hpos, hbound⟩

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the unbounded ray of integer
multiples of $e_0$ has `coveringEntropyENNIntegrand C (1 / 2) = ⊤`. -/
theorem exists_nontrivial_coveringEntropyENNIntegrand_eq_top :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ coveringEntropyENNIntegrand C (1 / 2) = ⊤ := by
  have he₀_norm : ‖witnessE0‖ = 1 := by simp [witnessE0]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (fun n : ℕ ↦ (n : ℝ) • witnessE0)
  refine ⟨C, ⟨((0 : ℕ) : ℝ) • witnessE0, 0, rfl⟩, ?_⟩
  rw [coveringEntropyENNIntegrand_eq_top_iff]
  by_contra hne
  have hlt : Metric.coveringNumber (Real.toNNReal (1 / 2)) C < ⊤ := lt_top_iff_ne_top.mpr hne
  have hbdd : Bornology.IsBounded C := isBounded_of_coveringNumber_lt_top hlt
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hbdd
  let k : ℕ := Nat.ceil (max R 0) + 1
  have hk_dist : dist (((0 : ℕ) : ℝ) • witnessE0) ((k : ℝ) • witnessE0) ≤ R :=
    hR ⟨0, rfl⟩ ⟨k, rfl⟩
  rw [Nat.cast_zero, zero_smul, dist_zero_left, norm_smul, he₀_norm, mul_one,
    Real.norm_natCast] at hk_dist
  have hgt : R < (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Nat.le_ceil (max R 0), le_max_left R 0]
  linarith

end Witnesses

end ProbabilityTheory
