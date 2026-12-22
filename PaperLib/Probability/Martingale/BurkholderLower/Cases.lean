module

public import PaperLib.Probability.Martingale.BurkholderLower.HilbertUpper

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.SteinDualDoob
import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lower Discrete Burkholder–Davis–Gundy Constants and Regime Estimates

This module provides the explicit lower discrete Burkholder–Davis–Gundy (BDG) constants
`MeasureTheory.discreteBdgLowerMomentConst` and `MeasureTheory.discreteBdgLowerConst`, along with
the regime-specific Hilbert-space lower BDG moment bounds for $p > 2$ (via a predictable
good-$\lambda$ transform on $[M]_N^{1/2}$) and $1 < p < 2$ (via $L^p$–$L^q$ duality, Stein's dual
Doob inequality, and the Hilbert-space upper BDG inequality from
`PaperLib.Probability.Martingale.BurkholderLower.HilbertUpper`).

## Main declarations

* `MeasureTheory.discreteBdgLowerMomentConst`, `MeasureTheory.discreteBdgLowerMomentConst_def`,
  `MeasureTheory.discreteBdgLowerMomentConst_two`, `MeasureTheory.discreteBdgLowerMomentConst_pos`.
* `MeasureTheory.discreteBdgLowerConst`, `MeasureTheory.discreteBdgLowerConst_def`,
  `MeasureTheory.discreteBdgLowerConst_two`, `MeasureTheory.discreteBdgLowerConst_pos`.
* `MeasureTheory.Martingale.bdg_lower_gt_two`, `MeasureTheory.Martingale.bdg_lower_lt_two`.

## References

* Yue Wu, *A randomised trapezoidal quadrature*, arXiv:2011.15086 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Explicit lower BDG constants and elementary helpers -/

section ConstantsAndHelpers

/-- Explicit upper moment constant $K_p$ such that $\int [M]_N^{p/2} \le K_p \int (M_N^*)^p$
for every Hilbert-space martingale with $M_0 = 0$ a.e. and $1 < p < \infty$ (equal to $1$ at
$p = 2$). -/
noncomputable def discreteBdgLowerMomentConst (p : ℝ) : ℝ :=
  if p < 2 then
    (discreteBdgConst (p / (p - 1)) * (2 * (p / (p - 1))) ^ ((p / (p - 1)) / 2)) ^ (p - 1)
  else if p = 2 then 1
  else
    (8 / 5 : ℝ) *
      ((8 * (2 : ℝ) ^ (p / 2)) ^ p +
        (2 ^ (p + 1) * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2))

/-- Definitional formula for `discreteBdgLowerMomentConst`. -/
theorem discreteBdgLowerMomentConst_def (p : ℝ) :
    discreteBdgLowerMomentConst p =
      if p < 2 then
        (discreteBdgConst (p / (p - 1)) * (2 * (p / (p - 1))) ^ ((p / (p - 1)) / 2)) ^ (p - 1)
      else if p = 2 then 1
      else
        (8 / 5 : ℝ) *
          ((8 * (2 : ℝ) ^ (p / 2)) ^ p +
            (2 ^ (p + 1) * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2)) :=
  (rfl)

/-- At exponent $p = 2$, `discreteBdgLowerMomentConst 2 = 1`. -/
@[simp, grind =]
theorem discreteBdgLowerMomentConst_two : discreteBdgLowerMomentConst 2 = 1 := by
  simp [discreteBdgLowerMomentConst_def]

/-- Positivity of `discreteBdgLowerMomentConst p` for every $p > 1$. -/
theorem discreteBdgLowerMomentConst_pos {p : ℝ} (hp : 1 < p) :
    0 < discreteBdgLowerMomentConst p := by
  rw [discreteBdgLowerMomentConst_def]
  split_ifs with h1 h2
  · have hq : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
    have hC : 0 < discreteBdgConst (p / (p - 1)) := discreteBdgConst_pos _
    exact Real.rpow_pos_of_pos (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)) _
  · norm_num
  · have hpm2 : 0 < p - 2 := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
    have hp0 : 0 < p := zero_lt_one.trans hp
    positivity

/-- Explicit lower BDG constant $c_p > 0$ in the $L^p$-norm form
$c_p \|[M]_N^{1/2}\|_{L^p} \le \|M_N^*\|_{L^p}$ for $1 < p < \infty$, equal to $1$ at $p = 2$. -/
noncomputable def discreteBdgLowerConst (p : ℝ) : ℝ :=
  discreteBdgLowerMomentConst p ^ (-(1 / p))

/-- Definitional formula for `discreteBdgLowerConst`. -/
theorem discreteBdgLowerConst_def (p : ℝ) :
    discreteBdgLowerConst p = discreteBdgLowerMomentConst p ^ (-(1 / p)) :=
  (rfl)

/-- At exponent $p = 2$, `discreteBdgLowerConst 2 = 1`. -/
@[simp, grind =]
theorem discreteBdgLowerConst_two : discreteBdgLowerConst 2 = 1 := by
  simp [discreteBdgLowerConst_def]

/-- Positivity of `discreteBdgLowerConst p` for every $p > 1$. -/
theorem discreteBdgLowerConst_pos {p : ℝ} (hp : 1 < p) : 0 < discreteBdgLowerConst p :=
  Real.rpow_pos_of_pos (discreteBdgLowerMomentConst_pos hp) _

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hmul

private lemma young_sq_rpow_sub_two {p C u v : ℝ} (hp : 2 < p) (hC : 0 < C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    C * (v ^ 2 * u ^ (p - 2)) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p + (1 / 4) * u ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  set a : ℝ := C * (4 : ℝ) ^ ((p - 2) / p) * v ^ 2
  set b : ℝ := (4 : ℝ) ^ (-((p - 2) / p)) * u ^ (p - 2)
  have hconj : (p / 2).HolderConjugate (p / (p - 2)) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [hp0.ne', hpm2.ne']; ring⟩
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hconj
  have hab : a * b = C * (v ^ 2 * u ^ (p - 2)) := by
    have h4 : (4 : ℝ) ^ ((p - 2) / p) * (4 : ℝ) ^ (-((p - 2) / p)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    dsimp only [a, b]; linear_combination C * (v ^ 2 * u ^ (p - 2)) * h4
  have ha_pow : a ^ (p / 2) / (p / 2) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p :=
    (div_le_self (by positivity) (by linarith)).trans (le_of_eq (by
      dsimp only [a]
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hC.le (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (p - 2) / p * (p / 2) = (p - 2) / 2 by field_simp [hp0.ne'],
        show (4 : ℝ) ^ ((p - 2) / 2) = (2 : ℝ) ^ (p - 2) by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; congr 1; ring,
        ← Real.rpow_natCast v 2, ← Real.rpow_mul hv,
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]))
  have hb_pow : b ^ (p / (p - 2)) / (p / (p - 2)) ≤ (1 / 4) * u ^ p :=
    (div_le_self (by positivity) ((one_le_div hpm2).mpr (by linarith))).trans (le_of_eq (by
      dsimp only [b]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show -((p - 2) / p) * (p / (p - 2)) = -1 by field_simp [hp0.ne', hpm2.ne'],
        Real.rpow_neg_one, one_div, ← Real.rpow_mul hu,
        show (p - 2) * (p / (p - 2)) = p by field_simp [hpm2.ne']]))
  linarith

private lemma lintegral_meas_lt_mul_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_meas : Measurable f) :
    ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | c * t < f ω} * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal ((1 / c) ^ p) * ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ := by
  have heq := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω ↦ f ω / c)
    (.of_forall fun ω ↦ div_nonneg (hf_nn ω) hc.le) (hf_meas.div_const c).aemeasurable hp
  simp_rw [show ∀ t : ℝ, {ω | t < f ω / c} = {ω | c * t < f ω} from fun t ↦ by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [lt_div_iff₀ hc, mul_comm]] at heq
  rw [← heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (hf_nn ω)]
    congr 2; ring

private lemma stronglyAdapted_norm {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → E}
    (hX : StronglyAdapted ℱ X) : StronglyAdapted ℱ (fun k ω ↦ ‖X k ω‖) :=
  fun k ↦ continuous_norm.comp_stronglyMeasurable (hX k)

private lemma norm_sub_le_sqrt_quadraticVariation {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) {k N : ℕ} (hk : k < N) (ω : Ω) :
    ‖M (k + 1) ω - M k ω‖ ≤ Real.sqrt (quadraticVariation M N ω) := by
  rw [← Real.sqrt_sq (norm_nonneg _), quadraticVariation_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖M (j + 1) ω - M j ω‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk))

private lemma sqrt_quadraticVariation_rpow_eq {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (N : ℕ) (p : ℝ) (ω : Ω) :
    Real.sqrt (quadraticVariation M N ω) ^ p = quadraticVariation M N ω ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (quadraticVariation_nonneg M N ω)]; congr 1; ring

private lemma integrable_inner_of_memLp_holder {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ}
    (hpq : p.HolderConjugate q) {f g : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ inner ℝ (f ω) (g ω)) μ :=
    (innerSL ℝ).continuous₂.comp_aestronglyMeasurable₂
      hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact (hf.norm.integrable_mul hg.norm).mono' hmeas (.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, Pi.mul_apply, norm_norm] using
      abs_real_inner_le_norm (f ω) (g ω))

end ConstantsAndHelpers

/-! ### Hilbert-space lower discrete BDG: $p > 2$ (good-$\lambda$) -/

section HilbertLowerCaseGtTwo

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m0}

omit [CompleteSpace E] in
private lemma bdg_lower_gt_two_tail_sub {M : ℕ → Ω → E} (N : ℕ)
    {δ t : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (ht : 0 < t) :
    let A : ℕ → Set Ω := fun k ↦
      {ω | t ^ 2 < quadraticVariation M k ω ∧ partialSups (fun j ω' ↦ ‖M j ω'‖) k ω ≤ δ * t}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with | 0 => 0 | k + 1 => (A k).indicator 1 ω
    {ω | 2 * t < Real.sqrt (quadraticVariation M N ω)} ⊆
      {ω | δ * t < partialSups (fun k ω' ↦ ‖M k ω'‖) N ω} ∪
        {ω | 2 * t ^ 2 < quadraticVariation (martingaleTransform H M) N ω} := by
  intro A H ω hVω
  by_cases hUω : δ * t < partialSups (fun k ω' ↦ ‖M k ω'‖) N ω
  · exact Or.inl hUω
  right
  have hU_le : partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ≤ δ * t := not_lt.mp hUω
  have hqvN_gt : 4 * t ^ 2 < quadraticVariation M N ω := by
    have h1 : (2 * t) ^ 2 < Real.sqrt (quadraticVariation M N ω) ^ 2 :=
      pow_lt_pow_left₀ hVω (by positivity) two_ne_zero
    rw [Real.sq_sqrt (quadraticVariation_nonneg M N ω)] at h1
    linarith
  classical
  have hex : ∃ m, t ^ 2 < quadraticVariation M m ω := ⟨N, by nlinarith [sq_pos_of_pos ht]⟩
  let m := Nat.find hex
  have hm_spec : t ^ 2 < quadraticVariation M m ω := Nat.find_spec hex
  have hm_min : ∀ k < m, quadraticVariation M k ω ≤ t ^ 2 :=
    fun k hk ↦ not_lt.mp (Nat.find_min hex hk)
  have hm_le_N : m ≤ N := Nat.find_min' hex (by nlinarith [sq_pos_of_pos ht])
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [show m = 0 by omega, quadraticVariation_zero] at hm_spec
    linarith [sq_nonneg t]
  have hm1_lt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
  have hjump_le : ‖M m ω - M (m - 1) ω‖ ≤ 2 * δ * t := by
    have h1 : ‖M m ω‖ ≤ δ * t :=
      (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) hm_le_N ω).trans hU_le
    have h2 : ‖M (m - 1) ω‖ ≤ δ * t :=
      (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (hm1_lt.le.trans hm_le_N) ω).trans hU_le
    exact (norm_sub_le _ _).trans (by linarith)
  have hqvm_le : quadraticVariation M m ω ≤ (1 + 4 * δ ^ 2) * t ^ 2 := by
    have hprev := hm_min (m - 1) hm1_lt
    have hsucc := quadraticVariation_succ M (m - 1) ω
    rw [Nat.sub_add_cancel hm_pos] at hsucc
    have hsq : ‖M m ω - M (m - 1) ω‖ ^ 2 ≤ 4 * δ ^ 2 * t ^ 2 := by
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (norm_nonneg _) hjump_le 2
    linarith
  have hqv_eq : quadraticVariation (martingaleTransform H M) N ω =
      quadraticVariation M N ω - quadraticVariation M m ω := by
    rw [quadraticVariation_martingaleTransform]
    have hsplit : ∀ k ∈ Finset.range N,
        H (k + 1) ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 =
          if m ≤ k then ‖M (k + 1) ω - M k ω‖ ^ 2 else 0 := fun k hk ↦ by
      by_cases hmk : m ≤ k
      · have hk_lt : k < N := Finset.mem_range.mp hk
        have hmem : ω ∈ A k := by
          refine ⟨hm_spec.trans_le (monotone_quadraticVariation M ω hmk), ?_⟩
          have hmono : partialSups (fun j ω' ↦ ‖M j ω'‖) k ω ≤
              partialSups (fun j ω' ↦ ‖M j ω'‖) N ω := by
            simp only [Pi.partialSups_apply]
            exact (partialSups (fun j ↦ ‖M j ω‖)).monotone hk_lt.le
          exact hmono.trans hU_le
        simp [H, hmem, hmk]
      · have hnot : ω ∉ A k := fun h ↦ not_lt.mpr (hm_min k (not_le.mp hmk)) h.1
        simp [H, hnot, hmk]
    have hfilt : (Finset.range N).filter (fun k ↦ m ≤ k) = Finset.Ico m N := by
      ext k; simp [and_comm]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, hfilt]
    have hadd : (∑ k ∈ Finset.range m, ‖M (k + 1) ω - M k ω‖ ^ 2) +
        ∑ k ∈ Finset.Ico m N, ‖M (k + 1) ω - M k ω‖ ^ 2 =
        ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖ ^ 2 := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm_le_N,
        Nat.Ico_zero_eq_range]
    rw [quadraticVariation_def, quadraticVariation_def]; linarith
  have h4d : 4 * δ ^ 2 ≤ 1 := by nlinarith
  change 2 * t ^ 2 < quadraticVariation (martingaleTransform H M) N ω
  rw [hqv_eq]
  nlinarith [sq_pos_of_pos ht]

private lemma bdg_lower_gt_two_tail [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (N : ℕ) (hM_L2 : ∀ n, MemLp (M n) 2 μ)
    {δ t : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (ht : 0 < t) :
    μ {ω | 2 * t < Real.sqrt (quadraticVariation M N ω)} ≤
      μ {ω | δ * t < partialSups (fun k ω' ↦ ‖M k ω'‖) N ω} +
      ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < Real.sqrt (quadraticVariation M N ω)} +
      ENNReal.ofReal (2 / t ^ 2) *
        ∫⁻ ω in {ω | t < Real.sqrt (quadraticVariation M N ω)},
          ENNReal.ofReal (partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ 2) ∂μ := by
  let U : Ω → ℝ := partialSups (fun k ω' ↦ ‖M k ω'‖) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  let A : ℕ → Set Ω := fun k ↦
    {ω | t ^ 2 < quadraticVariation M k ω ∧ partialSups (fun j ω' ↦ ‖M j ω'‖) k ω ≤ δ * t}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with | 0 => 0 | k + 1 => (A k).indicator 1 ω
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦
    stronglyMeasurable_const.indicator
      ((measurableSet_lt measurable_const
          (hM.stronglyAdapted.quadraticVariation k).measurable).inter
        (measurableSet_le
          ((stronglyAdapted_norm hM.stronglyAdapted).partialSups k).measurable measurable_const))
  have hH_le1 : ∀ k ω, |H (k + 1) ω| ≤ 1 := fun k ω ↦ by
    dsimp only [H]; by_cases h : ω ∈ A k <;> simp [h]
  let Y : ℕ → Ω → E := martingaleTransform H M
  have hY_mg := hM.martingaleTransform_of_bdd hH_sm fun k ↦ .of_forall (hH_le1 k)
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := Martingale.memLp_two_martingaleTransform fun k ↦
    ((hM_L2 (k + 1)).sub (hM_L2 k)).mono
      ((((hH_sm k).mono (ℱ.le k)).smul (((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k)))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hH_le1 k ω))
  have hYN_norm_le : ∀ ω, ‖Y N ω‖ ^ 2 ≤
      {ω' | t < V ω'}.indicator (fun ω' ↦ 4 * (δ * t) ^ 2 + 4 * U ω' ^ 2) ω := fun ω ↦ by
    by_cases hVω : t < V ω
    · rw [Set.indicator_of_mem hVω]
      let K : Finset ℕ := (Finset.range N).filter fun k ↦ ω ∈ A k
      rcases K.eq_empty_or_nonempty with hK | hKne
      · have hY0 : Y N ω = 0 := by
          simp only [Y, martingaleTransform_def]
          exact Finset.sum_eq_zero fun k hk ↦ by
            have : ω ∉ A k := fun hmem ↦ Finset.notMem_empty k
              (hK ▸ Finset.mem_filter.mpr ⟨hk, hmem⟩)
            simp [H, this]
        rw [hY0, norm_zero, zero_pow two_ne_zero]
        positivity
      · set k₁ := K.min' hKne
        set k₂ := K.max' hKne
        have hk₁_mem := Finset.min'_mem K hKne
        have hk₂_mem := Finset.max'_mem K hKne
        have hk₁_lt : k₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1
        have hk₂_lt : k₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₂_mem).1
        have hk₁_le_k₂ : k₁ ≤ k₂ := Finset.min'_le K k₂ hk₂_mem
        have hIco_mem : ∀ k ∈ Finset.Ico k₁ (k₂ + 1), ω ∈ A k := fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          refine ⟨(Finset.mem_filter.mp hk₁_mem).2.1.trans_le
              (monotone_quadraticVariation M ω h1), ?_⟩
          have hmono : partialSups (fun j ω' ↦ ‖M j ω'‖) k ω ≤
              partialSups (fun j ω' ↦ ‖M j ω'‖) k₂ ω := by
            simp only [Pi.partialSups_apply]
            exact (partialSups (fun j ↦ ‖M j ω‖)).monotone (Nat.lt_succ_iff.mp h2)
          exact hmono.trans (Finset.mem_filter.mp hk₂_mem).2.2
        have hsum_eq : Y N ω = M (k₂ + 1) ω - M k₁ ω := by
          simp only [Y, martingaleTransform_def]
          have hcongr : ∀ k ∈ Finset.range N,
              H (k + 1) ω • (M (k + 1) ω - M k ω) =
                if k ∈ Finset.Ico k₁ (k₂ + 1) then M (k + 1) ω - M k ω else 0 := fun k hk ↦ by
            by_cases hmem : k ∈ Finset.Ico k₁ (k₂ + 1)
            · simp [H, hIco_mem k hmem, hmem]
            · have hnot : ω ∉ A k := fun hA ↦ by
                have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hk, hA⟩
                exact hmem (Finset.mem_Ico.mpr ⟨Finset.min'_le K k hkK,
                  Nat.lt_succ_of_le (Finset.le_max' K k hkK)⟩)
              simp [H, hnot, hmem]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (fun k hk ↦ Finset.mem_range.mpr
              ((Finset.mem_Ico.mp hk).2.trans_le (Nat.succ_le_of_lt hk₂_lt))),
            Finset.sum_Ico_eq_sub _ (hk₁_le_k₂.trans (Nat.le_succ k₂)),
            Finset.sum_range_sub (fun j ↦ M j ω) (k₂ + 1),
            Finset.sum_range_sub (fun j ↦ M j ω) k₁]
          abel
        have hk₁_norm : ‖M k₁ ω‖ ≤ δ * t :=
          (le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) le_rfl ω).trans
            (Finset.mem_filter.mp hk₁_mem).2.2
        have hk₂_norm : ‖M (k₂ + 1) ω‖ ≤ U ω :=
          le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) (Nat.succ_le_of_lt hk₂_lt) ω
        have hY_le : ‖Y N ω‖ ≤ δ * t + U ω := by
          rw [hsum_eq]
          exact (norm_sub_le _ _).trans (by linarith)
        calc ‖Y N ω‖ ^ 2 ≤ (δ * t + U ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY_le 2
          _ ≤ 2 * (δ * t) ^ 2 + 2 * U ω ^ 2 := by nlinarith [sq_nonneg (δ * t - U ω)]
          _ ≤ 4 * (δ * t) ^ 2 + 4 * U ω ^ 2 := by
              have hdt2 : 0 ≤ (δ * t) ^ 2 := sq_nonneg _
              have hU2 : 0 ≤ U ω ^ 2 := sq_nonneg _
              linarith
    · rw [Set.indicator_of_notMem hVω]
      have hqvN : quadraticVariation M N ω ≤ t ^ 2 := by
        have h1 : Real.sqrt (quadraticVariation M N ω) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (not_lt.mp hVω) 2
        rwa [Real.sq_sqrt (quadraticVariation_nonneg M N ω)] at h1
      have hY0 : Y N ω = 0 := by
        simp only [Y, martingaleTransform_def]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hnot : ω ∉ A k := fun hmem ↦ not_le.mpr hmem.1
            ((monotone_quadraticVariation M ω (Finset.mem_range.mp hk).le).trans hqvN)
          simp [H, hnot]
      rw [hY0, norm_zero, zero_pow two_ne_zero]
  have hV_mset : MeasurableSet {ω | t < V ω} := measurableSet_lt measurable_const
    (Real.continuous_sqrt.comp_stronglyMeasurable
      ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))).measurable
  have hqvY_int : Integrable (quadraticVariation Y N) μ := by
    rw [show quadraticVariation Y N = ∑ k ∈ Finset.range N, fun ω ↦ ‖Y (k + 1) ω - Y k ω‖ ^ 2 by
      ext ω; simp [quadraticVariation_def]]
    exact integrable_finsetSum' _ fun k _ ↦
      ((hY_L2 (k + 1)).sub (hY_L2 k)).integrable_norm_pow (by norm_num)
  have hYN_sq_int : Integrable (fun ω ↦ ‖Y N ω‖ ^ 2) μ :=
    (hY_L2 N).integrable_norm_pow (by norm_num)
  have hpyth := hY_mg.integral_norm_sq_eq_add_quadraticVariation hY_L2 N
  simp only [martingaleTransform_zero, norm_zero, zero_pow two_ne_zero, integral_zero,
    zero_add] at hpyth
  have hpyth' : ∫ ω, ‖Y N ω‖ ^ 2 ∂μ = ∫ ω, quadraticVariation Y N ω ∂μ := hpyth
  have hmarkov : ENNReal.ofReal (2 * t ^ 2) * μ {ω | 2 * t ^ 2 < quadraticVariation Y N ω} ≤
      ENNReal.ofReal (∫ ω, quadraticVariation Y N ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqvY_int
        (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω), ← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_lt measurable_const
        ((hY_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable) fun ω hω ↦
      ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans (setLIntegral_le_lintegral _ _)
  have hlint_Y : ∫⁻ ω, ENNReal.ofReal (‖Y N ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 * (δ * t) ^ 2) * μ {ω | t < V ω} +
        ENNReal.ofReal 4 * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hYN_norm_le ω)).trans ?_
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left measurable_const, ← lintegral_indicator hV_mset]
    refine le_of_eq (lintegral_congr fun ω ↦ ?_)
    by_cases h : ω ∈ {ω' | t < V ω'}
    · simp only [h, Set.indicator_of_mem]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · simp [h]
  change ENNReal.ofReal (2 * t ^ 2) * μ {ω | 2 * t ^ 2 < quadraticVariation Y N ω} ≤
      ENNReal.ofReal (∫ ω, quadraticVariation Y N ω ∂μ) at hmarkov
  rw [← hpyth', ofReal_integral_eq_lintegral_ofReal hYN_sq_int (.of_forall fun ω ↦ sq_nonneg _)]
    at hmarkov
  have hinv_pos : 0 < (2 * t ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hcheb : μ {ω | 2 * t ^ 2 < quadraticVariation Y N ω} ≤
      ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω} +
        ENNReal.ofReal (2 / t ^ 2) * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ := by
    have hmul := mul_le_mul_right (hmarkov.trans hlint_Y) (ENNReal.ofReal (2 * t ^ 2)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hinv_pos.le, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hinv_pos.le, ← ENNReal.ofReal_mul hinv_pos.le] at hmul
    refine hmul.trans (le_of_eq ?_)
    congr 2
    · congr 1; field_simp [ht.ne']; norm_num
    · congr 1; field_simp [ht.ne']; norm_num
  exact ((measure_mono (bdg_lower_gt_two_tail_sub N hδ_pos hδ_half ht)).trans
    (measure_union_le _ _)).trans (by rw [add_assoc]; gcongr)

/-- Hilbert-space lower discrete BDG inequality in the super-quadratic regime $p > 2$. -/
theorem Martingale.bdg_lower_gt_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    (N : ℕ) {p : ℝ} (hp : 2 < p) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hsup : Integrable (fun ω ↦ partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p) μ) :
    ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      discreteBdgLowerMomentConst p *
        ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  let U : Ω → ℝ := partialSups (fun k ω' ↦ ‖M k ω'‖) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
    (norm_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun _ ↦ Real.sqrt_nonneg _
  have hU_sm : StronglyMeasurable U :=
    ((stronglyAdapted_norm hM.stronglyAdapted).partialSups N).mono (ℱ.le N)
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hV_le_U : ∀ ω, V ω ≤ 2 * (N : ℝ) * U ω := fun ω ↦ by
    have hsum_le : ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖ ≤ 2 * (N : ℝ) * U ω := by
      calc ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖
          ≤ ∑ k ∈ Finset.range N, (U ω + U ω) := Finset.sum_le_sum fun k hk ↦ by
            have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
            exact (norm_sub_le _ _).trans (add_le_add
              (le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) hkN ω)
              (le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) (Nat.le_of_succ_le hkN) ω))
        _ = 2 * (N : ℝ) * U ω := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hqv_le : quadraticVariation M N ω ≤ (∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖) ^ 2 := by
      rw [quadraticVariation_def]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    exact (Real.sqrt_le_sqrt hqv_le).trans
      ((Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).le.trans hsum_le)
  have hV_rpow_int : Integrable (fun ω ↦ V ω ^ p) μ :=
    (hsup.const_mul ((2 * (N : ℝ)) ^ p)).mono' (hV_sm.measurable.pow_const p).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hV_nn ω) p),
          ← Real.mul_rpow (by positivity) (hU_nn ω)]
        exact Real.rpow_le_rpow (hV_nn ω) (hV_le_U ω) hp0.le)
  set δ : ℝ := 1 / (4 * (2 : ℝ) ^ (p / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two (by positivity)
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  let ν : Measure Ω := μ.withDensity (fun ω ↦ ENNReal.ofReal (U ω ^ 2))
  set LU := ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ
  set LV := ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ
  set L3 := ∫⁻ ω, ENNReal.ofReal (U ω ^ 2 * V ω ^ (p - 2)) ∂μ
  have hT3 : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal (2 / t ^ 2) *
        ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ) *
        ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (2 * p / (p - 2)) * L3 := by
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (2 / t ^ 2) *
          ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ) *
          ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (2 / (p - 2)) *
          (ENNReal.ofReal (p - 2) *
            ∫⁻ t in Ioi (0 : ℝ), ν {ω | t < V ω} * ENNReal.ofReal (t ^ (p - 2 - 1))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hpm2.ne',
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [withDensity_apply _ (measurableSet_lt measurable_const hV_sm.measurable)]
      have hpow : 2 / t ^ 2 * t ^ (p - 1) = 2 * t ^ (p - 2 - 1) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast t 2,
          ← Real.rpow_sub (mem_Ioi.mp ht)]; congr 2; norm_num; ring
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), hpow,
        ENNReal.ofReal_mul zero_le_two]; ring
    rw [hcongr, ← lintegral_rpow_eq_lintegral_meas_lt_mul ν (.of_forall hV_nn)
        hV_sm.measurable.aemeasurable hpm2,
      lintegral_withDensity_eq_lintegral_mul _ (hU_sm.measurable.pow_const 2).ennreal_ofReal
        (hV_sm.measurable.pow_const (p - 2)).ennreal_ofReal,
      ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, show p * (2 / (p - 2)) = 2 * p / (p - 2) by ring]
    congr 2 with ω; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  have hm1 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < U ω} * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        (mul_le_mul_of_nonneg_left hst hδ_pos.le).trans_lt h).mul
      (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
  have hm2 : AEMeasurable (fun t : ℝ ↦
      (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.mul (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        hst.trans_lt h)).mul (measurable_id.pow_const (p - 1)).ennreal_ofReal).aemeasurable
  have hlint : ENNReal.ofReal ((1 / 2) ^ p) * LV ≤ ENNReal.ofReal ((1 / δ) ^ p) * LU +
      ENNReal.ofReal (2 * δ ^ 2) * LV + ENNReal.ofReal (2 * p / (p - 2)) * L3 := by
    rw [← lintegral_meas_lt_mul_scale two_pos hp0 hV_nn hV_sm.measurable,
      ← lintegral_meas_lt_mul_scale hδ_pos hp0 hU_nn hU_sm.measurable, ← hT3]
    have hT2 : ENNReal.ofReal (2 * δ ^ 2) * LV = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)) := by
      dsimp only [LV]
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hV_nn)
          hV_sm.measurable.aemeasurable hp0, ← mul_assoc, mul_comm (ENNReal.ofReal (2 * δ ^ 2)),
        mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 2 with t; ring
    have hm12 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < U ω} * ENNReal.ofReal (t ^ (p - 1)) +
        (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)))
        (volume.restrict (Ioi 0)) := hm1.add hm2
    rw [hT2, ← mul_add, ← mul_add]; gcongr
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
      have := bdg_lower_gt_two_tail hM N hL2 hδ_pos hδ_half (mem_Ioi.mp ht)
      rw [← add_mul, ← add_mul]; gcongr
  set C3 : ℝ := 2 ^ (p + 1) * (p / (p - 2))
  have hC3_pos : 0 < C3 := by positivity
  have hmul2p : LV ≤ ENNReal.ofReal ((8 * (2 : ℝ) ^ (p / 2)) ^ p) * LU +
      ENNReal.ofReal (1 / 8) * LV + ENNReal.ofReal C3 * L3 := by
    have hstep := mul_le_mul_right hlint (ENNReal.ofReal ((2 : ℝ) ^ p))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hstep
    have h2d2 : (2 : ℝ) ^ p * (2 * δ ^ 2) = 1 / 8 := by
      dsimp only [δ]
      rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2,
        ← Real.rpow_mul zero_le_two, show p / 2 * (2 : ℕ) = p by norm_num]
      field_simp [(Real.rpow_pos_of_pos two_pos p).ne']; norm_num
    have h2d : (2 : ℝ) ^ p * (1 / δ) ^ p = (8 * (2 : ℝ) ^ (p / 2)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; dsimp only [δ]; field_simp; ring
    have h2p3 : (2 : ℝ) ^ p * (2 * p / (p - 2)) = C3 := by
      dsimp only [C3]; rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    rwa [h2d2, h2d, h2p3] at hstep
  have hterm3 : ENNReal.ofReal C3 * L3 ≤
      ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LU + ENNReal.ofReal (1 / 4) * LV := by
    have hmU : AEMeasurable (fun ω ↦ ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) *
        ENNReal.ofReal (U ω ^ p)) μ :=
      (measurable_const.mul (hU_sm.measurable.pow_const p).ennreal_ofReal).aemeasurable
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmU]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul hC3_pos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hU_nn ω) p))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hV_nn ω) p))]
    exact ENNReal.ofReal_le_ofReal (young_sq_rpow_sub_two hp hC3_pos (hV_nn ω) (hU_nn ω))
  have hfin : LV ≤ ENNReal.ofReal ((8 * (2 : ℝ) ^ (p / 2)) ^ p) * LU +
      ENNReal.ofReal (1 / 8) * LV +
      (ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LU + ENNReal.ofReal (1 / 4) * LV) :=
    hmul2p.trans (by gcongr)
  set IU : ℝ := ∫ ω, U ω ^ p ∂μ; set IV : ℝ := ∫ ω, V ω ^ p ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg fun ω ↦ Real.rpow_nonneg (hU_nn ω) p
  have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p
  have hLU : LU = ENNReal.ofReal IU := (ofReal_integral_eq_lintegral_ofReal hsup
    (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p)).symm
  have hLV : LV = ENNReal.ofReal IV := (ofReal_integral_eq_lintegral_ofReal hV_rpow_int
    (.of_forall fun ω ↦ Real.rpow_nonneg (hV_nn ω) p)).symm
  rw [hLU, hLV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  rw [discreteBdgLowerMomentConst_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hp.le h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hp.ne' h).elim),
    show ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ = IV from
      integral_congr_ae (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)]
  linarith

end HilbertLowerCaseGtTwo

/-! ### Hilbert-space lower discrete BDG: $1 < p < 2$ (duality) -/

section HilbertLowerCaseLtTwo

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m0}

private lemma norm_sq_le_condExp_norm_sq [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {Z : Ω → E} (hZ : MemLp Z 2 μ) :
    (fun ω ↦ ‖μ[Z | m] ω‖ ^ 2) ≤ᵐ[μ] μ[fun ω ↦ ‖Z ω‖ ^ 2 | m] := by
  have hcvx : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
    (convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  exact hcvx.map_condExp_le_univ hm hcont.lowerSemicontinuous (hZ.integrable one_le_two)
    (hZ.integrable_norm_pow (by norm_num))

private lemma condExp_sub_eq_zero_of_martingale [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] 0 := by
  have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
  have hce : μ[M k | ℱ k] = M k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
  filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ k)] with ω hs heq
  change μ[M (k + 1) - M k | ℱ k] ω = 0
  rw [hs, Pi.sub_apply, heq, hce, sub_self]

/-- Hilbert-space lower discrete BDG inequality in the sub-quadratic regime $1 < p < 2$. -/
theorem Martingale.bdg_lower_lt_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (N : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      discreteBdgLowerMomentConst p * ∫ ω, ‖M N ω‖ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq2 : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ hpm1]; linarith
  have hq0 : 0 < q := zero_lt_two.trans hq2
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun _ ↦ Real.sqrt_nonneg _
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hM_Lp : ∀ k ≤ N, MemLp (M k) (ENNReal.ofReal p) μ := fun k hk ↦
    (hMN_Lp.condExp (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le)
      (m := ℱ k)).ae_eq (hM.condExp_ae_eq hk)
  have hΔ_Lp : ∀ k < N, MemLp (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal p) μ := fun k hk ↦
    (hM_Lp (k + 1) hk).sub (hM_Lp k hk.le)
  have hV_Lp : MemLp V (ENNReal.ofReal p) μ := by
    have hsum_Lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖)
        (ENNReal.ofReal p) μ :=
      memLp_finsetSum (Finset.range N) fun k hk ↦ (hΔ_Lp k (Finset.mem_range.mp hk)).norm
    refine hsum_Lp.mono' hV_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hV_nn ω)]
    have hqv_le : quadraticVariation M N ω ≤ (∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖) ^ 2 := by
      rw [quadraticVariation_def]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    exact (Real.sqrt_le_sqrt hqv_le).trans
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).le
  have hV_rpow_int : Integrable (fun ω ↦ V ω ^ p) μ := by
    have h1 := (integrable_norm_rpow_iff hV_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hV_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hV_nn ω)])
  let Δ : ℕ → Ω → E := fun k ω ↦ M (k + 1) ω - M k ω
  let Z : ℕ → Ω → E := fun k ω ↦ if 0 < V ω then (V ω ^ (p - 2)) • Δ k ω else 0
  have hΔ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Δ k) := fun k ↦
    (hM.stronglyMeasurable (k + 1)).sub ((hM.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))
  have hZ_sm : ∀ k, StronglyMeasurable (Z k) := fun k ↦ by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_const hV_sm.measurable)
      ((hV_sm.measurable.pow_const (p - 2)).stronglyMeasurable.smul
        ((hΔ_sm k).mono (ℱ.le (k + 1)))) stronglyMeasurable_const
  have hZ_norm_le : ∀ k < N, ∀ ω, ‖Z k ω‖ ≤ V ω ^ (p - 1) := fun k hk ω ↦ by
    dsimp only [Z]; split_ifs with hV0
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hV0.le _)]
      have hΔV : ‖Δ k ω‖ ≤ V ω := norm_sub_le_sqrt_quadraticVariation M hk ω
      calc V ω ^ (p - 2) * ‖Δ k ω‖ ≤ V ω ^ (p - 2) * V ω :=
            mul_le_mul_of_nonneg_left hΔV (Real.rpow_nonneg hV0.le _)
        _ = V ω ^ (p - 1) := by
            rw [← Real.rpow_add_one hV0.ne', show p - 2 + 1 = p - 1 by ring]
    · rw [norm_zero]; exact Real.rpow_nonneg (hV_nn ω) _
  have hVp_eq : ∀ ω, ∑ k ∈ Finset.range N, ‖Z k ω‖ ^ 2 = V ω ^ (2 * p - 2) := fun ω ↦ by
    rcases eq_or_lt_of_le (hV_nn ω) with hV0 | hV0
    · have hqv0 : quadraticVariation M N ω = 0 := by
        simpa [V, ← hV0] using (Real.sq_sqrt (quadraticVariation_nonneg M N ω)).symm
      rw [← hV0, Real.zero_rpow (by linarith : 2 * p - 2 ≠ 0)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := hZ_norm_le k (Finset.mem_range.mp hk) ω
        rw [← hV0, Real.zero_rpow hpm1.ne'] at this
        rw [show ‖Z k ω‖ = 0 from le_antisymm this (norm_nonneg _), zero_pow two_ne_zero]
    · simp only [Z, hV0, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hV0.le _),
        mul_pow, ← Finset.mul_sum]
      rw [show ∑ x ∈ Finset.range N, ‖Δ x ω‖ ^ 2 = quadraticVariation M N ω from
          (quadraticVariation_def M N ω).symm,
        show quadraticVariation M N ω = V ω ^ 2 from
          (Real.sq_sqrt (quadraticVariation_nonneg M N ω)).symm,
        ← Real.rpow_natCast (V ω ^ (p - 2)) 2, ← Real.rpow_mul hV0.le,
        ← Real.rpow_natCast (V ω) 2, ← Real.rpow_add hV0]
      congr 1; push_cast; ring
  have hpair_eq : ∀ ω, ∑ k ∈ Finset.range N, inner ℝ (Δ k ω) (Z k ω) = V ω ^ p := fun ω ↦ by
    rcases eq_or_lt_of_le (hV_nn ω) with hV0 | hV0
    · rw [← hV0, Real.zero_rpow hp0.ne']
      exact Finset.sum_eq_zero fun k _ ↦ by simp [Z, show ¬ 0 < V ω by linarith]
    · simp only [Z, hV0, ↓reduceIte, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← Finset.mul_sum]
      rw [show ∑ x ∈ Finset.range N, ‖Δ x ω‖ ^ 2 = quadraticVariation M N ω from
          (quadraticVariation_def M N ω).symm,
        show quadraticVariation M N ω = V ω ^ 2 from
          (Real.sq_sqrt (quadraticVariation_nonneg M N ω)).symm,
        ← Real.rpow_natCast (V ω) 2, ← Real.rpow_add hV0]
      congr 1; push_cast; ring
  have hV_Lq_rpow : MemLp (fun ω ↦ V ω ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have hdiv := hV_Lp.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hp0)) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpm1.le, ← ENNReal.ofReal_div_of_pos hpm1] at hdiv
    exact hdiv.ae_eq (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hV_nn ω)])
  have hZ_Lq : ∀ k < N, MemLp (Z k) (ENNReal.ofReal q) μ := fun k hk ↦
    hV_Lq_rpow.mono' (hZ_sm k).aestronglyMeasurable (.of_forall fun ω ↦ by
      have hnn : 0 ≤ V ω ^ (p - 1) := Real.rpow_nonneg (hV_nn ω) _
      simpa only [Real.norm_of_nonneg hnn] using hZ_norm_le k hk ω)
  have hZ_L2 : ∀ k < N, MemLp (Z k) 2 μ := fun k hk ↦
    (hZ_Lq k hk).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq2.le)
  let D : ℕ → Ω → E := fun k ω ↦ if k < N then μ[Z k | ℱ (k + 1)] ω - μ[Z k | ℱ k] ω else 0
  let Nmg : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, D k ω
  have hD_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦ by
    by_cases hk : k < N
    · simp only [D, hk, ↓reduceIte]
      exact stronglyMeasurable_condExp.sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
    · simp only [D, hk, ↓reduceIte]; exact stronglyMeasurable_const
  have hD_Lq : ∀ k, MemLp (D k) (ENNReal.ofReal q) μ := fun k ↦ by
    by_cases hk : k < N
    · simp only [D, hk, ↓reduceIte]
      have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
      exact ((hZ_Lq k hk).condExp hq1).sub ((hZ_Lq k hk).condExp hq1)
    · simp only [D, hk, ↓reduceIte]; exact MemLp.zero
  have hD_int : ∀ k, Integrable (D k) μ := fun k ↦
    (hD_Lq k).integrable (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q))
  have hD_ce : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    by_cases hk : k < N
    · simp only [D, hk, ↓reduceIte]
      have htower := ℱ.condExp_condExp (μ := μ) (Z k) (Nat.le_succ k)
      have hce : μ[μ[Z k | ℱ k] | ℱ k] = μ[Z k | ℱ k] :=
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [condExp_sub (integrable_condExp (m := ℱ (k + 1)) (f := Z k))
        (integrable_condExp (m := ℱ k) (f := Z k)) (ℱ k), htower] with ω hsub htw
      simp only [Pi.sub_apply, Pi.zero_apply] at hsub htw ⊢
      change μ[μ[Z k | ℱ (k + 1)] - μ[Z k | ℱ k] | ℱ k] ω = 0
      rw [hsub, htw, show μ[μ[Z k | ℱ k] | ℱ k] ω = μ[Z k | ℱ k] ω from congrFun hce ω, sub_self]
    · have hD0 : D k = 0 := by ext ω; simp [D, hk]
      rw [hD0, condExp_zero]
  have hN_mg : Martingale Nmg ℱ μ := by
    have hadp : StronglyAdapted ℱ Nmg := fun n ↦ by
      rw [show Nmg n = ∑ k ∈ Finset.range n, D k by ext ω; simp [Nmg]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hD_sm k).mono (ℱ.mono (Finset.mem_range.mp hk))
    have hint : ∀ n, Integrable (Nmg n) μ := fun n ↦ by
      rw [show Nmg n = ∑ k ∈ Finset.range n, D k by ext ω; simp [Nmg]]
      exact integrable_finsetSum' _ fun k _ ↦ hD_int k
    refine ⟨hadp, fun {s t} hst ↦ ?_⟩
    induction t, hst using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
    | succ k hsk ih =>
      rw [show Nmg (k + 1) = Nmg k + D k by ext ω; simp [Nmg, Finset.sum_range_succ]]
      have htower : μ[D k | ℱ s] =ᵐ[μ] 0 :=
        (ℱ.condExp_condExp (D k) hsk).symm.trans
          ((condExp_congr_ae (hD_ce k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hint k) (hD_int k) (ℱ s), ih, htower] with ω hadd hih htw
      simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw; rw [hadd, hih, htw, add_zero]
  have hN0 : ∀ ω, Nmg 0 ω = 0 := fun _ ↦ by simp [Nmg]
  have hN_inc : ∀ k, Nmg (k + 1) - Nmg k = D k := fun k ↦ by
    ext ω; simp [Nmg, Finset.sum_range_succ]
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le
  have hq1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
  have hcross_lt : ∀ j k, j < k → j < N → k < N →
      ∫ ω, inner ℝ (Δ j ω) (D k ω) ∂μ = 0 := fun j k hjk hjN _ ↦ by
    have hprod := integrable_inner_of_memLp_holder hpq (hΔ_Lp j hjN) (hD_Lq k)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      ((hΔ_sm j).mono (ℱ.mono hjk)) hprod (hD_int k)
    rw [← integral_condExp (ℱ.le k)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hD_ce k] with ω hp hce
    change μ[fun ω' ↦ (innerSL ℝ) (Δ j ω') (D k ω') | ℱ k] ω = 0
    rw [hp, show μ[D k | ℱ k] ω = 0 from hce]; exact inner_zero_right _
  have hcross_gt : ∀ j k, k < j → j < N → k < N →
      ∫ ω, inner ℝ (Δ j ω) (D k ω) ∂μ = 0 := fun j k hkj hjN _ ↦ by
    have hprod := integrable_inner_of_memLp_holder hpq (hΔ_Lp j hjN) (hD_Lq k)
    have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
      ((hD_sm k).mono (ℱ.mono hkj)) hprod ((hΔ_Lp j hjN).integrable hp1_enn)
    rw [← integral_condExp (ℱ.le j)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, condExp_sub_eq_zero_of_martingale hM j] with ω hp hce
    change μ[fun ω' ↦ (innerSL ℝ) (Δ j ω') (D k ω') | ℱ j] ω = 0
    rw [hp, show μ[Δ j | ℱ j] ω = 0 from hce]; exact inner_zero_left _
  have hdiag : ∀ k < N,
      ∫ ω, inner ℝ (Δ k ω) (D k ω) ∂μ = ∫ ω, inner ℝ (Δ k ω) (Z k ω) ∂μ := fun k hk ↦ by
    have hD_eq : D k = fun ω ↦ μ[Z k | ℱ (k + 1)] ω - μ[Z k | ℱ k] ω := by
      ext ω; simp [D, hk]
    have hp1 : Integrable (fun ω ↦ inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω)) μ :=
      integrable_inner_of_memLp_holder hpq (hΔ_Lp k hk) ((hZ_Lq k hk).condExp hq1_enn)
    have hp2' : Integrable (fun ω ↦ inner ℝ (Δ k ω) (μ[Z k | ℱ k] ω)) μ :=
      integrable_inner_of_memLp_holder hpq (hΔ_Lp k hk) ((hZ_Lq k hk).condExp hq1_enn)
    have hpZ : Integrable (fun ω ↦ inner ℝ (Δ k ω) (Z k ω)) μ :=
      integrable_inner_of_memLp_holder hpq (hΔ_Lp k hk) (hZ_Lq k hk)
    have h1 : ∫ ω, inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω) ∂μ =
        ∫ ω, inner ℝ (Δ k ω) (Z k ω) ∂μ := by
      have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hΔ_sm k) hpZ
        ((hZ_Lq k hk).integrable hq1_enn)
      have hpull' : μ[fun ω ↦ inner ℝ (Δ k ω) (Z k ω) | ℱ (k + 1)] =ᵐ[μ]
          fun ω ↦ inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω) := hpull
      calc ∫ ω, inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω) ∂μ
          = ∫ ω, μ[fun ω' ↦ inner ℝ (Δ k ω') (Z k ω') | ℱ (k + 1)] ω ∂μ :=
            (integral_congr_ae hpull').symm
        _ = ∫ ω, inner ℝ (Δ k ω) (Z k ω) ∂μ := integral_condExp (ℱ.le (k + 1))
    have h2 : ∫ ω, inner ℝ (Δ k ω) (μ[Z k | ℱ k] ω) ∂μ = 0 := by
      have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
        stronglyMeasurable_condExp hp2' ((hΔ_Lp k hk).integrable hp1_enn)
      rw [← integral_condExp (ℱ.le k)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpull, condExp_sub_eq_zero_of_martingale hM k] with ω hp hce
      change μ[fun ω' ↦ (innerSL ℝ) (Δ k ω') (μ[Z k | ℱ k] ω') | ℱ k] ω = 0
      rw [hp, show μ[Δ k | ℱ k] ω = 0 from hce]; exact inner_zero_left _
    rw [hD_eq, show (fun ω ↦ inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω - μ[Z k | ℱ k] ω)) =
        (fun ω ↦ inner ℝ (Δ k ω) (μ[Z k | ℱ (k + 1)] ω) -
          inner ℝ (Δ k ω) (μ[Z k | ℱ k] ω)) by
      ext ω; exact inner_sub_right _ _ _, integral_sub hp1 hp2', h1, h2, sub_zero]
  have hduality : ∫ ω, V ω ^ p ∂μ = ∫ ω, inner ℝ (M N ω) (Nmg N ω) ∂μ := by
    have hMN_sum : ∀ ω, M N ω = ∑ j ∈ Finset.range N, Δ j ω := fun ω ↦ by
      simp [Δ, Finset.sum_range_sub (fun j ↦ M j ω) N, hM0 ω]
    have hsum_inner : ∀ ω, inner ℝ (M N ω) (Nmg N ω) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, inner ℝ (Δ j ω) (D k ω) := fun ω ↦ by
      rw [hMN_sum ω, show Nmg N ω = ∑ k ∈ Finset.range N, D k ω from rfl, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
    simp_rw [hsum_inner]
    rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦
        integrable_inner_of_memLp_holder hpq (hΔ_Lp j (Finset.mem_range.mp hj)) (hD_Lq k)]
    have hrow : ∀ j ∈ Finset.range N,
        ∫ ω, ∑ k ∈ Finset.range N, inner ℝ (Δ j ω) (D k ω) ∂μ =
          ∫ ω, inner ℝ (Δ j ω) (Z j ω) ∂μ := fun j hj ↦ by
      have hjN : j < N := Finset.mem_range.mp hj
      rw [integral_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_holder hpq (hΔ_Lp j hjN)
          (hD_Lq k),
        Finset.sum_eq_single j (fun k hk hkj ↦ by
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · exact hcross_gt j k hlt hjN (Finset.mem_range.mp hk)
          · exact hcross_lt j k hgt hjN (Finset.mem_range.mp hk))
          (fun h ↦ (h hj).elim), hdiag j hjN]
    rw [Finset.sum_congr rfl hrow, ← integral_finsetSum _ fun k hk ↦
        integrable_inner_of_memLp_holder hpq (hΔ_Lp k (Finset.mem_range.mp hk))
          (hZ_Lq k (Finset.mem_range.mp hk))]
    exact (integral_congr_ae (ae_of_all μ fun ω ↦ hpair_eq ω)).symm
  have hNmg_Lq : MemLp (Nmg N) (ENNReal.ofReal q) μ :=
    memLp_finsetSum (Finset.range N) fun k _ ↦ hD_Lq k
  have hholder : ∫ ω, V ω ^ p ∂μ ≤
      (∫ ω, ‖M N ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖Nmg N ω‖ ^ q ∂μ) ^ (1 / q) := by
    have hconj_enn : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
    have _ : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
      inferInstance
    rw [hduality]
    have h1 : ∫ ω, inner ℝ (M N ω) (Nmg N ω) ∂μ ≤ ∫ ω, ‖M N ω‖ * ‖Nmg N ω‖ ∂μ :=
      integral_mono (integrable_inner_of_memLp_holder hpq hMN_Lp hNmg_Lq)
        (hMN_Lp.norm.integrable_mul hNmg_Lq.norm) fun ω ↦
          (le_abs_self _).trans (abs_real_inner_le_norm (M N ω) (Nmg N ω))
    exact h1.trans (integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
      hMN_Lp.norm hNmg_Lq.norm)
  have hS_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, ‖Z k ω‖ ^ 2) ^ (q / 2)) μ := by
    refine hV_rpow_int.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [hVp_eq ω, ← Real.rpow_mul (hV_nn ω)]
    congr 1; dsimp only [q]; field_simp [hpm1.ne']
  let S₁ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ (k + 1)] ω
  let S₂ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ k] ω
  have hS1_nn : 0 ≤ᵐ[μ] S₁ := by
    have hterm : ∀ k ∈ Finset.range N, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ (k + 1)] := fun _ _ ↦
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    exact Finset.sum_nonneg hω
  have hS2_nn : 0 ≤ᵐ[μ] S₂ := by
    have hterm : ∀ k ∈ Finset.range N, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ k] := fun _ _ ↦
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    exact Finset.sum_nonneg hω
  let ℱ_shift : Filtration ℕ m0 :=
    ⟨fun k ↦ ℱ (k + 1), fun _ _ h ↦ ℱ.mono (Nat.succ_le_succ h), fun k ↦ ℱ.le (k + 1)⟩
  have hS1_stein : ∫ ω, S₁ ω ^ (q / 2) ∂μ ≤ (q / 2) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ := by
    have hst := integral_sum_condExp_rpow_le (ℱ := ℱ_shift) (show (1 : ℝ) ≤ q / 2 by linarith) N
      (fun k _ ↦ ((hZ_sm k).norm.pow 2).aestronglyMeasurable)
      (fun _ _ ↦ .of_forall fun _ ↦ sq_nonneg _) hS_int
    refine hst.trans (le_of_eq (congrArg ((q / 2) ^ (q / 2) * ·)
      (integral_congr_ae (.of_forall fun ω ↦ ?_))))
    dsimp only; simp only [Pi.pow_apply]
    rw [hVp_eq ω, ← Real.rpow_mul (hV_nn ω)]
    congr 1; dsimp only [q]; field_simp [hpm1.ne']
  have hS2_stein : ∫ ω, S₂ ω ^ (q / 2) ∂μ ≤ (q / 2) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ := by
    have hst := integral_sum_condExp_rpow_le (ℱ := ℱ) (show (1 : ℝ) ≤ q / 2 by linarith) N
      (fun k _ ↦ ((hZ_sm k).norm.pow 2).aestronglyMeasurable)
      (fun _ _ ↦ .of_forall fun _ ↦ sq_nonneg _) hS_int
    refine hst.trans (le_of_eq (congrArg ((q / 2) ^ (q / 2) * ·)
      (integral_congr_ae (.of_forall fun ω ↦ ?_))))
    dsimp only; simp only [Pi.pow_apply]
    rw [hVp_eq ω, ← Real.rpow_mul (hV_nn ω)]
    congr 1; dsimp only [q]; field_simp [hpm1.ne']
  have hS1_int : Integrable (fun ω ↦ S₁ ω ^ (q / 2)) μ := by
    have hS1_Lp : MemLp S₁ (ENNReal.ofReal (q / 2)) μ :=
      memLp_finsetSum (Finset.range N) fun k hk ↦ by
        have hZsq_Lp : MemLp (fun ω ↦ ‖Z k ω‖ ^ 2) (ENNReal.ofReal (q / 2)) μ := by
          have hpow := (hZ_Lq k (Finset.mem_range.mp hk)).norm_rpow_div (q := ENNReal.ofReal 2)
            (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hq0)) ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal zero_le_two, ← ENNReal.ofReal_div_of_pos two_pos] at hpow
          exact hpow.ae_eq (.of_forall fun ω ↦ by
            dsimp only; rw [Real.rpow_two])
        exact hZsq_Lp.condExp (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q / 2))
    have h1 := (integrable_norm_rpow_iff hS1_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < q / 2)) ENNReal.ofReal_ne_top).mpr hS1_Lp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)] at h1
    exact h1.congr (hS1_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω])
  have hS2_int : Integrable (fun ω ↦ S₂ ω ^ (q / 2)) μ := by
    have hS2_Lp : MemLp S₂ (ENNReal.ofReal (q / 2)) μ :=
      memLp_finsetSum (Finset.range N) fun k hk ↦ by
        have hZsq_Lp : MemLp (fun ω ↦ ‖Z k ω‖ ^ 2) (ENNReal.ofReal (q / 2)) μ := by
          have hpow := (hZ_Lq k (Finset.mem_range.mp hk)).norm_rpow_div (q := ENNReal.ofReal 2)
            (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hq0)) ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal zero_le_two, ← ENNReal.ofReal_div_of_pos two_pos] at hpow
          exact hpow.ae_eq (.of_forall fun ω ↦ by
            dsimp only; rw [Real.rpow_two])
        exact hZsq_Lp.condExp (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q / 2))
    have h1 := (integrable_norm_rpow_iff hS2_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < q / 2)) ENNReal.ofReal_ne_top).mpr hS2_Lp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)] at h1
    exact h1.congr (hS2_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_of_nonneg hω])
  have hqvN_ae : quadraticVariation Nmg N ≤ᵐ[μ] fun ω ↦ 2 * S₁ ω + 2 * S₂ ω := by
    have hstep : ∀ k ∈ Finset.range N, (fun ω ↦ ‖D k ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
        2 * μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ (k + 1)] ω +
          2 * μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ k] ω := fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      filter_upwards [norm_sq_le_condExp_norm_sq (ℱ.le (k + 1)) (hZ_L2 k hkN),
        norm_sq_le_condExp_norm_sq (ℱ.le k) (hZ_L2 k hkN)] with ω h1 h2
      have hD_pt : D k ω = μ[Z k | ℱ (k + 1)] ω - μ[Z k | ℱ k] ω := by simp [D, hkN]
      have htri : ‖D k ω‖ ≤ ‖μ[Z k | ℱ (k + 1)] ω‖ + ‖μ[Z k | ℱ k] ω‖ := by
        rw [hD_pt]; exact norm_sub_le _ _
      have hsq : ‖D k ω‖ ^ 2 ≤
          2 * ‖μ[Z k | ℱ (k + 1)] ω‖ ^ 2 + 2 * ‖μ[Z k | ℱ k] ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖μ[Z k | ℱ (k + 1)] ω‖ - ‖μ[Z k | ℱ k] ω‖),
          norm_nonneg (D k ω)]
      linarith
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hstep] with ω hω
    rw [quadraticVariation_def]
    calc ∑ k ∈ Finset.range N, ‖Nmg (k + 1) ω - Nmg k ω‖ ^ 2
        = ∑ k ∈ Finset.range N, ‖D k ω‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [show Nmg (k + 1) ω - Nmg k ω = D k ω from congrFun (hN_inc k) ω]
      _ ≤ ∑ k ∈ Finset.range N, (2 * μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ (k + 1)] ω +
            2 * μ[fun ω' ↦ ‖Z k ω'‖ ^ 2 | ℱ k] ω) := Finset.sum_le_sum hω
      _ = 2 * S₁ ω + 2 * S₂ ω := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₁, S₂]
  have hqv_pt_bd : ∀ ω, quadraticVariation Nmg N ω ≤ 2 * S₁ ω + 2 * S₂ ω →
      0 ≤ S₁ ω → 0 ≤ S₂ ω →
      quadraticVariation Nmg N ω ^ (q / 2) ≤
        (2 : ℝ) ^ (q - 1) * (S₁ ω ^ (q / 2) + S₂ ω ^ (q / 2)) :=
    fun ω hle h1 h2 ↦ by
      have hpow := (Real.rpow_le_rpow (quadraticVariation_nonneg Nmg N ω) hle
        (by linarith : 0 ≤ q / 2)).trans
        (add_rpow_le_two_rpow_mul (by linarith : 1 ≤ q / 2)
          (mul_nonneg zero_le_two h1) (mul_nonneg zero_le_two h2))
      have h2S1 : (2 * S₁ ω) ^ (q / 2) = 2 ^ (q / 2) * S₁ ω ^ (q / 2) :=
        Real.mul_rpow zero_le_two h1
      have h2S2 : (2 * S₂ ω) ^ (q / 2) = 2 ^ (q / 2) * S₂ ω ^ (q / 2) :=
        Real.mul_rpow zero_le_two h2
      have h2q : (2 : ℝ) ^ (q / 2 - 1) * (2 : ℝ) ^ (q / 2) = (2 : ℝ) ^ (q - 1) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [h2S1, h2S2, ← mul_add, ← mul_assoc, h2q] at hpow
      exact hpow
  have hqvN_int : Integrable (fun ω ↦ quadraticVariation Nmg N ω ^ (q / 2)) μ := by
    have hqvN_sm : StronglyMeasurable (quadraticVariation Nmg N) :=
      (hN_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)
    refine ((hS1_int.add hS2_int).const_mul ((2 : ℝ) ^ (q - 1))).mono'
      (hqvN_sm.measurable.pow_const (q / 2)).aestronglyMeasurable ?_
    filter_upwards [hqvN_ae, hS1_nn, hS2_nn] with ω hle h1 h2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg Nmg N ω) _)]
    exact hqv_pt_bd ω hle h1 h2
  have hqvN_bd : ∫ ω, quadraticVariation Nmg N ω ^ (q / 2) ∂μ ≤
      (2 * q) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ := by
    have hmono := integral_mono_ae hqvN_int ((hS1_int.add hS2_int).const_mul ((2 : ℝ) ^ (q - 1)))
      (by filter_upwards [hqvN_ae, hS1_nn, hS2_nn] with ω hle h1 h2; exact hqv_pt_bd ω hle h1 h2)
    rw [integral_const_mul] at hmono
    have hadd_eq : ∫ ω, ((fun ω ↦ S₁ ω ^ (q / 2)) + fun ω ↦ S₂ ω ^ (q / 2)) ω ∂μ =
        ∫ ω, S₁ ω ^ (q / 2) ∂μ + ∫ ω, S₂ ω ^ (q / 2) ∂μ :=
      integral_add hS1_int hS2_int
    rw [hadd_eq] at hmono
    have h2mul : (2 : ℝ) ^ (q - 1) * (2 * (q / 2) ^ (q / 2)) = (2 * q) ^ (q / 2) := by
      have h2pow : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
        conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h2split : (2 : ℝ) ^ q = 4 ^ (q / 2) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          show (2 : ℝ) * (q / 2) = q by ring]
      rw [← mul_assoc, h2pow, h2split, ← Real.mul_rpow (by norm_num) (by linarith)]
      congr 1; ring
    calc ∫ ω, quadraticVariation Nmg N ω ^ (q / 2) ∂μ
        ≤ (2 : ℝ) ^ (q - 1) * (∫ ω, S₁ ω ^ (q / 2) ∂μ + ∫ ω, S₂ ω ^ (q / 2) ∂μ) := hmono
      _ ≤ (2 : ℝ) ^ (q - 1) *
            ((q / 2) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ + (q / 2) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ) := by
          gcongr
      _ = (2 : ℝ) ^ (q - 1) * (2 * (q / 2) ^ (q / 2)) * ∫ ω, V ω ^ p ∂μ := by ring
      _ = (2 * q) ^ (q / 2) * ∫ ω, V ω ^ p ∂μ := by rw [h2mul]
  have hNmg_bd := (hN_mg.integral_norm_rpow_le_quadraticVariation (.of_forall hN0)
    (by linarith : 1 ≤ q) N hqvN_int).trans
    (mul_le_mul_of_nonneg_left hqvN_bd (discreteBdgConst_pos q).le)
  rw [← mul_assoc] at hNmg_bd
  set IV : ℝ := ∫ ω, V ω ^ p ∂μ
  set IM : ℝ := ∫ ω, ‖M N ω‖ ^ p ∂μ
  set Kq : ℝ := discreteBdgConst q * (2 * q) ^ (q / 2)
  have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p
  have hIM_nn : 0 ≤ IM := integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hKq_pos : 0 < Kq := mul_pos (discreteBdgConst_pos q) (Real.rpow_pos_of_pos (by linarith) _)
  have hconst_eq : Kq ^ (p - 1) = discreteBdgLowerMomentConst p := by
    rw [discreteBdgLowerMomentConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hp2 h]
  rw [show ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ = IV from
      integral_congr_ae (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm),
    ← hconst_eq]
  rcases eq_or_lt_of_le hIV_nn with hIV0 | hIV_pos
  · rw [← hIV0]; exact mul_nonneg (Real.rpow_nonneg hKq_pos.le _) hIM_nn
  have hNmg_rpow : (∫ ω, ‖Nmg N ω‖ ^ q ∂μ) ^ (1 / q) ≤ Kq ^ (1 / q) * IV ^ (1 / q) := by
    calc (∫ ω, ‖Nmg N ω‖ ^ q ∂μ) ^ (1 / q)
        ≤ (Kq * IV) ^ (1 / q) := Real.rpow_le_rpow
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hNmg_bd (by positivity)
      _ = Kq ^ (1 / q) * IV ^ (1 / q) := Real.mul_rpow hKq_pos.le hIV_nn
  have hcomb : IV ≤ IM ^ (1 / p) * (Kq ^ (1 / q) * IV ^ (1 / q)) :=
    hholder.trans (mul_le_mul_of_nonneg_left hNmg_rpow (Real.rpow_nonneg hIM_nn _))
  have hsplit : IV = IV ^ (1 / p) * IV ^ (1 / q) := by
    rw [← Real.rpow_add hIV_pos]; simp only [one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hIV_1p : IV ^ (1 / p) ≤ IM ^ (1 / p) * Kq ^ (1 / q) := by
    have hV_1q : 0 < IV ^ (1 / q) := Real.rpow_pos_of_pos hIV_pos _
    nlinarith [hsplit]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hIV_nn _) hIV_1p hp0.le
  rw [← Real.rpow_mul hIV_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hIM_nn _) (Real.rpow_nonneg hKq_pos.le _),
    ← Real.rpow_mul hIM_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hKq_pos.le,
    show (1 / q) * p = p - 1 by dsimp only [q]; field_simp [hp0.ne'], mul_comm] at hrpow
  exact hrpow

end HilbertLowerCaseLtTwo

end MeasureTheory
