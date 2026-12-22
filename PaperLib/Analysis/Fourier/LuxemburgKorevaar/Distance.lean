/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.InghamProduct
import PaperLib.Analysis.Fourier.LuxemburgKorevaar.ZeroProduct
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Luxemburg--Korevaar Distance Lower Bound for Exponential Systems

This module establishes the Luxemburg--Korevaar (1971) quantitative distance lower bound
for real-exponent systems $\{e^{\Lambda_n t}\}_{n \in \mathbb{N}}$ in
$L^2((a, b), \mathbb{C})$ under uniform separation and reciprocal summability:
1. **Luxemburg--Korevaar exponent condition and $L^2(a, b)$ spans**
   (`MeasureTheory.IsMuntzExpCondition`, `MeasureTheory.expIntervalFun`,
   `MeasureTheory.expIntervalLp`, `MeasureTheory.expIntervalSubSpanClosure`,
   `MeasureTheory.expIntervalSpanClosure`): basic properties (strict monotonicity, divergence to
   $+\infty$, exponential-decay summability) and $L^2(a, b)$ norm bounds
   $\|e_\lambda\|_{L^2(a, b)} \le \sqrt{b - a}\,e^{\lambda b}$ and
   $\|e_\lambda\|_{L^2(a, b)} < e^{\lambda b}$ for $\lambda \ge 1 / 2$.
2. **Luxemburg--Korevaar distance lower bound** (`MeasureTheory.luxemburgKorevaar_dist_sub_ge`,
   `MeasureTheory.luxemburgKorevaar_dist_ge`): combining the zero product
   `Complex.muntzZeroProduct`, the dyadic sinc multiplier `Complex.dyadicSincMultiplier`,
   Ingham's sinc product `Complex.inghamSincProduct`, and two-sided rapid Paley--Wiener
   inversion gives for every $\varepsilon > 0$ a constant $m_\varepsilon > 0$ independent of
   $n$ and $S \subseteq \mathbb{N}$ ($n \notin S$) such that
   $m_\varepsilon e^{(b - \varepsilon)\Lambda_n} \le \|e_{\Lambda_n} - g\|_{L^2(a, b)}$
   for all $g \in \overline{\mathrm{span}}\{e_{\Lambda_k} : k \in S\}$.
3. **Witnesses**: explicit quadratic-exponent witness (`luxemburgKorevaar_dist_sq_witness`) and
   failure when separation is dropped (`not_luxemburgKorevaar_dist_repeated_mode`).

## Main declarations

* `MeasureTheory.IsMuntzExpCondition`, `MeasureTheory.isMuntzExpCondition_def`,
  `MeasureTheory.isMuntzExpCondition_iff`, `MeasureTheory.IsMuntzExpCondition.pos`,
  `MeasureTheory.IsMuntzExpCondition.exists_sep`,
  `MeasureTheory.IsMuntzExpCondition.summable_inv`,
  `MeasureTheory.IsMuntzExpCondition.strictMono`,
  `MeasureTheory.IsMuntzExpCondition.tendsto_atTop`,
  `MeasureTheory.IsMuntzExpCondition.summable_exp_neg_mul`
* `MeasureTheory.expIntervalFun`, `MeasureTheory.expIntervalFun_def`,
  `MeasureTheory.expIntervalFun_apply`, `MeasureTheory.expIntervalFun_eq_cexp`,
  `MeasureTheory.memLp_expIntervalFun`, `MeasureTheory.expIntervalLp`,
  `MeasureTheory.expIntervalLp_def`, `MeasureTheory.coeFn_expIntervalLp_ae`,
  `MeasureTheory.norm_expIntervalLp_sq_eq`, `MeasureTheory.norm_expIntervalLp_le`,
  `MeasureTheory.norm_expIntervalLp_lt_exp_of_half_le`
* `MeasureTheory.expIntervalSubSpanClosure`, `MeasureTheory.expIntervalSubSpanClosure_def`,
  `MeasureTheory.expIntervalSpanClosure`, `MeasureTheory.expIntervalSpanClosure_def`,
  `MeasureTheory.expIntervalSubSpanClosure_univ`, `MeasureTheory.expIntervalSubSpanClosure_mono`,
  `MeasureTheory.expIntervalLp_mem_expIntervalSubSpanClosure`,
  `MeasureTheory.expIntervalLp_mem_expIntervalSpanClosure`
* `MeasureTheory.luxemburgKorevaar_dist_sub_ge`, `MeasureTheory.luxemburgKorevaar_dist_ge`,
  `MeasureTheory.luxemburgKorevaar_dist_sq_witness`,
  `MeasureTheory.not_luxemburgKorevaar_dist_repeated_mode`

## References

* Elias Zikkos, Gajath Gunatillake, *Hereditary completeness of Exponential systems
  $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
  Synthesis*, arXiv:2401.01132 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace FourierTransform SchwartzMap

namespace MeasureTheory

/-! ### 1. Luxemburg--Korevaar Exponent Condition and $L^2(a, b)$ Exponentials -/

section ExponentConditionAndExponentials

/-- The Luxemburg--Korevaar / Müntz exponent condition on `Λ : ℕ → ℝ`: positivity `0 < Λ k`,
uniform separation `c ≤ Λ (k + 1) - Λ k` for some `c > 0`, and reciprocal summability
`∑' k, (Λ k)⁻¹ < ∞`. -/
def IsMuntzExpCondition (Λ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < Λ k) ∧ (∃ c > 0, ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k) ∧
    Summable (fun k : ℕ ↦ (Λ k)⁻¹)

/-- Definitional unfolding of `MeasureTheory.IsMuntzExpCondition`. -/
theorem isMuntzExpCondition_def (Λ : ℕ → ℝ) :
    IsMuntzExpCondition Λ =
      ((∀ k : ℕ, 0 < Λ k) ∧ (∃ c > 0, ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k) ∧
        Summable (fun k : ℕ ↦ (Λ k)⁻¹)) := rfl

/-- Characterization of `MeasureTheory.IsMuntzExpCondition`. -/
@[simp, grind =]
theorem isMuntzExpCondition_iff (Λ : ℕ → ℝ) :
    IsMuntzExpCondition Λ ↔
      (∀ k : ℕ, 0 < Λ k) ∧ (∃ c > 0, ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k) ∧
        Summable (fun k : ℕ ↦ (Λ k)⁻¹) := Iff.rfl

/-- Positivity projection from `MeasureTheory.IsMuntzExpCondition`. -/
theorem IsMuntzExpCondition.pos {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) (k : ℕ) :
    0 < Λ k := hΛ.1 k

/-- Uniform separation projection from `MeasureTheory.IsMuntzExpCondition`. -/
theorem IsMuntzExpCondition.exists_sep {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) :
    ∃ c > 0, ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k := hΛ.2.1

/-- Reciprocal summability projection from `MeasureTheory.IsMuntzExpCondition`. -/
theorem IsMuntzExpCondition.summable_inv {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) :
    Summable (fun k : ℕ ↦ (Λ k)⁻¹) := hΛ.2.2

/-- Any sequence satisfying `MeasureTheory.IsMuntzExpCondition` is strictly increasing. -/
theorem IsMuntzExpCondition.strictMono {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) :
    StrictMono Λ := by
  obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  linarith [hsep k]

private lemma sep_linear_lower_bound {Λ : ℕ → ℝ} {c : ℝ}
    (hsep : ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k) (k : ℕ) :
    Λ 0 + (k : ℝ) * c ≤ Λ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hsep k]

/-- Any sequence satisfying `MeasureTheory.IsMuntzExpCondition` diverges to `+∞`. -/
theorem IsMuntzExpCondition.tendsto_atTop {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) :
    Tendsto Λ atTop atTop := by
  obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
  exact tendsto_atTop_mono (sep_linear_lower_bound hsep)
    (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc))

/-- For any `δ > 0` and any sequence satisfying `MeasureTheory.IsMuntzExpCondition`, the
exponential series `∑' k, Real.exp (-δ * Λ k)` converges. -/
theorem IsMuntzExpCondition.summable_exp_neg_mul {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ Real.exp (-δ * Λ k)) := by
  obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
  have hr0 : 0 ≤ Real.exp (-δ * c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-δ * Λ 0))
  refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  have hlow := sep_linear_lower_bound hsep k
  calc Real.exp (-δ * Λ k)
      ≤ Real.exp (-δ * (Λ 0 + (k : ℝ) * c)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (-δ * Λ 0 + (k : ℝ) * (-δ * c)) := by congr 1; ring
    _ = Real.exp (-δ * Λ 0) * Real.exp ((k : ℝ) * (-δ * c)) := Real.exp_add _ _
    _ = Real.exp (-δ * Λ 0) * (Real.exp (-δ * c)) ^ k := by
        rw [← Real.exp_natCast_mul]

/-- The real-exponent exponential function `t ↦ (Real.exp (lam * t) : ℂ)`. -/
def expIntervalFun (lam t : ℝ) : ℂ := ((Real.exp (lam * t) : ℝ) : ℂ)

/-- Definitional unfolding of `MeasureTheory.expIntervalFun`. -/
theorem expIntervalFun_def (lam t : ℝ) :
    expIntervalFun lam t = ((Real.exp (lam * t) : ℝ) : ℂ) := rfl

/-- Evaluation lemma for `MeasureTheory.expIntervalFun`. -/
@[simp, grind =]
theorem expIntervalFun_apply (lam t : ℝ) :
    expIntervalFun lam t = ((Real.exp (lam * t) : ℝ) : ℂ) := rfl

/-- Complex exponential form of `MeasureTheory.expIntervalFun`. -/
theorem expIntervalFun_eq_cexp (lam t : ℝ) :
    expIntervalFun lam t = Complex.exp ((lam : ℂ) * (t : ℂ)) := by
  rw [expIntervalFun_def, ← Complex.ofReal_mul, Complex.ofReal_exp]

/-- Every `expIntervalFun lam` belongs to `L²((a, b), ℂ)`. -/
theorem memLp_expIntervalFun (a b lam : ℝ) :
    MemLp (expIntervalFun lam) 2 (volume.restrict (Set.Ioo a b)) := by
  have hcont : Continuous (expIntervalFun lam) := by
    rw [show expIntervalFun lam = fun t : ℝ ↦ ((Real.exp (lam * t) : ℝ) : ℂ) from rfl]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hcont_sq : Continuous (fun t : ℝ ↦ ‖expIntervalFun lam t‖ ^ 2) := by fun_prop
  exact (hcont_sq.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- The exponential vector `e_lam(t) = e^{lam * t}` viewed in `L²((a, b), ℂ)`. -/
def expIntervalLp (a b lam : ℝ) : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  (memLp_expIntervalFun a b lam).toLp (expIntervalFun lam)

/-- Definitional unfolding of `MeasureTheory.expIntervalLp`. -/
theorem expIntervalLp_def (a b lam : ℝ) :
    expIntervalLp a b lam = (memLp_expIntervalFun a b lam).toLp (expIntervalFun lam) := rfl

/-- Almost-everywhere evaluation of `MeasureTheory.expIntervalLp a b lam` on `(a, b)`. -/
theorem coeFn_expIntervalLp_ae (a b lam : ℝ) :
    (expIntervalLp a b lam : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] expIntervalFun lam :=
  MemLp.coeFn_toLp (memLp_expIntervalFun a b lam)

/-- Exact squared $L^2(a, b)$ norm of `MeasureTheory.expIntervalLp a b lam`. -/
theorem norm_expIntervalLp_sq_eq (a b lam : ℝ) :
    ‖expIntervalLp a b lam‖ ^ 2 = ∫ t : ℝ in Set.Ioo a b, Real.exp (2 * lam * t) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪expIntervalLp a b lam t, expIntervalLp a b lam t⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ ((Real.exp (2 * lam * t) : ℝ) : ℂ) := by
    filter_upwards [coeFn_expIntervalLp_ae a b lam] with t ht
    rw [ht, expIntervalFun_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
    ring
  rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]

/-- For `a ≤ b` and `0 ≤ lam`, `‖expIntervalLp a b lam‖ ≤ √(b - a) * exp (lam * b)`. -/
theorem norm_expIntervalLp_le {a b : ℝ} (hab : a ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖expIntervalLp a b lam‖ ≤ Real.sqrt (b - a) * Real.exp (lam * b) := by
  have hsq_le : ‖expIntervalLp a b lam‖ ^ 2 ≤ (Real.sqrt (b - a) * Real.exp (lam * b)) ^ 2 := by
    rw [norm_expIntervalLp_sq_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab]
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (2 * lam * t)) := by fun_prop
    have hle : ∫ t in a..b, Real.exp (2 * lam * t) ≤
        ∫ _t in a..b, Real.exp (2 * lam * b) := by
      refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
        intervalIntegrable_const fun t ht ↦ Real.exp_le_exp.mpr ?_
      have htb : t ≤ b := ht.2
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ t in a..b, Real.exp (2 * lam * t)
        ≤ (b - a) * Real.exp (2 * lam * b) := hle
      _ = (Real.sqrt (b - a)) ^ 2 * (Real.exp (lam * b)) ^ 2 := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hab), ← Real.exp_natCast_mul]
          congr 2; ring
      _ = (Real.sqrt (b - a) * Real.exp (lam * b)) ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  exact Real.sqrt_le_sqrt hsq_le

/-- For `a < b` and `1 / 2 ≤ lam`, `‖expIntervalLp a b lam‖ < Real.exp (lam * b)`. -/
theorem norm_expIntervalLp_lt_exp_of_half_le {a b : ℝ} (hab : a < b) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) :
    ‖expIntervalLp a b lam‖ < Real.exp (lam * b) := by
  have h2lam : 1 ≤ 2 * lam := by linarith
  have h2lam_pos : 0 < 2 * lam := by linarith
  have hsq_lt : ‖expIntervalLp a b lam‖ ^ 2 < (Real.exp (lam * b)) ^ 2 := by
    rw [norm_expIntervalLp_sq_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (2 * lam * t)) := by fun_prop
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.exp (2 * lam * x) / (2 * lam))
          (Real.exp (2 * lam * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * lam * x) (2 * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * lam)
      have h2 := (Real.hasDerivAt_exp (2 * lam * t)).comp t h1
      exact (h2.div_const (2 * lam)).congr_deriv (by field_simp [h2lam_pos.ne'])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable a b)
    rw [hint]
    have hnum_lt : Real.exp (2 * lam * b) - Real.exp (2 * lam * a) < Real.exp (2 * lam * b) := by
      linarith [Real.exp_pos (2 * lam * a)]
    have hdiv_le : Real.exp (2 * lam * b) / (2 * lam) ≤ Real.exp (2 * lam * b) :=
      div_le_self (Real.exp_pos _).le h2lam
    calc Real.exp (2 * lam * b) / (2 * lam) - Real.exp (2 * lam * a) / (2 * lam)
        = (Real.exp (2 * lam * b) - Real.exp (2 * lam * a)) / (2 * lam) := by ring
      _ < Real.exp (2 * lam * b) / (2 * lam) :=
          div_lt_div_of_pos_right hnum_lt h2lam_pos
      _ ≤ Real.exp (2 * lam * b) := hdiv_le
      _ = (Real.exp (lam * b)) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (Real.exp_pos _).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Closed complex linear span in `L²((a, b), ℂ)` of `{e_{Λ n} : n ∈ S}`. -/
def expIntervalSubSpanClosure (a b : ℝ) (Λ : ℕ → ℝ) (S : Set ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  (Submodule.span ℂ ((fun n : ℕ ↦ expIntervalLp a b (Λ n)) '' S)).topologicalClosure

/-- Definitional unfolding of `MeasureTheory.expIntervalSubSpanClosure`. -/
theorem expIntervalSubSpanClosure_def (a b : ℝ) (Λ : ℕ → ℝ) (S : Set ℕ) :
    expIntervalSubSpanClosure a b Λ S =
      (Submodule.span ℂ ((fun n : ℕ ↦ expIntervalLp a b (Λ n)) '' S)).topologicalClosure := rfl

/-- Closed complex linear span `H_Λ(a, b)` in `L²((a, b), ℂ)` of `{e_{Λ n} : n ∈ ℕ}`. -/
def expIntervalSpanClosure (a b : ℝ) (Λ : ℕ → ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIntervalLp a b (Λ n))).topologicalClosure

/-- Definitional unfolding of `MeasureTheory.expIntervalSpanClosure`. -/
theorem expIntervalSpanClosure_def (a b : ℝ) (Λ : ℕ → ℝ) :
    expIntervalSpanClosure a b Λ =
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ expIntervalLp a b (Λ n))).topologicalClosure :=
  rfl

/-- `expIntervalSubSpanClosure a b Λ Set.univ = expIntervalSpanClosure a b Λ`. -/
@[simp]
theorem expIntervalSubSpanClosure_univ (a b : ℝ) (Λ : ℕ → ℝ) :
    expIntervalSubSpanClosure a b Λ Set.univ = expIntervalSpanClosure a b Λ := by
  simp only [expIntervalSubSpanClosure_def, expIntervalSpanClosure_def, Set.image_univ]

/-- Subset monotonicity of `MeasureTheory.expIntervalSubSpanClosure`. -/
theorem expIntervalSubSpanClosure_mono {a b : ℝ} {Λ : ℕ → ℝ} {S T : Set ℕ} (hST : S ⊆ T) :
    expIntervalSubSpanClosure a b Λ S ≤ expIntervalSubSpanClosure a b Λ T :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono hST))

/-- Membership of `expIntervalLp a b (Λ n)` in `expIntervalSubSpanClosure a b Λ S` for `n ∈ S`. -/
theorem expIntervalLp_mem_expIntervalSubSpanClosure (a b : ℝ) (Λ : ℕ → ℝ) {S : Set ℕ} {n : ℕ}
    (hn : n ∈ S) :
    expIntervalLp a b (Λ n) ∈ expIntervalSubSpanClosure a b Λ S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, hn, rfl⟩)

/-- Membership of `expIntervalLp a b (Λ n)` in `expIntervalSpanClosure a b Λ`. -/
theorem expIntervalLp_mem_expIntervalSpanClosure (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expIntervalLp a b (Λ n) ∈ expIntervalSpanClosure a b Λ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

end ExponentConditionAndExponentials

/-! ### 2. The Luxemburg--Korevaar Distance Estimate -/

section LuxemburgKorevaarDistance

private lemma one_le_inghamSincProduct_I_mul_ofReal {B q : ℝ} (hB : 0 < B) (hq0 : 0 < q)
    (hq1 : q < 1) (y : ℝ) :
    (Complex.inghamSincProduct B q (Complex.I * (y : ℂ))).im = 0 ∧
      1 ≤ (Complex.inghamSincProduct B q (Complex.I * (y : ℂ))).re := by
  let r : ℕ → ℝ := fun m ↦ (Complex.inghamNode B q m)⁻¹
  have hr0 : ∀ m : ℕ, 0 ≤ r m := fun m ↦
    inv_nonneg.mpr (Complex.inghamNode_pos hB hq0 hq1 m).le
  have hsum_inv : Summable r := (Complex.hasSum_inv_inghamNode B hq0 hq1).summable
  have hsum : Summable (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * r m) := by
    simpa using hsum_inv
  have heq : Complex.inghamSincProduct B q (Complex.I * (y : ℂ)) =
      Complex.sincPowerProduct r (fun _ ↦ 1) (y : ℂ) := by
    rw [Complex.inghamSincProduct_def, Complex.sincPowerProduct_def]
    refine tprod_congr fun m ↦ ?_
    rw [pow_one]
    congr 1
    dsimp only [r]
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [heq]
  exact Complex.one_le_sincPowerProduct_ofReal hr0 hsum y

private lemma one_le_norm_of_one_le_re {z : ℂ} (hre : 1 ≤ z.re) :
    1 ≤ ‖z‖ :=
  hre.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))

private lemma abs_pow_le_factorial_div_mul_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (k : ℕ) :
    x ^ k ≤ (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * x) := by
  have h0 : 0 ≤ c * x := mul_nonneg hc.le hx
  have hexp := Real.pow_div_factorial_le_exp (c * x) h0 k
  rw [mul_pow] at hexp
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hck : 0 < c ^ k := pow_pos hc k
  calc x ^ k = (Nat.factorial k : ℝ) / c ^ k * (c ^ k * x ^ k / (Nat.factorial k : ℝ)) := by
        field_simp [hfac.ne', hck.ne']
    _ ≤ (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * x) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma norm_pow_mul_exp_sub_rpow_half_le {R c' : ℝ} (hR : 0 < R) (hc' : 0 < c')
    (k : ℕ) :
    ∃ D ≥ 0, ∀ ζ : ℂ,
      ‖ζ‖ ^ k * Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c' * |ζ.re| ^ ((1 : ℝ) / 2)) ≤
        D * Real.exp (2 * Real.pi * R * |ζ.im|) := by
  let a : ℝ := 2 * Real.pi * (R / 4)
  have ha : 0 < a := by positivity
  let b : ℝ := c'
  have hb : 0 < b := hc'
  let D : ℝ :=
    (2 : ℝ) ^ k * ((Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) + (Nat.factorial k : ℝ) / a ^ k)
  refine ⟨D, by positivity, fun ζ ↦ ?_⟩
  have htri : ‖ζ‖ ≤ |ζ.re| + |ζ.im| := by
    calc ‖ζ‖ = ‖(ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(ζ.re : ℂ)‖ + ‖(ζ.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |ζ.re| + |ζ.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hmax : (|ζ.re| + |ζ.im|) ^ k ≤ (2 : ℝ) ^ k * (|ζ.re| ^ k + |ζ.im| ^ k) := by
    have hsum_le : |ζ.re| + |ζ.im| ≤ 2 * max |ζ.re| |ζ.im| := by
      linarith [le_max_left |ζ.re| |ζ.im|, le_max_right |ζ.re| |ζ.im|]
    calc (|ζ.re| + |ζ.im|) ^ k
        ≤ (2 * max |ζ.re| |ζ.im|) ^ k := pow_le_pow_left₀ (by positivity) hsum_le k
      _ = (2 : ℝ) ^ k * (max |ζ.re| |ζ.im|) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (|ζ.re| ^ k + |ζ.im| ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases |ζ.re| |ζ.im| with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) k)
          · rw [hm]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) k)
  have hpow_z : ‖ζ‖ ^ k ≤ (2 : ℝ) ^ k * (|ζ.re| ^ k + |ζ.im| ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _) htri k).trans hmax
  let u : ℝ := |ζ.re| ^ ((1 : ℝ) / 2)
  have hu : 0 ≤ u := Real.rpow_nonneg (abs_nonneg _) _
  have hu2 : u ^ 2 = |ζ.re| := by
    dsimp only [u]
    rw [← Real.rpow_natCast (|ζ.re| ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hre_pow : |ζ.re| ^ k ≤ (Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) * Real.exp (b * u) := by
    have heq : |ζ.re| ^ k = u ^ (2 * k) := by
      rw [← hu2, pow_mul]
    rw [heq]
    exact abs_pow_le_factorial_div_mul_exp hu hb (2 * k)
  have him_pow : |ζ.im| ^ k ≤ (Nat.factorial k : ℝ) / a ^ k * Real.exp (a * |ζ.im|) :=
    abs_pow_le_factorial_div_mul_exp (abs_nonneg _) ha k
  have him_one : (1 : ℝ) ≤ Real.exp (a * |ζ.im|) :=
    Real.one_le_exp (mul_nonneg ha.le (abs_nonneg _))
  have hre_one : (1 : ℝ) ≤ Real.exp (b * u) :=
    Real.one_le_exp (mul_nonneg hb.le hu)
  have hsum_pow : |ζ.re| ^ k + |ζ.im| ^ k ≤
      ((Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) + (Nat.factorial k : ℝ) / a ^ k) *
        Real.exp (b * u) * Real.exp (a * |ζ.im|) := by
    have h1 : |ζ.re| ^ k ≤
        ((Nat.factorial (2 * k) : ℝ) / b ^ (2 * k)) * Real.exp (b * u) * Real.exp (a * |ζ.im|) := by
      calc |ζ.re| ^ k ≤ (Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) * Real.exp (b * u) := hre_pow
        _ ≤ ((Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) * Real.exp (b * u)) *
              Real.exp (a * |ζ.im|) := le_mul_of_one_le_right (by positivity) him_one
    have h2 : |ζ.im| ^ k ≤
        ((Nat.factorial k : ℝ) / a ^ k) * Real.exp (b * u) * Real.exp (a * |ζ.im|) := by
      calc |ζ.im| ^ k ≤ (Nat.factorial k : ℝ) / a ^ k * Real.exp (a * |ζ.im|) := him_pow
        _ ≤ Real.exp (b * u) * ((Nat.factorial k : ℝ) / a ^ k * Real.exp (a * |ζ.im|)) :=
            le_mul_of_one_le_left (by positivity) hre_one
        _ = ((Nat.factorial k : ℝ) / a ^ k) * Real.exp (b * u) * Real.exp (a * |ζ.im|) := by ring
    linarith
  calc ‖ζ‖ ^ k * Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c' * u)
      ≤ ((2 : ℝ) ^ k *
          (((Nat.factorial (2 * k) : ℝ) / b ^ (2 * k) + (Nat.factorial k : ℝ) / a ^ k) *
            Real.exp (b * u) * Real.exp (a * |ζ.im|))) *
          Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c' * u) := by
        exact mul_le_mul_of_nonneg_right (hpow_z.trans (mul_le_mul_of_nonneg_left hsum_pow
          (by positivity))) (Real.exp_pos _).le
    _ = D * (Real.exp (b * u) * Real.exp (a * |ζ.im|) *
          Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c' * u)) := by
        dsimp only [D]; ring
    _ = D * Real.exp (2 * Real.pi * R * |ζ.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        dsimp only [a, b]
        ring

private lemma integrable_exp_neg_mul_abs_sqrt {c' : ℝ} (hc' : 0 < c') :
    Integrable (fun x : ℝ ↦ Real.exp (-c' * |x| ^ ((1 : ℝ) / 2))) volume := by
  have hint_pos :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-c' * x ^ ((1 : ℝ) / 2))) (Set.Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 / 2 : ℝ)) (s := (0 : ℝ))
      (b := c') (by norm_num) (by norm_num) hc'
    simpa only [Real.rpow_zero, one_mul, neg_mul] using h
  have hint_Ioi :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-c' * |x| ^ ((1 : ℝ) / 2))) (Set.Ioi 0) volume :=
    hint_pos.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hint_Iic :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-c' * |x| ^ ((1 : ℝ) / 2))) (Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr hint_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_Iic.union hint_Ioi

/-- **Luxemburg--Korevaar distance lower bound on index subsets**: if `a < b` and `Λ` satisfies
`IsMuntzExpCondition Λ`, then for every `ε > 0`, there exists `m > 0` (independent of `n` and
`S ⊆ ℕ` with `n ∉ S`) such that `m * exp ((b - ε) * Λ n) ≤ ‖expIntervalLp a b (Λ n) - g‖` for
all `g ∈ expIntervalSubSpanClosure a b Λ S`. -/
theorem luxemburgKorevaar_dist_sub_ge {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ (n : ℕ) (S : Set ℕ), n ∉ S →
      ∀ g ∈ expIntervalSubSpanClosure a b Λ S,
        m * Real.exp ((b - ε) * Λ n) ≤ ‖expIntervalLp a b (Λ n) - g‖ := by
  have hpos : ∀ k : ℕ, 0 < Λ k := hΛ.pos
  obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
  have hsum_inv : Summable (fun k : ℕ ↦ (Λ k)⁻¹) := hΛ.summable_inv
  let R : ℝ := min (ε / 6) ((b - a) / 6)
  have hR : 0 < R := lt_min (by linarith) (by linarith)
  have hR_eps : R ≤ ε / 6 := min_le_left _ _
  have hR_ba : R ≤ (b - a) / 6 := min_le_right _ _
  let c₀ : ℝ := b - 2 * R
  have hc₀_left : a < c₀ - R := by dsimp only [c₀]; linarith
  have hc₀_right : c₀ + R < b := by dsimp only [c₀]; linarith
  let t : ℕ → ℝ := fun k ↦ (Λ k)⁻¹
  have ht0 : ∀ k : ℕ, 0 ≤ t k := fun k ↦ inv_nonneg.mpr (hpos k).le
  have hα₁ : 0 < R / 4 := by linarith
  obtain ⟨C₁, hC₁, hG_bd⟩ := Complex.norm_muntzZeroProduct_le hpos hsum_inv hα₁
  obtain ⟨J₀, hJ₀⟩ := Complex.exists_dyadicSincMultiplier_type_le ht0 hsum_inv hα₁
  let B₀ : ℝ := 2 * Real.pi * (R / 4)
  have hB₀ : 0 < B₀ := by positivity
  let c_ing : ℝ := (Real.exp 1 * (Complex.inghamSeriesSum (1 / 2) / B₀)) ^ (-(1 / 2 : ℝ))
  have hS_ing : 1 ≤ Complex.inghamSeriesSum (1 / 2) :=
    Complex.one_le_inghamSeriesSum (by norm_num) (by norm_num)
  have hc_ing : 0 < c_ing := by dsimp only [c_ing]; positivity
  let C₀ : ℝ := C₁ * Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀) + 1)
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨c_R, hc_R, hG_self⟩ :=
    Complex.norm_muntzZeroProduct_self_ge hpos hc hsep hsum_inv hR
  let P : ℕ → ℂ → ℂ := fun n ζ ↦
    Complex.muntzZeroProduct Λ n (-2 * (Real.pi : ℂ) * Complex.I * ζ) *
      Complex.dyadicSincMultiplier t J₀ (-2 * (Real.pi : ℂ) * Complex.I * ζ) *
      Complex.inghamSincProduct B₀ (1 / 2) ζ
  have hP_diff : ∀ n : ℕ, Differentiable ℂ (P n) := fun n ↦ by
    have hlin : Differentiable ℂ (fun ζ : ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * ζ) := by fun_prop
    exact (((Complex.differentiable_muntzZeroProduct hpos hsum_inv n).comp hlin).mul
      ((Complex.differentiable_dyadicSincMultiplier ht0 hsum_inv J₀).comp hlin)).mul
      (Complex.differentiable_inghamSincProduct hB₀ (by norm_num) (by norm_num))
  have hP_bd : ∀ (n : ℕ) (ζ : ℂ),
      ‖P n ζ‖ ≤ C₀ *
        Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2)) :=
    fun n ζ ↦ by
    let w : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ζ
    have hw_re : |w.re| = 2 * Real.pi * |ζ.im| := by
      have hre : w.re = 2 * Real.pi * ζ.im := by dsimp only [w]; simp
      rw [hre, abs_mul, abs_of_pos Real.two_pi_pos]
    have hw_im : |w.im| = 2 * Real.pi * |ζ.re| := by
      have him : w.im = -2 * Real.pi * ζ.re := by dsimp only [w]; simp
      rw [him, show -2 * Real.pi * ζ.re = -(2 * Real.pi * ζ.re) by ring, abs_neg, abs_mul,
        abs_of_pos Real.two_pi_pos]
    have h1 : ‖Complex.muntzZeroProduct Λ n w‖ ≤
        C₁ * Real.exp
          (2 * Real.pi * (R / 4) * |ζ.im| + Real.logSqEnvelope t (2 * Real.pi * |ζ.re|)) := by
      simpa only [hw_re, hw_im, mul_assoc, mul_left_comm (R / 4)] using hG_bd n w
    have h2 : ‖Complex.dyadicSincMultiplier t J₀ w‖ ≤
        Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
          Real.exp
            (2 * Real.pi * (R / 4) * |ζ.im| - Real.logSqEnvelope t (2 * Real.pi * |ζ.re|)) := by
      have h2' := Complex.norm_dyadicSincMultiplier_le ht0 hsum_inv J₀ w
      have hmul_le :
          (∑' j : ℕ, (Complex.dyadicExp t J₀ j : ℝ) * Complex.dyadicScale J₀ j) * |w.re| ≤
            (R / 4) * (2 * Real.pi * |ζ.im|) := by
        rw [hw_re]
        exact mul_le_mul_of_nonneg_right hJ₀ (by positivity)
      refine h2'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
      rw [hw_im]
      linarith
    have h3 : ‖Complex.inghamSincProduct B₀ (1 / 2) ζ‖ ≤
        Real.exp (2 * Real.pi * (R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2) + 1) := by
      simpa only [B₀, c_ing] using
        Complex.norm_inghamSincProduct_le hB₀ (by norm_num) (by norm_num) ζ
    rw [show P n ζ = Complex.muntzZeroProduct Λ n w * Complex.dyadicSincMultiplier t J₀ w *
        Complex.inghamSincProduct B₀ (1 / 2) ζ from rfl, norm_mul, norm_mul]
    calc ‖Complex.muntzZeroProduct Λ n w‖ * ‖Complex.dyadicSincMultiplier t J₀ w‖ *
          ‖Complex.inghamSincProduct B₀ (1 / 2) ζ‖
        ≤ (C₁ * Real.exp (2 * Real.pi * (R / 4) * |ζ.im| +
              Real.logSqEnvelope t (2 * Real.pi * |ζ.re|))) *
            (Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
              Real.exp (2 * Real.pi * (R / 4) * |ζ.im| -
                Real.logSqEnvelope t (2 * Real.pi * |ζ.re|))) *
            Real.exp (2 * Real.pi * (R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2) + 1) := by
          gcongr
      _ = C₁ *
            (Real.exp (Real.logSqEnvelope t ((2 : ℝ) ^ J₀)) *
              Real.exp (2 * Real.pi * (R / 4) * |ζ.im| +
                Real.logSqEnvelope t (2 * Real.pi * |ζ.re|)) *
              Real.exp (2 * Real.pi * (R / 4) * |ζ.im| -
                Real.logSqEnvelope t (2 * Real.pi * |ζ.re|)) *
              Real.exp
                (2 * Real.pi * (R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2) + 1)) := by
          ring
      _ = C₀ * Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2)) := by
          dsimp only [C₀]
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_assoc C₁, ← Real.exp_add]
          congr 2
          ring
  have hP_rapid : ∀ n : ℕ, PaleyWiener.IsRapidPaleyWiener R (P n) := fun n k ↦ by
    obtain ⟨D, hD, hDk⟩ := norm_pow_mul_exp_sub_rpow_half_le hR hc_ing k
    refine ⟨(differentiable_id.pow k).mul (hP_diff n), C₀ * D, by positivity, fun ζ ↦ ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖ζ‖ ^ k * ‖P n ζ‖
        ≤ ‖ζ‖ ^ k * (C₀ *
            Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hP_bd n ζ) (by positivity)
      _ = C₀ * (‖ζ‖ ^ k *
            Real.exp (2 * Real.pi * (3 * R / 4) * |ζ.im| - c_ing * |ζ.re| ^ ((1 : ℝ) / 2))) := by
          ring
      _ ≤ C₀ * (D * Real.exp (2 * Real.pi * R * |ζ.im|)) :=
          mul_le_mul_of_nonneg_left (hDk ζ) hC₀.le
      _ = C₀ * D * Real.exp (2 * Real.pi * R * |ζ.im|) := by ring
  have hint_env : Integrable (fun ξ : ℝ ↦ Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2))) volume :=
    integrable_exp_neg_mul_abs_sqrt (by linarith)
  let K₀_sq : ℝ :=
    C₀ ^ 2 * (∫ ξ : ℝ, Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2))) + 1
  have hint_env_nn : 0 ≤ ∫ ξ : ℝ, Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2)) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hK₀_sq_pos : 0 < K₀_sq := by dsimp only [K₀_sq]; positivity
  let K₀ : ℝ := Real.sqrt K₀_sq
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr hK₀_sq_pos
  refine ⟨c_R / K₀, div_pos hc_R hK₀_pos, fun n S hnS g hg ↦ ?_⟩
  let ζ_mode : ℕ → ℂ := fun k ↦ Complex.I * ((Λ k / (2 * Real.pi) : ℝ) : ℂ)
  have harg : ∀ k : ℕ, -2 * (Real.pi : ℂ) * Complex.I * ζ_mode k = (Λ k : ℂ) := fun k ↦ by
    dsimp only [ζ_mode]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc -2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((Λ k : ℂ) / (2 * (Real.pi : ℂ))))
        = -(Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * ((Λ k : ℂ) / (2 * (Real.pi : ℂ)))) := by
          ring
      _ = 1 * (Λ k : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, mul_div_cancel₀ _ (by simp [hpi])]
      _ = (Λ k : ℂ) := one_mul _
  have hP_ne : ∀ {k : ℕ}, k ≠ n → P n (ζ_mode k) = 0 := fun {k} hkn ↦ by
    dsimp only [P]
    rw [harg k, Complex.muntzZeroProduct_apply_of_ne hpos hsum_inv hkn, zero_mul, zero_mul]
  have hP_self_low : c_R * Real.exp (-R * Λ n) ≤ ‖P n (ζ_mode n)‖ := by
    have h1 : c_R * Real.exp (-R * Λ n) ≤ ‖Complex.muntzZeroProduct Λ n (Λ n : ℂ)‖ :=
      hG_self n
    have h2' := Complex.one_le_dyadicSincMultiplier_ofReal ht0 hsum_inv J₀ (Λ n)
    have h2 : 1 ≤ ‖Complex.dyadicSincMultiplier t J₀ (Λ n : ℂ)‖ :=
      one_le_norm_of_one_le_re h2'.2
    have h3' := one_le_inghamSincProduct_I_mul_ofReal (q := 1 / 2) hB₀ (by norm_num)
      (by norm_num) (Λ n / (2 * Real.pi))
    have h3 : 1 ≤ ‖Complex.inghamSincProduct B₀ (1 / 2) (ζ_mode n)‖ :=
      one_le_norm_of_one_le_re h3'.2
    dsimp only [P]
    rw [harg n, norm_mul, norm_mul]
    calc c_R * Real.exp (-R * Λ n) = (c_R * Real.exp (-R * Λ n)) * 1 * 1 := by ring
      _ ≤ ‖Complex.muntzZeroProduct Λ n (Λ n : ℂ)‖ *
            ‖Complex.dyadicSincMultiplier t J₀ (Λ n : ℂ)‖ *
            ‖Complex.inghamSincProduct B₀ (1 / 2) (ζ_mode n)‖ := by
          gcongr
  have hP_self_pos : 0 < ‖P n (ζ_mode n)‖ :=
    lt_of_lt_of_le (mul_pos hc_R (Real.exp_pos _)) hP_self_low
  have hP_self_nz : P n (ζ_mode n) ≠ 0 := norm_pos_iff.mp hP_self_pos
  let h_n : 𝓢(ℝ, ℂ) := PaleyWiener.schwartzOfRapidPaleyWiener hR.le (hP_rapid n)
  let φ_n : 𝓢(ℝ, ℂ) := 𝓕⁻ h_n
  have hφ_supp : PaleyWiener.IsSupportedInIcc R (φ_n : ℝ → ℂ) :=
    PaleyWiener.isSupportedInIcc_fourierInv_schwartz hR.le (hP_rapid n)
  have hφ_fl : PaleyWiener.fourierLaplaceInterval R (φ_n : ℝ → ℂ) = P n :=
    PaleyWiener.fourierLaplaceInterval_fourierInv_schwartz hR.le (hP_rapid n)
  let scale : ℂ := ((Real.exp (-(Λ n * c₀)) : ℝ) : ℂ) * (P n (ζ_mode n))⁻¹
  let ψ_n : ℝ → ℂ := fun t ↦ scale * φ_n (t - c₀)
  have hψ_supp : ∀ t : ℝ, t ∉ Set.Ioo a b → ψ_n t = 0 := fun t ht ↦ by
    have hfar : R < |t - c₀| := by
      by_contra hle
      have habs : |t - c₀| ≤ R := not_lt.mp hle
      have hmem : t ∈ Set.Ioo a b := by
        have h' := abs_le.mp habs
        exact ⟨by linarith, by linarith⟩
      exact ht hmem
    simp [ψ_n, hφ_supp (t - c₀) hfar]
  have hψ_mem : MemLp (fun t : ℝ ↦ star (ψ_n t)) 2 (volume.restrict (Set.Ioo a b)) := by
    have hcont : Continuous (fun t : ℝ ↦ star (ψ_n t)) := by
      have hφ_cont : Continuous (fun t : ℝ ↦ (φ_n : ℝ → ℂ) (t - c₀)) :=
        φ_n.continuous.comp (continuous_id.sub continuous_const)
      exact continuous_star.comp (continuous_const.mul hφ_cont)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have hcont_sq : Continuous (fun t : ℝ ↦ ‖star (ψ_n t)‖ ^ 2) := by fun_prop
    exact (hcont_sq.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  let u_n : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := hψ_mem.toLp (fun t ↦ star (ψ_n t))
  have hu_inner : ∀ k : ℕ, ⟪u_n, expIntervalLp a b (Λ k)⟫_ℂ = if k = n then 1 else 0 := by
    intro k
    rw [L2.inner_def]
    have hae : (fun t : ℝ ↦ ⟪u_n t, expIntervalLp a b (Λ k) t⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ ψ_n t * (Real.exp (Λ k * t) : ℂ) := by
      filter_upwards [hψ_mem.coeFn_toLp, coeFn_expIntervalLp_ae a b (Λ k)] with t htu hte
      rw [htu, hte, RCLike.inner_apply, starRingEnd_apply, star_star, expIntervalFun_apply,
        mul_comm]
    rw [integral_congr_ae hae]
    have hfull : (∫ t : ℝ in Set.Ioo a b, ψ_n t * (Real.exp (Λ k * t) : ℂ)) =
        ∫ t : ℝ, ψ_n t * (Real.exp (Λ k * t) : ℂ) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      rw [hψ_supp t ht, zero_mul]
    rw [hfull, ← integral_add_right_eq_self _ c₀]
    have hshift : (fun x : ℝ ↦ ψ_n (x + c₀) * (Real.exp (Λ k * (x + c₀)) : ℂ)) =
        fun x : ℝ ↦ (scale * (Real.exp (Λ k * c₀) : ℂ)) *
          (φ_n x * PaleyWiener.fourierLaplacePhase (ζ_mode k) x) := by
      ext x
      have hsub : (x + c₀) - c₀ = x := add_sub_cancel_right x c₀
      have hphase : PaleyWiener.fourierLaplacePhase (ζ_mode k) x = (Real.exp (Λ k * x) : ℂ) := by
        rw [PaleyWiener.fourierLaplacePhase_apply, show -2 * (Real.pi : ℂ) * Complex.I * ζ_mode k *
            (x : ℂ) = (-2 * (Real.pi : ℂ) * Complex.I * ζ_mode k) * (x : ℂ) by ring,
          harg k, ← Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp_eq : (Real.exp (Λ k * (x + c₀)) : ℂ) =
          (Real.exp (Λ k * c₀) : ℂ) * (Real.exp (Λ k * x) : ℂ) := by
        rw [mul_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
      dsimp only [ψ_n]
      rw [hsub, hphase, hexp_eq]
      ring
    rw [hshift, integral_const_mul]
    have hfl_eq : (∫ x : ℝ, φ_n x * PaleyWiener.fourierLaplacePhase (ζ_mode k) x) =
        P n (ζ_mode k) := by
      rw [← PaleyWiener.fourierLaplaceInterval_eq_integral hφ_supp (ζ_mode k), hφ_fl]
    rw [hfl_eq]
    split_ifs with hkn
    · subst hkn
      have hexp_cancel : (Real.exp (-(Λ k * c₀)) : ℂ) * (Real.exp (Λ k * c₀) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      calc (scale * (Real.exp (Λ k * c₀) : ℂ)) * P k (ζ_mode k)
          = ((Real.exp (-(Λ k * c₀)) : ℂ) * (Real.exp (Λ k * c₀) : ℂ)) *
              ((P k (ζ_mode k))⁻¹ * P k (ζ_mode k)) := by dsimp only [scale]; ring
        _ = 1 * 1 := by rw [hexp_cancel, inv_mul_cancel₀ hP_self_nz]
        _ = 1 := one_mul 1
    · rw [hP_ne hkn, mul_zero]
  have hu_orth : ⟪u_n, g⟫_ℂ = 0 := by
    have hclosed : IsClosed {x : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) | ⟪u_n, x⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : (Submodule.span ℂ ((fun k : ℕ ↦ expIntervalLp a b (Λ k)) '' S) :
        Set (Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) ⊆
        {x : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) | ⟪u_n, x⟫_ℂ = 0} := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun y z _ _ hy hz ↦ by
          change ⟪u_n, y⟫_ℂ = 0 at hy; change ⟪u_n, z⟫_ℂ = 0 at hz
          change ⟪u_n, y + z⟫_ℂ = 0; rw [inner_add_right, hy, hz, add_zero])
        (fun c y _ hy ↦ by
          change ⟪u_n, y⟫_ℂ = 0 at hy
          change ⟪u_n, c • y⟫_ℂ = 0; rw [inner_smul_right, hy, mul_zero]) hx
      rintro _ ⟨k, hk, rfl⟩
      have hkn : k ≠ n := fun h ↦ hnS (h ▸ hk)
      simp [hu_inner k, hkn]
    exact closure_minimal hsub hclosed hg
  have hu_diff_inner : ⟪u_n, expIntervalLp a b (Λ n) - g⟫_ℂ = 1 := by
    rw [inner_sub_right, hu_orth, sub_zero]
    simp [hu_inner n]
  have hu_norm_sq : ‖u_n‖ ^ 2 ≤ (K₀ / c_R) ^ 2 * (Real.exp ((-b + ε) * Λ n)) ^ 2 := by
    have hu_eq : ‖u_n‖ ^ 2 = ∫ t : ℝ in Set.Ioo a b, ‖ψ_n t‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hae : (fun t : ℝ ↦ ⟪u_n t, u_n t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
          fun t : ℝ ↦ ((‖ψ_n t‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hψ_mem.coeFn_toLp] with t htu
        rw [htu, inner_self_eq_norm_sq_to_K, norm_star]
        simp
      rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
    have h_int_full : (∫ t : ℝ in Set.Ioo a b, ‖ψ_n t‖ ^ 2) = ∫ t : ℝ, ‖ψ_n t‖ ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      rw [hψ_supp t ht, norm_zero, zero_pow two_ne_zero]
    have hψ_sq : (∫ t : ℝ, ‖ψ_n t‖ ^ 2) = ‖scale‖ ^ 2 * ∫ x : ℝ, ‖φ_n x‖ ^ 2 := by
      have hnorm : (fun t : ℝ ↦ ‖ψ_n t‖ ^ 2) = fun t : ℝ ↦ ‖scale‖ ^ 2 * ‖φ_n (t - c₀)‖ ^ 2 := by
        ext t
        dsimp only [ψ_n]
        rw [norm_mul, mul_pow]
      rw [hnorm, integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ ‖φ_n x‖ ^ 2) c₀]
    have hplanch : ∫ x : ℝ, ‖φ_n x‖ ^ 2 = ∫ ξ : ℝ, ‖h_n ξ‖ ^ 2 := by
      have hpl := SchwartzMap.integral_norm_sq_fourier φ_n
      have hinv : 𝓕 φ_n = h_n := FourierInvPair.fourier_fourierInv_eq h_n
      rw [← hinv, hpl]
    have hh_int : Integrable (fun ξ : ℝ ↦ ‖h_n ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm h_n.continuous.aestronglyMeasurable).mp
        (h_n.memLp 2 (by norm_num))
    have hdom_int : Integrable (fun ξ : ℝ ↦ C₀ ^ 2 * Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2)))
        volume := hint_env.const_mul (C₀ ^ 2)
    have hφ_le_K₀ : ∫ x : ℝ, ‖φ_n x‖ ^ 2 ≤ K₀ ^ 2 := by
      rw [hplanch]
      have hpt : ∀ ξ : ℝ, ‖h_n ξ‖ ^ 2 ≤
          C₀ ^ 2 * Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2)) := fun ξ ↦ by
        have hξ : ‖h_n ξ‖ ≤ C₀ * Real.exp (-c_ing * |ξ| ^ ((1 : ℝ) / 2)) := by
          simpa [h_n, PaleyWiener.schwartzOfRapidPaleyWiener_apply] using hP_bd n (ξ : ℂ)
        calc ‖h_n ξ‖ ^ 2 ≤ (C₀ * Real.exp (-c_ing * |ξ| ^ ((1 : ℝ) / 2))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hξ 2
          _ = C₀ ^ 2 * Real.exp (-(2 * c_ing) * |ξ| ^ ((1 : ℝ) / 2)) := by
              rw [mul_pow, ← Real.exp_natCast_mul]
              congr 2; ring
      have hle := integral_mono hh_int hdom_int hpt
      rw [integral_const_mul] at hle
      have hK_sq : K₀ ^ 2 = K₀_sq := Real.sq_sqrt hK₀_sq_pos.le
      rw [hK_sq]
      linarith
    have hscale_le : ‖scale‖ ^ 2 ≤ (c_R⁻¹ * Real.exp ((-b + ε) * Λ n)) ^ 2 := by
      have hinv_le : ‖P n (ζ_mode n)‖⁻¹ ≤ c_R⁻¹ * Real.exp (R * Λ n) := by
        rw [inv_le_iff_one_le_mul₀ hP_self_pos]
        have hexp_mul : Real.exp (R * Λ n) * Real.exp (-R * Λ n) = 1 := by
          rw [← Real.exp_add, show R * Λ n + -R * Λ n = 0 by ring, Real.exp_zero]
        calc (1 : ℝ) = (c_R⁻¹ * c_R) * (Real.exp (R * Λ n) * Real.exp (-R * Λ n)) := by
              rw [inv_mul_cancel₀ hc_R.ne', hexp_mul, mul_one]
          _ = c_R⁻¹ * Real.exp (R * Λ n) * (c_R * Real.exp (-R * Λ n)) := by ring
          _ ≤ c_R⁻¹ * Real.exp (R * Λ n) * ‖P n (ζ_mode n)‖ :=
              mul_le_mul_of_nonneg_left hP_self_low (by positivity)
      have hnorm_scale : ‖scale‖ ≤ c_R⁻¹ * Real.exp ((-b + ε) * Λ n) := by
        calc ‖scale‖ = Real.exp (-(Λ n * c₀)) * ‖P n (ζ_mode n)‖⁻¹ := by
              dsimp only [scale]
              rw [norm_mul, norm_inv, Complex.norm_of_nonneg (Real.exp_pos _).le]
          _ ≤ Real.exp (-(Λ n * c₀)) * (c_R⁻¹ * Real.exp (R * Λ n)) :=
              mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
          _ = c_R⁻¹ * Real.exp ((-c₀ + R) * Λ n) := by
              rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
              congr 2; ring
          _ ≤ c_R⁻¹ * Real.exp ((-b + ε) * Λ n) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hΛn := (hpos n).le
              have hcoef : -c₀ + R ≤ -b + ε := by dsimp only [c₀]; linarith
              exact mul_le_mul_of_nonneg_right hcoef hΛn
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_scale 2
    rw [hu_eq, h_int_full, hψ_sq]
    calc ‖scale‖ ^ 2 * ∫ x : ℝ, ‖φ_n x‖ ^ 2
        ≤ (c_R⁻¹ * Real.exp ((-b + ε) * Λ n)) ^ 2 * K₀ ^ 2 :=
          mul_le_mul hscale_le hφ_le_K₀ (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (K₀ / c_R) ^ 2 * (Real.exp ((-b + ε) * Λ n)) ^ 2 := by ring
  have hu_norm_le : ‖u_n‖ ≤ (K₀ / c_R) * Real.exp ((-b + ε) * Λ n) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ (K₀ / c_R) *
      Real.exp ((-b + ε) * Λ n)), mul_pow]
    exact Real.sqrt_le_sqrt hu_norm_sq
  have hcs : (1 : ℝ) ≤ ‖u_n‖ * ‖expIntervalLp a b (Λ n) - g‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖⟪u_n, expIntervalLp a b (Λ n) - g⟫_ℂ‖ := by rw [hu_diff_inner]
      _ ≤ ‖u_n‖ * ‖expIntervalLp a b (Λ n) - g‖ := norm_inner_le_norm _ _
  have hcs_bd : 1 ≤ ‖expIntervalLp a b (Λ n) - g‖ * ((K₀ / c_R) * Real.exp ((-b + ε) * Λ n)) :=
    hcs.trans ((mul_le_mul_of_nonneg_right hu_norm_le (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hm_pos : 0 < (K₀ / c_R) * Real.exp ((-b + ε) * Λ n) := by positivity
  calc (c_R / K₀) * Real.exp ((b - ε) * Λ n)
      = ((K₀ / c_R) * Real.exp ((-b + ε) * Λ n))⁻¹ := by
        rw [mul_inv, inv_div, ← Real.exp_neg]
        congr 2; ring
    _ ≤ ‖expIntervalLp a b (Λ n) - g‖ :=
        (inv_le_iff_one_le_mul₀ hm_pos).mpr hcs_bd

/-- **Luxemburg--Korevaar distance lower bound (relation 1.9)**: if `a < b` and `Λ` satisfies
`IsMuntzExpCondition Λ`, then for every `ε > 0`, there exists `m > 0` independent of `n` such
that `m * exp ((b - ε) * Λ n) ≤ ‖expIntervalLp a b (Λ n) - g‖` for all `g` in the closed span
of `{expIntervalLp a b (Λ k) : k ≠ n}`. -/
theorem luxemburgKorevaar_dist_ge {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ n : ℕ, ∀ g ∈ expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n},
      m * Real.exp ((b - ε) * Λ n) ≤ ‖expIntervalLp a b (Λ n) - g‖ := by
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_sub_ge hab hΛ hε
  exact ⟨m, hm, fun n g hg ↦ hdist n {k : ℕ | k ≠ n} (by simp) g hg⟩

private lemma isMuntzExpCondition_sq_add_one :
    IsMuntzExpCondition (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) := by
  refine ⟨fun k ↦ by positivity, ⟨1, zero_lt_one, fun k ↦ ?_⟩, ?_⟩
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
    have hpos_k : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos_k, show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]

/-- Explicit witness for `luxemburgKorevaar_dist_ge`: on `(0, 1)` with `Λ k = (k + 1) ^ 2` and
`ε = 1 / 2`, the Luxemburg--Korevaar exponent condition holds and the distance lower bound holds
uniformly in `n`. -/
theorem luxemburgKorevaar_dist_sq_witness :
    let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    IsMuntzExpCondition Λ ∧
      ∃ m > 0, ∀ n : ℕ, ∀ g ∈ expIntervalSubSpanClosure 0 1 Λ {k : ℕ | k ≠ n},
        m * Real.exp (((1 : ℝ) - 1 / 2) * Λ n) ≤ ‖expIntervalLp 0 1 (Λ n) - g‖ :=
  ⟨isMuntzExpCondition_sq_add_one,
    luxemburgKorevaar_dist_ge zero_lt_one isMuntzExpCondition_sq_add_one (by norm_num)⟩

/-- Sharpness witness: dropping uniform separation by repeating `Λ 0 = Λ 1` gives a positive,
reciprocal-summable sequence for which `expIntervalLp 0 1 (Λ 0)` lies in the closed span of the
remaining vectors, so the distance lower bound fails at `n = 0`. -/
theorem not_luxemburgKorevaar_dist_repeated_mode :
    let Λ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else ((k : ℝ) + 1) ^ 2
    (∀ k : ℕ, 0 < Λ k) ∧ Summable (fun k : ℕ ↦ (Λ k)⁻¹) ∧
      expIntervalLp 0 1 (Λ 0) ∈ expIntervalSubSpanClosure 0 1 Λ {k : ℕ | k ≠ 0} := by
  let Λ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else ((k : ℝ) + 1) ^ 2
  have hpos : ∀ k : ℕ, 0 < Λ k := fun k ↦ by
    dsimp only [Λ]; split_ifs <;> positivity
  have hsum_tail : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) :=
    isMuntzExpCondition_sq_add_one.summable_inv
  have hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹) := by
    refine (hsum_tail.mul_left 4).of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (hpos k).le) fun k ↦ ?_
    dsimp only [Λ]
    split_ifs with hk
    · have hbound : ((k : ℝ) + 1) ^ 2 ≤ 4 := by
        have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [inv_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact hbound
    · have hnn : 0 ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by positivity
      linarith
  refine ⟨hpos, hsum, ?_⟩
  have h01 : Λ 0 = Λ 1 := by simp [Λ]
  change expIntervalLp 0 1 (Λ 0) ∈ expIntervalSubSpanClosure 0 1 Λ {k : ℕ | k ≠ 0}
  rw [h01]
  exact expIntervalLp_mem_expIntervalSubSpanClosure 0 1 Λ (by decide : (1 : ℕ) ∈ {k : ℕ | k ≠ 0})

end LuxemburgKorevaarDistance

end MeasureTheory
