module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Large Deviation Inequalities and Deterministic Block-Diagonal Resolvent Bounds

Linear Rosenthal inequalities (real, complex, weighted), off-diagonal quadratic LDI at dyadic
even orders `2 ^ r`, Markov tails, and deterministic block-diagonal resolvent `M_B(z)` bounds.
-/

public section
noncomputable section
open Complex Finset Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

private lemma pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {m : ℕ}, 1 ≤ m → a ^ m + b ^ m ≤ (a + b) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have hmul : (a + b) * (a ^ (m + 1) + b ^ (m + 1)) ≤ (a + b) ^ (m + 2) := by
      conv_rhs => rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_add_pow_le_add_pow ha hb (by omega)) (add_nonneg ha hb)
    nlinarith [mul_nonneg ha (pow_nonneg hb (m + 1)), mul_nonneg hb (pow_nonneg ha (m + 1)),
      show (a + b) * (a ^ (m + 1) + b ^ (m + 1)) =
        a ^ (m + 2) + b ^ (m + 2) + (a * b ^ (m + 1) + b * a ^ (m + 1)) by ring]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha m]
    · rw [max_eq_left h]; linarith [pow_nonneg hb m]
  exact ((pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b])
    m).trans_eq (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma add_three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    (a + b + c) ^ m ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := by
  have h1 : a + b + c ≤ 3 * max a (max b c) := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a _),
      (le_max_right b c).trans (le_max_right a _)]
  have h2 : (max a (max b c)) ^ m ≤ a ^ m + b ^ m + c ^ m := by
    rcases le_total a (max b c) with h | h
    · rw [max_eq_right h]; rcases le_total b c with hbc | hcb
      · rw [max_eq_right hbc]; linarith [pow_nonneg ha m, pow_nonneg hb m]
      · rw [max_eq_left hcb]; linarith [pow_nonneg ha m, pow_nonneg hc m]
    · rw [max_eq_left h]; linarith [pow_nonneg hb m, pow_nonneg hc m]
  exact ((pow_le_pow_left₀ (by linarith) h1 m).trans_eq (mul_pow _ _ _)).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma abs_pow_two_mul_eq (x : ℝ) (m : ℕ) : |x| ^ (2 * m) = x ^ (2 * m) := by
  rw [pow_mul, sq_abs, ← pow_mul]

private lemma integrable_norm_pow_of_ae_norm_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (b : ℝ) (hf : Measurable f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ b) (k : ℕ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ k) P :=
  Integrable.of_bound (hf.norm.pow_const k).aestronglyMeasurable (b ^ k) <| hb.mono fun _ hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω k

private lemma integrable_real_pow_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (b : ℝ) (hf : Measurable f) (hb : ∀ᵐ ω ∂P, |f ω| ≤ b)
    (k : ℕ) : Integrable (fun ω ↦ f ω ^ (2 * k)) P :=
  (integrable_norm_pow_of_ae_norm_le b hf (hb.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
    (2 * k)).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_pow_two_mul_eq])

private lemma integral_norm_pow_two_mul_le_mul_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    {b : ℝ} (hf : Measurable f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖f ω‖ ^ (2 * m) ∂P ≤ b ^ (2 * m - 2) * ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_norm_pow_of_ae_norm_le b hf hb (2 * m))
    ((integrable_norm_pow_of_ae_norm_le b hf hb 2).const_mul _) (hb.mono fun ω hω ↦ ?_)
  change ‖f ω‖ ^ (2 * m) ≤ b ^ (2 * m - 2) * ‖f ω‖ ^ 2
  rw [show 2 * m = (2 * m - 2) + 2 by omega, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω _) (sq_nonneg _)

private lemma integrable_quad_sum {ι₁ ι₂ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset ι₁) (t : Finset ι₂) (B : ι₁ → ι₂ → ℂ)
    {X : ι₁ → Ω → ℂ} {Y : ι₂ → Ω → ℂ} {b : ℝ} (hX_m : ∀ i, Measurable (X i))
    (hY_m : ∀ j, Measurable (Y j)) (hX_b : ∀ᵐ ω ∂P, ∀ i ∈ s, ‖X i ω‖ ≤ b)
    (hY_b : ∀ᵐ ω ∂P, ∀ j ∈ t, ‖Y j ω‖ ≤ b) (k : ℕ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, ∑ j ∈ t, B i j * X i ω * star (Y j ω)‖ ^ k) P := by
  refine integrable_norm_pow_of_ae_norm_le (∑ i ∈ s, ∑ j ∈ t, ‖B i j‖ * (b * b))
    (Finset.measurable_sum s fun i _ ↦ Finset.measurable_sum t fun j _ ↦
      (measurable_const.mul (hX_m i)).mul (continuous_star.measurable.comp (hY_m j))) ?_ k
  filter_upwards [hX_b, hY_b] with ω hX hY
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj ↦ ?_))
  dsimp only [Pi.mul_apply, Function.comp_apply]; rw [norm_mul, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hX i hi) (hY j hj) (norm_nonneg _) (le_trans (norm_nonneg _) (hX i hi)))
    (norm_nonneg _)

/-! ### Part 1A: Real and complex linear Rosenthal inequalities -/
section LinearRosenthal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two-term complex even-order Rosenthal inequality for independent centered bounded variables. -/
theorem int_norm_sum_pow_two_mul_le {X : ι → Ω → ℂ} {B : ι → ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ B i) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖∑ i, X i ω‖ ^ (2 * m) ∂P ≤ 2 ^ m * rosenthalEvenConst m *
      ((∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ m + ∑ i, ∫ ω, ‖X i ω‖ ^ (2 * m) ∂P) := by
  have hsum_b : ∀ᵐ ω ∂P, ‖∑ i, X i ω‖ ≤ ∑ i, B i := (ae_all_iff.mpr hX_bdd).mono
    fun _ hω ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hω i)
  have hclm (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) :
      Integrable (fun ω ↦ (∑ i, φ (X i ω)) ^ (2 * m)) P ∧
      (∀ i k, Integrable (fun ω ↦ φ (X i ω) ^ (2 * k)) P) ∧
      ∫ ω, (∑ i, φ (X i ω)) ^ (2 * m) ∂P ≤ rosenthalEvenConst m *
        ((∑ i, ∫ ω, φ (X i ω) ^ 2 ∂P) ^ m + ∑ i, ∫ ω, φ (X i ω) ^ (2 * m) ∂P) := by
    have hφ_b (i : ι) : ∀ᵐ ω ∂P, |φ (X i ω)| ≤ B i := (hX_bdd i).mono fun _ h ↦ (hφ _).trans h
    refine ⟨integrable_real_pow_two_mul (∑ i, B i)
        (Finset.measurable_sum _ fun i _ ↦ φ.continuous.measurable.comp (hX_meas i))
        (hsum_b.mono fun _ h ↦ by
          dsimp only [Function.comp_apply]; rw [← map_sum]; exact (hφ _).trans h) m,
      fun i k ↦ integrable_real_pow_two_mul (B i) (φ.continuous.measurable.comp (hX_meas i))
        (hφ_b i) k,
      integral_sum_pow_two_mul_le (hX_indep.comp (fun _ ↦ φ) (fun _ ↦ φ.continuous.measurable))
        hm Finset.univ (fun i _ ↦ Integrable.of_bound
          (φ.continuous.measurable.comp (hX_meas i)).aestronglyMeasurable (B i)
          ((hφ_b i).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h))
        (fun i _ ↦ integrable_real_pow_two_mul (B i) (φ.continuous.measurable.comp (hX_meas i))
          (hφ_b i) m)
        (fun i _ ↦ by
          change ∫ ω, φ (X i ω) ∂P = 0
          rw [φ.integral_comp_comm (Integrable.of_bound (hX_meas i).aestronglyMeasurable (B i)
            (hX_bdd i)), hX_zero i, map_zero])⟩
  obtain ⟨hre_s, hp_re, hre⟩ := hclm Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him_s, hp_im, him⟩ := hclm Complex.imCLM Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_s hp_re hre him_s hp_im him
  have hsplit : ∫ ω, ‖∑ i, X i ω‖ ^ (2 * m) ∂P ≤
      2 ^ m * (∫ ω, (∑ i, (X i ω).re) ^ (2 * m) ∂P + ∫ ω, (∑ i, (X i ω).im) ^ (2 * m) ∂P) := by
    rw [← integral_add hre_s him_s, ← integral_const_mul]
    refine integral_mono (integrable_norm_pow_of_ae_norm_le (∑ i, B i)
      (Finset.measurable_sum _ fun i _ ↦ hX_meas i) hsum_b (2 * m))
      ((hre_s.add him_s).const_mul _) fun ω ↦ by
        rw [pow_mul, show ‖∑ i, X i ω‖ ^ 2 = (∑ i, (X i ω).re) ^ 2 + (∑ i, (X i ω).im) ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
            sq, sq]]
        simpa only [← pow_mul] using add_pow_le_two_pow_mul (sq_nonneg _) (sq_nonneg _) m
  have hsq_c : (∑ i, ∫ ω, (X i ω).re ^ 2 ∂P) ^ m + (∑ i, ∫ ω, (X i ω).im ^ 2 ∂P) ^ m ≤
      (∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ m := by
    rw [← show (∑ i, ∫ ω, (X i ω).re ^ 2 ∂P) + (∑ i, ∫ ω, (X i ω).im ^ 2 ∂P) =
        ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_add (hp_re i 1) (hp_im i 1)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])]
    exact pow_add_pow_le_add_pow (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hm
  have h2m_c : ∑ i, ∫ ω, (X i ω).re ^ (2 * m) ∂P + ∑ i, ∫ ω, (X i ω).im ^ (2 * m) ∂P ≤
      ∑ i, ∫ ω, ‖X i ω‖ ^ (2 * m) ∂P := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_add (hp_re i m) (hp_im i m)]
    refine integral_mono ((hp_re i m).add (hp_im i m))
      (integrable_norm_pow_of_ae_norm_le (B i) (hX_meas i) (hX_bdd i) (2 * m)) fun ω ↦ by
        rw [pow_mul, pow_mul, pow_mul (‖X i ω‖), ← show (X i ω).re ^ 2 + (X i ω).im ^ 2 =
          ‖X i ω‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]]
        exact pow_add_pow_le_add_pow (sq_nonneg _) (sq_nonneg _) hm
  exact hsplit.trans <| (mul_le_mul_of_nonneg_left ((by linarith : _ ≤ rosenthalEvenConst m *
      (((∑ i, ∫ ω, (X i ω).re ^ 2 ∂P) ^ m + (∑ i, ∫ ω, (X i ω).im ^ 2 ∂P) ^ m) +
        (∑ i, ∫ ω, (X i ω).re ^ (2 * m) ∂P + ∑ i, ∫ ω, (X i ω).im ^ (2 * m) ∂P))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hsq_c h2m_c) (rosenthalEvenConst_nonneg m)))
    (by positivity)).trans_eq (mul_assoc _ _ _).symm

/-- Two-term weighted complex even-order Rosenthal inequality for `∑ i, a i * X i`. -/
theorem int_norm_sum_mul_pow_two_mul_le {X : ι → Ω → ℂ} {b σ : ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b) (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {m : ℕ} (hm : 1 ≤ m) (a : ι → ℂ) :
    ∫ ω, ‖∑ i, a i * X i ω‖ ^ (2 * m) ∂P ≤ 2 ^ m * rosenthalEvenConst m *
      (σ ^ (2 * m) * (∑ i, ‖a i‖ ^ 2) ^ m + σ ^ 2 * b ^ (2 * m - 2) * ∑ i, ‖a i‖ ^ (2 * m)) := by
  have hros := int_norm_sum_pow_two_mul_le (B := fun i ↦ ‖a i‖ * b)
    (hX_indep.comp (fun i z ↦ a i * z) (fun _ ↦ measurable_const.mul measurable_id))
    (fun i ↦ measurable_const.mul (hX_meas i))
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [integral_const_mul, hX_zero i, mul_zero])
    (fun i ↦ (hX_bdd i).mono fun _ hω ↦ by
      simpa only [Function.comp_apply, norm_mul] using
        mul_le_mul_of_nonneg_left hω (norm_nonneg (a i))) hm
  have hsq : (∑ i, ∫ ω, ‖a i * X i ω‖ ^ 2 ∂P) ^ m ≤ σ ^ (2 * m) * (∑ i, ‖a i‖ ^ 2) ^ m := by
    have h1 : ∑ i, ∫ ω, ‖a i * X i ω‖ ^ 2 ∂P ≤ σ ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, integral_const_mul]
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hX_var i) (sq_nonneg _)
        ).trans_eq (by rw [← Finset.sum_mul, mul_comm])
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      h1 m).trans_eq (by rw [mul_pow, ← pow_mul])
  have h2m : ∑ i, ∫ ω, ‖a i * X i ω‖ ^ (2 * m) ∂P ≤
      σ ^ 2 * b ^ (2 * m - 2) * ∑ i, ‖a i‖ ^ (2 * m) := by
    simp_rw [norm_mul, mul_pow, integral_const_mul]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((integral_norm_pow_two_mul_le_mul_sq (hX_meas i) (hX_bdd i) hm).trans
        (mul_le_mul_of_nonneg_left (hX_var i) (pow_nonneg hb _))) (by positivity)).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  exact hros.trans <| mul_le_mul_of_nonneg_left (add_le_add hsq h2m)
    (mul_nonneg (by positivity) (rosenthalEvenConst_nonneg m))

/-- Complex even-order linear Rosenthal inequality: `∫ ‖∑ i, X i‖^(2m) ≤ (8 m (√v + b))^(2m)`. -/
theorem rosenthal_complex_pow_two_mul {X : ι → Ω → ℂ} {b v : ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b) (hv : 0 ≤ v) (hX_var : ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ v)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖∑ i, X i ω‖ ^ (2 * m) ∂P ≤ (8 * (m : ℝ) * (Real.sqrt v + b)) ^ (2 * m) := by
  have hros := int_norm_sum_pow_two_mul_le (B := fun _ ↦ b) hX_indep hX_meas hX_zero hX_bdd hm
  have h2m_s : ∑ i, ∫ ω, ‖X i ω‖ ^ (2 * m) ∂P ≤ b ^ (2 * m - 2) * v :=
    ((Finset.sum_le_sum fun i _ ↦ integral_norm_pow_two_mul_le_mul_sq (hX_meas i) (hX_bdd i)
      hm).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hX_var (pow_nonneg hb _))
  have hs := Real.sqrt_nonneg v; have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hvb : v ^ m + b ^ (2 * m - 2) * v ≤ 2 * (Real.sqrt v + b) ^ (2 * m) := by
    have h1 : v ^ m ≤ (Real.sqrt v + b) ^ (2 * m) := by
      conv_lhs => rw [← hsq, ← pow_mul]
      exact pow_le_pow_left₀ hs (by linarith) (2 * m)
    have h2 : b ^ (2 * m - 2) * v ≤ (Real.sqrt v + b) ^ (2 * m) := by
      conv_lhs => rw [← hsq]
      rw [show 2 * m = (2 * m - 2) + 2 by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hb (by linarith) _) (pow_le_pow_left₀ hs (by linarith) 2)
        (sq_nonneg _) (by positivity)
    linarith
  have hinner := (add_le_add (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hX_var m) h2m_s).trans hvb
  have hconst : 2 ^ m * rosenthalEvenConst m * 2 ≤ (8 * (m : ℝ)) ^ (2 * m) := by
    rw [rosenthalEvenConst_def, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ m * 2 ≤ 4 ^ (2 * m) :=
      ((pow_succ 2 m).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * m))
    exact (by ring : (2 : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m) * 2 =
      ((2 : ℝ) ^ m * 2) * (2 * (m : ℝ)) ^ (2 * m)).le.trans <|
      (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by rw [← mul_pow]; ring_nf)
  exact ((hros.trans (mul_le_mul_of_nonneg_left hinner
    (mul_nonneg (by positivity) (rosenthalEvenConst_nonneg m)))).trans_eq (by ring)).trans <|
    (mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (mul_pow _ _ _).symm

/-- Real even-order linear Rosenthal inequality: `∫ (∑ i, X i)^(2m) ≤ (8 m (√v + b))^(2m)`. -/
theorem rosenthal_real_pow_two_mul {X : ι → Ω → ℝ} {b v : ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b) (hv : 0 ≤ v) (hX_var : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ v)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂P ≤ (8 * (m : ℝ) * (Real.sqrt v + b)) ^ (2 * m) := by
  have h := rosenthal_complex_pow_two_mul (X := fun i ω ↦ (X i ω : ℂ))
    (hX_indep.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable))
    (fun i ↦ Complex.continuous_ofReal.measurable.comp (hX_meas i))
    (fun i ↦ by
      change ∫ ω, Complex.ofRealCLM (X i ω) ∂P = 0
      rw [Complex.ofRealCLM.integral_comp_comm (Integrable.of_bound (hX_meas i).aestronglyMeasurable
        b ((hX_bdd i).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)), hX_zero i, map_zero])
    hb (fun i ↦ (hX_bdd i).mono fun _ h ↦ by simpa [Complex.norm_real] using h)
    hv (by simpa [Complex.norm_real, sq_abs] using hX_var) hm
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_pow_two_mul_eq] using h

/-- `L^{2m}`-norm form of the real even-order linear Rosenthal inequality. -/
theorem rosenthal_real_rpow_le {X : ι → Ω → ℝ} {b v : ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ b) (hv : 0 ≤ v) (hX_var : ∑ i, ∫ ω, X i ω ^ 2 ∂P ≤ v)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, (∑ i, X i ω) ^ (2 * m) ∂P) ^ ((1 : ℝ) / (2 * m)) ≤
      8 * (m : ℝ) * (Real.sqrt v + b) := by
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  refine (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
    (rosenthal_real_pow_two_mul hX_indep hX_meas hX_zero hb hX_bdd hv hX_var hm)
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel h2m_pos.ne', Real.rpow_one]

/-- Weighted complex linear Rosenthal inequality for `∑ i, a i * X i`. -/
theorem rosenthal_complex_weighted_pow_two_mul {X : ι → Ω → ℂ} {a : ι → ℂ} {b σ M_a : ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b) (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b)
    (hσ : 0 ≤ σ) (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) (hM : 0 ≤ M_a)
    (ha : ∀ i, ‖a i‖ ≤ M_a) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖∑ i, a i * X i ω‖ ^ (2 * m) ∂P ≤
      (8 * (m : ℝ) * (σ * Real.sqrt (∑ i, ‖a i‖ ^ 2) + b * M_a)) ^ (2 * m) := by
  have hY_var : ∑ i, ∫ ω, ‖a i * X i ω‖ ^ 2 ∂P ≤ σ ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, integral_const_mul]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hX_var i) (sq_nonneg _)).trans_eq
      (by rw [← Finset.sum_mul, mul_comm])
  simpa only [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ] using
    rosenthal_complex_pow_two_mul (X := fun i ω ↦ a i * X i ω)
      (hX_indep.comp (fun i z ↦ a i * z) (fun _ ↦ measurable_const.mul measurable_id))
      (fun i ↦ measurable_const.mul (hX_meas i))
      (fun i ↦ by simp only [integral_const_mul, hX_zero i, mul_zero])
      (mul_nonneg hb hM) (fun i ↦ (hX_bdd i).mono fun _ hω ↦ by
        rw [norm_mul, mul_comm b]; exact mul_le_mul (ha i) hω (norm_nonneg _) hM)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hY_var hm

end LinearRosenthal

/-- Markov tail inequality from a `k`-th norm moment bound. -/
theorem prob_norm_gt_le_of_integral_pow {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {f : Ω → E} {k : ℕ} {M t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ k) P) (hmom : ∫ ω, ‖f ω‖ ^ k ∂P ≤ M ^ k) :
    P.real {ω | t < ‖f ω‖} ≤ (M / t) ^ k := by
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (f ω)) k) hint (t ^ k)
  have hmono : P.real {ω | t < ‖f ω‖} ≤ P.real {ω | t ^ k ≤ ‖f ω‖ ^ k} :=
    measureReal_mono fun _ hω ↦ pow_le_pow_left₀ ht.le (le_of_lt hω) k
  rw [div_pow, le_div_iff₀ (pow_pos ht k)]; nlinarith [pow_pos ht k]

/-- Markov tail bound for weighted linear forms of independent centered bounded variables. -/
theorem prob_linear_gt_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {a : ι → ℂ} {b σ M_a t : ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b) (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b)
    (hσ : 0 ≤ σ) (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) (hM : 0 ≤ M_a)
    (ha : ∀ i, ‖a i‖ ≤ M_a) {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t) :
    P.real {ω | t < ‖∑ i, a i * X i ω‖} ≤
      (8 * (m : ℝ) * (σ * Real.sqrt (∑ i, ‖a i‖ ^ 2) + b * M_a) / t) ^ (2 * m) := by
  have hbdd : ∀ᵐ ω ∂P, ‖∑ i, a i * X i ω‖ ≤ (Fintype.card ι : ℝ) * (M_a * b) := by
    filter_upwards [ae_all_iff.mpr hX_bdd] with ω hω
    calc ‖∑ i, a i * X i ω‖ ≤ ∑ i, ‖a i * X i ω‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, M_a * b := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]; exact mul_le_mul (ha i) (hω i) (norm_nonneg _) hM
      _ = (Fintype.card ι : ℝ) * (M_a * b) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact prob_norm_gt_le_of_integral_pow ht (integrable_norm_pow_of_ae_norm_le _
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX_meas i)) hbdd (2 * m))
    (rosenthal_complex_weighted_pow_two_mul hX_indep hX_meas hX_zero hb hX_bdd hσ hX_var hM ha hm)

/-! ### Part 1B: Off-diagonal quadratic large deviation inequality -/

/-- Natural scale `σ^2 F + σ b (R₁ + R₂) + b^2 M_B` in the off-diagonal quadratic LDI. -/
def quadLdiScale (σ b F R₁ R₂ M_B : ℝ) : ℝ := σ ^ 2 * F + σ * b * (R₁ + R₂) + b ^ 2 * M_B

/-- Definitional expansion of `quadLdiScale`. -/
theorem quadLdiScale_def (σ b F R₁ R₂ M_B : ℝ) :
    quadLdiScale σ b F R₁ R₂ M_B = σ ^ 2 * F + σ * b * (R₁ + R₂) + b ^ 2 * M_B := by rfl

/-- `quadLdiScale` is nonnegative for nonnegative parameters. -/
theorem quadLdiScale_nonneg {σ b F R₁ R₂ M_B : ℝ} (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (hF : 0 ≤ F) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hM : 0 ≤ M_B) :
    0 ≤ quadLdiScale σ b F R₁ R₂ M_B := by rw [quadLdiScale_def]; positivity

/-- Explicit dyadic constant `C_quad r` in the `2^r`-th moment quadratic LDI. -/
def quadLdiConst : ℕ → ℝ
  | 0 => 1
  | 1 => 64
  | r + 2 => 144 * (2 : ℝ) ^ (r + 1) * (8 * (2 : ℝ) ^ (r + 1) + quadLdiConst (r + 1))

/-- Evaluation `quadLdiConst 0 = 1`. -/
@[simp] theorem quadLdiConst_zero : quadLdiConst 0 = 1 := by rfl

/-- Evaluation `quadLdiConst 1 = 64`. -/
@[simp] theorem quadLdiConst_one : quadLdiConst 1 = 64 := by rfl

/-- Recurrence for `quadLdiConst (r + 2)`. -/
theorem quadLdiConst_succ_succ (r : ℕ) : quadLdiConst (r + 2) =
    144 * (2 : ℝ) ^ (r + 1) * (8 * (2 : ℝ) ^ (r + 1) + quadLdiConst (r + 1)) := by rfl

/-- `1 ≤ quadLdiConst r` for every `r : ℕ`. -/
theorem one_le_quadLdiConst : ∀ r : ℕ, 1 ≤ quadLdiConst r
  | 0 => by rw [quadLdiConst_zero]
  | 1 => by rw [quadLdiConst_one]; norm_num
  | r + 2 => by
    rw [quadLdiConst_succ_succ]
    nlinarith [one_le_quadLdiConst (r + 1), one_le_pow₀ (n := r + 1) (by norm_num : (1 : ℝ) ≤ 2)]

/-- Strict positivity `0 < quadLdiConst r`. -/
theorem quadLdiConst_pos (r : ℕ) : 0 < quadLdiConst r :=
  lt_of_lt_of_le zero_lt_one (one_le_quadLdiConst r)

private lemma sum_offDiag_eq_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ι → ℂ) (ha : ∀ i, a i i = 0) : ∑ i, ∑ j, a i j =
      ((4 : ℂ) / (2 : ℂ) ^ Fintype.card ι) * ∑ I : Finset ι, ∑ i ∈ I, ∑ j ∈ Iᶜ, a i j := by
  have hcnt {i j : ι} (hij : i ≠ j) :
      (Finset.univ.filter fun I : Finset ι ↦ i ∈ I ∧ j ∉ I).card * 4 = 2 ^ Fintype.card ι := by
    let T := (Finset.univ.erase i).erase j
    have heq : Finset.univ.filter (fun I : Finset ι ↦ i ∈ I ∧ j ∉ I) =
        T.powerset.image (insert i) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset, T]
      refine ⟨fun ⟨hi, hj⟩ ↦ ⟨I.erase i, fun k hk ↦ ?_, Finset.insert_erase hi⟩,
        fun ⟨S, hS, hIS⟩ ↦ ⟨hIS ▸ Finset.mem_insert_self i S, fun hj ↦ ?_⟩⟩
      · rcases Finset.mem_erase.mp hk with ⟨hki, hkI⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hkI), Finset.mem_erase.mpr ⟨hki, mem_univ _⟩⟩
      · rw [← hIS, Finset.mem_insert] at hj
        exact hj.elim hij.symm fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    have hinj : Set.InjOn (insert i) (T.powerset : Set (Finset ι)) := fun S₁ h₁ S₂ h₂ h ↦ by
      have hni {S : Finset ι} (hS : S ∈ (T.powerset : Set (Finset ι))) : i ∉ S := fun hm ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hm)).2).1 rfl
      rw [← Finset.erase_insert (hni h₁), h, Finset.erase_insert (hni h₂)]
    have hj_m : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hge2 : 2 ≤ Fintype.card ι := by
      have h1 := Finset.card_pos.mpr ⟨j, hj_m⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1; omega
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_erase_of_mem hj_m,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub,
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hge2]
  have hswap : ∑ I : Finset ι, ∑ i ∈ I, ∑ j ∈ Iᶜ, a i j =
      ∑ i, ∑ j, ((Finset.univ.filter fun I : Finset ι ↦ i ∈ I ∧ j ∉ I).card : ℂ) * a i j := by
    calc ∑ I : Finset ι, ∑ i ∈ I, ∑ j ∈ Iᶜ, a i j
        = ∑ I : Finset ι, ∑ i, ∑ j, if i ∈ I ∧ j ∉ I then a i j else 0 :=
          Finset.sum_congr rfl fun I _ ↦ by
            rw [show I = Finset.univ.filter (· ∈ I) by ext; simp, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ by
              by_cases hi : i ∈ I
              · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
                exact Finset.sum_congr (by ext j; simp [hi]) fun _ _ ↦ rfl
              · simp [hi]
      _ = ∑ i, ∑ j, ∑ I : Finset ι, if i ∈ I ∧ j ∉ I then a i j else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [ha]
  · have hcC : ((Finset.univ.filter fun I : Finset ι ↦ i ∈ I ∧ j ∉ I).card : ℂ) * 4 =
        (2 : ℂ) ^ Fintype.card ι := by exact_mod_cast hcnt hij
    rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (4 : ℂ), hcC,
      div_self (pow_ne_zero _ (by norm_num)), one_mul]

private lemma norm_avg_sum_pow_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) (k : ℕ) :
    ‖(((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : α, f a‖ ^ k ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, ‖f a‖ ^ k := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ‖(((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : α, f a‖ ≤
      ∑ a : α, (Fintype.card α : ℝ)⁻¹ * ‖f a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
  have hconv := (convexOn_pow k).map_sum_le (t := Finset.univ)
    (w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) (p := fun a : α ↦ ‖f a‖)
    (fun _ _ ↦ inv_nonneg.mpr hc.le) (by simp [Finset.sum_const, nsmul_eq_mul])
    (fun _ _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
  simp only [smul_eq_mul] at hconv
  exact ((pow_le_pow_left₀ (norm_nonneg _) h1 k).trans hconv).trans_eq (Finset.mul_sum _ _ _).symm

private lemma ae_pi_norm_le {ι : Type*} [Fintype ι] {ν : ι → Measure ℂ}
    [∀ i, IsProbabilityMeasure (ν i)] {b : ℝ} (hν_b : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ b) :
    ∀ᵐ x ∂(Measure.pi ν), ∀ i, ‖x i‖ ≤ b :=
  ae_all_iff.mpr fun i ↦ (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν_b i)

private lemma integral_pi_eval_comp {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ι → Measure ℂ} [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) {g : ℂ → E} (hg : AEStronglyMeasurable g (ν i)) :
    ∫ x, g (x i) ∂(Measure.pi ν) = ∫ z, g z ∂(ν i) := by
  have hmp := (measurePreserving_eval ν i).map_eq
  rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable (hmp.symm ▸ hg)]

private lemma pi_eval_comp_rosenthal {ι : Type*} [Fintype ι] {ν : ι → Measure ℂ}
    [∀ i, IsProbabilityMeasure (ν i)] {b σ : ℝ} (hb : 0 ≤ b)
    (hν_b : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ b) (hν_v : ∀ i, ∫ z, ‖z‖ ^ 2 ∂(ν i) ≤ σ ^ 2)
    {g : ℂ → ℂ} (hg_m : Measurable g) (hg_n : ∀ z, ‖g z‖ = ‖z‖)
    (hg_z : ∀ i, ∫ z, g z ∂(ν i) = 0) {m : ℕ} (hm : 1 ≤ m) (a : ι → ℂ) :
    ∫ u, ‖∑ i, a i * g (u i)‖ ^ (2 * m) ∂(Measure.pi ν) ≤ 2 ^ m * rosenthalEvenConst m *
      (σ ^ (2 * m) * (∑ i, ‖a i‖ ^ 2) ^ m + σ ^ 2 * b ^ (2 * m - 2) * ∑ i, ‖a i‖ ^ (2 * m)) :=
  int_norm_sum_mul_pow_two_mul_le
    ((iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ g) (fun _ ↦ hg_m))
    (fun i ↦ hg_m.comp (measurable_pi_apply i))
    (fun i ↦ (integral_pi_eval_comp (ν := ν) i hg_m.aestronglyMeasurable).trans (hg_z i))
    hb (fun i ↦ ((measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν_b i)).mono
      fun _ hu ↦ by dsimp only [Function.comp_apply, id]; rwa [hg_n])
    (fun i ↦ by
      change ∫ u, ‖g (u i)‖ ^ 2 ∂(Measure.pi ν) ≤ σ ^ 2; simp_rw [hg_n]
      exact (integral_pi_eval_comp (ν := ν) i
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable).le.trans (hν_v i)) hm a

private lemma integral_sub_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {b : ℝ} (hf : Measurable f)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ b) : ∫ ω, (f ω - ∫ x, f x ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  set c := ∫ x, f x ∂P
  have h1 := Integrable.of_bound hf.aestronglyMeasurable b
    (hb.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  have h2 : Integrable (fun ω ↦ f ω ^ 2) P := integrable_real_pow_two_mul b hf hb 1
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P := h2.sub (h1.const_mul (2 * c))
  rw [show (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 by ext ω; ring,
    integral_add hsub (integrable_const _), integral_sub h2 (h1.const_mul (2 * c)),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul]; nlinarith [sq_nonneg c]

private lemma integrable_bipartite_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ν₁ : ι₁ → Measure ℂ) (ν₂ : ι₂ → Measure ℂ) [∀ i, IsProbabilityMeasure (ν₁ i)]
    [∀ j, IsProbabilityMeasure (ν₂ j)] {b : ℝ} (h₁ : ∀ i, ∀ᵐ z ∂(ν₁ i), ‖z‖ ≤ b)
    (h₂ : ∀ j, ∀ᵐ z ∂(ν₂ j), ‖z‖ ≤ b) (B : ι₁ → ι₂ → ℂ) (k : ℕ) :
    Integrable (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦
        ‖∑ i : ι₁, (∑ j : ι₂, B i j * star (p.2 j)) * p.1 i‖ ^ k)
      ((Measure.pi ν₁).prod (Measure.pi ν₂)) :=
  (integrable_quad_sum Finset.univ Finset.univ B
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
    ((Measure.quasiMeasurePreserving_fst.ae (ae_pi_norm_le h₁)).mono fun _ h i _ ↦ h i)
    ((Measure.quasiMeasurePreserving_snd.ae (ae_pi_norm_le h₂)).mono fun _ h j _ ↦ h j) k).congr
    (Filter.Eventually.of_forall fun ⟨u, y⟩ ↦ by
      dsimp only [Function.comp_apply]; congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma integral_bipartite_quad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (ν i)] {b : ℝ}
    (hν_b : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ b) (B : ι → ι → ℂ) (I : Finset ι) (k : ℕ) :
    ∫ x, ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)‖ ^ k ∂(Measure.pi ν) =
      ∫ y : {j : ι // j ∉ I} → ℂ, (∫ u : {i : ι // i ∈ I} → ℂ,
          ‖∑ i : {i : ι // i ∈ I}, (∑ j : {j : ι // j ∉ I}, B i.val j.val * star (y j)) * u i‖ ^ k
          ∂(Measure.pi fun i : {i : ι // i ∈ I} ↦ ν i.val))
        ∂(Measure.pi fun j : {j : ι // j ∉ I} ↦ ν j.val) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ I)
  rw [← (measurePreserving_piEquivPiSubtypeProd ν (· ∈ I)).symm.integral_comp']
  have hrew : ∀ p : ({i : ι // i ∈ I} → ℂ) × ({j : ι // j ∉ I} → ℂ),
      ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * e.symm p i * star (e.symm p j)‖ ^ k =
        ‖∑ i : {i : ι // i ∈ I},
          (∑ j : {j : ι // j ∉ I}, B i.val j.val * star (p.2 j)) * p.1 i‖ ^ k := by
    intro ⟨u, y⟩; congr 2; rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_coe_sort Iᶜ]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, Finset.mem_compl.mp j.property⟩)
        (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, Finset.mem_compl.mpr j.property⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    have hi : e.symm (u, y) i.val = u i := by
      dsimp only [e]; rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; simp [i.property]
    have hj : e.symm (u, y) j.val = y ⟨j.val, Finset.mem_compl.mp j.property⟩ := by
      dsimp only [e]; rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_compl.mp j.property))]
    rw [hi, hj]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hrew)]
  convert integral_prod_symm _ (integrable_bipartite_prod (fun i : {i // i ∈ I} ↦ ν i.val)
    (fun j : {j // j ∉ I} ↦ ν j.val) (fun i ↦ hν_b i.val) (fun j ↦ hν_b j.val)
    (fun i j ↦ B i.val j.val) k)

private lemma bipartite_quad_sq_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ν₁ : ι₁ → Measure ℂ} {ν₂ : ι₂ → Measure ℂ} [∀ i, IsProbabilityMeasure (ν₁ i)]
    [∀ j, IsProbabilityMeasure (ν₂ j)] {b σ F : ℝ}
    (h₁z : ∀ i, ∫ z, z ∂(ν₁ i) = 0) (h₂z : ∀ j, ∫ z, z ∂(ν₂ j) = 0) (hb : 0 ≤ b)
    (h₁b : ∀ i, ∀ᵐ z ∂(ν₁ i), ‖z‖ ≤ b) (h₂b : ∀ j, ∀ᵐ z ∂(ν₂ j), ‖z‖ ≤ b)
    (h₁v : ∀ i, ∫ z, ‖z‖ ^ 2 ∂(ν₁ i) ≤ σ ^ 2) (h₂v : ∀ j, ∫ z, ‖z‖ ^ 2 ∂(ν₂ j) ≤ σ ^ 2)
    {B : ι₁ → ι₂ → ℂ} (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) :
    ∫ y, (∫ u, ‖∑ i : ι₁, (∑ j : ι₂, B i j * star (y j)) * u i‖ ^ 2 ∂(Measure.pi ν₁))
      ∂(Measure.pi ν₂) ≤ (16 * σ ^ 2 * F) ^ 2 := by
  have hint_a (i : ι₁) : Integrable (fun y : ι₂ → ℂ ↦ ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2)
      (Measure.pi ν₂) := integrable_norm_pow_of_ae_norm_le (∑ j : ι₂, ‖B i j‖ * b)
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply j)))
    ((ae_pi_norm_le h₂b).mono fun y hy ↦ (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply]; rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)) 2
  calc _ ≤ ∫ y, (16 * σ ^ 2 * ∑ i : ι₁, ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2) ∂(Measure.pi ν₂) :=
        integral_mono (integrable_bipartite_prod ν₁ ν₂ h₁b h₂b B 2).integral_prod_right
          ((integrable_finsetSum _ fun i _ ↦ hint_a i).const_mul _) fun y ↦
          (pi_eval_comp_rosenthal (g := id) hb h₁b h₁v measurable_id (fun _ ↦ rfl) h₁z (m := 1)
            le_rfl (fun i ↦ ∑ j : ι₂, B i j * star (y j))).trans_eq
            (by norm_num [rosenthalEvenConst_one]; ring)
    _ = 16 * σ ^ 2 * ∑ i : ι₁, ∫ y, ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2 ∂(Measure.pi ν₂) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_a i]
    _ ≤ 16 * σ ^ 2 * ∑ i : ι₁, (16 * σ ^ 2 * ∑ j : ι₂, ‖B i j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (pi_eval_comp_rosenthal (g := star) hb h₂b h₂v continuous_star.measurable norm_star
            (fun j ↦ by simp_rw [Complex.star_def]; rw [integral_conj, h₂z j, map_zero]) (m := 1)
            le_rfl (fun j ↦ B i j)).trans_eq (by norm_num [rosenthalEvenConst_one]; ring))
          (by positivity)
    _ ≤ (16 * σ ^ 2 * F) ^ 2 := by
        rw [← Finset.mul_sum]; nlinarith [hBF, show 0 ≤ 256 * σ ^ 4 by positivity]

private lemma bipartite_diag_rosenthal_le {α : Type*} [Fintype α] {ν : α → Measure ℂ}
    [∀ j, IsProbabilityMeasure (ν j)] {b σ F R₂ Q : ℝ} (hb : 0 ≤ b)
    (hν_b : ∀ j, ∀ᵐ z ∂(ν j), ‖z‖ ≤ b) (hσ : 0 ≤ σ) (hν_v : ∀ j, ∫ z, ‖z‖ ^ 2 ∂(ν j) ≤ σ ^ 2)
    (hF : 0 ≤ F) (hR₂ : 0 ≤ R₂) (hQ : 0 ≤ Q) (hQF : σ ^ 2 * F ≤ Q) (hQR₂ : σ * b * R₂ ≤ Q)
    {d : α → ℝ} (hd_nn : ∀ j, 0 ≤ d j) (hd_le : ∀ j, d j ≤ R₂ ^ 2) (hd_sum : ∑ j, d j ≤ F ^ 2)
    {r : ℕ} (hr : 1 ≤ r) :
    Integrable (fun y : α → ℂ ↦
        (∑ j : α, σ ^ 2 * d j * (‖y j‖ ^ 2 - ∫ z, ‖z‖ ^ 2 ∂(ν j))) ^ (2 ^ r)) (Measure.pi ν) ∧
    ∫ y, (∑ j : α, σ ^ 2 * d j * (‖y j‖ ^ 2 - ∫ z, ‖z‖ ^ 2 ∂(ν j))) ^ (2 ^ r) ∂(Measure.pi ν) ≤
      (8 * ((2 ^ r : ℕ) : ℝ)) ^ (2 ^ r) * Q ^ (2 * 2 ^ r) := by
  let k : ℕ := 2 ^ (r - 1); let m : ℕ := 2 ^ r
  have hk_ge1 : 1 ≤ k := Nat.one_le_pow _ _ (by norm_num)
  have h2k : 2 * k = m := by
    dsimp only [k, m]; conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  let Z (j : α) (y : α → ℂ) : ℝ := σ ^ 2 * d j * (‖y j‖ ^ 2 - ∫ z, ‖z‖ ^ 2 ∂(ν j))
  have hZ_m (j : α) : Measurable (Z j) := measurable_const.mul
    (((measurable_pi_apply j).norm.pow_const 2).sub measurable_const)
  have hZ_zero (j : α) : ∫ y, Z j y ∂(Measure.pi ν) = 0 := by
    simp only [Z, integral_const_mul]
    rw [integral_sub (integrable_norm_pow_of_ae_norm_le b (measurable_pi_apply j)
        ((measurePreserving_eval ν j).quasiMeasurePreserving.ae (hν_b j)) 2) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_pi_eval_comp (g := fun z : ℂ ↦ ‖z‖ ^ 2) j
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable, sub_self, mul_zero]
  have hZ_bdd (j : α) : ∀ᵐ y ∂(Measure.pi ν), |Z j y| ≤ (σ * b * R₂) ^ 2 := by
    have hEj : ∫ w, ‖w‖ ^ 2 ∂(ν j) ≤ b ^ 2 := (integral_mono_ae
      (integrable_norm_pow_of_ae_norm_le b measurable_id (hν_b j) 2) (integrable_const _)
      ((hν_b j).mono fun _ hw ↦ pow_le_pow_left₀ (norm_nonneg _) hw 2)).trans_eq (by simp)
    filter_upwards [(measurePreserving_eval ν j).quasiMeasurePreserving.ae (hν_b j)] with y hy
    have hdiff : |‖y j‖ ^ 2 - ∫ w, ‖w‖ ^ 2 ∂(ν j)| ≤ b ^ 2 := abs_le.mpr
      ⟨by linarith [sq_nonneg ‖y j‖], by linarith [pow_le_pow_left₀ (norm_nonneg _) hy 2,
        show 0 ≤ ∫ w, ‖w‖ ^ 2 ∂(ν j) from integral_nonneg fun _ ↦ sq_nonneg _]⟩
    exact (by simp only [Z, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg (hd_nn j)] :
      |Z j y| = σ ^ 2 * d j * |‖y j‖ ^ 2 - ∫ w, ‖w‖ ^ 2 ∂(ν j)|).le.trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left (hd_le j) (sq_nonneg _)) hdiff (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · change Integrable (fun y ↦ (∑ j, Z j y) ^ m) (Measure.pi ν); rw [← h2k]
    refine integrable_real_pow_two_mul ((Fintype.card α : ℝ) * (σ * b * R₂) ^ 2)
      (Finset.measurable_sum _ fun j _ ↦ hZ_m j) ((ae_all_iff.mpr hZ_bdd).mono fun y hy ↦
        ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hy j)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])) k
  have hZ_var : ∑ j : α, ∫ y, Z j y ^ 2 ∂(Measure.pi ν) ≤ (σ ^ 2 * F * (σ * b * R₂)) ^ 2 := by
    have hj_var (j : α) : ∫ y, Z j y ^ 2 ∂(Measure.pi ν) ≤ σ ^ 6 * b ^ 2 * d j ^ 2 := by
      simp_rw [Z, mul_pow, integral_const_mul]
      rw [integral_pi_eval_comp (g := fun z : ℂ ↦ (‖z‖ ^ 2 - ∫ w, ‖w‖ ^ 2 ∂(ν j)) ^ 2) j
        (((continuous_norm.measurable.pow_const 2).sub
          measurable_const).pow_const 2).aestronglyMeasurable]
      have h4 : ∫ z, (‖z‖ ^ 2) ^ 2 ∂(ν j) ≤ b ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(ν j) := by
        have h := integral_norm_pow_two_mul_le_mul_sq measurable_id (hν_b j) (m := 2) (by norm_num)
        simpa only [id_eq, ← pow_mul, show 2 * 2 - 2 = 2 by norm_num] using h
      have hsub := (integral_sub_integral_sq_le (continuous_norm.measurable.pow_const 2)
        ((hν_b j).mono fun _ hz ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2)).trans
        (h4.trans (mul_le_mul_of_nonneg_left (hν_v j) (sq_nonneg _)))
      exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
    have hd_sq : ∑ j : α, d j ^ 2 ≤ R₂ ^ 2 * F ^ 2 :=
      ((Finset.sum_le_sum fun j _ ↦ show d j ^ 2 ≤ R₂ ^ 2 * d j by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hd_le j) (hd_nn j)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hd_sum (sq_nonneg _))
    exact (((Finset.sum_le_sum fun j _ ↦ hj_var j).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hd_sq (by positivity))).trans_eq (by ring)
  have hros := rosenthal_real_pow_two_mul
    ((iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp
      (fun j z ↦ σ ^ 2 * d j * (‖z‖ ^ 2 - ∫ w, ‖w‖ ^ 2 ∂(ν j)))
      (fun _ ↦ measurable_const.mul
        ((continuous_norm.measurable.pow_const 2).sub measurable_const)))
    hZ_m hZ_zero (sq_nonneg _) hZ_bdd (sq_nonneg _) hZ_var hk_ge1
  rw [h2k, Real.sqrt_sq (by positivity)] at hros
  have h2k_c : (2 : ℝ) * (k : ℝ) = (m : ℝ) := by exact_mod_cast h2k
  have hbase : 8 * (k : ℝ) * (σ ^ 2 * F * (σ * b * R₂) + (σ * b * R₂) ^ 2) ≤
      8 * (m : ℝ) * Q ^ 2 := by
    have h1 : σ ^ 2 * F * (σ * b * R₂) ≤ Q ^ 2 := by
      rw [sq Q]; exact mul_le_mul hQF hQR₂ (by positivity) hQ
    have h2 : (σ * b * R₂) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hQR₂ 2
    nlinarith [show 8 * (k : ℝ) * (2 * Q ^ 2) = 8 * (m : ℝ) * Q ^ 2 by rw [← h2k_c]; ring]
  exact (hros.trans (pow_le_pow_left₀ (by positivity) hbase m)).trans_eq
    (by rw [mul_pow, ← pow_mul])

private lemma gram_offdiag_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B : ι₁ → ι₂ → ℂ) {σ F R₂ : ℝ} (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2)
    (hBR₂ : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) :
    let C : ι₂ → ι₂ → ℂ := fun j l ↦
      if j = l then 0 else ((σ ^ 2 : ℝ) : ℂ) * ∑ i : ι₁, star (B i j) * B i l
    (∑ j, ∑ l, ‖C j l‖ ^ 2 ≤ (σ ^ 2 * F ^ 2) ^ 2) ∧ (∀ j, ∑ l, ‖C j l‖ ^ 2 ≤ (σ ^ 2 * R₂ * F) ^ 2) ∧
    (∀ l, ∑ j, ‖C j l‖ ^ 2 ≤ (σ ^ 2 * R₂ * F) ^ 2) ∧ (∀ j l, ‖C j l‖ ≤ σ ^ 2 * R₂ ^ 2) := by
  intro C; let d (j : ι₂) : ℝ := ∑ i : ι₁, ‖B i j‖ ^ 2
  have hd_nn (j : ι₂) : 0 ≤ d j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_sum : ∑ j : ι₂, d j ≤ F ^ 2 := by dsimp only [d]; rw [Finset.sum_comm]; exact hBF
  have hC_cs (j l : ι₂) : ‖C j l‖ ^ 2 ≤ σ ^ 4 * (d j * d l) := by
    by_cases hjl : j = l
    · simp only [C, hjl, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (mul_nonneg (hd_nn l) (hd_nn l))
    · simp only [C, hjl, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg σ), mul_pow]
      have hcs : ‖∑ i : ι₁, star (B i j) * B i l‖ ^ 2 ≤ d j * d l :=
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
          rw [norm_mul, norm_star])) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)
  have h4 : 0 ≤ σ ^ 4 := by positivity
  refine ⟨?_, fun j ↦ ?_, fun l ↦ ?_, fun j l ↦ ?_⟩
  · exact ((Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hC_cs j l).trans_eq
      (by simp_rw [← Finset.mul_sum, ← Finset.sum_mul])).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul hd_sum hd_sum (Finset.sum_nonneg fun _ _ ↦ hd_nn _) (sq_nonneg F)) h4).trans_eq
      (by ring)
  · exact ((Finset.sum_le_sum fun l _ ↦ hC_cs j l).trans_eq
      (by simp_rw [← Finset.mul_sum])).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul (show d j ≤ R₂ ^ 2 from hBR₂ j) hd_sum
        (Finset.sum_nonneg fun _ _ ↦ hd_nn _) (sq_nonneg R₂)) h4).trans_eq (by ring)
  · exact ((Finset.sum_le_sum fun j _ ↦ hC_cs j l).trans_eq
      (by simp_rw [← Finset.mul_sum, ← Finset.sum_mul])).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul hd_sum (show d l ≤ R₂ ^ 2 from hBR₂ l) (hd_nn l) (sq_nonneg F)) h4).trans_eq
      (by ring)
  · have hsq : ‖C j l‖ ^ 2 ≤ (σ ^ 2 * R₂ ^ 2) ^ 2 :=
      (hC_cs j l).trans <| (mul_le_mul_of_nonneg_left
        (mul_le_mul (show d j ≤ R₂ ^ 2 from hBR₂ j) (show d l ≤ R₂ ^ 2 from hBR₂ l)
          (hd_nn l) (sq_nonneg R₂)) h4).trans_eq (by ring)
    nlinarith [norm_nonneg (C j l), mul_nonneg (sq_nonneg σ) (sq_nonneg R₂)]

private lemma sum_norm_linear_sq_decomp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B : ι₁ → ι₂ → ℂ) (σ : ℝ) (y : ι₂ → ℂ) :
    σ ^ 2 * ∑ i : ι₁, ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2 =
      σ ^ 2 * ∑ j : ι₂, (∑ i : ι₁, ‖B i j‖ ^ 2) * ‖y j‖ ^ 2 +
        (∑ j : ι₂, ∑ l : ι₂, (if j = l then (0 : ℂ) else
          ((σ ^ 2 : ℝ) : ℂ) * ∑ i : ι₁, star (B i j) * B i l) * y j * star (y l)).re := by
  have ha_sq (i : ι₁) : ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2 =
      ∑ j : ι₂, ∑ l : ι₂, (star (B i j) * B i l * y j * star (y l)).re := by
    rw [← show (star (∑ j : ι₂, B i j * star (y j)) * (∑ l : ι₂, B i l * star (y l))).re =
        ‖∑ j : ι₂, B i j * star (y j)‖ ^ 2 by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re],
      star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul', star_star]; simp only [Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  simp_rw [ha_sq]; rw [Finset.sum_comm]
  rw [show ∑ j : ι₂, ∑ i : ι₁, ∑ l : ι₂, (star (B i j) * B i l * y j * star (y l)).re =
      ∑ j : ι₂, ∑ l : ι₂, ((∑ i : ι₁, star (B i j) * B i l) * y j * star (y l)).re from
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Complex.re_sum, Finset.sum_mul, Finset.sum_mul],
    Finset.mul_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [↓reduceIte, zero_mul, Complex.zero_re, zero_add]; congr 1
  · have hd : ∑ i : ι₁, star (B i j) * B i j = ((∑ i : ι₁, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hd, mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [(Finset.mem_erase.mp hl).1.symm, ↓reduceIte, mul_assoc, Complex.re_ofReal_mul]

private lemma bipartite_quad_step_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ν₁ : ι₁ → Measure ℂ} {ν₂ : ι₂ → Measure ℂ} [∀ i, IsProbabilityMeasure (ν₁ i)]
    [∀ j, IsProbabilityMeasure (ν₂ j)] {b σ F R₁ R₂ M_B : ℝ}
    (h₁z : ∀ i, ∫ z, z ∂(ν₁ i) = 0) (h₂z : ∀ j, ∫ z, z ∂(ν₂ j) = 0) (hb : 0 ≤ b)
    (h₁b : ∀ i, ∀ᵐ z ∂(ν₁ i), ‖z‖ ≤ b) (h₂b : ∀ j, ∀ᵐ z ∂(ν₂ j), ‖z‖ ≤ b) (hσ : 0 ≤ σ)
    (h₁v : ∀ i, ∫ z, ‖z‖ ^ 2 ∂(ν₁ i) ≤ σ ^ 2) (h₂v : ∀ j, ∫ z, ‖z‖ ^ 2 ∂(ν₂ j) ≤ σ ^ 2)
    {B : ι₁ → ι₂ → ℂ} (hF : 0 ≤ F) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hM : 0 ≤ M_B)
    (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) (hBR₁ : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ R₁ ^ 2)
    (hBR₂ : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) (hBM : ∀ i j, ‖B i j‖ ≤ M_B) {r : ℕ} (hr : 1 ≤ r)
    (hIH : ∀ (C : ι₂ → ι₂ → ℂ) (FC RC₁ RC₂ MC : ℝ), (∀ j, C j j = 0) →
      0 ≤ FC → 0 ≤ RC₁ → 0 ≤ RC₂ → 0 ≤ MC → (∑ j, ∑ l, ‖C j l‖ ^ 2 ≤ FC ^ 2) →
      (∀ j, ∑ l, ‖C j l‖ ^ 2 ≤ RC₁ ^ 2) → (∀ l, ∑ j, ‖C j l‖ ^ 2 ≤ RC₂ ^ 2) →
      (∀ j l, ‖C j l‖ ≤ MC) →
      ∫ y, ‖∑ j, ∑ l, C j l * y j * star (y l)‖ ^ (2 ^ r) ∂(Measure.pi ν₂) ≤
        (quadLdiConst r * quadLdiScale σ b FC RC₁ RC₂ MC) ^ (2 ^ r)) :
    ∫ y, (∫ u, ‖∑ i : ι₁, (∑ j : ι₂, B i j * star (y j)) * u i‖ ^ (2 ^ (r + 1)) ∂(Measure.pi ν₁))
      ∂(Measure.pi ν₂) ≤ (36 * (2 : ℝ) ^ r * (8 * (2 : ℝ) ^ r + quadLdiConst r) *
        quadLdiScale σ b F R₁ R₂ M_B) ^ (2 ^ (r + 1)) := by
  classical
  let m : ℕ := 2 ^ r; let a (i : ι₁) (y : ι₂ → ℂ) : ℂ := ∑ j : ι₂, B i j * star (y j)
  have hm_ge2 : 2 ≤ m := by simpa [m] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hr
  have hm_ge1 : 1 ≤ m := by omega
  rw [show 2 ^ (r + 1) = 2 * m by simp [m, pow_succ, mul_comm]]
  set Q := quadLdiScale σ b F R₁ R₂ M_B; have hQ_nn := quadLdiScale_nonneg hσ hb hF hR₁ hR₂ hM
  have hQ_def : Q = σ ^ 2 * F + σ * b * (R₁ + R₂) + b ^ 2 * M_B := rfl
  have h1 := mul_nonneg hσ hb; have h2 := mul_nonneg (sq_nonneg σ) hF
  have h3 := mul_nonneg (sq_nonneg b) hM
  have hQF : σ ^ 2 * F ≤ Q := by nlinarith
  have hQR₁ : σ * b * R₁ ≤ Q := by nlinarith
  have hQR₂ : σ * b * R₂ ≤ Q := by nlinarith
  have hQM : b ^ 2 * M_B ≤ Q := by nlinarith
  set K := (2 : ℝ) ^ m * rosenthalEvenConst m
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (rosenthalEvenConst_nonneg m)
  have ha_m (i : ι₁) : Measurable (a i) := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply j))
  have ha_b (i : ι₁) : ∀ᵐ y ∂(Measure.pi ν₂), ‖a i y‖ ≤ (Fintype.card ι₂ : ℝ) * (M_B * b) := by
    filter_upwards [ae_pi_norm_le h₂b] with y hy
    calc ‖∑ j : ι₂, B i j * star (y j)‖ ≤ ∑ j : ι₂, ‖B i j * star (y j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι₂, M_B * b := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_star]; exact mul_le_mul (hBM i j) (hy j) (norm_nonneg _) hM
      _ = (Fintype.card ι₂ : ℝ) * (M_B * b) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hint_a2m (i : ι₁) : Integrable (fun y ↦ ‖a i y‖ ^ (2 * m)) (Measure.pi ν₂) :=
    integrable_norm_pow_of_ae_norm_le _ (ha_m i) (ha_b i) (2 * m)
  have hint_T1 : Integrable (fun y ↦ (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m) (Measure.pi ν₂) := by
    have hnn (y : ι₂ → ℂ) : 0 ≤ σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine (integrable_norm_pow_of_ae_norm_le
      (σ ^ 2 * (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₂ : ℝ) * (M_B * b)) ^ 2)
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (ha_m i).norm.pow_const 2))
      ((ae_all_iff.mpr ha_b).mono fun y hy ↦ by
        change |σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2| ≤ _; rw [abs_of_nonneg (hnn y), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hy i) 2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])) (sq_nonneg _)) m).congr
      (Filter.Eventually.of_forall fun y ↦ by
        change ‖σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2‖ ^ m = _
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)])
  have hint_T2 : Integrable (fun y ↦ σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ‖a i y‖ ^ (2 * m))
      (Measure.pi ν₂) := (integrable_finsetSum _ fun i _ ↦ hint_a2m i).const_mul _
  have hTerm2 : σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ∫ y, ‖a i y‖ ^ (2 * m) ∂(Measure.pi ν₂) ≤
      2 * K * Q ^ (2 * m) := by
    have hexp : 2 * m = 2 + (2 * m - 2) := by omega
    have h1_i (i : ι₁) : (∑ j : ι₂, ‖B i j‖ ^ 2) ^ m ≤
        (∑ j : ι₂, ‖B i j‖ ^ 2) * R₁ ^ (2 * m - 2) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hBR₁ i) _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (by rw [← pow_mul, show 2 * (m - 1) = 2 * m - 2 by omega])
    have h1 : ∑ i : ι₁, (∑ j : ι₂, ‖B i j‖ ^ 2) ^ m ≤ F ^ 2 * R₁ ^ (2 * m - 2) :=
      ((Finset.sum_le_sum fun i _ ↦ h1_i i).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hBF (by positivity))
    have h2_ij (i : ι₁) (j : ι₂) : ‖B i j‖ ^ (2 * m) ≤ ‖B i j‖ ^ 2 * M_B ^ (2 * m - 2) := by
      conv_lhs => rw [hexp, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBM i j) _) (sq_nonneg _)
    have h2 : ∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ (2 * m) ≤ F ^ 2 * M_B ^ (2 * m - 2) :=
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2_ij i j).trans_eq
        (by simp_rw [← Finset.sum_mul])).trans (mul_le_mul_of_nonneg_right hBF (by positivity))
    have hs1 : σ ^ 2 * b ^ (2 * m - 2) * σ ^ (2 * m) * (F ^ 2 * R₁ ^ (2 * m - 2)) ≤
        Q ^ (2 * m) := by
      rw [show σ ^ 2 * b ^ (2 * m - 2) * σ ^ (2 * m) * (F ^ 2 * R₁ ^ (2 * m - 2)) =
          (σ ^ 2 * F) ^ 2 * (σ * b * R₁) ^ (2 * m - 2) by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul,
          show σ ^ (2 * m) = σ ^ 2 * σ ^ (2 * m - 2) by rw [← pow_add, ← hexp]]; ring]
      conv_rhs => rw [hexp, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hQF 2)
        (pow_le_pow_left₀ (by positivity) hQR₁ _) (by positivity) (by positivity)
    have hs2 : (σ ^ 2 * b ^ (2 * m - 2)) ^ 2 * (F ^ 2 * M_B ^ (2 * m - 2)) ≤ Q ^ (2 * m) := by
      rw [show (σ ^ 2 * b ^ (2 * m - 2)) ^ 2 * (F ^ 2 * M_B ^ (2 * m - 2)) =
          (σ ^ 2 * F) ^ 2 * (b ^ 2 * M_B) ^ (2 * m - 2) by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf]
      conv_rhs => rw [hexp, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hQF 2)
        (pow_le_pow_left₀ (by positivity) hQM _) (by positivity) (by positivity)
    calc σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ∫ y, ‖a i y‖ ^ (2 * m) ∂(Measure.pi ν₂)
        ≤ σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, K * (σ ^ (2 * m) * (∑ j : ι₂, ‖B i j‖ ^ 2) ^ m +
            σ ^ 2 * b ^ (2 * m - 2) * ∑ j : ι₂, ‖B i j‖ ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            pi_eval_comp_rosenthal (g := star) hb h₂b h₂v continuous_star.measurable norm_star
              (fun j ↦ by simp_rw [Complex.star_def]; rw [integral_conj, h₂z j, map_zero])
              hm_ge1 (fun j ↦ B i j)) (by positivity)
      _ = K * (σ ^ 2 * b ^ (2 * m - 2) * σ ^ (2 * m) * ∑ i : ι₁, (∑ j : ι₂, ‖B i j‖ ^ 2) ^ m +
            (σ ^ 2 * b ^ (2 * m - 2)) ^ 2 * ∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ (2 * m)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * K * Q ^ (2 * m) := (mul_le_mul_of_nonneg_left
          (add_le_add ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hs1)
            ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans hs2)) hK_nn).trans_eq (by ring)
  let d (j : ι₂) : ℝ := ∑ i : ι₁, ‖B i j‖ ^ 2
  have hd_nn (j : ι₂) : 0 ≤ d j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_sum : ∑ j : ι₂, d j ≤ F ^ 2 := by dsimp only [d]; rw [Finset.sum_comm]; exact hBF
  let C (j l : ι₂) : ℂ := if j = l then 0 else ((σ ^ 2 : ℝ) : ℂ) * ∑ i : ι₁, star (B i j) * B i l
  let P₁ : ℝ := σ ^ 2 * ∑ j : ι₂, d j * ∫ z, ‖z‖ ^ 2 ∂(ν₂ j)
  let P₂ (y : ι₂ → ℂ) : ℝ := ∑ j : ι₂, σ ^ 2 * d j * (‖y j‖ ^ 2 - ∫ z, ‖z‖ ^ 2 ∂(ν₂ j))
  let Q_C (y : ι₂ → ℂ) : ℂ := ∑ j : ι₂, ∑ l : ι₂, C j l * y j * star (y l)
  have hP₁_nn : 0 ≤ P₁ := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nn j) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hP₁_le : P₁ ^ m ≤ Q ^ (2 * m) := (pow_le_pow_left₀ hP₁_nn
    (((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (h₂v j) (hd_nn j)) (sq_nonneg _)).trans_eq
      (by rw [← Finset.sum_mul]; ring)).trans <|
      ((mul_le_mul_of_nonneg_left hd_sum (by positivity)).trans_eq
        (by ring : σ ^ 4 * F ^ 2 = (σ ^ 2 * F) ^ 2)).trans
        (pow_le_pow_left₀ (by positivity) hQF 2)) m).trans_eq (pow_mul Q 2 m).symm
  obtain ⟨hP₂_int, hP₂_le⟩ := bipartite_diag_rosenthal_le hb h₂b hσ h₂v hF hR₂ hQ_nn hQF hQR₂
    hd_nn hBR₂ hd_sum hr
  have hC_le : ∫ y, ‖Q_C y‖ ^ m ∂(Measure.pi ν₂) ≤ quadLdiConst r ^ m * Q ^ (2 * m) := by
    obtain ⟨hCF, hCR₁, hCR₂, hCM⟩ := gram_offdiag_bounds (σ := σ) B hBF hBR₂
    have hQC_le : quadLdiScale σ b (σ ^ 2 * F ^ 2) (σ ^ 2 * R₂ * F) (σ ^ 2 * R₂ * F)
        (σ ^ 2 * R₂ ^ 2) ≤ Q ^ 2 :=
      (by rw [quadLdiScale_def]; ring : quadLdiScale σ b _ _ _ _ = (σ ^ 2 * F + σ * b * R₂) ^ 2
        ).le.trans (pow_le_pow_left₀ (by positivity)
          (by nlinarith [mul_nonneg hσ hb, mul_nonneg (sq_nonneg b) hM]) 2)
    exact ((hIH C _ _ _ _ (fun j ↦ by simp [C]) (by positivity) (by positivity) (by positivity)
      (by positivity) hCF hCR₁ hCR₂ hCM).trans (pow_le_pow_left₀ (mul_nonneg (quadLdiConst_pos r).le
      (quadLdiScale_nonneg hσ hb (by positivity) (by positivity) (by positivity) (by positivity)))
      (mul_le_mul_of_nonneg_left hQC_le (quadLdiConst_pos r).le) m)).trans_eq
      (by rw [mul_pow, ← pow_mul])
  have hTerm1 : ∫ y, (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m ∂(Measure.pi ν₂) ≤
      3 ^ m * (1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m) * Q ^ (2 * m) := by
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨2 ^ (r - 1), by
      dsimp only [m]; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]⟩
    have hQC_int : Integrable (fun y ↦ ‖Q_C y‖ ^ m) (Measure.pi ν₂) :=
      integrable_quad_sum Finset.univ Finset.univ C (fun j ↦ measurable_pi_apply j)
        (fun l ↦ measurable_pi_apply l) ((ae_pi_norm_le h₂b).mono fun _ h j _ ↦ h j)
        ((ae_pi_norm_le h₂b).mono fun _ h j _ ↦ h j) m
    have hP12_int : Integrable (fun y ↦ P₁ ^ m + (P₂ y) ^ m) (Measure.pi ν₂) :=
      (integrable_const _).add hP₂_int
    have hpw (y : ι₂ → ℂ) : (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m ≤
        3 ^ m * (P₁ ^ m + (P₂ y) ^ m + ‖Q_C y‖ ^ m) := by
      have hP12 : P₁ + P₂ y = σ ^ 2 * ∑ j : ι₂, d j * ‖y j‖ ^ 2 := by
        simp only [P₁, P₂, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hle : σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2 ≤ P₁ + |P₂ y| + ‖Q_C y‖ := by
        have hd := sum_norm_linear_sq_decomp B σ y
        linarith [le_abs_self (P₂ y), (le_abs_self (Q_C y).re).trans (Complex.abs_re_le_norm _)]
      exact ((pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hle m).trans
        (add_three_pow_le hP₁_nn (abs_nonneg _) (norm_nonneg _) m)).trans_eq
        (by rw [hk, abs_pow_two_mul_eq])
    calc ∫ y, (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m ∂(Measure.pi ν₂)
        ≤ ∫ y, 3 ^ m * (P₁ ^ m + (P₂ y) ^ m + ‖Q_C y‖ ^ m) ∂(Measure.pi ν₂) :=
          integral_mono hint_T1 ((hP12_int.add hQC_int).const_mul _) hpw
      _ = 3 ^ m * (P₁ ^ m + ∫ y, (P₂ y) ^ m ∂(Measure.pi ν₂) +
            ∫ y, ‖Q_C y‖ ^ m ∂(Measure.pi ν₂)) := by
          rw [integral_const_mul, integral_add hP12_int hQC_int,
            integral_add (integrable_const _) hP₂_int, integral_const, probReal_univ, smul_eq_mul,
            one_mul]
      _ ≤ 3 ^ m * (1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m) * Q ^ (2 * m) := by
          have : P₁ ^ m + ∫ y, (P₂ y) ^ m ∂(Measure.pi ν₂) + ∫ y, ‖Q_C y‖ ^ m ∂(Measure.pi ν₂) ≤
              (1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m) * Q ^ (2 * m) := by linarith
          exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  set A := 8 * (m : ℝ) + quadLdiConst r; have hCr := one_le_quadLdiConst r
  have h8m_nn : (0 : ℝ) ≤ 8 * (m : ℝ) := by positivity
  have hT1_c : 3 ^ m * (1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m) ≤ (9 * A) ^ (2 * m) := by
    have h1 : 1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m ≤ 3 * A ^ m := by
      linarith [one_le_pow₀ (n := m) (by linarith : 1 ≤ A),
        pow_le_pow_left₀ h8m_nn (by linarith : 8 * (m : ℝ) ≤ A) m,
        pow_le_pow_left₀ (quadLdiConst_pos r).le (by linarith : quadLdiConst r ≤ A) m]
    calc 3 ^ m * (1 + (8 * (m : ℝ)) ^ m + quadLdiConst r ^ m) ≤ 3 ^ (m + 1) * A ^ m := by
          rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 3 ^ m by positivity]
      _ ≤ 3 ^ (2 * m) * A ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = (9 * A) ^ m := by rw [pow_mul, mul_pow]; norm_num
      _ ≤ (9 * A) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2K : 2 * K ≤ (4 * (m : ℝ)) ^ (2 * m) := by
    rw [show K = (2 : ℝ) ^ m * rosenthalEvenConst m from rfl, rosenthalEvenConst_def,
      Nat.cast_mul, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (by rw [pow_succ]; ring : 2 * ((2 : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m)) =
      (2 : ℝ) ^ (m + 1) * (2 * (m : ℝ)) ^ (2 * m)).le.trans <|
      (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by rw [← mul_pow]; ring_nf)
  have hT2_c : 2 * K ≤ (9 * A) ^ (2 * m) := h2K.trans <| pow_le_pow_left₀ (by positivity)
    (by linarith) _
  have hm_c : (m : ℝ) = (2 : ℝ) ^ r := by simp [m]
  calc _ ≤ ∫ y, K * ((σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m +
          σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ‖a i y‖ ^ (2 * m)) ∂(Measure.pi ν₂) :=
        integral_mono (integrable_bipartite_prod ν₁ ν₂ h₁b h₂b B (2 * m)).integral_prod_right
          ((hint_T1.add hint_T2).const_mul K) fun y ↦ by
            have h := pi_eval_comp_rosenthal (g := id) hb h₁b h₁v measurable_id (fun _ ↦ rfl) h₁z
              hm_ge1 (fun i ↦ a i y)
            dsimp only [id] at h; rwa [mul_pow, ← pow_mul]
    _ = K * (∫ y, (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m ∂(Measure.pi ν₂) +
          σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ∫ y, ‖a i y‖ ^ (2 * m) ∂(Measure.pi ν₂)) := by
        rw [integral_const_mul, integral_add hint_T1 hint_T2, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ hint_a2m i]
    _ ≤ (2 * K) * (9 * A) ^ (2 * m) * Q ^ (2 * m) := by
        have hsum : ∫ y, (σ ^ 2 * ∑ i : ι₁, ‖a i y‖ ^ 2) ^ m ∂(Measure.pi ν₂) +
            σ ^ 2 * b ^ (2 * m - 2) * ∑ i : ι₁, ∫ y, ‖a i y‖ ^ (2 * m) ∂(Measure.pi ν₂) ≤
            2 * (9 * A) ^ (2 * m) * Q ^ (2 * m) := by
          have := add_le_add (mul_le_mul_of_nonneg_right hT1_c (pow_nonneg hQ_nn (2 * m)))
            (mul_le_mul_of_nonneg_right hT2_c (pow_nonneg hQ_nn (2 * m)))
          linarith [hTerm1, hTerm2]
        exact (mul_le_mul_of_nonneg_left hsum hK_nn).trans_eq (by ring)
    _ ≤ (4 * (m : ℝ)) ^ (2 * m) * (9 * A) ^ (2 * m) * Q ^ (2 * m) := by gcongr
    _ = (36 * (2 : ℝ) ^ r * (8 * (2 : ℝ) ^ r + quadLdiConst r) * Q) ^ (2 * m) := by
        rw [← mul_pow, ← mul_pow, hm_c]; congr 1; dsimp only [A]; rw [hm_c]; ring

/-- **Off-diagonal Quadratic LDI** on `Measure.pi ν` at dyadic even orders `2 ^ r` (`r ≥ 1`). -/
theorem quadratic_ldi_pow_two_pow :
    ∀ {r : ℕ}, 1 ≤ r →
    ∀ {ι : Type*} [Fintype ι] {ν : ι → Measure ℂ} [∀ i, IsProbabilityMeasure (ν i)]
      {b σ F R₁ R₂ M_B : ℝ}, (∀ i, ∫ z, z ∂(ν i) = 0) → 0 ≤ b → (∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ b) →
      0 ≤ σ → (∀ i, ∫ z, ‖z‖ ^ 2 ∂(ν i) ≤ σ ^ 2) → ∀ {B : ι → ι → ℂ}, (∀ i, B i i = 0) →
      0 ≤ F → 0 ≤ R₁ → 0 ≤ R₂ → 0 ≤ M_B → (∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) →
      (∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ R₁ ^ 2) → (∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) →
      (∀ i j, ‖B i j‖ ≤ M_B) →
      ∫ x, ‖∑ i, ∑ j, B i j * x i * star (x j)‖ ^ (2 ^ r) ∂(Measure.pi ν) ≤
        (quadLdiConst r * quadLdiScale σ b F R₁ R₂ M_B) ^ (2 ^ r) := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    intro ι _ ν _ b σ F R₁ R₂ M_B hν_z hb hν_b hσ hν_v B hBd hF hR₁ hR₂ hM hBF hBR₁ hBR₂ hBM
    classical
    let k := 2 ^ (r + 1)
    have hdec (x : ι → ℂ) : ‖∑ i, ∑ j, B i j * x i * star (x j)‖ ^ k ≤
        4 ^ k * ((Fintype.card (Finset ι) : ℝ)⁻¹ *
          ∑ I : Finset ι, ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)‖ ^ k) := by
      have h2 : ∑ i, ∑ j, B i j * x i * star (x j) =
          (4 : ℂ) * ((((Fintype.card (Finset ι) : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ I : Finset ι, ∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)) := by
        rw [sum_offDiag_eq_decoupled (fun i j ↦ B i j * x i * star (x j)) (fun i ↦ by simp [hBd i]),
          show (Fintype.card (Finset ι) : ℝ) = (2 : ℝ) ^ Fintype.card ι by
            simp [Fintype.card_finset], ← mul_assoc]
        congr 1; rw [div_eq_mul_inv]; push_cast; rfl
      rw [h2, norm_mul, mul_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_avg_sum_pow_le _ k) (by positivity)
    have hint_s (s t : Finset ι) : Integrable
        (fun x : ι → ℂ ↦ ‖∑ i ∈ s, ∑ j ∈ t, B i j * x i * star (x j)‖ ^ k) (Measure.pi ν) :=
      integrable_quad_sum s t B (fun i ↦ measurable_pi_apply i) (fun j ↦ measurable_pi_apply j)
        ((ae_pi_norm_le hν_b).mono fun _ h i _ ↦ h i)
        ((ae_pi_norm_le hν_b).mono fun _ h j _ ↦ h j) k
    have havg (M_bip : ℝ) (hM_bip : ∀ I : Finset ι,
        ∫ x, ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)‖ ^ k ∂(Measure.pi ν) ≤ M_bip) :
        ∫ x, ‖∑ i, ∑ j, B i j * x i * star (x j)‖ ^ k ∂(Measure.pi ν) ≤ 4 ^ k * M_bip := by
      have hc : (0 : ℝ) < Fintype.card (Finset ι) := Nat.cast_pos.mpr Fintype.card_pos
      calc _ ≤ ∫ x, 4 ^ k * ((Fintype.card (Finset ι) : ℝ)⁻¹ *
              ∑ I : Finset ι, ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)‖ ^ k) ∂(Measure.pi ν) :=
            integral_mono (hint_s Finset.univ Finset.univ)
              (((integrable_finsetSum _ fun I _ ↦ hint_s I Iᶜ).const_mul _).const_mul _) hdec
        _ = 4 ^ k * ((Fintype.card (Finset ι) : ℝ)⁻¹ * ∑ I : Finset ι,
              ∫ x, ‖∑ i ∈ I, ∑ j ∈ Iᶜ, B i j * x i * star (x j)‖ ^ k ∂(Measure.pi ν)) := by
            rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun I _ ↦ hint_s I Iᶜ]
        _ ≤ 4 ^ k * M_bip := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun I _ ↦ hM_bip I) (inv_nonneg.mpr hc.le)) (by positivity)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne'])
    have hsub_c (I : Finset ι) {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
        ∑ j : {j : ι // j ∉ I}, f j.val ≤ ∑ j : ι, f j := by
      rw [show ∑ j : {j : ι // j ∉ I}, f j.val = ∑ j ∈ Iᶜ, f j from
        Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_compl.mpr j.property)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_compl.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hf j)
    have hsub_I (I : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
        ∑ i : {i : ι // i ∈ I}, f i.val ≤ ∑ i : ι, f i := by
      rw [Finset.sum_coe_sort I]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hf i)
    have hBF_sub (I : Finset ι) :
        ∑ i : {i : ι // i ∈ I}, ∑ j : {j : ι // j ∉ I}, ‖B i.val j.val‖ ^ 2 ≤ F ^ 2 :=
      ((Finset.sum_le_sum fun i _ ↦ hsub_c I (fun j ↦ sq_nonneg ‖B i.val j‖)).trans
        (hsub_I I (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans hBF
    rcases r with _ | r'
    · refine (havg ((16 * quadLdiScale σ b F R₁ R₂ M_B) ^ 2) fun I ↦ ?_).trans_eq
        (by dsimp only [k]; rw [zero_add, pow_one, ← mul_pow, quadLdiConst_one]; ring)
      dsimp only [k]; rw [zero_add, pow_one, integral_bipartite_quad_eq ν hν_b B I 2]
      refine (bipartite_quad_sq_le (fun i ↦ hν_z i.val) (fun j ↦ hν_z j.val) hb (fun i ↦ hν_b i.val)
        (fun j ↦ hν_b j.val) (fun i ↦ hν_v i.val) (fun j ↦ hν_v j.val) (hBF_sub I)).trans ?_
      have hQF : σ ^ 2 * F ≤ quadLdiScale σ b F R₁ R₂ M_B := by
        rw [quadLdiScale_def]; nlinarith [mul_nonneg hσ hb, mul_nonneg (sq_nonneg b) hM]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · have hr' : 1 ≤ r' + 1 := by omega
      refine (havg ((36 * (2 : ℝ) ^ (r' + 1) * (8 * (2 : ℝ) ^ (r' + 1) + quadLdiConst (r' + 1)) *
        quadLdiScale σ b F R₁ R₂ M_B) ^ k) fun I ↦ ?_).trans_eq ?_
      · rw [integral_bipartite_quad_eq ν hν_b B I k]
        exact bipartite_quad_step_le (fun i ↦ hν_z i.val) (fun j ↦ hν_z j.val) hb
            (fun i ↦ hν_b i.val)
          (fun j ↦ hν_b j.val) hσ (fun i ↦ hν_v i.val) (fun j ↦ hν_v j.val) hF hR₁ hR₂ hM
              (hBF_sub I)
          (fun i ↦ (hsub_c I (fun j ↦ sq_nonneg ‖B i.val j‖)).trans (hBR₁ i.val))
          (fun j ↦ (hsub_I I (fun i ↦ sq_nonneg ‖B i j.val‖)).trans (hBR₂ j.val))
          (fun i j ↦ hBM i.val j.val) hr' fun C FC RC₁ RC₂ MC hCd hFC hRC₁ hRC₂ hMC hCF hCR₁ hCR₂
              hCM ↦
            ih hr' (fun j ↦ hν_z j.val) hb (fun j ↦ hν_b j.val) hσ (fun j ↦ hν_v j.val)
              hCd hFC hRC₁ hRC₂ hMC hCF hCR₁ hCR₂ hCM
      · rw [← mul_pow, quadLdiConst_succ_succ]; congr 1; ring

/-- **Off-diagonal Quadratic LDI** for `iIndepFun` complex random variables on `(Ω, P)`. -/
theorem quadratic_ldi_pow_two_pow_iIndepFun {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {b σ F R₁ R₂ M_B : ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b) (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b)
    (hσ : 0 ≤ σ) (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2) {B : ι → ι → ℂ}
    (hB_diag : ∀ i, B i i = 0) (hF : 0 ≤ F) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hM : 0 ≤ M_B)
    (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) (hBR₁ : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ R₁ ^ 2)
    (hBR₂ : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) (hBM : ∀ i j, ‖B i j‖ ≤ M_B) {r : ℕ} (hr : 1 ≤ r) :
    ∫ ω, ‖∑ i, ∑ j, B i j * X i ω * star (X j ω)‖ ^ (2 ^ r) ∂P ≤
      (quadLdiConst r * quadLdiScale σ b F R₁ R₂ M_B) ^ (2 ^ r) := by
  let ν : ι → Measure ℂ := fun i ↦ P.map (X i)
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep
  have hQ_m : Measurable (fun x : ι → ℂ ↦ ‖∑ i, ∑ j, B i j * x i * star (x j)‖ ^ (2 ^ r)) :=
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_const.mul (measurable_pi_apply i)).mul
        (continuous_star.measurable.comp (measurable_pi_apply j))).norm).pow_const _
  rw [show ∫ ω, ‖∑ i, ∑ j, B i j * X i ω * star (X j ω)‖ ^ (2 ^ r) ∂P =
      ∫ x, ‖∑ i, ∑ j, B i j * x i * star (x j)‖ ^ (2 ^ r) ∂(Measure.pi ν) by
    rw [← hpi, integral_map (Measurable.of_eval hX_meas).aemeasurable hQ_m.aestronglyMeasurable]]
  refine quadratic_ldi_pow_two_pow (ν := ν) hr (fun i ↦ ?_) hb (fun i ↦ ?_) hσ (fun i ↦ ?_)
    hB_diag hF hR₁ hR₂ hM hBF hBR₁ hBR₂ hBM
  · change ∫ z, id z ∂(P.map (X i)) = 0
    rw [integral_map (hX_meas i).aemeasurable aestronglyMeasurable_id]; exact hX_zero i
  · exact (ae_map_iff (hX_meas i).aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mpr (hX_bdd i)
  · rw [integral_map (hX_meas i).aemeasurable
      (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]; exact hX_var i

/-- Markov tail bound for off-diagonal quadratic forms on `Measure.pi ν`. -/
theorem prob_quad_pi_gt_le {ι : Type*} [Fintype ι] {ν : ι → Measure ℂ}
    [∀ i, IsProbabilityMeasure (ν i)] {b σ F R₁ R₂ M_B t : ℝ} (hν_zero : ∀ i, ∫ z, z ∂(ν i) = 0)
    (hb : 0 ≤ b) (hν_bdd : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ b) (hσ : 0 ≤ σ)
    (hν_var : ∀ i, ∫ z, ‖z‖ ^ 2 ∂(ν i) ≤ σ ^ 2) {B : ι → ι → ℂ} (hB_diag : ∀ i, B i i = 0)
    (hF : 0 ≤ F) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hM : 0 ≤ M_B)
    (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) (hBR₁ : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ R₁ ^ 2)
    (hBR₂ : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) (hBM : ∀ i j, ‖B i j‖ ≤ M_B)
    {r : ℕ} (hr : 1 ≤ r) (ht : 0 < t) :
    (Measure.pi ν).real {x | t < ‖∑ i, ∑ j, B i j * x i * star (x j)‖} ≤
      (quadLdiConst r * quadLdiScale σ b F R₁ R₂ M_B / t) ^ (2 ^ r) :=
  prob_norm_gt_le_of_integral_pow ht
    (integrable_quad_sum Finset.univ Finset.univ B (fun i ↦ measurable_pi_apply i)
      (fun j ↦ measurable_pi_apply j) ((ae_pi_norm_le hν_bdd).mono fun _ h i _ ↦ h i)
      ((ae_pi_norm_le hν_bdd).mono fun _ h j _ ↦ h j) (2 ^ r))
    (quadratic_ldi_pow_two_pow hr hν_zero hb hν_bdd hσ hν_var hB_diag hF hR₁ hR₂ hM
      hBF hBR₁ hBR₂ hBM)

/-- Markov tail bound for off-diagonal quadratic forms of `iIndepFun` complex random variables. -/
theorem prob_quad_gt_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℂ} {b σ F R₁ R₂ M_B t : ℝ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_zero : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : 0 ≤ b)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ b) (hσ : 0 ≤ σ) (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {B : ι → ι → ℂ} (hB_diag : ∀ i, B i i = 0) (hF : 0 ≤ F) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hM : 0 ≤ M_B) (hBF : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ F ^ 2) (hBR₁ : ∀ i, ∑ j, ‖B i j‖ ^ 2 ≤ R₁ ^ 2)
    (hBR₂ : ∀ j, ∑ i, ‖B i j‖ ^ 2 ≤ R₂ ^ 2) (hBM : ∀ i j, ‖B i j‖ ≤ M_B)
    {r : ℕ} (hr : 1 ≤ r) (ht : 0 < t) :
    P.real {ω | t < ‖∑ i, ∑ j, B i j * X i ω * star (X j ω)‖} ≤
      (quadLdiConst r * quadLdiScale σ b F R₁ R₂ M_B / t) ^ (2 ^ r) :=
  prob_norm_gt_le_of_integral_pow ht
    (integrable_quad_sum Finset.univ Finset.univ B hX_meas hX_meas
      ((ae_all_iff.mpr hX_bdd).mono fun _ h i _ ↦ h i)
      ((ae_all_iff.mpr hX_bdd).mono fun _ h j _ ↦ h j) (2 ^ r))
    (quadratic_ldi_pow_two_pow_iIndepFun hX_indep hX_meas hX_zero hb hX_bdd hσ hX_var hB_diag
      hF hR₁ hR₂ hM hBF hBR₁ hBR₂ hBM hr)

/-! ### Part 2: Deterministic block-diagonal resolvent `M_B(z)` -/

private lemma semicircle_shift_eq_neg_inv {z : ℂ} (hz : 0 < z.im) :
    z + resolventTransform (semicircleReal 0 1) z =
      -(resolventTransform (semicircleReal 0 1) z)⁻¹ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := ((eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).mp rfl).2
  have hm0 : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hq
  apply mul_right_cancel₀ hm0; rw [neg_mul, inv_mul_cancel₀ hm0]; linear_combination hq

private lemma im_add_resolventTransform_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (z + resolventTransform (semicircleReal 0 1) z).im := by
  rw [Complex.add_im]
  exact add_pos hz ((eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).mp rfl).1

/-- In the upper half-plane, `‖m_sc(z)‖ < 1`. -/
theorem edge_norm_resolventTransform_semicircleReal_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im := ((eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).mp rfl).1
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have := congrArg Complex.im (semicircle_shift_eq_neg_inv hz)
    simp only [Complex.add_im, Complex.neg_im, Complex.inv_im, div_eq_mul_inv] at this; linarith
  have hpos : 0 < Complex.normSq m :=
    Complex.normSq_pos.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hlt : Complex.normSq m < 1 := by
    have h1 := mul_lt_mul_of_pos_left (show 1 < (Complex.normSq m)⁻¹ by nlinarith) hpos
    rwa [mul_one, mul_inv_cancel₀ hpos.ne'] at h1
  rw [Complex.normSq_eq_norm_sq] at hlt; nlinarith [norm_nonneg m]

/-- `1 < ‖z + m_sc(z)‖` for every `z` in the upper half-plane. -/
theorem one_lt_norm_add_resolventTransform {z : ℂ} (hz : 0 < z.im) :
    1 < ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  rw [semicircle_shift_eq_neg_inv hz, norm_neg, norm_inv]
  exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz),
    edge_norm_resolventTransform_semicircleReal_lt_one hz⟩

/-- First-quadrant real-part sandwich: `z.re / 2 ≤ (z + m_sc(z)).re ≤ z.re`. -/
theorem re_add_resolventTransform_bounds {z : ℂ} (hre : 0 ≤ z.re) (hz : 0 < z.im) :
    z.re / 2 ≤ (z + resolventTransform (semicircleReal 0 1) z).re ∧
      (z + resolventTransform (semicircleReal 0 1) z).re ≤ z.re := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hpos : 0 < Complex.normSq m :=
    Complex.normSq_pos.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hlt : Complex.normSq m < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [edge_norm_resolventTransform_semicircleReal_lt_one hz, norm_nonneg m]
  have hinv : 1 < (Complex.normSq m)⁻¹ := by
    have := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hpos)
    rwa [mul_inv_cancel₀ hpos.ne', one_mul] at this
  have hre_eq : (z + m).re = -m.re * (Complex.normSq m)⁻¹ := by
    simpa [Complex.inv_re, div_eq_mul_inv] using
      congrArg Complex.re (semicircle_shift_eq_neg_inv hz)
  have hz_re : z.re = -m.re * (1 + (Complex.normSq m)⁻¹) := by
    have : z.re + m.re = -m.re * (Complex.normSq m)⁻¹ := by simpa using hre_eq
    linarith
  have hm_re : m.re ≤ 0 := by nlinarith
  constructor <;> nlinarith

/-- Square-root edge regularity: `‖m_sc(z) + 1‖ ≤ √‖z - 2‖` for `0 < z.im`. -/
theorem norm_resolventTransform_add_one_le_sqrt {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z + 1‖ ≤ Real.sqrt ‖z - 2‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := ((eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).mp rfl).2
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hq
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖m + 1‖ ^ 2 = ‖(m + 1) ^ 2‖ := (norm_pow _ 2).symm
    _ = ‖z - 2‖ * ‖m‖ := by
        rw [show (m + 1) ^ 2 = (2 - z) * m by linear_combination hq, norm_mul, norm_sub_rev]
    _ ≤ ‖z - 2‖ := (mul_le_mul_of_nonneg_left
        (edge_norm_resolventTransform_semicircleReal_lt_one hz).le (norm_nonneg _)).trans_eq
        (mul_one _)

section BlockResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Deterministic block-diagonal resolvent `M_B(z) = (B - (z + m_sc(z)) • 1)⁻¹`. -/
def blockResolvent (B : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (B - (z + resolventTransform (semicircleReal 0 1) z) • (1 : Matrix n n ℂ))⁻¹

/-- Definitional expansion of `blockResolvent`. -/
theorem blockResolvent_def (B : Matrix n n ℂ) (z : ℂ) : blockResolvent B z =
    (B - (z + resolventTransform (semicircleReal 0 1) z) • (1 : Matrix n n ℂ))⁻¹ := by rfl

/-- For `B = 0`, `blockResolvent 0 z = m_sc(z) • 1`. -/
theorem blockResolvent_zero {z : ℂ} (hz : 0 < z.im) :
    blockResolvent (0 : Matrix n n ℂ) z = resolventTransform (semicircleReal 0 1) z • 1 := by
  rw [blockResolvent_def, zero_sub, semicircle_shift_eq_neg_inv hz, neg_smul, neg_neg]
  exact Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (resolventTransform_semicircleReal_ne_zero hz),
      one_smul])

/-- `B - (z + m_sc(z)) • 1` is invertible for every Hermitian `B` and `0 < z.im`. -/
theorem isUnit_sub_blockResolvent_shift {B : Matrix n n ℂ} (hB : B.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    IsUnit (B - (z + resolventTransform (semicircleReal 0 1) z) • (1 : Matrix n n ℂ)) :=
  hB.isUnit_sub_smul_one_of_im_ne_zero (im_add_resolventTransform_pos hz).ne'

private lemma abs_eigenvalue_le_l2_opNorm {B : Matrix n n ℂ} (hB : B.IsHermitian) (k : n) :
    |hB.eigenvalues k| ≤ ‖B‖ := by
  have hnorm : ‖B‖ = ‖fun j : n ↦ (hB.eigenvalues j : ℂ)‖ := by
    conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]; rfl
  rw [hnorm]; simpa [Complex.norm_real] using norm_le_pi_norm (fun j : n ↦ (hB.eigenvalues j : ℂ)) k

private lemma three_fourths_le_norm_eig_sub {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hB_n : ‖B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) (k : n) :
    (3 / 4 : ℝ) ≤ ‖(hB.eigenvalues k : ℂ) - (z + resolventTransform (semicircleReal 0 1) z)‖ := by
  have hlam : ‖(hB.eigenvalues k : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_eigenvalue_le_l2_opNorm hB k).trans hB_n
  have htri := norm_sub_norm_le (z + resolventTransform (semicircleReal 0 1) z)
    (hB.eigenvalues k : ℂ)
  rw [norm_sub_rev] at htri; linarith [one_lt_norm_add_resolventTransform hz]

/-- Uniform operator-norm bound `‖M_B(z)‖ ≤ 4 / 3` for Hermitian `B` with `‖B‖ ≤ 1 / 4`. -/
theorem l2_opNorm_blockResolvent_le {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 4)
    {z : ℂ} (hz : 0 < z.im) : ‖blockResolvent B z‖ ≤ 4 / 3 := by
  rw [blockResolvent_def, hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (hB.notMem_spectrum_of_im_ne_zero (im_add_resolventTransform_pos hz).ne'),
    Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal, RCLike.ofReal_eq_complex_ofReal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (three_fourths_le_norm_eig_sub hB hB_norm hz k)).trans_eq
      (by norm_num)

/-- Entrywise bound `‖M_B(z)_{ij}‖ ≤ 4 / 3`. -/
theorem norm_blockResolvent_apply_le {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 4)
    {z : ℂ} (hz : 0 < z.im) (i j : n) : ‖blockResolvent B z i j‖ ≤ 4 / 3 :=
  (Matrix.norm_apply_le_l2_opNorm (blockResolvent B z) i j).trans
    (l2_opNorm_blockResolvent_le hB hB_norm hz)

/-- Exact resolvent identity `M_B(z) - m_sc(z) • 1 = -(m_sc(z) • (M_B(z) * B))`. -/
theorem blockResolvent_sub_smul_one_eq {B : Matrix n n ℂ} (hB : B.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : blockResolvent B z - resolventTransform (semicircleReal 0 1) z • 1 =
      -(resolventTransform (semicircleReal 0 1) z • (blockResolvent B z * B)) := by
  set m := resolventTransform (semicircleReal 0 1) z; set w := z + m
  have hmul : blockResolvent B z * (B - w • (1 : Matrix n n ℂ)) = 1 := by
    rw [blockResolvent_def]; exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_blockResolvent_shift hB hz))
  have hmw : m * w = -1 := by
    rw [show w = -m⁻¹ from semicircle_shift_eq_neg_inv hz, mul_neg,
      mul_inv_cancel₀ (resolventTransform_semicircleReal_ne_zero hz)]
  have h2 := congrArg (m • ·) (show blockResolvent B z * B - w • blockResolvent B z = 1 by
    simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hmul)
  simp only [smul_sub, smul_smul, hmw, neg_one_smul, sub_neg_eq_add] at h2
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, add_comm, h2, sub_self])

/-- Operator-norm perturbation bound `‖M_B(z) - m_sc(z) • 1‖ ≤ (4 / 3) * ‖B‖`. -/
theorem l2_opNorm_blockResolvent_sub_le {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hB_norm : ‖B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) :
    ‖blockResolvent B z - resolventTransform (semicircleReal 0 1) z • 1‖ ≤ (4 / 3) * ‖B‖ := by
  rw [blockResolvent_sub_smul_one_eq hB hz, norm_neg, norm_smul]
  exact (mul_le_mul (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
    (norm_mul_le _ _) (norm_nonneg _) zero_le_one).trans <| by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (l2_opNorm_blockResolvent_le hB hB_norm hz) (norm_nonneg _)

private lemma blockResolvent_diag_formula {B : Matrix n n ℂ} (hB : B.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (i : n) :
    blockResolvent B z i i = ∑ k : n, ((‖(hB.eigenvectorUnitary : Matrix n n ℂ) i k‖ ^ 2 : ℝ) : ℂ) *
        ((hB.eigenvalues k : ℂ) - (z + resolventTransform (semicircleReal 0 1) z))⁻¹ ∧
      ∑ k : n, ‖(hB.eigenvectorUnitary : Matrix n n ℂ) i k‖ ^ 2 = 1 := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  set w : ℂ := z + resolventTransform (semicircleReal 0 1) z
  refine ⟨?_, ?_⟩
  · rw [blockResolvent_def, hB.inv_sub_smul_one_apply
      (hB.notMem_spectrum_of_im_ne_zero (im_add_resolventTransform_pos hz).ne')]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change U i k * ((hB.eigenvalues k : ℂ) - w)⁻¹ * star (U i k) = _
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  · have hUU : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
        Unitary.coe_mul_star_self hB.eigenvectorUnitary
    have hsum : ((∑ k : n, ‖U i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← show ∑ k : n, U i k * Uᴴ k i = 1 by
        rw [← Matrix.mul_apply, hUU, Matrix.one_apply_eq]]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast hsum

/-- Positivity and upper bound on the diagonal imaginary part of `M_B(z)`. -/
theorem im_blockResolvent_diag_pos_and_le {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hB_norm : ‖B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) (i : n) :
    0 < (blockResolvent B z i i).im ∧ (blockResolvent B z i i).im ≤
      4 * (resolventTransform (semicircleReal 0 1) z).im + 4 * z.im := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  set w : ℂ := z + resolventTransform (semicircleReal 0 1) z
  have hw_im := im_add_resolventTransform_pos hz
  obtain ⟨hdiag, hsum1⟩ := blockResolvent_diag_formula hB hz i
  have him_eq : (blockResolvent B z i i).im =
      ∑ k : n, ‖U i k‖ ^ 2 * (w.im / ‖(hB.eigenvalues k : ℂ) - w‖ ^ 2) := by
    rw [hdiag, Complex.im_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.sub_im,
      Complex.ofReal_im, zero_sub, neg_neg]
  rw [him_eq]; refine ⟨?_, ?_⟩
  · have hp (k : n) : 0 < w.im / ‖(hB.eigenvalues k : ℂ) - w‖ ^ 2 :=
      div_pos hw_im (pow_pos (lt_of_lt_of_le (by norm_num)
        (three_fourths_le_norm_eig_sub hB hB_norm hz k)) 2)
    by_contra hle; push Not at hle
    have hz_sum : ∑ k : n, ‖U i k‖ ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦
      (mul_eq_zero.mp (le_antisymm ((Finset.single_le_sum (fun j _ ↦ mul_nonneg (sq_nonneg _)
        (hp j).le) (Finset.mem_univ k)).trans hle)
        (mul_nonneg (sq_nonneg _) (hp k).le))).resolve_right (hp k).ne'
    linarith
  · calc _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * (4 * w.im) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (by
            have hlb := three_fourths_le_norm_eig_sub hB hB_norm hz k
            have hsq : (9 / 16 : ℝ) ≤ ‖(hB.eigenvalues k : ℂ) - w‖ ^ 2 := by nlinarith
            rw [div_le_iff₀ (by linarith)]; nlinarith) (sq_nonneg _)
      _ = 4 * (resolventTransform (semicircleReal 0 1) z).im + 4 * z.im := by
          rw [← Finset.sum_mul, hsum1, one_mul, show w.im = z.im +
            (resolventTransform (semicircleReal 0 1) z).im by simp [w]]; ring

/-- Diagonal real part bound `(M_B(z)_{ii}).re ≤ -(1 / 12)` on `1 ≤ z.re ≤ 3, 0 < z.im ≤ 1`,
`‖B‖ ≤ 1 / 8`. -/
theorem re_blockResolvent_diag_le {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 8)
    {z : ℂ} (hre1 : 1 ≤ z.re) (hre3 : z.re ≤ 3) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (i : n) :
    (blockResolvent B z i i).re ≤ -(1 / 12) := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  set w : ℂ := z + resolventTransform (semicircleReal 0 1) z
  obtain ⟨hw_lo, hw_hi⟩ := re_add_resolventTransform_bounds (by linarith) hz
  have hw_im_le : w.im ≤ 2 := by
    have hm_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 := (le_abs_self _).trans <|
      (Complex.abs_im_le_norm _).trans
        (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
    rw [Complex.add_im]; linarith
  have hw_im_pos := im_add_resolventTransform_pos hz
  obtain ⟨hdiag, hsum1⟩ := blockResolvent_diag_formula hB hz i
  rw [hdiag, Complex.re_sum]
  calc ∑ k : n, (((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹).re
      = ∑ k : n, ‖U i k‖ ^ 2 * ((hB.eigenvalues k - w.re) /
          ((hB.eigenvalues k - w.re) ^ 2 + w.im ^ 2)) := Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg, ← sq, ← sq]
    _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * (-(1 / 12)) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (by
          have hlam := abs_le.mp ((abs_eigenvalue_le_l2_opNorm hB k).trans hB_norm)
          set x := w.re - hB.eigenvalues k
          rw [div_le_iff₀ (by positivity : 0 < (hB.eigenvalues k - w.re) ^ 2 + w.im ^ 2),
            show hB.eigenvalues k - w.re = -x by dsimp only [x]; ring]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos
            (show (0 : ℝ) ≤ x - 3 / 8 by dsimp only [x]; linarith)
            (show x - 25 / 8 ≤ 0 by dsimp only [x]; linarith)]) (sq_nonneg _)
    _ = -(1 / 12) := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Sharp edge real part bound `(M_B(z)_{ii}).re ≤ -(1 / 2)` for `‖z - 2‖ ≤ 1 / 16`, `0 < z.im`,
`‖B‖ ≤ 1 / 8`. -/
theorem re_blockResolvent_diag_le_neg_half {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hB_norm : ‖B‖ ≤ 1 / 8) {z : ℂ} (hz : 0 < z.im) (hz2 : ‖z - 2‖ ≤ 1 / 16) (i : n) :
    (blockResolvent B z i i).re ≤ -(1 / 2) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm1 : ‖m + 1‖ ≤ 1 / 4 := (norm_resolventTransform_add_one_le_sqrt hz).trans <|
    (Real.sqrt_le_sqrt hz2).trans_eq (by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hdiff : ‖blockResolvent B z i i - m‖ ≤ 1 / 6 := by
    rw [show blockResolvent B z i i - m = (blockResolvent B z - m • 1) i i by simp]
    exact (Matrix.norm_apply_le_l2_opNorm _ i i).trans <|
      (l2_opNorm_blockResolvent_sub_le hB (by linarith) hz).trans (by linarith)
  have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hdiff)).2
  have hre_m := (abs_le.mp ((Complex.abs_re_le_norm _).trans hm1)).2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at hre_diff hre_m; linarith

/-- Averaged trace perturbation bound for `M_B(z)`. -/
theorem norm_avg_trace_blockResolvent_sub_le [Nonempty n] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hB_norm : ‖B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) :
    ‖(Fintype.card n : ℂ)⁻¹ * (blockResolvent B z).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ‖B i i‖ +
        2 * (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z; set w := z + m
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have htr_d (d : n → ℂ) : (U * Matrix.diagonal d * Uᴴ).trace = ∑ k : n, d k := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hcmul (d₁ d₂ : n → ℂ) : (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Uᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
  have h2nd : blockResolvent B z - m • 1 =
      -(m ^ 2 • B) + m ^ 2 • (blockResolvent B z * (B * B)) := by
    have h1 := blockResolvent_sub_smul_one_eq hB hz
    have hM : blockResolvent B z = m • 1 - m • (blockResolvent B z * B) :=
      (sub_eq_iff_eq_add.mp h1).trans (by abel)
    conv_lhs => rw [h1, hM]
    simp only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, sq, Matrix.mul_assoc]; abel
  have hB_s : B = U * Matrix.diagonal (fun k : n ↦ (hB.eigenvalues k : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hB.spectral_theorem
  have hM_s : blockResolvent B z =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, blockResolvent_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hB.notMem_spectrum_of_im_ne_zero (im_add_resolventTransform_pos hz).ne')
  have hBB_eq : B * B = U * Matrix.diagonal (fun k : n ↦ (hB.eigenvalues k : ℂ) ^ 2) * Uᴴ := by
    conv_lhs => rw [hB_s]
    rw [hcmul]; simp_rw [← sq]
  have hBB_tr : ∑ k : n, hB.eigenvalues k ^ 2 = ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
    have h2 : (B * B).trace = ((∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (B * B).trace = ∑ i : n, ∑ j : n, Bᴴ i j * B j i by
        simp only [Matrix.trace, Matrix.diag_apply, hB.eq, Matrix.mul_apply], Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hconj : star (B j i) = B i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq i) j
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow,
          ← hconj, norm_star]
    exact Complex.ofReal_injective (by
      rw [← h2, hBB_eq, htr_d]; simp [Complex.ofReal_sum, Complex.ofReal_pow])
  have hMBB_tr : ‖(blockResolvent B z * (B * B)).trace‖ ≤
      (4 / 3) * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
    rw [hM_s, hBB_eq, hcmul, htr_d]
    calc ‖∑ k : n, ((hB.eigenvalues k : ℂ) - w)⁻¹ * (hB.eigenvalues k : ℂ) ^ 2‖
        ≤ ∑ k : n, (4 / 3) * hB.eigenvalues k ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_inv]
            exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num)
              (three_fourths_le_norm_eig_sub hB hB_norm hz k)).trans_eq (by norm_num))
              (sq_nonneg _))
      _ = (4 / 3) * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by rw [← Finset.mul_sum, hBB_tr]
  rw [show (Fintype.card n : ℂ)⁻¹ * (blockResolvent B z).trace - m =
      (Fintype.card n : ℂ)⁻¹ * (blockResolvent B z - m • 1).trace by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_sub, mul_left_comm,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one],
    h2nd, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hm2 : ‖m ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    nlinarith [(edge_norm_resolventTransform_semicircleReal_lt_one hz).le, norm_nonneg m]
  have htr_le : ‖-(m ^ 2 * B.trace) + m ^ 2 * (blockResolvent B z * (B * B)).trace‖ ≤
      ∑ i : n, ‖B i i‖ + 2 * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
    have h1 : ‖-(m ^ 2 * B.trace) + m ^ 2 * (blockResolvent B z * (B * B)).trace‖ ≤
        1 * (∑ i : n, ‖B i i‖) + 1 * ((4 / 3) * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2) :=
      ((norm_add_le (-(m ^ 2 * B.trace)) _).trans_eq (by rw [norm_neg])).trans <| by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hm2 (norm_sum_le _ _) (norm_nonneg _) zero_le_one)
          (mul_le_mul hm2 hMBB_tr (norm_nonneg _) zero_le_one)
    linarith [show 0 ≤ ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 from
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  exact (mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma inv_block_tri (A : Matrix n n ℂ) (hA : IsUnit A) (C : Finset n)
    (hblock : ∀ a ∈ C, ∀ b ∉ C, A a b = 0) :
    A⁻¹.submatrix (Subtype.val : C → n) (Subtype.val : C → n) =
      (A.submatrix (Subtype.val : C → n) (Subtype.val : C → n))⁻¹ ∧
      ∀ a ∈ C, ∀ b ∉ C, A⁻¹ a b = 0 := by
  let A₁ : Matrix C C ℂ := A.submatrix Subtype.val Subtype.val
  let M₁ : Matrix C C ℂ := A⁻¹.submatrix Subtype.val Subtype.val
  have hAM : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hsum_r (i : C) (j : n) : ∑ k : C, A i.val k.val * A⁻¹ k.val j = (A * A⁻¹) i.val j := by
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl C,
      Finset.sum_coe_sort C (fun k ↦ A i.val k * A⁻¹ k j)]
    have hzero : ∑ k ∈ Cᶜ, A i.val k * A⁻¹ k j = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [hblock i.val i.property k (Finset.mem_compl.mp hk), zero_mul]
    rw [hzero, add_zero]
  have hA₁M₁ : A₁ * M₁ = 1 := by
    ext i j; change ∑ k : C, A i.val k.val * A⁻¹ k.val j.val = (1 : Matrix C C ℂ) i j
    rw [hsum_r i j.val, hAM]; simp [Matrix.one_apply]
  have hM₁_eq : M₁ = A₁⁻¹ := (Matrix.inv_eq_right_inv hA₁M₁).symm
  have hM₁A₁ : M₁ * A₁ = 1 := by
    rw [hM₁_eq]; exact Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr
      (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hA₁M₁, Matrix.det_one])))
  refine ⟨hM₁_eq, fun a ha b hb ↦ ?_⟩
  let v : C → ℂ := fun k ↦ A⁻¹ k.val b
  have hA₁v : A₁ *ᵥ v = 0 := by
    ext i; change ∑ k : C, A i.val k.val * A⁻¹ k.val b = 0
    have hne : i.val ≠ b := fun h ↦ hb (h ▸ i.property)
    rw [hsum_r i b, hAM, Matrix.one_apply_ne hne]
  exact congrFun (calc v = (M₁ * A₁) *ᵥ v := by rw [hM₁A₁, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hA₁v, Matrix.mulVec_zero]) ⟨a, ha⟩

/-- Block-diagonality preservation: if `B` vanishes off an equivalence relation `P`, then
`blockResolvent B z` vanishes off `P`. -/
theorem blockResolvent_apply_eq_zero_of_not_rel {P : n → n → Prop} (hP : Equivalence P)
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_blk : ∀ i j, ¬ P i j → B i j = 0) {z : ℂ}
    (hz : 0 < z.im) {i j : n} (hij : ¬ P i j) : blockResolvent B z i j = 0 := by
  set A := B - (z + resolventTransform (semicircleReal 0 1) z) • (1 : Matrix n n ℂ)
  let C : Finset n := @Finset.filter n (P i) (Classical.decPred (P i)) Finset.univ
  have hmem (x : n) : x ∈ C ↔ P i x := by simp [C]
  have hblock : ∀ a ∈ C, ∀ b ∉ C, A a b = 0 := fun a ha b hb ↦ by
    have hnot : ¬ P a b := fun hab ↦ (hmem b).not.mp hb (hP.trans ((hmem a).mp ha) hab)
    have hne : a ≠ b := fun h ↦ hnot (h ▸ hP.refl a)
    simp [A, hB_blk a b hnot, hne]
  exact (inv_block_tri A (isUnit_sub_blockResolvent_shift hB hz) C hblock).2 i
    ((hmem i).mpr (hP.refl i)) j ((hmem j).not.mpr hij)

/-- Principal block restriction: if `B` has no entries from `C` to `Cᶜ`, then the `C × C`
submatrix of `blockResolvent B z` equals `blockResolvent` of the `C × C` submatrix of `B`. -/
theorem blockResolvent_submatrix_eq {B : Matrix n n ℂ} (hB : B.IsHermitian) (C : Finset n)
    (hC : ∀ i ∈ C, ∀ j ∉ C, B i j = 0) {z : ℂ} (hz : 0 < z.im) :
    (blockResolvent B z).submatrix (Subtype.val : C → n) Subtype.val =
      blockResolvent (B.submatrix (Subtype.val : C → n) Subtype.val) z := by
  set w := z + resolventTransform (semicircleReal 0 1) z; set A := B - w • (1 : Matrix n n ℂ)
  have hblock : ∀ a ∈ C, ∀ b ∉ C, A a b = 0 := fun a ha b hb ↦ by
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha); simp [A, hC a ha b hb, hne]
  have hsub_eq : A.submatrix (Subtype.val : C → n) Subtype.val =
      B.submatrix (Subtype.val : C → n) Subtype.val - w • (1 : Matrix C C ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [A, hij, Subtype.val_injective.ne]
  rw [blockResolvent_def, blockResolvent_def]
  exact (inv_block_tri A (isUnit_sub_blockResolvent_shift hB hz) C hblock).1.trans
    (congrArg Inv.inv hsub_eq)

end BlockResolvent
end ProbabilityTheory
