module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Maurer's Convex Dominance Lemma and the Binomial Relative-Entropy MGF Bound

This module formalizes two foundational non-asymptotic tools in PAC-Bayes generalization theory:

1. **Maurer's convex dominance lemma** (Maurer, 2004): for any continuous convex functional
   `f : (Fin k → ℝ) → ℝ` on the unit hypercube `[0, 1]^k`, the expectation of `f` under a product
   of i.i.d. `[0, 1]`-supported probability distributions with mean `p` is bounded above by its
   expectation under i.i.d. Bernoulli(`p`) random variables.
2. **The Maurer–Germain binomial relative-entropy MGF bound**
   (Maurer, 2004; Germain et al., 2015): for every sample size `m ≥ 1` and parameter `r ∈ [0, 1]`,
   `𝔼_{K ~ Bin(m, r)}[exp(m · kl(K / m ‖ r))] ≤ 2 √m`,
   with equality at `m = 1` for `r ∈ (0, 1)`. Combining the two results yields the same `2 √m`
   exponential-moment bound for arbitrary i.i.d. `[0, 1]`-valued random variables.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.integral_mem_unitInterval_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_id_mem_unitInterval`: the mean of an a.e. `[0, 1]`-valued random
  variable lies in `[0, 1]`.
* `ProbabilityTheory.integral_convex_pi_le_bernoulli_pi`,
  `ProbabilityTheory.integral_convex_le_bernoulli_pi`,
  `ProbabilityTheory.integral_convex_pi_comp_le_bernoulli_pi`: Maurer's convex dominance lemma on
  product measures on `Fin k → ℝ`, general `iIndepFun` i.i.d. families, and pushforward products
  `s ↦ (g (s i))_i`.
* `ProbabilityTheory.map_boolToReal_pi_bernoulliMeasure`,
  `ProbabilityTheory.integral_pi_bernoulliMeasure_real_eq_bool`,
  `ProbabilityTheory.map_sum_pi_bernoulliMeasure_real`,
  `ProbabilityTheory.integral_sum_pi_bernoulliMeasure_real`: measure-theoretic bridges between
  `{0, 1}`-valued real Bernoulli products, `Bool`-valued Bernoulli products, and `binomial m p`.
* `ProbabilityTheory.binomial_klDiv_mgf_sum_le_two_sqrt`,
  `ProbabilityTheory.binomial_klDiv_mgf_le_two_sqrt`,
  `ProbabilityTheory.integral_exp_mul_binaryKL_pi_bernoulli_le_two_sqrt`: the Maurer–Germain
  `2 √m` binomial relative-entropy MGF bound in finite-sum, `binomial m r`, and Bernoulli-product
  forms.
* `ProbabilityTheory.integral_exp_mul_binaryKL_pi_le_two_sqrt`: Maurer's `2 √m` exponential-moment
  bound for general i.i.d. `[0, 1]`-valued random variables.
* `ProbabilityTheory.binomial_klDiv_mgf_one_eq_two`: sharpness witness at `m = 1`.

## References

* Matthias Frey, Jingge Zhu, Michael C. Gastpar, *Block-Sample MAC-Bayes Generalization Bounds*,
  arXiv:2602.12605 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Maurer's Convex Dominance Lemma -/

section ConvexDominance

/-- If a measurable function takes values in `[0, 1]` almost everywhere under a probability
measure, then its expectation belongs to `[0, 1]`. -/
theorem integral_mem_unitInterval_of_ae_mem_Icc {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} [IsProbabilityMeasure P] {g : Z → ℝ}
    (hg_meas : AEMeasurable g P) (hg_mem : ∀ᵐ z ∂P, g z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z, g z ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
  have h_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hg_mem] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  refine ⟨?_, ?_⟩
  · have h0 : ∫ _ : Z, (0 : ℝ) ∂P ≤ ∫ z, g z ∂P :=
      integral_mono_ae (integrable_const 0) h_int (hg_mem.mono fun _ hz ↦ hz.1)
    simpa using h0
  · have h1 : ∫ z, g z ∂P ≤ ∫ _ : Z, (1 : ℝ) ∂P :=
      integral_mono_ae h_int (integrable_const 1) (hg_mem.mono fun _ hz ↦ hz.2)
    simpa using h1

/-- The mean of a `[0, 1]`-supported Borel probability measure on `ℝ` belongs to `[0, 1]`. -/
theorem integral_id_mem_unitInterval {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, x ∂ν) ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_unitInterval_of_ae_mem_Icc aemeasurable_id h_mem

private lemma integrable_id_of_ae_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun x : ℝ ↦ x) ν := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [h_mem] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private lemma ae_mem_unitCube_pi {k : ℕ} {μ : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)]
    (h_mem : ∀ i, ∀ᵐ x ∂(μ i), x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(Measure.pi μ), x ∈ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  change ∀ᵐ x ∂(Measure.pi μ), ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
  rw [ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval μ i).quasiMeasurePreserving.ae (h_mem i)

private lemma ae_mem_Icc_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ x ∂(bernoulliMeasure (1 : ℝ) 0 p), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change bernoulliMeasure (1 : ℝ) 0 p (Set.Icc (0 : ℝ) 1)ᶜ = 0
  have h1 : bernoulliMeasure (1 : ℝ) 0 p (Set.Icc (0 : ℝ) 1) = 1 :=
    bernoulliMeasure_apply_of_mem_of_mem p measurableSet_Icc (by simp) (by simp)
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, h1, tsub_self]

private lemma isCompact_unitCube (k : ℕ) :
    IsCompact {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  simpa [Set.pi, Set.mem_univ] using
    isCompact_univ_pi (fun _ : Fin k ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))

private lemma convex_unitCube (k : ℕ) :
    Convex ℝ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  simpa [Set.pi, Set.mem_univ] using
    (convex_pi (𝕜 := ℝ) (s := Set.univ) fun (_ : Fin k) _ ↦ convex_Icc (0 : ℝ) 1)

private lemma aestronglyMeasurable_of_continuousOn_unitCube {k : ℕ}
    {μ : Measure (Fin k → ℝ)}
    (h_ae : ∀ᵐ x ∂μ, x ∈ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1})
    {f : (Fin k → ℝ) → ℝ}
    (hcont : ContinuousOn f {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
  exact hcont.aestronglyMeasurable (isCompact_unitCube k).isClosed.measurableSet

private lemma integrable_of_continuousOn_unitCube {k : ℕ}
    {μ : Measure (Fin k → ℝ)} [IsFiniteMeasure μ]
    (h_ae : ∀ᵐ x ∂μ, x ∈ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1})
    {f : (Fin k → ℝ) → ℝ}
    (hcont : ContinuousOn f {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := (isCompact_unitCube k).exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (aestronglyMeasurable_of_continuousOn_unitCube h_ae hcont) M ?_
  filter_upwards [h_ae] with x hx
  exact hM x hx

private lemma finCons_mem_unitCube {k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {y : Fin k → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin (k + 1), (Fin.cons t y : Fin (k + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using ht
  · intro j; simpa using hy j

private lemma finCons_convexCombo {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    (Fin.cons t y : Fin (k + 1) → ℝ) =
      (1 - t) • (Fin.cons (0 : ℝ) y : Fin (k + 1) → ℝ) +
        t • (Fin.cons (1 : ℝ) y : Fin (k + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp; ring

private lemma finCons_affine {k : ℕ} (c a b : ℝ) (hab : a + b = 1) (y₁ y₂ : Fin k → ℝ) :
    (Fin.cons c (a • y₁ + b • y₂) : Fin (k + 1) → ℝ) =
      a • (Fin.cons c y₁ : Fin (k + 1) → ℝ) + b • (Fin.cons c y₂ : Fin (k + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp; linear_combination c * hab.symm
  · intro j; simp

private lemma continuous_finCons {k : ℕ} (c : ℝ) :
    Continuous (fun y : Fin k → ℝ ↦ (Fin.cons c y : Fin (k + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · simpa using continuous_const
  · intro j; simpa using continuous_apply j

private lemma continuous_finCons_first {k : ℕ} (y : Fin k → ℝ) :
    Continuous (fun t : ℝ ↦ (Fin.cons t y : Fin (k + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero]; exact continuous_id
  · intro j; simpa using continuous_const

/-- **Maurer's convex dominance lemma on product measures**: for a Borel probability measure `ν`
supported on `[0, 1]` with mean `p`, the expectation of any continuous convex function on
`[0, 1]^k` under `ν^{⊗ k}` is at most its expectation under the `k`-fold product of
`Ber(1, 0, p)`. -/
theorem integral_convex_pi_le_bernoulli_pi {k : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin k → ℝ) → ℝ}
    (hconv : ConvexOn ℝ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} f)
    (hcont : ContinuousOn f {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦ ν) ≤
      ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦
        bernoulliMeasure (1 : ℝ) 0 ⟨∫ x, x ∂ν, integral_id_mem_unitInterval h_mem⟩) := by
  induction k with
  | zero =>
    have hconst : ∀ x : Fin 0 → ℝ, f x = f Fin.elim0 := fun x ↦ by
      congr 1; ext i; exact Fin.elim0 i
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    exact le_rfl
  | succ k ih =>
    set p : unitInterval := ⟨∫ x, x ∂ν, integral_id_mem_unitInterval h_mem⟩
    set β : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 p
    set μν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
    set μβ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ β
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have he_symm : ∀ (t : ℝ) (y : Fin k → ℝ), e.symm (t, y) = Fin.cons t y := by
      intro t y; ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmp_ν : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ ν) (ν.prod μν) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
    have hmp_β : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ β) (β.prod μβ) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) 0
    have hf_int_ν : Integrable f (Measure.pi fun _ : Fin (k + 1) ↦ ν) :=
      integrable_of_continuousOn_unitCube (ae_mem_unitCube_pi (fun _ ↦ h_mem)) hcont
    have hf_int_β : Integrable f (Measure.pi fun _ : Fin (k + 1) ↦ β) :=
      integrable_of_continuousOn_unitCube
        (ae_mem_unitCube_pi (fun _ ↦ ae_mem_Icc_bernoulliMeasure p)) hcont
    have h_int_prod_ν : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ f (e.symm z)) (ν.prod μν) :=
      (hmp_ν.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int_ν
    have h_int_prod_β : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ f (e.symm z)) (β.prod μβ) :=
      (hmp_β.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int_β
    have h_lhs : ∫ x : Fin (k + 1) → ℝ, f x ∂(Measure.pi fun _ : Fin (k + 1) ↦ ν) =
        ∫ y : Fin k → ℝ, (∫ t : ℝ, f (Fin.cons t y) ∂ν) ∂μν := by
      rw [← hmp_ν.symm.integral_comp', integral_prod_symm _ h_int_prod_ν]
      simp_rw [he_symm]
    have h_rhs : ∫ x : Fin (k + 1) → ℝ, f x ∂(Measure.pi fun _ : Fin (k + 1) ↦ β) =
        ∫ y : Fin k → ℝ, (∫ t : ℝ, f (Fin.cons t y) ∂β) ∂μβ := by
      rw [← hmp_β.symm.integral_comp', integral_prod_symm _ h_int_prod_β]
      simp_rw [he_symm]
    rw [h_lhs, h_rhs]
    let g : (Fin k → ℝ) → ℝ := fun y ↦
      (p : ℝ) * f (Fin.cons (1 : ℝ) y) + (1 - (p : ℝ)) * f (Fin.cons (0 : ℝ) y)
    have hg_eq : ∀ y : Fin k → ℝ, ∫ t : ℝ, f (Fin.cons t y) ∂β = g y := fun y ↦ by
      simp [g, β, integral_bernoulliMeasure, smul_eq_mul]
    simp_rw [hg_eq]
    have hg_conv : ConvexOn ℝ {y : Fin k → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} g := by
      refine ⟨convex_unitCube k, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      have h1 := hconv.2
        (finCons_mem_unitCube (t := 1) (by simp) hy₁)
        (finCons_mem_unitCube (t := 1) (by simp) hy₂) ha hb hab
      have h0 := hconv.2
        (finCons_mem_unitCube (t := 0) (by simp) hy₁)
        (finCons_mem_unitCube (t := 0) (by simp) hy₂) ha hb hab
      rw [← finCons_affine 1 a b hab y₁ y₂] at h1
      rw [← finCons_affine 0 a b hab y₁ y₂] at h0
      simp only [smul_eq_mul, g] at h1 h0 ⊢
      have hp0 : (0 : ℝ) ≤ p := p.property.1
      have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
      nlinarith
    have hg_cont : ContinuousOn g {y : Fin k → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} :=
      (continuousOn_const.mul
        (hcont.comp (continuous_finCons 1).continuousOn
          fun _ hy ↦ finCons_mem_unitCube (by simp) hy)).add
      (continuousOn_const.mul
        (hcont.comp (continuous_finCons 0).continuousOn
          fun _ hy ↦ finCons_mem_unitCube (by simp) hy))
    have h_step1 : ∫ y : Fin k → ℝ, (∫ t : ℝ, f (Fin.cons t y) ∂ν) ∂μν ≤
        ∫ y : Fin k → ℝ, g y ∂μν := by
      have h_int_left : Integrable (fun y : Fin k → ℝ ↦ ∫ t : ℝ, f (Fin.cons t y) ∂ν) μν := by
        simpa only [he_symm] using h_int_prod_ν.integral_prod_right
      have h_int_right : Integrable g μν :=
        integrable_of_continuousOn_unitCube (ae_mem_unitCube_pi (fun _ ↦ h_mem)) hg_cont
      refine integral_mono_ae h_int_left h_int_right ?_
      filter_upwards [ae_mem_unitCube_pi (fun _ ↦ h_mem)] with y hy
      have h_inner_cont : ContinuousOn (fun t : ℝ ↦ f (Fin.cons t y)) (Set.Icc (0 : ℝ) 1) :=
        hcont.comp (continuous_finCons_first y).continuousOn
          (fun _ ht ↦ finCons_mem_unitCube ht hy)
      have h_inner_int : Integrable (fun t : ℝ ↦ f (Fin.cons t y)) ν := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h_inner_cont
        refine Integrable.of_bound ?_ M (h_mem.mono fun t ht ↦ hM t ht)
        rw [← Measure.restrict_eq_self_of_ae_mem h_mem]
        exact h_inner_cont.aestronglyMeasurable measurableSet_Icc
      have hid := integrable_id_of_ae_mem_Icc h_mem
      have h_term0 : Integrable (fun t : ℝ ↦ (1 - t) * f (Fin.cons (0 : ℝ) y)) ν :=
        ((integrable_const (1 : ℝ)).sub hid).mul_const _
      have h_term1 : Integrable (fun t : ℝ ↦ t * f (Fin.cons (1 : ℝ) y)) ν :=
        hid.mul_const _
      have h_pt : ∀ᵐ t ∂ν, f (Fin.cons t y) ≤
          (1 - t) * f (Fin.cons (0 : ℝ) y) + t * f (Fin.cons (1 : ℝ) y) := by
        filter_upwards [h_mem] with t ht
        have hcv := hconv.2 (finCons_mem_unitCube (t := 0) (by simp) hy)
          (finCons_mem_unitCube (t := 1) (by simp) hy) (sub_nonneg.mpr ht.2) ht.1 (by ring)
        rw [← finCons_convexCombo t y] at hcv
        simpa [smul_eq_mul] using hcv
      calc ∫ t : ℝ, f (Fin.cons t y) ∂ν
          ≤ ∫ t : ℝ, ((1 - t) * f (Fin.cons (0 : ℝ) y) + t * f (Fin.cons (1 : ℝ) y)) ∂ν :=
            integral_mono_ae h_inner_int (h_term0.add h_term1) h_pt
        _ = g y := by
            rw [integral_add h_term0 h_term1, integral_mul_const, integral_mul_const,
              integral_sub (integrable_const (1 : ℝ)) hid, integral_const, probReal_univ,
              one_smul]
            simp only [g, p]; ring
    exact h_step1.trans (ih hg_conv hg_cont)

/-- **Maurer's convex dominance lemma for i.i.d. random variables**: if `X : Fin k → Ω → ℝ` are
independent and identically distributed with common `[0, 1]`-supported law `ν`, then for any
continuous convex `f` on `[0, 1]^k`, `𝔼[f(X₁, …, X_k)]` is at most the corresponding expectation
under i.i.d. `Ber(1, 0, 𝔼[ν])` variables. -/
theorem integral_convex_le_bernoulli_pi
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {X : Fin k → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hX_law : ∀ i, μ.map (X i) = ν)
    (h_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin k → ℝ) → ℝ}
    (hconv : ConvexOn ℝ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} f)
    (hcont : ContinuousOn f {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    ∫ ω, f (fun i ↦ X i ω) ∂μ ≤
      ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦
        bernoulliMeasure (1 : ℝ) 0 ⟨∫ x, x ∂ν, integral_id_mem_unitInterval h_mem⟩) := by
  have hmap : μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin k ↦ ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_ind]
    simp_rw [hX_law]
  have hf_asm : AEStronglyMeasurable f (μ.map (fun ω i ↦ X i ω)) := by
    rw [hmap]
    exact aestronglyMeasurable_of_continuousOn_unitCube (ae_mem_unitCube_pi (fun _ ↦ h_mem)) hcont
  have h_eq : ∫ ω, f (fun i ↦ X i ω) ∂μ =
      ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦ ν) := by
    rw [← hmap, integral_map (Measurable.of_eval hX_meas).aemeasurable hf_asm]
  rw [h_eq]
  exact integral_convex_pi_le_bernoulli_pi h_mem hconv hcont

/-- **Maurer's convex dominance lemma for pushforward samples**: for a probability space
`(Z, P_Z)` and measurable `g : Z → ℝ` taking values in `[0, 1]` a.e., the product expectation of
`s ↦ f (fun i ↦ g (s i))` is at most the `Ber(1, 0, ∫ g dP_Z)` product expectation. -/
theorem integral_convex_pi_comp_le_bernoulli_pi
    {Z : Type*} [MeasurableSpace Z] {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {k : ℕ} {g : Z → ℝ}
    (hg_meas : Measurable g) (hg_mem : ∀ᵐ z ∂P_Z, g z ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin k → ℝ) → ℝ}
    (hconv : ConvexOn ℝ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} f)
    (hcont : ContinuousOn f {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    ∫ s : Fin k → Z, f (fun i ↦ g (s i)) ∂(Measure.pi fun _ : Fin k ↦ P_Z) ≤
      ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦
        bernoulliMeasure (1 : ℝ) 0
          ⟨∫ z, g z ∂P_Z,
            integral_mem_unitInterval_of_ae_mem_Icc hg_meas.aemeasurable hg_mem⟩) := by
  set ν : Measure ℝ := P_Z.map g
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr ‹_›
  have hν_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hg_meas.aemeasurable measurableSet_Icc).mpr hg_mem
  have hmean : ∫ x, x ∂ν = ∫ z, g z ∂P_Z :=
    integral_map hg_meas.aemeasurable aestronglyMeasurable_id
  have h_mp : MeasurePreserving (fun (s : Fin k → Z) (i : Fin k) ↦ g (s i))
      (Measure.pi fun _ : Fin k ↦ P_Z) (Measure.pi fun _ : Fin k ↦ ν) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin k ↦ P_Z) (fun _ : Fin k ↦ ν)
      (fun _ ↦ ⟨hg_meas, rfl⟩)
  have hf_asm : AEStronglyMeasurable f (Measure.pi fun _ : Fin k ↦ ν) :=
    aestronglyMeasurable_of_continuousOn_unitCube (ae_mem_unitCube_pi (fun _ ↦ hν_mem)) hcont
  have h_eq : ∫ s : Fin k → Z, f (fun i ↦ g (s i)) ∂(Measure.pi fun _ : Fin k ↦ P_Z) =
      ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦ ν) := by
    rw [← h_mp.map_eq, integral_map h_mp.measurable.aemeasurable (by rwa [h_mp.map_eq])]
  rw [h_eq]
  have hdom := integral_convex_pi_le_bernoulli_pi hν_mem hconv hcont
  have hp_eq : (⟨∫ x, x ∂ν, integral_id_mem_unitInterval hν_mem⟩ : unitInterval) =
      ⟨∫ z, g z ∂P_Z, integral_mem_unitInterval_of_ae_mem_Icc hg_meas.aemeasurable hg_mem⟩ :=
    Subtype.ext hmean
  rwa [hp_eq] at hdom

end ConvexDominance

/-! ### 2. Bridges Between Real Bernoulli Products, `Bool` Products, and `binomial` -/

section BernoulliBridges

private lemma aestronglyMeasurable_of_ae_mem_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} {S : Set α}
    (hS : S.Finite) (h_ae : ∀ᵐ x ∂μ, x ∈ S) (f : α → ℝ) :
    AEStronglyMeasurable f μ := by
  classical
  have h_sm : StronglyMeasurable
      (∑ a ∈ hS.toFinset, ({a} : Set α).indicator (fun _ ↦ f a)) :=
    Finset.stronglyMeasurable_sum _ fun a _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton a)
  refine h_sm.aestronglyMeasurable.congr ?_
  filter_upwards [h_ae] with x hx
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro a _ hax; simp [Set.indicator_of_notMem, Ne.symm hax]
  · intro hx_abs; exact (hx_abs (hS.mem_toFinset.mpr hx)).elim

private lemma ae_mem_zeroOne_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ x ∂(bernoulliMeasure (1 : ℝ) 0 p), x ∈ ({0, 1} : Set ℝ) := by
  rw [ae_iff]
  change bernoulliMeasure (1 : ℝ) 0 p ({0, 1} : Set ℝ)ᶜ = 0
  have hs : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have h1 : bernoulliMeasure (1 : ℝ) 0 p ({0, 1} : Set ℝ) = 1 :=
    bernoulliMeasure_apply_of_mem_of_mem p hs (by simp) (by simp)
  rw [measure_compl hs (measure_ne_top _ _), measure_univ, h1, tsub_self]

/-- Mapping a product of `Bool`-valued Bernoulli measures by `b ↦ (if b i then 1 else 0)_i` yields
the product of `{0, 1}`-valued real Bernoulli measures. -/
theorem map_boolToReal_pi_bernoulliMeasure (k : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p).map
        (fun b i ↦ if b i then (1 : ℝ) else 0) =
      Measure.pi fun _ : Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p := by
  have h1 : MeasurePreserving (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (bernoulliMeasure true false p) (bernoulliMeasure (1 : ℝ) 0 p) :=
    ⟨measurable_of_finite _, by simp [map_bernoulliMeasure]⟩
  exact (MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin k ↦ h1)).map_eq

/-- Equivalence of expectations under `{0, 1}`-valued real Bernoulli product measures and
`Bool`-valued Bernoulli product measures. -/
theorem integral_pi_bernoulliMeasure_real_eq_bool (k : ℕ) (p : unitInterval)
    (f : (Fin k → ℝ) → ℝ) :
    ∫ x : Fin k → ℝ, f x ∂(Measure.pi fun _ : Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p) =
      ∫ b : Fin k → Bool, f (fun i ↦ if b i then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false p) := by
  have hS : (Set.pi Set.univ fun _ : Fin k ↦ ({0, 1} : Set ℝ)).Finite :=
    Set.Finite.pi (fun _ ↦ Set.toFinite _)
  have h_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p),
      x ∈ Set.pi Set.univ fun _ : Fin k ↦ ({0, 1} : Set ℝ) := by
    simp only [Set.mem_univ_pi]
    rw [ae_all_iff]
    intro i
    exact (MeasureTheory.measurePreserving_eval _ i).quasiMeasurePreserving.ae
      (ae_mem_zeroOne_bernoulliMeasure p)
  have hf_asm : AEStronglyMeasurable f
      (Measure.pi fun _ : Fin k ↦ bernoulliMeasure (1 : ℝ) 0 p) :=
    aestronglyMeasurable_of_ae_mem_finite hS h_ae f
  have hmeas : Measurable (fun (b : Fin k → Bool) (i : Fin k) ↦ if b i then (1 : ℝ) else 0) :=
    Measurable.of_eval fun i ↦
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
  rw [← map_boolToReal_pi_bernoulliMeasure k p,
    integral_map hmeas.aemeasurable (by rwa [map_boolToReal_pi_bernoulliMeasure k p])]

/-- The pushforward of the `m`-fold product of `Ber(1, 0, p)` on `ℝ` under coordinate summation is
the real-cast `Bin(m, p)` distribution. -/
theorem map_sum_pi_bernoulliMeasure_real (m : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 p).map (fun x ↦ ∑ i, x i) =
      (binomial m p).map (Nat.cast : ℕ → ℝ) := by
  have hcast : (Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p).map
      (fun (x : Fin m → ℕ) (i : Fin m) ↦ (x i : ℝ)) =
      Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 p := by
    have h1 : MeasurePreserving (Nat.cast : ℕ → ℝ)
        (bernoulliMeasure (1 : ℕ) 0 p) (bernoulliMeasure (1 : ℝ) 0 p) :=
      ⟨measurable_from_top, by simp [map_bernoulliMeasure]⟩
    exact (MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin m ↦ h1)).map_eq
  have hlaw : HasLaw (fun x : Fin m → ℕ ↦ ∑ i : Fin m, x i) (binomial m p)
      (Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p) := by
    have hind : iIndepFun (fun (i : Fin m) (x : Fin m → ℕ) ↦ x i)
        (Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p) :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have heval : ∀ i : Fin m, HasLaw (fun x : Fin m → ℕ ↦ x i) (bernoulliMeasure (1 : ℕ) 0 p)
        (Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p) := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval _ i).map_eq⟩
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind heval
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hcast_pi_meas : Measurable (fun (x : Fin m → ℕ) (i : Fin m) ↦ (x i : ℝ)) :=
    Measurable.of_eval fun i ↦ (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply i)
  rw [← hcast, Measure.map_map hsum_meas hcast_pi_meas]
  have hcomp : ((fun x : Fin m → ℝ ↦ ∑ i, x i) ∘ fun (x : Fin m → ℕ) (i : Fin m) ↦ (x i : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun x : Fin m → ℕ ↦ ∑ i, x i) := by
    ext x; simp
  rw [hcomp, ← Measure.map_map measurable_from_top
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i), hlaw.map_eq]

/-- Expectation of any function of the sum of `m` i.i.d. `{0, 1}`-valued real Bernoulli variables
equals the corresponding expectation under `binomial m p`. -/
theorem integral_sum_pi_bernoulliMeasure_real (m : ℕ) (p : unitInterval) (g : ℝ → ℝ) :
    ∫ x : Fin m → ℝ, g (∑ i, x i)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 p) =
      ∫ k : ℕ, g (k : ℝ) ∂(binomial m p) := by
  have h_ae_bin : ∀ᵐ k ∂(binomial m p), k ∈ (Finset.Iic m : Set ℕ) := by
    have hle := ae_le_of_hasLaw_binomial
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id (binomial m p) (binomial m p))
    simpa using hle
  set S : Set ℝ := ((Finset.Iic m).image (Nat.cast : ℕ → ℝ) : Set ℝ)
  have hS_fin : S.Finite := Finset.finite_toSet _
  have h_ae_cast : ∀ᵐ y ∂((binomial m p).map (Nat.cast : ℕ → ℝ)), y ∈ S :=
    (ae_map_iff (p := (· ∈ S)) measurable_from_top.aemeasurable hS_fin.measurableSet).mpr
      (h_ae_bin.mono fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))
  have hg_asm : AEStronglyMeasurable g ((binomial m p).map (Nat.cast : ℕ → ℝ)) :=
    aestronglyMeasurable_of_ae_mem_finite hS_fin h_ae_cast g
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  calc ∫ x : Fin m → ℝ, g (∑ i, x i)
          ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 p)
      = ∫ y : ℝ, g y ∂((Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 p).map
          (fun x ↦ ∑ i, x i)) :=
        (integral_map hsum_meas.aemeasurable
          (by rwa [map_sum_pi_bernoulliMeasure_real m p])).symm
    _ = ∫ y : ℝ, g y ∂((binomial m p).map (Nat.cast : ℕ → ℝ)) := by
        rw [map_sum_pi_bernoulliMeasure_real m p]
    _ = ∫ k : ℕ, g (k : ℝ) ∂(binomial m p) :=
        integral_map measurable_from_top.aemeasurable hg_asm

end BernoulliBridges

/-! ### 3. Maurer–Germain Binomial Relative-Entropy MGF Bound -/

section BinomialKLMGF

/-- The `r`-independent Maurer binomial sum `∑_{k=0}^m C(m, k) (k/m)^k ((m-k)/m)^{m-k}`. -/
private def maurerSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Iic m,
    (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k)

private lemma div_nat_mem_Icc {k m : ℕ} (hk : k ≤ m) :
    (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact Nat.cast_le.mpr hk

private lemma binaryKL_formula_nonneg {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r)) := by
  have h1 : Real.log (r / p) ≤ r / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr0 hp0)
  have h2 : Real.log ((1 - r) / (1 - p)) ≤ (1 - r) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hr1) (sub_pos.mpr hp1))
  rw [show Real.log (p / r) = -Real.log (r / p) by rw [← Real.log_inv, inv_div],
    show Real.log ((1 - p) / (1 - r)) = -Real.log ((1 - r) / (1 - p)) by
      rw [← Real.log_inv, inv_div]]
  have ha : p * (1 - r / p) ≤ p * (-Real.log (r / p)) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0.le
  have hb : (1 - p) * (1 - (1 - r) / (1 - p)) ≤ (1 - p) * (-Real.log ((1 - r) / (1 - p))) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hp1.le)
  have hsum : p * (1 - r / p) + (1 - p) * (1 - (1 - r) / (1 - p)) = 0 := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp; ring
  linarith

private lemma summand_eq_maurer_term {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m)
    {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (r : ℝ) ^ k * (1 - (r : ℝ)) ^ (m - k) *
        Real.exp ((m : ℝ) *
          (InformationTheory.binaryKL
            (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)) r).toReal) =
      ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hr0_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have h1r_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  have h1r_ne : 1 - (r : ℝ) ≠ 0 := h1r_pos.ne'
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) / m) = 0 := by
      rw [zero_div]; exact projIcc_eq_zero.mpr le_rfl
    rw [Nat.cast_zero, hproj, InformationTheory.binaryKL_zero_left hr1]
    have hnonneg : 0 ≤ -Real.log (1 - (r : ℝ)) :=
      neg_nonneg.mpr (Real.log_nonpos h1r_pos.le (by linarith [r.property.1]))
    rw [ENNReal.toReal_ofReal hnonneg, pow_zero, one_mul, Nat.sub_zero, zero_div, pow_zero,
      one_mul, div_self hm_ne, one_pow, mul_neg, Real.exp_neg, exp_natCast_mul,
      Real.exp_log h1r_pos]
    exact mul_inv_cancel₀ (pow_ne_zero m h1r_ne)
  · rcases hk.eq_or_lt with rfl | hk_lt
    · have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / k) = 1 := by
        rw [div_self hm_ne]; exact projIcc_eq_one.mpr le_rfl
      rw [hproj, InformationTheory.binaryKL_one_left hr0]
      have hnonneg : 0 ≤ -Real.log (r : ℝ) :=
        neg_nonneg.mpr (Real.log_nonpos hr0.le r.property.2)
      rw [ENNReal.toReal_ofReal hnonneg, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero,
        zero_div, pow_zero, mul_one, div_self hm_ne, one_pow, mul_neg, Real.exp_neg,
        exp_natCast_mul, Real.exp_log hr0]
      exact mul_inv_cancel₀ (pow_ne_zero k hr0_ne)
    · set p : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)
      have hp_val : (p : ℝ) = (k : ℝ) / m := by
        simp [p, Set.projIcc_of_mem zero_le_one (div_nat_mem_Icc hk)]
      have h1p_val : 1 - (p : ℝ) = ((m - k : ℕ) : ℝ) / m := by
        rw [hp_val, Nat.cast_sub hk]; field_simp
      have hp_pos : 0 < (p : ℝ) := by
        rw [hp_val]; exact div_pos (Nat.cast_pos.mpr hk_pos) hm_pos
      have hp_lt : (p : ℝ) < 1 := by
        rw [hp_val, div_lt_one hm_pos]; exact Nat.cast_lt.mpr hk_lt
      have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
      rw [InformationTheory.binaryKL_of_pos_of_lt_one p hr0 hr1,
        ENNReal.toReal_ofReal (binaryKL_formula_nonneg hp_pos hp_lt hr0 hr1)]
      have h_exp_arg : (m : ℝ) *
          ((p : ℝ) * Real.log ((p : ℝ) / r) +
            (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - r))) =
          (k : ℝ) * Real.log ((p : ℝ) / r) +
            ((m - k : ℕ) : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - r)) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        have hm1 : (m : ℝ) * (p : ℝ) = k := by rw [hp_val]; exact mul_div_cancel₀ _ hm_ne
        have hm2 : (m : ℝ) * (1 - (p : ℝ)) = ((m - k : ℕ) : ℝ) := by
          rw [h1p_val]; exact mul_div_cancel₀ _ hm_ne
        rw [hm1, hm2]
      rw [h_exp_arg, Real.exp_add, exp_natCast_mul, exp_natCast_mul,
        Real.exp_log (div_pos hp_pos hr0), Real.exp_log (div_pos h1p_pos h1r_pos),
        div_pow, div_pow, h1p_val, hp_val]
      field_simp

private lemma sum_eq_maurerSum {m : ℕ} (hm : 1 ≤ m)
    {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (r : ℝ) ^ k * (1 - (r : ℝ)) ^ (m - k) *
          Real.exp ((m : ℝ) *
            (InformationTheory.binaryKL
              (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)) r).toReal) =
      maurerSum m := by
  unfold maurerSum
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hterm := summand_eq_maurer_term hm (Finset.mem_Iic.mp hk) hr0 hr1
  linear_combination (m.choose k : ℝ) * hterm

private lemma maurerSum_eq_two_add_Ioo {m : ℕ} (hm : 1 ≤ m) :
    maurerSum m = 2 + ∑ k ∈ Finset.Ioo 0 m,
      (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) := by
  unfold maurerSum
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : Finset.Iic m = insert 0 (insert m (Finset.Ioo 0 m)) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert, Finset.sum_insert]
  · simp [hm_ne]; ring
  · simp
  · simp [show (0 : ℕ) ≠ m by omega]

private lemma maurerSum_nonneg (m : ℕ) : 0 ≤ maurerSum m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma maurerSum_le_two_sqrt_of_le_seven {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    maurerSum m ≤ 2 * Real.sqrt m := by
  have hsq : maurerSum m ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hcase : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [maurerSum, Finset.Iic_eq_Icc, Finset.sum_Icc_succ_top, Nat.choose]
  nlinarith [maurerSum_nonneg m, Real.sqrt_nonneg (m : ℝ)]

/-- Stirling upper bound: for `n ≥ 1`, `n ! ≤ √(2 π n) (n / e)^n exp(1 / (12 n))`. -/
private lemma factorial_le_stirling_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ))) := by
  have hsum : ∀ j : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + j)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + j : ℕ) : ℝ)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + j)
      have hpos1 : (0 : ℝ) < (n + j : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((n + (j + 1) : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 := by push_cast; ring
      have hfrac : 1 / (12 * ((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * (((n + j : ℕ) : ℝ) + 1)) := by
        field_simp; ring
      have hstep : Real.log (Stirling.stirlingSeq (n + j)) -
          Real.log (Stirling.stirlingSeq (n + (j + 1))) ≤
          1 / (12 * ((n + j : ℕ) : ℝ)) - 1 / (12 * ((n + (j + 1) : ℕ) : ℝ)) := by
        rw [hcast, ← hfrac]
        simpa [Nat.add_assoc, Nat.cast_add] using h1
      linarith
  have htele : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + k)) ≤
        1 / (12 * (n : ℝ)) := fun k ↦ by
    have hk := hsum k
    have hpos : (0 : ℝ) ≤ 1 / (12 * ((n + k : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + k))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (n + k))
        atTop (𝓝 (Real.sqrt Real.pi)) := by
      simpa [Function.comp_def, add_comm] using
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
    exact tendsto_const_nhds.sub
      ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1)
  have hlog_le : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) :=
    le_of_tendsto htend (Eventually.of_forall htele)
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hseq_le : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    calc Stirling.stirlingSeq n
        = Real.exp (Real.log (Stirling.stirlingSeq n)) := (Real.exp_log hseq_pos).symm
      _ ≤ Real.exp (Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
          rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)]
  have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hdef : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold Stirling.stirlingSeq
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  rw [hdef]
  calc Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hseq_le hden_pos.le
    _ = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by
        have hsq : Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) = Real.sqrt (2 * Real.pi * n) := by
          rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
        linear_combination
          ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) * hsq

private lemma maurer_term_le_stirling {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
        Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hchoose : (m.choose k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have hcast : (m.choose k : ℝ) * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
        (m.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkm.le)
    exact eq_div_of_mul_eq (by positivity) hcast
  have h_up := factorial_le_stirling_exp (n := m) (by omega)
  have h_lo1 := Stirling.le_factorial_stirling k
  have h_lo2 := Stirling.le_factorial_stirling (m - k)
  have h_lo1_pos : 0 < Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have h_lo2_pos : 0 < Real.sqrt (2 * Real.pi * (m - k : ℕ)) *
      (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k) := by positivity
  have h_fac_ratio : (m.choose k : ℝ) ≤
      (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
          Real.exp (1 / (12 * (m : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.sqrt (2 * Real.pi * (m - k : ℕ)) *
            (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k))) := by
    rw [hchoose]
    exact div_le_div₀ (by positivity) h_up (mul_pos h_lo1_pos h_lo2_pos)
      (mul_le_mul h_lo1 h_lo2 h_lo2_pos.le (by positivity))
  have hstep := mul_le_mul_of_nonneg_right h_fac_ratio
    (show 0 ≤ ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) by positivity)
  calc (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k)
      = (m.choose k : ℝ) * (((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k)) := by ring
    _ ≤ _ := hstep
    _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
          Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) := by
        have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ (m - k) = (Real.exp 1) ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hkm.le]
        have hm_pow : (m : ℝ) ^ k * (m : ℝ) ^ (m - k) = (m : ℝ) ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hkm.le]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) m,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) k,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (m - k : ℕ),
          Real.sqrt_div hm_pos.le, Real.sqrt_mul hk_pos.le,
          div_pow, div_pow, div_pow, div_pow, div_pow]
        have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsqk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
        have hsqmk : Real.sqrt (m - k : ℕ) ≠ 0 := (Real.sqrt_pos.mpr hmk_pos).ne'
        have hk_pow_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
        have hmk_pow_ne : ((m - k : ℕ) : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ hmk_pos.ne'
        have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
        have hexp_ne : (Real.exp 1) ^ m ≠ 0 := pow_ne_zero m (Real.exp_pos 1).ne'
        have hexp_k_ne : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero k (Real.exp_pos 1).ne'
        have hexp_mk_ne : (Real.exp 1) ^ (m - k) ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
        have hm_k_ne : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k hm_pos.ne'
        have hm_mk_ne : (m : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ hm_pos.ne'
        field_simp
        rw [mul_assoc ((m : ℝ) ^ m), hexp_pow, mul_assoc ((Real.exp 1) ^ m), hm_pow, mul_comm]

private lemma hasDerivAt_two_arcsin_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t))
      (1 / Real.sqrt (x * (1 - x))) x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lt : Real.sqrt x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hx1
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    HasDerivAt.sqrt (hasDerivAt_id x) hx0.ne'
  have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt x) ^ 2)) (Real.sqrt x) :=
    Real.hasDerivAt_arcsin (by linarith) hsq_lt.ne
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t))
      (2 * (1 / Real.sqrt (1 - (Real.sqrt x) ^ 2) * (1 / (2 * Real.sqrt x)))) x :=
    (h2.comp x h1).const_mul (2 : ℝ)
  convert h3 using 1
  rw [Real.sq_sqrt hx0.le, Real.sqrt_mul hx0.le]
  have h1x : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne'
  field_simp

private lemma riemann_step_left {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    (b - a) / Real.sqrt (b * (1 - b)) ≤
      2 * Real.arcsin (Real.sqrt b) - 2 * Real.arcsin (Real.sqrt a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t)) (Set.Icc a b) :=
    (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t))
        (1 / Real.sqrt (x * (1 - x))) x := fun x hx ↦
    hasDerivAt_two_arcsin_sqrt (lt_of_le_of_lt ha0 hx.1) (by linarith [hx.2, hb])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t)) (fun x ↦ 1 / Real.sqrt (x * (1 - x)))
    hab hcont hderiv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : 2 * Real.arcsin (Real.sqrt b) - 2 * Real.arcsin (Real.sqrt a) =
      (b - a) * (1 / Real.sqrt (c * (1 - c))) := by
    rw [hslope]; field_simp
  rw [hdiff, div_eq_mul_inv]
  have hquad : c * (1 - c) ≤ b * (1 - b) := by
    have : b * (1 - b) - c * (1 - c) = (b - c) * (1 - (b + c)) := by ring
    nlinarith [hc.1, hc.2, hb]
  have hc_pos : 0 < c * (1 - c) :=
    mul_pos (lt_of_le_of_lt ha0 hc.1) (by linarith [hc.2, hb])
  have hinv : (Real.sqrt (b * (1 - b)))⁻¹ ≤ 1 / Real.sqrt (c * (1 - c)) := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt hquad)
  exact mul_le_mul_of_nonneg_left hinv hba.le

private lemma riemann_step_right {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    (b - a) / Real.sqrt (a * (1 - a)) ≤
      2 * Real.arcsin (Real.sqrt b) - 2 * Real.arcsin (Real.sqrt a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t)) (Set.Icc a b) :=
    (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t))
        (1 / Real.sqrt (x * (1 - x))) x := fun x hx ↦
    hasDerivAt_two_arcsin_sqrt (by linarith [ha, hx.1]) (lt_of_lt_of_le hx.2 hb1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ 2 * Real.arcsin (Real.sqrt t)) (fun x ↦ 1 / Real.sqrt (x * (1 - x)))
    hab hcont hderiv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : 2 * Real.arcsin (Real.sqrt b) - 2 * Real.arcsin (Real.sqrt a) =
      (b - a) * (1 / Real.sqrt (c * (1 - c))) := by
    rw [hslope]; field_simp
  rw [hdiff, div_eq_mul_inv]
  have hquad : c * (1 - c) ≤ a * (1 - a) := by
    have : a * (1 - a) - c * (1 - c) = (c - a) * (a + c - 1) := by ring
    nlinarith [hc.1, hc.2, ha]
  have hc_pos : 0 < c * (1 - c) :=
    mul_pos (by linarith [ha, hc.1]) (sub_pos.mpr (lt_of_lt_of_le hc.2 hb1))
  have hinv : (Real.sqrt (a * (1 - a)))⁻¹ ≤ 1 / Real.sqrt (c * (1 - c)) := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt hquad)
  exact mul_le_mul_of_nonneg_left hinv hba.le

private lemma sum_sqrt_div_mul_sub_le_pi_sqrt (m : ℕ) :
    ∑ k ∈ Finset.Ioo 0 m, Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) ≤
      Real.pi * Real.sqrt m := by
  rcases lt_or_ge m 2 with hm | hm
  · have h_empty : Finset.Ioo 0 m = ∅ := by ext k; simp; omega
    rw [h_empty, Finset.sum_empty]; positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let F : ℝ → ℝ := fun t ↦ 2 * Real.arcsin (Real.sqrt t)
    have hterm_eq : ∀ k ∈ Finset.Ioo 0 m,
        Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) =
          Real.sqrt m * ((1 / (m : ℝ)) /
            Real.sqrt (((k : ℝ) / m) * (1 - (k : ℝ) / m))) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Ioo.mp hk).1
      have hkm : k < m := (Finset.mem_Ioo.mp hk).2
      have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (by omega)
      have h1sub : 1 - (k : ℝ) / m = ((m - k : ℕ) : ℝ) / m := by
        rw [Nat.cast_sub hkm.le]; field_simp
      rw [h1sub, div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg hk_pos.le hmk_pos.le),
        Real.sqrt_sq hm_pos.le, Real.sqrt_div hm_pos.le]
      have hsq_pos : 0 < Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hk_pos hmk_pos)
      field_simp
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, mul_comm Real.pi (Real.sqrt m)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg m)
    set h : ℕ := m / 2
    have hhm : h + 1 ≤ m := by omega
    have hsplit : Finset.Ioo 0 m = Finset.Icc 1 h ∪ Finset.Ico (h + 1) m := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Ico (h + 1) m) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ k ∈ Finset.Icc 1 h,
        (1 / (m : ℝ)) / Real.sqrt (((k : ℝ) / m) * (1 - (k : ℝ) / m)) ≤
        F ((h : ℝ) / m) := by
      have h1 : ∑ k ∈ Finset.Icc 1 h,
          (1 / (m : ℝ)) / Real.sqrt (((k : ℝ) / m) * (1 - (k : ℝ) / m)) ≤
          ∑ k ∈ Finset.Icc 1 h, (F ((k : ℝ) / m) - F (((k - 1 : ℕ) : ℝ) / m)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkh : k ≤ h := (Finset.mem_Icc.mp hk).2
        have hsub : (k : ℝ) / m - ((k - 1 : ℕ) : ℝ) / m = 1 / (m : ℝ) := by
          rw [Nat.cast_sub hk1]; field_simp; ring
        rw [← hsub]
        refine riemann_step_left (by positivity)
          ((div_lt_div_iff_of_pos_right hm_pos).mpr (Nat.cast_lt.mpr (by omega))) ?_
        rw [div_le_iff₀ hm_pos]
        have hcast : (2 : ℝ) * k ≤ m := by exact_mod_cast (show 2 * k ≤ m by omega)
        linarith
      have htele : ∑ k ∈ Finset.Icc 1 h, (F ((k : ℝ) / m) - F (((k - 1 : ℕ) : ℝ) / m)) =
          F ((h : ℝ) / m) - F 0 := by
        have hbij : ∑ k ∈ Finset.Icc 1 h, (F ((k : ℝ) / m) - F (((k - 1 : ℕ) : ℝ) / m)) =
            ∑ j ∈ Finset.range h, (F (((j + 1 : ℕ) : ℝ) / m) - F ((j : ℝ) / m)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj; refine ⟨j + 1, ?_, by omega⟩
            simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro k hk; simp [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
        rw [hbij, Finset.sum_range_sub (fun j : ℕ ↦ F ((j : ℝ) / m))]; simp
      have hF0 : F 0 = 0 := by simp [F]
      linarith
    have hright : ∑ k ∈ Finset.Ico (h + 1) m,
        (1 / (m : ℝ)) / Real.sqrt (((k : ℝ) / m) * (1 - (k : ℝ) / m)) ≤
        F 1 - F (((h + 1 : ℕ) : ℝ) / m) := by
      have h1 : ∑ k ∈ Finset.Ico (h + 1) m,
          (1 / (m : ℝ)) / Real.sqrt (((k : ℝ) / m) * (1 - (k : ℝ) / m)) ≤
          ∑ k ∈ Finset.Ico (h + 1) m, (F (((k + 1 : ℕ) : ℝ) / m) - F ((k : ℝ) / m)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkh : h + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkm : k < m := (Finset.mem_Ico.mp hk).2
        have hsub : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / (m : ℝ) := by
          push_cast; field_simp; ring
        rw [← hsub]
        refine riemann_step_right ?_
          ((div_lt_div_iff_of_pos_right hm_pos).mpr (Nat.cast_lt.mpr (by omega)))
          ((div_le_one hm_pos).mpr (Nat.cast_le.mpr (by omega)))
        rw [le_div_iff₀ hm_pos]
        have hcast : (m : ℝ) ≤ 2 * k := by exact_mod_cast (show m ≤ 2 * k by omega)
        linarith
      have htele : ∑ k ∈ Finset.Ico (h + 1) m, (F (((k + 1 : ℕ) : ℝ) / m) - F ((k : ℝ) / m)) =
          F 1 - F (((h + 1 : ℕ) : ℝ) / m) := by
        have hbij : ∑ k ∈ Finset.Ico (h + 1) m, (F (((k + 1 : ℕ) : ℝ) / m) - F ((k : ℝ) / m)) =
            ∑ j ∈ Finset.range (m - (h + 1)),
              (F (((h + 1 + (j + 1) : ℕ) : ℝ) / m) - F (((h + 1 + j : ℕ) : ℝ) / m)) := by
          refine Finset.sum_bij (fun k _ ↦ k - (h + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; refine ⟨h + 1 + j, ?_, by omega⟩
            simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
          · intro k hk
            have hkh : h + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            rw [show h + 1 + (k - (h + 1) + 1) = k + 1 by omega,
              show h + 1 + (k - (h + 1)) = k by omega]
        rw [hbij, Finset.sum_range_sub (fun j : ℕ ↦ F (((h + 1 + j : ℕ) : ℝ) / m)),
          Nat.add_sub_of_le hhm, Nat.add_zero, div_self hm_pos.ne']
      linarith
    have hmono : F ((h : ℝ) / m) ≤ F (((h + 1 : ℕ) : ℝ) / m) :=
      mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt
        ((div_le_div_iff_of_pos_right hm_pos).mpr (Nat.cast_le.mpr (Nat.le_succ h)))))
        (by norm_num)
    have hF1 : F 1 = Real.pi := by simp [F, Real.arcsin_one]; ring
    linarith

private lemma maurerSum_le_two_sqrt_of_ge_eight {m : ℕ} (hm : 8 ≤ m) :
    maurerSum m ≤ 2 * Real.sqrt m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_real : (8 : ℝ) ≤ m := by exact_mod_cast hm
  rw [maurerSum_eq_two_add_Ioo (by omega)]
  have h1 : ∑ k ∈ Finset.Ioo 0 m,
      (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
        (Real.pi * Real.sqrt m) := by
    calc ∑ k ∈ Finset.Ioo 0 m,
            (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k)
        ≤ ∑ k ∈ Finset.Ioo 0 m,
            ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
              Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun k hk ↦
            maurer_term_le_stirling (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2
      _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
            ∑ k ∈ Finset.Ioo 0 m, Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
            (Real.pi * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_sub_le_pi_sqrt m) (by positivity)
  have h_pi_factor : (1 / Real.sqrt (2 * Real.pi)) * Real.pi = Real.sqrt (Real.pi / 2) := by
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← Real.sqrt_mul (by positivity),
        show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring,
        Real.sqrt_sq Real.pi_pos.le]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp; linarith
  have hexp_le : Real.exp (1 / (12 * (m : ℝ))) ≤ 96 / 95 := by
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / 96 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have h96 : Real.exp (1 / 96 : ℝ) ≤ 96 / 95 := by
      have hneg := Real.add_one_le_exp (-1 / 96 : ℝ)
      have hinv : (Real.exp (1 / 96 : ℝ))⁻¹ ≥ 95 / 96 := by rw [← Real.exp_neg]; linarith
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 95 / 96) hinv
    exact (Real.exp_le_exp.mpr h12).trans h96
  have hsqrt_pi_le : Real.sqrt (Real.pi / 2) ≤ 63 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d2]
  have h2_le : (2 : ℝ) ≤ (71 / 100) * Real.sqrt m := by
    have hsq : (2 : ℝ) ^ 2 ≤ ((71 / 100) * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hprod : Real.exp (1 / (12 * (m : ℝ))) * Real.sqrt (Real.pi / 2) ≤
      (96 / 95 : ℝ) * (63 / 50) :=
    mul_le_mul hexp_le hsqrt_pi_le (Real.sqrt_nonneg _) (by norm_num)
  have hterm_eq : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / (12 * (m : ℝ))) *
      (Real.pi * Real.sqrt m) =
      (Real.exp (1 / (12 * (m : ℝ))) * Real.sqrt (Real.pi / 2)) * Real.sqrt m := by
    linear_combination Real.exp (1 / (12 * (m : ℝ))) * Real.sqrt m * h_pi_factor
  rw [hterm_eq] at h1
  have hprod_mul := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg (m : ℝ))
  nlinarith

private lemma maurerSum_le_two_sqrt {m : ℕ} (hm : 1 ≤ m) :
    maurerSum m ≤ 2 * Real.sqrt m := by
  by_cases h7 : m ≤ 7
  · exact maurerSum_le_two_sqrt_of_le_seven hm h7
  · exact maurerSum_le_two_sqrt_of_ge_eight (by omega)

/-- **Maurer–Germain binomial relative-entropy MGF bound (finite-sum form)**: for every `m ≥ 1`
and every interior parameter `r ∈ (0, 1)`, the binomial expectation of `exp(m · kl(k/m ‖ r))`
is at most `2 √m`. -/
theorem binomial_klDiv_mgf_sum_le_two_sqrt {m : ℕ} (hm : 1 ≤ m)
    {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∑ k ∈ Finset.Iic m,
        (m.choose k : ℝ) * (r : ℝ) ^ k * (1 - (r : ℝ)) ^ (m - k) *
          Real.exp ((m : ℝ) *
            (InformationTheory.binaryKL
              (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)) r).toReal) ≤
      2 * Real.sqrt m := by
  rw [sum_eq_maurerSum hm hr0 hr1]
  exact maurerSum_le_two_sqrt hm

private lemma binomial_prob_zero (m : ℕ) : binomial m 0 = Measure.dirac 0 := by
  rw [binomial_eq_sum_dirac, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · simp

private lemma binomial_prob_one (m : ℕ) : binomial m 1 = Measure.dirac m := by
  rw [binomial_eq_sum_dirac, Finset.sum_eq_single m]
  · simp
  · intro k hk hkm
    have hk_le := Finset.mem_Iic.mp hk
    simp [zero_pow (show m - k ≠ 0 by omega)]
  · simp

/-- **Maurer–Germain binomial relative-entropy MGF bound (`binomial m r` form)**: for every
`m ≥ 1` and every `r : unitInterval` (including the boundary points `r = 0` and `r = 1`),
`∫ k, exp(m · kl(k/m ‖ r)) ∂(binomial m r) ≤ 2 √m`. -/
theorem binomial_klDiv_mgf_le_two_sqrt {m : ℕ} (hm : 1 ≤ m) (r : unitInterval) :
    ∫ k : ℕ, Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)) r).toReal)
        ∂(binomial m r) ≤
      2 * Real.sqrt m := by
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt m := by
    have : (1 : ℝ) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]; exact_mod_cast hm
    linarith
  rcases r.property.1.eq_or_lt with hr0 | hr0
  · have hr_eq : r = 0 := Subtype.ext hr0.symm
    subst hr_eq
    rw [binomial_prob_zero, integral_dirac]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) / m) = 0 := by
      rw [zero_div]; exact projIcc_eq_zero.mpr le_rfl
    simpa [hproj] using h1_le
  · rcases r.property.2.eq_or_lt with hr1 | hr1
    · have hr_eq : r = 1 := Subtype.ext hr1
      subst hr_eq
      rw [binomial_prob_one, integral_dirac]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ) / m) = 1 := by
        rw [div_self hm_ne]; exact projIcc_eq_one.mpr le_rfl
      simpa [hproj] using h1_le
    · rw [integral_binomial]
      simpa [smul_eq_mul] using binomial_klDiv_mgf_sum_le_two_sqrt hm hr0 hr1

/-- **Maurer–Germain binomial relative-entropy MGF bound (Bernoulli product form)**: for every
`m ≥ 1` and every `r : unitInterval`, the expectation of
`exp(m · kl(m⁻¹ ∑_i x_i ‖ r))` under `Ber(1, 0, r)^{⊗ m}` is at most `2 √m`. -/
theorem integral_exp_mul_binaryKL_pi_bernoulli_le_two_sqrt {m : ℕ} (hm : 1 ≤ m)
    (r : unitInterval) :
    ∫ x : Fin m → ℝ, Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i)) r).toReal)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 r) ≤
      2 * Real.sqrt m := by
  let g : ℝ → ℝ := fun s ↦ Real.exp ((m : ℝ) *
    (InformationTheory.binaryKL
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * s)) r).toReal)
  have hbridge := integral_sum_pi_bernoulliMeasure_real m r g
  have h_eq : (fun k : ℕ ↦ g (k : ℝ)) = fun k : ℕ ↦ Real.exp ((m : ℝ) *
      (InformationTheory.binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / m)) r).toReal) :=
    funext fun k ↦ by simp [g, div_eq_inv_mul]
  change ∫ x : Fin m → ℝ, g (∑ i, x i)
      ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 r) ≤ 2 * Real.sqrt m
  rw [hbridge, h_eq]
  exact binomial_klDiv_mgf_le_two_sqrt hm r

/-- **Sharpness at `m = 1`**: for any interior parameter `r ∈ (0, 1)`, the Maurer–Germain
relative-entropy MGF at `m = 1` equals `2 = 2 √1` exactly. -/
theorem binomial_klDiv_mgf_one_eq_two {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, Real.exp ((1 : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (1 : ℕ))) r).toReal)
        ∂(binomial 1 r) =
      2 := by
  rw [integral_binomial]
  have hsum := sum_eq_maurerSum (m := 1) le_rfl hr0 hr1
  have h1 : maurerSum 1 = 2 := by
    norm_num [maurerSum, Finset.Iic_eq_Icc, Finset.sum_Icc_succ_top]
  simpa [smul_eq_mul, h1] using hsum

end BinomialKLMGF

/-! ### 4. Maurer's General `[0, 1]`-Valued i.i.d. Relative-Entropy MGF Bound -/

section GeneralIIDMGF

private lemma binaryKL_toReal_eq_on_Icc {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (InformationTheory.binaryKL (Set.projIcc (0 : ℝ) 1 zero_le_one t) r).toReal =
      t * Real.log t + (1 - t) * Real.log (1 - t) -
        t * Real.log (r : ℝ) - (1 - t) * Real.log (1 - (r : ℝ)) := by
  have h1r_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [projIcc_eq_zero.mpr le_rfl, InformationTheory.binaryKL_zero_left hr1,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos h1r_pos.le (by linarith
        [r.property.1])))]
    simp
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [projIcc_eq_one.mpr le_rfl, InformationTheory.binaryKL_one_left hr0,
        ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hr0.le r.property.2))]
      simp
    · set p : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
      have hp_val : (p : ℝ) = t := by simp [p, Set.projIcc_of_mem zero_le_one ht]
      rw [InformationTheory.binaryKL_of_pos_of_lt_one p hr0 hr1, hp_val,
        ENNReal.toReal_ofReal (binaryKL_formula_nonneg ht0 ht1 hr0 hr1),
        Real.log_div ht0.ne' hr0.ne', Real.log_div (sub_pos.mpr ht1).ne' h1r_pos.ne']
      ring

private lemma convexOn_exp_mul_binaryKL_mean {m : ℕ} (hm : 1 ≤ m)
    {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (fun x : Fin m → ℝ ↦ Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i)) r).toReal)) := by
  let ψ : ℝ → ℝ := fun t ↦
    t * Real.log t + (1 - t) * Real.log (1 - t) -
      t * Real.log (r : ℝ) - (1 - t) * Real.log (1 - (r : ℝ))
  have hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ := by
    have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t * Real.log t) :=
      Real.convexOn_mul_log.subset (fun _ ht ↦ ht.1) (convex_Icc 0 1)
    have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hcv := Real.convexOn_mul_log.2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) ha hb hab
      have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
        simp only [smul_eq_mul]; linear_combination -hab
      simpa only [hcomb] using hcv
    have h3 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t : ℝ ↦ -t * Real.log (r : ℝ) - (1 - t) * Real.log (1 - (r : ℝ))) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have : -((a * x + b * y) * Real.log (r : ℝ)) -
          (1 - (a * x + b * y)) * Real.log (1 - (r : ℝ)) =
          a * (-x * Real.log (r : ℝ) - (1 - x) * Real.log (1 - (r : ℝ))) +
          b * (-y * Real.log (r : ℝ) - (1 - y) * Real.log (1 - (r : ℝ))) := by
        linear_combination Real.log (1 - (r : ℝ)) * hab
      linarith
    convert (h1.add h2).add h3 using 1
    ext t; simp [ψ]; ring
  have hexp_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ Real.exp ((m : ℝ) * ψ t)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hψ_le := hψ_conv.2 hx hy ha hb hab
    have hmul : (m : ℝ) * ψ (a • x + b • y) ≤ a * ((m : ℝ) * ψ x) + b * ((m : ℝ) * ψ y) := by
      simp only [smul_eq_mul] at hψ_le ⊢
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hcv := convexOn_exp.2 (Set.mem_univ ((m : ℝ) * ψ x)) (Set.mem_univ ((m : ℝ) * ψ y))
      ha hb hab
    simpa [smul_eq_mul] using (Real.exp_le_exp.mpr hmul).trans hcv
  have hmean_mem : ∀ x ∈ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      (m : ℝ)⁻¹ * ∑ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ (hx i).1), ?_⟩
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, x i
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hx i).2)
            (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by simp [hm_pos.ne']
  refine ⟨convex_unitCube m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmx := hmean_mem x hx
  have hmy := hmean_mem y hy
  have hcomb : (m : ℝ)⁻¹ * ∑ i : Fin m, (a • x + b • y) i =
      a • ((m : ℝ)⁻¹ * ∑ i : Fin m, x i) + b • ((m : ℝ)⁻¹ * ∑ i : Fin m, y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hmxy : (m : ℝ)⁻¹ * ∑ i : Fin m, (a • x + b • y) i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hcomb]; exact (convex_Icc 0 1) hmx hmy ha hb hab
  dsimp only
  rw [binaryKL_toReal_eq_on_Icc hr0 hr1 hmxy, binaryKL_toReal_eq_on_Icc hr0 hr1 hmx,
    binaryKL_toReal_eq_on_Icc hr0 hr1 hmy, hcomb]
  exact hexp_conv.2 hmx hmy ha hb hab

private lemma continuousOn_exp_mul_binaryKL_mean {m : ℕ} (hm : 1 ≤ m)
    {r : unitInterval} (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ContinuousOn
      (fun x : Fin m → ℝ ↦ Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i)) r).toReal))
      {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let ψ : ℝ → ℝ := fun t ↦
    t * Real.log t + (1 - t) * Real.log (1 - t) -
      t * Real.log (r : ℝ) - (1 - t) * Real.log (1 - (r : ℝ))
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun t : ℝ ↦ t * Real.log t) := Real.continuous_mul_log
    have h2 : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((h1.add h2).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hmean_cont : Continuous (fun x : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, x i) := by
    fun_prop
  have hcomp_cont : ContinuousOn
      (fun x : Fin m → ℝ ↦ Real.exp ((m : ℝ) * ψ ((m : ℝ)⁻¹ * ∑ i : Fin m, x i)))
      {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    (Real.continuous_exp.comp (continuous_const.mul (hψ_cont.comp hmean_cont))).continuousOn
  refine hcomp_cont.congr fun x hx ↦ ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmx : (m : ℝ)⁻¹ * ∑ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ (hx i).1), ?_⟩
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, x i
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hx i).2)
            (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by simp [hm_pos.ne']
  rw [binaryKL_toReal_eq_on_Icc hr0 hr1 hmx]

/-- **Maurer's relative-entropy MGF bound for general i.i.d. `[0, 1]`-valued random variables**:
for any `m ≥ 1` and any `[0, 1]`-supported Borel probability measure `ν` with mean `p`,
`𝔼_{X ~ ν^{⊗ m}}[exp(m · kl(m⁻¹ ∑_i X_i ‖ p))] ≤ 2 √m`. -/
theorem integral_exp_mul_binaryKL_pi_le_two_sqrt {m : ℕ} (hm : 1 ≤ m)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : Fin m → ℝ, Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i))
          ⟨∫ t, t ∂ν, integral_id_mem_unitInterval h_mem⟩).toReal)
        ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      2 * Real.sqrt m := by
  set p : unitInterval := ⟨∫ t, t ∂ν, integral_id_mem_unitInterval h_mem⟩
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt m := by
    have : (1 : ℝ) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]; exact_mod_cast hm
    linarith
  rcases p.property.1.eq_or_lt with hp0 | hp0
  · have hp_eq : p = 0 := Subtype.ext hp0.symm
    have h_ae_zero : ∀ᵐ t ∂ν, t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (h_mem.mono fun _ ht ↦ ht.1)
        (integrable_id_of_ae_mem_Icc h_mem)).mp hp0.symm
    have h_pi_zero : ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ ν), ∀ i, x i = 0 := by
      rw [ae_all_iff]
      intro i
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ ν) i).quasiMeasurePreserving.ae
        h_ae_zero
    have h_congr : (fun x : Fin m → ℝ ↦ Real.exp ((m : ℝ) *
        (InformationTheory.binaryKL
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i)) p).toReal)) =ᵐ[
        Measure.pi fun _ : Fin m ↦ ν] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h_pi_zero] with x hx
      have hsum : ∑ i : Fin m, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hx i
      simp [hsum, hp_eq]
    rw [integral_congr_ae h_congr, integral_const, probReal_univ, one_smul]
    exact h1_le
  · rcases p.property.2.eq_or_lt with hp1 | hp1
    · have hp_eq : p = 1 := Subtype.ext hp1
      have h_ae_one : ∀ᵐ t ∂ν, t = 1 := by
        have h0 : ∫ t, (1 - t) ∂ν = 0 := by
          rw [integral_sub (integrable_const 1) (integrable_id_of_ae_mem_Icc h_mem),
            integral_const, probReal_univ, one_smul]
          linarith [show (∫ t, t ∂ν) = 1 from hp1]
        have hsub0 := (integral_eq_zero_iff_of_nonneg_ae
          (h_mem.mono fun _ ht ↦ sub_nonneg.mpr ht.2)
          ((integrable_const 1).sub (integrable_id_of_ae_mem_Icc h_mem))).mp h0
        filter_upwards [hsub0] with t ht
        simp only [Pi.zero_apply] at ht
        linarith
      have h_pi_one : ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ ν), ∀ i, x i = 1 := by
        rw [ae_all_iff]
        intro i
        exact (MeasureTheory.measurePreserving_eval
          (fun _ : Fin m ↦ ν) i).quasiMeasurePreserving.ae h_ae_one
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h_congr : (fun x : Fin m → ℝ ↦ Real.exp ((m : ℝ) *
          (InformationTheory.binaryKL
            (Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * ∑ i, x i)) p).toReal)) =ᵐ[
          Measure.pi fun _ : Fin m ↦ ν] fun _ ↦ (1 : ℝ) := by
        filter_upwards [h_pi_one] with x hx
        have hsum : ∑ i : Fin m, x i = (m : ℝ) := by
          simp [Finset.sum_congr rfl fun i _ ↦ hx i]
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one ((m : ℝ)⁻¹ * (m : ℝ)) = 1 := by
          rw [inv_mul_cancel₀ hm_ne]; exact projIcc_eq_one.mpr le_rfl
        simp [hsum, hproj, hp_eq]
      rw [integral_congr_ae h_congr, integral_const, probReal_univ, one_smul]
      exact h1_le
    · exact (integral_convex_pi_le_bernoulli_pi h_mem
        (convexOn_exp_mul_binaryKL_mean hm hp0 hp1)
        (continuousOn_exp_mul_binaryKL_mean hm hp0 hp1)).trans
        (integral_exp_mul_binaryKL_pi_bernoulli_le_two_sqrt hm p)

end GeneralIIDMGF

end ProbabilityTheory
