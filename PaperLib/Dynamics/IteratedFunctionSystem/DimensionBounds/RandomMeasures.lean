/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import Mathlib.Probability.StrongLaw
import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.Coincidence
import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.InhomogeneousUpper

/-!
# Dimensions of Random Iterated Function Systems and Invariant Measures

This module develops dimension theory for probability-weighted contracting iterated function
systems and their invariant probability measures on metric spaces, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Shannon Entropy and Lyapunov Dimension**:
   - `Dynamics.ifsShannonEntropy`, `Dynamics.ifsLyapunovExponent`, `Dynamics.ifsLyapunovDim`,
     together with nonnegativity, exponent positivity, Gibbs' inequality
     (`Dynamics.ifsLyapunovDim_le_of_sum_rpow_le_one`), and equality at natural weights
     (`Dynamics.ifsLyapunovDim_eq_similarityDim`).
   - Strong law of large numbers upper bound on the upper pointwise dimension of pushforward
     Bernoulli measures `Dynamics.upperPointwiseDim_pushforward_bernoulli_le`, yielding
     `Dynamics.upperMeasurePackingDim_pushforward_bernoulli_le` and
     `Dynamics.measureHausdorffDim_pushforward_bernoulli_le` ($\dim_{\mathrm{H}}(\mu) \le
     \overline{\dim}_{\mathrm{P}}(\mu) \le h(p) / \chi(p, r)$ for general contracting IFSs with
     arbitrary overlaps).
2. **IFS Invariant Measures (`Dynamics.IsIFSInvariantMeasure`)**:
   - Predicate `Dynamics.IsIFSInvariantMeasure w p μ` requiring $\mu = \sum_i p_i (w_i)_* \mu$.
   - Full concentration on the Hutchinson attractor (`Dynamics.measure_compl_attractor_eq_zero`),
     existence and uniqueness for contracting IFSs via Mendivil's contraction theorem
     (`Dynamics.existsUnique_isIFSInvariantMeasure`), and topological support identification when
     $p_i > 0$ for all $i$ (`Dynamics.ball_pos_of_isIFSInvariantMeasure` and
     `Dynamics.support_eq_attractor_of_isIFSInvariantMeasure`).

## Main definitions

- `Dynamics.ifsShannonEntropy`: Shannon entropy $h(p) = -\sum_{i \in \iota} p_i \log p_i$.
- `Dynamics.ifsLyapunovExponent`: Lyapunov exponent $\chi(p, r) = -\sum_{i \in \iota} p_i \log r_i$.
- `Dynamics.ifsLyapunovDim`: Lyapunov dimension $h(p) / \chi(p, r)$.
- `Dynamics.IsIFSInvariantMeasure`: self-similar probability measure invariance predicate
  $\mu = \sum_{i \in \iota} p_i (w_i)_* \mu$.

## Main results

- `Dynamics.ifsShannonEntropy_nonneg`, `Dynamics.ifsLyapunovExponent_pos`,
  `Dynamics.ifsLyapunovDim_nonneg`, `Dynamics.ifsLyapunovDim_le_of_sum_rpow_le_one`,
  `Dynamics.ifsLyapunovDim_eq_similarityDim`
- `Dynamics.upperPointwiseDim_pushforward_bernoulli_le`,
  `Dynamics.upperMeasurePackingDim_pushforward_bernoulli_le`,
  `Dynamics.measureHausdorffDim_pushforward_bernoulli_le`
- `Dynamics.measure_compl_attractor_eq_zero`, `Dynamics.existsUnique_isIFSInvariantMeasure`,
  `Dynamics.ball_pos_of_isIFSInvariantMeasure`,
  `Dynamics.support_eq_attractor_of_isIFSInvariantMeasure`

## References

- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981),
  no. 5, 713–747, `doi:10.1512/iumj.1981.30.30055`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed.,
  John Wiley & Sons, 2003, `doi:10.1002/0470013850`.
- D.-J. Feng and H. Hu, *Dimension theory of iterated function systems*, Comm. Pure Appl. Math.
  (2009), `doi:10.1002/cpa.20276`.
- K. J. Falconer and X. Jin, *Exact dimensionality and projections of random self-similar measures
  and sets*, J. Lond. Math. Soc. (2014), `doi:10.1112/jlms/jdu031`.
- B. Bárány, K. Simon, and B. Solomyak, *Self-Similar and Self-Affine Sets and Measures*,
  Math. Surveys Monogr., Amer. Math. Soc., 2023, `doi:10.1090/surv/276`.
* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics

section LyapunovAndEntropyDim

variable {ι X : Type*}

/-- **Shannon entropy** $h(p) = -\sum_{i \in \iota} p_i \log p_i$ of a finite weight vector
$p : \iota \to \mathbb{R}$ (with $0 \log 0 = 0$ via Mathlib's `Real.log 0 = 0`). -/
@[expose] noncomputable def ifsShannonEntropy [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- Definitional unfolding of `Dynamics.ifsShannonEntropy`. -/
lemma ifsShannonEntropy_def [Fintype ι] (p : ι → ℝ) :
    ifsShannonEntropy p = -∑ i : ι, p i * Real.log (p i) := rfl

/-- **Lyapunov exponent** $\chi(p, r) = -\sum_{i \in \iota} p_i \log r_i$ of a finite contracting
IFS with probabilities $p_i$ and contraction ratios $r_i \in (0, 1)$. -/
@[expose] noncomputable def ifsLyapunovExponent [Fintype ι] (p r : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (r i)

/-- Definitional unfolding of `Dynamics.ifsLyapunovExponent`. -/
lemma ifsLyapunovExponent_def [Fintype ι] (p r : ι → ℝ) :
    ifsLyapunovExponent p r = -∑ i : ι, p i * Real.log (r i) := rfl

/-- **Lyapunov dimension** $h(p) / \chi(p, r)$ for a finite probability-weighted contracting IFS.
-/
@[expose] noncomputable def ifsLyapunovDim [Fintype ι] (p r : ι → ℝ) : ℝ :=
  ifsShannonEntropy p / ifsLyapunovExponent p r

/-- Definitional unfolding of `Dynamics.ifsLyapunovDim`. -/
lemma ifsLyapunovDim_def [Fintype ι] (p r : ι → ℝ) :
    ifsLyapunovDim p r = ifsShannonEntropy p / ifsLyapunovExponent p r := rfl

/-- Nonnegativity of `Dynamics.ifsShannonEntropy` for any probability vector $p_i \ge 0$,
$\sum_i p_i = 1$. -/
lemma ifsShannonEntropy_nonneg [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : 0 ≤ ifsShannonEntropy p := by
  rw [ifsShannonEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hpi1 : p i ≤ 1 := by
    calc p i ≤ ∑ j : ι, p j := Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
      _ = 1 := hp1
  rcases eq_or_lt_of_le (hp0 i) with hi0 | hi_pos
  · rw [← hi0, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hi_pos.le (Real.log_nonpos hi_pos.le hpi1)

/-- Positivity of `Dynamics.ifsLyapunovExponent` for any probability vector $p$ and contraction
ratios $r_i \in (0, 1)$. -/
lemma ifsLyapunovExponent_pos [Fintype ι] {p r : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    0 < ifsLyapunovExponent p r := by
  have hex : ∃ i₀ : ι, 0 < p i₀ := by
    by_contra! hle
    have h0 : ∑ i : ι, p i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hp0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  rw [ifsLyapunovExponent_def, neg_pos]
  have hsum_lt : ∑ i : ι, p i * Real.log (r i) < ∑ _i : ι, (0 : ℝ) :=
    Finset.sum_lt_sum
      (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hp0 i) (Real.log_neg (hr0 i) (hr1 i)).le)
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg hi₀ (Real.log_neg (hr0 i₀) (hr1 i₀))⟩
  simpa using hsum_lt

/-- Nonnegativity of `Dynamics.ifsLyapunovDim` for any probability vector and $r_i \in (0, 1)$. -/
lemma ifsLyapunovDim_nonneg [Fintype ι] {p r : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    0 ≤ ifsLyapunovDim p r :=
  div_nonneg (ifsShannonEntropy_nonneg hp0 hp1)
    (ifsLyapunovExponent_pos hp0 hp1 hr0 hr1).le

/-- Gibbs' inequality: $h(p) \le \chi(p, r) s$ whenever $\sum_{i \in \iota} r_i^s \le 1$, so the
Lyapunov dimension never exceeds $s$
(in particular $h(p)/\chi(p, r) \le \mathrm{similarityDim}(r)$). -/
theorem ifsLyapunovDim_le_of_sum_rpow_le_one [Fintype ι] {p r : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ}
    (hsum : ∑ i, (r i) ^ s ≤ 1) :
    ifsLyapunovDim p r ≤ s := by
  have hχ : 0 < ifsLyapunovExponent p r := ifsLyapunovExponent_pos hp0 hp1 hr0 hr1
  rw [ifsLyapunovDim_def, div_le_iff₀ hχ]
  have hgibbs : ∑ i : ι, p i * (Real.log ((r i) ^ s) - Real.log (p i)) ≤ 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        p i * (Real.log ((r i) ^ s) - Real.log (p i)) ≤ (r i) ^ s - p i := fun i _ ↦ by
      rcases eq_or_lt_of_le (hp0 i) with hi0 | hi_pos
      · rw [← hi0, zero_mul, sub_zero]; exact (Real.rpow_pos_of_pos (hr0 i) s).le
      · have hlog : Real.log ((r i) ^ s / p i) ≤ (r i) ^ s / p i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hr0 i) s) hi_pos)
        rw [Real.log_div (Real.rpow_pos_of_pos (hr0 i) s).ne' hi_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hi_pos.le
        calc p i * (Real.log ((r i) ^ s) - Real.log (p i))
            ≤ p i * ((r i) ^ s / p i - 1) := hmul
          _ = (r i) ^ s - p i := by field_simp [hi_pos.ne']
    calc ∑ i : ι, p i * (Real.log ((r i) ^ s) - Real.log (p i))
        ≤ ∑ i : ι, ((r i) ^ s - p i) := Finset.sum_le_sum hterm
      _ = (∑ i : ι, (r i) ^ s) - ∑ i : ι, p i :=
          Finset.sum_sub_distrib (s := Finset.univ) (f := fun i ↦ (r i) ^ s) (g := p)
      _ ≤ 1 - 1 := sub_le_sub hsum hp1.symm.le
      _ = 0 := sub_self 1
  simp_rw [Real.log_rpow (hr0 _), mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    mul_comm (p _) s, mul_assoc, ← Finset.mul_sum] at hgibbs
  rw [ifsShannonEntropy_def, ifsLyapunovExponent_def]
  linarith

/-- At $p_i = r_i^s$ with $s = \mathrm{similarityDim}(r)$, `ifsLyapunovDim p r = similarityDim r`.
-/
theorem ifsLyapunovDim_eq_similarityDim [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    ifsLyapunovDim (fun i ↦ (r i) ^ similarityDim r) r = similarityDim r := by
  let s := similarityDim r
  have hp0 : ∀ i, 0 ≤ (r i) ^ s := fun i ↦ (Real.rpow_pos_of_pos (hr0 i) s).le
  have hp1 : ∑ i : ι, (r i) ^ s = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  have hχ : 0 < ifsLyapunovExponent (fun i ↦ (r i) ^ s) r :=
    ifsLyapunovExponent_pos hp0 hp1 hr0 hr1
  rw [ifsLyapunovDim_def, div_eq_iff hχ.ne', ifsShannonEntropy_def, ifsLyapunovExponent_def]
  have hlog : ∀ i : ι, (r i) ^ s * Real.log ((r i) ^ s) = s * ((r i) ^ s * Real.log (r i)) :=
    fun i ↦ by rw [Real.log_rpow (hr0 i)]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hlog i, ← Finset.mul_sum]
  ring

private lemma isProbabilityMeasure_bernoulliMarginal [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := ⟨by
  rw [finset_sum_measure_apply]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩

private lemma isProbabilityMeasure_bernoulliSymMeasure [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliSymMeasure p) := by
  rw [bernoulliSymMeasure_def]
  have hmarg := isProbabilityMeasure_bernoulliMarginal hp0 hp1
  infer_instance

private lemma bernoulliSymMeasure_ae_pos_coord [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∀ᵐ ω ∂bernoulliSymMeasure p, ∀ n : ℕ, 0 < p (ω n) := by
  let μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have hmarg : IsProbabilityMeasure μ₀ := isProbabilityMeasure_bernoulliMarginal hp0 hp1
  rw [ae_all_iff]
  intro n
  have hnull : bernoulliSymMeasure p {ω : ℕ → ι | p (ω n) ≤ 0} = 0 := by
    have hev : (bernoulliSymMeasure p).map (fun ω : ℕ → ι ↦ ω n) = μ₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) n
    rw [show {ω : ℕ → ι | p (ω n) ≤ 0} = (fun ω : ℕ → ι ↦ ω n) ⁻¹' {i : ι | p i ≤ 0} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (MeasurableSet.of_discrete), hev]
    dsimp only [μ₀]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : p i ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hi, smul_apply, smul_eq_mul, zero_mul]
    · simp [hi]
  rw [ae_iff]; simpa [not_lt] using hnull

private lemma ae_slln_bernoulliSymMeasure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (f : ι → ℝ) :
    ∀ᵐ ω ∂bernoulliSymMeasure p,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (ω k)) / (n : ℝ))
        atTop (𝓝 (∑ i : ι, p i * f i)) := by
  let μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have hmarg : IsProbabilityMeasure μ₀ := isProbabilityMeasure_bernoulliMarginal hp0 hp1
  let P : Measure (ℕ → ι) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP_eq : bernoulliSymMeasure p = P := bernoulliSymMeasure_def p
  rw [hP_eq]
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hmap : ∀ m : ℕ, P.map (fun ω : ℕ → ι ↦ ω m) = μ₀ := fun m ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) m
  let X_rv : ℕ → (ℕ → ι) → ℝ := fun n ω ↦ f (ω n)
  -- Step 1: Verify pairwise independence, identical distribution, and integrability for `X_rv`.
  have h_pair : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[P] x2) X_rv) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hmeasA : MeasurableSet (f ⁻¹' A) := measurable_of_finite f hA
    have hmeasB : MeasurableSet (f ⁻¹' B) := measurable_of_finite f hB
    have hpi : X_rv i ⁻¹' A ∩ X_rv j ⁻¹' B =
        Set.pi (({i, j} : Finset ℕ) : Set ℕ)
          (fun n ↦ if n = i then f ⁻¹' A else f ⁻¹' B) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, X_rv, Set.mem_pi, Finset.coe_pair,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ n hn ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
      · rcases hn with rfl | rfl
        · simp [h1]
        · simp [hij.symm, h2]
      · simpa using h i (Or.inl rfl)
      · simpa [hij.symm] using h j (Or.inr rfl)
    rw [hpi, Measure.infinitePi_pi (fun _ : ℕ ↦ μ₀) (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_pair hij]
    simp only [ite_true, hij.symm, ite_false]
    rw [show X_rv i ⁻¹' A = (fun ω : ℕ → ι ↦ ω i) ⁻¹' (f ⁻¹' A) from rfl,
      show X_rv j ⁻¹' B = (fun ω : ℕ → ι ↦ ω j) ⁻¹' (f ⁻¹' B) from rfl,
      ← Measure.map_apply (measurable_pi_apply i) hmeasA,
      ← Measure.map_apply (measurable_pi_apply j) hmeasB,
      hmap i, hmap j]
  have h_ident : ∀ n : ℕ, IdentDistrib (X_rv n) (X_rv 0) P P := fun n ↦ by
    refine ⟨((measurable_of_finite f).comp (measurable_pi_apply n)).aemeasurable,
      ((measurable_of_finite f).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [show X_rv n = f ∘ (fun ω : ℕ → ι ↦ ω n) from rfl,
      show X_rv 0 = f ∘ (fun ω : ℕ → ι ↦ ω 0) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_of_finite f).aemeasurable
        (measurable_pi_apply n).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_of_finite f).aemeasurable
        (measurable_pi_apply 0).aemeasurable,
      hmap n, hmap 0]
  have hint : Integrable (X_rv 0) P :=
    Integrable.of_bound
      ((measurable_of_finite f).comp (measurable_pi_apply 0)).aestronglyMeasurable
      (∑ i : ι, |f i|)
      (ae_of_all _ fun ω ↦ by
        simpa [X_rv, Real.norm_eq_abs] using
          Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_univ (ω 0)))
  -- Step 2: Apply the strong law of large numbers and compute `∫ X_rv 0 dP = ∑ p_i f(i)`.
  have hslln := ProbabilityTheory.strong_law_ae X_rv hint h_pair h_ident
  have hexp : ∫ ω, X_rv 0 ω ∂P = ∑ i : ι, p i * f i := by
    have hcomp : ∫ ω, X_rv 0 ω ∂P = ∫ i : ι, f i ∂μ₀ := by
      rw [← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    rw [hcomp, integral_fintype (Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (∑ i, |f i|) (ae_of_all _ fun i ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμi : μ₀ {i} = ENNReal.ofReal (p i) := by
      dsimp only [μ₀]; rw [finset_sum_measure_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [Measure.real_def, hμi, ENNReal.toReal_ofReal (hp0 i), smul_eq_mul]
  simpa only [X_rv, hexp, smul_eq_mul, inv_mul_eq_div] using hslln

private lemma wordProd_seqRestrict_pos {ι : Type*} (g : ι → ℝ) (ω : ℕ → ι)
    (hg : ∀ k, 0 < g (ω k)) (n : ℕ) : 0 < wordProd g (seqRestrict ω n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ_append, wordProd_append, wordProd_singleton]
    exact mul_pos ih (hg n)

private lemma sum_range_log_wordProd_eq {ι : Type*} (g : ι → ℝ) (ω : ℕ → ι)
    (hg : ∀ k, 0 < g (ω k)) (n : ℕ) :
    Real.log (wordProd g (seqRestrict ω n)) = ∑ k ∈ Finset.range n, Real.log (g (ω k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ_append, wordProd_append, wordProd_singleton,
      Real.log_mul (wordProd_seqRestrict_pos g ω hg n).ne' (hg n).ne', ih, Finset.sum_range_succ]

private lemma codingMap_cylinder_subset_ball [MetricSpace X] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_bdd : Bornology.IsBounded K)
    (π : (ℕ → ι) → X) (hπ_K : ∀ ω, π ω ∈ K)
    (hπ_app : ∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω))
    {D : ℝ} (hdiam_lt : Metric.diam K < D) (ω : ℕ → ι) (n : ℕ) :
    PiNat.wordCylinder (seqRestrict ω n) ⊆
      π ⁻¹' Metric.ball (π ω) (wordProd r (seqRestrict ω n) * D) := by
  intro τ hτ
  have hτ_eq : seqRestrict τ n = seqRestrict ω n := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [seqRestrict_getElem (by simpa using hk₁), seqRestrict_getElem (by simpa using hk₂)]
    exact (PiNat.mem_wordCylinder_iff.mp hτ k (by simpa [length_seqRestrict] using hk₁)).trans
      (seqRestrict_getElem (by simpa using hk₂))
  have hτ_app := hπ_app (seqRestrict τ n) (seqShift^[n] τ)
  have hω_app := hπ_app (seqRestrict ω n) (seqShift^[n] ω)
  rw [seqAppendWord_seqRestrict_seqShift] at hτ_app hω_app
  rw [mem_preimage, Metric.mem_ball, hτ_app, hω_app, hτ_eq]
  have hdist_wm := (lipschitzWith_wordMap_wordProd (fun i ↦ (hr0 i).le) hlip
    (seqRestrict ω n)).dist_le_mul (π (seqShift^[n] τ)) (π (seqShift^[n] ω))
  rw [Real.coe_toNNReal _ (wordProd_nonneg (fun i ↦ (hr0 i).le) _)] at hdist_wm
  have hdiam_le : dist (π (seqShift^[n] τ)) (π (seqShift^[n] ω)) ≤ Metric.diam K :=
    Metric.dist_le_diam_of_mem hK_bdd (hπ_K _) (hπ_K _)
  calc dist (wordMap w (seqRestrict ω n) (π (seqShift^[n] τ)))
        (wordMap w (seqRestrict ω n) (π (seqShift^[n] ω)))
      ≤ wordProd r (seqRestrict ω n) * dist (π (seqShift^[n] τ)) (π (seqShift^[n] ω)) :=
        hdist_wm
    _ ≤ wordProd r (seqRestrict ω n) * Metric.diam K :=
        mul_le_mul_of_nonneg_left hdiam_le (wordProd_pos hr0 _).le
    _ < wordProd r (seqRestrict ω n) * D :=
        mul_lt_mul_of_pos_left hdiam_lt (wordProd_pos hr0 _)

private lemma tendsto_log_wordProd_mul_div {g : ι → ℝ} {ω : ℕ → ι} (hg : ∀ k, 0 < g (ω k))
    {c L : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (g (ω k))) / (n : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ Real.log (wordProd g (seqRestrict ω n) * c) / (n : ℝ))
      atTop (𝓝 L) := by
  have hrewrite : (fun n : ℕ ↦ Real.log (wordProd g (seqRestrict ω n) * c) / (n : ℝ)) =
      fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (g (ω k))) / (n : ℝ) +
        Real.log c / (n : ℝ) := by
    ext n
    rw [Real.log_mul (wordProd_seqRestrict_pos g ω hg n).ne' hc.ne',
      sum_range_log_wordProd_eq g ω hg, add_div]
  rw [hrewrite]
  simpa using hlim.add
    ((tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_log_ratio_succ_div {ρ : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hdiv : Tendsto (fun n : ℕ ↦ Real.log (ρ n) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ Real.log (ρ (n + 1)) / Real.log (ρ n)) atTop (𝓝 1) := by
  have hdiv_succ : Tendsto (fun n : ℕ ↦ Real.log (ρ (n + 1)) / (n : ℝ)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (Real.log (ρ (n + 1)) / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (L * 1)) := by
      refine (hdiv.comp (tendsto_add_atTop_nat 1)).mul ?_
      have hev : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn0]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop)).congr' hev.symm
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
  have hq := hdiv_succ.div hdiv hL
  rw [div_self hL] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  field_simp [hn0]

private lemma pointwiseDimRatio_ball_le_wordProd [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {π : (ℕ → ι) → X} (hπ_meas : Measurable π) {x : X}
    {v : Word ι} (hp_word_pos : 0 < wordProd p v)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hcyl_sub : PiNat.wordCylinder v ⊆ π ⁻¹' Metric.ball x ρ) :
    pointwiseDimRatio ((bernoulliSymMeasure p).map π) x ρ ≤
      ENNReal.ofReal (Real.log (wordProd p v) / Real.log ρ) := by
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  let μ : Measure X := P.map π
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hmeas_ge : ENNReal.ofReal (wordProd p v) ≤ μ (Metric.ball x ρ) := by
    rw [← bernoulliSymMeasure_wordCylinder hp0 hp1 v]
    change P (PiNat.wordCylinder v) ≤ (P.map π) (Metric.ball x ρ)
    rw [Measure.map_apply hπ_meas measurableSet_ball]
    exact measure_mono hcyl_sub
  have hμ_pos : μ (Metric.ball x ρ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp_word_pos |>.trans_le hmeas_ge).ne'
  have hμ_top : μ (Metric.ball x ρ) ≠ ⊤ := measure_ne_top μ _
  rw [pointwiseDimRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hμ_pos),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hμ_top)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hto : wordProd p v ≤ (μ (Metric.ball x ρ)).toReal := by
    simpa [ENNReal.toReal_ofReal hp_word_pos.le] using ENNReal.toReal_mono hμ_top hmeas_ge
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  have hlog_le : Real.log (wordProd p v) ≤ Real.log (μ (Metric.ball x ρ)).toReal :=
    Real.log_le_log hp_word_pos hto
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hlog_le (inv_nonpos.mpr hlog_neg.le)

private lemma upperPointwiseDim_pushforward_bernoulli_le_aux [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ : MeasurableSpace ι := ⊤
    ∃ π : (ℕ → ι) → X, Measurable π ∧ Set.range π = K ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      ∀ᵐ ω ∂bernoulliSymMeasure p,
        upperPointwiseDim ((bernoulliSymMeasure p).map π) (π ω) ≤
          ENNReal.ofReal (ifsLyapunovDim p r) := by
  let _ : MeasurableSpace ι := ⊤
  have hι_disc : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  -- Step 1: Build the measurable coding map `π : (ℕ → ι) → K` and cylinder-to-ball inclusion.
  obtain ⟨π, hπ_range, _, hπ_app, _⟩ :=
    exists_compact_codingMap_of_lipschitz (fun i ↦ (hr0 i).le) hr1 hlip hK_comp hK_ne hK_eq
  have hπ_K : ∀ ω, π ω ∈ K := fun ω ↦ hπ_range ▸ mem_range_self ω
  have hπ_meas : Measurable π :=
    measurable_compact_codingMap_of_lipschitz (fun i ↦ (hr0 i).le) hr1 hlip hK_comp hK_ne
      π hπ_app hπ_K
  let μ : Measure X := P.map π
  let D : ℝ := Metric.diam K + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := K)]
  have hrad_ball : ∀ ω : ℕ → ι, ∀ n : ℕ,
      PiNat.wordCylinder (seqRestrict ω n) ⊆
        π ⁻¹' Metric.ball (π ω) (wordProd r (seqRestrict ω n) * D) :=
    codingMap_cylinder_subset_ball hr0 hlip hK_comp.isBounded π hπ_K hπ_app (by linarith)
  -- Step 2: Apply SLLN to `log (p (ω_k))` and `log (r (ω_k))` and restrict to `p (ω_k) > 0`.
  have hslln_p := ae_slln_bernoulliSymMeasure hp0 hp1 fun i ↦ Real.log (p i)
  have hslln_r := ae_slln_bernoulliSymMeasure hp0 hp1 fun i ↦ Real.log (r i)
  have hpos_p := bernoulliSymMeasure_ae_pos_coord hp0 hp1
  refine ⟨π, hπ_meas, hπ_range, hπ_app, ?_⟩
  filter_upwards [hslln_p, hslln_r, hpos_p] with ω hlim_p hlim_r hω_pos
  -- Step 3: Discretize `upperPointwiseDim μ (π ω)` along `ρ_n = wordProd r [ω]_n * D`.
  have hρ_seq_pos : ∀ n : ℕ, 0 < wordProd r (seqRestrict ω n) * D := fun n ↦
    mul_pos (wordProd_pos hr0 _) hD_pos
  have hρ_seq_anti : Antitone (fun n : ℕ ↦ wordProd r (seqRestrict ω n) * D) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [seqRestrict_succ_append, wordProd_append, wordProd_singleton, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hr1 (ω n)).le hD_pos.le).trans_eq (one_mul D))
        (wordProd_pos hr0 _).le
  have hρ_seq_zero : Tendsto (fun n : ℕ ↦ wordProd r (seqRestrict ω n) * D) atTop (𝓝 0) := by
    let rmax := Finset.univ.sup' Finset.univ_nonempty r
    have hrmax0 : 0 ≤ rmax := (hr0 (Classical.arbitrary ι)).le.trans
      (Finset.le_sup' r (Finset.mem_univ _))
    have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i
    refine squeeze_zero (fun n ↦ (hρ_seq_pos n).le) (fun n ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const D)
    exact mul_le_mul_of_nonneg_right
      ((wordProd_le_pow_sup (fun i ↦ (hr0 i).le) _).trans_eq (by rw [length_seqRestrict]))
      hD_pos.le
  have hχ_neg : ∑ i : ι, p i * Real.log (r i) < 0 := by
    have h := ifsLyapunovExponent_pos hp0 hp1 hr0 hr1
    rw [ifsLyapunovExponent_def] at h; linarith
  have hden : Tendsto (fun n : ℕ ↦
      Real.log (wordProd r (seqRestrict ω n) * D) / (n : ℝ)) atTop
      (𝓝 (∑ i : ι, p i * Real.log (r i))) :=
    tendsto_log_wordProd_mul_div (fun k ↦ hr0 (ω k)) hD_pos hlim_r
  have hρ_seq_log := tendsto_log_ratio_succ_div hχ_neg.ne hden
  rw [upperPointwiseDim_eq_limsup_of_seq μ (π ω) hρ_seq_pos hρ_seq_anti hρ_seq_zero hρ_seq_log]
  -- Step 4: Bound the discrete ratio `pointwiseDimRatio μ (π ω) ρ_n` by the SLLN limit.
  have hnum : Tendsto (fun n : ℕ ↦ Real.log (wordProd p (seqRestrict ω n)) / (n : ℝ))
      atTop (𝓝 (∑ i : ι, p i * Real.log (p i))) := by
    simpa only [mul_one] using tendsto_log_wordProd_mul_div hω_pos one_pos hlim_p
  have hratio_tend : Tendsto (fun n : ℕ ↦
      Real.log (wordProd p (seqRestrict ω n)) / Real.log (wordProd r (seqRestrict ω n) * D))
      atTop (𝓝 (ifsLyapunovDim p r)) := by
    have hdiv := hnum.div hden hχ_neg.ne
    have hdim_eq : (∑ i : ι, p i * Real.log (p i)) / (∑ i : ι, p i * Real.log (r i)) =
        ifsLyapunovDim p r := by
      rw [ifsLyapunovDim_def, ifsShannonEntropy_def, ifsLyapunovExponent_def, neg_div_neg_eq]
    rw [hdim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hn0]
  have hlt1 : ∀ᶠ n : ℕ in atTop, wordProd r (seqRestrict ω n) * D < 1 :=
    hρ_seq_zero.eventually (gt_mem_nhds zero_lt_one)
  have hle_ratio : ∀ᶠ n : ℕ in atTop,
      pointwiseDimRatio μ (π ω) (wordProd r (seqRestrict ω n) * D) ≤
        ENNReal.ofReal (Real.log (wordProd p (seqRestrict ω n)) /
          Real.log (wordProd r (seqRestrict ω n) * D)) := by
    filter_upwards [hlt1] with n hn1
    exact pointwiseDimRatio_ball_le_wordProd hp0 hp1 hπ_meas
      (wordProd_seqRestrict_pos p ω hω_pos n) (hρ_seq_pos n) hn1 (hrad_ball ω n)
  calc limsup (fun n : ℕ ↦ pointwiseDimRatio μ (π ω) (wordProd r (seqRestrict ω n) * D)) atTop
      ≤ limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log (wordProd p (seqRestrict ω n)) /
          Real.log (wordProd r (seqRestrict ω n) * D))) atTop :=
          limsup_le_limsup hle_ratio (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (ifsLyapunovDim p r) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp hratio_tend).limsup_eq

/-- **Pointwise dimension bound for random-IFS pushforward Bernoulli measures**: for any finite
contracting IFS with Lipschitz factors $r_i \in (0, 1)$, compact self-covering set
$K = \bigcup_i w_i(K)$ ($K$ nonempty), and probability weights $p$, the pushforward measure
$\nu = \pi_* P_p$ satisfies $\overline{d}_\nu(x) \le h(p) / \chi(p, r)$ for $\nu$-a.e. $x \in X$.
-/
theorem upperPointwiseDim_pushforward_bernoulli_le [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ : MeasurableSpace ι := ⊤
    ∃ π : (ℕ → ι) → X, Measurable π ∧ Set.range π = K ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      ∀ᵐ x ∂((bernoulliSymMeasure p).map π),
        upperPointwiseDim ((bernoulliSymMeasure p).map π) x ≤
          ENNReal.ofReal (ifsLyapunovDim p r) := by
  let _ : MeasurableSpace ι := ⊤
  obtain ⟨π, hπ_meas, hπ_range, hπ_app, hae⟩ :=
    upperPointwiseDim_pushforward_bernoulli_le_aux hr0 hr1 hlip hK_comp hK_ne hK_eq hp0 hp1
  refine ⟨π, hπ_meas, hπ_range, hπ_app, ?_⟩
  rw [ae_map_iff hπ_meas.aemeasurable ?_]
  · exact hae
  · exact measurableSet_le (measurable_upperPointwiseDim _) measurable_const

/-- **Upper packing dimension bound for random-IFS pushforward Bernoulli measures**: under the
hypotheses of `Dynamics.upperPointwiseDim_pushforward_bernoulli_le`,
$\overline{\dim}_{\mathrm{P}}(\pi_* P_p) \le h(p) / \chi(p, r)$. -/
theorem upperMeasurePackingDim_pushforward_bernoulli_le [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ : MeasurableSpace ι := ⊤
    ∃ π : (ℕ → ι) → X, Measurable π ∧ Set.range π = K ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      upperMeasurePackingDim ((bernoulliSymMeasure p).map π) ≤
        ENNReal.ofReal (ifsLyapunovDim p r) := by
  let _ : MeasurableSpace ι := ⊤
  obtain ⟨π, hπ_meas, hπ_range, hπ_app, hae⟩ :=
    upperPointwiseDim_pushforward_bernoulli_le hr0 hr1 hlip hK_comp hK_ne hK_eq hp0 hp1
  have hμ_prob : IsProbabilityMeasure ((bernoulliSymMeasure p).map π) := by
    have hP_prob : IsProbabilityMeasure (bernoulliSymMeasure p) :=
      isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
    exact (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr hP_prob
  exact ⟨π, hπ_meas, hπ_range, hπ_app,
    upperMeasurePackingDim_le_of_ae_upperPointwiseDim_le
      (ifsLyapunovDim_nonneg hp0 hp1 hr0 hr1) hae⟩

/-- **Measure Hausdorff dimension bound for random-IFS pushforward Bernoulli measures**:
$\dim_{\mathrm{H}}(\pi_* P_p) \le \overline{\dim}_{\mathrm{P}}(\pi_* P_p) \le h(p) / \chi(p, r)$.
-/
theorem measureHausdorffDim_pushforward_bernoulli_le [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ : MeasurableSpace ι := ⊤
    ∃ π : (ℕ → ι) → X, Measurable π ∧ Set.range π = K ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      measureHausdorffDim ((bernoulliSymMeasure p).map π) ≤
        ENNReal.ofReal (ifsLyapunovDim p r) := by
  let _ : MeasurableSpace ι := ⊤
  obtain ⟨π, hπ_meas, hπ_range, hπ_app, hpack⟩ :=
    upperMeasurePackingDim_pushforward_bernoulli_le hr0 hr1 hlip hK_comp hK_ne hK_eq hp0 hp1
  have hμ_prob : IsProbabilityMeasure ((bernoulliSymMeasure p).map π) := by
    have hP_prob : IsProbabilityMeasure (bernoulliSymMeasure p) :=
      isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
    exact (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr hP_prob
  exact ⟨π, hπ_meas, hπ_range, hπ_app,
    (measureHausdorffDim_le_upperMeasurePackingDim _).trans hpack⟩

end LyapunovAndEntropyDim

/-! ### IFS Invariant Measures, Concentration, Uniqueness, and Support -/

section IFSInvariantMeasures

variable {ι X : Type*}

/-- A Borel probability measure $\mu$ on $X$ is an **IFS invariant measure** (Hutchinson
self-similar / place-dependent invariant measure with constant weights) for $w : \iota \to X \to X$
and weights $p : \iota \to \mathbb{R}$ if $p_i \ge 0$, $\sum_i p_i = 1$, and
$\mu = \sum_{i \in \iota} p_i (w_i)_* \mu$. -/
@[expose] def IsIFSInvariantMeasure [MeasurableSpace X] [Fintype ι] (w : ι → X → X) (p : ι → ℝ)
    (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (w i)

/-- Definitional unfolding of `Dynamics.IsIFSInvariantMeasure`. -/
lemma isIFSInvariantMeasure_def [MeasurableSpace X] [Fintype ι] (w : ι → X → X) (p : ι → ℝ)
    (μ : Measure X) :
    IsIFSInvariantMeasure w p μ =
      (IsProbabilityMeasure μ ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (w i)) := rfl

/-- Logical characterization of `Dynamics.IsIFSInvariantMeasure`. -/
@[simp, grind =]
lemma isIFSInvariantMeasure_iff [MeasurableSpace X] [Fintype ι] {w : ι → X → X} {p : ι → ℝ}
    {μ : Measure X} :
    IsIFSInvariantMeasure w p μ ↔
      IsProbabilityMeasure μ ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        μ = ∑ i : ι, ENNReal.ofReal (p i) • μ.map (w i) := Iff.rfl

private lemma attractor_set_props [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι]
    [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w) (K : Set X)
    (hK : K = (hw.attractor : Set X)) :
    IsCompact K ∧ K.Nonempty ∧ (⋃ i : ι, w i '' K) = K := by
  have hK_eq_ifs : K = (hw.isHyperbolicIFS.attractor : Set X) :=
    hK.trans (congrArg SetLike.coe hw.attractor_eq)
  exact ⟨hK_eq_ifs ▸ hw.isHyperbolicIFS.attractor.isCompact,
    hK_eq_ifs ▸ hw.isHyperbolicIFS.attractor.nonempty,
    hK_eq_ifs ▸ iUnion_image_attractor hw.isHyperbolicIFS⟩

private lemma infDist_ge_measure_eq_zero [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] {r₀ : ℝ≥0}
    (hr0_pos : (0 : ℝ) < r₀) {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ}
    {μ : Measure X} (hμ : IsIFSInvariantMeasure w p μ) {K : Set X}
    (hK_ne : K.Nonempty) (hwiK : ∀ i : ι, w i '' K ⊆ K) {c : ℝ} (hc : 0 < c) :
    μ {y : X | c ≤ Metric.infDist y K} = 0 := by
  obtain ⟨hμ_prob, hp0, hp1, hμ_eq⟩ := hμ
  let F : ℝ → Set X := fun t ↦ {y : X | t ≤ Metric.infDist y K}
  have hF_closed : ∀ t : ℝ, IsClosed (F t) := fun t ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt K)
  have hwi_meas : ∀ i : ι, Measurable (w i) := fun i ↦ (hw.lipschitzWith i).continuous.measurable
  -- Step 1: Contraction gives `w_i⁻¹(F t) ⊆ F (t / r₀)` and hence `μ (F t) ≤ μ (F (t / r₀))`.
  have hF_step : ∀ {t : ℝ}, ∀ i : ι, w i ⁻¹' F t ⊆ F (t / (r₀ : ℝ)) := by
    intro t i x hx
    rw [mem_preimage] at hx
    change t / (r₀ : ℝ) ≤ Metric.infDist x K
    rw [Metric.le_infDist hK_ne]
    intro k hk
    have hle1 : t ≤ dist (w i x) (w i k) :=
      hx.trans (Metric.infDist_le_dist_of_mem (hwiK i (mem_image_of_mem _ hk)))
    have hle2 : dist (w i x) (w i k) ≤ (r₀ : ℝ) * dist x k :=
      (hw.lipschitzWith i).dist_le_mul x k
    exact (div_le_iff₀' hr0_pos).mpr (hle1.trans hle2)
  have hF_meas_le : ∀ {t : ℝ}, μ (F t) ≤ μ (F (t / (r₀ : ℝ))) := fun {t} ↦ by
    have hcon := congrArg (fun (m : Measure X) ↦ m (F t)) hμ_eq
    rw [finset_sum_measure_apply] at hcon
    calc μ (F t) = ∑ i : ι, ENNReal.ofReal (p i) * μ (w i ⁻¹' F t) := by
          refine hcon.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [smul_apply, smul_eq_mul, Measure.map_apply (hwi_meas i) (hF_closed t).measurableSet]
      _ ≤ ∑ i : ι, ENNReal.ofReal (p i) * μ (F (t / (r₀ : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (measure_mono (hF_step i)) zero_le
      _ = (∑ i : ι, ENNReal.ofReal (p i)) * μ (F (t / (r₀ : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ = μ (F (t / (r₀ : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one, one_mul]
  have hF_iter : ∀ n : ℕ, μ (F c) ≤ μ (F (c / (r₀ : ℝ) ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      simpa only [pow_succ, div_div] using hF_meas_le (t := c / (r₀ : ℝ) ^ n)
  -- Step 2: Intersect the decreasing sequence `F (c / r₀^n)` down to `∅`.
  have hanti : Antitone (fun n : ℕ ↦ F (c / (r₀ : ℝ) ^ n)) :=
    antitone_nat_of_succ_le fun n y hy ↦ by
      have hdiv_le : c / (r₀ : ℝ) ^ n ≤ c / (r₀ : ℝ) ^ (n + 1) := by
        rw [div_le_div_iff₀ (pow_pos hr0_pos n) (pow_pos hr0_pos (n + 1))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0_pos.le hw.lt_one.le (Nat.le_succ n)) hc.le
      exact hdiv_le.trans hy
  have hinter_emp : (⋂ n : ℕ, F (c / (r₀ : ℝ) ^ n)) = ∅ := by
    ext y; simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall
    have htend : Tendsto (fun n : ℕ ↦ (r₀ : ℝ) ^ n * Metric.infDist y K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0_pos.le hw.lt_one).mul_const _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hc))
    have h1 := hall N
    change c / (r₀ : ℝ) ^ N ≤ Metric.infDist y K at h1
    have h2 : c ≤ (r₀ : ℝ) ^ N * Metric.infDist y K := by
      have := (div_le_iff₀' (pow_pos hr0_pos N)).mp h1; linarith
    linarith [hN N le_rfl]
  have htend_m : Tendsto (fun n : ℕ ↦ μ (F (c / (r₀ : ℝ) ^ n))) atTop (𝓝 0) := by
    have hm := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hF_closed _).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter_emp, measure_empty] at hm
  exact le_antisymm (ge_of_tendsto htend_m (Eventually.of_forall hF_iter)) zero_le

/-- Any probability measure satisfying $\mu = \sum_{i \in \iota} p_i (w_i)_* \mu$ for a
hyperbolic IFS on a complete metric space concentrates full mass on the Hutchinson attractor
$K$ (i.e. $\mu(K^c) = 0$). -/
theorem measure_compl_attractor_eq_zero [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} {μ : Measure X}
    (hμ : IsIFSInvariantMeasure w p μ) :
    μ (hw.attractor : Set X)ᶜ = 0 := by
  let K : Set X := (hw.attractor : Set X)
  obtain ⟨hK_comp, hK_ne, hK_eq⟩ := attractor_set_props hw K rfl
  have hwiK : ∀ i : ι, w i '' K ⊆ K := fun i ↦
    (subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset
  rcases eq_or_lt_of_le r₀.coe_nonneg with hr0_eq | hr0_pos
  · obtain ⟨_, _, _, hμ_eq⟩ := hμ
    have hwi_meas : ∀ i : ι, Measurable (w i) := fun i ↦ (hw.lipschitzWith i).continuous.measurable
    have hpre_emp : ∀ i : ι, w i ⁻¹' Kᶜ = ∅ := fun i ↦ by
      ext x; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      obtain ⟨k₀, hk₀K⟩ := hK_ne
      have hd0 : dist (w i x) (w i k₀) ≤ 0 := by
        simpa [← hr0_eq] using (hw.lipschitzWith i).dist_le_mul x k₀
      rw [dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)]
      exact hwiK i (mem_image_of_mem _ hk₀K)
    have hcon := congrArg (fun (m : Measure X) ↦ m Kᶜ) hμ_eq
    rw [finset_sum_measure_apply] at hcon
    change μ Kᶜ = 0
    rw [hcon]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hwi_meas i)
      hK_comp.isClosed.measurableSet.compl, hpre_emp i, measure_empty, mul_zero]
  · let F : ℝ → Set X := fun c ↦ {y : X | c ≤ Metric.infDist y K}
    have hKc_eq : Kᶜ = ⋃ n : ℕ, F (1 / ((n : ℝ) + 1)) := by
      ext y; simp only [mem_compl_iff, mem_iUnion]
      rw [← hK_comp.isClosed.closure_eq, ← (Metric.infDist_pos_iff_notMem_closure hK_ne).symm]
      constructor
      · intro hpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, by simpa [F] using hn.le⟩
      · rintro ⟨n, hn⟩
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact lt_of_lt_of_le h1 hn
    change μ Kᶜ = 0
    rw [hKc_eq]
    exact measure_iUnion_null fun n ↦
      infDist_ge_measure_eq_zero hr0_pos hw hμ hK_ne hwiK (by positivity)

private lemma isIFSInvariantMeasure_pushforward_bernoulli [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] {r₀ : ℝ≥0}
    {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {π : (ℕ → ι) → X}
    (hπ_meas : let _ : MeasurableSpace ι := ⊤; Measurable π)
    (hπ_prep : ∀ (i : ι) (ω : ℕ → ι), π (seqPrepend i ω) = w i (π ω)) :
    let _ : MeasurableSpace ι := ⊤
    IsIFSInvariantMeasure w p ((bernoulliSymMeasure p).map π) := by
  let _ : MeasurableSpace ι := ⊤
  have hπ_meas' : Measurable π := hπ_meas
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let μ₀ : Measure X := P.map π
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hπ_meas'.aemeasurable).mpr hP_prob
  refine ⟨hμ₀_prob, hp0, hp1, ?_⟩
  have hP_eq := bernoulliSymMeasure_eq_sum_map_seqPrepend hp0 hp1
  ext A hA
  rw [show μ₀ A = P (π ⁻¹' A) from Measure.map_apply hπ_meas' hA,
    show P (π ⁻¹' A) = (∑ i : ι, ENNReal.ofReal (p i) • P.map (seqPrepend i)) (π ⁻¹' A) from
      congrArg (fun (m : Measure (ℕ → ι)) ↦ m _) hP_eq,
    finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_meas : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
    measurable_pi_iff.mpr fun n ↦ by
      cases n with
      | zero => simp only [seqPrepend_zero]; exact measurable_const
      | succ k => simp only [seqPrepend_succ]; exact measurable_pi_apply k
  have hwi_meas : Measurable (w i) := (hw.lipschitzWith i).continuous.measurable
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hi_meas (hπ_meas' hA), Measure.map_apply hwi_meas hA,
    show μ₀ (w i ⁻¹' A) = P (π ⁻¹' (w i ⁻¹' A)) from Measure.map_apply hπ_meas' (hwi_meas hA)]
  congr 2; ext ω; simp [hπ_prep i ω]

private lemma exists_iifsMarkovOp_fixedPoint_of_isIFSInvariantMeasure [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r₀ : ℝ≥0} {w : ι → X → X} (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ}
    {K : Set X} (hK : K = (hw.attractor : Set X)) (hK_comp : IsCompact K)
    (w_sub : ι → hw.attractor → hw.attractor)
    (hw_sub_val : ∀ i (x : hw.attractor), (w_sub i x : X) = w i x.val)
    (hcont_sub : Continuous (Function.uncurry w_sub))
    (p_proba : ProbabilityMeasure ι)
    (hp_meas : (p_proba : Measure ι) = ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i)
    {m : Measure X} (hm : IsIFSInvariantMeasure w p m) :
    ∃ m_sub : ProbabilityMeasure hw.attractor,
      (m_sub : Measure hw.attractor).map Subtype.val = m ∧
      iifsMarkovOp w_sub hcont_sub.measurable p_proba m_sub = m_sub := by
  have hemb : MeasurableEmbedding (Subtype.val : hw.attractor → X) :=
    MeasurableEmbedding.subtypeVal (hK ▸ hK_comp).isClosed.measurableSet
  have hm_compl : m (hw.attractor : Set X)ᶜ = 0 := measure_compl_attractor_eq_zero hw hm
  obtain ⟨hm_prob, _, _, hm_eq⟩ := hm
  let m_sub_raw : Measure hw.attractor := m.comap Subtype.val
  have hm_sub_prob : IsProbabilityMeasure m_sub_raw := ⟨by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    have hadd := measure_add_measure_compl (hK ▸ hK_comp).isClosed.measurableSet (μ := m)
    change m (hw.attractor : Set X) + m (hw.attractor : Set X)ᶜ = m univ at hadd
    rw [hm_compl, add_zero, measure_univ] at hadd
    exact hadd⟩
  let m_sub : ProbabilityMeasure hw.attractor := ⟨m_sub_raw, hm_sub_prob⟩
  refine ⟨m_sub, ?_, ?_⟩
  · ext A hA
    rw [Measure.map_apply hemb.measurable hA]
    change m.comap Subtype.val (Subtype.val ⁻¹' A) = m A
    rw [hemb.comap_apply]
    have himgA : (Subtype.val : hw.attractor → X) '' (Subtype.val ⁻¹' A) =
        A ∩ (hw.attractor : Set X) := by
      ext y; simp [and_comm]
    rw [himgA]
    have hinter : m (A ∩ (hw.attractor : Set X)) + m (A \ (hw.attractor : Set X)) = m A :=
      measure_inter_add_sdiff A (hK ▸ hK_comp).isClosed.measurableSet
    rw [measure_mono_null (fun x (hx : x ∈ A \ (hw.attractor : Set X)) ↦ hx.2) hm_compl,
      add_zero] at hinter
    exact hinter
  · refine Subtype.ext (Measure.ext fun B hB ↦ ?_)
    change ((iifsMarkovOp w_sub hcont_sub.measurable p_proba m_sub :
      ProbabilityMeasure hw.attractor) : Measure hw.attractor) B = m_sub_raw B
    rw [coe_iifsMarkovOp, Measure.map_apply hcont_sub.measurable hB,
      Measure.prod_apply (hcont_sub.measurable hB)]
    change ∫⁻ i : ι, m_sub_raw (Prod.mk i ⁻¹' (Function.uncurry w_sub ⁻¹' B))
      ∂(p_proba : Measure ι) = m_sub_raw B
    have hlint : ∫⁻ i : ι, m_sub_raw (Prod.mk i ⁻¹' (Function.uncurry w_sub ⁻¹' B))
        ∂(p_proba : Measure ι) =
        ∑ i : ι, ENNReal.ofReal (p i) * m_sub_raw (w_sub i ⁻¹' B) := by
      rw [hp_meas, show (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) =
          Measure.sum (fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac i) from
          (Measure.sum_fintype _).symm, lintegral_sum_measure, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]; rfl
    rw [hlint]
    have hterm : ∀ i : ι, m_sub_raw (w_sub i ⁻¹' B) = m (w i ⁻¹' (Subtype.val '' B)) := fun i ↦ by
      dsimp [m_sub_raw]
      rw [hemb.comap_apply]
      have himg_eq : (Subtype.val : hw.attractor → X) '' (w_sub i ⁻¹' B) =
          w i ⁻¹' (Subtype.val '' B) ∩ (hw.attractor : Set X) := by
        ext y
        constructor
        · rintro ⟨x, hxB, rfl⟩
          exact ⟨⟨w_sub i x, hxB, hw_sub_val i x⟩, x.property⟩
        · rintro ⟨⟨z, hzB, hzw⟩, hyK⟩
          refine ⟨⟨y, hyK⟩, ?_, rfl⟩
          have hzeq : w_sub i ⟨y, hyK⟩ = z := Subtype.ext ((hw_sub_val i ⟨y, hyK⟩).trans hzw.symm)
          change w_sub i ⟨y, hyK⟩ ∈ B
          rwa [hzeq]
      rw [himg_eq]
      have hadd := measure_inter_add_sdiff (w i ⁻¹' (Subtype.val '' B))
        (hK ▸ hK_comp).isClosed.measurableSet (μ := m)
      rw [measure_mono_null
        (fun x (hx : x ∈ w i ⁻¹' (Subtype.val '' B) \ (hw.attractor : Set X)) ↦ hx.2) hm_compl,
        add_zero] at hadd
      exact hadd
    simp_rw [hterm]
    have hcon := congrArg (fun (μ' : Measure X) ↦ μ' (Subtype.val '' B)) hm_eq
    rw [finset_sum_measure_apply] at hcon
    have hsum_eq : ∑ i : ι, ENNReal.ofReal (p i) * m (w i ⁻¹' (Subtype.val '' B)) =
        m (Subtype.val '' B) := by
      rw [hcon]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply (hw.lipschitzWith i).continuous.measurable
          (hemb.measurableSet_image.mpr hB)]
    rw [hsum_eq, ← hemb.comap_apply]

/-- **Existence and uniqueness of the IFS invariant measure**: for every finite hyperbolic IFS
on a complete metric space and every probability vector $p$, there exists a unique Borel
probability measure $\mu$ satisfying $\mu = \sum_{i \in \iota} p_i (w_i)_* \mu$. -/
theorem existsUnique_isIFSInvariantMeasure [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃! μ : Measure X, IsIFSInvariantMeasure w p μ := by
  let _ : TopologicalSpace ι := ⊥
  have hι_discTop : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤
  have hι_discMeas : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  -- Step 1: Construct `μ₀ = π_* P_p` on the attractor and verify `IsIFSInvariantMeasure w p μ₀`.
  let K : Set X := (hw.attractor : Set X)
  obtain ⟨hK_comp, hK_ne, hK_eq⟩ := attractor_set_props hw K rfl
  have hwiK : ∀ i : ι, w i '' K ⊆ K := fun i ↦
    (subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset
  have hlip' : ∀ i : ι, LipschitzWith (Real.toNNReal (r₀ : ℝ)) (w i) := fun i ↦ by
    simpa using hw.lipschitzWith i
  obtain ⟨π, hπ_range, hπ_prep, hπ_app, _⟩ :=
    exists_compact_codingMap_of_lipschitz (fun _ ↦ r₀.coe_nonneg) (fun _ ↦ hw.lt_one)
      hlip' hK_comp hK_ne hK_eq
  have hπ_meas : Measurable π :=
    measurable_compact_codingMap_of_lipschitz (fun _ ↦ r₀.coe_nonneg) (fun _ ↦ hw.lt_one)
      hlip' hK_comp hK_ne π hπ_app (fun ω ↦ hπ_range ▸ mem_range_self ω)
  let μ₀ : Measure X := (bernoulliSymMeasure p).map π
  have hμ₀_inv : IsIFSInvariantMeasure w p μ₀ :=
    isIFSInvariantMeasure_pushforward_bernoulli hw hp0 hp1 hπ_meas hπ_prep
  -- Step 2: Restrict any invariant measure to `K` as a fixed point of `iifsMarkovOp` and apply
  -- Mendivil's contraction uniqueness theorem.
  let K_sub := hw.attractor
  have hK_sub_comp : CompactSpace K_sub := isCompact_iff_compactSpace.mp hK_comp
  have hK_sub_ne : Nonempty K_sub := hK_ne.to_subtype
  let w_sub : ι → K_sub → K_sub := fun i x ↦ ⟨w i x.val, hwiK i (mem_image_of_mem _ x.property)⟩
  have hcont_sub : Continuous (Function.uncurry w_sub) := by
    rw [continuous_iff_continuousAt]; rintro ⟨i, x⟩
    have hi_open : ({i} : Set ι) ∈ 𝓝 i := isOpen_discrete _ |>.mem_nhds rfl
    have hcont_i : Continuous (fun y : K_sub ↦ w_sub i y) :=
      Continuous.subtype_mk ((hw.lipschitzWith i).continuous.comp continuous_subtypeVal) _
    exact (hcont_i.continuousAt.comp continuousAt_snd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (prod_mem_nhds hi_open univ_mem) fun q hq ↦ by
        have hqi : q.1 = i := hq.1
        simp [Function.uncurry, hqi])
  let p_meas : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  let p_proba : ProbabilityMeasure ι :=
    ⟨p_meas, isProbabilityMeasure_bernoulliMarginal hp0 hp1⟩
  have hc_avg : IsContractiveOnAverageWith (r₀ : ℝ) w_sub p_proba := by
    have hint_eq : (∫ _ : ι, (r₀ : ℝ) ∂(p_proba : Measure ι)) = (r₀ : ℝ) := by
      simp [integral_const, Measure.real_def]
    rw [← hint_eq]
    exact isContractiveOnAverageWith_of_lipschitzWith hcont_sub (K := fun _ ↦ r₀)
      (fun i x y ↦ (hw.lipschitzWith i).edist_le_mul x.val y.val)
      (integrable_const _) (by simpa [hint_eq] using hw.lt_one)
  refine ⟨μ₀, hμ₀_inv, fun ν hν ↦ ?_⟩
  obtain ⟨μ₀_sub, hμ₀_push, hμ₀_fp⟩ :=
    exists_iifsMarkovOp_fixedPoint_of_isIFSInvariantMeasure hw rfl hK_comp w_sub
      (fun _ _ ↦ rfl) hcont_sub p_proba rfl hμ₀_inv
  obtain ⟨ν_sub, hν_push, hν_fp⟩ :=
    exists_iifsMarkovOp_fixedPoint_of_isIFSInvariantMeasure hw rfl hK_comp w_sub
      (fun _ _ ↦ rfl) hcont_sub p_proba rfl hν
  have heq_sub : ν_sub = μ₀_sub :=
    (eq_mendivilHutchinsonMeasure_of_iifsMarkovOp_eq hcont_sub hc_avg hν_fp).trans
      (eq_mendivilHutchinsonMeasure_of_iifsMarkovOp_eq hcont_sub hc_avg hμ₀_fp).symm
  rw [← hν_push, ← hμ₀_push, heq_sub]

private lemma wordProd_mul_measure_le_wordMap_image [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] {r₀ : ℝ≥0} {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} {μ : Measure X}
    (hμ : IsIFSInvariantMeasure w p μ) (u : Word ι) {A : Set X} (hA : IsCompact A) :
    ENNReal.ofReal (wordProd p u) * μ A ≤ μ (wordMap w u '' A) := by
  obtain ⟨_, hp0, _, hμ_eq⟩ := hμ
  induction u with
  | nil => simp
  | cons i t ih =>
    have htA_comp : IsCompact (wordMap w t '' A) :=
      hA.image (continuous_wordMap (fun j ↦ (hw.lipschitzWith j).continuous) t)
    have hwi_comp : IsCompact (w i '' (wordMap w t '' A)) :=
      htA_comp.image (hw.lipschitzWith i).continuous
    have hcon := congrArg (fun (m : Measure X) ↦ m (w i '' (wordMap w t '' A))) hμ_eq
    rw [finset_sum_measure_apply] at hcon
    have hstep1 : ENNReal.ofReal (p i) * μ (wordMap w t '' A) ≤
        μ (w i '' (wordMap w t '' A)) := by
      calc ENNReal.ofReal (p i) * μ (wordMap w t '' A)
          ≤ ENNReal.ofReal (p i) * μ (w i ⁻¹' (w i '' (wordMap w t '' A))) :=
            mul_le_mul_of_nonneg_left (measure_mono (subset_preimage_image _ _)) zero_le
        _ ≤ ∑ j : ι, ENNReal.ofReal (p j) * μ (w j ⁻¹' (w i '' (wordMap w t '' A))) :=
            Finset.single_le_sum
              (f := fun j : ι ↦ ENNReal.ofReal (p j) * μ (w j ⁻¹' (w i '' (wordMap w t '' A))))
              (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        _ = μ (w i '' (wordMap w t '' A)) := by
            rw [hcon]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_apply, smul_eq_mul,
              Measure.map_apply (hw.lipschitzWith j).continuous.measurable
                hwi_comp.isClosed.measurableSet]
    rw [wordMap_cons, image_comp, wordProd_cons, ENNReal.ofReal_mul (hp0 i), mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le).trans hstep1

/-- **Positive ball measure on the attractor**: if $p_i > 0$ for every $i \in \iota$ and $\mu$ is
an invariant measure of a hyperbolic IFS, then every open ball centered at any point of the
attractor has strictly positive $\mu$-measure. -/
theorem ball_pos_of_isIFSInvariantMeasure [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {μ : Measure X}
    (hμ : IsIFSInvariantMeasure w p μ) {x : X} (hx : x ∈ (hw.attractor : Set X))
    {ε : ℝ} (hε : 0 < ε) :
    0 < μ (Metric.ball x ε) := by
  have hμ_compl0 : μ (hw.attractor : Set X)ᶜ = 0 := measure_compl_attractor_eq_zero hw hμ
  have hμ_prob : IsProbabilityMeasure μ := hμ.1
  let K : Set X := (hw.attractor : Set X)
  obtain ⟨hK_comp, hK_ne, hK_eq⟩ := attractor_set_props hw K rfl
  have hlip' : ∀ i : ι, LipschitzWith (Real.toNNReal (r₀ : ℝ)) (w i) := fun i ↦ by
    simpa using hw.lipschitzWith i
  obtain ⟨π, hπ_range, _, hπ_app, _⟩ :=
    exists_compact_codingMap_of_lipschitz (fun _ ↦ r₀.coe_nonneg) (fun _ ↦ hw.lt_one)
      hlip' hK_comp hK_ne hK_eq
  have hx_range : x ∈ Set.range π := hπ_range.symm ▸ hx
  obtain ⟨ω, rfl⟩ := hx_range
  have htend : Tendsto (fun n : ℕ ↦ (r₀ : ℝ) ^ n * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r₀.coe_nonneg hw.lt_one).mul_const _
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let v : Word ι := seqRestrict ω n
  have hπ_in_cell : π ω ∈ wordMap w v '' K := by
    have hcon := hπ_app v (seqShift^[n] ω)
    rw [seqAppendWord_seqRestrict_seqShift] at hcon
    exact ⟨π (seqShift^[n] ω), hπ_range ▸ mem_range_self _, hcon.symm⟩
  have hcell_sub : wordMap w v '' K ⊆ Metric.ball (π ω) ε := by
    intro y hy
    rw [Metric.mem_ball]
    have hbd : Bornology.IsBounded (wordMap w v '' K) :=
      (lipschitzWith_wordMap_wordProd (fun _ ↦ r₀.coe_nonneg) hlip' v).isBounded_image
        hK_comp.isBounded
    have hdiam : Metric.diam (wordMap w v '' K) ≤ (r₀ : ℝ) ^ n * Metric.diam K := by
      simpa [v, length_seqRestrict, wordProd_def] using
        diam_wordMap_image_le (fun _ ↦ r₀.coe_nonneg) hlip' hK_comp.isBounded v
    exact ((Metric.dist_le_diam_of_mem hbd hy hπ_in_cell).trans hdiam).trans_lt (hn n le_rfl)
  have hμK_one : μ K = 1 := by
    have hadd := measure_add_measure_compl hK_comp.isClosed.measurableSet (μ := μ)
    rw [hμ_compl0, add_zero, measure_univ] at hadd
    exact hadd
  have hpos_v : 0 < ENNReal.ofReal (wordProd p v) := ENNReal.ofReal_pos.mpr (wordProd_pos hp_pos v)
  have hcell_pos : 0 < μ (wordMap w v '' K) := by
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (wordProd p v) * 1 := by simpa using hpos_v
      _ = ENNReal.ofReal (wordProd p v) * μ K := by rw [hμK_one]
      _ ≤ μ (wordMap w v '' K) := wordProd_mul_measure_le_wordMap_image hw hμ v hK_comp
  exact hcell_pos.trans_le (measure_mono hcell_sub)

/-- **Topological support characterization of the IFS invariant measure**: when $p_i > 0$ for all
$i \in \iota$, a point $x \in X$ lies in the topological support of $\mu$ (every open ball around
$x$ has positive measure) if and only if $x$ belongs to the Hutchinson attractor. -/
theorem support_eq_attractor_of_isIFSInvariantMeasure [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [Nonempty ι] {r₀ : ℝ≥0} {w : ι → X → X}
    (hw : IsHyperbolicIFSWith r₀ w) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {μ : Measure X}
    (hμ : IsIFSInvariantMeasure w p μ) (x : X) :
    (∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball x ε)) ↔ x ∈ (hw.attractor : Set X) := by
  refine ⟨fun hall ↦ ?_, fun hx ε hε ↦ ball_pos_of_isIFSInvariantMeasure hw hp_pos hμ hx hε⟩
  by_contra hxK
  let K : Set X := (hw.attractor : Set X)
  have hK_eq_ifs : K = (hw.isHyperbolicIFS.attractor : Set X) :=
    congrArg SetLike.coe hw.attractor_eq
  have hK_comp : IsCompact K := hK_eq_ifs ▸ hw.isHyperbolicIFS.attractor.isCompact
  have hopen : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hopen x hxK
  have hzero : μ (Metric.ball x ε) = 0 :=
    measure_mono_null hball_sub (measure_compl_attractor_eq_zero hw hμ)
  exact (hall ε hε).ne' hzero

end IFSInvariantMeasures

end Dynamics
