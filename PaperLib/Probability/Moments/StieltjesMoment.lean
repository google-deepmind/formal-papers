module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace

/-!
# Stieltjes Moment Representations and Berg–Durán's Reciprocal Moment Theorem

This module develops Stieltjes moment representations on $[0, \infty)$ (`ℝ` with zero mass on
$(-\infty, 0)$, together with Borel probability pushforwards to `ℝ≥0`), proves Berg–Durán's
reciprocal-factorial Stieltjes–Hausdorff moment theorem, and establishes the shifted
Stieltjes-to-Hausdorff bridge and rational square-root Stieltjes kernel integral:

1. **Stieltjes moment representations**: `MeasureTheory.RepresentsStieltjesMoment`, cone closure
   (zero, addition, nonnegative scaling, finite sums, Dirac masses, positive scaling pushforwards),
   equivalence with Hankel positive semidefiniteness of $(s_{j+k})$ and $(s_{j+k+1})$ via
   `exists_measure_Ici_stieltjes_moments_iff`, and Borel probability pushforwards to `ℝ≥0` via
   `Real.toNNReal` (`MeasureTheory.exists_probMeasure_nnreal_of_representsStieltjesMoment`).
2. **Reciprocal-factorial sequences and Berg–Durán's theorem**:
   `ProbabilityTheory.recipFactorialSeq` defined by
   $s_n = (\prod_{k < n} b_k)^{-1}$ and Berg–Durán's theorem
   (`ProbabilityTheory.exists_representsStieltjesMoment_recipFactorialSeq`,
   `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq`, and
   `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_of_isCompletelyMonotoneSeq`),
   proved by stripping any atom at $0$, approximating on $(0, 1]$ by dyadic step measures, and
   expanding finite approximations of discrete reciprocal-factorial sequences into finite positive
   mixtures of log-normal distributions.
3. **Shifted Stieltjes-to-Hausdorff bridge and rational square-root kernel**:
   `TauCeti.RepresentsStieltjes.exists_representsHausdorffMoment_shift` representing
   $n \mapsto f(n + 1)$ as a Hausdorff moment sequence on $[0, 1]$ when $f$ is a Stieltjes
   function without singular pole ($a = 0$), and `MeasureTheory.integral_sq_div_add_sq_mul_quad_Ioi`
   evaluating $\int_0^\infty \frac{w^2}{(w^2 + \alpha^2)(\beta^2 + 4\omega^2 w^2)}\,\mathrm{d}w$.
4. **Benchmark witnesses**: positive Lebesgue witness yielding factorial moments $n!$ on `ℝ≥0`, and
   negative geometric witness $b_n = 2^n$ violating both Hausdorff representability and Hankel
   positivity of its reciprocal-factorial sequence $2^{-n(n-1)/2}$.

## Main declarations

- `MeasureTheory.RepresentsStieltjesMoment`, `MeasureTheory.representsStieltjesMoment_def`,
  `MeasureTheory.representsStieltjesMoment_iff`,
  `MeasureTheory.exists_representsStieltjesMoment_iff`,
  `MeasureTheory.exists_probMeasure_nnreal_of_representsStieltjesMoment`.
- `ProbabilityTheory.recipFactorialSeq`, `ProbabilityTheory.recipFactorialSeq_zero`,
  `ProbabilityTheory.recipFactorialSeq_succ`, `ProbabilityTheory.recipFactorialSeq_pos`.
- `ProbabilityTheory.exists_representsStieltjesMoment_recipFactorialSeq`,
  `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq`,
  `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_of_isCompletelyMonotoneSeq`.
- `TauCeti.RepresentsStieltjes.exists_representsHausdorffMoment_shift`,
  `MeasureTheory.integral_sq_div_add_sq_mul_quad_Ioi`.
- `ProbabilityTheory.recipFactorialSeq_inv_add_one`,
  `ProbabilityTheory.exists_probMeasure_nnreal_factorial`,
  `ProbabilityTheory.not_exists_representsHausdorffMoment_two_pow`,
  `ProbabilityTheory.recipFactorialSeq_two_pow`,
  `ProbabilityTheory.recipFactorialSeq_two_pow_hankel_gap`,
  `ProbabilityTheory.not_isHankelPosSemidef_recipFactorialSeq_two_pow`,
  `ProbabilityTheory.not_exists_representsStieltjesMoment_recipFactorialSeq_two_pow`.

## References

* G. G. Amosov, A. S. Mokeev, A. N. Pechen, *On the construction of a quantum channel
  corresponding to non-commutative graph for a qubit interacting with quantum oscillator*,
  arXiv:2403.06733 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Stieltjes moment representations on `[0, ∞)` and `ℝ≥0` pushforwards -/

namespace MeasureTheory

/-- A Borel measure $\rho$ on $\mathbb{R}$ represents $s : \mathbb{N} \to \mathbb{R}$ as a
Stieltjes moment sequence if $\rho$ is finite, assigns zero measure to $(-\infty, 0)$, and has
finite power moments $\int_{\mathbb{R}} u^m\,d\rho(u) = s_m$ for all $m \in \mathbb{N}$. -/
def RepresentsStieltjesMoment (ρ : Measure ℝ) (s : ℕ → ℝ) : Prop :=
  IsFiniteMeasure ρ ∧ ρ (Iio 0) = 0 ∧
    ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) ρ ∧ ∫ u : ℝ, u ^ m ∂ρ = s m

/-- Definitional unfolding of `RepresentsStieltjesMoment`. -/
lemma representsStieltjesMoment_def (ρ : Measure ℝ) (s : ℕ → ℝ) :
    RepresentsStieltjesMoment ρ s =
      (IsFiniteMeasure ρ ∧ ρ (Iio 0) = 0 ∧
        ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) ρ ∧ ∫ u : ℝ, u ^ m ∂ρ = s m) :=
  rfl

/-- Characterization of `RepresentsStieltjesMoment ρ s`. -/
@[simp, grind =]
theorem representsStieltjesMoment_iff {ρ : Measure ℝ} {s : ℕ → ℝ} :
    RepresentsStieltjesMoment ρ s ↔
      IsFiniteMeasure ρ ∧ ρ (Iio 0) = 0 ∧
        ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) ρ ∧ ∫ u : ℝ, u ^ m ∂ρ = s m :=
  Iff.rfl

namespace RepresentsStieltjesMoment

/-- A Stieltjes representing measure on $\mathbb{R}$ is finite. -/
theorem isFiniteMeasure {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) : IsFiniteMeasure ρ := h.1

/-- A Stieltjes representing measure assigns measure zero to $(-\infty, 0)$. -/
theorem measure_Iio_zero {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) : ρ (Iio 0) = 0 := h.2.1

/-- Every monomial $u \mapsto u^m$ is integrable under a Stieltjes representing measure. -/
theorem integrable_pow {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) (m : ℕ) : Integrable (fun u : ℝ ↦ u ^ m) ρ :=
  (h.2.2 m).1

/-- The $m$-th power moment of a Stieltjes representing measure equals $s_m$. -/
theorem integral_pow_eq {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) (m : ℕ) : ∫ u : ℝ, u ^ m ∂ρ = s m :=
  (h.2.2 m).2

/-- Every Stieltjes representing measure also represents the same sequence in the Hamburger sense.
-/
theorem representsHamburgerMoment {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) : RepresentsHamburgerMoment ρ s :=
  ⟨h.1, h.2.2⟩

/-- If `RepresentsStieltjesMoment ρ s` and $s_0 = 1$, then $\rho$ is a probability measure. -/
theorem isProbabilityMeasure {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) (hs0 : s 0 = 1) : IsProbabilityMeasure ρ := by
  have := h.isFiniteMeasure
  refine isProbabilityMeasure_iff_real.mpr ?_
  have h0 := h.integral_pow_eq 0
  simpa [hs0] using h0

/-- The zero measure represents the zero Stieltjes moment sequence. -/
protected theorem zero : RepresentsStieltjesMoment (0 : Measure ℝ) 0 :=
  ⟨inferInstance, by simp, fun _ ↦ ⟨integrable_zero_measure, by simp⟩⟩

/-- Addition of Stieltjes representing measures adds their moment sequences. -/
protected theorem add {ρ₁ ρ₂ : Measure ℝ} {s₁ s₂ : ℕ → ℝ}
    (h₁ : RepresentsStieltjesMoment ρ₁ s₁) (h₂ : RepresentsStieltjesMoment ρ₂ s₂) :
    RepresentsStieltjesMoment (ρ₁ + ρ₂) (s₁ + s₂) := by
  have := h₁.isFiniteMeasure
  have := h₂.isFiniteMeasure
  refine ⟨inferInstance, by simp [h₁.measure_Iio_zero, h₂.measure_Iio_zero], fun m ↦ ?_⟩
  refine ⟨(h₁.integrable_pow m).add_measure (h₂.integrable_pow m), ?_⟩
  rw [integral_add_measure (h₁.integrable_pow m) (h₂.integrable_pow m),
    h₁.integral_pow_eq m, h₂.integral_pow_eq m, Pi.add_apply]

/-- Scaling a Stieltjes representing measure by `ENNReal.ofReal c` ($c \ge 0$) scales its moment
sequence by $c$. -/
protected theorem smul {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) {c : ℝ} (hc : 0 ≤ c) :
    RepresentsStieltjesMoment (ENNReal.ofReal c • ρ) (fun m ↦ c * s m) := by
  have := h.isFiniteMeasure
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • ρ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ)⟩
  refine ⟨hfin, by simp [h.measure_Iio_zero], fun m ↦ ?_⟩
  refine ⟨(h.integrable_pow m).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, h.integral_pow_eq m]

/-- Finite sums of Stieltjes representing measures represent the pointwise sums of their moment
sequences. -/
protected theorem sum {ι : Type*} (J : Finset ι) {ρ : ι → Measure ℝ} {s : ι → ℕ → ℝ}
    (h : ∀ i ∈ J, RepresentsStieltjesMoment (ρ i) (s i)) :
    RepresentsStieltjesMoment (∑ i ∈ J, ρ i) (fun m ↦ ∑ i ∈ J, s i m) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using RepresentsStieltjesMoment.zero
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := (h i (Finset.mem_insert_self i J)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    refine ⟨h1.isFiniteMeasure, h1.measure_Iio_zero, fun m ↦ ⟨h1.integrable_pow m, ?_⟩⟩
    rw [h1.integral_pow_eq m, Pi.add_apply]
    change s i m + ∑ x ∈ J, s x m = ∑ x ∈ insert i J, s x m
    rw [Finset.sum_insert hi]

/-- The Dirac measure $\delta_a$ at $a \ge 0$ represents $m \mapsto a^m$ as a Stieltjes moment
sequence. -/
protected theorem dirac {a : ℝ} (ha : 0 ≤ a) :
    RepresentsStieltjesMoment (Measure.dirac a) (fun m ↦ a ^ m) := by
  refine ⟨inferInstance, ?_, fun m ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.mpr ha]
  · exact integral_dirac' (fun u : ℝ ↦ u ^ m) a (continuous_id.pow m).stronglyMeasurable

/-- Pushing a Stieltjes representing measure forward by $u \mapsto c u$ ($c \ge 0$) scales the
$m$-th moment by $c^m$. -/
protected theorem map_const_mul {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) {c : ℝ} (hc : 0 ≤ c) :
    RepresentsStieltjesMoment (ρ.map (fun u : ℝ ↦ c * u)) (fun m ↦ c ^ m * s m) := by
  have := h.isFiniteMeasure
  have hmeas : Measurable (fun u : ℝ ↦ c * u) := measurable_const_mul c
  refine ⟨inferInstance, ?_, fun m ↦ ?_⟩
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    refine measure_mono_null (fun u (hu : c * u < 0) ↦ ?_) h.measure_Iio_zero
    by_contra hu_nonneg
    exact absurd (mul_nonneg hc (not_lt.mp hu_nonneg)) (not_le.mpr hu)
  · have hint : Integrable (fun u : ℝ ↦ (c * u) ^ m) ρ := by
      simpa only [mul_pow] using (h.integrable_pow m).const_mul (c ^ m)
    refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr hint, ?_⟩
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul, h.integral_pow_eq m]

/-- A Stieltjes representing sequence is Hankel positive semidefinite. -/
theorem isHankelPosSemidef {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) : IsHankelPosSemidef s :=
  h.representsHamburgerMoment.isHankelPosSemidef

/-- The shifted sequence $m \mapsto s_{m + 1}$ of a Stieltjes representing sequence is Hankel
positive semidefinite. -/
theorem isHankelPosSemidef_shift {ρ : Measure ℝ} {s : ℕ → ℝ}
    (h : RepresentsStieltjesMoment ρ s) : IsHankelPosSemidef (fun m ↦ s (m + 1)) := by
  exact ((exists_measure_Ici_stieltjes_moments_iff (s := s)).mp ⟨ρ, h⟩).2

end RepresentsStieltjesMoment

/-- **Stieltjes's moment theorem on $[0, \infty)$**: a sequence $s : \mathbb{N} \to \mathbb{R}$
admits a Stieltjes representing measure on $\mathbb{R}$ if and only if both $(s_{j+k})$ and
$(s_{j+k+1})$ are Hankel positive semidefinite. -/
theorem exists_representsStieltjesMoment_iff {s : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ s) ↔
      (∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k) * c j * c k) ∧
        ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k + 1) * c j * c k :=
  exists_measure_Ici_stieltjes_moments_iff

/-- Pushing a Stieltjes representing measure $\rho$ with $s_0 = 1$ forward along `Real.toNNReal`
produces a Borel probability measure $\rho_0$ on `ℝ≥0` with matching power moments. -/
theorem exists_probMeasure_nnreal_of_representsStieltjesMoment {ρ : Measure ℝ} {s : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ s) (hs0 : s 0 = 1) :
    ∃ ρ₀ : Measure ℝ≥0, IsProbabilityMeasure ρ₀ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ₀ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ₀ = s n := by
  have := hρ.isFiniteMeasure
  have hprob : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure hs0
  have hmeas : Measurable Real.toNNReal := measurable_real_toNNReal
  have hmap_prob : IsProbabilityMeasure (ρ.map Real.toNNReal) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨ρ.map Real.toNNReal, hmap_prob, fun n ↦ ?_⟩
  have hae : ∀ᵐ u ∂ρ, 0 ≤ u := by
    rw [ae_iff]
    simpa [not_le, ← Iio_def] using hρ.measure_Iio_zero
  have hcongr : (fun u : ℝ ↦ ((Real.toNNReal u : ℝ≥0) : ℝ) ^ n) =ᵐ[ρ] fun u : ℝ ↦ u ^ n :=
    hae.mono fun u hu ↦ by dsimp only; rw [Real.coe_toNNReal u hu]
  have haesm : AEStronglyMeasurable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) (ρ.map Real.toNNReal) :=
    (NNReal.continuous_coe.pow n).aestronglyMeasurable
  refine ⟨(integrable_map_measure haesm hmeas.aemeasurable).mpr
    ((hρ.integrable_pow n).congr hcongr.symm), ?_⟩
  rw [integral_map hmeas.aemeasurable haesm, integral_congr_ae hcongr, hρ.integral_pow_eq n]

end MeasureTheory

/-! ### 2. Reciprocal-factorial sequences and log-normal Stieltjes moments -/

namespace ProbabilityTheory

/-- Reciprocal-factorial sequence $s_n = (\prod_{k < n} b_k)^{-1}$ associated to $b : \mathbb{N}
\to \mathbb{R}$. -/
def recipFactorialSeq (b : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ (∏ k ∈ Finset.range n, b k)⁻¹

/-- Definitional unfolding of `recipFactorialSeq`. -/
lemma recipFactorialSeq_def (b : ℕ → ℝ) :
    recipFactorialSeq b = fun n ↦ (∏ k ∈ Finset.range n, b k)⁻¹ :=
  rfl

/-- Pointwise evaluation of `recipFactorialSeq`. -/
lemma recipFactorialSeq_apply (b : ℕ → ℝ) (n : ℕ) :
    recipFactorialSeq b n = (∏ k ∈ Finset.range n, b k)⁻¹ :=
  rfl

/-- At $n = 0$, the empty product gives `recipFactorialSeq b 0 = 1`. -/
@[simp, grind =]
theorem recipFactorialSeq_zero (b : ℕ → ℝ) : recipFactorialSeq b 0 = 1 := by
  simp [recipFactorialSeq]

/-- Recurrence relation `recipFactorialSeq b (n + 1) = recipFactorialSeq b n * (b n)⁻¹`. -/
@[simp, grind =]
theorem recipFactorialSeq_succ (b : ℕ → ℝ) (n : ℕ) :
    recipFactorialSeq b (n + 1) = recipFactorialSeq b n * (b n)⁻¹ := by
  simp only [recipFactorialSeq, Finset.prod_range_succ, mul_inv]

/-- Positivity of `recipFactorialSeq b` when all $b_n > 0$. -/
theorem recipFactorialSeq_pos {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 < b n) (n : ℕ) :
    0 < recipFactorialSeq b n := by
  rw [recipFactorialSeq_apply]
  exact inv_pos.mpr (Finset.prod_pos fun k _ ↦ hb k)

private lemma nat_sq_sub_div_two_eq (n : ℕ) :
    (((n * (n - 1) / 2 : ℕ) : ℝ)) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  rw [Nat.cast_div hdvd (by norm_num)]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]; push_cast; ring

private lemma representsStieltjesMoment_logNormal {α β : ℝ} (hα : 0 < α) (hβ : 1 ≤ β) :
    RepresentsStieltjesMoment
      ((gaussianReal (Real.log α - Real.log β / 2) ⟨Real.log β, Real.log_nonneg hβ⟩).map Real.exp)
      (fun n : ℕ ↦ α ^ n * β ^ (n * (n - 1) / 2)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let μ : ℝ := Real.log α - Real.log β / 2
  let v : ℝ≥0 := ⟨Real.log β, Real.log_nonneg hβ⟩
  have hfin : IsFiniteMeasure ((gaussianReal μ v).map Real.exp) := inferInstance
  refine ⟨hfin, ?_, fun n ↦ ?_⟩
  · rw [Measure.map_apply measurable_exp measurableSet_Iio]
    have hpre : Real.exp ⁻¹' Iio (0 : ℝ) = ∅ := by
      ext x; simp [(Real.exp_pos x).not_gt]
    simp [hpre]
  · have hint : Integrable (fun x : ℝ ↦ Real.exp x ^ n) (gaussianReal μ v) := by
      simpa only [← exp_natCast_mul] using
        integrable_exp_mul_gaussianReal (μ := μ) (v := v) (n : ℝ)
    refine ⟨(integrable_map_measure (by fun_prop) measurable_exp.aemeasurable).mpr hint, ?_⟩
    rw [integral_map measurable_exp.aemeasurable (by fun_prop)]
    have hmgf : ∫ x : ℝ, Real.exp x ^ n ∂gaussianReal μ v =
        mgf (fun x : ℝ ↦ x) (gaussianReal μ v) (n : ℝ) := by
      rw [mgf]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [← exp_natCast_mul, mul_comm (n : ℝ) x]
    rw [hmgf, mgf_fun_id_gaussianReal]
    dsimp only
    have hv_coe : (v : ℝ) = Real.log β := rfl
    have hexp_eq : μ * (n : ℝ) + (v : ℝ) * (n : ℝ) ^ 2 / 2 =
        (n : ℝ) * Real.log α + ((n * (n - 1) / 2 : ℕ) : ℝ) * Real.log β := by
      rw [nat_sq_sub_div_two_eq, hv_coe]
      dsimp only [μ]
      ring
    rw [hexp_eq, Real.exp_add, exp_natCast_mul, exp_natCast_mul,
      Real.exp_log hα, Real.exp_log hβ_pos]

/-! ### 3. Berg–Durán's Stieltjes–Hausdorff reciprocal moment theorem -/

private lemma hankel_recipFactorialSeq_discrete {m : ℕ} (p r : Fin (m + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hr : ∀ j, 0 < r j) (hr_last : r (Fin.last m) ≤ 1)
    (hr_mono : StrictMono r) :
    let b : ℕ → ℝ := fun n ↦ ∑ j : Fin (m + 1), p j * r j ^ n
    IsHankelPosSemidef (recipFactorialSeq b) ∧
      IsHankelPosSemidef (fun n ↦ recipFactorialSeq b (n + 1)) := by
  intro b
  let p_m : ℝ := p (Fin.last m)
  let r_m : ℝ := r (Fin.last m)
  have hp_m : 0 < p_m := hp (Fin.last m)
  have hr_m : 0 < r_m := hr (Fin.last m)
  let w : Fin m → ℝ := fun j ↦ p j.castSucc / p_m
  let q : Fin m → ℝ := fun j ↦ r j.castSucc / r_m
  have hw_pos : ∀ j : Fin m, 0 < w j := fun j ↦ div_pos (hp j.castSucc) hp_m
  have hq_pos : ∀ j : Fin m, 0 < q j := fun j ↦ div_pos (hr j.castSucc) hr_m
  have hq_lt : ∀ j : Fin m, q j < 1 := fun j ↦
    (div_lt_one hr_m).mpr (hr_mono (Fin.castSucc_lt_last j))
  let A : ℕ → ℝ := fun l ↦ 1 + ∑ j : Fin m, w j * q j ^ l
  have hA_ge_one : ∀ l : ℕ, 1 ≤ A l := fun l ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw_pos j).le (pow_nonneg (hq_pos j).le l))
  have hb_eq : ∀ k : ℕ, b k = p_m * r_m ^ k * A k := by
    intro k
    dsimp only [b, A, w, q]
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ j : Fin m, p j.castSucc * r j.castSucc ^ k) =
        p_m * r_m ^ k * ∑ j : Fin m, (p j.castSucc / p_m) * (r j.castSucc / r_m) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow]
      field_simp [hp_m.ne', hr_m.ne']
    rw [hsum]
    ring
  let P : ℕ → ℝ := fun n ↦ ∏ l ∈ Finset.range n, A l
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦
    Finset.prod_pos fun l _ ↦ lt_of_lt_of_le zero_lt_one (hA_ge_one l)
  have hs_eq : ∀ n : ℕ, recipFactorialSeq b n =
      (p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2) * (P n)⁻¹ := by
    intro n
    rw [recipFactorialSeq_apply]
    have hprod : (∏ k ∈ Finset.range n, b k) =
        p_m ^ n * r_m ^ (n * (n - 1) / 2) * P n := by
      simp_rw [hb_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hpow_sum : (∏ k ∈ Finset.range n, r_m ^ k) = r_m ^ (n * (n - 1) / 2) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
      rw [hpow_sum]
    rw [hprod, inv_pow, inv_pow]
    ring
  let coeff : ℕ → Option (Fin m) → ℝ := fun t a ↦
    Option.elim a 1 (fun j ↦ w j * q j ^ t)
  let base : Option (Fin m) → ℝ := fun a ↦
    Option.elim a 1 q
  have hcoeff_pos : ∀ t a, 0 < coeff t a := by
    intro t a
    rcases a with none | j
    · exact zero_lt_one
    · exact mul_pos (hw_pos j) (pow_pos (hq_pos j) t)
  have hbase_pos : ∀ a, 0 < base a := by
    rintro (none | j)
    · exact zero_lt_one
    · exact hq_pos j
  have hRM_rep : ∀ M : ℕ, ∃ ρ_M : Measure ℝ,
      RepresentsStieltjesMoment ρ_M (fun n ↦ recipFactorialSeq b n * P (n + M)) := by
    intro M
    let C_M : (Fin M → Option (Fin m)) → ℝ := fun φ ↦ ∏ t : Fin M, coeff (t : ℕ) (φ t)
    let B_M : (Fin M → Option (Fin m)) → ℝ := fun φ ↦ ∏ t : Fin M, base (φ t)
    have hC_pos : ∀ φ, 0 < C_M φ := fun φ ↦ Finset.prod_pos fun t _ ↦ hcoeff_pos (t : ℕ) (φ t)
    have hB_pos : ∀ φ, 0 < B_M φ := fun φ ↦ Finset.prod_pos fun t _ ↦ hbase_pos (φ t)
    let ρ_φ : (Fin M → Option (Fin m)) → Measure ℝ := fun φ ↦
      (gaussianReal (Real.log (B_M φ * p_m⁻¹) - Real.log r_m⁻¹ / 2)
        ⟨Real.log r_m⁻¹, Real.log_nonneg ((one_le_inv₀ hr_m).mpr hr_last)⟩).map Real.exp
    have hρ_φ : ∀ φ, RepresentsStieltjesMoment (ρ_φ φ)
        (fun n : ℕ ↦ (B_M φ * p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2)) := fun φ ↦
      representsStieltjesMoment_logNormal (mul_pos (hB_pos φ) (inv_pos.mpr hp_m))
        ((one_le_inv₀ hr_m).mpr hr_last)
    refine ⟨∑ φ : Fin M → Option (Fin m), ENNReal.ofReal (C_M φ) • ρ_φ φ, ?_⟩
    have hsum_rep := RepresentsStieltjesMoment.sum (Finset.univ : Finset (Fin M → Option (Fin m)))
      fun φ _ ↦ (hρ_φ φ).smul (hC_pos φ).le
    refine ⟨hsum_rep.isFiniteMeasure, hsum_rep.measure_Iio_zero, fun n ↦
      ⟨hsum_rep.integrable_pow n, ?_⟩⟩
    rw [hsum_rep.integral_pow_eq n]
    have hexp_prod : (∑ φ : Fin M → Option (Fin m),
        C_M φ * ((B_M φ * p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2))) =
        (p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2) *
          ∏ t : Fin M, A (n + (t : ℕ)) := by
      have hfactor : (∑ φ : Fin M → Option (Fin m),
          C_M φ * ((B_M φ * p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2))) =
          (p_m⁻¹) ^ n * (r_m⁻¹) ^ (n * (n - 1) / 2) *
            ∑ φ : Fin M → Option (Fin m), ∏ t : Fin M, (coeff (t : ℕ) (φ t) * base (φ t) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        dsimp only [C_M, B_M]
        have hprod_split : (∏ t : Fin M, coeff (t : ℕ) (φ t) * base (φ t) ^ n) =
            (∏ t : Fin M, coeff (t : ℕ) (φ t)) * ∏ t : Fin M, base (φ t) ^ n :=
          Finset.prod_mul_distrib
        rw [hprod_split, mul_pow, ← Finset.prod_pow]
        ring
      rw [hfactor, ← Fintype.prod_sum (fun (t : Fin M) (a : Option (Fin m)) ↦
        coeff (t : ℕ) a * base a ^ n)]
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_option]
      dsimp only [coeff, base, A]
      simp only [Option.elim_none, Option.elim_some, one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.add_comm]
    rw [hexp_prod]
    have hP_add : P (n + M) = P n * ∏ t : Fin M, A (n + (t : ℕ)) := by
      dsimp only [P]
      rw [Finset.prod_range_add, Fin.prod_univ_eq_prod_range (fun t ↦ A (n + t)) M]
    dsimp only
    rw [hs_eq n, hP_add]
    have hPn_ne : P n ≠ 0 := (hP_pos n).ne'
    field_simp [hPn_ne]
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun l ↦ by
    dsimp only [P]
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos l).le (hA_ge_one l)
  have hP_bdd : BddAbove (Set.range P) := by
    refine ⟨Real.exp (∑ j : Fin m, w j * (1 - q j)⁻¹), ?_⟩
    rintro _ ⟨L, rfl⟩
    have hprod_le : P L ≤ ∏ l ∈ Finset.range L, Real.exp (∑ j : Fin m, w j * q j ^ l) := by
      induction L with
      | zero => simp [P]
      | succ L ih =>
        dsimp only [P]
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hstep : A L ≤ Real.exp (∑ j : Fin m, w j * q j ^ L) := by
          dsimp only [A]
          rw [add_comm 1]
          exact Real.add_one_le_exp _
        exact mul_le_mul ih hstep (zero_le_one.trans (hA_ge_one L))
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    refine hprod_le.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos j).le
    rw [geom_sum_eq (hq_lt j).ne]
    have hsub_pos : 0 < 1 - q j := sub_pos.mpr (hq_lt j)
    rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hsub_pos, inv_mul_cancel₀ hsub_pos.ne']
    linarith [pow_nonneg (hq_pos j).le L]
  let P_inf : ℝ := ⨆ L : ℕ, P L
  have hP_tendsto : Tendsto P atTop (𝓝 P_inf) := tendsto_atTop_ciSup hP_mono hP_bdd
  have hP_inf_pos : 0 < P_inf := by
    have h0 : P 0 = 1 := by simp [P]
    exact zero_lt_one.trans_le (h0 ▸ le_ciSup hP_bdd 0)
  have hlim_seq : ∀ n : ℕ,
      Tendsto (fun M : ℕ ↦ recipFactorialSeq b n * P (n + M)) atTop
        (𝓝 (recipFactorialSeq b n * P_inf)) := fun n ↦ by
    refine (tendsto_const_nhds.mul (hP_tendsto.comp (tendsto_add_atTop_nat n))).congr fun M ↦ ?_
    rw [Nat.add_comm]
    rfl
  refine ⟨fun N c ↦ ?_, fun N c ↦ ?_⟩
  · have hM_nonneg : ∀ M : ℕ,
        0 ≤ ∑ j : Fin N, ∑ k : Fin N, (recipFactorialSeq b (j + k) * P ((j + k) + M)) * c j * c k :=
      fun M ↦ (hRM_rep M).choose_spec.isHankelPosSemidef N c
    have htend_quad : Tendsto
        (fun M : ℕ ↦ ∑ j : Fin N, ∑ k : Fin N,
          (recipFactorialSeq b (j + k) * P ((j + k) + M)) * c j * c k)
        atTop
        (𝓝 (∑ j : Fin N, ∑ k : Fin N,
          (recipFactorialSeq b (j + k) * P_inf) * c j * c k)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        ((hlim_seq (j + k)).mul_const (c j)).mul_const (c k)
    have hlim_nonneg := ge_of_tendsto htend_quad (Eventually.of_forall hM_nonneg)
    have hfac : (∑ j : Fin N, ∑ k : Fin N,
        (recipFactorialSeq b (j + k) * P_inf) * c j * c k) =
        P_inf * ∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq b (j + k) * c j * c k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac] at hlim_nonneg
    exact nonneg_of_mul_nonneg_right hlim_nonneg hP_inf_pos
  · have hM_nonneg : ∀ M : ℕ,
        0 ≤ ∑ j : Fin N, ∑ k : Fin N,
          (recipFactorialSeq b (j + k + 1) * P ((j + k + 1) + M)) * c j * c k :=
      fun M ↦ (hRM_rep M).choose_spec.isHankelPosSemidef_shift N c
    have htend_quad : Tendsto
        (fun M : ℕ ↦ ∑ j : Fin N, ∑ k : Fin N,
          (recipFactorialSeq b (j + k + 1) * P ((j + k + 1) + M)) * c j * c k)
        atTop
        (𝓝 (∑ j : Fin N, ∑ k : Fin N,
          (recipFactorialSeq b (j + k + 1) * P_inf) * c j * c k)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        ((hlim_seq (j + k + 1)).mul_const (c j)).mul_const (c k)
    have hlim_nonneg := ge_of_tendsto htend_quad (Eventually.of_forall hM_nonneg)
    have hfac : (∑ j : Fin N, ∑ k : Fin N,
        (recipFactorialSeq b (j + k + 1) * P_inf) * c j * c k) =
        P_inf * ∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq b (j + k + 1) * c j * c k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac] at hlim_nonneg
    exact nonneg_of_mul_nonneg_right hlim_nonneg hP_inf_pos

private lemma pow_sub_pow_le_mul (n : ℕ) {t x : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x ^ n - t ^ n ∧ x ^ n - t ^ n ≤ (n : ℝ) * (x - t) := by
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ ht0 htx n), ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hx0 : 0 ≤ x := ht0.trans htx
    have h1 : x * (x ^ n - t ^ n) ≤ 1 * ((n : ℝ) * (x - t)) :=
      mul_le_mul hx1 ih (sub_nonneg.mpr (pow_le_pow_left₀ ht0 htx n)) zero_le_one
    have h2 : (x - t) * t ^ n ≤ (x - t) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 (htx.trans hx1)) (sub_nonneg.mpr htx)
    calc
      x ^ (n + 1) - t ^ (n + 1)
          = x * (x ^ n - t ^ n) + (x - t) * t ^ n := by ring
      _ ≤ 1 * ((n : ℝ) * (x - t)) + (x - t) * 1 := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * (x - t) := by push_cast; ring

private lemma integrable_pow_unitInterval (ν : Measure unitInterval) [IsFiniteMeasure ν] (n : ℕ) :
    Integrable (fun t : unitInterval ↦ (t : ℝ) ^ n) ν :=
  (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma exists_representsStieltjesMoment_recipFactorialSeq_of_prob_noAtom
    (ν : Measure unitInterval) [IsProbabilityMeasure ν] (hν0 : ν {(0 : unitInterval)} = 0) :
    let b : ℕ → ℝ := fun n ↦ ∫ t : unitInterval, (t : ℝ) ^ n ∂ν
    ∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ (recipFactorialSeq b) := by
  intro b
  have hae_pos : ∀ᵐ (t : unitInterval) ∂ν, 0 < (t : ℝ) := by
    have hset : {t : unitInterval | ¬ t ≠ (0 : unitInterval)} = {(0 : unitInterval)} := by
      ext t; simp
    have h0 : ∀ᵐ (t : unitInterval) ∂ν, t ≠ (0 : unitInterval) := by
      rw [ae_iff, hset]
      exact hν0
    exact h0.mono fun t ht ↦ lt_of_le_of_ne t.property.1 (fun h ↦ ht (Subtype.ext h.symm))
  have hmeas_Ioi_unit : ν {t : unitInterval | (0 : ℝ) < (t : ℝ)} = 1 := by
    have hmeas : MeasurableSet {t : unitInterval | (0 : ℝ) < (t : ℝ)} :=
      measurableSet_lt measurable_const measurable_subtypeVal
    have hcompl : {t : unitInterval | (0 : ℝ) < (t : ℝ)}ᶜ = {(0 : unitInterval)} := by
      ext t
      rw [mem_compl_iff, mem_ofPred_eq, not_lt, mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun h ↦ le_antisymm h t.property.1, fun h ↦ h.le⟩
    have huniv : ν {t : unitInterval | (0 : ℝ) < (t : ℝ)} + ν {(0 : unitInterval)} =
        ν (Set.univ : Set unitInterval) := by
      rw [← hcompl]
      exact measure_add_measure_compl hmeas
    rw [hν0, add_zero, measure_univ] at huniv
    exact huniv
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by
    dsimp only [b]
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ pow_nonneg t.property.1 n) (integrable_pow_unitInterval ν n)]
    have hsub : {t : unitInterval | (0 : ℝ) < (t : ℝ)} ⊆
        Function.support (fun t : unitInterval ↦ (t : ℝ) ^ n) :=
      fun t ht ↦ ne_of_gt (pow_pos ht n)
    have hpos_meas : 0 < ν {t : unitInterval | (0 : ℝ) < (t : ℝ)} := by
      rw [hmeas_Ioi_unit]; exact zero_lt_one
    exact lt_of_lt_of_le hpos_meas (measure_mono hsub)
  let dyadicI : ∀ M : ℕ, Fin (2 ^ M) → Set unitInterval := fun M q ↦
    Subtype.val ⁻¹' Ioc ((q : ℝ) / (2 : ℝ) ^ M) (((q : ℝ) + 1) / (2 : ℝ) ^ M)
  have hI_meas : ∀ M q, MeasurableSet (dyadicI M q) := fun M q ↦
    measurableSet_Ioc.preimage measurable_subtypeVal
  have hI_disj : ∀ M,
      Pairwise (fun q₁ q₂ : Fin (2 ^ M) ↦ Disjoint (dyadicI M q₁) (dyadicI M q₂)) := by
    intro M q₁ q₂ hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((q₁ : ℝ) + 1) / (2 : ℝ) ^ M ≤ (q₂ : ℝ) / (2 : ℝ) ^ M := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      exact absurd (ht1.2.trans hle) (not_le.mpr ht2.1)
    · have hle : ((q₂ : ℝ) + 1) / (2 : ℝ) ^ M ≤ (q₁ : ℝ) / (2 : ℝ) ^ M := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      exact absurd (ht2.2.trans hle) (not_le.mpr ht1.1)
  have hI_cover : ∀ M : ℕ,
      (⋃ q : Fin (2 ^ M), dyadicI M q) = {t : unitInterval | (0 : ℝ) < (t : ℝ)} := by
    intro M
    ext t
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq1, _⟩
      exact lt_of_le_of_lt (by positivity) hq1
    · intro ht
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      let k : ℕ := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ M)
      have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (mul_pos ht h2M)
      have hk2 : k ≤ 2 ^ M := Nat.ceil_le.mpr (by
        simpa using mul_le_of_le_one_left h2M.le t.property.2)
      refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hcast, div_lt_iff₀ h2M]
        have hlt_ceil : ((k - 1 : ℕ) : ℝ) < (t : ℝ) * (2 : ℝ) ^ M :=
          Nat.lt_ceil.mp (Nat.sub_lt hk1 zero_lt_one)
        linarith
      · have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        rw [hcast, le_div_iff₀ h2M]
        exact Nat.le_ceil _
  let b_M : ℕ → ℕ → ℝ := fun M n ↦
    ∑ q : Fin (2 ^ M), ν.real (dyadicI M q) * (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n
  have hbM_hankel : ∀ M : ℕ,
      IsHankelPosSemidef (recipFactorialSeq (b_M M)) ∧
        IsHankelPosSemidef (fun n ↦ recipFactorialSeq (b_M M) (n + 1)) := by
    intro M
    let S : Finset (Fin (2 ^ M)) := Finset.univ.filter (fun q ↦ 0 < ν.real (dyadicI M q))
    have hsum_univ : ∑ q : Fin (2 ^ M), ν.real (dyadicI M q) = 1 := by
      have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ M))) (dyadicI M) :=
        fun q₁ _ q₂ _ hne ↦ hI_disj M hne
      rw [← measureReal_biUnion_finset hdisj (fun q _ ↦ hI_meas M q)]
      have hunion : (⋃ x ∈ (Finset.univ : Finset (Fin (2 ^ M))), dyadicI M x) =
          {t : unitInterval | (0 : ℝ) < (t : ℝ)} := by
        simpa [Finset.mem_univ] using hI_cover M
      rw [hunion, measureReal_def, hmeas_Ioi_unit, ENNReal.toReal_one]
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hzero : ∑ q : Fin (2 ^ M), ν.real (dyadicI M q) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hnot : ¬ (0 < ν.real (dyadicI M q)) := fun hpos ↦ by
          have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpos⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty q hmem
        exact le_antisymm (not_lt.mp hnot) measureReal_nonneg
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hS_ne.card_pos.ne'
    let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hm
    let p : Fin (m + 1) → ℝ := fun j ↦ ν.real (dyadicI M (e j).val)
    let r : Fin (m + 1) → ℝ := fun j ↦ (((e j).val : ℝ) + 1) / (2 : ℝ) ^ M
    have hp_pos : ∀ j, 0 < p j := fun j ↦ (Finset.mem_filter.mp (e j).property).2
    have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp only [r]; positivity
    have hr_last : r (Fin.last m) ≤ 1 := by
      dsimp only [r]
      rw [div_le_one (by positivity)]
      exact_mod_cast (e (Fin.last m)).val.isLt
    have hr_mono : StrictMono r := fun j₁ j₂ hj ↦ by
      dsimp only [r]
      gcongr
      exact e.strictMono hj
    have hbM_eq : b_M M = fun n ↦ ∑ j : Fin (m + 1), p j * r j ^ n := by
      ext n
      dsimp only [b_M, p, r]
      have hS_sub : ∑ q : Fin (2 ^ M), ν.real (dyadicI M q) * (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n =
          ∑ q ∈ S, ν.real (dyadicI M q) * (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ ?_
        have h0 : ν.real (dyadicI M q) = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpos⟩))
            measureReal_nonneg
        simp [h0]
      rw [hS_sub, ← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp e.toEquiv (fun q : S ↦
        ν.real (dyadicI M q.val) * (((q.val : ℝ) + 1) / (2 : ℝ) ^ M) ^ n)).symm
    rw [hbM_eq]
    exact hankel_recipFactorialSeq_discrete p r hp_pos hr_pos hr_last hr_mono
  have hbM_bound : ∀ M n : ℕ,
      0 ≤ b_M M n - b n ∧ b_M M n - b n ≤ (n : ℝ) / (2 : ℝ) ^ M := by
    intro M n
    have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ M))) (dyadicI M) :=
      fun q₁ _ q₂ _ hne ↦ hI_disj M hne
    have hb_eq : b n = ∑ q : Fin (2 ^ M), ∫ t in dyadicI M q, (t : ℝ) ^ n ∂ν := by
      dsimp only [b]
      have hbi := integral_iUnion_fintype (fun q ↦ hI_meas M q) (hI_disj M)
        fun q ↦ (integrable_pow_unitInterval ν n).integrableOn
      rw [← hbi, hI_cover M]
      have hmeas_pos : MeasurableSet {t : unitInterval | (0 : ℝ) < (t : ℝ)} :=
        measurableSet_lt measurable_const measurable_subtypeVal
      have hcompl : {t : unitInterval | (0 : ℝ) < (t : ℝ)}ᶜ = {(0 : unitInterval)} := by
        ext t
        rw [mem_compl_iff, mem_ofPred_eq, not_lt, mem_singleton_iff, Subtype.ext_iff]
        exact ⟨fun h ↦ le_antisymm h t.property.1, fun h ↦ h.le⟩
      have hsplit := integral_add_measure
        (μ := ν.restrict {t : unitInterval | (0 : ℝ) < (t : ℝ)})
        (ν := ν.restrict {t : unitInterval | (0 : ℝ) < (t : ℝ)}ᶜ)
        (integrable_pow_unitInterval ν n).restrict
        (integrable_pow_unitInterval ν n).restrict
      rw [Measure.restrict_add_restrict_compl hmeas_pos, hcompl,
        Measure.restrict_singleton, hν0, zero_smul, integral_zero_measure, add_zero] at hsplit
      exact hsplit
    have hbM_eq : b_M M n =
        ∑ q : Fin (2 ^ M), ∫ _ in dyadicI M q, (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n ∂ν := by
      dsimp only [b_M]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul]
    rw [hbM_eq, hb_eq, ← Finset.sum_sub_distrib]
    have hq_diff : ∀ q : Fin (2 ^ M),
        0 ≤ (∫ _ in dyadicI M q, (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n ∂ν) -
          (∫ t in dyadicI M q, (t : ℝ) ^ n ∂ν) ∧
        (∫ _ in dyadicI M q, (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n ∂ν) -
          (∫ t in dyadicI M q, (t : ℝ) ^ n ∂ν) ≤
          ν.real (dyadicI M q) * ((n : ℝ) / (2 : ℝ) ^ M) := by
      intro q
      rw [← integral_sub (integrable_const _).integrableOn
        (integrable_pow_unitInterval ν n).integrableOn]
      have hx1 : (((q : ℝ) + 1) / (2 : ℝ) ^ M) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast q.isLt
      have hae_q : ∀ᵐ t ∂(ν.restrict (dyadicI M q)), t ∈ dyadicI M q :=
        ae_restrict_mem (hI_meas M q)
      refine ⟨integral_nonneg_of_ae (hae_q.mono fun t ht ↦ ?_), ?_⟩
      · exact (pow_sub_pow_le_mul n t.property.1 ht.2 hx1).1
      · have hle_ae :
            (fun t : unitInterval ↦ (((q : ℝ) + 1) / (2 : ℝ) ^ M) ^ n - (t : ℝ) ^ n)
              ≤ᵐ[ν.restrict (dyadicI M q)] fun _ ↦ (n : ℝ) / (2 : ℝ) ^ M :=
          hae_q.mono fun t ht ↦ by
            have hsub := (pow_sub_pow_le_mul n t.property.1 ht.2 hx1).2
            have hdist : (((q : ℝ) + 1) / (2 : ℝ) ^ M) - (t : ℝ) ≤ 1 / (2 : ℝ) ^ M := by
              have h1 := ht.1
              linarith [show (((q : ℝ) + 1) / (2 : ℝ) ^ M) - (q : ℝ) / (2 : ℝ) ^ M =
                1 / (2 : ℝ) ^ M by ring]
            exact hsub.trans
              ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n)).trans_eq (by ring))
        refine (integral_mono_ae ((integrable_const _).sub
          (integrable_pow_unitInterval ν n)).integrableOn (integrable_const _).integrableOn
          hle_ae).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul]
    refine ⟨Finset.sum_nonneg fun q _ ↦ (hq_diff q).1, ?_⟩
    refine (Finset.sum_le_sum fun q _ ↦ (hq_diff q).2).trans ?_
    rw [← Finset.sum_mul, ← measureReal_biUnion_finset hdisj (fun q _ ↦ hI_meas M q)]
    have hunion : (⋃ x ∈ (Finset.univ : Finset (Fin (2 ^ M))), dyadicI M x) =
        {t : unitInterval | (0 : ℝ) < (t : ℝ)} := by
      simpa [Finset.mem_univ] using hI_cover M
    rw [hunion, measureReal_def, hmeas_Ioi_unit, ENNReal.toReal_one, one_mul]
  have hbM_tendsto : ∀ n : ℕ, Tendsto (fun M : ℕ ↦ b_M M n) atTop (𝓝 (b n)) := by
    intro n
    have hupper : Tendsto (fun M : ℕ ↦ b n + (n : ℝ) / (2 : ℝ) ^ M) atTop (𝓝 (b n)) := by
      have h0 : Tendsto (fun M : ℕ ↦ (n : ℝ) * ((1 / 2 : ℝ) ^ M)) atTop (𝓝 ((n : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      rw [mul_zero] at h0
      simpa [div_eq_mul_inv, one_div, inv_pow] using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun M ↦ sub_nonneg.mp (hbM_bound M n).1)
      (fun M ↦ sub_le_iff_le_add'.mp (hbM_bound M n).2)
  have hsM_tendsto : ∀ n : ℕ,
      Tendsto (fun M : ℕ ↦ recipFactorialSeq (b_M M) n) atTop (𝓝 (recipFactorialSeq b n)) := by
    intro n
    simp_rw [recipFactorialSeq_apply]
    refine (tendsto_finsetProd (Finset.range n) fun k _ ↦ hbM_tendsto k).inv₀ ?_
    exact (Finset.prod_pos fun k _ ↦ hb_pos k).ne'
  refine exists_representsStieltjesMoment_iff.mpr ⟨fun N c ↦ ?_, fun N c ↦ ?_⟩
  · have htend : Tendsto
        (fun M : ℕ ↦ ∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq (b_M M) (j + k) * c j * c k)
        atTop (𝓝 (∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq b (j + k) * c j * c k)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        ((hsM_tendsto (j + k)).mul_const (c j)).mul_const (c k)
    exact ge_of_tendsto htend (Eventually.of_forall fun M ↦ (hbM_hankel M).1 N c)
  · have htend : Tendsto
        (fun M : ℕ ↦ ∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq (b_M M) (j + k + 1) * c j * c k)
        atTop (𝓝 (∑ j : Fin N, ∑ k : Fin N, recipFactorialSeq b (j + k + 1) * c j * c k)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        ((hsM_tendsto (j + k + 1)).mul_const (c j)).mul_const (c k)
    exact ge_of_tendsto htend (Eventually.of_forall fun M ↦ (hbM_hankel M).2 N c)

/-- **Berg–Durán's Stieltjes–Hausdorff reciprocal moment theorem (real half-line form)**: for any
finite Borel measure $\nu$ on $[0, 1]$ (`unitInterval`) whose power moments
$b_n = \int_{[0, 1]} t^n\,d\nu(t)$ satisfy $b_n > 0$ for all $n \in \mathbb{N}$, there exists a
Borel probability measure $\rho$ on $\mathbb{R}$ with $\rho((-\infty, 0)) = 0$ representing
$s_n = (\prod_{k < n} b_k)^{-1}$ (`recipFactorialSeq b`). -/
theorem exists_representsStieltjesMoment_recipFactorialSeq (ν : Measure unitInterval)
    [IsFiniteMeasure ν]
    (hb : ∀ n : ℕ, 0 < ∫ t : unitInterval, (t : ℝ) ^ n ∂ν) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      RepresentsStieltjesMoment ρ
        (recipFactorialSeq fun n : ℕ ↦ ∫ t : unitInterval, (t : ℝ) ^ n ∂ν) := by
  let b : ℕ → ℝ := fun n ↦ ∫ t : unitInterval, (t : ℝ) ^ n ∂ν
  let ν₁ : Measure unitInterval := ν.restrict {(0 : unitInterval)}ᶜ
  let M₁ : ℝ := ν₁.real Set.univ
  have hν₁_zero : ν₁ {(0 : unitInterval)} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    simp
  have hb_succ_eq : ∀ k : ℕ, b (k + 1) = ∫ t : unitInterval, (t : ℝ) ^ (k + 1) ∂ν₁ := by
    intro k
    have hsplit := integral_add_measure
      (μ := ν.restrict {(0 : unitInterval)}) (ν := ν.restrict {(0 : unitInterval)}ᶜ)
      (integrable_pow_unitInterval ν (k + 1)).restrict
      (integrable_pow_unitInterval ν (k + 1)).restrict
    rw [Measure.restrict_add_restrict_compl (measurableSet_singleton (0 : unitInterval))] at hsplit
    have hdirac : ∫ t : unitInterval, (t : ℝ) ^ (k + 1) ∂(ν.restrict {(0 : unitInterval)}) = 0 := by
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]
      simp
    have h1 : b (k + 1) =
        (∫ t : unitInterval, (t : ℝ) ^ (k + 1) ∂(ν.restrict {(0 : unitInterval)})) +
          ∫ t : unitInterval, (t : ℝ) ^ (k + 1) ∂ν₁ := hsplit
    rw [hdirac, zero_add] at h1
    exact h1
  have hM₁_pos : 0 < M₁ := by
    have hb1_le : b 1 ≤ M₁ := by
      rw [hb_succ_eq 0]
      simp only [M₁]
      refine (integral_mono (integrable_pow_unitInterval ν₁ 1) (integrable_const 1)
        fun t ↦ by simpa using t.property.2).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_one]
    exact lt_of_lt_of_le (hb 1) hb1_le
  let ν_norm : Measure unitInterval := ENNReal.ofReal M₁⁻¹ • ν₁
  have hν_norm_prob : IsProbabilityMeasure ν_norm := by
    refine isProbabilityMeasure_iff_real.mpr ?_
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hM₁_pos.le), ← measureReal_def,
      inv_mul_cancel₀ hM₁_pos.ne']
  have hν_norm_zero : ν_norm {(0 : unitInterval)} = 0 := by
    simp [ν_norm, hν₁_zero]
  obtain ⟨ρ_norm, hρ_norm⟩ :=
    exists_representsStieltjesMoment_recipFactorialSeq_of_prob_noAtom ν_norm hν_norm_zero
  let b_norm : ℕ → ℝ := fun n ↦ ∫ t : unitInterval, (t : ℝ) ^ n ∂ν_norm
  have hb_norm_zero : b_norm 0 = 1 := by
    dsimp only [b_norm]
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    have h1 : ν_norm Set.univ = 1 := measure_univ
    rw [measureReal_def, h1, ENNReal.toReal_one]
  have hb_norm_succ : ∀ k : ℕ, b_norm (k + 1) = M₁⁻¹ * b (k + 1) := by
    intro k
    dsimp only [b_norm]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hM₁_pos.le),
      smul_eq_mul, ← hb_succ_eq k]
  have hM₁_le_b0 : M₁ ≤ b 0 := by
    have hsplit : ν.real Set.univ =
        (ν.restrict {(0 : unitInterval)}).real Set.univ + ν₁.real Set.univ := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply,
        Measure.restrict_add_restrict_compl (measurableSet_singleton (0 : unitInterval))]
    have hb0 : b 0 = ν.real Set.univ := by
      simp only [b, pow_zero, integral_const, smul_eq_mul, mul_one]
    linarith [measureReal_nonneg (μ := ν.restrict {(0 : unitInterval)}) (s := Set.univ)]
  let α : ℝ := M₁ / b 0
  have hα_pos : 0 < α := div_pos hM₁_pos (hb 0)
  have hα_le_one : α ≤ 1 := (div_le_one (hb 0)).mpr hM₁_le_b0
  let ρ : Measure ℝ :=
    ENNReal.ofReal (1 - α) • Measure.dirac 0 +
      ENNReal.ofReal α • (ρ_norm.map (fun u : ℝ ↦ M₁⁻¹ * u))
  have hρ_rep : RepresentsStieltjesMoment ρ (recipFactorialSeq b) := by
    have hdirac_rep : RepresentsStieltjesMoment (ENNReal.ofReal (1 - α) • Measure.dirac 0)
        (fun m ↦ (1 - α) * (0 : ℝ) ^ m) :=
      (RepresentsStieltjesMoment.dirac le_rfl).smul (sub_nonneg.mpr hα_le_one)
    have hmap_rep : RepresentsStieltjesMoment
        (ENNReal.ofReal α • (ρ_norm.map (fun u : ℝ ↦ M₁⁻¹ * u)))
        (fun m ↦ α * ((M₁⁻¹) ^ m * recipFactorialSeq b_norm m)) :=
      (hρ_norm.map_const_mul (inv_nonneg.mpr hM₁_pos.le)).smul hα_pos.le
    have hadd_rep := hdirac_rep.add hmap_rep
    refine ⟨hadd_rep.isFiniteMeasure, hadd_rep.measure_Iio_zero, fun n ↦
      ⟨hadd_rep.integrable_pow n, ?_⟩⟩
    rw [hadd_rep.integral_pow_eq n, Pi.add_apply]
    rcases n with _ | m
    · simp only [pow_zero, mul_one, recipFactorialSeq_zero]
      ring
    · rw [zero_pow (Nat.succ_ne_zero m), mul_zero, zero_add]
      have hprod_norm : (∏ k ∈ Finset.range (m + 1), b_norm k) =
          (M₁⁻¹) ^ m * ∏ k ∈ Finset.range m, b (k + 1) := by
        rw [Finset.prod_range_succ', hb_norm_zero, mul_one]
        simp_rw [hb_norm_succ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hprod_b : (∏ k ∈ Finset.range (m + 1), b k) =
          b 0 * ∏ k ∈ Finset.range m, b (k + 1) := by
        rw [Finset.prod_range_succ' b m, mul_comm _ (b 0)]
      rw [recipFactorialSeq_apply, hprod_norm, recipFactorialSeq_apply, hprod_b]
      have hb0_ne : b 0 ≠ 0 := (hb 0).ne'
      have hM₁_ne : M₁ ≠ 0 := hM₁_pos.ne'
      have hprod_ne : (∏ k ∈ Finset.range m, b (k + 1)) ≠ 0 :=
        (Finset.prod_pos fun k _ ↦ hb (k + 1)).ne'
      dsimp only [α]
      simp only [pow_succ', mul_inv, inv_pow, inv_inv]
      field_simp [hb0_ne, hM₁_ne, hprod_ne]
  exact ⟨ρ, hρ_rep.isProbabilityMeasure (recipFactorialSeq_zero b), hρ_rep⟩

/-- **Berg–Durán's Stieltjes–Hausdorff reciprocal moment theorem (`ℝ≥0` probability measure
form)**: for any finite Borel measure $\nu$ on $[0, 1]$ (`unitInterval`) with all power moments
$b_n = \int_{[0, 1]} t^n\,d\nu(t) > 0$, there exists a Borel probability measure $\rho_0$ on
`ℝ≥0` whose $n$-th moment equals $(\prod_{k < n} b_k)^{-1}$ for every $n \in \mathbb{N}$. -/
theorem exists_probMeasure_nnreal_recipFactorialSeq (ν : Measure unitInterval)
    [IsFiniteMeasure ν]
    (hb : ∀ n : ℕ, 0 < ∫ t : unitInterval, (t : ℝ) ^ n ∂ν) :
    ∃ ρ₀ : Measure ℝ≥0, IsProbabilityMeasure ρ₀ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ₀ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ₀ =
          (∏ k ∈ Finset.range n, ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)⁻¹ := by
  obtain ⟨ρ, _, hρ⟩ := exists_representsStieltjesMoment_recipFactorialSeq ν hb
  exact exists_probMeasure_nnreal_of_representsStieltjesMoment hρ (recipFactorialSeq_zero _)

/-- **Berg–Durán's Stieltjes–Hausdorff reciprocal moment theorem (completely monotone sequence
form)**: for any strictly positive completely monotone sequence $b : \mathbb{N} \to \mathbb{R}$,
its reciprocal-factorial sequence `recipFactorialSeq b` is the moment sequence of a Borel
probability measure $\rho_0$ on `ℝ≥0`. -/
theorem exists_probMeasure_nnreal_recipFactorialSeq_of_isCompletelyMonotoneSeq
    {b : ℕ → ℝ} (hb : TauCeti.IsCompletelyMonotoneSeq b) (hb_pos : ∀ n : ℕ, 0 < b n) :
    ∃ ρ₀ : Measure ℝ≥0, IsProbabilityMeasure ρ₀ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ₀ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ₀ = recipFactorialSeq b n := by
  obtain ⟨ν, _, hν⟩ := TauCeti.exists_representsHausdorffMoment_of_isCompletelyMonotoneSeq hb
  have := hν.isFiniteMeasure
  have hb_int : ∀ n : ℕ, 0 < ∫ t : unitInterval, (t : ℝ) ^ n ∂ν := fun n ↦
    (hν.integral_pow_eq n).symm ▸ hb_pos n
  obtain ⟨ρ₀, hprob, hmom⟩ := exists_probMeasure_nnreal_recipFactorialSeq ν hb_int
  refine ⟨ρ₀, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
  rw [(hmom n).2, ← recipFactorialSeq_apply]
  congr 1
  ext k
  exact hν.integral_pow_eq k

end ProbabilityTheory

/-! ### 4. Shifted Stieltjes-to-Hausdorff bridge and rational square-root Stieltjes kernel -/

namespace TauCeti.RepresentsStieltjes

/-- **Shifted Stieltjes-to-Hausdorff bridge**: if $f : \mathbb{R} \to \mathbb{R}$ admits a
Stieltjes representation without singular pole at zero (`RepresentsStieltjes μ 0 b f`), then the
shifted sequence $n \mapsto f(n + 1)$ is represented as a Hausdorff moment sequence on `[0, 1]`. -/
theorem exists_representsHausdorffMoment_shift {μ : Measure ℝ≥0} {b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ 0 b f) :
    ∃ ν : Measure unitInterval,
      TauCeti.RepresentsHausdorffMoment ν (fun n : ℕ ↦ f ((n : ℝ) + 1)) := by
  obtain ⟨g, hg_cm, hg_int, hf_eq⟩ := h.exists_isCompletelyMonotoneOnIoi
  let w : ℝ → ℝ := fun s ↦ Real.exp (-s) * g s
  have hw_int : Integrable w (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := hg_int 1 one_pos
    simpa only [IntegrableOn, w, one_mul] using h1
  let w₀ : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw₀_meas : Measurable w₀ := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw₀_ae : w =ᵐ[volume.restrict (Ioi (0 : ℝ))] w₀ := hw_int.aestronglyMeasurable.ae_eq_mk
  have hw_nonneg : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w s :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦
      mul_nonneg (Real.exp_pos (-s)).le (hg_cm.nonneg hs))
  have hw₀_nonneg : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w₀ s := by
    filter_upwards [hw_nonneg, hw₀_ae] with s hs heq
    rwa [← heq]
  let ρ₀ : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (w₀ s))
  have hρ₀_fin : IsFiniteMeasure ρ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint₀ : Integrable w₀ (volume.restrict (Ioi (0 : ℝ))) := hw_int.congr hw₀_ae
    rw [← ofReal_integral_eq_lintegral_ofReal hint₀ hw₀_nonneg]
    exact ENNReal.ofReal_lt_top
  let φ : ℝ → unitInterval := fun s ↦ Set.projIcc 0 1 zero_le_one (Real.exp (-s))
  have hφ_cont : Continuous φ :=
    continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)
  let ν₁ : Measure unitInterval := ρ₀.map φ
  have hν₁_mom : ∀ n : ℕ,
      ∫ x : unitInterval, (x : ℝ) ^ n ∂ν₁ =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * g s := by
    intro n
    rw [integral_map hφ_cont.measurable.aemeasurable (by fun_prop)]
    rw [integral_withDensity_eq_integral_toReal_smul hw₀_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hw₀_ae, hw₀_nonneg] with s hs heq hnn
    have hs_pos : 0 < s := hs
    have hexp_mem : Real.exp (-s) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos (-s)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_pos.le)⟩
    have hφ_eq : (φ s : ℝ) = Real.exp (-s) := by
      dsimp only [φ]
      rw [Set.projIcc_of_mem zero_le_one hexp_mem]
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, ← heq, hφ_eq]
    dsimp only [w]
    rw [← exp_natCast_mul]
    have hexp_mul : (Real.exp (-s) * g s) * Real.exp ((n : ℝ) * -s) =
        Real.exp (-(((n : ℝ) + 1) * s)) * g s := by
      have h1 : Real.exp (-s) * Real.exp ((n : ℝ) * -s) = Real.exp (-(((n : ℝ) + 1) * s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_comm (Real.exp (-s)) (g s), mul_assoc, h1, mul_comm]
    exact hexp_mul
  let ν : Measure unitInterval := (b : ℝ≥0∞) • Measure.dirac 1 + ν₁
  have hdirac_fin : IsFiniteMeasure ((b : ℝ≥0∞) • Measure.dirac (1 : unitInterval)) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  refine ⟨ν, ?_⟩
  rw [TauCeti.representsHausdorffMoment_iff]
  refine ⟨inferInstance, fun n ↦ ?_⟩
  have hint_dirac : Integrable (fun x : unitInterval ↦ (x : ℝ) ^ n)
      ((b : ℝ≥0∞) • Measure.dirac (1 : unitInterval)) :=
    (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ν₁ : Integrable (fun x : unitInterval ↦ (x : ℝ) ^ n) ν₁ :=
    (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [integral_add_measure hint_dirac hint_ν₁, integral_smul_measure, ENNReal.coe_toReal,
    smul_eq_mul, integral_dirac, hone, one_pow, mul_one, hν₁_mom n,
    ← hf_eq ((n : ℝ) + 1) (by positivity)]

end TauCeti.RepresentsStieltjes

namespace MeasureTheory

private lemma integrableOn_and_integral_inv_sq_add_sq_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ (w ^ 2 + c ^ 2)⁻¹) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), (w ^ 2 + c ^ 2)⁻¹ = Real.pi / (2 * c) := by
  let F : ℝ → ℝ := fun w ↦ c⁻¹ * Real.arctan (w / c)
  have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt F ((w ^ 2 + c ^ 2)⁻¹) w := by
    intro w _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) w :=
      (hasDerivAt_id w).div_const c
    have hd2 := (Real.hasDerivAt_arctan (w / c)).comp w hd1
    refine (hd2.const_mul c⁻¹).congr_deriv ?_
    have hden1 : w ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (w / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hden1, hden2]
    ring
  have hnonneg : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ (w ^ 2 + c ^ 2)⁻¹ := fun w _ ↦ by positivity
  have htend : Tendsto F atTop (𝓝 (c⁻¹ * (Real.pi / 2))) :=
    tendsto_const_nhds.mul
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.atTop_div_const hc))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  ring

private lemma integral_sq_div_add_sq_mul_quad_Ioi_of_ne {α : ℝ} (β : ℝ) {ω : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hne : α ≠ |β| / (2 * ω)) :
    ∫ w in Ioi (0 : ℝ), w ^ 2 / ((w ^ 2 + α ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2)) =
      Real.pi / (4 * ω * (2 * ω * α + |β|)) := by
  by_cases hβ : β = 0
  · subst hβ
    have hcongr : EqOn
        (fun w : ℝ ↦ w ^ 2 / ((w ^ 2 + α ^ 2) * ((0 : ℝ) ^ 2 + 4 * ω ^ 2 * w ^ 2)))
        (fun w : ℝ ↦ (4 * ω ^ 2)⁻¹ * (w ^ 2 + α ^ 2)⁻¹) (Ioi 0) := by
      intro w hw
      have hw_ne : w ≠ 0 := ne_of_gt hw
      have hden1 : w ^ 2 + α ^ 2 ≠ 0 := by positivity
      field_simp [hw_ne, hω.ne', hden1]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      (integrableOn_and_integral_inv_sq_add_sq_Ioi hα).2]
    simp only [abs_zero, add_zero]
    field_simp [hω.ne', hα.ne']
  · let δ : ℝ := |β| / (2 * ω)
    have hδ_pos : 0 < δ := div_pos (abs_pos.mpr hβ) (by positivity)
    have hdiff_ne : α ^ 2 - δ ^ 2 ≠ 0 := by
      have h1 : α - δ ≠ 0 := sub_ne_zero.mpr hne
      have h2 : α + δ ≠ 0 := (add_pos hα hδ_pos).ne'
      have hfac : α ^ 2 - δ ^ 2 = (α - δ) * (α + δ) := by ring
      rw [hfac]
      exact mul_ne_zero h1 h2
    let A : ℝ := α ^ 2 / (4 * ω ^ 2 * (α ^ 2 - δ ^ 2))
    let B : ℝ := -δ ^ 2 / (4 * ω ^ 2 * (α ^ 2 - δ ^ 2))
    have hdecomp : (fun w : ℝ ↦ w ^ 2 / ((w ^ 2 + α ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2))) =
        (fun w : ℝ ↦ A * (w ^ 2 + α ^ 2)⁻¹ + B * (w ^ 2 + δ ^ 2)⁻¹) := by
      ext w
      have hβ_eq : β ^ 2 = 4 * ω ^ 2 * δ ^ 2 := by
        dsimp only [δ]
        rw [div_pow, mul_pow, sq_abs]
        field_simp [hω.ne']
        ring
      have hden1 : w ^ 2 + α ^ 2 ≠ 0 := by positivity
      have hden2 : w ^ 2 + δ ^ 2 ≠ 0 := by positivity
      dsimp only [A, B]
      rw [hβ_eq]
      field_simp [hω.ne', hdiff_ne, hden1, hden2]
      ring
    rw [hdecomp, integral_add
      ((integrableOn_and_integral_inv_sq_add_sq_Ioi hα).1.const_mul A)
      ((integrableOn_and_integral_inv_sq_add_sq_Ioi hδ_pos).1.const_mul B),
      integral_const_mul, integral_const_mul,
      (integrableOn_and_integral_inv_sq_add_sq_Ioi hα).2,
      (integrableOn_and_integral_inv_sq_add_sq_Ioi hδ_pos).2]
    have hβ_abs : |β| = 2 * ω * δ := by
      dsimp only [δ]
      field_simp [hω.ne']
    rw [hβ_abs]
    have hadd_ne : α + δ ≠ 0 := (add_pos hα hδ_pos).ne'
    dsimp only [A, B]
    field_simp [hω.ne', hα.ne', hδ_pos.ne', hdiff_ne, hadd_ne]
    ring

/-- **Rational square-root Stieltjes kernel integral**: for $\alpha > 0$, $\beta \in \mathbb{R}$,
and $\omega > 0$,
$$\int_0^\infty \frac{w^2}{(w^2 + \alpha^2)(\beta^2 + 4\omega^2 w^2)}\,\mathrm{d}w
  = \frac{\pi}{4\omega(2\omega\alpha + |\beta|)}.$$ -/
theorem integral_sq_div_add_sq_mul_quad_Ioi {α : ℝ} (β : ℝ) {ω : ℝ}
    (hα : 0 < α) (hω : 0 < ω) :
    ∫ w in Ioi (0 : ℝ), w ^ 2 / ((w ^ 2 + α ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2)) =
      Real.pi / (4 * ω * (2 * ω * α + |β|)) := by
  by_cases hne : α ≠ |β| / (2 * ω)
  · exact integral_sq_div_add_sq_mul_quad_Ioi_of_ne β hα hω hne
  · push Not at hne
    let α_n : ℕ → ℝ := fun n ↦ α + 1 / ((n : ℝ) + 1)
    have hαn_pos : ∀ n : ℕ, 0 < α_n n := fun n ↦ by dsimp only [α_n]; positivity
    have hαn_ne : ∀ n : ℕ, α_n n ≠ |β| / (2 * ω) := fun n ↦ by
      dsimp only [α_n]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    let F : ℕ → ℝ → ℝ := fun n w ↦
      w ^ 2 / ((w ^ 2 + α_n n ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2))
    let f : ℝ → ℝ := fun w ↦ w ^ 2 / ((w ^ 2 + α ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2))
    let bound : ℝ → ℝ := fun w ↦ (4 * ω ^ 2)⁻¹ * (w ^ 2 + α ^ 2)⁻¹
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) :=
      fun n ↦ (by fun_prop : Measurable (F n)).aestronglyMeasurable
    have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_and_integral_inv_sq_add_sq_Ioi hα).1.const_mul _
    have hF_bound : ∀ n : ℕ, ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ‖F n w‖ ≤ bound w := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      have hFn_nonneg : 0 ≤ F n w := by dsimp only [F]; positivity
      rw [Real.norm_of_nonneg hFn_nonneg]
      dsimp only [F, bound]
      have hα_le : α ^ 2 ≤ α_n n ^ 2 := by
        have hle : α ≤ α_n n := by
          dsimp only [α_n]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        nlinarith [hα.le]
      have hden_le : (w ^ 2 + α ^ 2) * (4 * ω ^ 2 * w ^ 2) ≤
          (w ^ 2 + α_n n ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2) := by
        refine mul_le_mul (by linarith) (by linarith [sq_nonneg β]) (by positivity) (by positivity)
      have hden_pos : 0 < (w ^ 2 + α ^ 2) * (4 * ω ^ 2 * w ^ 2) := by positivity
      calc
        w ^ 2 / ((w ^ 2 + α_n n ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2))
            ≤ w ^ 2 / ((w ^ 2 + α ^ 2) * (4 * ω ^ 2 * w ^ 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg w) hden_pos hden_le
        _ = (4 * ω ^ 2)⁻¹ * (w ^ 2 + α ^ 2)⁻¹ := by
          have hw_ne : w ≠ 0 := hw.ne'
          have h1 : w ^ 2 + α ^ 2 ≠ 0 := by positivity
          field_simp [hw_ne, hω.ne', h1]
    have hαn_tendsto : Tendsto α_n atTop (𝓝 α) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [α_n] using (tendsto_const_nhds (x := α)).add h0
    have hF_lim : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun n : ℕ ↦ F n w) atTop (𝓝 (f w)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      dsimp only [F, f]
      refine Filter.Tendsto.div (tendsto_const_nhds (x := (w ^ 2 : ℝ))) ?_
        (by positivity : 0 < (w ^ 2 + α ^ 2) * (β ^ 2 + 4 * ω ^ 2 * w ^ 2)).ne'
      exact (tendsto_const_nhds.add (hαn_tendsto.pow 2)).mul tendsto_const_nhds
    have htend_int : Tendsto (fun n : ℕ ↦ ∫ w in Ioi (0 : ℝ), F n w) atTop
        (𝓝 (∫ w in Ioi (0 : ℝ), f w)) :=
      tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    have htend_rhs : Tendsto (fun n : ℕ ↦ Real.pi / (4 * ω * (2 * ω * α_n n + |β|))) atTop
        (𝓝 (Real.pi / (4 * ω * (2 * ω * α + |β|)))) := by
      refine Filter.Tendsto.div (tendsto_const_nhds (x := Real.pi)) ?_
        (by positivity : 0 < 4 * ω * (2 * ω * α + |β|)).ne'
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hαn_tendsto).add tendsto_const_nhds)
    have htend_eq : (fun n : ℕ ↦ ∫ w in Ioi (0 : ℝ), F n w) =
        fun n : ℕ ↦ Real.pi / (4 * ω * (2 * ω * α_n n + |β|)) := by
      ext n
      exact integral_sq_div_add_sq_mul_quad_Ioi_of_ne β (hαn_pos n) hω (hαn_ne n)
    rw [htend_eq] at htend_int
    exact tendsto_nhds_unique htend_int htend_rhs

end MeasureTheory

/-! ### 5. Benchmark positive and negative witnesses -/

namespace ProbabilityTheory

/-- For the harmonic moment sequence $b_n = (n + 1)^{-1}$ of Lebesgue measure on `[0, 1]`, the
reciprocal-factorial sequence equals $n!$. -/
theorem recipFactorialSeq_inv_add_one (n : ℕ) :
    recipFactorialSeq (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n = (Nat.factorial n : ℝ) := by
  rw [recipFactorialSeq_apply, Finset.prod_inv_distrib, inv_inv]
  have hprod : (∏ k ∈ Finset.range n, ((k : ℝ) + 1)) = (Nat.factorial n : ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  exact hprod

/-- **Positive benchmark witness (Lebesgue / exponential factorial moments)**: applying Berg–Durán's
theorem to Lebesgue measure on `[0, 1]` ($b_n = (n + 1)^{-1}$) produces a Borel probability
measure on `ℝ≥0` whose $n$-th moment equals $n!$ for every $n \in \mathbb{N}$. -/
theorem exists_probMeasure_nnreal_factorial :
    ∃ ρ₀ : Measure ℝ≥0, IsProbabilityMeasure ρ₀ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ₀ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ₀ = (Nat.factorial n : ℝ) := by
  have hvol := TauCeti.representsHausdorffMoment_volume
  have hb_pos : ∀ n : ℕ,
      0 < ∫ t : unitInterval, (t : ℝ) ^ n ∂(volume : Measure unitInterval) := by
    intro n
    rw [hvol.integral_pow_eq n]
    positivity
  obtain ⟨ρ₀, hprob, hmom⟩ :=
    exists_probMeasure_nnreal_recipFactorialSeq (volume : Measure unitInterval) hb_pos
  refine ⟨ρ₀, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
  rw [(hmom n).2]
  have hprod :
      (∏ k ∈ Finset.range n, ∫ t : unitInterval, (t : ℝ) ^ k ∂(volume : Measure unitInterval))⁻¹ =
        recipFactorialSeq (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n := by
    rw [recipFactorialSeq_apply]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ hvol.integral_pow_eq k
  rw [hprod, recipFactorialSeq_inv_add_one]

/-- **Negative benchmark witness (non-Hausdorff geometric sequence)**: $b_n = 2^n$ is not
represented by any finite Borel measure on `[0, 1]`. -/
theorem not_exists_representsHausdorffMoment_two_pow :
    ¬ ∃ ν : Measure unitInterval,
      TauCeti.RepresentsHausdorffMoment ν (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rintro ⟨ν, hν⟩
  exact TauCeti.not_isCompletelyMonotoneSeq_two_pow hν.isCompletelyMonotoneSeq

/-- Closed-form evaluation of the reciprocal-factorial sequence of $b_n = 2^n$:
$s_n = 2^{-n(n - 1)/2}$. -/
theorem recipFactorialSeq_two_pow (n : ℕ) :
    recipFactorialSeq (fun k : ℕ ↦ (2 : ℝ) ^ k) n = (2 : ℝ) ^ (-(n * (n - 1) / 2 : ℤ)) := by
  rw [recipFactorialSeq_apply]
  have hprod : (∏ k ∈ Finset.range n, (2 : ℝ) ^ k) = (2 : ℝ) ^ (n * (n - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have hexp : ((n * (n - 1) / 2 : ℕ) : ℤ) = (n * (n - 1) / 2 : ℤ) := by
    rcases n with _ | m
    · norm_num
    · have hm_sub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hm_sub, Nat.add_sub_cancel, Int.natCast_ediv, Int.natCast_mul]
      rfl
  rw [hprod, ← zpow_natCast, hexp, ← zpow_neg]

/-- For $b_n = 2^n$, the reciprocal-factorial sequence $s_n = 2^{-n(n-1)/2}$ strictly violates the
$2 \times 2$ Hankel determinant inequality $s_1^2 \le s_0 s_2$. -/
theorem recipFactorialSeq_two_pow_hankel_gap :
    let s := recipFactorialSeq (fun k : ℕ ↦ (2 : ℝ) ^ k)
    s 0 * s 2 < s 1 ^ 2 := by
  intro s
  have hs0 : s 0 = 1 := recipFactorialSeq_zero _
  have hs1 : s 1 = 1 := by simp [s, recipFactorialSeq_apply]
  have hs2 : s 2 = 1 / 2 := by simp [s, recipFactorialSeq_apply]
  rw [hs0, hs1, hs2]
  norm_num

/-- The reciprocal-factorial sequence of $b_n = 2^n$ is not Hankel positive semidefinite. -/
theorem not_isHankelPosSemidef_recipFactorialSeq_two_pow :
    ¬ IsHankelPosSemidef (recipFactorialSeq (fun k : ℕ ↦ (2 : ℝ) ^ k)) := fun h ↦
  not_le_of_gt recipFactorialSeq_two_pow_hankel_gap h.sq_one_le_zero_mul_two

/-- The reciprocal-factorial sequence of $b_n = 2^n$ admits no Stieltjes representing measure on
$[0, \infty)$. -/
theorem not_exists_representsStieltjesMoment_recipFactorialSeq_two_pow :
    ¬ ∃ ρ : Measure ℝ,
      RepresentsStieltjesMoment ρ (recipFactorialSeq (fun k : ℕ ↦ (2 : ℝ) ^ k)) := by
  rintro ⟨ρ, hρ⟩
  exact not_isHankelPosSemidef_recipFactorialSeq_two_pow hρ.isHankelPosSemidef

end ProbabilityTheory

