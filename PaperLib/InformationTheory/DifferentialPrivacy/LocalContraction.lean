module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Local Differential Privacy for Markov Kernels and Strong Data-Processing Contraction

This module develops measure-theoretic $\varepsilon$-local differential privacy for Markov kernels
`ProbabilityTheory.Kernel X Z` on arbitrary measurable spaces and proves the
Duchi--Jordan--Wainwright strong data-processing and symmetrized Kullback--Leibler contraction
inequalities under standard Lean axioms (Duchi, Jordan, and Wainwright, *Minimax Optimal
Procedures for Locally Private Estimation*, J. Amer. Statist. Assoc. 113(521), 182--201, 2018;
Polyanskiy and Wu, *Information Theory: From Coding to Learning*, Cambridge Univ. Press, 2025):

1. **Local differential privacy for kernels and contraction coefficient**: the eventwise kernel
   ratio condition $W(x)(C) \le e^\varepsilon W(x')(C)$, real-measure and
   $(\varepsilon, 0)$-indistinguishability characterizations, parameter nonnegativity and
   monotonicity, exact $0$-privacy rigidity, constant-kernel and post-processing closure, and
   analytic bounds on $\min(4, e^{2\varepsilon})(e^\varepsilon - 1)^2$.
2. **Strong data-processing and Jeffreys contraction**: on arbitrary measurable spaces without
   countability or Borel hypotheses, eventwise relative-difference contraction
   $|(W \circ_{\mathrm{m}} P)(C) - (W \circ_{\mathrm{m}} Q)(C)| \le d_{\mathrm{TV}}(P, Q)
   (e^\varepsilon - 1) \min((W \circ_{\mathrm{m}} P)(C), (W \circ_{\mathrm{m}} Q)(C))$ via Jordan
   decomposition, amplified pure indistinguishability of output marginals, and quadratic
   total-variation contraction of the Jeffreys and Kullback--Leibler divergences.
3. **Kernel total-variation measurability**: measurability of $a \mapsto \mathrm{etvDist}(\kappa_a,
   \eta_a)$ and $a \mapsto \mathrm{tvDist}(\kappa_a, \eta_a)$ for finite kernels when the domain is
   countable or the codomain is countably generated.
4. **Binary randomized response and sharpness**: explicit Markov-kernel witness on $\mathrm{Bool}$
   with strictly positive finite Jeffreys divergence, contrasted with the non-private identity
   kernel attaining infinite Jeffreys divergence.

## Main declarations

- `InformationTheory.IsLocalDPKernel`, `InformationTheory.ldpContractionCoeff`: measure-theoretic
  $\varepsilon$-local differential privacy for kernels and the Duchi--Jordan--Wainwright contraction
  coefficient $\min(4, e^{2\varepsilon})(e^\varepsilon - 1)^2$.
- `InformationTheory.IsLocalDPKernel.measureReal_le`,
  `InformationTheory.isLocalDPKernel_iff_measureReal`,
  `InformationTheory.isLocalDPKernel_iff_isApproxIndistinguishable`,
  `InformationTheory.IsLocalDPKernel.nonneg`, `InformationTheory.IsLocalDPKernel.mono`,
  `InformationTheory.isLocalDPKernel_zero_iff_eq`,
  `InformationTheory.IsLocalDPKernel.comp_eq_of_zero`,
  `InformationTheory.isLocalDPKernel_const`, `InformationTheory.IsLocalDPKernel.comp_left`.
- `InformationTheory.ldpContractionCoeff_nonneg`, `InformationTheory.ldpContractionCoeff_zero`,
  `InformationTheory.ldpContractionCoeff_eq_zero_iff`,
  `InformationTheory.sq_exp_sub_one_le_ldpContractionCoeff`,
  `InformationTheory.ldpContractionCoeff_le_sixteen_mul_sq`.
- `InformationTheory.abs_measureReal_comp_sub_le_of_isLocalDPKernel`,
  `InformationTheory.isApproxIndistinguishable_comp_of_isLocalDPKernel`,
  `InformationTheory.jeffreysDiv_comp_ne_top_of_isLocalDPKernel`,
  `InformationTheory.klDiv_comp_ne_top_of_isLocalDPKernel`,
  `InformationTheory.toReal_jeffreysDiv_comp_le_sq_exp_sub_one`,
  `InformationTheory.toReal_jeffreysDiv_comp_le_ldpContractionCoeff`,
  `InformationTheory.jeffreysDiv_comp_le_sq_exp_sub_one`,
  `InformationTheory.jeffreysDiv_comp_le_ldpContractionCoeff`,
  `InformationTheory.klDiv_comp_le_ldpContractionCoeff`,
  `InformationTheory.toReal_klDiv_comp_le_ldpContractionCoeff`.
- `InformationTheory.measurable_etvDist_kernel`, `InformationTheory.measurable_tvDist_kernel`.
- `InformationTheory.binaryRandomizedResponse`,
  `InformationTheory.instIsMarkovKernelBinaryRandomizedResponse`,
  `InformationTheory.isLocalDPKernel_binaryRandomizedResponse`,
  `InformationTheory.isLocalDPKernel_binaryRandomizedResponse_iff`,
  `InformationTheory.jeffreysDiv_comp_binaryRandomizedResponse_dirac_pos`,
  `InformationTheory.not_isLocalDPKernel_id`, `InformationTheory.jeffreysDiv_comp_id_dirac_bool`.

## References

* Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund, *Lower bounds for
  Bayesian CVaR in interactive problems with local differential privacy*, arXiv:2610.28153
  (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Local differential privacy for Markov kernels and contraction coefficient -/

section KernelPrivacyDefs

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A kernel $W : \mathrm{Kernel}\, X\, Z$ satisfies $\varepsilon$-local differential privacy if
$W(x)(C) \le e^\varepsilon W(x')(C)$ in $[0, \infty]$ for all inputs $x, x' \in X$ and every
measurable output event $C \subseteq Z$. -/
def IsLocalDPKernel (ε : ℝ) (W : Kernel X Z) : Prop :=
  ∀ (x x' : X) ⦃C : Set Z⦄, MeasurableSet C →
    W x C ≤ ENNReal.ofReal (Real.exp ε) * W x' C

/-- Unfolding formula for `InformationTheory.IsLocalDPKernel`. -/
theorem isLocalDPKernel_def (ε : ℝ) (W : Kernel X Z) :
    IsLocalDPKernel ε W =
      ∀ (x x' : X) ⦃C : Set Z⦄, MeasurableSet C →
        W x C ≤ ENNReal.ofReal (Real.exp ε) * W x' C := by
  rfl

/-- Eventwise characterization of `InformationTheory.IsLocalDPKernel`. -/
@[simp, grind =]
theorem isLocalDPKernel_iff {ε : ℝ} {W : Kernel X Z} :
    IsLocalDPKernel ε W ↔
      ∀ (x x' : X) ⦃C : Set Z⦄, MeasurableSet C →
        W x C ≤ ENNReal.ofReal (Real.exp ε) * W x' C := by
  rfl

/-- For a finite kernel $W$, $\varepsilon$-local differential privacy gives the real-valued event
bound $(W x).\mathrm{real}(C) \le e^\varepsilon (W x').\mathrm{real}(C)$ on measurable sets. -/
theorem IsLocalDPKernel.measureReal_le {ε : ℝ} {W : Kernel X Z} [IsFiniteKernel W]
    (hW : IsLocalDPKernel ε W) (x x' : X) {C : Set Z} (hC : MeasurableSet C) :
    (W x).real C ≤ Real.exp ε * (W x').real C := by
  have htop : ENNReal.ofReal (Real.exp ε) * W x' C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (W x') C)
  have h := ENNReal.toReal_mono htop (hW x x' hC)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ← measureReal_def,
    ← measureReal_def] at h

/-- For a finite kernel $W$, $\varepsilon$-local differential privacy is equivalent to the
real-valued eventwise inequality $(W x).\mathrm{real}(C) \le e^\varepsilon (W x').\mathrm{real}(C)$
for all $x, x' \in X$ and measurable $C \subseteq Z$. -/
theorem isLocalDPKernel_iff_measureReal {ε : ℝ} {W : Kernel X Z} [IsFiniteKernel W] :
    IsLocalDPKernel ε W ↔
      ∀ (x x' : X) ⦃C : Set Z⦄, MeasurableSet C →
        (W x).real C ≤ Real.exp ε * (W x').real C := by
  refine ⟨fun hW x x' _ hC ↦ hW.measureReal_le x x' hC, fun h x x' C hC ↦ ?_⟩
  have hof := ENNReal.ofReal_le_ofReal (h x x' hC)
  rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at hof

/-- Every pair of fibers of a finite $\varepsilon$-locally differentially private kernel satisfies
pure $(\varepsilon, 0)$-indistinguishability. -/
theorem IsLocalDPKernel.isApproxIndistinguishable {ε : ℝ} {W : Kernel X Z} [IsFiniteKernel W]
    (hW : IsLocalDPKernel ε W) (x x' : X) :
    IsApproxIndistinguishable ε 0 (W x) (W x') := by
  rw [isApproxIndistinguishable_iff]
  refine ⟨measure_ne_top (W x) univ, measure_ne_top (W x') univ, fun C hC ↦ ?_⟩
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hW.measureReal_le x x' hC, hW.measureReal_le x' x hC⟩

/-- For a finite kernel $W$, $\varepsilon$-local differential privacy is equivalent to pairwise
pure $(\varepsilon, 0)$-indistinguishability of all kernel fibers $W x$ and $W x'$. -/
theorem isLocalDPKernel_iff_isApproxIndistinguishable {ε : ℝ} {W : Kernel X Z}
    [IsFiniteKernel W] :
    IsLocalDPKernel ε W ↔ ∀ x x' : X, IsApproxIndistinguishable ε 0 (W x) (W x') := by
  refine ⟨fun hW x x' ↦ hW.isApproxIndistinguishable x x', ?_⟩
  rw [isLocalDPKernel_iff_measureReal]
  intro h x x' C hC
  have hC' := (h x x').approxIndistinguishableReal hC
  rw [approxIndistinguishableReal_iff, add_zero] at hC'
  exact hC'.1

/-- Any $\varepsilon$-locally differentially private Markov kernel on a nonempty input space has
nonnegative privacy parameter $\varepsilon \ge 0$. -/
theorem IsLocalDPKernel.nonneg [Nonempty X] {ε : ℝ} {W : Kernel X Z} [IsMarkovKernel W]
    (hW : IsLocalDPKernel ε W) : 0 ≤ ε := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := hW.measureReal_le x x MeasurableSet.univ
  simp only [probReal_univ, mul_one] at h
  exact Real.one_le_exp_iff.mp h

/-- Monotonicity of `IsLocalDPKernel` in the privacy parameter $\varepsilon$. -/
theorem IsLocalDPKernel.mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {W : Kernel X Z}
    (hW : IsLocalDPKernel ε₁ W) : IsLocalDPKernel ε₂ W := by
  intro x x' C hC
  exact (hW x x' hC).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε)) zero_le)

/-- Exact $0$-local differential privacy holds if and only if all kernel fibers coincide. -/
theorem isLocalDPKernel_zero_iff_eq {W : Kernel X Z} :
    IsLocalDPKernel 0 W ↔ ∀ x x' : X, W x = W x' := by
  refine ⟨fun hW x x' ↦ Measure.ext fun C hC ↦ le_antisymm ?_ ?_, fun h x x' C _ ↦ ?_⟩
  · simpa using hW x x' hC
  · simpa using hW x' x hC
  · simp [h x x']

/-- If $W$ is $0$-locally differentially private, then $W \circ_{\mathrm{m}} P =
W \circ_{\mathrm{m}} Q$ for any two probability measures $P, Q$ on $X$. -/
theorem IsLocalDPKernel.comp_eq_of_zero {W : Kernel X Z} (hW : IsLocalDPKernel 0 W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    W ∘ₘ P = W ∘ₘ Q := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero P
  have hfib := isLocalDPKernel_zero_iff_eq.mp hW
  ext C hC
  rw [Measure.bind_apply hC W.aemeasurable, Measure.bind_apply hC W.aemeasurable]
  simp_rw [hfib _ x₀, lintegral_const, measure_univ]

/-- Any constant kernel `Kernel.const X μ` is $\varepsilon$-locally differentially private for
every $\varepsilon \ge 0$. -/
theorem isLocalDPKernel_const {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure Z) :
    IsLocalDPKernel ε (Kernel.const X μ) := by
  intro x x' C _
  simp only [Kernel.const_apply]
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  simpa using mul_le_mul_of_nonneg_right hone zero_le

/-- Post-processing invariance of local differential privacy under composition with an arbitrary
channel $K : \mathrm{Kernel}\, Y\, Z$. -/
theorem IsLocalDPKernel.comp_left {ε : ℝ} {W : Kernel X Y} (hW : IsLocalDPKernel ε W)
    (K : Kernel Y Z) :
    IsLocalDPKernel ε (K ∘ₖ W) := by
  intro x x' C hC
  rw [Kernel.comp_apply' _ _ _ hC, Kernel.comp_apply' _ _ _ hC]
  have hsmul : W x ≤ ENNReal.ofReal (Real.exp ε) • W x' :=
    Measure.le_iff.mpr fun A hA ↦ by simpa [smul_eq_mul] using hW x x' hA
  calc
    ∫⁻ y, K y C ∂W x ≤ ∫⁻ y, K y C ∂(ENNReal.ofReal (Real.exp ε) • W x') :=
      lintegral_mono' hsmul le_rfl
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ y, K y C ∂W x' :=
      lintegral_smul_measure _ _

/-- The **Duchi--Jordan--Wainwright local differential privacy contraction coefficient**
$\min(4, e^{2\varepsilon})(e^\varepsilon - 1)^2$. -/
noncomputable def ldpContractionCoeff (ε : ℝ) : ℝ :=
  min 4 (Real.exp (2 * ε)) * (Real.exp ε - 1) ^ 2

/-- Function-level unfolding of `InformationTheory.ldpContractionCoeff`. -/
theorem ldpContractionCoeff_def :
    ldpContractionCoeff = fun ε : ℝ ↦ min 4 (Real.exp (2 * ε)) * (Real.exp ε - 1) ^ 2 := by
  rfl

/-- Evaluation formula for `InformationTheory.ldpContractionCoeff`. -/
@[simp, grind =]
theorem ldpContractionCoeff_apply (ε : ℝ) :
    ldpContractionCoeff ε = min 4 (Real.exp (2 * ε)) * (Real.exp ε - 1) ^ 2 := by
  rfl

/-- Nonnegativity of the local differential privacy contraction coefficient for all
$\varepsilon \in \mathbb{R}$. -/
theorem ldpContractionCoeff_nonneg (ε : ℝ) : 0 ≤ ldpContractionCoeff ε :=
  mul_nonneg (le_min (by norm_num) (Real.exp_nonneg _)) (sq_nonneg _)

/-- At $\varepsilon = 0$, the local differential privacy contraction coefficient vanishes. -/
@[grind =]
theorem ldpContractionCoeff_zero : ldpContractionCoeff 0 = 0 := by
  simp

/-- The contraction coefficient vanishes if and only if $\varepsilon = 0$. -/
theorem ldpContractionCoeff_eq_zero_iff {ε : ℝ} :
    ldpContractionCoeff ε = 0 ↔ ε = 0 := by
  have hmin : 0 < min (4 : ℝ) (Real.exp (2 * ε)) :=
    lt_min (by norm_num) (Real.exp_pos _)
  rw [ldpContractionCoeff_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, Real.exp_eq_one_iff]
  exact or_iff_right hmin.ne'

/-- For $\varepsilon \ge 0$, $(e^\varepsilon - 1)^2 \le \mathrm{ldpContractionCoeff}(\varepsilon)$
since $\min(4, e^{2\varepsilon}) \ge 1$. -/
theorem sq_exp_sub_one_le_ldpContractionCoeff {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp ε - 1) ^ 2 ≤ ldpContractionCoeff ε := by
  have hmin : (1 : ℝ) ≤ min 4 (Real.exp (2 * ε)) :=
    le_min (by norm_num) (Real.one_le_exp (by linarith))
  simpa [ldpContractionCoeff_apply] using mul_le_mul_of_nonneg_right hmin (sq_nonneg _)

/-- High-privacy quadratic regime: for $0 \le \varepsilon \le 1$,
$\mathrm{ldpContractionCoeff}(\varepsilon) \le 16 \varepsilon^2$. -/
theorem ldpContractionCoeff_le_sixteen_mul_sq {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ldpContractionCoeff ε ≤ 16 * ε ^ 2 := by
  have hconv :=
    convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.mpr hε₁) hε₀
      (sub_add_cancel 1 ε)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_le : Real.exp ε - 1 ≤ 2 * ε := by nlinarith
  have hnonneg : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε₀)
  have hsq : (Real.exp ε - 1) ^ 2 ≤ 4 * ε ^ 2 := by nlinarith
  have hmin : min (4 : ℝ) (Real.exp (2 * ε)) ≤ 4 := min_le_left 4 _
  rw [ldpContractionCoeff_apply]
  calc
    min 4 (Real.exp (2 * ε)) * (Real.exp ε - 1) ^ 2 ≤ 4 * (4 * ε ^ 2) :=
      mul_le_mul hmin hsq (sq_nonneg _) (by norm_num)
    _ = 16 * ε ^ 2 := by ring

end KernelPrivacyDefs

/-! ### Strong data-processing and Jeffreys contraction for locally private kernels -/

section Contraction

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Jordan-decomposition identity for two finite measures: if $\pi_1, \pi_2$ are the positive and
negative parts of the signed measure $P - Q$, then $P + \pi_2 = Q + \pi_1$ and for equal-mass
measures $\pi_1(\mathrm{univ}) = \pi_2(\mathrm{univ}) = \frac{1}{2}\mathrm{tvDist}(P, Q)$. -/
private lemma jordan_measure_add_and_mass (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let j := (P.toSignedMeasure - Q.toSignedMeasure).toJordanDecomposition
    P + j.negPart = Q + j.posPart ∧
      j.posPart.real univ = tvDist P Q / 2 ∧
      j.negPart.real univ = tvDist P Q / 2 := by
  set s := P.toSignedMeasure - Q.toSignedMeasure
  set j := s.toJordanDecomposition
  have hadd : P + j.negPart = Q + j.posPart := by
    ext A hA
    have hs₁ : s A = P.real A - Q.real A := Measure.toSignedMeasure_sub_apply hA
    have hs₂ : s A = j.posPart.real A - j.negPart.real A :=
      s.apply_eq_posPart_real_sub_negPart_real hA
    have hreal : P.real A + j.negPart.real A = Q.real A + j.posPart.real A := by linarith
    have hof := congrArg ENNReal.ofReal hreal
    simpa [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal] using hof
  have heq_univ : j.posPart univ = j.negPart univ :=
    Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_negPart_univ_iff.2
      (by simp : P univ = Q univ)
  have hetv : etvDist P Q = 2 * j.posPart univ := by
    rw [etvDist_eq_posPart_univ_add_negPart_univ, ← heq_univ, two_mul]
  have htv : tvDist P Q = 2 * j.posPart.real univ := by
    rw [tvDist, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def]
  have hpos_real : j.posPart.real univ = tvDist P Q / 2 := by linarith
  have hneg_real : j.negPart.real univ = tvDist P Q / 2 := by
    rw [measureReal_def, ← heq_univ, ← measureReal_def, hpos_real]
  exact ⟨hadd, hpos_real, hneg_real⟩

/-- One-sided eventwise marginal contraction for an $\varepsilon$-locally differentially private
Markov kernel via Jordan decomposition of $P - Q$. -/
private lemma measureReal_comp_sub_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : Set Z} (hC : MeasurableSet C) :
    (W ∘ₘ P).real C - (W ∘ₘ Q).real C ≤
      (tvDist P Q / 2) * (Real.exp ε - 1) * min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) := by
  let m₀ : ℝ≥0∞ := ⨅ x : X, W x C
  have hm₀_le : ∀ x : X, m₀ ≤ W x C := fun x ↦ iInf_le _ x
  have hle_exp_m₀ : ∀ x : X, W x C ≤ ENNReal.ofReal (Real.exp ε) * m₀ := by
    intro x
    have hlow : ENNReal.ofReal (Real.exp (-ε)) * W x C ≤ m₀ := by
      refine le_iInf fun x' ↦ ?_
      calc
        ENNReal.ofReal (Real.exp (-ε)) * W x C ≤
            ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * W x' C) :=
          mul_le_mul_of_nonneg_left (hW x x' hC) zero_le
        _ = W x' C := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    calc
      W x C = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp (-ε)) * W x C) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp ε) * m₀ := mul_le_mul_of_nonneg_left hlow zero_le
  have hm₀_lt_top : m₀ < ⊤ := by
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero P
    exact (hm₀_le x₀).trans_lt (measure_lt_top (W x₀) C)
  have hm₀_le_comp : ∀ (μ : Measure X) [IsProbabilityMeasure μ], m₀.toReal ≤ (W ∘ₘ μ).real C := by
    intro μ _
    have h : m₀ ≤ (W ∘ₘ μ) C := by
      rw [Measure.bind_apply hC W.aemeasurable]
      simpa using lintegral_mono (μ := μ) hm₀_le
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hm₀_min : m₀.toReal ≤ min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) :=
    le_min (hm₀_le_comp P) (hm₀_le_comp Q)
  set j := (P.toSignedMeasure - Q.toSignedMeasure).toJordanDecomposition
  obtain ⟨hadd, hpos_mass, hneg_mass⟩ := jordan_measure_add_and_mass P Q
  have hcomp_add : W ∘ₘ P + W ∘ₘ j.negPart = W ∘ₘ Q + W ∘ₘ j.posPart := by
    rw [← Measure.comp_add, hadd, Measure.comp_add]
  have hreal_eq :
      (W ∘ₘ P).real C + (W ∘ₘ j.negPart).real C =
        (W ∘ₘ Q).real C + (W ∘ₘ j.posPart).real C := by
    have h : (W ∘ₘ P + W ∘ₘ j.negPart).real C = (W ∘ₘ Q + W ∘ₘ j.posPart).real C :=
      congrArg (fun ν : Measure Z ↦ ν.real C) hcomp_add
    rwa [measureReal_add_apply, measureReal_add_apply] at h
  have hpos_upper : (W ∘ₘ j.posPart).real C ≤ Real.exp ε * m₀.toReal * (tvDist P Q / 2) := by
    have h1 : (W ∘ₘ j.posPart) C ≤ (ENNReal.ofReal (Real.exp ε) * m₀) * j.posPart univ := by
      rw [Measure.bind_apply hC W.aemeasurable, ← lintegral_const]
      exact lintegral_mono hle_exp_m₀
    have htop : (ENNReal.ofReal (Real.exp ε) * m₀) * j.posPart univ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm₀_lt_top.ne)
        (measure_ne_top _ _)
    have h2 := ENNReal.toReal_mono htop h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
      ← measureReal_def, ← measureReal_def, hpos_mass] at h2
    exact h2
  have hneg_lower : m₀.toReal * (tvDist P Q / 2) ≤ (W ∘ₘ j.negPart).real C := by
    have h1 : m₀ * j.negPart univ ≤ (W ∘ₘ j.negPart) C := by
      rw [Measure.bind_apply hC W.aemeasurable, ← lintegral_const]
      exact lintegral_mono hm₀_le
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hneg_mass] at h2
    exact h2
  have hcoeff_nonneg : 0 ≤ (tvDist P Q / 2) * (Real.exp ε - 1) :=
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
      (sub_nonneg.mpr (Real.one_le_exp hε))
  calc
    (W ∘ₘ P).real C - (W ∘ₘ Q).real C =
        (W ∘ₘ j.posPart).real C - (W ∘ₘ j.negPart).real C := by linarith
    _ ≤ Real.exp ε * m₀.toReal * (tvDist P Q / 2) - m₀.toReal * (tvDist P Q / 2) := by linarith
    _ = (tvDist P Q / 2) * (Real.exp ε - 1) * m₀.toReal := by ring
    _ ≤ (tvDist P Q / 2) * (Real.exp ε - 1) * min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) :=
        mul_le_mul_of_nonneg_left hm₀_min hcoeff_nonneg

/-- **Eventwise relative-difference contraction for locally private kernels**
(Duchi--Jordan--Wainwright): on arbitrary measurable spaces $X, Z$, if $W : \mathrm{Kernel}\, X\, Z$
is an $\varepsilon$-locally differentially private Markov kernel ($\varepsilon \ge 0$) and $P, Q$
are probability measures on $X$, then for every measurable event $C \subseteq Z$,
$|(W \circ_{\mathrm{m}} P).\mathrm{real}(C) - (W \circ_{\mathrm{m}} Q).\mathrm{real}(C)| \le
\frac{\mathrm{tvDist}(P, Q)}{2}(e^\varepsilon - 1)
\min\bigl((W \circ_{\mathrm{m}} P).\mathrm{real}(C),
(W \circ_{\mathrm{m}} Q).\mathrm{real}(C)\bigr)$. -/
theorem abs_measureReal_comp_sub_le_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : Set Z} (hC : MeasurableSet C) :
    |(W ∘ₘ P).real C - (W ∘ₘ Q).real C| ≤
      (tvDist P Q / 2) * (Real.exp ε - 1) * min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) := by
  rw [abs_sub_le_iff]
  refine ⟨measureReal_comp_sub_le_of_isLocalDPKernel hε hW P Q hC, ?_⟩
  have hswap := measureReal_comp_sub_le_of_isLocalDPKernel hε hW Q P hC
  rwa [tvDist_comm Q P, min_comm ((W ∘ₘ Q).real C)] at hswap

/-- Privacy amplification by input total-variation closeness: for an $\varepsilon$-locally
differentially private Markov kernel $W$ ($\varepsilon \ge 0$) and probability measures $P, Q$,
the output marginals $W \circ_{\mathrm{m}} P$ and $W \circ_{\mathrm{m}} Q$ are purely
$\bigl(\ln(1 + \frac{\mathrm{tvDist}(P, Q)}{2}(e^\varepsilon - 1)), 0\bigr)$-indistinguishable. -/
theorem isApproxIndistinguishable_comp_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsApproxIndistinguishable
      (Real.log (1 + (tvDist P Q / 2) * (Real.exp ε - 1))) 0 (W ∘ₘ P) (W ∘ₘ Q) := by
  set c : ℝ := (tvDist P Q / 2) * (Real.exp ε - 1)
  have hc : 0 ≤ c :=
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
      (sub_nonneg.mpr (Real.one_le_exp hε))
  have hc1 : 0 < 1 + c := by linarith
  rw [isApproxIndistinguishable_iff]
  refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun C hC ↦ ?_⟩
  rw [approxIndistinguishableReal_iff, Real.exp_log hc1, add_zero, add_zero]
  have habs := abs_measureReal_comp_sub_le_of_isLocalDPKernel hε hW P Q hC
  rw [abs_sub_le_iff] at habs
  change _ ≤ c * _ ∧ _ ≤ c * _ at habs
  have hmin₁ : min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) ≤ (W ∘ₘ Q).real C := min_le_right _ _
  have hmin₂ : min ((W ∘ₘ P).real C) ((W ∘ₘ Q).real C) ≤ (W ∘ₘ P).real C := min_le_left _ _
  refine ⟨?_, ?_⟩
  · linarith [habs.1, mul_le_mul_of_nonneg_left hmin₁ hc]
  · linarith [habs.2, mul_le_mul_of_nonneg_left hmin₂ hc]

/-- Finiteness of the Jeffreys divergence between output marginals of an $\varepsilon$-locally
differentially private Markov kernel ($\varepsilon \ge 0$). -/
theorem jeffreysDiv_comp_ne_top_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q) ≠ ⊤ := by
  have hind := isApproxIndistinguishable_comp_of_isLocalDPKernel hε hW P Q
  exact jeffreysDiv_ne_top hind.absolutelyContinuous hind.symm.absolutelyContinuous
    hind.integrable_llr hind.symm.integrable_llr

/-- Finiteness of the Kullback--Leibler divergence between output marginals of an
$\varepsilon$-locally differentially private Markov kernel ($\varepsilon \ge 0$). -/
theorem klDiv_comp_ne_top_of_isLocalDPKernel
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (W ∘ₘ P) (W ∘ₘ Q) ≠ ⊤ :=
  (isApproxIndistinguishable_comp_of_isLocalDPKernel hε hW P Q).klDiv_ne_top

/-- Scalar inequality bounding $(r - 1)\ln r$ on $[(1 + c)^{-1}, 1 + c]$: for $c \ge 0$ and
$(1 + c)^{-1} \le r \le 1 + c$, $|(r - 1)\ln r| \le c^2$. -/
private lemma abs_sub_one_mul_log_le_sq {c r : ℝ} (hc : 0 ≤ c)
    (hlow : (1 + c)⁻¹ ≤ r) (hhigh : r ≤ 1 + c) :
    |(r - 1) * Real.log r| ≤ c ^ 2 := by
  have hc1 : 1 ≤ 1 + c := by linarith
  have hc1_pos : 0 < 1 + c := by linarith
  have hinv_pos : 0 < (1 + c)⁻¹ := inv_pos.mpr hc1_pos
  have hr_pos : 0 < r := hinv_pos.trans_le hlow
  have hr_sub_le : |r - 1| ≤ c := by
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have h1 : 1 - (1 + c)⁻¹ ≤ c := by
      have hmul : (1 - (1 + c)⁻¹) * (1 + c) = c := by
        field_simp [hc1_pos.ne']
        ring
      nlinarith
    linarith
  have hlog_le : |Real.log r| ≤ c := by
    have hlog_c : Real.log (1 + c) ≤ c := by
      simpa using Real.log_le_sub_one_of_pos hc1_pos
    rw [abs_le]
    refine ⟨?_, (Real.log_le_log hr_pos hhigh).trans hlog_c⟩
    have hlow_log := Real.log_le_log hinv_pos hlow
    rw [Real.log_inv] at hlow_log
    linarith
  calc
    |(r - 1) * Real.log r| = |r - 1| * |Real.log r| := abs_mul _ _
    _ ≤ c * c := mul_le_mul hr_sub_le hlog_le (abs_nonneg _) hc
    _ = c ^ 2 := (sq c).symm

/-- **Sharpened symmetrized Kullback--Leibler contraction for locally private kernels**: on
arbitrary measurable spaces $X, Z$, if $W : \mathrm{Kernel}\, X\, Z$ is an $\varepsilon$-locally
differentially private Markov kernel ($\varepsilon \ge 0$) and $P, Q$ are probability measures on
$X$, then
$\bigl(D_{\mathrm{J}}(W \circ_{\mathrm{m}} P, W \circ_{\mathrm{m}} Q)\bigr).\mathrm{toReal} \le
(e^\varepsilon - 1)^2 \bigl(\frac{\mathrm{tvDist}(P, Q)}{2}\bigr)^2$. -/
theorem toReal_jeffreysDiv_comp_le_sq_exp_sub_one
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q)).toReal ≤
      (Real.exp ε - 1) ^ 2 * (tvDist P Q / 2) ^ 2 := by
  set M_P : Measure Z := W ∘ₘ P
  set M_Q : Measure Z := W ∘ₘ Q
  set c : ℝ := (tvDist P Q / 2) * (Real.exp ε - 1)
  have hc : 0 ≤ c :=
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
      (sub_nonneg.mpr (Real.one_le_exp hε))
  have hc1_pos : 0 < 1 + c := by linarith
  have hind := isApproxIndistinguishable_comp_of_isLocalDPKernel hε hW P Q
  have hPQ : M_P ≪ M_Q := hind.absolutelyContinuous
  have hQP : M_Q ≪ M_P := hind.symm.absolutelyContinuous
  rw [toReal_jeffreysDiv_of_ac hPQ hQP hind.integrable_llr hind.symm.integrable_llr]
  have hae_Icc : ∀ᵐ z ∂M_Q, (M_P.rnDeriv M_Q z).toReal ∈ Set.Icc ((1 + c)⁻¹) (1 + c) := by
    filter_upwards [hQP hind.ae_toReal_rnDeriv_mem_Icc] with z hz
    rwa [Real.exp_neg, Real.exp_log hc1_pos] at hz
  have hae_abs :
      ∀ᵐ z ∂M_Q,
        |((M_P.rnDeriv M_Q z).toReal - 1) * Real.log (M_P.rnDeriv M_Q z).toReal| ≤ c ^ 2 := by
    filter_upwards [hae_Icc] with z ⟨hlow, hhigh⟩
    exact abs_sub_one_mul_log_le_sq hc hlow hhigh
  have hmeas :
      Measurable (fun z ↦ ((M_P.rnDeriv M_Q z).toReal - 1) * Real.log (M_P.rnDeriv M_Q z).toReal) :=
    (((M_P.measurable_rnDeriv M_Q).ennreal_toReal.sub measurable_const).mul
      (M_P.measurable_rnDeriv M_Q).ennreal_toReal.log)
  have hint :
      Integrable
        (fun z ↦ ((M_P.rnDeriv M_Q z).toReal - 1) * Real.log (M_P.rnDeriv M_Q z).toReal) M_Q :=
    Integrable.of_bound hmeas.aestronglyMeasurable (c ^ 2)
      (hae_abs.mono fun _ hz ↦ by rwa [Real.norm_eq_abs])
  calc
    ∫ z, ((M_P.rnDeriv M_Q z).toReal - 1) * Real.log (M_P.rnDeriv M_Q z).toReal ∂M_Q ≤
        ∫ _, c ^ 2 ∂M_Q :=
      integral_mono_ae hint (integrable_const _) (hae_abs.mono fun _ hz ↦ le_of_abs_le hz)
    _ = c ^ 2 := by simp
    _ = (Real.exp ε - 1) ^ 2 * (tvDist P Q / 2) ^ 2 := by ring

/-- **Duchi--Jordan--Wainwright strong data-processing inequality (real-valued Jeffreys form)**:
for any $\varepsilon$-locally differentially private Markov kernel $W : \mathrm{Kernel}\, X\, Z$
($\varepsilon \ge 0$) and probability measures $P, Q$ on $X$,
$\bigl(D_{\mathrm{J}}(W \circ_{\mathrm{m}} P, W \circ_{\mathrm{m}} Q)\bigr).\mathrm{toReal} \le
\mathrm{ldpContractionCoeff}(\varepsilon) \bigl(\frac{\mathrm{tvDist}(P, Q)}{2}\bigr)^2$. -/
theorem toReal_jeffreysDiv_comp_le_ldpContractionCoeff
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q)).toReal ≤
      ldpContractionCoeff ε * (tvDist P Q / 2) ^ 2 :=
  (toReal_jeffreysDiv_comp_le_sq_exp_sub_one hε hW P Q).trans
    (mul_le_mul_of_nonneg_right (sq_exp_sub_one_le_ldpContractionCoeff hε) (sq_nonneg _))

/-- Sharpened `ℝ≥0∞`-valued Jeffreys contraction for an $\varepsilon$-locally differentially
private Markov kernel ($\varepsilon \ge 0$). -/
theorem jeffreysDiv_comp_le_sq_exp_sub_one
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q) ≤
      ENNReal.ofReal ((Real.exp ε - 1) ^ 2 * (tvDist P Q / 2) ^ 2) := by
  rw [← ENNReal.ofReal_toReal (jeffreysDiv_comp_ne_top_of_isLocalDPKernel hε hW P Q)]
  exact ENNReal.ofReal_le_ofReal (toReal_jeffreysDiv_comp_le_sq_exp_sub_one hε hW P Q)

/-- **Duchi--Jordan--Wainwright strong data-processing inequality (`ℝ≥0∞` Jeffreys form)**:
$D_{\mathrm{J}}(W \circ_{\mathrm{m}} P, W \circ_{\mathrm{m}} Q) \le
\mathrm{ofReal}\bigl(\mathrm{ldpContractionCoeff}(\varepsilon)
(\frac{\mathrm{tvDist}(P, Q)}{2})^2\bigr)$. -/
theorem jeffreysDiv_comp_le_ldpContractionCoeff
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q) ≤
      ENNReal.ofReal (ldpContractionCoeff ε * (tvDist P Q / 2) ^ 2) := by
  rw [← ENNReal.ofReal_toReal (jeffreysDiv_comp_ne_top_of_isLocalDPKernel hε hW P Q)]
  exact ENNReal.ofReal_le_ofReal (toReal_jeffreysDiv_comp_le_ldpContractionCoeff hε hW P Q)

/-- **Duchi--Jordan--Wainwright strong data-processing inequality (`ℝ≥0∞` Kullback--Leibler
form)**: $\mathrm{KL}(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q) \le
\mathrm{ofReal}\bigl(\mathrm{ldpContractionCoeff}(\varepsilon)
(\frac{\mathrm{tvDist}(P, Q)}{2})^2\bigr)$. -/
theorem klDiv_comp_le_ldpContractionCoeff
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (W ∘ₘ P) (W ∘ₘ Q) ≤
      ENNReal.ofReal (ldpContractionCoeff ε * (tvDist P Q / 2) ^ 2) := by
  have hle : klDiv (W ∘ₘ P) (W ∘ₘ Q) ≤ jeffreysDiv (W ∘ₘ P) (W ∘ₘ Q) := by
    rw [jeffreysDiv_def]
    exact le_self_add
  exact hle.trans (jeffreysDiv_comp_le_ldpContractionCoeff hε hW P Q)

/-- **Duchi--Jordan--Wainwright strong data-processing inequality (real-valued Kullback--Leibler
form)**:
$\bigl(\mathrm{KL}(W \circ_{\mathrm{m}} P \Vert W \circ_{\mathrm{m}} Q)\bigr).\mathrm{toReal}
\le \mathrm{ldpContractionCoeff}(\varepsilon) \bigl(\frac{\mathrm{tvDist}(P, Q)}{2}\bigr)^2$. -/
theorem toReal_klDiv_comp_le_ldpContractionCoeff
    {ε : ℝ} (hε : 0 ≤ ε) {W : Kernel X Z} [IsMarkovKernel W] (hW : IsLocalDPKernel ε W)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (klDiv (W ∘ₘ P) (W ∘ₘ Q)).toReal ≤
      ldpContractionCoeff ε * (tvDist P Q / 2) ^ 2 := by
  have hnonneg : 0 ≤ ldpContractionCoeff ε * (tvDist P Q / 2) ^ 2 :=
    mul_nonneg (ldpContractionCoeff_nonneg ε) (sq_nonneg _)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (klDiv_comp_le_ldpContractionCoeff hε hW P Q)
  rwa [ENNReal.toReal_ofReal hnonneg] at h

end Contraction

/-! ### Kernel total-variation measurability -/

section MeasurableTV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- Set Lebesgue integral of `1 - Kernel.rnDerivAux κ (κ + η) a` recovers `η a s` on sets `s`. -/
private lemma setLIntegral_one_sub_rnDerivAux (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] (a : α) (s : Set β) :
    ∫⁻ b in s, ENNReal.ofReal (1 - Kernel.rnDerivAux κ (κ + η) a b) ∂(κ + η) a = η a s := by
  have hwd := Kernel.withDensity_one_sub_rnDerivAux κ η
  have happly :
      Kernel.withDensity (κ + η)
          (fun a b ↦ (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a b) : ℝ≥0∞)) a s =
        η a s := by
    rw [hwd]
  have hmeas :
      Measurable (Function.uncurry fun a b ↦
        (Real.toNNReal (1 - Kernel.rnDerivAux κ (κ + η) a b) : ℝ≥0∞)) := by
    fun_prop
  rw [Kernel.withDensity_apply' (κ + η) hmeas a s] at happly
  simpa [ENNReal.ofReal] using happly

/-- Positive-excess supremum identity via `Kernel.rnDerivAux κ (κ + η)`: for every `a`,
$\sup_{A} (\kappa_a(A) - \eta_a(A)) = \int \mathrm{ofReal}(2 r_a - 1)\, d(\kappa_a + \eta_a)$. -/
private lemma iSup_sub_eq_lintegral_rnDerivAux (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] (a : α) :
    (⨆ (A : Set β) (_ : MeasurableSet A), κ a A - η a A) =
      ∫⁻ b, ENNReal.ofReal (2 * Kernel.rnDerivAux κ (κ + η) a b - 1) ∂(κ + η) a := by
  set r : β → ℝ := Kernel.rnDerivAux κ (κ + η) a
  set μ : Measure β := (κ + η) a
  have hle_k : κ ≤ κ + η := le_add_of_nonneg_right bot_le
  have hr_meas : Measurable r := Kernel.measurable_rnDerivAux_right κ (κ + η) a
  have hr_le_one : r ≤ᵐ[μ] 1 := Kernel.rnDerivAux_le_one hle_k
  apply le_antisymm
  · refine iSup₂_le fun A hA ↦ tsub_le_iff_left.mpr ?_
    have hae : ∀ᵐ b ∂μ.restrict A,
        ENNReal.ofReal (r b) ≤
          ENNReal.ofReal (1 - r b) + ENNReal.ofReal (2 * r b - 1) := by
      filter_upwards [ae_restrict_of_ae hr_le_one] with b hb1
      simp only [Pi.one_apply] at hb1
      by_cases hb : r b ≤ 1 / 2
      · have hle : ENNReal.ofReal (r b) ≤ ENNReal.ofReal (1 - r b) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        exact hle.trans le_self_add
      · push Not at hb
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    calc
      κ a A = ∫⁻ b in A, ENNReal.ofReal (r b) ∂μ :=
        (Kernel.setLIntegral_rnDerivAux κ η a hA).symm
      _ ≤ ∫⁻ b in A, (ENNReal.ofReal (1 - r b) + ENNReal.ofReal (2 * r b - 1)) ∂μ :=
        lintegral_mono_ae hae
      _ = η a A + ∫⁻ b in A, ENNReal.ofReal (2 * r b - 1) ∂μ := by
        rw [lintegral_add_left (by fun_prop), setLIntegral_one_sub_rnDerivAux κ η a A]
      _ ≤ η a A + ∫⁻ b, ENNReal.ofReal (2 * r b - 1) ∂μ :=
        add_le_add_right (setLIntegral_le_lintegral _ _) _
  · set Apos : Set β := {b : β | 1 / 2 ≤ r b}
    have hApos : MeasurableSet Apos := measurableSet_Ici.preimage hr_meas
    have hae_eq : ∀ᵐ b ∂μ.restrict Apos,
        ENNReal.ofReal (1 - r b) + ENNReal.ofReal (2 * r b - 1) = ENNReal.ofReal (r b) := by
      filter_upwards [ae_restrict_of_ae hr_le_one, ae_restrict_mem hApos] with b hb1 hbA
      simp only [Pi.one_apply] at hb1
      simp only [Apos, mem_ofPred_eq] at hbA
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact congrArg ENNReal.ofReal (by ring)
    have hsum : η a Apos + ∫⁻ b in Apos, ENNReal.ofReal (2 * r b - 1) ∂μ = κ a Apos := by
      rw [← setLIntegral_one_sub_rnDerivAux κ η a Apos, ← lintegral_add_left (by fun_prop),
        lintegral_congr_ae hae_eq, Kernel.setLIntegral_rnDerivAux κ η a hApos]
    have hsub : ∫⁻ b in Apos, ENNReal.ofReal (2 * r b - 1) ∂μ = κ a Apos - η a Apos := by
      rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top (η a) Apos)]
    have hind : ∫⁻ b, ENNReal.ofReal (2 * r b - 1) ∂μ =
        ∫⁻ b in Apos, ENNReal.ofReal (2 * r b - 1) ∂μ := by
      classical
      rw [← lintegral_indicator hApos]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b ∈ Apos
      · simp [hb]
      · have hlt : r b < 1 / 2 := by simpa [Apos] using hb
        simp [hb, ENNReal.ofReal_of_nonpos (by linarith : 2 * r b - 1 ≤ 0)]
    rw [hind, hsub]
    exact le_iSup₂ (f := fun (A : Set β) (_ : MeasurableSet A) ↦ κ a A - η a A) Apos hApos

/-- Negative-excess supremum identity via `Kernel.rnDerivAux κ (κ + η)`: for every `a`,
$\sup_{A} (\eta_a(A) - \kappa_a(A)) = \int \mathrm{ofReal}(1 - 2 r_a)\, d(\kappa_a + \eta_a)$. -/
private lemma iSup_sub_rev_eq_lintegral_rnDerivAux (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] (a : α) :
    (⨆ (A : Set β) (_ : MeasurableSet A), η a A - κ a A) =
      ∫⁻ b, ENNReal.ofReal (1 - 2 * Kernel.rnDerivAux κ (κ + η) a b) ∂(κ + η) a := by
  set r : β → ℝ := Kernel.rnDerivAux κ (κ + η) a
  set μ : Measure β := (κ + η) a
  have hle_k : κ ≤ κ + η := le_add_of_nonneg_right bot_le
  have hr_meas : Measurable r := Kernel.measurable_rnDerivAux_right κ (κ + η) a
  have hr_nonneg : ∀ b, 0 ≤ r b := fun b ↦ Kernel.rnDerivAux_nonneg hle_k
  apply le_antisymm
  · refine iSup₂_le fun A hA ↦ tsub_le_iff_left.mpr ?_
    have hpt : ∀ b,
        ENNReal.ofReal (1 - r b) ≤
          ENNReal.ofReal (r b) + ENNReal.ofReal (1 - 2 * r b) := by
      intro b
      by_cases hb : r b ≤ 1 / 2
      · rw [← ENNReal.ofReal_add (hr_nonneg b) (by linarith)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · push Not at hb
        have hle : ENNReal.ofReal (1 - r b) ≤ ENNReal.ofReal (r b) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        exact hle.trans le_self_add
    calc
      η a A = ∫⁻ b in A, ENNReal.ofReal (1 - r b) ∂μ :=
        (setLIntegral_one_sub_rnDerivAux κ η a A).symm
      _ ≤ ∫⁻ b in A, (ENNReal.ofReal (r b) + ENNReal.ofReal (1 - 2 * r b)) ∂μ :=
        lintegral_mono hpt
      _ = κ a A + ∫⁻ b in A, ENNReal.ofReal (1 - 2 * r b) ∂μ := by
        rw [lintegral_add_left (by fun_prop), Kernel.setLIntegral_rnDerivAux κ η a hA]
      _ ≤ κ a A + ∫⁻ b, ENNReal.ofReal (1 - 2 * r b) ∂μ :=
        add_le_add_right (setLIntegral_le_lintegral _ _) _
  · set Aneg : Set β := {b : β | r b ≤ 1 / 2}
    have hAneg : MeasurableSet Aneg := measurableSet_Iic.preimage hr_meas
    have hae_eq : ∀ᵐ b ∂μ.restrict Aneg,
        ENNReal.ofReal (r b) + ENNReal.ofReal (1 - 2 * r b) = ENNReal.ofReal (1 - r b) := by
      filter_upwards [ae_restrict_mem hAneg] with b hbA
      simp only [Aneg, mem_ofPred_eq] at hbA
      rw [← ENNReal.ofReal_add (hr_nonneg b) (by linarith)]
      exact congrArg ENNReal.ofReal (by ring)
    have hsum : κ a Aneg + ∫⁻ b in Aneg, ENNReal.ofReal (1 - 2 * r b) ∂μ = η a Aneg := by
      rw [← Kernel.setLIntegral_rnDerivAux κ η a hAneg, ← lintegral_add_left (by fun_prop),
        lintegral_congr_ae hae_eq, setLIntegral_one_sub_rnDerivAux κ η a Aneg]
    have hsub : ∫⁻ b in Aneg, ENNReal.ofReal (1 - 2 * r b) ∂μ = η a Aneg - κ a Aneg := by
      rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top (κ a) Aneg)]
    have hind : ∫⁻ b, ENNReal.ofReal (1 - 2 * r b) ∂μ =
        ∫⁻ b in Aneg, ENNReal.ofReal (1 - 2 * r b) ∂μ := by
      classical
      rw [← lintegral_indicator hAneg]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b ∈ Aneg
      · simp [hb]
      · have hgt : 1 / 2 < r b := by simpa [Aneg] using hb
        simp [hb, ENNReal.ofReal_of_nonpos (by linarith : 1 - 2 * r b ≤ 0)]
    rw [hind, hsub]
    exact le_iSup₂ (f := fun (A : Set β) (_ : MeasurableSet A) ↦ η a A - κ a A) Aneg hAneg

/-- Measurability of the extended total-variation distance $a \mapsto
\mathrm{etvDist}(\kappa_a, \eta_a)$ between two finite kernels when the input space is countable
or the output space is countably generated. -/
theorem measurable_etvDist_kernel (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable (fun a ↦ etvDist (κ a) (η a)) := by
  have heq : (fun a ↦ etvDist (κ a) (η a)) =
      fun a ↦ ∫⁻ b, ENNReal.ofReal |2 * Kernel.rnDerivAux κ (κ + η) a b - 1| ∂(κ + η) a := by
    ext a
    rw [etvDist_eq_iSup_sub_add_iSup_sub, iSup_sub_eq_lintegral_rnDerivAux κ η a,
      iSup_sub_rev_eq_lintegral_rnDerivAux κ η a, ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun b ↦ ?_
    set u : ℝ := 2 * Kernel.rnDerivAux κ (κ + η) a b - 1
    have hneg : 1 - 2 * Kernel.rnDerivAux κ (κ + η) a b = -u := by ring
    rw [hneg]
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hu), add_zero]
    · push Not at hu
      rw [abs_of_neg hu, ENNReal.ofReal_of_nonpos hu.le, zero_add]
  rw [heq]
  have hmeas :
      Measurable (Function.uncurry fun a b ↦
        ENNReal.ofReal |2 * Kernel.rnDerivAux κ (κ + η) a b - 1|) := by
    fun_prop
  exact Measurable.lintegral_kernel_prod_right hmeas

/-- Measurability of the real-valued total-variation distance $a \mapsto
\mathrm{tvDist}(\kappa_a, \eta_a)$ between two finite kernels when the input space is countable or
the output space is countably generated. -/
theorem measurable_tvDist_kernel (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable (fun a ↦ tvDist (κ a) (η a)) :=
  (measurable_etvDist_kernel κ η).ennreal_toReal

end MeasurableTV

/-! ### Binary randomized response and sharpness witnesses -/

section Witnesses

/-- Warner's **binary randomized response** Markov kernel on $\mathrm{Bool}$, reporting the true
bit $b$ with probability $\frac{e^\varepsilon}{e^\varepsilon + 1}$ and the flipped bit $\neg b$
with probability $\frac{1}{e^\varepsilon + 1}$. -/
noncomputable def binaryRandomizedResponse (ε : ℝ) : Kernel Bool Bool where
  toFun b :=
    ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
      ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b)
  measurable' := measurable_of_countable _

/-- Unfolding formula for `InformationTheory.binaryRandomizedResponse` on an input bit. -/
theorem binaryRandomizedResponse_def (ε : ℝ) :
    ⇑(binaryRandomizedResponse ε) = fun b : Bool ↦
      ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b) := by
  rfl

/-- Evaluation of `InformationTheory.binaryRandomizedResponse` at an input bit `b`. -/
@[simp, grind =]
theorem binaryRandomizedResponse_apply (ε : ℝ) (b : Bool) :
    binaryRandomizedResponse ε b =
      ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b) := by
  rfl

/-- `binaryRandomizedResponse ε` is a Markov kernel for every $\varepsilon \in \mathbb{R}$. -/
instance instIsMarkovKernelBinaryRandomizedResponse (ε : ℝ) :
    IsMarkovKernel (binaryRandomizedResponse ε) := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  have hden : 0 < Real.exp ε + 1 := by positivity
  simp only [binaryRandomizedResponse_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : Real.exp ε / (Real.exp ε + 1) + 1 / (Real.exp ε + 1) = 1 := by
    field_simp [hden.ne']
  rw [hsum, ENNReal.ofReal_one]

/-- Singleton probability evaluation of `binaryRandomizedResponse ε b {y}`. -/
private lemma binaryRandomizedResponse_singleton (ε : ℝ) (b y : Bool) :
    binaryRandomizedResponse ε b {y} =
      ENNReal.ofReal (if y = b then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1)) := by
  cases b <;> cases y <;> simp

/-- For $\varepsilon \ge 0$, `binaryRandomizedResponse ε` is $\varepsilon$-locally differentially
private. -/
theorem isLocalDPKernel_binaryRandomizedResponse {ε : ℝ} (hε : 0 ≤ ε) :
    IsLocalDPKernel ε (binaryRandomizedResponse ε) := by
  classical
  have hden : 0 < Real.exp ε + 1 := by positivity
  have hone : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hsing : ∀ b b' y : Bool,
      binaryRandomizedResponse ε b {y} ≤
        ENNReal.ofReal (Real.exp ε) * binaryRandomizedResponse ε b' {y} := by
    intro b b' y
    rw [binaryRandomizedResponse_singleton, binaryRandomizedResponse_singleton]
    have hrhs_nonneg : 0 ≤ if y = b' then Real.exp ε / (Real.exp ε + 1)
        else 1 / (Real.exp ε + 1) := by
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs
    · exact le_mul_of_one_le_left (by positivity) hone
    · exact le_of_eq (by ring)
    · have h1 : 1 / (Real.exp ε + 1) ≤ Real.exp ε / (Real.exp ε + 1) :=
        div_le_div_of_nonneg_right hone hden.le
      exact h1.trans (le_mul_of_one_le_left (by positivity) hone)
    · exact le_mul_of_one_le_left (by positivity) hone
  intro b b' C _
  have hbool : ∀ μ : Measure Bool,
      μ C = (if true ∈ C then μ {true} else 0) + (if false ∈ C then μ {false} else 0) := by
    intro μ
    have hC_eq : C = (if true ∈ C then {true} else ∅) ∪ (if false ∈ C then {false} else ∅) := by
      ext z
      cases z <;> simp
    have hdisj : Disjoint (if true ∈ C then ({true} : Set Bool) else ∅)
        (if false ∈ C then {false} else ∅) := by
      split_ifs <;> simp
    conv_lhs => rw [hC_eq]
    rw [measure_union hdisj (by split_ifs <;> simp)]
    split_ifs <;> simp
  rw [hbool (binaryRandomizedResponse ε b), hbool (binaryRandomizedResponse ε b'), mul_add]
  refine add_le_add ?_ ?_
  · split_ifs
    · exact hsing b b' true
    · simp
  · split_ifs
    · exact hsing b b' false
    · simp

/-- Exact parameter characterization: `binaryRandomizedResponse ε` is $\varepsilon$-locally
differentially private if and only if $\varepsilon \ge 0$. -/
theorem isLocalDPKernel_binaryRandomizedResponse_iff {ε : ℝ} :
    IsLocalDPKernel ε (binaryRandomizedResponse ε) ↔ 0 ≤ ε :=
  ⟨fun h ↦ h.nonneg, isLocalDPKernel_binaryRandomizedResponse⟩

/-- Non-degeneracy witness: for $\varepsilon > 0$, the output marginals of
`binaryRandomizedResponse ε` on $\delta_{\mathrm{true}}$ and $\delta_{\mathrm{false}}$ have
strictly positive Jeffreys divergence. -/
theorem jeffreysDiv_comp_binaryRandomizedResponse_dirac_pos {ε : ℝ} (hε : 0 < ε) :
    0 < jeffreysDiv (binaryRandomizedResponse ε ∘ₘ Measure.dirac true)
      (binaryRandomizedResponse ε ∘ₘ Measure.dirac false) := by
  rw [pos_iff_ne_zero, ne_eq, jeffreysDiv_eq_zero_iff]
  intro heq
  have hval := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) heq
  have hcomp : ∀ b : Bool, binaryRandomizedResponse ε ∘ₘ Measure.dirac b =
      binaryRandomizedResponse ε b := by
    intro b
    ext C hC
    rw [Measure.bind_apply hC (binaryRandomizedResponse ε).aemeasurable, lintegral_dirac]
  rw [hcomp true, hcomp false, binaryRandomizedResponse_singleton,
    binaryRandomizedResponse_singleton] at hval
  simp only [↓reduceIte, Bool.true_eq_false] at hval
  have hden : 0 < Real.exp ε + 1 := by positivity
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    div_eq_div_iff hden.ne' hden.ne'] at hval
  have hexp : Real.exp ε = 1 := by nlinarith
  rw [Real.exp_eq_one_iff] at hexp
  linarith

/-- Finiteness witness: for $\varepsilon \ge 0$, the output marginals of
`binaryRandomizedResponse ε` on $\delta_{\mathrm{true}}$ and $\delta_{\mathrm{false}}$ have finite
Jeffreys divergence. -/
theorem jeffreysDiv_comp_binaryRandomizedResponse_dirac_lt_top {ε : ℝ} (hε : 0 ≤ ε) :
    jeffreysDiv (binaryRandomizedResponse ε ∘ₘ Measure.dirac true)
      (binaryRandomizedResponse ε ∘ₘ Measure.dirac false) < ⊤ :=
  (jeffreysDiv_comp_ne_top_of_isLocalDPKernel hε (isLocalDPKernel_binaryRandomizedResponse hε)
    (Measure.dirac true) (Measure.dirac false)).lt_top

/-- Sharpness: on any nontrivial measurable space with measurable singletons, the identity kernel
`Kernel.id` fails $\varepsilon$-local differential privacy for every $\varepsilon \in \mathbb{R}$.
-/
theorem not_isLocalDPKernel_id {X : Type*} [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] (ε : ℝ) :
    ¬ IsLocalDPKernel ε (Kernel.id : Kernel X X) := by
  obtain ⟨x, x', hne⟩ := exists_pair_ne X
  intro h
  have h1 := h x x' (measurableSet_singleton x)
  simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton x), hne.symm] at h1

/-- Specialization of `not_isLocalDPKernel_id` to $\mathrm{Bool}$: `Kernel.id : Kernel Bool Bool`
is not $\varepsilon$-locally differentially private for any $\varepsilon \in \mathbb{R}$. -/
theorem not_isLocalDPKernel_id_bool (ε : ℝ) :
    ¬ IsLocalDPKernel ε (Kernel.id : Kernel Bool Bool) :=
  not_isLocalDPKernel_id ε

/-- Sharpness of the finiteness conclusion: without local differential privacy, the identity kernel
`Kernel.id : Kernel Bool Bool` maps $\delta_{\mathrm{true}}$ and $\delta_{\mathrm{false}}$ to
marginals with infinite Jeffreys divergence. -/
theorem jeffreysDiv_comp_id_dirac_bool :
    jeffreysDiv ((Kernel.id : Kernel Bool Bool) ∘ₘ Measure.dirac true)
      ((Kernel.id : Kernel Bool Bool) ∘ₘ Measure.dirac false) = ⊤ := by
  have hid : ∀ b : Bool, (Kernel.id : Kernel Bool Bool) ∘ₘ Measure.dirac b = Measure.dirac b := by
    intro b
    ext C hC
    rw [Measure.bind_apply hC Kernel.id.aemeasurable, lintegral_dirac, Kernel.id_apply]
  rw [hid true, hid false]
  exact jeffreysDiv_dirac_of_ne (by decide : true ≠ false)

end Witnesses

end InformationTheory
