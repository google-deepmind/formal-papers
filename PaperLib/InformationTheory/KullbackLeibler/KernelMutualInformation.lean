module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.InformationTheory.KullbackLeibler.ConditionalChainRules
import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Conditional Mutual Information, Chain Rule, and Lusin Fiber Factorization

This module wraps the canonical conditional mutual information
`InformationTheory.condMutualInfoRV` (totalized to `0` on infinite measures as
`InformationTheory.kernelCondMutualInfoRV`), together with almost-everywhere and
measurable-equivalence invariance of random-variable mutual information, the chain rule and finite
discrete conditioning decomposition, vanishing under conditional independence or degenerate
variables, the self-information upper bound $I_P(X; Y) \le I_P(X; X)$, Lusin fiber factorization
on standard Borel spaces, and explicit Boolean parity witnesses.

## Main declarations

* `InformationTheory.kernelMutualInfoRV_congr_ae`,
  `InformationTheory.kernelMutualInfoRV_eq_of_comp_ae`,
  `InformationTheory.kernelMutualInfoRV_comp_equiv`,
  `InformationTheory.kernelCond_eq_self_of_measure_eq_one`,
  `InformationTheory.kernelMutualInfoRV_cond_of_measure_eq_one`: a.e. congruence, two-sided
  measurable equivalence invariance, and full-measure conditioning invariance for `mutualInfoRV`.
* `InformationTheory.kernelCondMutualInfoRV`,
  `InformationTheory.kernelCondMutualInfoRV_eq_condMutualInfoRV`,
  `InformationTheory.kernelCondMutualInfoRV_def`,
  `InformationTheory.kernelCondMutualInfoRV_zero`,
  `InformationTheory.kernelCondMutualInfoRV_congr_ae`,
  `InformationTheory.kernelCondMutualInfoRV_cond_of_measure_eq_one`,
  `InformationTheory.kernelCondMutualInfoRV_comm`: conditional mutual information factored onto
  `InformationTheory.condMutualInfoRV`, null and full-measure evaluations, almost-everywhere
  congruence, and coordinate symmetry.
* `InformationTheory.kernelMutualInfoRV_prod_right`,
  `InformationTheory.kernelMutualInfoRV_prod_left`,
  `InformationTheory.kernelCondMutualInfoRV_eq_sum_cond`,
  `InformationTheory.kernelMutualInfoRV_prod_right_eq_add_sum_cond`: chain rules and finite
  discrete conditioning decomposition delegated to `InformationTheory.condMutualInfoRV`.
* `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_indepFun_prod`,
  `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_const_middle`,
  `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_const_left`,
  `InformationTheory.kernelCondMutualInfoRV_eq_mutualInfoRV_of_const_right`,
  `InformationTheory.kernelMutualInfoRV_le_self`,
  `InformationTheory.kernelMutualInfoRV_le_self_right`,
  `InformationTheory.kernelMutualInfoRV_eq_self_of_comp`:
  vanishing of $I_P(X; Y \mid Z)$ when $Y \perp\!\!\!\perp (X, Z)$ or $X$ or $Y$ is $P$-a.s.
  constant, reduction $I_P(X; Y \mid Z) = I_P(X; Y)$ when $Z$ is $P$-almost surely constant, and
  the self-information bounds $I_P(X; Y) \le I_P(X; X)$ and $I_P(X; Y) \le I_P(Y; Y)$ with
  equality when $X = f \circ Y$ $P$-almost surely.
* `InformationTheory.exists_measurable_factor_of_lusin_fiber_bool`,
  `InformationTheory.exists_measurable_factor_of_lusin_fiber_pi_bool`: Borel measurable
  factorization $g = h \circ f$ on a Borel subset $A$ of a standard Borel space via Lusin's
  analytic separation theorem for `Bool` and `Bool`-product targets.
* `InformationTheory.kernelMutualInfoRV_bool_fst_snd_zero`,
  `InformationTheory.kernelCondMutualInfoRV_bool_const_zero`,
  `InformationTheory.kernelCondMutualInfoRV_bool_xor`,
  `InformationTheory.exists_bool_kernelCondMutualInfoRV_zero_and_pos`: non-vacuity witnesses on
  `Bool × Bool` showing $I_P(X; Y) = 0$ and $I_P(X; Y \mid Z) = 0$ for constant $Z$, while
  $I_P(X; Y \mid X \oplus Y) = \log 2 \in (0, \infty)$.

## References

* Wenrui Yu, Jaron Skovsted Gundersen, Richard Heusdens, Qiongxiu Li, *When Is Distributed
  Nonlinear Aggregation Private? Optimality and Information-Theoretical Bounds*,
  arXiv:2601.13001 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section MutualInfoInvariance

variable {Ω α β α' β' : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace α'] [MeasurableSpace β']

/-- Random-variable mutual information depends only on the `P`-almost-everywhere equivalence
classes of `X` and `Y`. -/
theorem kernelMutualInfoRV_congr_ae {X X' : Ω → α} {Y Y' : Ω → β} {P : Measure Ω}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    mutualInfoRV X Y P = mutualInfoRV X' Y' P :=
  mutualInfoRV_congr hX hY

/-- **Two-sided measurable a.e. equivalence invariance** of random-variable mutual information:
if `(X, Y)` and `(X', Y')` factor through one another `P`-almost everywhere via measurable maps,
they have identical mutual information under any probability measure `P`. -/
theorem kernelMutualInfoRV_eq_of_comp_ae {X : Ω → α} {Y : Ω → β} {X' : Ω → α'} {Y' : Ω → β'}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → α'} {g : β → β'} {f' : α' → α} {g' : β' → β}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hX' : f ∘ X =ᵐ[P] X') (hY' : g ∘ Y =ᵐ[P] Y')
    (hX_inv : f' ∘ X' =ᵐ[P] X) (hY_inv : g' ∘ Y' =ᵐ[P] Y) :
    mutualInfoRV X' Y' P = mutualInfoRV X Y P := by
  have hX'a : AEMeasurable X' P := (hf.comp_aemeasurable hX).congr hX'
  have hY'a : AEMeasurable Y' P := (hg.comp_aemeasurable hY).congr hY'
  refine le_antisymm ?_ ?_
  · rw [← mutualInfoRV_congr hX' hY']
    exact mutualInfoRV_comp_le hX hY hf hg
  · rw [← mutualInfoRV_congr hX_inv hY_inv]
    exact mutualInfoRV_comp_le hX'a hY'a hf' hg'

/-- Random-variable mutual information is invariant under composing both variables with measurable
equivalences. -/
theorem kernelMutualInfoRV_comp_equiv (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoRV X Y P :=
  kernelMutualInfoRV_eq_of_comp_ae hX hY e₁.measurable e₂.measurable e₁.symm.measurable
    e₂.symm.measurable Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    (ae_of_all P fun ω ↦ e₁.symm_apply_apply (X ω))
    (ae_of_all P fun ω ↦ e₂.symm_apply_apply (Y ω))

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` returns `P`
unchanged. -/
theorem kernelCond_eq_self_of_measure_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    P[|E] = P := by
  rw [ProbabilityTheory.cond, hPE, inv_one, one_smul,
    Measure.restrict_congr_set (ae_eq_univ.mpr ((prob_compl_eq_zero_iff hE).mpr hPE)),
    Measure.restrict_univ]

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` leaves
random-variable mutual information unchanged. -/
theorem kernelMutualInfoRV_cond_of_measure_eq_one (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    mutualInfoRV X Y (P[|E]) = mutualInfoRV X Y P := by
  rw [kernelCond_eq_self_of_measure_eq_one P hE hPE]

end MutualInfoInvariance

section CondMutualInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- The **conditional mutual information** $I_P(X; Y \mid Z)$ of random variables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ given $Z : \Omega \to \gamma$ under a measure
$P$ on $\Omega$, factored onto the canonical `InformationTheory.condMutualInfoRV` when `P` is
finite and totalized to `0` otherwise. -/
noncomputable def kernelCondMutualInfoRV
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ≥0∞ := by
  classical
  exact if hP : IsFiniteMeasure P then condMutualInfoRV X Y Z P else 0

/-- `kernelCondMutualInfoRV` coincides with the canonical `condMutualInfoRV` for every finite
measure `P`. -/
theorem kernelCondMutualInfoRV_eq_condMutualInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    kernelCondMutualInfoRV X Y Z P = condMutualInfoRV X Y Z P := by
  classical
  unfold kernelCondMutualInfoRV
  simp [‹IsFiniteMeasure P›]

/-- Definitional unfolding of `kernelCondMutualInfoRV` for any finite measure `P`. -/
theorem kernelCondMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    kernelCondMutualInfoRV X Y Z P =
      ∫⁻ z, mutualInfo ((P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z)
        ∂(P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV, condMutualInfoRV_def]

/-- Conditional mutual information under the zero measure vanishes. -/
@[simp, grind =]
theorem kernelCondMutualInfoRV_zero (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    kernelCondMutualInfoRV X Y Z (0 : Measure Ω) = 0 := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV, condMutualInfoRV_zero_measure]

/-- Conditional mutual information depends only on the `P`-almost-everywhere equivalence classes
of `X`, `Y`, and `Z`. -/
theorem kernelCondMutualInfoRV_congr_ae {X X' : Ω → α} {Y Y' : Ω → β} {Z Z' : Ω → γ}
    {P : Measure Ω} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (hZ : Z =ᵐ[P] Z') :
    kernelCondMutualInfoRV X Y Z P = kernelCondMutualInfoRV X' Y' Z' P := by
  classical
  by_cases hP : IsFiniteMeasure P
  · rw [kernelCondMutualInfoRV_eq_condMutualInfoRV, kernelCondMutualInfoRV_eq_condMutualInfoRV]
    exact condMutualInfoRV_congr hX hY hZ
  · simp [kernelCondMutualInfoRV, hP]

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` leaves
conditional mutual information unchanged. -/
theorem kernelCondMutualInfoRV_cond_of_measure_eq_one (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    kernelCondMutualInfoRV X Y Z (P[|E]) = kernelCondMutualInfoRV X Y Z P := by
  rw [kernelCond_eq_self_of_measure_eq_one P hE hPE]

/-- Conditional mutual information $I_P(X; Y \mid Z)$ is symmetric in `X` and `Y`. -/
theorem kernelCondMutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    kernelCondMutualInfoRV X Y Z P = kernelCondMutualInfoRV Y X Z P := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV, kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact condMutualInfoRV_comm hX hY hZ

end CondMutualInfo

section ChainRule

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Chain rule for random-variable mutual information (right product)**:
$I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$ for any probability measure $P$ when $\alpha, \beta$
are standard Borel and $\gamma$ is an arbitrary measurable space. -/
theorem kernelMutualInfoRV_prod_right [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Z P + kernelCondMutualInfoRV X Y Z P := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact mutualInfoRV_prod_right_eq_add hX hY hZ

/-- **Chain rule for random-variable mutual information (left product)**:
$I_P((X, Y); Z) = I_P(X; Z) + I_P(Y; Z \mid X)$ for any probability measure $P$ when $\beta, \gamma$
are standard Borel and $\alpha$ is an arbitrary measurable space. -/
theorem kernelMutualInfoRV_prod_left
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV (fun ω ↦ (X ω, Y ω)) Z P =
      mutualInfoRV X Z P + kernelCondMutualInfoRV Y Z X P := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact mutualInfoRV_prod_left_eq_add_condMutualInfoRV hY hZ hX

end ChainRule

section DiscreteConditioning

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- **Discrete conditioning decomposition**: for a finite discrete random variable
$Z : \Omega \to \gamma$ and a probability measure $P$, conditional mutual information decomposes as
the $P$-weighted sum of conditional-event mutual informations $I_{P[\mid Z^{-1}(\{z\})]}(X; Y)$. -/
theorem kernelCondMutualInfoRV_eq_sum_cond [Fintype γ] [DiscreteMeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    kernelCondMutualInfoRV X Y Z P =
      ∑ z : γ, P (Z ⁻¹' {z}) * mutualInfoRV X Y (P[|Z ⁻¹' {z}]) := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact condMutualInfoRV_eq_sum_cond X Y Z P hX hY hZ

/-- **Discrete-conditioning chain rule**: for a finite discrete random variable
$Z : \Omega \to \gamma$ and a probability measure $P$,
$I_P(X; (Y, Z)) = I_P(X; Z) + \sum_{z \in \gamma} P(Z^{-1}(\{z\}))\,
I_{P[\mid Z^{-1}(\{z\})]}(X; Y)$. -/
theorem kernelMutualInfoRV_prod_right_eq_add_sum_cond [Fintype γ] [DiscreteMeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Z P + ∑ z : γ, P (Z ⁻¹' {z}) * mutualInfoRV X Y (P[|Z ⁻¹' {z}]) :=
  mutualInfoRV_prod_right_eq_add_sum_cond X Y Z P hX hY hZ

end DiscreteConditioning

section ConditionalIndependenceAndSelfBound

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Vanishing under conditional independence**: if $Y$ is independent of $(X, Z)$ under a
probability measure $P$, then $I_P(X; Y \mid Z) = 0$ (even when $I_P(X; Z) = \infty$). -/
theorem kernelCondMutualInfoRV_eq_zero_of_indepFun_prod [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Y (fun ω ↦ (X ω, Z ω)) P) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV, condMutualInfoRV_comm hX hY hZ]
  exact condMutualInfoRV_eq_zero_of_indepFun hY hX hZ hindep

private lemma kernelCondMutualInfoRV_const_middle_aux [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (y₀ : β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    kernelCondMutualInfoRV X (fun _ ↦ y₀) Z P = 0 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact kernelCondMutualInfoRV_zero X (fun _ ↦ y₀) Z
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV]
  by_cases hZX : AEMeasurable (fun ω ↦ (Z ω, X ω)) P
  · exact condMutualInfoRV_const_right y₀ (measurable_snd.comp_aemeasurable hZX)
      (measurable_fst.comp_aemeasurable hZX)
  · rw [condMutualInfoRV_def]
    have hnot : ¬ AEMeasurable (fun ω ↦ (Z ω, (X ω, y₀))) P := by
      intro hmeas
      exact hZX ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp_aemeasurable
        hmeas)
    have : Nonempty (γ × (α × β)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      apply hP0
      ext s
      have hs0 : s = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hne.false (Z ω, (X ω, y₀))
      simp [hs0]
    let c : γ × (α × β) := Classical.ofNonempty
    let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, y₀))
    have hmap : μ = Measure.dirac c :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0
    have hdir : μ = μ.fst ⊗ₘ Kernel.const γ (Measure.dirac c.2) := by
      rw [hmap]
      refine Measure.ext_prod fun {C} {W} hC hW ↦ ?_
      have hfst_dir : (Measure.dirac c).fst = Measure.dirac c.1 := by
        rw [Measure.fst, Measure.map_dirac' measurable_fst c]
      rw [Measure.compProd_apply_prod hC hW, hfst_dir]
      simp_rw [Kernel.const_apply]
      rw [← lintegral_indicator hC, lintegral_dirac' _ (measurable_const.indicator hC)]
      by_cases hc₁ : c.1 ∈ C <;> by_cases hc₂ : c.2 ∈ W <;>
        simp [Measure.dirac_apply' _ hW, Measure.dirac_apply' _ (hC.prod hW), hc₁, hc₂]
    have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (Kernel.const γ (Measure.dirac c.2)) hdir
    change ∫⁻ z, mutualInfo (μ.condKernel z) ∂μ.fst = 0
    refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
    rw [← hz, Kernel.const_apply]
    have hdir2 : Measure.dirac c.2 = (Measure.dirac c.2.1).prod (Measure.dirac c.2.2) := by
      rw [Measure.dirac_prod_dirac]
    rw [hdir2, mutualInfo_prod]

/-- **Vanishing under degenerate middle variable**: if $Y$ is $P$-almost surely equal to a
constant $y_0$, then $I_P(X; Y \mid Z) = 0$. -/
theorem kernelCondMutualInfoRV_eq_zero_of_const_middle [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) {Y : Ω → β} (Z : Ω → γ) (P : Measure Ω)
    (hY : ∃ y₀, ∀ᵐ ω ∂P, Y ω = y₀) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  classical
  by_cases hP : IsFiniteMeasure P
  · obtain ⟨y₀, hy₀⟩ := hY
    rw [kernelCondMutualInfoRV_congr_ae Filter.EventuallyEq.rfl hy₀ Filter.EventuallyEq.rfl]
    exact kernelCondMutualInfoRV_const_middle_aux X y₀ Z P
  · simp [kernelCondMutualInfoRV, hP]

/-- **Vanishing under degenerate left variable**: if $X$ is $P$-almost surely equal to a
constant $x_0$, then $I_P(X; Y \mid Z) = 0$. -/
theorem kernelCondMutualInfoRV_eq_zero_of_const_left [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX_const : ∃ x₀, ∀ᵐ ω ∂P, X ω = x₀) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  rw [kernelCondMutualInfoRV_comm hX hY hZ]
  exact kernelCondMutualInfoRV_eq_zero_of_const_middle Y Z P hX_const

/-- **Reduction under degenerate conditioning**: if $Z$ is $P$-almost surely equal to a
constant $z_0$ under a probability measure $P$, then $I_P(X; Y \mid Z) = I_P(X; Y)$. -/
theorem kernelCondMutualInfoRV_eq_mutualInfoRV_of_const_right [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) {Z : Ω → γ} (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ_const : ∃ z₀, ∀ᵐ ω ∂P, Z ω = z₀) :
    kernelCondMutualInfoRV X Y Z P = mutualInfoRV X Y P := by
  obtain ⟨z₀, hz₀⟩ := hZ_const
  rw [kernelCondMutualInfoRV_congr_ae Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hz₀,
    kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact condMutualInfoRV_const_cond_of_measurable z₀ hX hY

/-- **Self-information upper bound**: for any probability measure $P$, arbitrary measurable space
$\alpha$, and standard Borel space $\beta$, $I_P(X; Y) \le I_P(X; X)$. -/
theorem kernelMutualInfoRV_le_self [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ mutualInfoRV X X P := by
  let ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have hρ_fst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  let κ : Kernel α β := ρ.condKernel
  let η : Kernel (α × α) (α × β) :=
    (Kernel.deterministic Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd)
  let diag : α → α × α := fun x ↦ (x, x)
  have hdiag : Measurable diag := by fun_prop
  let μ_diag : Measure (α × α) := ρ.fst.map diag
  let μ_prod : Measure (α × α) := ρ.fst.prod ρ.fst
  have hη_markov : IsMarkovKernel η := by
    dsimp only [η]
    infer_instance
  have hcomp_diag : η ∘ₘ μ_diag = ρ := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) (Kernel.measurable η).aemeasurable,
      lintegral_map (Kernel.measurable_coe η (hs.prod ht)) hdiag]
    have hpt : ∀ x : α, η (diag x) (s ×ˢ t) = s.indicator (fun x ↦ κ x t) x := fun x ↦ by
      dsimp only [diag]
      rw [Kernel.prod_apply_prod, Kernel.deterministic_apply, Kernel.comap_apply,
        Measure.dirac_apply' x hs]
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [hpt, lintegral_indicator hs]
    rw [← Measure.compProd_apply_prod hs ht, ρ.disintegrate]
  have hcomp_prod : η ∘ₘ μ_prod = ρ.fst.prod ρ.snd := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) (Kernel.measurable η).aemeasurable,
      lintegral_prod _ (Kernel.measurable_coe η (hs.prod ht)).aemeasurable]
    have hpt : ∀ x₁ x₂ : α, η (x₁, x₂) (s ×ˢ t) = Measure.dirac x₁ s * κ x₂ t := fun x₁ x₂ ↦ by
      rw [Kernel.prod_apply_prod, Kernel.deterministic_apply, Kernel.comap_apply]
    have hdir_meas : Measurable fun x₁ : α ↦ Measure.dirac x₁ s := by
      have heq : (fun x₁ : α ↦ Measure.dirac x₁ s) = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x₁
        rw [Measure.dirac_apply' x₁ hs]
        by_cases hx : x₁ ∈ s <;> simp [hx]
      rw [heq]
      exact measurable_const.indicator hs
    simp_rw [hpt, lintegral_const_mul _ (Kernel.measurable_coe κ ht),
      lintegral_mul_const _ hdir_meas]
    have hfst_int : ∫⁻ x₁ : α, Measure.dirac x₁ s ∂ρ.fst = ρ.fst s := by
      simp_rw [Measure.dirac_apply' _ hs]
      rw [lintegral_indicator hs]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
    have hsnd_int : ∫⁻ x₂ : α, κ x₂ t ∂ρ.fst = ρ.snd t := by
      rw [← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ ht,
        ρ.disintegrate, Measure.snd_apply ht, Set.univ_prod]
    rw [hfst_int, hsnd_int, Measure.prod_prod]
  have hxx : μ_diag = P.map fun ω ↦ (X ω, X ω) := by
    dsimp only [μ_diag]
    rw [hρ_fst, AEMeasurable.map_map_of_aemeasurable hdiag.aemeasurable hX]
    rfl
  have hxx_fst : (P.map fun ω ↦ (X ω, X ω)).fst = ρ.fst := by
    rw [Measure.fst_map_prodMk₀ hX hX, hρ_fst]
  have hxx_snd : (P.map fun ω ↦ (X ω, X ω)).snd = ρ.fst := by
    rw [Measure.snd_map_prodMk₀ hX hX, hρ_fst]
  have hkl_le : klDiv ρ (ρ.fst.prod ρ.snd) ≤ klDiv μ_diag μ_prod := by
    calc
      klDiv ρ (ρ.fst.prod ρ.snd) = klDiv (η ∘ₘ μ_diag) (η ∘ₘ μ_prod) := by
        rw [hcomp_diag, hcomp_prod]
      _ ≤ klDiv μ_diag μ_prod := klDiv_comp_right_le μ_diag μ_prod η
  have hxx_mi : klDiv μ_diag μ_prod = mutualInfoRV X X P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    dsimp only [μ_prod]
    rw [hxx, hxx_fst, hxx_snd]
  rw [mutualInfoRV_def, mutualInfo_def]
  exact hkl_le.trans (le_of_eq hxx_mi)

/-- **Right self-information upper bound**: for any probability measure $P$, standard Borel space
$\alpha$, and arbitrary measurable space $\beta$, $I_P(X; Y) \le I_P(Y; Y)$. -/
theorem kernelMutualInfoRV_le_self_right [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ mutualInfoRV Y Y P := by
  rw [mutualInfoRV_comm hX hY]
  exact kernelMutualInfoRV_le_self Y X P hY hX

/-- **Deterministic functional equality**: if $X = f \circ Y$ $P$-almost surely for a measurable map
$f : \beta \to \alpha$ from a standard Borel space $\beta$, then $I_P(X; Y) = I_P(X; X)$. -/
theorem kernelMutualInfoRV_eq_self_of_comp [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) {f : β → α} (hf : Measurable f) (hcomp : f ∘ Y =ᵐ[P] X) :
    mutualInfoRV X Y P = mutualInfoRV X X P := by
  have hX : AEMeasurable X P := (hf.comp_aemeasurable hY).congr hcomp
  refine le_antisymm (kernelMutualInfoRV_le_self X Y P hX hY) ?_
  have hle := mutualInfoRV_comp_le hX hY measurable_id hf
  rw [Function.id_comp, mutualInfoRV_congr Filter.EventuallyEq.rfl hcomp] at hle
  exact hle

end ConditionalIndependenceAndSelfBound

section LusinFactorization

/-- **Lusin fiber factorization for `Bool`-valued maps**: if $f : X \to Y$ and
$g : X \to \mathrm{Bool}$ are Borel measurable maps between standard Borel spaces and $g$ is
constant on the fibers of $f$ restricted to a Borel set $A \subseteq X$, then there exists a Borel
measurable map $h : Y \to \mathrm{Bool}$ such that $h(f(x)) = g(x)$ for all $x \in A$. -/
theorem exists_measurable_factor_of_lusin_fiber_bool {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} {g : X → Bool} {A : Set X}
    (hf : Measurable f) (hg : Measurable g) (hA : MeasurableSet A)
    (hfiber : ∀ x₁ ∈ A, ∀ x₂ ∈ A, f x₁ = f x₂ → g x₁ = g x₂) :
    ∃ h : Y → Bool, Measurable h ∧ ∀ x ∈ A, h (f x) = g x := by
  classical
  obtain ⟨τY, hBorelY, hPolishY⟩ := StandardBorelSpace.polish (α := Y)
  let _ : TopologicalSpace Y := τY
  have _ : BorelSpace Y := hBorelY
  have _ : PolishSpace Y := hPolishY
  let A₁ : Set X := A ∩ g ⁻¹' {true}
  let A₀ : Set X := A ∩ g ⁻¹' {false}
  have hA₁ : MeasurableSet A₁ := hA.inter (hg (measurableSet_singleton true))
  have hA₀ : MeasurableSet A₀ := hA.inter (hg (measurableSet_singleton false))
  have hdisj : Disjoint (f '' A₁) (f '' A₀) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    have hg_eq := hfiber x₁ hx₁.1 x₂ hx₂.1 hfx.symm
    have h1 : g x₁ = true := hx₁.2
    have h2 : g x₂ = false := hx₂.2
    rw [h1, h2] at hg_eq
    exact Bool.false_ne_true hg_eq.symm
  obtain ⟨U, hS₁U, hDisjU, hU_meas⟩ :=
    (hA₁.analyticSet_image hf).measurablySeparable (hA₀.analyticSet_image hf) hdisj
  refine ⟨fun y ↦ if y ∈ U then true else false,
    Measurable.ite hU_meas measurable_const measurable_const, fun x hx ↦ ?_⟩
  cases hxg : g x
  · have hmem : f x ∈ f '' A₀ := ⟨x, ⟨hx, hxg⟩, rfl⟩
    have hnot : f x ∉ U := disjoint_left.mp hDisjU hmem
    simp [hnot]
  · have hmem : f x ∈ f '' A₁ := ⟨x, ⟨hx, hxg⟩, rfl⟩
    simp [hS₁U hmem]

/-- **Lusin fiber factorization for `Bool`-product maps**: extension of
`exists_measurable_factor_of_lusin_fiber_bool` to maps $g : X \to (\iota \to \mathrm{Bool})$ indexed
by any type $\iota$. -/
theorem exists_measurable_factor_of_lusin_fiber_pi_bool {X Y ι : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} {g : X → (ι → Bool)} {A : Set X}
    (hf : Measurable f) (hg : Measurable g) (hA : MeasurableSet A)
    (hfiber : ∀ x₁ ∈ A, ∀ x₂ ∈ A, f x₁ = f x₂ → g x₁ = g x₂) :
    ∃ h : Y → (ι → Bool), Measurable h ∧ ∀ x ∈ A, h (f x) = g x := by
  have hcoord : ∀ i : ι, ∃ hᵢ : Y → Bool, Measurable hᵢ ∧ ∀ x ∈ A, hᵢ (f x) = g x i := fun i ↦
    exists_measurable_factor_of_lusin_fiber_bool hf ((measurable_pi_apply i).comp hg) hA
      fun x₁ hx₁ x₂ hx₂ heq ↦ congrFun (hfiber x₁ hx₁ x₂ hx₂ heq) i
  choose h hh_meas hh_eq using hcoord
  exact ⟨fun y i ↦ h i y, measurable_pi_iff.mpr hh_meas, fun x hx ↦ funext fun i ↦ hh_eq i x hx⟩

end LusinFactorization

section Witnesses

/-- Independent uniform Boolean coordinates have zero mutual information. -/
theorem kernelMutualInfoRV_bool_fst_snd_zero :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd
      (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := by
  rw [mutualInfoRV_def]
  have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, mutualInfo_prod]

/-- Conditioning independent uniform Boolean coordinates on a constant variable yields zero
conditional mutual information. -/
theorem kernelCondMutualInfoRV_bool_const_zero :
    kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun _ ↦ false)
      (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV,
    condMutualInfoRV_const_cond false measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact kernelMutualInfoRV_bool_fst_snd_zero

/-- Exact evaluation on independent uniform Boolean coins $(X, Y)$ conditioned on their parity
$Z = X \oplus Y$: $I_P(X; Y \mid X \oplus Y) = \log 2$ (even though $I_P(X; Y) = 0$). -/
theorem kernelCondMutualInfoRV_bool_xor :
    kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun p ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  rw [kernelCondMutualInfoRV_eq_condMutualInfoRV]
  exact condMutualInfoRV_xor_bool

/-- Non-vacuity witness on `Bool × Bool`: on the same product space with independent uniform
Boolean coordinates $(X, Y)$ satisfying $I_P(X; Y) = 0$, conditioning on a constant $Z_0$ gives
$I_P(X; Y \mid Z_0) = 0$, whereas conditioning on the XOR parity $Z_1 = X \oplus Y$ yields
$I_P(X; Y \mid Z_1) = \log 2 \in (0, \infty)$. -/
theorem exists_bool_kernelCondMutualInfoRV_zero_and_pos :
    ∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ mutualInfoRV X Y P = 0 ∧
      (∃ Z₀ : Bool × Bool → Bool, kernelCondMutualInfoRV X Y Z₀ P = 0) ∧
      ∃ Z₁ : Bool × Bool → Bool,
        0 < kernelCondMutualInfoRV X Y Z₁ P ∧ kernelCondMutualInfoRV X Y Z₁ P ≠ ∞ := by
  refine ⟨uniformBoolMeasure.prod uniformBoolMeasure, Prod.fst, Prod.snd, inferInstance,
    kernelMutualInfoRV_bool_fst_snd_zero, ⟨fun _ ↦ false, kernelCondMutualInfoRV_bool_const_zero⟩,
    ⟨fun p ↦ xor p.1 p.2, ?_, ?_⟩⟩
  · rw [kernelCondMutualInfoRV_bool_xor, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [kernelCondMutualInfoRV_bool_xor]
    exact ENNReal.ofReal_ne_top

end Witnesses

end InformationTheory
